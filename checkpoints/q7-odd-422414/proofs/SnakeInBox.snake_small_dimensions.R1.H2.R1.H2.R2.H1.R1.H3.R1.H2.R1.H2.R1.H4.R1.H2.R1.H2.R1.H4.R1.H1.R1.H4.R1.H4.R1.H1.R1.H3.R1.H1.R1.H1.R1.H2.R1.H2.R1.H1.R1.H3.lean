import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s1246461 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1466519) (lf 1612345848116068390) (lf 13087522846)) (node (lf 10671497359) (lf 7047028807) (lf 139104664395965) (lf 1876163)) (node (lf 102814874558611) (lf 120410953375891) (lf 3350935) (lf 102814874558611)) (node (lf 811043) (lf 51133398229021) (lf 3473789) (lf 811043))) (node (node (lf 13355786375) (lf 68723570860085) (lf 62129722712141) (lf 14362001443)) (node (lf 3422773267) (lf 14698504331) (lf 3195139) (lf 133055269191766)) (node (lf 1286173) (lf 1761367) (lf 3359067) (lf 1286173)) (node (lf 7046766631) (lf 139103322218709) (lf 13087408144) (lf 7046766631))) (node (node (lf 1138699) (lf 4228243487) (lf 1666395641519816786) (lf 12482723886)) (node (lf 17044108140563) (lf 8707854109071898132620) (lf 3522841) (lf 138553498501216)) (node (lf 86441664369572614550765582) (lf 5973401685) (lf 3457383) (lf 86441664369572614550765582)) (node (lf 15906250925) (lf 53332555800657) (lf 12482723864) (lf 15906250925))) (node (node (lf 95117487743115) (lf 1745097) (lf 139104664576213) (lf 119859250413626)) (node (lf 10330573015638421454868) (lf 62128917192721) (lf 3424553) (lf 16912449642)) (node (lf 53328528793617) (lf 51133398278171) (lf 3424627) (lf 53328528793617)) (node (lf 62125695688721) (lf 106993846205060452603936802) (lf 102265050841116) (lf 62125695688721)))) (node (node (node (lf 1597575) (lf 11584834534455804051482) (lf 7047274569) (lf 10604027934)) (node (lf 44531361898505) (lf 14564270279) (lf 139104060407996) (lf 917571)) (node (lf 102815008776339) (lf 8929188018558074372242) (lf 3293509) (lf 102815008776339)) (node (lf 1859747) (lf 68725987057693) (lf 3441023) (lf 1859747))) (node (node (lf 11208417415) (lf 68723570745373) (lf 68727060930605) (lf 15033172003)) (node (lf 14161207443) (lf 7315497035) (lf 3350935) (lf 15369715802)) (node (lf 85837127663781805736280084) (lf 12617996333166656897094) (lf 3318163) (lf 85837127663781805736280084)) (node (lf 58827831894059) (lf 139103322218653) (lf 9664503824) (lf 58827831894059))) (node (node (lf 5033517067) (lf 12617908384) (lf 134706483585203) (lf 14630469678)) (node (lf 47830433718279) (lf 1712327) (lf 3408159) (lf 1876074)) (node (lf 87421577519247) (lf 6510288981) (lf 3441003) (lf 87421577519247)) (node (lf 8707709976289488486540) (lf 106390194929471083827036192) (lf 14630469656) (lf 8707709976289488486540))) (node (node (lf 918828891648401546) (lf 1876181) (lf 7852597337) (lf 12483084346)) (node (lf 17044376608787) (lf 14027399313) (lf 3440943) (lf 17044376608787)) (node (lf 53328528744465) (lf 12765570287405265141786) (lf 3408249) (lf 53328528744465)) (node (lf 1466419) (lf 827491) (lf 123155772080156) (lf 1466419)))) (node (node (node (lf 1335443) (lf 102816351084699) (lf 1908964) (lf 10604118046)) (node (lf 6493974569610265067656) (lf 14564270217) (lf 210015311609918) (lf 16913031292)) (node (lf 120409073901723) (lf 14564368595) (lf 3342663) (lf 120409073901723)) (node (lf 1876141) (lf 123709890977997) (lf 9663873040) (lf 1876141))) (node (node (lf 1122313) (lf 16980091067) (lf 62129722695761) (lf 835619)) (node (lf 1220629) (lf 14832738507) (lf 3514795) (lf 133055537627226)) (node (lf 6936696433977169445004) (lf 119311441748119) (lf 3473761) (lf 6936696433977169445004)) (node (lf 94569476931722) (lf 6510338139) (lf 9664593936) (lf 94569476931722))) (node (node (lf 10403045515) (lf 811075) (lf 1099011914909499570) (lf 835630)) (node (lf 10671546503) (lf 1663119) (lf 3522847) (lf 16912449637)) (node (lf 87971601760398) (lf 6510288921) (lf 3408241) (lf 87971601760398)) (node (lf 11142112670088899674150) (lf 123709890896033) (lf 835608) (lf 11142112670088899674150))) (node (node (lf 25839664226311) (lf 12027664485213765386246) (lf 206716776808536) (lf 138550948364346)) (node (lf 50031738724379) (lf 63227623530515) (lf 3162419) (lf 50031738724379)) (node (lf 10805829777) (lf 120410684874907) (lf 3506553) (lf 10805829777)) (node (lf 11289920812058490978322) (lf 1876195) (lf 10469900316) (lf 11289920812058490978322)))) (node (node (node (lf 2617368583) (lf 103366643761306) (lf 1630362445917274154) (lf 1335342)) (node (lf 1543675923) (lf 12175256454401242972170) (lf 1056881) (lf 15369683030)) (node (lf 8043492070650799079562) (lf 16443449557) (lf 3359063) (lf 8043492070650799079562)) (node (lf 56628003266567) (lf 121510733455517) (lf 10939924496) (lf 56628003266567))) (node (node (lf 9740205143287027277830) (lf 16980091037) (lf 13577380161131920359472) (lf 917539)) (node (lf 46732801187861) (lf 14027432077) (lf 3244301) (lf 15033221216)) (node (lf 1302559) (lf 118761685926038) (lf 3342691) (lf 1302559)) (node (lf 11879686315) (lf 6376087583) (lf 10603446296) (lf 11879686315))) (node (node (lf 13624369291) (lf 1859779) (lf 7852679253) (lf 16912449582)) (node (lf 963857191810515078) (lf 62128917192781) (lf 3309861) (lf 16241279078)) (node (lf 18144022470673) (lf 119311374647496) (lf 3506545) (lf 18144022470673)) (node (lf 1450033) (lf 123709823778976) (lf 16912449560) (lf 1450033))) (node (node (lf 87420906365067) (lf 118210990497927) (lf 14020102025498824900668) (lf 14631329882)) (node (lf 87421711769747) (lf 133605092925651) (lf 3440955) (lf 87421711769747)) (node (lf 15100813457) (lf 120410617757850) (lf 3375485) (lf 15100813457)) (node (lf 1089973376418857106) (lf 57731273482279) (lf 10940039198) (lf 1089973376418857106))))) (node (node (node (node (lf 1138823) (lf 11946737814) (lf 7584161895) (lf 117658348077086)) (node (lf 10671480971) (lf 5973352521) (lf 139104597410012) (lf 1597542)) (node (lf 102814874558603) (lf 133605092909203) (lf 3547567) (lf 102814874558603)) (node (lf 1368227) (lf 68725718605853) (lf 3359103) (lf 1368227))) (node (node (lf 10134610055) (lf 33539064438813) (lf 62129722712109) (lf 14362632278)) (node (lf 5570453523) (lf 981896882577490058) (lf 3227907) (lf 138552827412566)) (node (lf 51131384569883) (lf 52232775721043) (lf 3391835) (lf 51131384569883)) (node (lf 7046832169) (lf 123709890928797) (lf 117657408552976) (lf 7046832169))) (node (node (lf 2885787659) (lf 1548465) (lf 1666395641519816754) (lf 548910)) (node (lf 47830433718291) (lf 14027415751) (lf 3391773) (lf 835685)) (node (lf 88521357615255) (lf 6510288983) (lf 3539303) (lf 88521357615255)) (node (lf 12684992653) (lf 106390194929471084095537232) (lf 548888) (lf 12684992653))) (node (node (lf 112709673787531) (lf 1876169) (lf 138554908754148) (lf 123157785346106)) (node (lf 10330573015638421454856) (lf 15101206733) (lf 3162411) (lf 16241279088)) (node (lf 18143888220177) (lf 12765570287955625001034) (lf 3539315) (lf 18143888220177)) (node (lf 62125695639569) (lf 106994141352965631956762658) (lf 13087506460) (lf 62125695639569)))) (node (node (node (lf 1204363) (lf 11584834534455803985946) (lf 7047274537) (lf 15369224222)) (node (lf 44533509398543) (lf 13490512009) (lf 1056863) (lf 1597552)) (node (lf 120407194820755) (lf 8929206032956583854226) (lf 3342661) (lf 120407194820755)) (node (lf 368681) (lf 68725718556701) (lf 3473791) (lf 368681))) (node (node (lf 13355901063) (lf 11658617006051033448476) (lf 139104127393965) (lf 15033720928)) (node (lf 12013756563) (lf 7315628109) (lf 3416479) (lf 14630568026)) (node (lf 85837127663781805736280076) (lf 12617996333166656897046) (lf 3375457) (lf 85837127663781805736280076)) (node (lf 90067113590792198824411146) (lf 8265136760400524181660) (lf 15369109520) (lf 90067113590792198824411146))) (node (node (lf 9597722763) (lf 581699) (lf 134156727894226) (lf 15033172014)) (node (lf 10671546515) (lf 1712271) (lf 3440927) (lf 917605)) (node (lf 720663361889681550) (lf 53332287332377) (lf 3457387) (lf 720663361889681550)) (node (lf 26941189349415) (lf 106390194929469984315408416) (lf 15033171992) (lf 26941189349415))) (node (node (lf 918828892453732493) (lf 1026937276964864194) (lf 1693423836420964440) (lf 12483117114)) (node (lf 17044376608779) (lf 15101206673) (lf 3457327) (lf 17044376608779)) (node (lf 88521357631633) (lf 121510733439179) (lf 3424633) (lf 88521357631633)) (node (lf 63225878454323) (lf 860261) (lf 15369207836) (lf 63225878454323)))) (node (node (node (lf 1597587) (lf 846779546229620890) (lf 59930565173291) (lf 133051511095326)) (node (lf 7674566190327676371080) (lf 8560262142083443769480) (lf 1056893) (lf 119861129461846)) (node (lf 120409073868947) (lf 14832804051) (lf 3195211) (lf 120409073868947)) (node (lf 15302230178) (lf 139103322218715) (lf 85771570872336) (lf 15302230178))) (node (node (lf 13745036271623) (lf 139100906021037) (lf 13577380161132188991568) (lf 1335398)) (node (lf 15944596496403) (lf 15906480331) (lf 3547567) (lf 138553095848026)) (node (lf 8117414157133615939732) (lf 119311441649815) (lf 3490145) (lf 8117414157133615939732)) (node (lf 1417261) (lf 6510338135) (lf 133050571571216) (lf 1417261))) (node (node (lf 11476787339) (lf 1630403) (lf 133605831098546) (lf 868398)) (node (lf 118208171532423) (lf 1630351) (lf 3178789) (lf 16913309820)) (node (lf 87421510402190) (lf 5973286937) (lf 3441009) (lf 87421510402190)) (node (lf 11142112670088899674126) (lf 123709622460577) (lf 868376) (lf 11142112670088899674126))) (node (node (lf 25840603766799) (lf 12027736542807803314182) (lf 2072701) (lf 14362001475)) (node (lf 32437673615379) (lf 63228026216531) (lf 3309875) (lf 32437673615379)) (node (lf 15100813471) (lf 120960977617098) (lf 3539321) (lf 15100813471)) (node (lf 12550824083) (lf 1908965) (lf 133051376877596) (lf 12550824083)))) (node (node (node (lf 2617434119) (lf 102816283967642) (lf 1630361895557480490) (lf 12482723875)) (node (lf 3422724115) (lf 14698520779) (lf 1056865) (lf 14362132566)) (node (lf 8043618172539944263826) (lf 14564368533) (lf 3408215) (lf 8043618172539944263826)) (node (lf 10847144904496058220550) (lf 139103053766861) (lf 9664053264) (lf 10847144904496058220550))) (node (node (lf 110510650499207) (lf 1135011022429847708) (lf 1990771) (lf 1335408)) (node (lf 116558702747794) (lf 15906611405) (lf 3522833) (lf 15033253984)) (node (lf 17044242358287) (lf 118761685827734) (lf 3359079) (lf 17044242358287)) (node (lf 12684992683) (lf 6376054815) (lf 286744) (lf 12684992683))) (node (node (lf 13624500363) (lf 11953940565911115726914) (lf 7852679221) (lf 12482797626)) (node (lf 48929945346069) (lf 62127843418129) (lf 3326245) (lf 16912449638)) (node (lf 53328528793629) (lf 123159866671304) (lf 3539313) (lf 53328528793629)) (node (lf 62125695688749) (lf 123709555343520) (lf 86871887822876) (lf 62125695688749))) (node (node (lf 9731956875) (lf 14430036103) (lf 14020102025498824769596) (lf 15033172035)) (node (lf 87421711769739) (lf 118211795902611) (lf 3473723) (lf 87421711769739)) (node (lf 319523) (lf 1810525) (lf 3391869) (lf 319523)) (node (lf 4094074931) (lf 57731273252903) (lf 10603577374) (lf 4094074931))))) (node (node (node (node (lf 1204359) (lf 1531963) (lf 62129454243913) (lf 119857371365406)) (node (lf 10671480967) (lf 7047028745) (lf 139104597409980) (lf 868419)) (node (lf 120407060603019) (lf 133605361344659) (lf 3178821) (lf 120407060603019)) (node (lf 1400995) (lf 53332555767837) (lf 3383707) (lf 1400995))) (node (node (lf 11208351879) (lf 68723570860061) (lf 68726792478797) (lf 14630469667)) (node (lf 10403111059) (lf 5436448843) (lf 3293443) (lf 123159932829786)) (node (lf 51131384569877) (lf 48934106587159) (lf 3440987) (lf 51131384569877)) (node (lf 10920940892388331929608) (lf 139103322218701) (lf 119856431841296) (lf 10920940892388331929608))) (node (node (lf 5033271307) (lf 1548449) (lf 1666395641519685682) (lf 1597486)) (node (lf 17044108140551) (lf 1712331) (lf 3522845) (lf 1876070)) (node (lf 88521357615247) (lf 53332287348761) (lf 3359083) (lf 88521357615247)) (node (lf 15906349229) (lf 106390194929471084095537184) (lf 1597464) (lf 15906349229))) (node (node (lf 112711552835723) (lf 1745101) (lf 134706416615636) (lf 12483076154)) (node (lf 10330573015638421438472) (lf 14027432081) (lf 3359023) (lf 16912449648)) (node (lf 53328528777241) (lf 12765570287955625000986) (lf 3252619) (lf 53328528777241)) (node (lf 11879686289) (lf 125359560868002) (lf 117658213859356) (lf 11879686289)))) (node (node (node (lf 1335435) (lf 11584834533905444192282) (lf 7584161865) (lf 10604036126)) (node (lf 82209907429036952849072136) (lf 14564335817) (lf 1056831) (lf 16241279043)) (node (lf 102815008776331) (lf 5973385299) (lf 3211591) (lf 102815008776331)) (node (lf 10773348927599370633250) (lf 68725718491165) (lf 3506559) (lf 10773348927599370633250))) (node (node (lf 13356032135) (lf 12685107373) (lf 138554371768524) (lf 1876003)) (node (lf 14161240211) (lf 7315496973) (lf 3449251) (lf 14630600794)) (node (lf 103914654638235) (lf 12617996333166656798742) (lf 3408225) (lf 103914654638235)) (node (lf 102815948431499) (lf 9298154428528259072156) (lf 9664512016) (lf 102815948431499))) (node (node (lf 10403029131) (lf 614467) (lf 134156727894194) (lf 827438)) (node (lf 118208171532435) (lf 1663175) (lf 3473695) (lf 1876080)) (node (lf 87971601793174) (lf 5973385241) (lf 3285391) (lf 87971601793174)) (node (lf 34637904994343) (lf 123709890961617) (lf 827416) (lf 34637904994343))) (node (node (lf 1171471) (lf 1630279) (lf 206716776906856) (lf 12483166266)) (node (lf 32437673631771) (lf 1728595) (lf 3506479) (lf 32437673631771)) (node (lf 10805829789) (lf 121510733439131) (lf 3449251) (lf 10805829789)) (node (lf 63225878437907) (lf 893029) (lf 10469818396) (lf 63225878437907)))) (node (node (node (lf 873787397950750854) (lf 103366643826858) (lf 1630362445917470794) (lf 138549069316126)) (node (lf 7674638247921714299016) (lf 1663051) (lf 8658067569) (lf 123159664394326)) (node (lf 120409073868939) (lf 16443416787) (lf 3244363) (lf 120409073868939)) (node (lf 1368103) (lf 123709890977949) (lf 86871082516496) (lf 1368103))) (node (node (lf 22541666230281) (lf 12684992669) (lf 13577380161132188991536) (lf 868387)) (node (lf 29139004497941) (lf 14832771277) (lf 3383707) (lf 15033213024)) (node (lf 8117414157133615939724) (lf 118211661586583) (lf 3514795) (lf 8117414157133615939724)) (node (lf 4094009387) (lf 6510338079) (lf 138548129792016) (lf 4094009387))) (node (node (lf 13624270987) (lf 1663171) (lf 2007157) (lf 917550)) (node (lf 14429708439) (lf 114362766901390) (lf 3227941) (lf 868454)) (node (lf 1318945) (lf 123709622509781) (lf 3457393) (lf 1318945)) (node (lf 11142112670088899641358) (lf 123709823844560) (lf 917528) (lf 11142112670088899641358))) (node (node (lf 25840603750411) (lf 14430052551) (lf 68727329235005) (lf 14362894422)) (node (lf 32437673615371) (lf 63228026183699) (lf 3359035) (lf 32437673615371)) (node (lf 10805813393) (lf 120960977617050) (lf 3187075) (lf 10805813393)) (node (lf 16308986035) (lf 1941733) (lf 138548935098396) (lf 16308986035)))) (node (node (node (lf 4765048839) (lf 1548349) (lf 1941613) (lf 12483584058)) (node (lf 1812127763) (lf 13758980235) (lf 8657969249) (lf 14362165334)) (node (lf 8043618172539944263818) (lf 16443482325) (lf 3424599) (lf 8043618172539944263818)) (node (lf 11208507526) (lf 121510733389981) (lf 102264245534736) (lf 11208507526))) (node (node (lf 9664798854) (lf 4228341807) (lf 64329148555315) (lf 16241680498)) (node (lf 14228299922) (lf 14832738445) (lf 3424537) (lf 15033303136)) (node (lf 86441664369572614550798358) (lf 118211594469526) (lf 3408231) (lf 86441664369572614550798358)) (node (lf 15906218155) (lf 1843297) (lf 1335320) (lf 15906218155))) (node (node (lf 7453250302387237781643) (lf 1745091) (lf 8389566549) (lf 13087752250)) (node (lf 48929945346057) (lf 62128917192777) (lf 3211559) (lf 917610)) (node (lf 18144022437905) (lf 1794139) (lf 3359091) (lf 18144022437905)) (node (lf 26941189333009) (lf 1859683) (lf 10940022812) (lf 26941189333009))) (node (node (lf 87420906365063) (lf 963880284776317062) (lf 14020102025498287898684) (lf 15033983072)) (node (lf 102815008792731) (lf 133605361361107) (lf 3522875) (lf 102815008792731)) (node (lf 352291) (lf 68725987057755) (lf 3416479) (lf 352291)) (node (lf 7852171315) (lf 1612345848116297798) (lf 102265185058846) (lf 7852171315))))) (node (node (node (node (lf 1335431) (lf 11584834534455804051498) (lf 62129454243881) (lf 123155906297886)) (node (lf 711647915559436422) (lf 14027399367) (lf 139104597278908) (lf 1597546)) (node (lf 120409073885339) (lf 8043744303020015894674) (lf 3195205) (lf 120409073885339)) (node (lf 1466531) (lf 68725987057741) (lf 3408255) (lf 1466531))) (node (node (lf 13355835527) (lf 68723570810909) (lf 68727060930637) (lf 14631067738)) (node (lf 12013723795) (lf 6241755211) (lf 3326211) (lf 14630559834)) (node (lf 85837127537679366701088780) (lf 52232775721031) (lf 3490139) (lf 85837127537679366701088780)) (node (lf 1400875) (lf 123709890863261) (lf 123154966773776) (lf 1400875))) (node (node (lf 5033385995) (lf 1450145) (lf 1666395090623021106) (lf 14362001454)) (node (lf 47830836387863) (lf 14027415695) (lf 3359007) (lf 868453)) (node (lf 88521357582479) (lf 5973401625) (lf 3391851) (lf 88521357582479)) (node (lf 15906218125) (lf 106390194929471084095471648) (lf 14362001432) (lf 15906218125))) (node (node (lf 918820095555379338) (lf 1876173) (lf 138554908639444) (lf 15369453626)) (node (lf 1269787) (lf 15101206729) (lf 3408175) (lf 138554706460786)) (node (lf 53328528777233) (lf 12765570287955624935450) (lf 3375481) (lf 53328528777233)) (node (lf 11879678096) (lf 1089996469384528034) (lf 119857237147676) (lf 11879678096)))) (node (node (node (lf 1597579) (lf 103916399648923) (lf 7584161833) (lf 10604068894)) (node (lf 97316511015053) (lf 14027399305) (lf 778303) (lf 16241942642)) (node (lf 120407194820747) (lf 7852466261) (lf 3293511) (lf 120407194820747)) (node (lf 1417379) (lf 123709890978005) (lf 3539327) (lf 1417379))) (node (node (lf 7305658333200028598407) (lf 12685107357) (lf 130307430383788) (lf 1876131)) (node (lf 14161436819) (lf 14027432139) (lf 3482023) (lf 14630649946)) (node (lf 121506840682651) (lf 119311441748167) (lf 3440993) (lf 121506840682651)) (node (lf 102266125508770) (lf 9298167940976408625308) (lf 9664544784) (lf 102266125508770))) (node (node (lf 13624254603) (lf 680003) (lf 134156727763122) (lf 1876014)) (node (lf 14429642899) (lf 13624729743) (lf 3490079) (lf 16242221170)) (node (lf 87971601793166) (lf 6510288969) (lf 3375473) (lf 87971601793166)) (node (lf 34637770743847) (lf 123709890961569) (lf 1875992) (lf 34637770743847))) (node (node (lf 25839664226315) (lf 56630687899719) (lf 206716776906840) (lf 133053390143546)) (node (lf 50029859676187) (lf 63227757764691) (lf 3522863) (lf 50029859676187)) (node (lf 123705863954589) (lf 121510733373595) (lf 3473785) (lf 123705863954589)) (node (lf 11289668610479358230546) (lf 958565) (lf 10469851164) (lf 11289668610479358230546)))) (node (node (node (lf 1006706695) (lf 103366643826842) (lf 1630362445917470762) (lf 376867)) (node (lf 7674638256168252850316) (lf 58829979623499) (lf 8658067553) (lf 14362124374)) (node (lf 6862900449933387776138) (lf 14832836821) (lf 3342667) (lf 6862900449933387776138)) (node (lf 56628003282983) (lf 139103053766869) (lf 9663963152) (lf 56628003282983))) (node (node (lf 40133852274697) (lf 16980091053) (lf 13577380161132188794928) (lf 1335402)) (node (lf 46731190542357) (lf 15906513101) (lf 3211529) (lf 15369764960)) (node (lf 8117414157133615890572) (lf 118761685926086) (lf 3539297) (lf 8117414157133615890572)) (node (lf 7315234829) (lf 6376087639) (lf 10469212184) (lf 7315234829))) (node (node (lf 11476885643) (lf 1728707) (lf 8389566579) (lf 16241279022)) (node (lf 14429642887) (lf 1712209) (lf 3260709) (lf 917606)) (node (lf 18144022470681) (lf 123709622509769) (lf 3482023) (lf 18144022470681)) (node (lf 11142112669538808283150) (lf 123709823844512) (lf 16241279000) (lf 11142112669538808283150))) (node (node (lf 25840603750407) (lf 13490512007) (lf 14020102025498824900700) (lf 14630469699)) (node (lf 50031738740763) (lf 120410953392339) (lf 3391803) (lf 50031738740763)) (node (lf 15100813469) (lf 120960977551514) (lf 3219847) (lf 15100813469)) (node (lf 16308920467) (lf 2007269) (lf 10603487262) (lf 16308920467)))) (node (node (node (lf 9597689991) (lf 33539064504349) (lf 68727060930667) (lf 1597603)) (node (lf 3422740499) (lf 120410282221707) (lf 3162371) (lf 14362214486)) (node (lf 8043618171440365453450) (lf 14832803989) (lf 3490135) (lf 8043618171440365453450)) (node (lf 3288670247) (lf 139103053766813) (lf 9664225296) (lf 3288670247))) (node (node (lf 13422895238) (lf 4228341791) (lf 63228563054643) (lf 16912769148)) (node (lf 1237015) (lf 15906480269) (lf 3490073) (lf 133055940280416)) (node (lf 86441664369572614550798350) (lf 1777753) (lf 3424615) (lf 86441664369572614550798350)) (node (lf 11879686285) (lf 53332690018385) (lf 376856) (lf 11879686285))) (node (node (lf 9887797121270329483274) (lf 1679561) (lf 8389566517) (lf 117660227125306)) (node (lf 10330320810210796666888) (lf 62127843385361) (lf 3326247) (lf 16241279082)) (node (lf 53328528793625) (lf 51133398278219) (lf 3391859) (lf 53328528793625)) (node (lf 62125695688745) (lf 63229100089443) (lf 10469359644) (lf 62125695688745))) (node (node (lf 9731956871) (lf 1646665) (lf 139104664527069) (lf 1876035)) (node (lf 120407194837147) (lf 133605361377491) (lf 3277117) (lf 120407194837147)) (node (lf 417827) (lf 53332555816989) (lf 3441021) (lf 417827)) (node (lf 1466535) (lf 1612345848116297766) (lf 10603749406) (lf 1466535))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x192a374c2ff066d 0xff2375c5a703c2 0xffa376c24b04a2 0x9aa377c17b0302) (w 0x161429d46f1851a 0x131e2c284c68de7 0x174237ac4030d71 0xd442ea46f786a2)) (q (w 0x1bdc35c46f98d7a 0x1bee2b6856a8def 0x1bf62b5856d0aa5 0xa341ad46ff8872) (w 0x13962c284e48e03 0x15ac381c56d0a5d 0x11bc383c3c90e0b 0x1c2e201846a8e13))) (q (q (w 0x1242263c4c70a55 0x11ba386c4b50b06 0x160a387c4ad0ad6 0x124429587118b0a) (w 0x159a38ac3c90e27 0x100c38583fd0de6 0x1c662c284f48e2f 0x1c6e36b82e10b59)) (q (w 0x159a2a0c4af0a81 0x1c7624887118e22 0x153a38fc2af0de1 0x1c8e2c187218b0a) (w 0x153a268c4b309a1 0x7d410a472589ca 0x1abc1bf85f08e4f 0x1cae2c684908e53)))) (q (q (q (w 0x1332396c4cf0962 0x80a397c4eb0aae 0x5a41e44731832a 0xecc349473385c2) (w 0xedc35247358762 0x4fa39ac7350d2a 0xed4302473781ee 0xee430347398762)) (q (w 0x74a39cc7390d4a 0x15d4278473b8352 0x6340f884d309e3 0x1cfe06a81528e7b) (w 0x124c22f822108f1 0x77c20784348e83 0xa1c146833a8e87 0x14ee390853a8e8b))) (q (q (w 0x1d1e23886fd0869 0x124c3a4c41f0806 0x1d36397813e8e97 0x1d3e0dd81bd0909) (w 0x1c7a3a8c17302a1 0xdd41eb83d90622 0x188c00a471f86ee 0x12d42bc47538cea)) (q (w 0x1d5e29a85328eab 0x14823acc3b70c09 0x1d6e29585218b0a 0x1d761d48239026d) (w 0x13243afc57d09ed 0x19e431380148ec3 0x1d8e29085788c4f 0x1d9635983b70d45))))) (q (q (q (q (w 0x1d9e31f86910029 0x1da6315867d0029 0x187632e861d0029 0x142a3aec1770eb9) (w 0x136c12d876b8952 0x1dbe173826a8edb 0xf5c1ed83a50742 0x1dbe1c8876e8ee3)) (q (w 0x9aa2c4c5890921 0x9223b9c3a50742 0x1dd611b84890382 0x1dde1cd829b06ed) (w 0x1c7a3bcc0830c4d 0x12bc275477b8726 0x1df6041876889d7 0x19d431180830029))) (q (q (w 0x1723bfc77d0766 0x192a3c0c7690542 0x46a3c1c6470766 0x9aa08dc11d0016) (w 0xeec351411d85c6 0xedc35447858c2a 0x18bc00a47878d32 0x523c5c26b0f13)) (q (w 0xdca3c6c10b021e 0x1aa23c7c25504ae 0x1aca3c8c6b70762 0x120a3c9c6c10762) (w 0x14723cac3f507ee 0x1e6626587978ada 0x161428c479b865a 0x13be25984ee8a33)))) (q (q (q (w 0x15ea1cdc39b04d5 0x12c4267479d8afa 0x12c429983c6899f 0x1a643118192878f) (w 0xfd41fb84848963 0x1b4c31f81928f3f 0x63425484da8c7f 0xeec1d986068953)) (q (w 0x1da41d8862689b7 0x198c1d9865e8f43 0x1e9618083388f47 0x1e9e0c181870405) (w 0x44408681090c4d 0x94c12b833c8f53 0x43408480148f57 0x1ebe2be85228f5b))) (q (q (w 0x1ec61b2851b8a36 0x191a3d9c2b107b1 0x9f23dac5fb0776 0xeec34c47b784a6) (w 0x8fc32046998c16 0x8f42fe47b98bf6 0x180a3dcc7b90482 0xee434947598eb2)) (q (w 0xdca3acc7590776 0xeec33a47bb8542 0x191400a47bd8c02 0x1e9c00a47bf8c32) (w 0xed430147a78f56 0x18323e0c4db0d2a 0x183a3e1c6b9076a 0x1aea3e2c61307be)))))) (q (q (q (q (q (w 0x1f141da86bf07be 0x182c1da86b68f8f 0x18ac1da85f88f93 0x17a407786a48c57) (w 0xfc41fb844a8f97 0x6760c1819c8f9b 0x5022c6c5350b19 0x126c35e47cf8e5a)) (q (w 0x12bc2aa47d18932 0x1b041c186a48aab 0x16142a247d38bd2 0x11c23ebc5670fab) (w 0x82a3ecc4330dfa 0x10d23edc2250352 0x15b42b047258e4a 0x15123efc4f90fbb))) (q (q (w 0x15722a2c4350e42 0x7cc10b47218b0a 0x1f8e13d802e8fc3 0x153a3f2c7d50af1) (w 0xbdc13547e78e42 0x1d542ae47e98526 0x1d562b384708abb 0x15fa3f5c7190acd)) (q (w 0x1fb62b5847b095a 0x122c20f84030fb1 0x1fbe3ce85688fb3 0x127a3f8c16d0299) (w 0x4269849f8aea 0x2042ce47f3831a 0x2143be47f58bfa 0x1fe62be855e8fef)))) (q (q (q (w 0x110c3fdc7210acd 0x157c2be853c8ffb 0x1ffe22b86148abf 0x1542387c70f0afd) (w 0x200e23e88018f3a 0x1da2402c4570889 0x15f427348078216 0x13f2405c4f71013)) (q (w 0x8942f344b38966 0x2036042877e89fb 0xf9e0c483f107cd 0x542407c7190af1) (w 0x86c3314811810a 0xf2c38284709027 0xb840f08438902b 0x11c240cc48b102f))) (q (q (w 0x1154241481b8806 0x16e41da85ca903b 0xe6e1cb839a903f 0x1c940e9482186e6) (w 0x123c245864b0dd6 0x1da41da86008e4b 0x1192315c62b002a 0x107440e48238632)) (q (w 0xed42fd48258882 0x1cc2d348278c96 0x1aec1da860e9053 0x155e2ab854a9057) (w 0x15f42a3482d89f6 0x82c4168416905f 0x20c61188486905b 0x82a419c3150611))))) (q (q (q (q (w 0x20d6255821d09ee 0x152241bc41d0911 0x110420d85610ada 0x20e625982068ac3) (w 0x151a41dc5551031 0x123c20d81d31012 0x202611882188a8f 0x2143be83b10ef1)) (q (w 0x1ae41d886aa8ef3 0x20f618e84888efb 0x20fe12a825706f1 0x205617084031029) (w 0x1dba420c45508dd 0x1dbe1eb83db071e 0x206a421c0850f7d 0x107c23e48458916))) (q (q (w 0x2126233844c908f 0xce413a835504d5 0x9d419d484b867a 0x107c21b484d86ae) (w 0x14fe2b6853e909f 0xcf2428c39104d5 0x9aa429c029005a 0x1d1419c8855862e)) (q (w 0xb416a4857856a 0xd5c1354859804a 0x9ec19e485b86aa 0x217e3fd846e90bb) (w 0x1112430c1e90405 0x218e22b846f0ff6 0xb54171885b0675 0x219e189826a90cb)))) (q (q (q (w 0x10d40e883f9082d 0x12bc2a784e70a96 0x13dc27d84b50956 0x89420f820b09ea) (w 0xfe60d4848f0916 0x20b2255c34708dd 0x7a410d44af891e 0x13d64128414896b)) (q (w 0x122c21c853b0801 0x52401582d48803 0x7841fc44f78f1a 0x1b24333864f0a97) (w 0x1b142d585eb0da6 0xb9c175826b0d9a 0xde4073811109ee 0xdcc1ca83930722))) (q (q (w 0xb54173878a89ef 0xde41b981490722 0x476173811c904b 0xe443c582891049) (w 0x18bc08e83d907b6 0x13dc003800d0022 0x5241bc44f782e6 0x152c343478b85aa)) (q (w 0x1a443418645104b 0x3fc1c9865d0bc6 0xde41b980e70222 0x1e2c34582eb0b42) (w 0xe3c1b9478b84a6 0x92227bc78b09ee 0xdcc1c9823b03ce 0x4440b9878d031e))))))) (q (q (q (q (q (q (w 0x2094345478b81fe 0xdcc1c986910d06 0x1e2c2d0865d0bc6 0x42c08880ff0f7e) (w 0x214041808101ce 0x5cc27b8751029a 0xbac04082d489ef 0x19d406a87aa8f17)) (q (w 0x19e633c83b70f1b 0x209631383b70ea5 0x2ac416c19d0405 0x21ae065814d10d3) (w 0x16f62e285bd0029 0xf6c436c2c9066d 0x424f850490df 0xdc019849f84b6))) (q (q (w 0x38407180b70166 0x1204233403382c6 0x2de43487a68167 0x1d440b9814d00a2) (w 0x3540a6416381aa 0x141603c814e8903 0x80a438c1a9095d 0x2143a8487383ea)) (q (w 0x58e0b180d310eb 0x21de1ed82b507ad 0x21e612f826506b2 0x21ee04180851049) (w 0xb9c1ed828905a9 0xc64217848285cf 0x1dd4171887d84d6 0xfe43b287730ee2)))) (q (q (q (w 0x1e2c16a85a303c2 0x197c2f282e704fa 0x543d6805901f6 0x53c07386790f0e) (w 0x1a74311817310f6 0x58c34f869b0c8e 0xa8c16287b28c47 0x1d4406886228f17)) (q (w 0x1ea2311c16310f6 0x7841fc866101a2 0x1d941d185a50bce 0xf5c3b8811d05d6) (w 0x53c073875107b6 0x1abc324817310f6 0x188c1db86ab0d5a 0x1d960b187870cf2))) (q (q (w 0x154c256856b1089 0x16940f084030872 0x192424582d705d6 0x188c1db86ab0d5e) (w 0xb52256c765067e 0x189c02c82e704fa 0xac3c582d484fb 0xedc256827d0006)) (q (w 0x21ec0a787510c46 0x9f60b1867902e6 0x9f4173c00510d5 0x32c0a6427d82e6) (w 0x5cc311c10b095b 0x7d410d467984fa 0x1e1e11682188ecb 0x21123b6c76d0319))))) (q (q (q (q (w 0xf5a3d6c3470fd6 0x120a3d9c3d9051a 0x18bc42447eb8632 0xe4c00a81870312) (w 0xf6c12b83110612 0x20c04284f707b2 0x58c0b982d10596 0x13da0b1c67904fa)) (q (w 0x1b22317c36f06da 0x199c36286cd0a96 0x1e54369864f0b56 0x13dc188811d0bd6) (w 0xf641eb82eb058a 0x444073862f0f1e 0x5cc0b1814f01fe 0xedc324416384fa))) (q (q (w 0xe0c23e427d8c8e 0xf9227bc48b083e 0xb841e443e587e2 0x18be04181508b57) (w 0x156233cc4490905 0xc7422545598a6a 0x21ee17e83751093 0xf1243fc393090d)) (q (w 0x220609e84c7898e 0x220e1bc82b106e9 0x22161dd80c70279 0x1322443c1f508a5) (w 0x1c4423748898afa 0x222e22b87118922 0x82a446c7130789 0x1d8607688850ec2)))) (q (q (q (w 0x1052447c44908c9 0xa2c01f4891883e 0x8fc09e40218042 0x2224291428b81ee) (w 0x8fc076813c9113 0xd4438384709127 0x5642db47078806 0x1d6c1e248958b22)) (q (w 0x1564299475b86ca 0x15660fa844c8a67 0x147628e87030789 0x1c0e19587990281) (w 0x147a3ccc79b0279 0x12422c6c4910b1a 0xe24446479b8b0e 0x15ec2be879a912f))) (q (q (w 0x223244dc4771133 0xd442df489d86fa 0x15ec2be8586913f 0x142e285825a8af7) (w 0x16fa450c4550e21 0x14ec1fe48a3868e 0x14d428f453b8866 0x12442bd847c8a3f)) (q (w 0x2296259858e8af7 0x10ca453c491041a 0x1954201870b0dfa 0x35c19c48a98ca2) (w 0x22b616b83d49157 0x1492457c2250411 0x1902292c56b0ada 0x15ae10e8225042a)))))) (q (q (q (q (q (w 0x64a458c33f066d 0x1ee230cc64f0c32 0x1c7438548b382e6 0x22de0fa87b8916b) (w 0x124245cc1730bf5 0x8c43dc47238e46 0x22f620183fc9177 0x83245fc7970655)) (q (w 0x5cc1ed48c181ee 0x23160b983d69187 0x96a461c8c3056a 0x119c22545098a12) (w 0x96c3b584de918f 0x160c2c2875489bf 0x149e29a85268b07 0x12422c2c11506f1))) (q (q (w 0x22d432a476b914a 0x3440a848a58ca2 0x8263b582089193 0x1dae32888bd0ca9) (w 0x232e23083a10905 0x23361ec831707b5 0x1242467c7730905 0x230c45b45838b06)) (q (w 0x234e46185fa91a3 0x148c1b288d581de 0x234424885870afa 0x148e1d385df06f6) (w 0xf9a2c3c2310911 0x6241f243e784b2 0x7e60c381f887cb 0x1192183c257060d)))) (q (q (q (w 0x95c185446587ee 0x6be0c281ae8617 0xc220d8c1850361 0xfdc231430984ae) (w 0x119e1fb846688c7 0x10ba151c2550545 0xfcc208442f87ea 0xfd61fa842c87e7)) (q (w 0x210a208c7790e71 0x95c419442d8106 0x208e1fb88228ef3 0x2ca419c3f7111d) (w 0x126438540b3863a 0x93612682988e17 0x7ba0f8c17f03e1 0x5f40d541ef82fe))) (q (q (w 0x66e0bd819a8357 0x9c2139c24b04e5 0x6041f142718496 0xf860c083e08533) (w 0xa2a1f1c77f0f81 0x1274399428b8772 0x1d0e24c87428e67 0x16aa38bc4990e2d)) (q (w 0x5fc39e45ab893a 0x1dfe3d588568e7b 0x1d82421c7ab1095 0xec444e4761847e) (w 0x1d6e1d8875a9097 0x64a24dc49b0e0d 0x5741454007800e 0x205624e88148e0f))))) (q (q (q (q (w 0x2252c4a50001 0x128400044a7894e 0x625180008943 0x632251c4d30319) (w 0x135c0c644d389aa 0x63626c818c89ab 0x96a0d2c4e10349 0x163c248425b8a0e)) (q (w 0x12462c5849089af 0x12f2261c57d0985 0x15b40d244bd8ada 0x12fe29a84be834b) (w 0x130225dc5030975 0x140c26244c18a06 0x13662ba84e2898b 0x1282270c5770a25))) (q (q (w 0x15dc12d44a18aee 0x62b2800084b7 0x1352269c56509a5 0x14a428744d58a9a) (w 0x129629484a489c7 0x129a281c5290a11 0x60c00a44a78a02 0x6260c480148307)) (q (w 0x520c2c1850029 0x63c00a4187830e 0x14062fc8014831f 0x52283c6330029) (w 0x18ec00a45098c7a 0x144e2ee80148a1f 0x52294c6370029 0x340c940158b32)))) (q (q (q (w 0x460088192801b 0xa620c9c61f0325 0x9441f0429984a2 0xa661f4829887c3) (w 0x1e221f0c3e907c1 0x9641f245358d02 0x159618a88328a9b 0x622059c3f70165)) (q (w 0x1a040c9418984b2 0x140630085008327 0x1422283c6830a0d 0x1a2c28745098d1e) (w 0x144e2f185128a1f 0x52294c6870a51 0x8f43ed40158b42 0x95612a878a8adb))) (q (q (w 0x212a2bac1570ec1 0x8c410b4577892e 0x162e057882c8afb 0x22a22c7c0050152) (w 0x194c32a841f1146 0x22ca2ccc49305ae 0x166432345a183ea 0xc741ea865910da)) (q (w 0x112c22a831908c2 0x19622eec64507ca 0x10cc20e841f119e 0x194c32786450806) (w 0x12442aa85e38caa 0x1914327826b062a 0x126432a45f98ca2 0xb5c2d085f90c3f)))))))) (q (q (q (q (q (q (q (w 0x9f41ea83d7089a 0xc4c17c8311062a 0x193c13583e50bba 0x3c445745dd8c8a) (w 0x18ce06a88b68bf3 0x18de32283e50895 0xf5231dc0d50bf5 0xdcc18c863d858a)) (q (w 0x177417e838f0896 0x19141f2864f04d6 0x1a0621681508bbb 0x22dc0fb83590c66) (w 0xf9422888d10b42 0x18ce2ee82650c8a 0x1132341c0af0899 0x1a0445b468791a2))) (q (q (w 0x1a1c198844d0b42 0x19141f28683060e 0x18ce2ee863304ca 0x1a060068007030d) (w 0x178a341c683060d 0xe9c1ec85e385ae 0x15543af85f90bbe 0x22e2343c4910f36)) (q (w 0x95443247618772 0xee42fd862f085a 0x1e26324864f0c8a 0xe9446782b707b1) (w 0x7d432086870cb2 0x21dc19783310f12 0x7a4324864f0c8a 0x1a1e13280af060e)))) (q (q (q (w 0x15542f1852307a9 0xee446945238922 0xb52291c2ed0a46 0x4fc1b4806d052a) (w 0x7d432088b901ee 0x55439584cf0a4e 0x148c19783d30ec2 0x113405783070d0e)) (q (w 0x1774132864507ca 0xbb432886330c92 0xf521e9c61f0c6e 0x231c1d2852385c6) (w 0x19141f282650c9e 0xb8c1ec45e38bba 0x1d8445245a18b42 0x18ce1ec833f0c92))) (q (q (w 0x231c1d285a105c6 0x19141f2864f08a6 0x178c22a85dd04ca 0x102c3b645a187a6) (w 0x1dcc23344098812 0x14054882c8817 0x18de46a85de8bc7 0x15ac10b80570231)) (q (w 0x15e423d821d1186 0x178c31b83650a42 0xe9c3b985df0cb2 0x21dc45983d506f6) (w 0x1154324864f0c8a 0xb8c247844905da 0x15ae2ee83d30b42 0x102e32786450815))))) (q (q (q (q (w 0x5cc0018119042d 0x80c0ce824502ee 0x22cc2f183590662 0x6c22f1c40b07b2) (w 0x86c0ddc2170376 0x15aa31bc00b015a 0x177413282e30bc6 0x15ae1e985a10892)) (q (w 0x148c205c2650815 0x10da291c5dd07a6 0x102c31945a18e46 0x1154291856b05c6) (w 0x13ca1e9c5dd07a6 0x187c1e9440b894a 0x4b40b9811687a7 0x193c4638489041e))) (q (q (w 0x22e2096c4530156 0x148e39584cf110a 0xacc157812d07b1 0xf944418373053e) (w 0x4b61c882650c8a 0x994171835907a9 0x177409682ff0722 0x8c443f412d87a6)) (q (w 0xabe4188658853f 0x114a1e9c3131091 0x17ea2b5c44d062a 0x1dd443e45dd827e) (w 0x22442ab84908bc7 0x922319c6530caa 0x2a41834687846a 0x1e2602981b08ec3)))) (q (q (q (w 0x22122acc4550ab1 0x16fc2ef878b81de 0x15ea3edc15502ee 0x15ee3298655083e) (w 0x22fa419c0d10f7d 0x1682424c4cb068e 0x144043484b883e 0x17ec44285be810f)) (q (w 0xbb41ba485782e6 0x1d92432c32b01ce 0x11da0ddc1f50376 0xf7c20f84410aba) (w 0xbcc329855d88ae 0x4f243ec6550ca2 0x191a441c72b099e 0xc5c1bd887d10de))) (q (q (w 0x19241d086590626 0x1914327826b071e 0x21f61e8812d0cae 0xd1c1b285250e15) (w 0x1e7429e452585e6 0xf7c20f876b08ee 0x191c19b826d0ca6 0x17ec2df80ef0a4a)) (q (w 0xc4c18b837b02e6 0xe3c32483a30bbe 0x1964096865708ae 0x1914327826b0742) (w 0xc5c1ed86550ca2 0x1496322864f04d6 0x9f41dc863b1085 0xe3c32483130a4a)))))) (q (q (q (q (q (w 0x1496322864f04d6 0xcaa31dc76306c9 0xd1c06383650a36 0x21f4292451b85e6) (w 0x221444483648a4b 0x5cc2fd85bf01de 0x18ec23d476382aa 0x1db231dc22501e2)) (q (w 0x14941eb476b881e 0xcac28c875490fb 0xd1c0b985fb018e 0x194420182f30b7e) (w 0x1d5632a812d0cae 0x121a2aec3830ab9 0x177c2ae86591176 0xbb418a80d502ee))) (q (q (w 0xb2432883370676 0x195c1ea87550c8e 0x1914327826b025a 0x17ea2aec6550a4a) (w 0x133c3aac1730fb6 0x2fc19d48898e56 0x17ec077813d0592 0x5540bb81730bbe)) (q (w 0x1494444864707aa 0x21f42ae872b099e 0x31c424455d8ca6 0x5cc2fd82f30fb6) (w 0x107c45447db8b7e 0x194c2f1865908ae 0x4b432b83d905ae 0x193c19f86550a4a)))) (q (q (q (w 0xaba2f1c55d0c8a 0x17ec077851b0706 0x1fb423742af82e6 0x177c15788b28a37) (w 0x16fc2f187db02ee 0x15741aa83190c8e 0x1494322864f04d6 0x1102157c12d0cae)) (q (w 0x574381455d88aa 0xcda2f1c347018e 0x1c0e17b8373059a 0x1662162c2c506e5) (w 0x714217459988ae 0x196443f87db8906 0x191c16283150b32 0x4b432b83d50e06))) (q (q (w 0x1494322864f04d6 0x1c0e03e81508b33 0x166418882c507b1 0x1494322864f04d6) (w 0x1c2c3eb88908fdb 0x19443ebc45707be 0xa5432a86570ca6 0xa7c32c484986e6)) (q (w 0xc643f688b31092 0x4b42cc833f0622 0x1494322864f04d6 0x1efa14fc2af0c92) (w 0x16419c88ab014a 0x166617b837306ea 0x1494322864f04d6 0x135c26888568fdb))))) (q (q (q (q (w 0x21260aa837501ce 0x22e4063858d0655 0x228c42482ed0b7e 0x14941eb87ed0c8e) (w 0x163614f82af0c92 0x22123f6c2d707b1 0x20cc3a8484982ba 0x166c42485fb0216)) (q (w 0x13441ec82eb058e 0xdd402c80e709ae 0x55429142c786e6 0x16fc1ba80e7058e) (w 0x16341aa83110c8e 0x9ac1578649053e 0xa7e29286450c9e 0x19241dc88c50bf5))) (q (q (w 0x5cc2cc87b4855f 0x1d42157c2af07ae 0x1efc21687b501a2 0x1ed41ba87bb0216) (w 0xabc1aa831104fa 0x1914327826b053e 0xe0c31d427d8a4a 0x10a4213876c853f)) (q (w 0xb1e3918432855f 0xd92214c2ed0671 0xcf2291c0ef0706 0x11942414525804e) (w 0xd7e1af84408b1b 0x16662c683170fd5 0xc2a31dc41f08ed 0x1c8e19d83370152)))) (q (q (q (w 0x1fae23082f90895 0x16fa419c1750491 0xbb4225485782ca 0x222c32b487d8656) (w 0x223e12f835a9113 0x105244ec28906b5 0xeba153c2ab054e 0x115c31d42ab820a)) (q (w 0x1efe01187be875f 0x228e10d82330361 0x15f2454c1f5089d 0x9e4135457d83ea) (w 0xddc056830884f3 0x22e619f8710915f 0x18da45dc0c70f9d 0x109c2194637815e))) (q (q (w 0x9841438722884f 0x10a605f8428850f 0x222619f88890cb1 0x186245fc46510fd) (w 0xe6413548c583ca 0xf1c3954399873a 0xf1e07f87f0873b 0x53c05480550f7d)) (q (w 0x3fc1e3837506ee 0x1efe036814e878f 0xddc176829509e9 0x7e410144f586ea) (w 0xc5c15a86f08fe3 0x22be45783728de3 0x23604680dd0281 0x37625184d90355))))))) (q (q (q (q (q (q (w 0x6ae2c487dd0881 0x1366130826504f9 0x4da467c30508a5 0x7d410b48d1837e) (w 0x23560bb83ac91a7 0x1772341c6830895 0x10da2eec06d085a 0x9d439148d78a66)) (q (w 0x115c23d48d984c2 0x2376161837291b7 0x1952382c7050789 0x194438685671036) (w 0x237e12d850c9037 0x1a0a470c2370c31 0x100c2c148e388aa 0x239e2ac864091cb))) (q (q (w 0x1cac22a851f10f9 0x33c19c487d914a 0x67443948e98606 0x23b6100845091d7) (w 0xc2a477c2b110cd 0x227c40d48f18622 0x42c2fd48f38c96 0x1b407385dd027e)) (q (w 0x23d615b826a8bbb 0x10ba47bc4551149 0x14cc21c48f984ca 0x190247dc2e10b56) (w 0x1ddc073820f0412 0x8740e281e9085e 0x23dc2418487089a 0xbcc19548f787ca)))) (q (q (q (w 0xca6179832891fb 0x23fe13a8303066d 0x1d8a07cc0f90959 0x23541ea476385e6) (w 0xd7c31948d587b6 0x19541ef8457075e 0x1e742c487dd0c92 0x196432986510f36)) (q (w 0xd5c47188a486bf 0x19141f284d9067e 0xd7c32b8633825a 0x4b412f88d511e6) (w 0x136408e835f0cae 0xd7e322864f11e6 0x22241ea837b075d 0x47432b879b0f3a))) (q (q (w 0x191432788f309b2 0x222632c86550ca6 0x31c2fd842d0ea1 0x16fc182887d017e) (w 0xcfc1ab88c70c8e 0x19141f284d90c9e 0x23cc444812d06be 0x8944738476860b)) (q (w 0x177c3cd857b0f3a 0xc141ea837b072a 0x195420f835f1112 0x47432c865307ca) (w 0x191432788f309b2 0xd7e19f881a860b 0x2364323876311e5 0x1dcc1bd83db0c92))))) (q (q (q (q (w 0xf541d485df0cae 0x193c26c811d06be 0xd7e18288f30c8a 0x17ea2bdc8f30c66) (w 0xa5407782d5085a 0xcdc176836306ca 0x191a319c27511fe 0x134429386330eaa)) (q (w 0xea42ef84d70e56 0x15ec1ed83d506f6 0x191432784d9023a 0xd7c09683050c92) (w 0x71445f435f91e6 0x149e1c9858d085e 0xb5426b84d10bb9 0x1ddc4578373065e))) (q (q (w 0x5541ea85270536 0xc141af839307b2 0x191432784d9023a 0xf5419f88f711e6) (w 0x474182835f0726 0x193c32288f309b2 0xd7e15d8484860b 0xc12293c4b30415)) (q (w 0x238412443058c3e 0x17760e084848af7 0x16aa30fc8b70cad 0x1ee2319c2e111ae) (w 0x19242ef822f078e 0xf1e1bd837d0712 0x110422182f103dd 0x128c29c84f107c2)))) (q (q (q (w 0x166a178c2af0952 0x1ccc1f0c61903ca 0x8d430c44a38b7e 0x123422b851a89e3) (w 0x8ac1c3847c8a37 0x12a415784ff0a16 0x117c22e81b309aa 0x11bc30c840f081a)) (q (w 0x14bc3ce86fb08e2 0x17ec2d5823f0a5a 0x4840ba816d0b36 0x123430b86430c9a) (w 0xbc2090c155060a 0x89c112840f081a 0x11dc235870b0452 0x123422b847b075e))) (q (q (w 0x14b43ce852b0e42 0xd92114c52f0df6 0x100c328422b81e2 0x14bc37d847105e3) (w 0xf821c3c305091a 0x9241c383c305c2 0xf121e1c305091a 0x13c42ef838710ae)) (q (w 0xf0e182848d0786 0xf1c12483870945 0x227c32a83050786 0x12341c383c48787) (w 0xf0c0aa8655060a 0x177a1c3c6590c96 0x19541c383890242 0xd4432c864b0786)))))) (q (q (q (q (q (w 0x60a090c64b0b7e 0xde2014c0290152 0x60e180833d059e 0xaba167c22508f9) (w 0x1cf2157c40d081e 0xdfc3ad43878142 0xc64188844a8787 0x1ec21e3c26b0633)) (q (w 0x21421f0c32905e6 0x2b41b944a3862e 0x5bc0a744d586ee 0xac3db416f81fa) (w 0xc443b0402b8512 0x13fe17583d889e3 0x24a343c1e50d0d 0x2ac10a40938042))) (q (q (w 0x3c42b647338432 0x3bc1dc813e8eab 0x1d8e028862a8ec3 0x18523d8c8610419) (w 0x158c4278441103a 0x111a2b1c48b0ab6 0x206e2a7872110c2 0x216403f85951032)) (q (w 0x1f1c380840305aa 0x181c30887c3104e 0xbdc176827b0676 0x1ce442e82ff0c26) (w 0x874105481d8f82 0x123c2b184890966 0xcf43bf88dc8ac7 0xdcc18b886c8eff)))) (q (q (q (w 0x1ce4300826b05ee 0x18aa428c7c90f82 0xdd4052885781ae 0xa8416183370de2) (w 0x9ac17b877f10a2 0x1ce43e086010f92 0x18aa161c2e505d2 0xefc29d477f814a)) (q (w 0x122c1ef87ff0e2e 0xdcc39c43bf8806 0x214611288708a77 0x9ec42e802305a9) (w 0x114c3e3885090c3 0x1ce408980ab0bfa 0x203c423486d81ce 0x17f42b6c2250ada))) (q (q (w 0xf94436862b022a 0x180439c848b083e 0x20ac436c0e70f86 0xdec1cc85db06f2) (w 0x208430a88270a76 0x184430087390f92 0x14ee3e082c310c2 0xb5403d877f06f1)) (q (w 0x218429d8275067a 0x14ee16187390f82 0x152424387dd0ab9 0x105c30a855d843a) (w 0x10740d48851095e 0x41416085fd0bb6 0xbb4073836d022a 0x185420f83be8eff))))) (q (q (q (q (w 0x1f1c031877f0eee 0x9d413588271056 0x1f2403d82d504da 0xb0c3e186070c02) (w 0xbfc30982f70c22 0x18e3e087390a76 0x1dfe13d807f05a9 0x1f0439c83010a75)) (q (w 0x14ec031862a8a77 0x18e16187c10efe 0x215a161c39b06e9 0xcf429dc7c1019e) (w 0x1ce403182a110af 0x13d2438c7c104ea 0x1f8a27ac82f0ff2 0x100c1ff81950a76))) (q (q (w 0x1f0c3e384f50a7a 0x18ac309807f0076 0xc041b882ff06d6 0x1ce415087c110e2) (w 0xee30880631056 0xa8442bc8570f81 0x159c42248718e72 0x1f1c20183fd0de6)) (q (w 0xce419f83e50fd6 0x21f639c87c105ee 0x9ec31580a50c1a 0xbdc1ba887104da) (w 0x1f2401d826b0736 0xa8414d86010f82 0xee308873900c6 0x114c1dfc3bf0c25)))) (q (q (q (w 0xc0430a841f0156 0x222443d83be9113 0x1f0c1f2862b04d6 0x1f24136827b04ea) (w 0xa6c30386010f82 0x185420f87390542 0x18c41586110076 0xbfc43d88c6877f)) (q (w 0x18541a887d70c26 0x152429f83fe9113 0x229629d833a913f 0x1f241f28889103d) (w 0xa5430386010f82 0x1844031882b0e72 0xdc4438403b8076 0x18c1df87c30076))) (q (q (w 0xc5c155403b8e72 0x215c150837306f2 0x18e3e083370e72 0x1bc416a8861010d) (w 0x21e19b837306f2 0x1f043e480630536 0x18e01d86010e72 0xdec1cc886d0bb5)) (q (w 0xdcc1bc8611104e 0x185430087390f92 0x18c13a827b1056 0x18e03182cd0f82) (w 0x100c22087e70865 0x1102155c48b0ffe 0x107c15543bf8abe 0x184c3e3861105c2))))))))) (q (q (q (q (q (q (q (q (w 0x20ac03182ed05fe 0x165430387390f82 0x2062031c6150076 0x134c28a42ab8806) (w 0x1084211824d03fa 0x106c2208447032e 0x1f5439081d1082e 0x123c2ad854f09de)) (q (w 0x17f40d482ab09a7 0x14560f086090bee 0x111a2afc201042d 0x134c39081a7096a) (w 0x17dc20188190a9e 0x12d60f086130c12 0x134e20e84d3086d 0xd741b684b50a29))) (q (q (w 0x12d617f861305da 0x17f40d484d30ac5 0x12d41bb80e7022a 0x17dc1ae848b0082) (w 0xbfc30982ed0c12 0x207225ac1e105c2 0x209c25a862b01ae 0xec2ca86070c22)) (q (w 0xbfc3e383011056 0x12d603187c10e72 0x15840d482310bf9 0x1074241848908aa) (w 0x122c17081e1086e 0x209c27a85510c22 0x12d414a837106d6 0xbb417f86130f8e)))) (q (q (q (w 0xec2ca86070f82 0x12d6031882b0e72 0x9d429d887d04d5 0xdcc14d887104da) (w 0x1ce43e087c90f76 0x184425a860100c6 0x100c41d853089a7 0xcdc0b3833f0796)) (q (w 0xe6c1cf82750bb6 0x184417084d306f6 0x1ce43e087c90916 0xec2ca86070c02) (w 0xee41384b500c6 0xa619b80290675 0x18aa01dc03b0c19 0x15b433181150226))) (q (q (w 0x39c1bd83990bd2 0x20841bc83730d82 0xcf442e8275059a 0x1ce43e087c90916) (w 0xec1da86bd0cfa 0x22aa031c82b104e 0x45431588610de2 0x1f043e4836f014a)) (q (w 0xec1da867d0e72 0xa8429d44b580c6 0x134e031873906f2 0x218427ac07b0c55) (w 0xccc378808705aa 0xed433e87c10f92 0xdbc03180a50076 0x1b02043c4d30e72))))) (q (q (q (q (w 0xe641cd85e90ada 0x198c043833704ea 0x1f24245837b096a 0x1af433e87390f82) (w 0x20ac413803b076a 0x14ea043c4d301ce 0x1ce403180870f76 0x107c2cc86c080c7)) (q (w 0x1fec2204087883a 0x206c21a43998e16 0xadc42c877f0dd6 0x163424381c5085e) (w 0xe6422a84570d82 0xbb424586f5010e 0xec1da86bf05ee 0x20ac1b88331067e))) (q (q (w 0x1ce403182ff0f8e 0x105a1ccc7c30f82 0x155c21a83ff0396 0x72e24585550a82) (w 0x139c25ac8350911 0x1cc1fc81d30d82 0xadc17285a70dd6 0x17a414681a904d6)) (q (w 0x45408282d50cc6 0x20ac1cc862b00a2 0x1f2424787c3104e 0xc0401d83b50cfa) (w 0x39c3e0832f05ee 0xe6639c806306e2 0xe6439c82d106ed 0x10540ca889e89a7)))) (q (q (q (w 0xa4437a8087005e 0xa6c150826b0c56 0x1f1c2698377052a 0x1f241cc882b0f86) (w 0xc0401d83b50cfa 0xcbc39c82f705fe 0x1af403187c10662 0x1b02017c03b076a)) (q (w 0x87420e8455090a 0x82c20b8441109e 0x1d7c41787f90a9e 0x6a40e984e709ca) (w 0x1afc176848f0916 0x1f0439c806305fe 0x14ea043c03b076a 0x1cc0438663022a))) (q (q (w 0xba4043c5a70dd6 0xec1da873905ae 0x9d419d80e7104e 0x8c3b143998f82) (w 0xcec1cc84d385aa 0x1ce4031830104ea 0xcd426943998f82 0x1f0439c80630602)) (q (w 0x12bc2ae86c089a7 0x10740d48851082e 0x41416086630bd2 0x9ec315804d022a) (w 0xc0417684d30676 0x9ac07388270d7e 0x20ac17f87c70732 0xbc1bb86bd0f86)))))) (q (q (q (q (q (w 0x1ce43e0806305ee 0xec1da867d0f92 0xb94043833a895f 0x9ac25782d70592) (w 0x20ac07387c70732 0xddc35e87c3104e 0xec1da867d0f92 0x1f0403182f705fe)) (q (w 0x2292043c02f0e72 0xa6c150826b04ea 0x19f43e4802f010e 0x1f0439c806305ee) (w 0x1af2017c03b076a 0x21e01d83b50dea 0x69c0d481e91025 0x1fe40eb8399888e))) (q (q (w 0xffc2a1853d09de 0xdb435f82ed091e 0xed43e3882b005e 0x1ce403182ff0076) (w 0x198a257c7c30f82 0x1ec10d86eb0e76 0x7a4398853b00a6 0x14f427787f9088e)) (q (w 0x1afc176848f0a86 0x1f1c415802f06da 0x1f0439c806305fe 0xed435e806d0f86) (w 0x198a269c8270076 0xdb40d381a91012 0xbc39c80631056 0x13d228ac03b076a)))) (q (q (q (w 0x1ce4031830100fe 0x2e409344f58f82 0x12a42618047008a 0x108c273824d04b6) (w 0x5640e985470552 0x13d42d386eb0e4a 0x143428884e10a2a 0x66426983fd04e2)) (q (w 0x209c04384af032e 0x17a416a806d0d7a 0xe6c1cf827f04ea 0xd7426d87c9091e) (w 0xdec31486b50cf6 0xed433e87c71056 0xdac3e182ff0076 0x1f0439c8063005e))) (q (q (w 0x21e0e58580808b 0x1af437a841f075e 0xdec35f848b104e 0x1f0c17f87c71056) (w 0x1f0439c8063005e 0xec1da80450d82 0x122c37a8438808b 0xba435e86eb05ae)) (q (w 0xbc02282b504d6 0x1f2439c806305ee 0x1f0401d83b50cfa 0x1c841cc81d28173) (w 0x2e42ad854f09de 0x1cc3e1882b0f8e 0xbb424788270dd6 0x1af41b682ff0d7e))))) (q (q (q (q (w 0xad413582e90b4e 0x1f0403182f7005e 0x11433e87c90e72 0x17a2017c03b076a) (w 0x23c419d403b82da 0x18e0538186808b 0x114a053c6fb08d9 0x200442340b985fe)) (q (w 0x9fe1a88814824f 0x21a215ac4c10ae5 0x5440a68411010a 0xe6639a802f01aa) (w 0x9ec42e83110675 0xed608788068737 0xbc25687f7029d 0x130e04288c8895f))) (q (q (w 0xe6401784af076a 0x74c4058206895f 0x136e3d383e289a7 0xf8a066c0cd0299) (w 0xbc0a480d5095a 0x136a0a4c02f010a 0x52401780850106 0x52601783990c46)) (q (w 0x136e0a48151005d 0x1d4a270c10f029d 0xe6401784e101a2 0x136c0a484af0766) (w 0xe7e1cf81348293 0xbc26d80d50291 0x5261cc802f0c46 0x1e9a1ccc0d502a1)))) (q (q (q (w 0x1fc2257c10f0216 0x43421d84db833a 0x5240a184af0f42 0x12d43c944f5805e) (w 0x7840e883f909ce 0x9ac15b82e50b4a 0xb5417c86f10e8a 0x39c247833d0676)) (q (w 0x52401781430f56 0x12d632481a90f22 0x100c17081e10801 0x52401781710b4a) (w 0x1692200c3b10c92 0x14460f0850d82e2 0x15540b888190b49 0x7a410684fb0a2b))) (q (q (w 0x50c073848f0406 0x654200453b8762 0x6a40a4802f0a76 0x9b420183b10c92) (w 0x10061d8877d0d5e 0x9ac10182b70cf1 0x12d43788745032a 0x1fac19e833b05aa)) (q (w 0x14441fc87930802 0x1ab41f286af0efa 0x179c33084f50d62 0x1eac07383b10c92) (w 0x43402c80fb0f22 0x5240a184af0f42 0xbe438042b7805e 0x50c19e833b05aa))))))) (q (q (q (q (q (q (w 0x121a200c149005e 0x524224824506be 0xcfc22a870a86bf 0x9ac1af83390896) (w 0xbc0a187ab0fd6 0x13da1afc6bd0292 0x9d41af44b5844a 0x50c3d583e50802)) (q (w 0x13e437d8149005e 0x6a424781e9041a 0x12d436080e70c96 0x7a410687190af2) (w 0x39c24784db105a 0x17a435280590f22 0x192c0d486bd01f6 0x1e8408682b70cc6))) (q (q (w 0xbc0a48143095e 0xbc0b886ea86bf 0xd7c35d44018292 0x65c3f942b7856e) (w 0xadc3be435f8332 0xbc0a48143095e 0x524017814310d2 0x213c29983ca856f)) (q (w 0x12bc170850c895f 0xec40aa848b0712 0x12bc0b685e6895f 0xeaa257c3b10a22) (w 0x12d624384850576 0x15ba107c44d041e 0x1154201870b0a2a 0x1e4c0b6811f041e)))) (q (q (q (w 0xf94357877d095e 0x1eac18586490d5a 0x21741cd80050006 0xadc13d833b067e) (w 0xec40a4802f0286 0x82c3ef84408763 0x13d61ef8440895f 0xdc416a874506b5)) (q (w 0x9ec19d885d0762 0xbc0a182b70736 0x7842ce43b18292 0x87422a84ae89ef) (w 0x12be24784890906 0x52401783f90075 0xba01dc64b0802 0x12ba286c14902da))) (q (q (w 0xb541ef874511ea 0xbfc1b8836d0d7e 0xec360850d023e 0xc07386630352) (w 0x2174176839b000a 0x1af435d864b04f6 0x50c3d586b70d72 0xec415b8149005e)) (q (w 0xa8c15885868077 0x10d416b841d05aa 0x1c2c2b785550872 0x122c10784550dea) (w 0x3f408884010d72 0x223c151420f805e 0x1e742ac847686e3 0xb5416b884f0aa2))))) (q (q (q (q (w 0x1b043e9841f06e2 0x44407e830b041e 0xf9435e84010076 0xcec19f83b10d76) (w 0x1413d839b10ba 0x50c3d582b70006 0xee0a4802f0916 0x83e12588df04e1)) (q (w 0x1fe4222427180e2 0xdc627781d0856f 0xee017803b0e7d 0xec612883e90fe5) (w 0x600084b900bd 0x1760de81c700b9 0x17e26d80250fe1 0x71e22c845b0ed9))) (q (q (w 0x1042257c48f09a5 0xb4c19e80850b16 0x524017803b028e 0x10440c187a68823) (w 0x20c0a48147028a 0xee017803b010a 0x20b20a3c35b0671 0xec3c1418383e6)) (q (w 0x42c05481528823 0x13942a782aa8217 0x1a7434d81a903a6 0x1e8c0f083b3091e) (w 0xc2225cc4110076 0xddc08583970afa 0x1cd4017811106f2 0x344031410b8076)))) (q (q (q (w 0xe5e33a8231042e 0x134e06880cb0ea5 0x54c08582a1072d 0xec39a802f0222) (w 0x213c10e88028217 0x7d434e8217083e 0xddc1bd83130612 0x32c26982a10b0a)) (q (w 0x4440a9810b0d46 0x1cd4017848b0972 0x10440f083b30076 0x163c1bc410b85c2) (w 0x12e60a282d1072f 0xf8a286c8a3042d 0xbc08580850972 0x42e01d87350292))) (q (q (w 0x42c25cc1710b45 0xecc01d8149005e 0xc2418983768217 0x49c42745118b0a) (w 0x85c10e82310d46 0xdec189830903ea 0x134c150858506ee 0x168c17081110196)) (q (w 0x1a740a4848b02e2 0x42c03681530766 0xec39a802f0222 0x12e60f084b8824f) (w 0xddc1bd827f0d35 0x1cd40aa84d30542 0x5240b885a30b8e 0x1b40a9803b0766)))))) (q (q (q (q (q (w 0xf2a085c02f0216 0x12a428583850696 0x10dc20384050842 0x13943ab854f1032) (w 0x88c39881d109da 0x83410581e9043e 0x19cc310848f0916 0x6a417083b30d2e)) (q (w 0x13ec2aa82aa84ff 0x1a741d9869b04fe 0x168c08580e70286 0x5b40b885e50b8e) (w 0x12e409387a302aa 0xbc0a484110766 0x264252410b8076 0x2240c6803301ca))) (q (q (w 0x1c403781970842 0x74c0e884350872 0x15bc27784c10aaa 0x123c24588450ae6) (w 0x10440aa83470806 0x100431486b50cf6 0x172c0b685e90d2a 0x1aec0a481710b4e)) (q (w 0x42c01d802f0d72 0x88c35d81a90067 0xbc0b685e9043e 0x26608584110292) (w 0x514042839707c5 0xbc01d87350292 0x10440d486ba824f 0xb4409342238216)))) (q (q (q (w 0x11541a3870a824f 0x1534184844d04ff 0xddc1bc83130d72 0x34406587690542) (w 0x82c073812702a6 0x139c274875f0df6 0x123c25781d303d2 0x1a5420084110e6a)) (q (w 0xbc2e580990076 0x382093c2230216 0x1bd41a3846b056a 0x1a540aa848b016a) (w 0x172c0b685e90076 0xaae0858149005e 0x1adc00681b30065 0x113422a82ab0216))) (q (q (w 0xce2a6822303d2 0x1cd40d7806b0f01 0x9fc242406b8076 0x1ddc035823700ba) (w 0x1bec2bc88470d82 0xcc10384f90e32 0x1da41bd83130612 0x344065837706f2)) (q (w 0x123c24580bf0286 0x26410286950e6a 0xbc2e5817102da 0x49c03682230292) (w 0x42c01d86b90d76 0x39c3d6820a8067 0x123c35c803302a6 0x172c04c803b0d2a))))) (q (q (q (q (w 0x1b4111810b005e 0x2d40724033824e 0x28421180890762 0x106c20c8439032e) (w 0x15540e882070416 0x13bc26084b30faa 0x21142b985670ade 0x1aec35c86f5068e)) (q (w 0x1c40378033052a 0x172c2d38223024e 0x122c0b681710bd2 0x5240aa802f091e) (w 0x1a5420086290822 0xce04c803b0216 0x54a02ec7ef08f1 0x4440f98201101a))) (q (q (w 0x1ae01d8735005e 0x1ac044c245042d 0x1e8c01781110292 0xbe01d87350066) (w 0xec34f83b30d79 0x10ac244402f805e 0x34406588248067 0x1c3c1d7403b8eb2)) (q (w 0x2660e4800c80d7 0xba085c41f08f1 0x50e3ac812782c6 0x52625084dd0335) (w 0x110a0b1c2890f6d 0x3b42f8422387be 0x135a13fc66d0c22 0x4e430f42ab9072)))) (q (q (q (w 0x1c28442b58482 0x18721a5c6cf001a 0xe5e333800d000e 0xe5a1d8c3430eb5) (w 0xc4c18543978022 0x34280431386da 0x182c008860b000e 0x121418e84648767)) (q (w 0x1ff423643cb8912 0x184c3e287ff07c7 0x100624681e903ea 0x176246805d08d9) (w 0x11543ff844d0c25 0x100410a821d00ba 0x100c3078615083e 0x11342b5846680bb))) (q (q (w 0x1016382846e8803 0xec624682f30761 0x6c2203c83d08c9 0x6f421744118e9e) (w 0x99418e84890847 0x101c231431d8822 0xdf41bf85f4880f 0x434084876888c7)) (q (w 0x6e412444a18cc6 0x192c11e84a0895f 0x12340f086328973 0x35405b44dd891e) (w 0x17040b285e0816f 0xf0e24683c289cf 0x19b2274c3510b6d 0x16741a8837f102a)))))))) (q (q (q (q (q (q (q (w 0x17042f086610cd2 0xd4440a865489db 0x16fc2cd865106fe 0x13b411e86490bbe) (w 0x3ec0b887510972 0x1440a88155021e 0xf0a05bc0d5016e 0x16fc325835101e2)) (q (w 0x43e11e86490bbe 0xcf225cc2e10935 0x10b441680af05a6 0x19b2276c0d5047a) (w 0x123c33484f98972 0x13b42e086630b3a 0x5340aa817302e2 0x2de06a80b70e7e))) (q (q (w 0x5c433184f90b39 0x19a42e0848f02e6 0xbfc08744ed82aa 0x5b40b9885d05da) (w 0x3543f8815509da 0x12e2087c0b7000a 0x192c32a84b982d2 0x13e62df859b0ca2)) (q (w 0x35405b810f1021 0x5c411e84f8821f 0x940a8875109da 0x2dc06a848f021e) (w 0x12a429c8298816f 0xf6415c8136821f 0x4240664299874e 0x214c0168044819b)))) (q (q (q (w 0xae606a87a6808b 0x1e9a17dc2fb04d5 0x1f606a807900fa 0x434276c0850f4d) (w 0x1456088821889f7 0x14ce069802702a5 0x97c132830b028d 0x4340d68218828f)) (q (w 0x91405b80d50f4e 0x189c354800c8a73 0x614029873e8a77 0x1ea429d883f0a2a) (w 0x1d94185453b816e 0x1cfc1ad80530672 0x34086826304d2 0xd740b980d50f4e))) (q (q (w 0x91405b85390a76 0x9a408487e084d3 0x1002134c245016e 0x14e60fa835d8a9a) (w 0x118c2f383890d65 0x14ee22b86de88c7 0x14f62da84570b65 0x1016247848d0809)) (q (w 0xc2a2a0c35108ae 0x2141cd873f0222 0x1405b853910ba 0x121a2a1c26901a6) (w 0xa24411835b062e 0x214c455833d10e6 0x1c0de8586862f 0x97c13182150756))))) (q (q (q (q (w 0xc44185835b03ea 0x15942434263800a 0xb443982030626 0xc5c131833b0a66) (w 0x9140b680d3000a 0x2dc2a1826902e6 0xcf42b2841084c7 0x44428a8533042e)) (q (w 0xc069854304c6 0x98e05b824504d2 0xcec18888730615 0x9c0128111067a) (w 0x3340698151029a 0x53c029821884d3 0x9a415c4317821a 0x98c0668231062e))) (q (q (w 0x14e44784269816e 0x9a4066833d0676 0x5340888151004e 0x34e05b826301a6) (w 0x34c15c810d0901 0x2de05b8263019a 0x114a069c51d11f9 0xaec217426387ca)) (q (w 0x97c13083ac84d3 0xf9623187d28573 0x180a15cc2b90f65 0x9a42434463868e) (w 0xdec0354269890a 0x12341ed83d9067e 0xcfc1eb406b88ae 0xb5c1ed448186f6)))) (q (q (q (w 0x14ce20184348a3b 0xff22a1c10706e9 0x107c16343bf877e 0x6a420b42c7892a) (w 0x142c01b80e48a8f 0x1db22a8c1e30952 0xde01b8035806a 0x16f22acc3470b81)) (q (w 0xd1c2e5455d868e 0xd442e345618686 0x2bc0fc45638d2a 0xbb422940af8892) (w 0x158e2b0856283f3 0x1d122bec7a70ea5 0x9ac1a3864701aa 0x5cc26c88c307b6))) (q (q (w 0x16163278645067e 0x16fc2c283510c95 0x8f424682050f72 0x163611a83b28b0b) (w 0x1cfc08681090af9 0x1d4253460181aa 0x3fc1cf461f8a16 0x13c619884f0873f)) (q (w 0x134a056c0ad0625 0x95c477431381aa 0x18ae24a884e89a7 0x236a325c0110d01) (w 0x125442346798926 0x1a061db88fc8cfb 0xa1a291c3b90a45 0xee439b4287851a)))))) (q (q (q (q (q (w 0x1bc60ab878a851b 0x231a090c02f0241 0x12542b647058f9a 0x1c3e24c88b48adb) (w 0x178a38cc4931115 0x127431945e38776 0xabe1f582ae8c67 0x10221afc17b06bd)) (q (w 0xbc27c440987d6 0x192e0c9864a89f3 0xca211fc23f0519 0x12641d7428d876e) (w 0xebe1db83e08653 0x7f40f780470815 0xd941b1809d0192 0xbcc34084470882))) (q (q (w 0xa8a023c48f07be 0xe5a02cc05906de 0x8c292409d8cce 0xc002811683df) (w 0xdbe17983c286c7 0x15c41c487570789 0xede1bd87ec872f 0x16921e1c4030db5)) (q (w 0x19f432943e186fe 0x21e413e87b306f6 0x5cc12480b7043a 0x15a43ce82050f72) (w 0x8f432a840308e2 0x8f40908585091a 0x102e11e865108e6 0x13e2220c4590a15)))) (q (q (q (w 0x19642bd88b302e2 0x8f410287b90816 0x161424684708817 0xb540fb842c8a4b) (w 0xd9c176829508a6 0x101c2ef80f10456 0x107c32c84850752 0xf6c14486530a9a)) (q (w 0x10e421a837b05ae 0x9f429085550f66 0x149443c85670ade 0x7940e0840309f2) (w 0x91c1218619016e 0x102c0ec848f091a 0x195432882050f72 0x13e2203c23d0c92))) (q (q (w 0x8f420588c5047a 0x19643a58652885b 0x21e413e87b30726 0x101c2168173016e) (w 0x7642c2848d0caa 0x194410287b90816 0x100c36c423d847a 0x102e20f8632880f)) (q (w 0x1afc35286810d29 0x1a8422b86a2885b 0x1496008850e89f3 0xce22b8c3510809) (w 0x7d4200457b862a 0x185412086588b0b 0xd441c484048c67 0x1bec178846c880b))))) (q (q (q (q (w 0x1daa178c48d0afe 0x1234237846d06a6 0x10d414280348e4b 0xf5419f855101ca) (w 0x15bc2608555023a 0x89c09287250ae6 0x11e41bd838b071a 0x194c20f82f108ee)) (q (w 0x185c32786330caa 0x136432286430c9a 0x177c30c81b3091a 0xd60bc859b02ee) (w 0x18aa072c5390cad 0xad4329806b05ae 0x7642fd8655042a 0x1ee411682490372))) (q (q (w 0x1ae2b785550c32 0x9f43a282010429 0xd1c32383db10ee 0x6e4035846f067e) (w 0x186411680350492 0xd631987b9091a 0x177c11788c50491 0x5540ae81570b36)) (q (w 0x17ec3dc85bf006a 0x9241168618806b 0xd422b80e480d7 0x1b4a01ac7b90c66) (w 0xd2a072c6cf08ae 0x34008876708ae 0x722092c0e5000e 0x622033c3f500ce)))) (q (q (q (w 0xfc4003800d0022 0x1b9422b86e28393 0x110c3f38434850b 0xad624683df0806) (w 0x11b20dac1b501b9 0xbfc22542f18806 0x3ac07484a687e3 0x8bc080821281d3)) (q (w 0x84e24683e281d7 0x464009863704c5 0x4bc2b886070726 0x11540aa81f50376) (w 0x104412485870796 0x16e40dc81ad037a 0x6ee11e85fd045a 0x98e2b280ad090d))) (q (q (w 0xcf43d5828910a9 0x9b416a42898672 0x181408c83af00a2 0x184c399887f07a2) (w 0x180c1a3812f01ce 0x1e1c13182890b72 0x182c10a82010856 0xf2c0e08249090e)) (q (w 0x17f41d9822d0e4e 0x100c30643af847a 0xf1429786fb08e2 0x180c1a383af0c0e) (w 0x182c24380590512 0x18442dc848f091a 0x9240aa842b0402 0x85413183cb0382))))))) (q (q (q (q (q (w 0x8b40dd87270f0e 0xebe11e85fd0766 0x18342fd81e10569 0x15c430381790b2a) (w 0x9240aa83af08aa 0xf2c0f4841d0382 0x6ec39382150c26 0x8b430885b90c1e)) (q (w 0x6ee11e85fd0766 0x110c15ac7c50c19 0xd1c23785670e42 0x80413183390c06) (w 0x854309882303d2 0x6f422a87270f0e 0x6ec1bd8587090e 0xecc11685b9091a))) (q (q (w 0x18320ddc23d0bfa 0x1c9c30883e700ba 0x17611e85fd045a 0xebe1ee85850569) (w 0x100c1ff81cd0869 0x14fc2a7860d091a 0x107c20b85490faa 0x17ec30783af0c22)) (q (w 0x6ec30a805d034e 0x17611e85fd0766 0x11920ddc3470d01 0x73613483cb11f2) (w 0x12341a882e10e11 0x9dc16a43af891e 0x7340e083ca87c7 0xfd60f0859487cf)))) (q (q (q (w 0x104624988990cf1 0x115c201808708f1 0x16e2237c41f092a 0x17241dc84c1824e) (w 0x171c1dd84c089b3 0xca420180868983 0x17542df841f07be 0x9d437485d70ba6)) (q (w 0x9ac2ec84c110b6 0x173c1c783910726 0x1744017837b0b8a 0x3442de408789b2) (w 0x442de44c18196 0x173c00385cf001a 0x34003852889b3 0x6122a8c6c90022))) (q (q (w 0x10022b8c011000e 0x8f4320459b8392 0x3b42f345cf860a 0x185e09f823f0bbf) (w 0x8522efc0f70bbd 0x219c45546338462 0x1c3b446378012 0x1642320c00d0022)) (q (w 0x1a20b3c16702ca 0x1a609b8133009a 0x190e07880f70bb5 0x17042fe80c70cbd) (w 0x74c397823e8c8b 0x1adc3204679847a 0x4400385068c83 0x1c2636286b7801a))))) (q (q (q (q (w 0x19e21a5c0110695 0xdc426b467980e6 0x8f424a849086e3 0x1cbe0b882488e4b) (w 0x10b2104c23d0411 0x90402e47318a3e 0x14c025809880bb 0x1cde20f85468e6b)) (q (w 0x96412b825d0e09 0x8b40d6872684b3 0x1ce60f2824884bb 0x21413b825505a9) (w 0x1cc09f4277823a 0x19e23a7c0f70e8b 0x1c7423646798352 0x109e16c84268ec7))) (q (q (w 0x1d9622b845f021d 0x7440e980190335 0x40608087528033 0x17920cdc0fb0a09) (w 0x149c26b450581da 0x105c3f284788a4f 0x114c2b583068ed7 0x1df611a84b0860f)) (q (w 0xf523c0c4030ec5 0xe4c3ac4783823a 0xc6c09b478b805e 0x1e4611b84b0826f) (w 0xaaa204c4250811 0x1292155c23d0352 0x13fa212c07700ea 0xdec44644a582f2)))) (w 0x9ff 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1541626551262151097847801211600902),(3,15302230151),(6,15302230155),(8,15302230163),(10,657604719695413264),(12,747804643539526401888490962984),(16,1630345),(20,7969961822627082592394),(21,119311374540951),(23,1835103),(25,1139531665762648237),(26,1135030811759206446),(27,16617053857904990317674203731435069449),(29,981902376645509215),(34,73148055835466941607329927),(35,2268352339660451890939053325606752926706107787283620184089),(44,121509726740635),(46,10603716655),(47,1089973374472568975),(49,873796744135131270),(51,5111672356482256937004587633737866),(52,544755279439118145865691332752),(53,102816149667886),(62,968361340858146959),(67,14831837208),(68,102816283893914),(70,3189376806225323373304488776745499767196491790),(73,7674741838959682371724),(76,71335035919334231241752715),(78,12483657786),(83,231455788531816),(86,133055739748507),(87,134704335896755),(89,16443482301),(91,14429708351),(92,1094498968963571890),(102,968376734960574611),(105,21269980649851854681295169527417667606),(110,2028384577127457100133599765872650),(114,138554707320949),(116,123615100178952994481725446),(117,842270998262947987),(124,87971601817747),(128,64684431138816591129526358),(133,114852675792886373922201660),(135,282281160255261575416230772770),(141,981886983952629915),(142,1026944424327389378),(144,16913268782),(146,138554706854005),(147,1302623),(150,133605763907630),(155,66498926925102680015872140),(161,14631485535),(163,73148277209933016974147730),(164,252559716766156402435941285894),(177,119311374540934),(179,79171347030045),(183,1013412731167154318),(193,102814404731014),(194,873792345753075846),(195,873796743799586950),(196,124804368777350),(198,14905419600110310195234),(199,873793445264703622),(201,1597612),(205,720663362090967179),(206,1368198),(210,15532626910815719833608),(213,38689906390261073732845630),(215,12483657899),(216,11544125578),(218,2028392006581302911773276692037642),(221,12618090910408098652182),(227,2373326680062230796825448426045474),(228,1859756),(229,8620303888645783627377463232553007),(230,139104462799020),(247,118211594018951),(248,1378164161628233746),(252,133605830836307),(260,4722789854223926706202),(263,30226318708690562383929350),(265,4280162596238945411122),(273,13651113095330943262770),(276,480499473612556158816159750003381940535325),(277,104575551798932480008347677),(286,516155),(287,10551947470165694996494),(294,1486237360156401674),(298,1013429776550199434),(300,16913424579),(301,14499591248083033849922),(302,133603213549707),(305,9335142488417951441051),(308,139104597016748),(312,2028453911442170569106633286361103),(313,1468229558448218118),(315,37887561961836861616934168482358050951),(316,68916704772860842610278535),(318,1013422079767216174),(319,837756402579406875),(322,138554706403440),(323,1089990971021205705),(324,8412710711340798935190),(325,10551947470165694996502),(326,12618090910408166268998),(332,8301958174457740894356),(335,316950433268988321034756644893),(337,119860459298954),(339,1630361895557636173),(341,38689574254271261716135983),(343,309519165997612314212440637474),(346,133051510972446),(347,1878064824006098994),(348,9298172442926029996188),(353,76472970792326687394119834),(354,120960977617105),(355,37783101309060161110409278),(359,114852675792881974466011165),(371,10738720915),(376,1693423836421038183),(381,68916704768357243050016915),(386,6308741166),(387,8966135553199758000274),(388,1089988771796639890),(389,1089990970819895442),(393,87421308977238),(395,846779545021571211),(396,133605831155925),(398,1139527816330961034),(404,14020088509202183315548),(421,133056209191026),(430,16913424562),(431,2089335797133173826439968242941962),(433,837756402579759239),(439,2332717292293872877564855278870554),(440,38689094494803559316799526),(451,34458075442046894512341019),(459,933445479859527314681725452317),(460,118208238706830),(461,118211795402887),(462,38689205319407381120532512),(463,76472638611294281631244428),(471,35063018169868705044045841),(472,284755528881373902945917337626),(473,11544018974),(474,8265127720761850642528),(475,123705796304977),(479,35063091988392191936053318),(481,138546787524713),(483,73450656274819160408129730),(485,139104463192252),(489,133605831188693),(496,8043428987816261165072),(497,936859786657513607),(498,1135030266030686301),(499,139104462799025),(504,1099011914909573335),(505,233),(506,5829819707764255350814),(508,20771479611374824904953459660200058906),(512,138554774405298),(514,37783211944466062944477209),(515,133048558297193),(516,20771398481737015056442076251759673378),(517,2535581007247682065363910395166737),(520,4612203984067756539964),(529,15906472107),(530,122406174417886809864421391),(531,111225898334040836526579789),(532,118761684885527),(534,846824135148410040490903928854),(535,15906472108),(544,123314750656774361684967490),(561,963857187648815129),(562,16443654356),(563,16913440980),(567,2535585960821596911726325303574575),(576,123705796304985),(584,233105055793214),(589,34155954870293304623497241),(591,2028448957264014187361744988487686),(592,8264857502583775559738),(593,68917073748282960992862402),(594,15101296785),(595,15089733908562725388294),(596,15089887040847405711394),(597,1693423836420825113),(598,87971601793171),(599,103365704245408),(600,14362706006),(601,3547451),(602,76473561110659443088392348),(604,4169428084752600211473),(605,3547409),(606,3449113),(607,3514649),(608,87421308977176),(609,10738720903),(610,3547421),(611,86745150360733360006561824),(615,3514655),(616,3547423),(617,1026942225236975816),(618,120960977551507),(619,237503102304318),(620,1409048),(621,1089973374472568966),(622,279807093454690238819551412241),(623,10884029409635961733186),(624,986376289995833483),(625,3318087),(626,3383599),(627,837755299107913761),(628,85768417255452),(629,3481903),(630,7932816106509030252682),(631,3547439),(632,119861331779735),(634,13651113095330943262802),(635,6862837375892594237487),(636,1135040161366581334),(637,64986662602727448483348623),(638,8043483046404751335483),(639,66797874337091978355261472),(640,711649014735487006),(641,14942313105852063088706),(642,7895909072372517560347),(643,80273610948710),(644,1089951383434608754),(645,15052993570294320398402),(646,1139513522008572042),(647,80273610948720),(648,599229175598864247485581377675),(649,702641815480746012),(650,986391685037899935),(652,3383639),(653,4612203982967976484924),(654,123709554950225),(655,3514711),(656,3383643),(657,12765709898993713274909),(658,1026915282302582896),(659,38689094494810157191872538),(660,80273610948714),(665,13577380161132188983344),(666,125903880405126),(668,16913424571),(669,133049296527466),(670,1135040156668960784),(671,3449191),(672,37783175050993860524376089),(673,990912328639144093),(674,13392912720395093475376),(675,13355929156955920621615),(677,20771479611374824904953459109236260881),(678,227),(680,1409130),(682,3481969),(683,3481963),(684,102260554784826),(686,657601420891725911),(687,103366643630231),(688,15033114711),(689,15034138713),(690,16443400371),(693,133605831123122),(694,309519165923766777377276010522),(696,1026927379212492938),(698,26296350451642499535708185),(699,4612122917624927993888),(701,1103500670391722134),(702,675620217716523094),(705,576517933217022014),(706,138554774405307),(707,139104060407995),(708,230906032537662),(709,116008544264326),(710,103914453311518),(711,1728659),(716,1139543762471190745),(717,138554774012076),(720,38689795678269234120998960),(725,106389641527148872540094481),(734,80273610948632),(743,12483018798),(750,1139544858761240749),(751,981870484633411611),(753,26297162121886493921386510),(764,94905288935628472513347613),(768,7932942212246130442326),(779,5801308935653081399160779732934670),(780,1409070),(782,837749804301860922),(783,136126905203972540194209550650157849239558),(785,120407261962387),(787,981864992377716826),(789,13577366650333239574576),(791,87971601760395),(793,139100771729578),(795,68916926151810173283926151),(797,114852675792886373922201692),(798,123709823844555),(799,16912842876),(800,15033794656),(801,711654509138894875),(802,963872585442344983),(805,15302287532),(828,264946673646399610962649014289),(830,14020088508102268911676),(832,12618090910408166268950),(833,9003105606939157643476),(835,95118494507153),(844,125908443971679),(859,15302230118),(884,1094495120471548102),(885,1008885488952279089),(886,196819561537603),(887,196819561537571),(888,86441553801714655652192281),(889,3383655),(890,123152886472800),(891,15033221209),(892,15033303129),(893,3449209),(894,3088753),(895,13909421554458692288560),(896,123159866671313),(897,720663361621205127),(898,1135040711928479954),(899,86441553675596823252877329),(900,1409126),(901,1693417239149863000),(902,227057741840446),(903,4280153588489666625598),(904,576524530286788670),(905,194072393007166),(906,38689205319405182097276960),(907,4280153588489935061062),(908,563013181648863294),(909,79171683098705),(910,207266532540478),(911,68917073743779359821660314),(912,3383667),(913,8929206035155875692742),(914,1909594969065898043),(915,133603280773290),(916,981870488190722141),(917,235304079048766),(918,157788509290558),(919,103365905473681),(920,1062225701984066208323351543830),(921,103366643761299),(922,8707890126871854178443),(923,109412398870107956040917039),(924,103365704155281),(925,91277847263391892245962766),(926,34458075442046894512341010),(927,118208171557006),(928,1711436585125765173),(929,1657386792527454249),(930,708130114515606412944642097169),(931,4722875449008146022448),(932,38690238422652149656387632),(933,4612194984016065790000),(934,91579599102934788543299598),(935,5801001906877113450976767297970193),(936,123705729663118),(937,963850593868234838),(938,94905289007702009469853725),(939,3514721),(940,119861130018911),(941,316941969902793790644325449754),(942,1139534411320164492),(943,3416379),(944,86441553689108172293513230),(945,576524530957926462),(946,309520374665155002056405483554),(947,1134987379708313724),(948,1008886590141939808),(949,316950433269051380226706604074),(950,2028448957264014187371642338213922),(951,8412728727938734244000),(952,9335079445721628819616),(953,9335079445721964413122),(954,139102986281120),(955,139102919434394),(956,1103514963975757970),(957,76472970819353232557736090),(958,117660429033558),(959,968388282651123847),(960,4722888962555740143678),(961,8412728728488490205378),(962,1135024764445753439),(963,102815948423322),(964,11544125583),(965,1139532216122196063),(966,13087531094),(967,14765744323),(968,139102583758934),(970,16980418780),(971,3449175),(972,1906764406486890646808698917437462),(973,228707009282110),(974,3416445),(975,16980418748),(978,986407080079573139),(979,968356393055764614),(980,842260551895662682),(981,14430003350),(983,3416411),(984,94906801834354894711373850),(985,123709823721632),(986,117658348150830),(988,12483543103),(989,120960977617035),(990,117660831694943),(991,87971601793039),(994,1089957978155278366),(997,8265123215508995563547),(998,16309330130),(999,38689094494794762149871630),(1000,1835137),(1002,3383659),(1003,37783175123059703584325706),(1004,37783101309059611421769808),(1005,1139544860908945597),(1006,3449203),(1009,7932847631706153353351),(1012,315819923942893322480624768467412882833544),(1013,1139544311555875029),(1016,1089973375546343570),(1018,837748149664858128),(1020,3416435),(1023,1134993975368638494),(1026,1666400589322010674),(1028,139100771664026),(1029,2580783),(1031,3121467),(1032,87971601760391),(1035,111225898279992692725637137),(1041,16443654361),(1044,8264789916147932979215),(1046,11946606726),(1047,3416427),(1048,139104597278907),(1049,103365905457297),(1051,139102986403949),(1055,14698438810),(1056,206724628742232),(1057,8412728725739308417174),(1058,1693415589211267160),(1060,86441406115155032525709329),(1061,316950433158366405036788400176),(1062,123709488177302),(1064,2535568627847326109536965464662042),(1068,114362766647431),(1069,8412728726839155589314),(1070,118211594076295),(1071,203967997837400),(1073,4722929496050891374642),(1074,846817485871376203669716557846),(1077,87971601735814),(1079,1013428677844287648),(1081,133603213492374),(1082,123705729663111),(1083,123709555318944),(1084,123709421101216),(1085,1094498968963555482),(1087,1139544861244612796),(1088,21269615559050744104900861743958540310),(1089,38689094494794762149904406),(1090,86441406115155582617075737),(1091,133605831098555),(1093,4722929496051294076990),(1094,38689205319407381657403424),(1096,13356005721448725102666),(1097,86441664356061815668711446),(1098,702640708921843736),(1099,316950432568012044583183843357),(1101,38690238436163497690366014),(1102,123159866671303),(1104,1103452283758903358),(1107,38689094494809606832078874),(1108,134156727763131),(1109,118761685926023),(1110,123709823844433),(1112,118211594469465),(1116,977351495668973630),(1117,316941063023831003756406972430),(1118,1612350795918622790),(1120,94904034426425421198606367),(1125,1139544312227045589),(1126,123709354016928),(1127,1094498968963268755),(1128,66497856851808571939332244),(1129,133603280773274),(1132,1089990971088363721),(1138,4722875446258695864382),(1140,133605160050835),(1141,133603213361286),(1142,1099011914909499543),(1149,2596428235151942711924780267995153),(1150,103367400751576146292432918)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1246461,get4 s1246461 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1246461 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ec23c9c37b090d 0x1b40ca814b01ce 0x6a411e873b03a2 0x106a0a5c4ef0966) (w 0x7461ef879b105e 0x82a3d0c1f7119d 0x1e8e0d4873b1016 0x8f41be84c70e9d)) (q (w 0x6dc0004497892e 0x30406282ad0086 0x224c095820b08fa 0x134426284b30f3a) (w 0x89411e85370a5a 0x1ce4258400181da 0x1e4439c40438efa 0x115c2fa40c18962))) (q (q (w 0xb84372412b8be6 0xab60778880836f 0x1d8417982b70991 0x64c0068570856f) (w 0x3a6074850a898f 0xc3415280770c3d 0xd941b3876105ea 0x22343d7828309a2)) (q (w 0xdfc3cd839d09ae 0xdfc156407781de 0x147c1b0832a855b 0xbd6395888d1106) (w 0x1e52186c6cf0695 0xdf42d2434b8756 0x14408c43618b6a 0x17c407786ae86cb)))) (q (q (q (w 0xfbc1f5846a873b 0x40608181008757 0x15c600180050231 0x144a30fc2af0871) (w 0x1eb600680070022 0x149600680070a49 0x1ec6370837d0d59 0x192a3dbc1a91181)) (q (w 0x1c423e0c2310f3e 0x1d3c2d747c38686 0x1b723e3c66b0c1e 0x19b23e4c6d505e2) (w 0x7223e9c66905e2 0x11543e141c9846e 0xfd61fa86108fbf 0x1f8633681a90db9))) (q (q (w 0x16d23f2c64b0b35 0x13dc33647e783c2 0x1416282865e89ef 0x125a3e3c7c70d59) (w 0x31c17a449782c2 0x1c31342f5868a 0x1c523f6c011001a 0x56c2db47ef85c2)) (q (w 0x5942ed415b82be 0x14923f9c15b0b72 0x5ec0a445258d9a 0x78421c81d5081e) (w 0x5ee35487ec8293 0x23626884bb0119 0x1cba25dc3e70491 0x131c319472f83ca))))) (q (q (q (q (w 0x164a3f6c79f0c96 0x59e0b385b702d2 0x1fde26c81650f59 0x17623fdc2370e5d) (w 0xd442e047fd86a2 0x200e03981409003 0x200a403c1e50a49 0x1cc2c84803818e)) (q (w 0x180a405c13f110a 0x4a23a2c5a30e8a 0x1bc42fa40db81b6 0xc32094c5d90d46) (w 0x5942f5480d8e32 0x1ac23fbc7f709b2 0x1acc31286af0452 0x11ea312c6770bce))) (q (q (w 0x2f233bc6a309f2 0x4c60988135063e 0xc3209ac2351065 0x1e5c432431f846a) (w 0x31c409c5891106 0x17bc09a8550902b 0x20661bd8814826b 0x57c27f815f1029)) (q (w 0x205611a817a89ff 0x1ec435781e10815 0x102e239837d06c2 0x1aaa239c34509fd) (w 0xbd423986af11ca 0xbd61a2815f00ba 0x1c4444684750555 0x1a8c32f85630d3a)))) (q (q (q (w 0x153420081e9077a 0x10e0ba8042868b 0xdca1a2c05d0689 0xc641e986e9059a) (w 0xbfc2a6870505fe 0xbd40af834507a7 0x3dc1a8875a868b 0x5ec31f809d06fa)) (q (w 0x102c0db447382be 0x6de1e483c506c2 0xd721b0c1750d0d 0xd842f243c98402) (w 0x125c1e285a30002 0x197c258856306fa 0x1a4c35186210ce6 0x1692000c15f077a))) (q (q (w 0x3dc0e986af03c2 0x13bc259820d0276 0xdf61a881b68277 0x4ea205c05d0f8d) (w 0x1c4c1be413b8352 0xdf61a2815f00ba 0x192c23982ed0f99 0x84148833a88e7)) (q (w 0xf1c19d4021807e 0x1eac16482e905ca 0x1ec030809485cb 0xd6a010c7a70042) (w 0x1fc19d87e30522 0xb94010827b0736 0x7fc239819103ca 0x15341be835d03ee)))))) (q (q (q (q (q (w 0xbd41de83c90002 0x3dc2ce4001868a 0x50409e80730b4a 0x629c80008043) (w 0x1f3a030c80d0c7d 0x2562d1807f80e6 0x18207bc7190d41 0x1c64371413d86a2)) (q (w 0xe241e141ff8dca 0x1bec38884710256 0x6a4370412b8b12 0x4ac0ff42918ce2) (w 0xb426d412b878a 0x1c2a016c58f0fe2 0xb9638d85b10a7a 0x1d5c09e83610255))) (q (q (w 0x16ac0ff412b8e56 0x1d5c2b3812b05ca 0x17438a872b0e1a 0x61a8800102be) (w 0x20b2095c8a10899 0x15c2174c64b000e 0x9a2097c12f06da 0x1cb401043458bba)) (q (w 0x17b415686aa8043 0x8042a6812a855b 0x227419e412b80ba 0xa8c42c435d8672) (w 0xa41ad870104be 0x1a7a014c00304f6 0x20b2151c69b11ca 0xd6e3d582030052)))) (q (q (q (w 0x19a433684b90b39 0x102c29b813b06db 0xdec3968021078a 0x8e4134848706c2) (w 0xd2a09dc15f00ba 0x12d411b864b04ce 0xd6c0f480af0276 0xa8c3f5835d05fe)) (q (w 0x1741de812b0a9a 0x2be1a8800105ea 0x17940cc8385041d 0x10c402183ff07fa) (w 0xb8416c85470b46 0xf7c16e882f0a7e 0x1e6c2c48715111a 0x1a6c34f865f0d3a))) (q (q (w 0x1fa2021c6970d42 0x1ddc1ba83350662 0x220c07180e70062 0x1e3c39584bf017e) (w 0x208c2bd84648257 0xba411b84870277 0x10ba095c7950256 0x166424382b3046e)) (q (w 0x666199882305aa 0xab2099c1750265 0x99e446872911ca 0x2c413382390265) (w 0x220c070802101ce 0x22341bd872b097e 0x1dc2f5402182be 0x5ec1d5862d0cfe))))) (q (q (q (q (w 0x8e411b82e9061a 0x8405f813b0f26 0x159c16b837b0256 0x10c3868715111a) (w 0x2bc1a883f302be 0x8600082f500ba 0x161c124812f0309 0x6e412b80af8b1e)) (q (w 0x15340d88887037a 0x7d4393821700ae 0x2c600080210462 0x4ae09d8289090d) (w 0x202410082630671 0xf2c2b181bd042a 0x4ac151412f839a 0x854404820104c6))) (q (q (w 0x7341e5842b037a 0x4ce02e82310f3e 0x2c4099833f025d 0xbd400080210462) (w 0x23943064001877a 0x4308835100ba 0x6e40de80ae8003 0x9743938887042e)) (q (w 0x79a010c23103ea 0x14143a240af8382 0x187c21b40b180ba 0x6e00d8148825f) (w 0x88a099c403102d 0x52637186dd050a 0x42a0afc41f0a75 0x1b6c36c86d508ae)))) (q (q (q (w 0x5c01c410b8dae 0x65c0ef81a503aa 0x140c22f84b7031a 0x4cc213846d04b6) (w 0x159c2778349069e 0x135c2c485830a9e 0x17542e884030e1a 0x170c2dd85cd00ba)) (q (w 0x42ec84d90366 0x3d4079801a802f 0xb843e7813f03aa 0x133c0b0807303c2) (w 0x153c27781330e56 0xd842c8870d09ae 0x16e42e085d509b2 0x6e000805d0b86))) (q (q (w 0x7c401cc42509e5 0x133c04f821f027e 0x220c39588a70a4e 0x17421d85d30352) (w 0x3b40ad85c30b76 0x17042dc801b0b6e 0xd7c1b840f38002 0x10940c681df0ba2)) (q (w 0x4fc04f81eb00ea 0x1cac0d484cf114e 0x3cc2eb85d31106 0x3b42ea84d90366) (w 0x16e42e0815b0b6e 0x1742e685bb0b86 0x23ea00dc01b0002 0xa2c2f3407583c2))))))) (q (q (q (q (q (q (w 0x107c44d40f39126 0x56e3a681d281eb 0x56a0d2c5eb0f59 0x69c2ea80e703c2) (w 0x1740fa8727042e 0x16820eac0730462 0x175420e81e105c2 0x1740b081d50796)) (q (w 0x400b801b0462 0x7562a6802082c3 0x158c472421f8b8a 0x4542de885d0ba2) (w 0x2024399820104c6 0x1dc0de85c9042a 0x87c2eb83cb0baa 0x16441b085b70fe6))) (q (q (w 0x17342dd85c302c2 0xef400b823109b2 0x16e400d800100ba 0xb842f840018002) (w 0x1fbc37240178b26 0x4cc2c8401b8b6a 0x1bdc37c855506a2 0x1d437240778922)) (q (w 0xe2400b40758b6a 0x1d20b0c88d0e2a 0x6a03ac6e50786 0x1e4270401b82c2) (w 0x96e0688702843f 0x144c11e83890821 0x894284861d0ece 0x97630e87670a26)))) (q (q (q (w 0x1002133c07d0731 0x189a0c4c1890402 0x6240a680ff0aee 0x1d9c1a88169047a) (w 0x3e42de80150c3a 0x166a07fc00102da 0x8040258131046a 0x3e407d814d029e)) (q (w 0x130c07f418982da 0x3fe000816d0312 0x8f40c4c36d0b81 0xa8e11e801a8517) (w 0x158c03a828b02c1 0x59c00083bd01aa 0x8f430e428b81fe 0x1d4101816103ee))) (q (q (w 0x59c1de8563033a 0x7dc41642ad81fe 0xab614582ad0f4e 0xef42b1816100e9) (w 0x894104416182ce 0x39c15187fd09d2 0x8f40b080830e7e 0x67410181e90312)) (q (w 0x59c000828b055a 0x126c2f6419d81fe 0x2172104c5b70be2 0x2140a9428b85fe) (w 0x8f40b0828b023e 0xc00280d10312 0x3fe07f8001033a 0x14d412c818f0fc9))))) (q (q (q (q (w 0x5c412d821f0c46 0x25c147803e833b 0x8f42c1403f8122 0x187428784030123) (w 0x8f42bb40978a0e 0x27431f87f702f6 0x53c026803f03ca 0x158c04b80790336)) (q (w 0x96c0ce82e704ce 0x41de80ff02e2 0x1d9c11e871881ff 0x101210fc5090c3a) (w 0x19c433785e108ae 0x6a12cc23d0b82 0x5540b6825900ee 0x1de07f8001077a))) (q (q (w 0x8d404e823d00c1 0x3ec0a7804b0262 0x54210fc0f9043e 0xa3e06a82e700be) (w 0x8f40b084c3043d 0x1dc14785630312 0x1de07f8001077a 0x58611e84e704b1)) (q (w 0x3e410f82670ac5 0x54210fc17104b6 0x1dc0b880cb0102 0x79403042598002) (w 0x1e40a7804d007e 0x96c2b1825904ba 0x1dc10f816102e2 0xa3c07f83bd0002)))) (q (q (q (w 0x407f807702e2 0xc4c0698626809b 0x1de06580bf0a12 0x14242de85410ecd) (w 0x166158805881a7 0x83207fc23d0415 0x8f41034161847a 0x82e11e85f8840f)) (q (w 0x1802106c23d0e75 0x5ac0cd421f8642 0x66e11e870c82d7 0x1e8a12cc4990a65) (w 0x1264099425d847a 0xd602e80348267 0x6d206ec17d01b9 0x6043b241b582fa))) (q (q (w 0xa8e11e86168303 0x1d3a0b4c169075d 0x8f445342ad8482 0xb6624e88fa8563) (w 0x11ba16ec23d0a4d 0x98413b42f587be 0x2360ae808c84c3 0x4ba13bc6a70c49)) (q (w 0x8f4023412f8926 0x6061f78180808f 0x1eda156c3b90559 0x12544254313847a) (w 0x98600182608693 0x54202ac0550a21 0xd2e066814d09f6 0x32e06880cb0309)))))) (q (q (q (q (q (w 0x11ec23e815f0509 0x5260a486d681a3 0x1b52172c2e105c9 0xb9431584390806) (w 0x1b5c02386dc869f 0x34a023c6390d3e 0x6c1de83e5010a 0x20fc042818e81a7)) (q (w 0x54c3c4805301a6 0x85c10c81f30402 0x9140b8816d02aa 0x402685390ac6) (w 0x165c1144085877a 0x78410485b30b52 0x14c42aa82e5069e 0x1d603a852f0df6))) (q (q (w 0x1d437180470ba9 0x14641de85630036 0x93c29587210a42 0xf940db82770eb6) (w 0x158c00d80e70222 0x5540428047877a 0x13429c817102da 0xa3433940758002)) (q (w 0x12aa042c24b0d1a 0x34e2ea869f050a 0x34433b88fd0dcd 0xc5c28c879d043a) (w 0x1dc295852d04ee 0x2fc2b1801b036e 0xf940a7814d0046 0x158c03b401b877a)))) (q (q (q (w 0xef40a7814d00f2 0xec444d407784b6 0x1d9c284841f08ae 0x1ea4294850f0ea6) (w 0x1dc073810d0212 0x594289407784b6 0x53425680790982 0x86a068c25b029e)) (q (w 0x8c02a80cb030e 0x20fc0a7814d095a 0x11c00d40558222 0x6fc0f3401b82ce) (w 0x8bc07c81310492 0x15400d804781fa 0x6e000804d00ea 0x42428981650b79))) (q (q (w 0xf9403b80d1021a 0x1de12d8055077a 0x53c098808f0491 0x1dc07e822f01f2) (w 0x1d402680010036 0x1de116872e8037 0x166c11684af0e4d 0x1d400d808f83ea)) (q (w 0x11410f401b809a 0x11606a81450222 0x85c02981f309d9 0x14e39f80d50432) (w 0x844033813d09b1 0x42402281470406 0xef40298111021a 0x91c0b8816d01aa))))) (q (q (q (q (w 0x1340008245016e 0x354026834b0036 0x13429c80010036 0x6c43e082148037) (w 0x11611883cb0382 0x1692026c1bd098d 0x19e2d985a30762 0x1abc34f836f0be1)) (q (w 0xdfc03340758dc6 0x1d426e85a50b26 0x5c17083e080cf 0x19c44687150e52) (w 0x13428a821901ce 0x5c41e58563083a 0x41de815502da 0x5e00d82310f3e))) (q (q (w 0x5c18b80450491 0x5e00d80010462 0x16740f0840305b1 0x1672022c66d0cd2) (w 0x155433686690266 0xf144468531047a 0x103420781c680cf 0xb640b481b30842)) (q (w 0x170404e81e109ba 0x19bc30d86650b3a 0x8f4335866d0cb6 0x121c3ef804280eb) (w 0x6c03a888d06f6 0x158c0b88155002e 0x10e12283bd0002 0x3400382e10029)))) (q (q (q (w 0x1dd43ca85250022 0x2234003c71506f6 0x10f40b0407580ea 0x12cc417854701ce) (w 0x1e6c38a8431029e 0x160c0d4808109ae 0xc342a8823d0f86 0x3043fd8525013a)) (q (w 0x1d61de856300ea 0x32e0b382390975 0x1f0c11c845504d1 0x1fec04e87f7047a) (w 0x403a80cb0182 0x5e02180170036 0x444084854d060d 0x10e11881f5042e))) (q (q (w 0xdec37d8841090d 0x11411e80670b12 0x83203ac3bd0ac6 0x32e34e869f03c2) (w 0x5c40aa824500e9 0x400d80170086 0xc5c0dc81b080eb 0x34611887270492)) (q (w 0x11411e800700cd 0x6c00b807501a2 0x7e419540078002 0x1cac158851f03d2) (w 0x2742a881a9047a 0x5440a780bf01ce 0x116060854d0102 0xc1c04b82011021)))))))) (q (q (q (q (q (q (q (w 0x1534173813101f6 0x9240f381bf073e 0x158c00381670472 0x5c03a80d1077a) (w 0x112003c0010036 0x1c3fd80c10686 0x1d400b800101a2 0x2b414440078036)) (q (w 0xf2c24382bb00a6 0x8c43cf80d50276 0x42401487a6802f 0x85c02b831d0222) (w 0x5c0fa88730e4e 0xc843c680d50462 0xdec1228486802f 0x35409d815500ce))) (q (q (w 0x6c003801702e2 0xce2014c3bd0002 0xa419f833b005a 0x6c003801701aa) (w 0x12d2014c3bd0002 0xbfc1ad8449048a 0x3542a687eb06ba 0xa41de800102da)) (q (w 0x79a014c01b000e 0x33412481c100fa 0x54414782310796 0x2bc124402d81aa) (w 0x47c2248239090a 0x7bc01282ff0406 0x544028807d0f4e 0x11617380d5029a)))) (q (q (q (w 0x1c014802d01a2 0x1aea000c0010036 0x155412c8007883e 0x1bd435c846b0ade) (w 0x6e36084570dd6 0x1a542b086bf02e2 0x435e81730002 0x1bd4238402982e6)) (q (w 0xb611e85890df6 0xa429c80538cc6 0x5cc34a85610d7a 0x1bd43a340298002) (w 0x158411883cb083a 0x5cc0b886bd0dd6 0x5cc2b086bd00a6 0x5cc01486950002))) (q (q (w 0xb435e40678002 0xa403380430cc6 0x40b986950ac2 0x1b0444586be8053) (w 0xb602e85630002 0x31c2e540678052 0x1cc45d85d880eb 0x1743ff853d08ae)) (q (w 0x16c44018610815f 0x22ea066c05d0baa 0x164c2db80d180e6 0xca4091847881f7) (w 0x2bc38840fd883e 0x3442eb410980ba 0x17408486130b66 0x34407b86a281a3))))) (q (q (q (q (w 0x86c2ac40d180ba 0x69c07380ed03d2 0xc940e9880b088a 0x1f3c27584d10fba) (w 0x78424884d70b12 0x17542c8845700e6 0x16dc2dc85d70bb2 0x1d1207bc05d068e)) (q (w 0x134406282db01d2 0x78426b8095011a 0x1a7c1a6835300e6 0x19cc2f286030b46) (w 0x3dc2e386210d2e 0x5e4046c05d01a2 0xa40aa806702ee 0x256059821680cf))) (q (q (w 0x198c17681f51152 0x1f2c076832b1026 0x1cac441851f01ce 0x5d42d340d18bd2) (w 0x31c3e780d100e6 0x1740aa85630b96 0xa4303869501a3 0x1832074c00100ce)) (q (w 0x3341fa841f04b2 0x1c34267854f0c1e 0x180c30a805d0e56 0x204c0fa809481ef) (w 0xbb42d2859d1152 0x133c0a0832b00e6 0x22204ac72b0a3e 0x1642044c64503ea)))) (q (q (q (w 0x50404a8073068e 0x39c07780ed0112 0x1cac07d84cf1016 0x5dc0bc80f700ba) (w 0x554014806701d2 0x133c29c80b08113 0x3dc044805d0e56 0x5dc033802902aa)) (q (w 0x21fa033c0e902f2 0x106a044c2311082 0x17f40d482b1087e 0xdcc07382950112) (w 0x1814176839306ea 0x430386810656 0x1cac28f870d0ace 0x184c30784910aae))) (q (q (w 0x21fc302408980ba 0x111c22182f308aa 0x105c0d3863303d2 0xf2c20e82b50462) (w 0x25630786130462 0xa340d5826f0881 0x129c28b824d05e6 0xaa41fa81d300de)) (q (w 0x17dc3e281d10a8e 0xd1c2ca86090bfe 0x1cac28f86030b72 0x12442ab84d709de) (w 0x183c0d4805d0c26 0x5e404a85fd0c1a 0x16243ee84910aae 0x22406480c300ba)))))) (q (q (q (q (q (w 0x181c2dc8067068e 0x1be01486030002 0x232c24183930d05 0x964387841d08aa) (w 0x183402e83f50c22 0x1c342a783470a9a 0x181c0bc85b900de 0x17403386030002)) (q (w 0x1d43e7406f8052 0x108c1e5407582aa 0x198c3bb82311012 0x2214076842d01ce) (w 0x158c2e585e9018e 0x1d403985a702ea 0x1a5439584cf0a3e 0x202203ac1550002))) (q (q (w 0x8c41e5879f009a 0x25616283d48113 0x44c43f88230ef2 0x3a604482310726) (w 0x1cac267880b0e89 0x5e40aa808901ce 0x174033806f00ea 0x1fc2ce40f78052)) (q (w 0x202c07d80ed0c8a 0x1fe39584cf0162 0x1d40bb817901ee 0x19c014805d02aa) (w 0xa4068407580de 0x434a807500de 0x46400981d48163 0x6c40de85870726)))) (q (q (q (w 0x7d4393821700ae 0x17403f80d18462 0x1d4058817702f2 0x19c014815500de) (w 0x105c0e783fe8053 0x31c449406787be 0x1d61bd88ac80df 0x97203fc05d00fd)) (q (w 0x1c32058c07303c2 0x153c37987d500ce 0x1af2033c41f04b2 0x1afc2b180010036) (w 0x1e43b4401b8002 0x1e612d814f095a 0x17a407c816b0ed1 0xed435282f3053e))) (q (q (w 0x6c12d80790942 0x1a5435f86c108ae 0x19a00dc0290002 0x15743a540798806) (w 0x2044294850f0a0e 0x6e418b82150402 0xb9c12481d903ce 0x146c38c40f78052)) (q (w 0x6940bd83470706 0x3e610e822d09b2 0xa4023805501ee 0x11c416b86fe81ef) (w 0x7841a380fb919a 0x176437283c304d6 0x42636986910b6a 0xd1c0f0840701f5))))) (q (q (q (q (w 0x175c2d986e304d6 0x42407b86cf0d1e 0x21e402a80470572 0x1a7207bc0290036) (w 0x78407dc40300ce 0x1a842d1869b0d3e 0x14a207bc0f70d46 0x1a7a084c50700f2)) (q (w 0x3ee351869b01f6 0x1044089c4810e31 0x13dc124823d043a 0x66c2b3411f83b2) (w 0x242091c66d01a6 0x176433883c3068e 0x19a403c866a8123 0x174c28e862a80f3))) (q (q (w 0x1c442aa833f068e 0x115c03c823d0e4a 0x1f9a03cc0fb0122 0x1e60918079023e) (w 0x8f428d85590cbd 0x1e400d40918822 0x160a00dc0f70052 0x1b8c1a3823d080e)) (q (w 0x6c2eb86a10cde 0xe0c208401b81ee 0x1a4c3be85e5047a 0x1e610e86a30cbe) (w 0x1b1400680110211 0x12c42a883470e96 0x764403863f09b2 0x12c2006c2490e5e)))) (q (q (q (w 0x8b4117863f01f2 0x15412d830d001a 0x3600d80770052 0x1de33083830bc1) (w 0x12c411e83470e21 0x3de04e84d9024a 0x3da04bc55d012d 0x20401f40f98e5e)) (q (w 0x90c12d80f70386 0xa400d800d01f2 0x6e0898090801b 0x172c06387310e55) (w 0x17434a86070ac6 0x2460f980ea8103 0x3ae2c187190785 0x1c643ff88490bb1))) (q (q (w 0x175c424861281f3 0x1c4427c853d01f2 0xeb4048813101ce 0xf6c1ec88cd067e) (w 0x3e639584cf10f2 0x3ee30a81290d65 0x183c2e9815d0b5d 0x17404680fb0692)) (q (w 0x574405410985ae 0x40428085bd002a 0x5608180e700ba 0x4741d1813707ad) (w 0x24409880150012 0x6fc0dc80f90212 0x9240ec81e70322 0x159c069872b099e))))))) (q (q (q (q (q (q (w 0x34040805d0e1a 0x6ea00ac0290002 0x13642588091818e 0x7941d9817b061a) (w 0x1742c48797002a 0x56014800d0492 0x18142d2815d0b91 0x184c37885f281f3)) (q (w 0x164a080c5d70d42 0xe0c2ed85b702ba 0x23407c81010822 0x17439584cf01f6) (w 0x12c437881a481f3 0x8bc1d9817b09b2 0x1cac00a84cf045a 0x1d8200ac00d00ba))) (q (q (w 0x17d4081c07302b2 0x17430a85b50d66 0x1ac408185f28213 0x40e02e86130b66) (w 0x16ec089c2d7025d 0xd0411083db0b86 0x6c19f8559068e 0x31c383411f8e32)) (q (w 0x176433886b30247 0x17408f86150b6a 0x1a4c0ae82ac8253 0x171c30185a30cbe) (w 0x19bc09186b0825f 0x4a42eb86130b66 0x34c07b81e5025e 0x54014824903b2)))) (q (q (q (w 0x159c2a780010102 0x17439584cf0e1a 0x8d407b4123801a 0x3400a80f90253) (w 0x136207cc123043a 0x8ec2c688150122 0x3ea048c5890f2e 0x133c04883610036)) (q (w 0x17403c821d0e56 0x1ac418f810080f3 0x133c09180f900f2 0x5402e80290e56) (w 0x56000800d0102 0x16e2016c00d0059 0x55c2fa4079912a 0x55c2f240818c2a))) (q (q (w 0x20438c83470c06 0x1e1c083808d00f2 0xa412481e70372 0x246006801500ba) (w 0x100c30881570be1 0xf5c19f846b0216 0x1c341bd85670af2 0x1e404084570822)) (q (w 0x24410e822f011a 0xb4006805d0052 0x13641a384b080f3 0x18612481e500c2) (w 0x55c20883471031 0x13641d9863f0962 0x874116822f034a 0x174014807900c2))))) (q (q (q (q (w 0x150a03cc015001a 0x2342f1839505da 0x1742d9815d00e6 0x23630986a10bae) (w 0x234030822d0619 0x3402e802900f2 0x1c62016c02d002a 0x17400086c10ac6)) (q (w 0xd34110811280f3 0x1884339865f07b6 0x1c6408f833f0b8e 0x2bc255408d8036) (w 0x1a8c2da85d902ba 0x764069808d0c2a 0x1c342b3854f0492 0x20403f408d80ba))) (q (q (w 0x6c11a86150bb2 0x174046821d01ee 0xa4006802d00f2 0x17d4040806e80ff) (w 0x185435185d90ce2 0x87407b801b06c2 0x17439584cf00c2 0x1fc006802d00f2)) (q (w 0x55c449401b8052 0x184468806880df 0xd6418d81290492 0x17cc1ca83d70f66) (w 0x19bc43c80c700de 0x1afc2eb86a10c26 0x5401480010036 0x174016872b099e)))) (q (q (q (w 0x25c33a400d801a 0x184200ac00f0026 0x16c42ea80cd02ba 0x5600480148037) (w 0xb61c9859907ad 0x1861eb8823090d 0x1841d084650689 0xa425d800c80d3)) (q (w 0x1240be849e80f3 0x30c06482dd0702 0x3c4042822b06d2 0x1e5c1a382f30376) (w 0x8f43cd87af0b12 0x5ec217802c80ff 0xfac206845900fe 0xd1c11e85830e22))) (q (q (w 0x136404e81a510f2 0x1e44320830d0a4a 0x87411882370472 0xa4006800100f2) (w 0x1c9c0dc859a801b 0x158c029402d83ea 0x94426f40538d7a 0x1cdc20c8019054a)) (q (w 0x8f420f81a90c56 0x103422e85510033 0x155c1f5840f0806 0x160c388855509d6) (w 0x2741a3823d0e4a 0x18fc258852509b2 0x1fe3a5866880f3 0x197c2ac866d0cd6)))))) (q (q (q (q (q (w 0x20611e8671047a 0x103c20682db0ed9 0x11c41a4845f08ba 0x15642ce866b0956) (w 0x199432d861b0cda 0x159c32f85c10ce2 0x117400c40858e1a 0xf0c2078403081a)) (q (w 0x153c2c187110756 0x1e6c417870d0ace 0xd22046c49109d6 0xd1c1ed85d905ae) (w 0x2392048c08d067e 0x174c36a8097868e 0x107c12c40918122 0x244351869b0d3a))) (q (q (w 0x43a048c70d0a9e 0x1cdc3a1874107d2 0xa0413940af883e 0x63419684e307f6) (w 0x117c05f80710342 0x52c10683710b06 0x1b743f083470956 0x1b2c2ea801b0b62)) (q (w 0x244372869f0c72 0x1e5c27584cf010a 0x124439584d70ace 0x794040870d0b12) (w 0x14c0ec80790366 0x340148249005a 0xaac36e401b8002 0x90c00d402d8cda)))) (q (q (q (w 0x7d4116859a80e3 0x19b403f86708103 0x20432f85590cd6 0x19f203fc00d0036) (w 0x15a40ce879d00ee 0x19c42c184710f72 0x96c3fa803e810b 0x140a01fc2410f72)) (q (w 0x60433e818d054e 0x15e4417845f08ba 0xfc386879b0e22 0x77c0428403081a) (w 0x70c03f84f703c2 0x19ac2ac81b3046a 0x196c30d866d013a 0x87432f86710cca))) (q (q (w 0x6c01480710102 0x158c3a5403f801a 0x8f404886b90d76 0x1b40a7861480ff) (w 0x3fc106857501ce 0x1b8414885d90bea 0x403f40858d46 0x13ac03c8235010a)) (q (w 0x8f43cd875f0922 0x8740068081007e 0x9fa03fc0290036 0x3fc10680e70f7e) (w 0x8d403f86dd0fc2 0x1e6c3af821d00f2 0xfc11e849109d6 0x3400d80290102))))) (q (q (q (q (w 0x16bc04b80ae80f3 0x153c2d185970b22 0x1e6c417870d0af2 0xfa439e407f847a) (w 0x3fc39b87410142 0x21620f82ab0352 0xabc281838d059d 0x11742c1818d081a)) (q (w 0x174c255834708be 0x18d434286c7026a 0x159c03f80850d3a 0x20bc3af870d0af2) (w 0xe1a03fc23d0f36 0x12ac15580ff03fa 0x1a8c37082910bb2 0x77c0ed807f0da2))) (q (q (w 0x159c10e843b03c2 0x8f43cd875f0e1a 0x1fe006801b0102 0x2842c181a30e79) (w 0x3fc0d9834708be 0xb429285d50956 0x1b9434f86cb0fc2 0x159c3af807900fe)) (q (w 0xfc11e870d0f36 0x1c4040821d0876 0x15b200dc00d0036 0x6e43f6402d81e2) (w 0xfe11887270492 0xc1c0c782010c5d 0x1ee42a682e704c2 0x1dd42b383930e1a)))) (q (q (q (w 0x2742e084ab04d6 0xfdc22a865f0cba 0x14c43c834508c2 0x4006803f0492) (w 0x1dc2038c0290036 0xfdc22a80151172 0xfc1248053068a 0xa400d8001001a)) (q (w 0x5ea00ac071047a 0x3c41fb80b30e3e 0x7a416e844d01ce 0x15440d282ab0352) (w 0x72404e86410326 0x5410e82370472 0x6c0148001007e 0x1bf4385400d801a))) (q (q (w 0xf7c3b5401584b2 0x1a7c34e869b083e 0x6e27c86a30d42 0x101a014c00d0241) (w 0x1742029c58301d6 0x1762038c69b068e 0x13e41a385d708ae 0x14c038840308da)) (q (w 0xd4386856701a6 0x42a038c02902e6 0x7fa03cc6db044a 0x15401a405380a6) (w 0x34182827d0572 0x156038802910f2 0x186401a81e5008d 0x1c40068055060a))))))))) (q (q (q (q (q (q (q (q (w 0x1c4006806b0052 0xd2014c00d0b9e 0xc14090808f02e6 0x11c41cb85e080ab) (w 0x19a40c4840302ea 0x554338866d0cc6 0x1c6c0ba85ec80d7 0x19f2038c715112e)) (q (w 0x140a03ac2c700ea 0x1c435c407f85be 0x10ca038c1550db6 0x155410e867d076e) (w 0x15a42b782490f3a 0x107c3a5847103b2 0x1542e740818806 0x19a014c029001a))) (q (q (w 0x1ae436086bb0dea 0xf5a02ac6bf0d7a 0xae40c788770c6e 0x444086833f0322) (w 0x99c0a6805303ce 0xb9c06a878d016e 0x2b42af40678642 0xf5c164886f0676)) (q (w 0xd4029833f07b6 0x154014824700ce 0x19e12181d90002 0x115c21a80a70aa5) (w 0x195c3298403083e 0x21632a86590ca2 0x11c173807d02dd 0x1b3407a86c8808f)))) (q (q (q (w 0x94c13580e50da6 0xe8c1ca82870e46 0x21dc1ed83d706f6 0x1f419f805280fb) (w 0x19c02a8047006a 0x76412380850002 0x1bac35e40478052 0x1c72033c17102e6)) (q (w 0x1bd4033846d00ba 0x1af4360805508ae 0x3f409f40558d7e 0x16b42f6860d00e6) (w 0x101c20184690daa 0x10d40af846c811f 0x15e42b3854f011e 0x23e39584cf0e1a))) (q (q (w 0x22f41ff801d041d 0xd4c1a6843905b6 0x17641e185b507be 0x1b9c36886e10db6) (w 0x14fc386854f011e 0x10a43e7401d8b12 0x16c41ef80730356 0xa1436e86d70c22)) (q (w 0x14f4178408f8dc6 0x23c00e81e10b5a 0x1c340298567067e 0x5dc0b98179006a) (w 0x554000832100aa 0x2dc02e401d8052 0x107c23c85790e1a 0x149431f8551024a))))) (q (q (q (q (w 0x74124821d045a 0xd200ec0470052 0x741828121016e 0x1bd43b1401d8052) (w 0x1afc35e86c108ae 0x7629c801c806b 0x49423684030e11 0x1bdc03840478a4a)) (q (w 0x19a403c85ec80ab 0x1c605b87b880bb 0x63420c82a50a05 0x1d0c21983530352) (w 0x57c2eb86df0cde 0xc3c1f7845708be 0x10840cb876c80f3 0xd4c20b83ff011f))) (q (q (w 0x1764148845b07be 0xc3c03c86e70dc2 0x1bb4377846d07de 0x5dc03e40798806) (w 0x7ac204854680fb 0x19b423683df069a 0xa1436e85d50292 0x1b8c31c86890dca)) (q (w 0x6cc03e805d00f2 0x1fe429f833f008e 0x153c2b38579105e 0x1e6c2c48053006a) (w 0x173c00080710e1a 0x37201ac01d0052 0x1da023c19f0092 0x11e423e845507e2)))) (q (q (q (w 0x1aac22a83f080a7 0x894167838308f2 0xf6c00386c080bb 0x96421c833f05ae) (w 0x1c342a7840311ca 0xd340c58018800f 0x174404680af06a6 0x1b0c36d86690daa)) (q (w 0x15e441780070c62 0x1c343cd84ef0a9e 0x173c038800109ae 0xd421d801d0052) (w 0x1aa003c24703b2 0xce200cc6631002 0x148c176806b91da 0x11b422a83f10cc2))) (q (q (w 0x153c2a985210df6 0x100c3a58259067e 0xe2c23b4077883e 0xb6c03f407988ba) (w 0x3bc14b836680fb 0xd4c1f8850b0cc2 0x11b4238845508ea 0x153c2a985210df6)) (q (w 0x634254807d0866 0x196c332841f044e 0x17f403b81e30c36 0x178403c805302e6) (w 0x640bc81770b3a 0x6cc2e0841f0806 0x8d40294019813a 0xa400c8249043a)))))) (q (q (q (q (q (w 0x107c00380350a9a 0x63200cc01d013a 0x5e42ce81e300fa 0xcfc1a8866307b6) (w 0x11c416b845d08be 0x1bec21a843308da 0x642c0857f0aaa 0x186c04e85c10366)) (q (w 0x100c00e86650cb6 0x13a42f44019883e 0xd44170859080a7 0x1e6045823e80ef) (w 0x1dc35285a70c0e 0x1de0aa817502da 0x1dc1f282cf00a5 0x164c03c85da80a7))) (q (q (w 0x5e40bb82250bce 0x554029817300ea 0xcfc11e82c7083e 0xf0411a864080a7) (w 0xf6c10e867d07ca 0x11541f880530492 0xcfc16b843508da 0x155426885670af2)) (q (w 0x135c38688e5058e 0x107c00c823d0e4a 0x1c01a854d0052 0xe0c06d40198806) (w 0x17bc32180f3044a 0x5540b981770c1e 0x7a422840538d5a 0xeb42f782f90416)))) (q (q (q (w 0x92443b83d7046a 0x11541f886ad00a6 0xcfc1a8846d0d76 0x134426284b30ace) (w 0x8f426b870d11ca 0x6433585d30aa2 0xd400e854d0052 0x196200cc403000e)) (q (w 0x5cc0bc81770212 0xeb417c806a80a7 0x92443b83d7046a 0x1b0422a83f100a6) (w 0x159c19f87fd08da 0x135c38688e509a2 0x64338863f047a 0x742a680290806))) (q (q (w 0x15200cc007006a 0x8d435b405382ee 0x1742f680530492 0x8f420f870d0af2) (w 0x1b6c36286690daa 0x742a680290032 0x1aba003c007006a 0xaac3aa81e90172)) (q (w 0x1b743728655044a 0x6611e84d70966 0x1be42bb83d30d5d 0xa40aa81770d7a) (w 0x14e336823d0dca 0x1b403983990c21 0x9240ec85cf041a 0x8d41b085b100a6))))) (q (q (q (q (w 0x135c27780190be2 0x1b743368525047a 0x742a68029000e 0xe0c0164007806a) (w 0x17f430785db0c0a 0x105a00ec6110033 0x1f541ff8415008e 0x1d1c22d85670de6)) (q (w 0x7a41a3821308e2 0x107402686330b7e 0x7341e583df0366 0x8c43cf82050ca6) (w 0x195420186570c9a 0x1c0068647060a 0x4aa014c00d0ca2 0x134319820104c6))) (q (q (w 0x2240e683cb0856 0xa4016c2310f3e 0x5c0214029800e 0x95c01f802102e6) (w 0x15c2a681b1110e 0xa40fa8727042e 0x20a200bc0070462 0x1aec303820d03ca)) (q (w 0x1a40ec86630c82 0x1ee412184d709de 0x40038247051e 0x8600b85cf001a) (w 0xa0c1a682711179 0xf7c10684390842 0x169c37a825911ca 0x1ae435a85cb0d76)))) (q (q (q (w 0x19c33186bd0d7e 0xa62e7817302e2 0x151c1ff845b011d 0xf7c236834d06a6) (w 0x1aec0d986f511ca 0x1ad433d86290b96 0x190435e86bf0d72 0x1bec3cd882f0cc6)) (q (w 0x83a01ac5890a7e 0xd4c06283ed0842 0x1bc2a388bd069a 0xecc0d283df11ca) (w 0x154438484d9061a 0x1cac267809d0a4a 0x162429f879b105e 0xcdc16483d48087))) (q (q (w 0x208c23283150742 0x1c8c1298772808f 0x121c1e783a111b2 0x644026c04710fe) (w 0xa401a81770086 0x1244277853f0aaa 0x1c03884d70b12 0x173c00683210002)) (q (w 0x10a014c245002e 0xa3c11c82370f72 0x1c01080290492 0x5c2e7800d0642) (w 0xd6c22484b48043 0x5cc0b6835d05fe 0xa62a687eb01aa 0x113435281e90625))))))) (q (q (q (q (q (q (w 0x1bec236845507e2 0x1bd426b85890966 0x198c35e86bb0c0e 0x21343b940358a9a) (w 0x121c12b82010322 0x10e225844d04d2 0x14e30887810c19 0x213407382c30bbd)) (q (w 0x80422481610f56 0xe202ac3f703d2 0x27c0fd81f10b3e 0xb740b0807302fe) (w 0x2e42ef82a301e6 0x1f4c3e481a900aa 0x162426784b30df6 0x153421d872b09ae))) (q (q (w 0xe622a805308aa 0xb3421580650581 0x210c08e87730f4e 0x1eac426885d067a) (w 0x8040fb84490c96 0xe4021405387ee 0xa401a817702f2 0x34000854d00e2)) (q (w 0x1c01080170b9e 0xf62014c24502aa 0x1dc408e83570ee6 0xfdc029845304ae) (w 0xaac04e40398fd6 0x87411b81e90aa2 0xd401c8043089a 0x42a68071008a)))) (q (q (q (w 0x8400b85cf001a 0x52000c0070052 0x1e22a8489083a 0x8c4124803f07cd) (w 0xea411c8060801b 0x5e11b8738802b 0x1240fd819f0369 0x11e422183ff082e)) (q (w 0x194c20f83df0fae 0x1bcc201864d010a 0x1e742b387210faa 0x115c328870b0ad2) (w 0x1e92010c6550cae 0x7cc0c24029819e 0x114a01ac219042e 0x144201cc1f70b1e))) (q (q (w 0xd410c805b0016 0x1dbc0174035907e 0x1d6401d8874807f 0x1a7201dc02f0006) (w 0x1792022c60f0776 0x141432f869f0ada 0x18f41bb40498776 0x1cdc20f854480ab)) (q (w 0x15401740578916 0xf6418c811c80ab 0x1e1202ec02f007e 0x1d2c3c2405780ae) (w 0x1861fa860d0c22 0x1e2c1228007090d 0x16e41fa834700c2 0xeec306861102f2))))) (q (q (q (q (w 0x49c01780450f6a 0x1c141b583e2800f 0xfc02e83930946 0xd8c43d811d000e) (w 0xbc2a686990012 0x5dc02e4007824e 0x96202ec02f072a 0x1a8c2a7878b106e)) (q (w 0x9741fc84e5043a 0x11403981e10196 0x19630180ed0d3e 0x3041bd80490f09) (w 0x1942d18179094a 0x1a6c32f85e50c06 0x242a6805d000e 0xbc02287b50d32))) (q (q (w 0xc441844007824e 0x1563c5805506ea 0x1543c2822505e9 0x11400283630bb6) (w 0x15a032c6130bfa 0x5dc252801507ea 0x100c1ef8065072a 0x17f4308860d0c26)) (q (w 0x15e093802f008a 0x1543c282250035 0x1424583630bca 0x1f643c2401b8cbe) (w 0xf6400a833f05ae 0x6c1ca8177007e 0x1a6c32f869f0352 0x1a6400480570776)))) (q (q (q (w 0x49c01780450f6a 0xf3c0404007800e 0xa4c308860d067e 0xe443c2826b0092) (w 0x21ec1bb837b0726 0xb442a6805d06c6 0x122c1f980450596 0x1ed434c8009005e)) (q (w 0x8c3f88027003e 0x49c0028007004a 0x56074802e800f 0x6e1918327077d) (w 0x107c0e5856f08d6 0x1f1400a87850ffe 0x1ed4022848b0c26 0xeec308860d0806))) (q (q (w 0x14e402e80d0803f 0xbc2a686990012 0x11b2011c007024e 0x100c1ef81cb0ade) (w 0x1a6c350869f083e 0x5400f878509f2 0x11424587b50046 0x6a003c127000e)) (q (w 0x35c14540158ffe 0x17c16a401b800e 0x474135801f8536 0x14426827b0736) (w 0x1e5400380d70012 0x8e00d802f0726 0xf7c20f81cb0add 0x1b4c07284030e16)))))) (q (q (q (q (q (w 0x1b1436486cf0d9a 0xbc245885b04fa 0xb8c00f4025867e 0x6c0048005004a) (w 0x9ec19d802f109a 0x7e011800701ae 0x7c00d802d000d 0x18541fa87488047)) (q (w 0x122c308860f0bf6 0x1b9c2098446804f 0x122c3a5874703a6 0x15cc2778403091e) (w 0x15642285670e42 0x7842d9853d0445 0x21142b3872100aa 0x1b7c40286e080ab))) (q (q (w 0x21142b3872100aa 0xa1442f814880ab 0x8432c40578916 0x218c36d40218916) (w 0x122c02b80550db2 0x1b410181e90042 0xa6c3bf82d510b2 0x6c004802505c6)) (q (w 0x2134011801f040a 0xcfc42e82ed005e 0x1c06b827b0676 0x2f411a8298800f) (w 0x994017817705d2 0x7e003803a8037 0x22ac19d82f904f1 0x86004802f10b6)))) (q (q (q (w 0xfe2011c2370085 0x1acc2d281e10bbe 0x1abc35686610bce 0x183201dc0270772) (w 0x1dfa021c6ab0772 0x8c01d817904aa 0x80c2b282e90036 0x10c2a680050006)) (q (w 0xcfc171885d000e 0x97c096827b0676 0xbc00f80d70042 0x122411b82e88047) (w 0x1acc1dc861480ab 0x177c2a586ae80af 0x1ab433085e70b4a 0x15402b801d0772))) (q (q (w 0x95415984d302f2 0xc01188590036 0x21740038043000a 0x97c017812d05c6) (w 0x6e00f80d70042 0x1dcc1ec81770ae1 0x6c0fa85850a1a 0xc2c426854d0006)) (q (w 0xbc08e800510ba 0x35c003839b0012 0xee43544003803e 0x1c00180058c16) (w 0xe406c8003824e 0x18ec29440078a9a 0x26245850f0ece 0xf52003c127000d))))) (q (q (q (q (w 0x14408e82d502c6 0xbc3dd837705fa 0x6e15086990f7a 0x894167880f040d) (w 0x17f42ed841f0352 0xe543c280490c22 0x61c00d837b0726 0x23ac01c882d03d2)) (q (w 0xc017848b0f6a 0x1c2a680450f7a 0x8042294007824e 0xe443dd401b85fe) (w 0x6c3d58843030e 0x1e843e68003005e 0x1c2a682ff08a6 0x14041dc8626800f))) (q (q (w 0x16c12380988037 0x91c39a401d809e 0x2cc23f801d05aa 0x3c017877107aa) (w 0x50c06780d50036 0x119c1fb8003000e 0xfdc2788335023a 0xbc22684530ad6)) (q (w 0x33c06a801b001e 0x153400180070286 0x1abc1dc8610803b 0x16942ef80b0803f) (w 0xee435686490cc2 0x19241dc85fa8043 0x76100801c8047 0xee401084fd0cc1)))) (q (q (q (w 0xbc0bb81790032 0x9b438b40198046 0xcf419f845507ba 0xc0c474844f08a6) (w 0x190c12e404f83ee 0x181430785fd07ea 0x1d74011801f0042 0xbc3b98487043a)) (q (w 0xe9c01d4021800a 0x7c017801907b2 0x8401dc0570046 0x23ac4168449017a) (w 0xb54036804b00f6 0x9ac14e833f065e 0xbc42687ab05f2 0x7c027801b000a))) (q (q (w 0x1c0a1801d0086 0x1dcc1ea404b8006 0x14e400c404f805e 0xbe4135887700ae) (w 0x14025804f003e 0x743d5802f109a 0x119a025c0070286 0xbc19c835500a6)) (q (w 0x7402584530896 0x210a025c0070286 0x13e171811d05f2 0x14027854d0095) (w 0x1c0a1801d0f56 0x182003c127005e 0x6c200ec7850092 0xd601a821b045a)))))))) (q (q (q (q (q (w 0x183430987d70c21 0x1a7c3eb86a08097 0x1e1402583bb0d36 0xde41ba82950726) (w 0xcfc06c80a50152 0x1402027c759005e 0x72028c7530776 0x5e401a804908c6)) (q (w 0x21c1ca837b00c6 0x2a41ba83930f0a 0x1a6401f8051014a 0x1c022804f0eb2) (w 0xbc3da87bd0006 0x1a6c1dd860c803b 0x1a7c1dd8610806b 0x12c2018014807f))) (q (q (w 0x12430186130f8a 0xe4c1ca82950f0a 0x2ac1ba837906f6 0x1ed4416858f0306) (w 0x1d6401780070006 0x56022803f006a 0x122c44880a70a91 0x5201ac3df0806)) (q (w 0x560018051003a 0x7600581150a21 0x2c00180d909b5 0x1d6400a82a1003a) (w 0x45c3bb4015800e 0x120c243842f0472 0x63c0c38633008e 0xbc1c9878f030a)))) (q (q (q (w 0x7600a80070006 0xc0426a829b1085 0xe4c3ca801d019e 0x4200ec02f002a) (w 0x163c24188430856 0x21343b98007008e 0x140098015019e 0xbec4214011805e)) (q (w 0x6a01fc84d0026 0x46001801d0022 0xdcc17b83310f05 0x22c200ec02f0f1e) (w 0x13d4235826d05da 0x1bcc39086fb117a 0xf7c24585790afe 0xa5401a40458806))) (q (q (w 0x115c0018535003a 0x114004837b0afa 0x143c3b3832108ae 0x142428380030a52) (w 0x4400a80070006 0x1b243eb86d28013 0xfc36286cd0d9e 0x9201ac2950536)) (q (w 0xd5c01a84d50722 0x4c0678029067e 0x54003802f0012 0x33c2c540098022) (w 0xc0c180188027 0x33c01f82e307b2 0x5402b802f000a 0xee43074019803e))))) (q (q (q (w 0x24c01d40258d5a 0xaf402182d30306 0x4c19e83cf067e 0x1401f82e30032) (w 0x540678003005e 0x4c2c783388027 0xc00d80cf0022 0x1692004c0150012)) (q (w 0x45426d40118772 0xc150801d06ee 0xbc1c987950016 0x4e00a80070012) (w 0xf7c20f88510c9d 0x1b2436986670bd6 0x7436286cd0d9e 0x41426d837701ce))) (w 0x1c0018377022a 0xa84009800b002a 0x198012 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1048670),(1,1106015),(2,125908712407135),(3,1990751),(4,10604331103),(6,16980074656),(8,981863889979564048),(9,139102919049311),(10,14362591327),(11,139099832058001),(12,120960977191007),(15,119857371545695),(16,2821376419429758510781252608997769107963895822),(17,119857371406382),(18,119857371496543),(19,76168156455423907791044638),(21,119311374540951),(22,139104463020219),(23,1835103),(25,1139531665762648237),(27,16617053857904990317674203731435069449),(28,16309305491),(33,119857371463775),(34,943375293978426656978625159263),(35,1139545412141326551),(38,76473487341701395251691681),(43,1135026963469008991),(44,14832722075),(74,1013430877136027858),(114,138554707320949),(127,1414163272302936090),(129,708174850526816272957429399599),(141,981886983952629915),(142,1026944424327389378),(147,1302623),(173,1906700021816972425492386522808334),(176,1414162721943142426),(204,626470808008033895926828556430),(215,12483657899),(304,564568668035172474570910457991),(305,9335142488417951441051),(319,837756402579406875),(347,19276138641317083673341247239772938254),(386,6308741166),(404,14020088509202183315548),(431,2089335797133173826439968242941962),(434,8043492070650799079567),(462,981870488190181403),(485,139104463192252),(505,233),(594,15101296785),(606,3449113),(616,3547423),(621,1089973374472568966),(629,3481903),(634,13651113095330943262802),(647,80273610948720),(658,1409136),(678,227),(693,133605831123122),(716,1139543762471190745),(753,26297162121886493921386510),(793,139100771729578),(828,264946673646399610962649014289),(912,3383667),(915,133603280773290),(926,34458075442046894512341010),(933,4612194984016065790000),(936,123705729663118),(943,3416379),(952,9335079445721628819616),(953,9335079445721964413122),(954,139102986281120),(957,76472970819353232557736090),(971,3449175),(972,1906764406486890646808698917437462),(975,16980418748),(1000,1835137),(1005,1139544860908945597),(1008,102262097961003),(1028,139100771664026),(1041,16443654361),(1047,3416427),(1048,139104597278907),(1057,8412728725739308417174),(1069,8412728726839155589314),(1077,87971601735814),(1087,1139544861244612796),(1129,133603280773274),(1132,1089990971088363721)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1246461 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x1ec1f9803d0525 0x9ac42d827505aa 0x3c001802f023a 0xca200dc0150012) (w 0x1b4c072801d808a 0x1b1436686cf0d92 0xdec00a80070036 0xe4400482a10026)) (q (w 0x4e0178019071e 0x7200cc2ed09e9 0x8200dc37b08ae 0x1b405d88091046) (w 0x46c26d81af0332 0xf642528177005a 0x166408e842b057e 0xc1aa835710b6))) (q (q (w 0x24005800f000e 0x4c0178015000a 0x13402387da8007 0xf54171802f000e) (w 0x2400780030ee2 0x4c0178015000a 0x2e1ab88d88007 0x2400787730005)) (q (w 0x54009800b000a 0x42001c02f000e 0x7c3a5802703c2 0x12940118057004a) (w 0xc021802f067e 0x6419b40058026 0x5dc08182c908ae 0x1c8401782eb0046)))) (q (q (q (w 0x10cc2ad854f09a2 0x122c1ea83d705ae 0x1420f8403005e 0x15c0218007002a) (w 0x4c012801f0006 0x1ac41dc8612800b 0x1400d80568013 0x7c02180150006)) (q (w 0x4c01280070012 0x714411887e8007 0xa002c3930b32 0x2d401b4003824e) (w 0x1b92003c0e101c6 0x2004c4990926 0x126436e40018006 0x3e24c86ae8017))) (q (q (w 0x1b5a008c4990c21 0x1f4400040138932 0x66001813e802b 0xc1200dc0030655) (w 0xc0ad401d8006 0x31c0018798803f 0x3b400c4003891a 0x8602c82d48033)) (q (w 0x31c00d402387a2 0x8cc019401b868e 0x9e24c869e804b 0xf443b983cf0525) (w 0xf64010814e8053 0x5cc1ed802b0043 0xccc010402b8ea2 0x5cc1ed87510056))))) (q (q (q (q (w 0xe4c1ce80028043 0x1952001c009068e 0x5e430885b100e6 0x21ac287402b82e6) (w 0x1b3434582610106 0xbe2468000805b 0xce06780d70a1d 0x9201ac0ab06c9)) (q (w 0x12642924025874a 0x240bc8017006f 0xf5200bc0010fa2 0xc408e83350052) (w 0x15ac229869f067e 0x153400d80e101be 0x1cf4051809b07e6 0x1a2c2ea86cb0876))) (q (q (w 0x6e05f81e90d9a 0xcc020835f0025 0x105a009c6890d96 0x10fc003841b0552) (w 0x1a7c1a385e305de 0x6c37181ed0026 0x7a40ca8203017e 0x3fc0b081d703f6)) (q (w 0x20bc25e879709d6 0x132c26681dd0ebe 0x9fc00c801f0992 0x4e400581770be2) (w 0x1a24365866d0c72 0x17540ae80730fc2 0x1dea003c0090fa2 0x19e400f800f01ce)))) (q (q (q (w 0x574003824903b2 0x6cc11b80730baa 0x149434585b10fc2 0x2c3e886cd0cda) (w 0x1e24c8009003a 0xe4c3b9802d0041 0x14943b88775079a 0x1f440b986cd0d16)) (q (w 0x1c00884990012 0x1e00b8001005e 0x234c01c83930231 0x6b40de83cb0912) (w 0x9c00185d48017 0x554011826d0932 0xe0b9801102ee 0x17c401582b70dc5))) (q (q (w 0x20c422a8499004e 0x2400780350006 0x5cc008817702aa 0x1404a400383d2) (w 0x98c42180030726 0x18cc39388090402 0x1e7c0bb81730016 0xdc2a680250462)) (q (w 0x2400680010012 0x54003802f0002 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h55 h59 h60 h61 h91 h92 h96 h103 h111 h123 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u28 := (R u92 Z1394 92)
  have u90 := (R u96 (R u92 (R u91 Z1421 91) 92) 96)
  have u84 := (R u96 (R u92 (R u91 Z1425 91) 92) 96)
  have u76 := (R u96 (R u92 (R u91 Z1426 91) 92) 96)
  have u124 := (R u96 (R u92 (R u91 Z1427 91) 92) 96)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u95 := (R u127 (R u96 (R u91 Z1586 91) 96) 127)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u120 := (R u127 (R u119 (R u103 Z2840 103) 119) 127)
  have u117 := (R u127 (R u119 (R u103 Z2846 103) 119) 127)
  have u115 := (R u127 (R u119 (R u103 Z2849 103) 119) 127)
  have u87 := (R u127 (R u119 (R u103 Z2852 103) 119) 127)
  have good : Claims4 f s1246461 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u92 (R u91 Z1370 91) 92),(R (R Z2619 u55 55) u59 59),Z3968⟩,⟨(R u103 Z335 103),(R u34 Z1802 34),Z3222,Z4090⟩,⟨Z650,Z2103,Z3613,Z650⟩,⟨(R u18 (R u1 Z840 1) 18),Z2338,Z3877,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R u65 Z118 65),Z1507,Z2756,Z3995⟩,⟨(R u1 Z423 1),(R u103 Z1893 103),Z3319,Z4121⟩,⟨Z671,Z2170,Z3733,Z671⟩,⟨(R u18 Z974 18),Z2367,Z3905,(R u18 Z974 18)⟩⟩,⟨⟨Z194,(R u63 Z1573 63),(R (R Z2933 u59 59) u61 61),(R Z4018 u87 87)⟩,⟨Z513,Z1955,Z3439,Z4140⟩,⟨Z749,(R u60 Z2226 60),Z3789,Z749⟩,⟨(R u82 Z1115 82),Z2446,(R Z3924 u76 76),(R u82 Z1115 82)⟩⟩,⟨⟨Z276,(R u98 Z1736 98),Z2997,Z4055⟩,⟨(R Z588 u28 28),Z2031,Z3510,(R Z4161 u117 117)⟩,⟨Z786,Z2283,Z3837,Z786⟩,⟨Z1192,Z2511,Z3945,Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1470 u61 61),(R u60 Z2655 60),Z3973⟩,⟨Z360,(R u98 Z1827 98),(R (R Z3227 u125 125) u128 128),(R Z4095 u120 120)⟩,⟨Z656,Z2114,Z3639,Z656⟩,⟨(R u82 (R u65 Z866 65) 82),Z2345,Z3883,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1520,Z2768,Z3999⟩,⟨(R u65 Z447 65),(R u34 Z1911 34),Z3328,Z4126⟩,⟨Z694,(R Z2191 u59 59),Z3756,Z694⟩,⟨Z1038,Z2371,Z3910,Z1038⟩⟩,⟨⟨(R u1 Z213 1),(R (R u96 (R Z1656 u95 95) 96) u128 128),Z2948,(R Z4024 u87 87)⟩,⟨Z521,(R u119 (R u103 Z1990 103) 119),Z3462,(R Z4144 u117 117)⟩,⟨Z761,(R u60 Z2235 60),Z3805,Z761⟩,⟨Z1126,Z2460,(R Z3930 u76 76),Z1126⟩⟩,⟨⟨(R Z296 u66 66),(R u98 Z1742 98),(R u60 Z3085 60),(R Z4059 u115 115)⟩,⟨Z619,(R u103 Z2044 103),Z3539,Z619⟩,⟨Z795,(R Z2302 u61 61),Z3859,Z795⟩,⟨Z1235,(R u34 (R u18 Z2551 18) 34),Z3952,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1490,(R (R (R (R Z2695 u84 84) u115 115) u120 120) u124 124),(R Z3977 u120 120)⟩,⟨Z400,(R u98 Z1840 98),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4102⟩,⟨Z660,(R u98 Z2145 98),Z3651,Z660⟩,⟨(R u82 Z912 82),Z2357,(R Z3895 u76 76),(R u82 Z912 82)⟩⟩,⟨⟨Z141,(R u96 Z1530 96),Z2871,(R Z4005 u115 115)⟩,⟨Z459,(R u98 Z1936 98),Z3337,Z4130⟩,⟨Z718,Z2200,Z3761,Z718⟩,⟨(R (R Z1072 u87 87) u117 117),(R u63 Z2385 63),(R Z3914 u120 120),(R (R Z1072 u87 87) u117 117)⟩⟩,⟨⟨(R u65 Z231 65),(R u34 (R u1 Z1669 1) 34),(R Z2962 u123 123),(R (R Z4028 u87 87) u115 115)⟩,⟨(R u91 Z555 91),(R u119 (R u103 Z2000 103) 119),Z3467,Z4151⟩,⟨(R (R Z775 u95 95) u111 111),(R u60 Z2242 60),Z3827,(R (R Z775 u95 95) u111 111)⟩,⟨(R Z1151 u55 55),Z2476,(R (R Z3934 u76 76) u115 115),(R Z1151 u55 55)⟩⟩,⟨⟨Z306,(R Z1768 u39 39),(R u60 (R (R Z3096 u28 28) u59 59) 60),Z4064⟩,⟨Z628,Z2074,Z3553,Z628⟩,⟨(R u96 Z811 96),Z2320,Z3863,(R u96 Z811 96)⟩,⟨(R Z1259 u27 27),(R u98 (R u82 Z2577 82) 98),(R Z3957 u120 120),(R Z1259 u27 27)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1497 u95 95) u125 125),(R (R Z2724 u55 55) u61 61),(R Z3982 u87 87)⟩,⟨(R u1 Z408 1),(R Z1874 u39 39),(R u63 (R u60 Z3269 60) 63),Z4117⟩,⟨Z666,(R u98 Z2157 98),Z3716,Z666⟩,⟨Z936,Z2362,Z3899,Z936⟩⟩,⟨⟨(R Z163 u2 2),(R u96 Z1542 96),(R Z2884 u55 55),(R Z4009 u120 120)⟩,⟨Z478,(R u98 Z1944 98),Z3375,(R Z4135 u115 115)⟩,⟨Z724,(R (R Z2219 u111 111) u123 123),Z3774,Z724⟩,⟨(R u82 Z1103 82),(R u63 Z2398 63),(R Z3919 u76 76),(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 (R u65 Z1695 65) 98),(R u60 Z2968 60),(R Z4033 u87 87)⟩,⟨(R Z560 u76 76),Z2025,Z3495,(R Z4155 u115 115)⟩,⟨Z779,(R (R Z2273 u76 76) u124 124),Z3831,Z779⟩,⟨Z1182,(R (R Z2485 u111 111) u128 128),(R Z3939 u76 76),Z1182⟩⟩,⟨⟨Z328,Z1781,(R Z3199 u61 61),Z4084⟩,⟨Z645,Z2093,Z3593,Z645⟩,⟨(R u96 Z823 96),(R (R Z2328 u111 111) u125 125),Z3873,(R u96 Z823 96)⟩,⟨(R Z1286 u90 90),Z2598,Z3962,(R Z1286 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R u91 Z1393 91) u95 95) u123 123),(R u60 Z2652 60),Z3970⟩,⟨(R u103 Z341 103),(R u34 Z1810 34),(R (R Z3224 u125 125) u128 128),(R Z4092 u115 115)⟩,⟨Z652,Z2106,Z3620,Z652⟩,⟨(R u82 (R u65 Z859 65) 82),Z2339,Z3880,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R u65 Z125 65),Z1508,Z2757,Z3996⟩,⟨(R u1 Z426 1),(R Z1903 u117 117),Z3321,Z4123⟩,⟨Z681,Z2171,Z3735,Z681⟩,⟨(R u18 Z983 18),Z2368,Z3907,(R u18 Z983 18)⟩⟩,⟨⟨(R u1 Z200 1),(R u96 (R u92 Z1643 92) 96),(R (R Z2934 u59 59) u61 61),(R Z4020 u87 87)⟩,⟨Z516,(R u103 Z1985 103),Z3452,(R Z4141 u115 115)⟩,⟨Z751,(R u60 Z2229 60),Z3792,Z751⟩,⟨(R u82 Z1119 82),Z2456,(R Z3926 u76 76),(R u82 Z1119 82)⟩⟩,⟨⟨Z277,(R u98 Z1737 98),(R (R Z3013 u90 90) u124 124),Z4056⟩,⟨(R Z590 u28 28),(R u103 Z2039 103),Z3517,(R Z4162 u120 120)⟩,⟨Z788,(R Z2297 u61 61),Z3841,Z788⟩,⟨Z1201,Z2512,Z3948,Z1201⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1471 u61 61),(R u60 Z2656 60),Z3974⟩,⟨Z363,(R u98 Z1829 98),(R u63 Z3235 63),(R Z4096 u120 120)⟩,⟨Z657,Z2115,Z3641,Z657⟩,⟨(R u18 Z890 18),Z2348,Z3884,(R u18 Z890 18)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1521 u32 32),Z2799,Z4000⟩,⟨(R u65 Z449 65),(R u34 Z1922 34),Z3331,(R Z4127 u115 115)⟩,⟨Z695,(R Z2193 u59 59),Z3758,Z695⟩,⟨Z1044,Z2377,Z3911,Z1044⟩⟩,⟨⟨(R u65 Z221 65),(R u34 (R u1 Z1663 1) 34),(R (R Z2959 u123 123) u125 125),(R Z4025 u87 87)⟩,⟨(R u91 Z550 91),(R u119 (R u103 Z1994 103) 119),Z3463,(R Z4145 u120 120)⟩,⟨(R Z771 u95 95),Z2236,Z3806,(R Z771 u95 95)⟩,⟨Z1130,Z2461,(R Z3931 u76 76),Z1130⟩⟩,⟨⟨(R Z299 u66 66),(R u98 (R Z1745 u66 66) 98),(R u60 (R Z3092 u59 59) 60),(R Z4060 u117 117)⟩,⟨Z620,(R u103 Z2046 103),Z3540,Z620⟩,⟨Z805,Z2307,Z3860,Z805⟩,⟨Z1242,(R u34 (R u18 Z2557 18) 34),Z3954,Z1242⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1494 u95 95),Z2707,Z3978⟩,⟨Z401,Z1850,(R u63 (R u60 Z3265 60) 63),Z4114⟩,⟨Z663,(R u98 Z2148 98),Z3663,Z663⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u84 84) u90 90),Z2358,Z3896,(R (R (R u82 (R Z916 u66 66) 82) u84 84) u90 90)⟩⟩,⟨⟨Z146,Z1535,(R Z2880 u55 55),(R Z4006 u115 115)⟩,⟨Z460,(R u98 Z1937 98),Z3339,Z4132⟩,⟨Z720,Z2205,Z3762,Z720⟩,⟨Z1076,(R u63 Z2388 63),Z3915,Z1076⟩⟩,⟨⟨(R u65 Z232 65),(R u98 (R u65 Z1689 65) 98),(R (R Z2964 u123 123) u125 125),(R (R Z4029 u87 87) u117 117)⟩,⟨Z556,(R u119 (R u103 Z2003 103) 119),Z3488,Z4152⟩,⟨(R (R Z776 u95 95) u111 111),(R u60 Z2243 60),Z3828,(R (R Z776 u95 95) u111 111)⟩,⟨(R Z1153 u55 55),Z2479,(R (R Z3935 u76 76) u117 117),(R Z1153 u55 55)⟩⟩,⟨⟨Z308,(R Z1769 u39 39),Z3177,Z4081⟩,⟨Z630,Z2076,Z3560,Z630⟩,⟨(R u96 Z813 96),(R (R Z2323 u111 111) u125 125),Z3864,(R u96 Z813 96)⟩,⟨(R u91 Z1273 91),(R u98 (R u82 Z2583 82) 98),Z3958,(R u91 Z1273 91)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1499 u95 95) u125 125),(R (R Z2726 u55 55) u61 61),Z3985⟩,⟨(R u1 Z414 1),(R u103 Z1880 103),(R u63 (R u60 Z3270 60) 63),(R Z4118 u115 115)⟩,⟨Z667,(R u98 Z2158 98),Z3718,Z667⟩,⟨(R Z941 u27 27),Z2363,(R Z3900 u87 87),(R Z941 u27 27)⟩⟩,⟨⟨Z174,(R Z1551 u90 90),Z2912,(R Z4010 u120 120)⟩,⟨(R (R Z507 u66 66) u76 76),(R u98 Z1948 98),Z3399,(R Z4136 u117 117)⟩,⟨Z735,(R (R Z2221 u111 111) u123 123),Z3784,Z735⟩,⟨(R u82 Z1107 82),(R u63 Z2401 63),(R Z3920 u76 76),(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u34 (R Z1729 u2 2) 34),(R u60 Z2969 60),Z4051⟩,⟨Z569,Z2027,Z3496,(R Z4157 u115 115)⟩,⟨Z781,(R (R Z2275 u76 76) u124 124),Z3832,Z781⟩,⟨Z1186,(R (R Z2486 u111 111) u128 128),Z3940,Z1186⟩⟩,⟨⟨(R u103 Z330 103),(R u103 Z1790 103),(R Z3200 u61 61),Z4085⟩,⟨Z646,Z2094,Z3594,Z646⟩,⟨(R u18 (R u1 Z833 1) 18),Z2329,Z3874,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u18 Z1293 18),Z2604,(R Z3963 u87 87),(R u18 Z1293 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1447,Z2653,Z3971⟩,⟨(R u103 Z344 103),(R u34 Z1815 34),(R (R Z3225 u125 125) u128 128),(R Z4093 u117 117)⟩,⟨Z653,Z2109,Z3632,Z653⟩,⟨(R u82 (R u65 Z862 65) 82),Z2342,Z3881,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R u65 Z126 65),Z1510,Z2761,Z3997⟩,⟨(R u65 Z443 65),(R u34 Z1906 34),Z3325,Z4124⟩,⟨Z690,Z2174,Z3737,Z690⟩,⟨(R Z995 u28 28),Z2369,Z3908,(R Z995 u28 28)⟩⟩,⟨⟨(R u1 Z201 1),(R u96 (R u92 Z1644 92) 96),(R (R Z2935 u59 59) u61 61),(R Z4021 u87 87)⟩,⟨Z517,(R u119 (R u103 Z1987 103) 119),Z3458,(R Z4142 u115 115)⟩,⟨Z752,Z2230,Z3801,Z752⟩,⟨(R u82 Z1120 82),Z2458,(R Z3927 u76 76),(R u82 Z1120 82)⟩⟩,⟨⟨Z283,(R u98 Z1739 98),(R (R Z3015 u90 90) u124 124),Z4057⟩,⟨(R Z591 u28 28),(R u103 Z2041 103),Z3536,(R Z4164 u120 120)⟩,⟨Z790,(R Z2299 u61 61),Z3854,Z790⟩,⟨(R u96 Z1222 96),(R (R Z2537 u115 115) u117 117),Z3950,(R u96 Z1222 96)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1473 u61 61),(R u60 Z2664 60),(R Z3975 u115 115)⟩,⟨Z378,(R u98 Z1836 98),(R u63 Z3236 63),Z4097⟩,⟨Z658,(R u34 Z2119 34),Z3644,Z658⟩,⟨(R u18 (R Z900 u2 2) 18),Z2349,Z3885,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u65 Z130 65),(R u96 Z1528 96),(R (R Z2800 u117 117) u120 120),Z4002⟩,⟨(R u65 Z450 65),(R u34 Z1924 34),Z3333,(R Z4128 u117 117)⟩,⟨Z700,(R Z2195 u59 59),Z3759,Z700⟩,⟨Z1057,Z2380,(R Z3912 u115 115),Z1057⟩⟩,⟨⟨(R u65 Z225 65),(R u34 (R u1 Z1666 1) 34),(R (R Z2960 u123 123) u125 125),(R Z4026 u87 87)⟩,⟨Z551,(R u119 (R u103 Z1996 103) 119),Z3464,(R Z4146 u120 120)⟩,⟨(R (R Z773 u95 95) u111 111),(R u60 Z2239 60),Z3823,(R (R Z773 u95 95) u111 111)⟩,⟨Z1134,Z2472,(R Z3932 u76 76),Z1134⟩⟩,⟨⟨Z300,Z1746,(R u60 (R (R Z3093 u28 28) u59 59) 60),(R Z4061 u120 120)⟩,⟨Z621,Z2064,Z3542,Z621⟩,⟨(R u96 Z806 96),Z2309,Z3861,(R u96 Z806 96)⟩,⟨Z1254,(R u34 (R u18 Z2560 18) 34),(R Z3955 u115 115),Z1254⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z1495 u95 95) u125 125),(R (R Z2721 u55 55) u61 61),Z3980⟩,⟨Z402,Z1852,(R u63 Z3266 63),Z4115⟩,⟨Z664,(R u98 Z2151 98),Z3665,Z664⟩,⟨Z917,Z2359,Z3897,Z917⟩⟩,⟨⟨Z158,(R u96 Z1540 96),(R Z2881 u55 55),(R Z4007 u117 117)⟩,⟨Z471,(R u98 Z1942 98),Z3341,Z4133⟩,⟨Z721,Z2211,Z3763,Z721⟩,⟨(R u18 Z1081 18),(R u63 Z2392 63),Z3917,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z233 65),(R u98 (R u65 Z1692 65) 98),Z2965,(R (R Z4030 u87 87) u120 120)⟩,⟨(R u91 Z557 91),(R (R u103 Z2006 103) u111 111),Z3491,(R (R Z4153 u115 115) u117 117)⟩,⟨Z777,Z2250,Z3829,Z777⟩,⟨(R Z1154 u55 55),(R (R Z2482 u111 111) u128 128),(R (R Z3936 u76 76) u120 120),(R Z1154 u55 55)⟩⟩,⟨⟨Z314,(R u103 Z1777 103),Z3196,Z4082⟩,⟨Z632,Z2083,Z3589,Z632⟩,⟨(R u96 Z817 96),(R (R Z2325 u111 111) u125 125),Z3866,(R u96 Z817 96)⟩,⟨(R u91 Z1274 91),(R u98 (R u82 Z2586 82) 98),Z3960,(R u91 Z1274 91)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1500,Z2753,Z3986⟩,⟨(R u1 Z417 1),(R u103 Z1882 103),(R u63 Z3272 63),(R Z4119 u117 117)⟩,⟨Z668,(R u98 Z2160 98),Z3719,Z668⟩,⟨(R (R (R Z966 u84 84) u87 87) u115 115),Z2364,Z3902,(R (R (R Z966 u84 84) u87 87) u115 115)⟩⟩,⟨⟨(R (R (R Z188 u66 66) u76 76) u84 84),(R u63 Z1568 63),Z2921,Z4012⟩,⟨(R (R (R Z509 u66 66) u76 76) u90 90),(R u98 Z1949 98),Z3434,(R Z4137 u120 120)⟩,⟨Z747,(R (R Z2222 u111 111) u123 123),Z3786,Z747⟩,⟨(R u82 Z1109 82),Z2435,(R Z3921 u76 76),(R u82 Z1109 82)⟩⟩,⟨⟨Z244,(R u98 Z1732 98),(R u60 Z2977 60),Z4052⟩,⟨Z574,Z2028,Z3500,(R (R Z4158 u117 117) u120 120)⟩,⟨Z782,Z2276,Z3833,Z782⟩,⟨Z1188,Z2488,Z3942,Z1188⟩⟩,⟨⟨Z331,(R Z1796 u115 115),(R Z3201 u61 61),Z4086⟩,⟨Z647,Z2096,Z3596,Z647⟩,⟨(R u18 (R u1 Z836 1) 18),Z2332,Z3875,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u18 Z1297 18),(R (R Z2615 u55 55) u59 59),Z3965,(R u18 Z1297 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1469 u61 61),Z2654,Z3972⟩,⟨(R Z347 u87 87),(R u98 Z1826 98),(R (R Z3226 u125 125) u128 128),(R Z4094 u117 117)⟩,⟨Z654,Z2112,Z3633,Z654⟩,⟨(R u82 (R u65 Z864 65) 82),Z2343,Z3882,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1519,Z2767,Z3998⟩,⟨(R u65 Z446 65),(R u34 Z1910 34),Z3327,Z4125⟩,⟨Z693,Z2175,Z3739,Z693⟩,⟨Z1023,Z2370,Z3909,Z1023⟩⟩,⟨⟨(R u1 Z212 1),(R u96 (R u92 Z1649 92) 96),(R (R Z2938 u59 59) u61 61),(R Z4023 u87 87)⟩,⟨Z519,(R u103 Z1988 103),Z3460,(R Z4143 u117 117)⟩,⟨Z755,(R u60 Z2233 60),Z3803,Z755⟩,⟨(R u82 Z1121 82),Z2459,(R Z3929 u76 76),(R u82 Z1121 82)⟩⟩,⟨⟨(R Z295 u66 66),(R u98 Z1740 98),(R (R Z3017 u90 90) u124 124),Z4058⟩,⟨Z618,(R u103 Z2042 103),Z3538,Z4166⟩,⟨Z792,(R Z2300 u61 61),Z3858,Z792⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z2538 u115 115),Z3951,(R (R (R Z1231 u84 84) u87 87) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1479,(R u60 Z2665 60),(R Z3976 u117 117)⟩,⟨Z382,(R u98 Z1838 98),(R u63 Z3246 63),Z4098⟩,⟨Z659,(R u34 Z2131 34),Z3649,Z659⟩,⟨(R u82 Z902 82),Z2356,Z3886,(R u82 Z902 82)⟩⟩,⟨⟨Z139,(R u96 Z1529 96),(R (R Z2802 u117 117) u120 120),Z4004⟩,⟨(R u65 Z452 65),(R u98 Z1932 98),Z3335,(R Z4129 u120 120)⟩,⟨Z701,Z2198,Z3760,Z701⟩,⟨(R (R Z1071 u87 87) u117 117),Z2381,(R Z3913 u117 117),(R (R Z1071 u87 87) u117 117)⟩⟩,⟨⟨(R u65 Z227 65),(R u34 (R u1 Z1668 1) 34),(R (R Z2961 u123 123) u125 125),(R Z4027 u87 87)⟩,⟨(R u91 Z554 91),(R u103 Z1997 103),Z3465,Z4148⟩,⟨(R (R Z774 u95 95) u111 111),(R u60 Z2240 60),Z3826,(R (R Z774 u95 95) u111 111)⟩,⟨Z1140,Z2474,(R Z3933 u76 76),Z1140⟩⟩,⟨⟨Z303,Z1754,(R u60 (R (R Z3094 u28 28) u59 59) 60),Z4062⟩,⟨Z622,Z2067,Z3543,Z622⟩,⟨Z807,Z2311,Z3862,Z807⟩,⟨(R Z1256 u27 27),(R u34 (R u18 Z2561 18) 34),(R Z3956 u117 117),(R Z1256 u27 27)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z1496 u95 95) u125 125),(R (R Z2722 u55 55) u61 61),(R Z3981 u87 87)⟩,⟨Z403,Z1860,(R u63 Z3267 63),Z4116⟩,⟨Z665,(R u98 Z2154 98),Z3670,Z665⟩,⟨Z924,Z2361,Z3898,Z924⟩⟩,⟨⟨Z159,(R u96 Z1541 96),(R Z2883 u55 55),(R Z4008 u117 117)⟩,⟨Z472,(R u98 Z1943 98),Z3352,Z4134⟩,⟨Z723,(R (R Z2217 u111 111) u123 123),Z3764,Z723⟩,⟨(R u18 Z1095 18),(R u63 Z2394 63),(R Z3918 u76 76),(R u18 Z1095 18)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 (R u65 Z1694 65) 98),(R u60 Z2966 60),(R Z4031 u87 87)⟩,⟨(R u91 Z558 91),Z2011,Z3493,(R (R Z4154 u115 115) u120 120)⟩,⟨Z778,Z2254,Z3830,Z778⟩,⟨(R Z1155 u55 55),(R (R Z2484 u111 111) u128 128),(R Z3937 u76 76),(R Z1155 u55 55)⟩⟩,⟨⟨Z317,(R u103 Z1779 103),(R Z3198 u61 61),Z4083⟩,⟨Z634,Z2091,Z3591,Z634⟩,⟨(R u96 Z819 96),(R (R Z2326 u111 111) u125 125),Z3868,(R u96 Z819 96)⟩,⟨(R u91 Z1277 91),(R u98 (R u82 Z2587 82) 98),Z3961,(R u91 Z1277 91)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1506,Z2755,Z3992⟩,⟨(R u1 Z420 1),Z1887,Z3317,(R Z4120 u120 120)⟩,⟨Z669,(R u98 Z2161 98),Z3722,Z669⟩,⟨(R u18 Z971 18),Z2365,Z3904,(R u18 Z971 18)⟩⟩,⟨⟨(R (R (R Z191 u66 66) u76 76) u84 84),(R u63 Z1569 63),Z2932,Z4016⟩,⟨Z512,(R u98 Z1950 98),Z3437,Z4138⟩,⟨Z748,Z2223,Z3787,Z748⟩,⟨(R u82 Z1114 82),Z2440,(R (R Z3922 u76 76) u87 87),(R u82 Z1114 82)⟩⟩,⟨⟨(R Z270 u2 2),(R u98 Z1735 98),(R u60 Z2978 60),Z4054⟩,⟨(R Z586 u28 28),Z2030,Z3506,(R Z4159 u117 117)⟩,⟨Z784,Z2281,Z3835,Z784⟩,⟨Z1189,Z2499,(R Z3943 u87 87),Z1189⟩⟩,⟨⟨(R u103 Z333 103),Z1799,Z3220,Z4088⟩,⟨Z648,Z2102,Z3602,Z648⟩,⟨(R u18 (R u1 Z838 1) 18),Z2333,Z3876,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u92 (R u91 Z1369 91) 92),(R (R Z2616 u55 55) u59 59),Z3967,(R u92 (R u91 Z1369 91) 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
