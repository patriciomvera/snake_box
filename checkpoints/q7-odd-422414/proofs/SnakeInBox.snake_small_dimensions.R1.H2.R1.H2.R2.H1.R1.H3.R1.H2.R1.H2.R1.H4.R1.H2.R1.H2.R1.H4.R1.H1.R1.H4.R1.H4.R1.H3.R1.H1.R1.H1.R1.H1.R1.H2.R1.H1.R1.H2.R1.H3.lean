import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2577738 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 106115557073053) (lf 7584211023) (lf 105565599039546)) (node (lf 1286173) (lf 7315628109) (lf 9298276040563618513076) (lf 16107044954)) (node (lf 783720904639398026) (lf 14564368533) (lf 1056879) (lf 783720904639398026)) (node (lf 1482805) (lf 1089996469384528034) (lf 12885426200) (lf 1482805))) (node (node (lf 11476787339) (lf 4722659250934043246624) (lf 4722875450107926216784) (lf 12885639232)) (node (lf 53330676293661) (lf 4058707078566841466894) (lf 136905641238745) (lf 16644874360)) (node (lf 97318524510351) (lf 136904298930389) (lf 8658067569) (lf 97318524510351)) (node (lf 12349489318) (lf 131407277777063) (lf 105563585773596) (lf 12349489318))) (node (node (lf 96216999387275) (lf 1745091) (lf 1085498367650955440) (lf 15435874371)) (node (lf 1482921) (lf 62127843418129) (lf 8255332443) (lf 138555109113976)) (node (lf 62126769446959) (lf 123709890928797) (lf 3326259) (lf 62126769446959)) (node (lf 4501284810151336230938) (lf 132506789404841) (lf 1597603) (lf 4501284810151336230938))) (node (node (lf 3422773267) (lf 14564270279) (lf 1126034063570387122) (lf 138552290541646)) (node (lf 11342766217) (lf 8265082710607389065360) (lf 139105067245789) (lf 11342766217)) (node (lf 132503030833297) (lf 53332555800657) (lf 13087408144) (lf 132503030833297)) (node (lf 35738222026797) (lf 68727060930667) (lf 102266258800686) (lf 35738222026797)))) (node (node (node (lf 2617368583) (lf 139100905906333) (lf 7449960495) (lf 12482986042)) (node (lf 990878240020267148) (lf 13758980237) (lf 8121147507) (lf 15369764960)) (node (lf 12684992683) (lf 65426915254355) (lf 1007727) (lf 12684992683)) (node (lf 12685058227) (lf 1876195) (lf 737304) (lf 12685058227))) (node (node (lf 13624500363) (lf 106115490054320) (lf 132507192107241) (lf 12885770304)) (node (lf 53330676293649) (lf 114912858267791) (lf 136905574121688) (lf 133056342933606)) (node (lf 131403519221903) (lf 4501428942933745877066) (lf 8658034785) (lf 131403519221903)) (node (lf 66524816023577) (lf 1071984270166999238) (lf 10469720092) (lf 66524816023577))) (node (node (lf 11745222795) (lf 1745101) (lf 4501537042520553046098) (lf 16241942642)) (node (lf 1876149) (lf 123709085573321) (lf 8255135803) (lf 1876149)) (node (lf 62126769446929) (lf 139103053717661) (lf 3342661) (lf 62126769446929)) (node (lf 103916399648923) (lf 136905372803241) (lf 737315) (lf 103916399648923))) (node (node (lf 14228553877) (lf 15638077641) (lf 2007157) (lf 1876054)) (node (lf 15637815465) (lf 50033618231379) (lf 139105067049149) (lf 15637815465)) (node (lf 132504104607889) (lf 4722803383716721328160) (lf 123154966773776) (lf 132504104607889)) (node (lf 68723839311901) (lf 110016824868412175078228012) (lf 113261375242286) (lf 68723839311901)))) (node (node (node (lf 11275468937) (lf 9298023808193998979228) (lf 16175194343) (lf 12483117114)) (node (lf 990895282651824268) (lf 15906611405) (lf 7986896983) (lf 133055940280416)) (node (lf 15906250925) (lf 531476438982516806) (lf 974911) (lf 15906250925)) (node (lf 16443187381) (lf 1892455) (lf 868376) (lf 16443187381))) (node (node (lf 95118293049483) (lf 680003) (lf 132507191877809) (lf 138551351017536)) (node (lf 1400995) (lf 1071971074416623758) (lf 136904768684216) (lf 16241279082)) (node (lf 1071953480082866342) (lf 1810525) (lf 8657838145) (lf 1071953480082866342)) (node (lf 12953526441) (lf 1071984270166769830) (lf 10469851164) (lf 12953526441))) (node (node (lf 927837190414786698) (lf 1630279) (lf 138005152948451) (lf 13825163342)) (node (lf 11745435815) (lf 132505178595473) (lf 138555311407290) (lf 11745435815)) (node (lf 106114751783081) (lf 1135028616360984732) (lf 3252619) (lf 106114751783081)) (node (lf 138001260109995) (lf 9150634525732254580904) (lf 15435874339) (lf 138001260109995))) (node (node (lf 32437539397651) (lf 15638012041) (lf 139104933028083) (lf 16241279062)) (node (lf 8560118009301034123400) (lf 14228807874) (lf 139104127525053) (lf 8560118009301034123400)) (node (lf 8855301943827497287824) (lf 123709823844560) (lf 131951059927056) (lf 8855301943827497287824)) (node (lf 139101174472891) (lf 132507057627309) (lf 11677769774) (lf 139101174472891)))) (node (node (node (lf 9597722763) (lf 1581121) (lf 16040911023) (lf 138550948364346)) (node (lf 35736342732825) (lf 44535523139655) (lf 66528440164409) (lf 1876074)) (node (lf 4058562945784431853606) (lf 53332287348761) (lf 4722915986902753198142) (lf 4058562945784431853606)) (node (lf 12416606375) (lf 4353927053985891008550) (lf 16912449560) (lf 12416606375))) (node (node (lf 43431850270731) (lf 1859779) (lf 132506789224625) (lf 737347)) (node (lf 1384611) (lf 44535523123217) (lf 8389615723) (lf 136355548954736)) (node (lf 1450033) (lf 68725718605853) (lf 3178789) (lf 1450033)) (node (lf 136902151184553) (lf 66528037642313) (lf 138548935098396) (lf 136902151184553))) (node (node (lf 792713258540826760) (lf 113263121064130) (lf 138005018599603) (lf 13825294414)) (node (lf 1035923583082487970) (lf 132506252353737) (lf 4722929499901061201980) (lf 1035923583082487970)) (node (lf 132504104607919) (lf 6376087639) (lf 10939924496) (lf 132504104607919)) (node (lf 1126003273486385306) (lf 4501501009324950700074) (lf 16241279011) (lf 1126003273486385306))) (node (node (lf 12550643867) (lf 113813212455051) (lf 139104664576181) (lf 827482)) (node (lf 96218878664843) (lf 14832804051) (lf 1139548160517701820) (lf 96218878664843)) (node (lf 12550840499) (lf 123709823844560) (lf 10469212184) (lf 12550840499)) (node (lf 139100906021037) (lf 1135037413527748780) (lf 131953073193006) (lf 139100906021037))))) (node (node (node (node (lf 1335435) (lf 139101174472877) (lf 7584210991) (lf 13087752250)) (node (lf 121506572230797) (lf 14027432139) (lf 9150688575524852891828) (lf 16241279066)) (node (lf 837764100167843978) (lf 16443482325) (lf 1056863) (lf 837764100167843978)) (node (lf 3825639475) (lf 860261) (lf 1597464) (lf 3825639475))) (node (node (lf 13624270987) (lf 4722659249834531618848) (lf 4722875450107926216752) (lf 123158187999296)) (node (lf 35736342700049) (lf 4058707078016750108686) (lf 136905641238713) (lf 16913309820)) (node (lf 131403519221931) (lf 136904298930377) (lf 8658067553) (lf 131403519221931)) (node (lf 1515577) (lf 128108608413863) (lf 13087506460) (lf 1515577))) (node (node (lf 11745239183) (lf 1679561) (lf 1085497268139327664) (lf 15436636262)) (node (lf 1876137) (lf 62128917192721) (lf 8255332411) (lf 1876137)) (node (lf 62125695688721) (lf 139103322218701) (lf 3350935) (lf 62125695688721)) (node (lf 4501284810151336165402) (lf 136904835915977) (lf 13825761358) (lf 4501284810151336165402))) (node (node (lf 15944596496403) (lf 15638012103) (lf 1099011914909499570) (lf 737366)) (node (lf 15637749927) (lf 8855378520966094717072) (lf 139105067245757) (lf 15637749927)) (node (lf 106114751733905) (lf 4722803383716721393744) (lf 113259361976336) (lf 106114751733905)) (node (lf 35738222026781) (lf 68727060930637) (lf 105564793733166) (lf 35738222026781)))) (node (node (node (lf 13745036271623) (lf 7084401006900703232156) (lf 7449927759) (lf 123157785346106)) (node (lf 990895282651873428) (lf 14832771277) (lf 8121147495) (lf 126458870415456)) (node (lf 15906218155) (lf 65426915254343) (lf 1007711) (lf 15906218155)) (node (lf 16443154611) (lf 1908965) (lf 15033171992) (lf 16443154611))) (node (node (lf 7453250302387237781643) (lf 12953551032) (lf 132507192107217) (lf 131954281152576)) (node (lf 319523) (lf 1071971074416656582) (lf 136905574121656) (lf 136354877866086)) (node (lf 96218744414351) (lf 4501428942933745877018) (lf 8658034753) (lf 96218744414351)) (node (lf 66524279021593) (lf 1071984270166999206) (lf 123155772080156) (lf 66524279021593))) (node (node (lf 13892706443) (lf 1876173) (lf 4501537042520553046066) (lf 16644595832)) (node (lf 1026919682631073954) (lf 132505178595529) (lf 16980599027) (lf 1026919682631073954)) (node (lf 106114751783085) (lf 139103053652125) (lf 3244397) (lf 106114751783085)) (node (lf 138001394393267) (lf 136904835670185) (lf 1335386) (lf 138001394393267))) (node (node (lf 396347555681869844) (lf 14027399305) (lf 68727597867123) (lf 15435874390)) (node (lf 12416524425) (lf 63228026216531) (lf 139104664527069) (lf 12416524425)) (node (lf 7084346957107568115856) (lf 4722803383716452892704) (lf 15369109520) (lf 7084346957107568115856)) (node (lf 106115557187765) (lf 110016824881924623227781164) (lf 11677646894) (lf 106115557187765)))) (node (node (node (lf 13422952585) (lf 4362592315) (lf 16175194319) (lf 131953878499386)) (node (lf 1269903) (lf 14832738445) (lf 7986798679) (lf 136354475212896)) (node (lf 12684992653) (lf 531476438915366982) (lf 909407) (lf 12684992653)) (node (lf 12685058197) (lf 65427989127207) (lf 16107044888) (lf 12685058197))) (node (node (lf 95118293082253) (lf 1630403) (lf 132507057856721) (lf 13826023502)) (node (lf 1466531) (lf 1071970524325265550) (lf 1121530463204868280) (lf 16643981418)) (node (lf 1071953480082866318) (lf 53332555817045) (lf 3162371) (lf 1071953480082866318)) (node (lf 16711688377) (lf 1071983720075411622) (lf 131951865233436) (lf 16711688377))) (node (node (lf 1187857) (lf 56630687948871) (lf 138005152948403) (lf 123159127523406)) (node (lf 127005338443943) (lf 132506252353741) (lf 2072701) (lf 127005338443943)) (node (lf 97318524493969) (lf 6510338139) (lf 3187075) (lf 97318524493969)) (node (lf 846779546229620890) (lf 9150666052578913616040) (lf 15436374118) (lf 846779546229620890))) (node (node (lf 50029725442059) (lf 8560262142083443769480) (lf 136905641320661) (lf 16643981398)) (node (lf 1400875) (lf 133055135768770) (lf 1139548161054703836) (lf 1400875)) (node (lf 8855301943827363070096) (lf 15101296856) (lf 133050571571216) (lf 8855301943827363070096)) (node (lf 103916399665309) (lf 139104127393965) (lf 15369355310) (lf 103916399665309)))) (node (node (node (lf 10403029131) (lf 4722659250934311747632) (lf 16040714415) (lf 13087801408)) (node (lf 53328528777241) (lf 44535523139599) (lf 4722911483303528562776) (lf 16108003440)) (node (lf 4058562945784431853582) (lf 66526426882073) (lf 2056431) (lf 4058562945784431853582)) (node (lf 1515699) (lf 131407277777123) (lf 10940022812) (lf 1515699))) (node (node (lf 43431850270727) (lf 11953940565911115726914) (lf 1085498367919587536) (lf 1597530)) (node (lf 1417379) (lf 62128917192783) (lf 8389615707) (lf 138554572243056)) (node (lf 35737416622125) (lf 68725987057693) (lf 3326245) (lf 35737416622125)) (node (lf 1116998273120764072) (lf 66528037642281) (lf 11678277678) (lf 1116998273120764072))) (node (node (lf 936828446616682632) (lf 1035941177416278210) (lf 133605898215603) (lf 131955220676686)) (node (lf 1384489) (lf 123709085524113) (lf 4722929499900524331068) (lf 1384489)) (node (lf 132503030849681) (lf 6376087631) (lf 95667175669776) (lf 132503030849681)) (node (lf 1126002723126591642) (lf 4501501009324950503466) (lf 16241680498) (lf 1126002723126591642))) (node (node (lf 102814874558603) (lf 113263389532354) (lf 139104933028053) (lf 1876058)) (node (lf 102815948431499) (lf 16443416787) (lf 1139544861982818492) (lf 102815948431499)) (node (lf 16308936883) (lf 1859683) (lf 1335320) (lf 16308936883)) (node (lf 139100906021021) (lf 1957999) (lf 133052584837166) (lf 139100906021021))))) (node (node (node (node (lf 1597579) (lf 139101174472861) (lf 7449960551) (lf 113262180548666)) (node (lf 121508719730843) (lf 14832738507) (lf 9298262528114529304756) (lf 16643981402)) (node (lf 7315267629) (lf 14832803989) (lf 1056831) (lf 7315267629)) (node (lf 7852171315) (lf 893029) (lf 13825064984) (lf 7852171315))) (node (node (lf 11476885643) (lf 106115557171377) (lf 4722875450107926020144) (lf 15369502784)) (node (lf 53328528744465) (lf 114912858300615) (lf 136905641107641) (lf 15435907174)) (node (lf 97318524477583) (lf 123159866671304) (lf 8658067521) (lf 97318524477583)) (node (lf 66524816023605) (lf 131407143526567) (lf 113260167282716) (lf 66524816023605))) (node (node (lf 13892722831) (lf 1745097) (lf 1990771) (lf 1597546)) (node (lf 1482925) (lf 123709085573325) (lf 8255266907) (lf 1482925)) (node (lf 35737416605713) (lf 123709890863261) (lf 3178821) (lf 35737416605713)) (node (lf 4501284809600976371738) (lf 136904835915945) (lf 704547) (lf 4501284809600976371738))) (node (node (lf 29139004497941) (lf 13490512009) (lf 9224471048769685307570) (lf 15033172054)) (node (lf 12416589993) (lf 8855446076609772716176) (lf 139105067180253) (lf 12416589993)) (node (lf 132504104607913) (lf 3579091739248066953248) (lf 9664380944) (lf 132504104607913)) (node (lf 68723839311931) (lf 68727060930605) (lf 11677491246) (lf 68723839311931)))) (node (node (node (lf 22541666230281) (lf 9298023808194401697964) (lf 7449927727) (lf 15369453626)) (node (lf 990895282651873420) (lf 15906513101) (lf 8121147479) (lf 15033253984)) (node (lf 12685025453) (lf 4353854988144777773126) (lf 1007679) (lf 12685025453)) (node (lf 12685090997) (lf 1941733) (lf 1875992) (lf 12685090997))) (node (node (lf 86321394720907) (lf 12953551024) (lf 132507192074449) (lf 133053792796736)) (node (lf 417827) (lf 936862535504150670) (lf 136905573990584) (lf 138553901154406)) (node (lf 131403384971431) (lf 4501428942933745811482) (lf 8657969249) (lf 131403384971431)) (node (lf 12953526453) (lf 8781695141208057757862) (lf 15369207836) (lf 12953526453))) (node (node (lf 113811198697611) (lf 1876181) (lf 4501537042520552914994) (lf 16913031292)) (node (lf 1368103) (lf 132506252353743) (lf 16980598971) (lf 1368103)) (node (lf 97318524526737) (lf 1135030266232471756) (lf 3342701) (lf 97318524526737)) (node (lf 103916399583387) (lf 9150666052579048063176) (lf 15033720928) (lf 103916399583387))) (node (node (lf 396347555681869832) (lf 15638143177) (lf 68727329415221) (lf 868438)) (node (lf 15637881001) (lf 50033618214931) (lf 139104664527037) (lf 15637881001)) (node (lf 8855234388183685070992) (lf 4722803382616941264928) (lf 126453501706256) (lf 8855234388183685070992)) (node (lf 106115557187757) (lf 139104396091597) (lf 11677679662) (lf 106115557187757)))) (node (node (node (lf 13423149193) (lf 4362592303) (lf 16175194287) (lf 133053390143546)) (node (lf 1261710) (lf 8707854109071898132620) (lf 2039929) (lf 138553498501216)) (node (lf 15906349229) (lf 1777753) (lf 909375) (lf 15906349229)) (node (lf 16443220149) (lf 4353927054535982596166) (lf 16241279000) (lf 16443220149))) (node (node (lf 918828891648401546) (lf 1663171) (lf 132507057856689) (lf 704579)) (node (lf 1859747) (lf 1712209) (lf 2056315) (lf 16912449642)) (node (lf 1071953480082833550) (lf 68725987057755) (lf 3187075) (lf 1071953480082833550)) (node (lf 16711622825) (lf 1908841) (lf 133051376877596) (lf 16711622825))) (node (node (lf 97316511015053) (lf 56630151012359) (lf 134706483716275) (lf 15369617486)) (node (lf 15503532199) (lf 123709085556881) (lf 4722929499901061333084) (lf 15503532199)) (node (lf 132503030849705) (lf 6510338135) (lf 9663873040) (lf 132503030849705)) (node (lf 1126003273486450858) (lf 59930564976683) (lf 1335402) (lf 1126003273486450858))) (node (node (lf 50031738724379) (lf 1663051) (lf 136905641320629) (lf 16912449622)) (node (lf 58827831894059) (lf 16242073794) (lf 1139548161054703804) (lf 58827831894059)) (node (lf 1466419) (lf 15101296848) (lf 136349106503696) (lf 1466419)) (node (lf 139100906021045) (lf 1135039063399366860) (lf 126455514972206) (lf 139100906021045)))) (node (node (node (lf 11476770955) (lf 4722659250934311747616) (lf 1080995317645164718) (lf 113262583201856)) (node (lf 35736342732817) (lf 4058707078566841499718) (lf 4722911483303528431672) (lf 16241279077)) (node (lf 4058562945784431820814) (lf 66526963769417) (lf 2048238) (lf 4058562945784431820814)) (node (lf 1515687) (lf 128108608643271) (lf 95667980976156) (lf 1515687))) (node (node (lf 43433863553039) (lf 1646787) (lf 1085498367919587504) (lf 15033983072)) (node (lf 1482915) (lf 53331750412305) (lf 8389615675) (lf 136355683172466)) (node (lf 35737416622121) (lf 68725718556701) (lf 3162407) (lf 35737416622121)) (node (lf 1531963) (lf 136905372803303) (lf 12483584058) (lf 1531963))) (node (node (lf 936845489248256140) (lf 126457260597442) (lf 1126034063570518226) (lf 133054732320846)) (node (lf 11879653543) (lf 132505178546321) (lf 4612235521360850026556) (lf 11879653543)) (node (lf 106114751766673) (lf 6376054863) (lf 102264245534736) (lf 106114751766673)) (node (lf 1548349) (lf 4501501008774590709802) (lf 16644333688) (lf 1548349))) (node (node (lf 12550627467) (lf 112163810721930) (lf 139104933028021) (lf 15435874394)) (node (lf 102816082649227) (lf 14832836821) (lf 1056891) (lf 102816082649227)) (node (lf 16308986035) (lf 63229100089443) (lf 11677319192) (lf 16308986035)) (node (lf 106115557138589) (lf 7584211051) (lf 136351119769646) (lf 106115557138589))))) (node (node (node (node (lf 13020446858) (lf 139100905971869) (lf 7449960527) (lf 12482953274)) (node (lf 846763051944411276) (lf 15906480331) (lf 9298276040562678857908) (lf 16912449626)) (node (lf 11879686315) (lf 16443416725) (lf 1007735) (lf 11879686315)) (node (lf 12416622771) (lf 958565) (lf 704536) (lf 12416622771))) (node (node (lf 13624369291) (lf 106115490054320) (lf 4722875450107657584688) (lf 126456722931776)) (node (lf 53330676293657) (lf 114912858300559) (lf 136904835801273) (lf 131956831289446)) (node (lf 131403519221927) (lf 136354006204616) (lf 8658034801) (lf 131403519221927)) (node (lf 66524816023593) (lf 127008828350631) (lf 10469687324) (lf 66524816023593))) (node (node (lf 113811198713999) (lf 1876169) (lf 64329148555315) (lf 16107724912)) (node (lf 1876141) (lf 132505178595533) (lf 8255266875) (lf 1876141)) (node (lf 35737416572945) (lf 139103322218653) (lf 3227973) (lf 35737416572945)) (node (lf 103916399648939) (lf 136905372803273) (lf 1335382) (lf 103916399648939))) (node (node (lf 46731190542357) (lf 14564335817) (lf 1126033512673722546) (lf 827478)) (node (lf 11879653513) (lf 1728595) (lf 139105067180221) (lf 11879653513)) (node (lf 132503030800529) (lf 4722803383716721393696) (lf 9664413712) (lf 132503030800529)) (node (lf 68723570860061) (lf 62129722466349) (lf 13087653934) (lf 68723570860061)))) (node (node (node (lf 40133852274697) (lf 9298010295745849426076) (lf 7449731119) (lf 126456320278586)) (node (lf 8117414155484147122316) (lf 14027432077) (lf 7986896999) (lf 131956428636256)) (node (lf 11879686285) (lf 531476438982516818) (lf 974959) (lf 11879686285)) (node (lf 12416622741) (lf 2007269) (lf 15435874328) (lf 12416622741))) (node (node (lf 112709673787531) (lf 12953518256) (lf 132507192074417) (lf 136352327729216)) (node (lf 1368227) (lf 1071971074416656526) (lf 1121530463204868280) (lf 16107044970)) (node (lf 792729753094504590) (lf 4501428942383386017818) (lf 8657969217) (lf 792729753094504590)) (node (lf 16711622837) (lf 1044962122311188646) (lf 126454307012636) (lf 16711622837))) (node (node (lf 13892968591) (lf 1026937276964864194) (lf 4501537041969656250418) (lf 13825130574)) (node (lf 10847144904496058220550) (lf 123709085573265) (lf 16846315707) (lf 10847144904496058220550)) (node (lf 132503030849709) (lf 1008927826794610844) (lf 3342709) (lf 132503030849709)) (node (lf 138001394393243) (lf 8855486620552901755048) (lf 1876131) (lf 138001394393243))) (node (node (lf 1269787) (lf 14564270217) (lf 112434528969722038816768052) (lf 16107044950)) (node (lf 15637749897) (lf 63228026183699) (lf 139104664395965) (lf 15637749897)) (node (lf 8855301943827497320592) (lf 123709890961617) (lf 9664544784) (lf 8855301943827497320592)) (node (lf 106115557187741) (lf 139104396091565) (lf 123156980039726) (lf 106115557187741)))) (node (node (node (lf 1138699) (lf 4228341807) (lf 16040911055) (lf 136351925076026)) (node (lf 18143888220177) (lf 1695823) (lf 66528440393785) (lf 15436914790)) (node (lf 1433647) (lf 66526963769431) (lf 778303) (lf 1433647)) (node (lf 16443154581) (lf 4353927054535982596134) (lf 16643981336) (lf 16443154581))) (node (node (lf 1171471) (lf 1728707) (lf 132507057660081) (lf 1597526)) (node (lf 10773348927599370633250) (lf 44535523155985) (lf 8389615731) (lf 133057014022256)) (node (lf 1071952929991475342) (lf 53332555816989) (lf 3350935) (lf 1071952929991475342)) (node (lf 136902151184565) (lf 66528037642343) (lf 136349911810076) (lf 136902151184565))) (node (node (lf 114910844559501) (lf 127007486189767) (lf 134706483585203) (lf 126457662455886)) (node (lf 15503581351) (lf 132505178579089) (lf 4722929499901061333052) (lf 15503581351)) (node (lf 106114751783057) (lf 6510338127) (lf 85771570872336) (lf 106114751783057)) (node (lf 1126003273486450842) (lf 4501501009324950700106) (lf 16107462768) (lf 1126003273486450842))) (node (node (lf 10537361547) (lf 58829979639883) (lf 139104664576213) (lf 15033172058)) (node (lf 102816082665643) (lf 14564368595) (lf 1139548161054572732) (lf 102816082665643)) (node (lf 11289920812058490978322) (lf 15101264080) (lf 138548129792016) (lf 11289920812058490978322)) (node (lf 103916399599773) (lf 1080994217999302828) (lf 11677810734) (lf 103916399599773)))) (node (node (node (lf 10403045515) (lf 4722659250934311682080) (lf 1974385) (lf 12885606464)) (node (lf 53328528777233) (lf 4058707078566841499662) (lf 4722911483302723125304) (lf 16242221170)) (node (lf 97318524510375) (lf 66526963769369) (lf 8658067577) (lf 97318524510375)) (node (lf 1466535) (lf 128108608643239) (lf 102265050841116) (lf 1466535))) (node (node (lf 9731956875) (lf 1679555) (lf 1085498367919390896) (lf 1876163)) (node (lf 1417385) (lf 62127843434513) (lf 8255332459) (lf 138554706460786)) (node (lf 35737416622097) (lf 139103322218709) (lf 3162419) (lf 35737416622097)) (node (lf 4501284810151336230954) (lf 132506789404873) (lf 12886237248) (lf 4501284810151336230954))) (node (node (lf 936845489248239752) (lf 14027399367) (lf 1126034063570518194) (lf 136353267253326)) (node (lf 12416524455) (lf 132506252353681) (lf 139105067245805) (lf 12416524455)) (node (lf 132504104607917) (lf 1843297) (lf 105562780467216) (lf 132504104607917)) (node (lf 35738222026805) (lf 1941613) (lf 16912769148) (lf 35738222026805))) (node (node (lf 102265051635850) (lf 7315497035) (lf 136905641074869) (lf 868442)) (node (lf 837765199746654370) (lf 16443449557) (lf 1056887) (lf 837765199746654370)) (node (lf 1089973376486105250) (lf 1035953273856082082) (lf 12482723864) (lf 1089973376486105250)) (node (lf 139101174472885) (lf 7584211047) (lf 138550143057966) (lf 139101174472885))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b0e2b481430bdd 0x1b160a181490bc5 0x1b142ad81410abd 0xffc20086568d8b) (w 0x1b26133824e8d8f 0x1b2e159825f055d 0x1b3635384030be9 0x1b341ff840d0bf1)) (q (w 0x1b3e09f82208d9b 0x1b461db848b0935 0x1462369c149084d 0x1b5e24586d587fe) (w 0xf4a36cc0cd072d 0xa0c36446db81c6 0x93a36fc2b10dbb 0x94418646e184f2))) (q (q (w 0x151c2a8854a8dc7 0xdaa1f4c23b07d2 0x5041104547856a 0x1a0419b85b28a97) (w 0xb0c052836a8aa3 0x1b9e10b85e28dcb 0x1ba626284c70c11 0x1bae245848d0cd5)) (q (w 0x1bb61fe84050d4d 0x1bbe1a983550cc5 0x1bac35584930ce5 0x19941ac86768dd7) (w 0x12342f546ef8dde 0x1b7c15946f18bfa 0x1bce07a811a8dbf 0x1bd610a82130bc1)))) (q (q (q (w 0x5dc29c85530a7d 0xe8c1e8453f816e 0x79410d46f784c6 0x1bee0c884868df3) (w 0x147c37ec3b7093d 0xb1c12746ff8916 0x13d212dc25f04b6 0xeaa380c1090216)) (q (w 0x10441de870381ae 0x18bc31585e30c4e 0x1c1e23884608e0b 0x252384c2cd06ed) (w 0x171c003470b809e 0x124003470d8c6e 0x1c3e2ef864d0bfe 0x8ba388c213043d))) (q (q (w 0xb641bb471382ca 0x182425d86188e2b 0x1804298860a8e2f 0x1c6e29286948e33) (w 0x1c7633b85310c41 0x172e31d85cb000d 0x1c7e34383590ce9 0x1c862ef864d000d)) (q (w 0x16fe30d85bf000d 0x17362e6863d000d 0x16f630185bd000d 0x8ac117810d041d) (w 0x8ec29b85488e47 0xb2412745498a76 0xdcc1bb8343067e 0x1c9e16283748e4b))))) (q (q (q (q (w 0x93a394c24f0686 0x8b2395c343067e 0x1cb610184f90222 0x1cbe2f6804f0ca1) (w 0x1cc61ad835d0cc5 0x1cce2e5804b0ca1 0x178a39ac41b0a39 0x93a39bc61d0836)) (q (w 0x189430e8739858a 0x19a41ac867a8e77 0x173e2e780068e7b 0xe3c279473f849e) (w 0x12343604741871a 0x3e409947438cea 0x80c0a5822c8e8b 0x1d2607180ca8e8f))) (q (q (w 0x1d2e332848d0d25 0x1f43a6c04b0129 0x1d460a580ca8e9f 0x1d4e35185df0bfe) (w 0x13623aac04f0265 0x5442ff4757896e 0x171c06547538ea6 0x177c06547598cd2)) (q (w 0x123430b45df8d46 0x14dc29d475b8c0e 0x12404a4537816e 0x1d7623884ac8a77) (w 0x1d423afc4cd0a39 0x41c0ea475182a2 0x1d223b0c1ed0452 0x12b4258838f08ea)))) (q (q (q (w 0xe3c22f4749815e 0x12c2df47638712 0x12c02485e88ecb 0x1da603e85ca8ecf) (w 0x1a3b2c7650c39 0x1224316476b80fa 0x1244316476d8c5e 0x564114476f8c3e)) (q (w 0x1dce238845e8ee3 0x1dd6292851f0c5d 0x1cac12782d306e1 0x12b4258847b078e) (w 0x1de629586728eef 0x1dee33082cd0d75 0xb6431986550e55 0x56435d477d859a))) (q (q (w 0x11c4254477f8bfe 0x149c297862e8f03 0x1e1616983748f07 0x18c4315824f0e56) (w 0x19aa3c3c61b0c4a 0x1a4a3c4c66f077a 0x1a4a3c5c5230a3e 0x18ba3c6c5270a5a)) (q (w 0x1a4a3c7c6230a52 0x1e3e3c785310a56 0x1e462fa83bd0bf1 0x80c3c9c15f0459) (w 0x2bc05981a08f2b 0x1e66119825c8f2f 0xaac11a8285049d 0x6240d0479b86ea)))))) (q (q (q (q (q (w 0x1e5c3a881270f3b 0x1844264867e8f3f 0xffc32346e98dd2 0x1e743a847a18c86) (w 0xec23a8c79701ae 0x4da3cbc0d70832 0x974014879d81ae 0x13420d82b1055e)) (q (w 0x1aa4175867c8f47 0x7940f185b88f4b 0x183c0f185ae8f4f 0x16d40f186148f53) (w 0x1eb607e81368f57 0x1ebe2ce81e90bfd 0xeca3d8c40f0c39 0x4c23d9c2330472))) (q (q (w 0xb340a7843f0216 0x16ec2f380068f6b 0x193c205866a8b77 0x18cc2e180068f6f) (w 0xe241c7845c8b87 0x1eee07e81328f73 0x10ea12dc25b0881 0x2bc06c47bd87e2)) (q (w 0x10f413483d081b3 0xffc35747bf887e 0x54409a47c1880a 0x123c33847c381a2) (w 0x14a435c47c58926 0x7523c6c78d0d1e 0x12aa3e3c1eb02f2 0x11023e4c38b071e)))) (q (q (q (w 0x17e23e5c26704da 0x17da3e6c6af0812 0x1f363e6840307fa 0x1f3e2f583170bf9) (w 0x17bc3e8c4090d19 0x1a5419c86768fa7 0x92417247d58b56 0x11ac24e42e5848a)) (q (w 0x1f6608381728faf 0x1f6e0f380f50385 0x5aa3eec31b0939 0xf8426a47df81ca) (w 0x1f860c6820e89ab 0xfe23f1c1430849 0x79c0e147e5871a 0x61c0c681d68fcf))) (q (q (w 0x1fae2a985328fd3 0x1d5a3f6c139087d 0x14cc00047ef83ce 0x97c3cc45338a6a) (w 0x1fc61f084da8a6b 0xaba3f9c2b50849 0x40a29ac2b30a6a 0x4e410f47f5820e)) (q (w 0x1fe609c82208fef 0x8a23fdc37d07b9 0x1ffe0b287fd841e 0x17f2400c0bf0182) (w 0x1362401c61701ea 0xb2c12748058676 0x20260f384d8900f 0x46a405c1e30439))))) (q (q (q (q (w 0xbfc241480d806e 0x13e40ca84f2901f 0x42408681329023 0x205606e81329027) (w 0xfda40bc1b10451 0xefc21d4819886e 0xdb6161836c9037 0x13e240ec1dd043d)) (q (w 0x11ac330481f8606 0x208e16683709043 0x127a412c04f0b75 0x4fc2b84827876a) (w 0xc6c24f48298bf2 0x45c0a088289057 0x20a63628828905b 0x18c2417c3b50951))) (q (q (w 0xf84212483189f2 0x186c164873a9067 0x79c2d0473b8c3a 0x20de0128094906b) (w 0xaba41cc2fd049d 0x5ca41dc04f0836 0x3a41e8483d818a 0x1f9a41fc43b087e)) (q (w 0x93a3f3c5170a16 0xbfc1b9484185fe 0x2116191824e9087 0x6ea3f6c3df0fd9) (w 0xbe41274847817e 0x12c40c884849093 0x3d43f3484b8952 0x21360c4820a8fcf)))) (q (q (q (w 0x5be0b880bf02dd 0xf3a0b8c3b70845 0x213e25484ad01da 0xf5a428c0e90961) (w 0xb2439c485386f6 0x1f8e1f087e28e73 0x215616780450559 0x215e20d804f0565)) (q (w 0x216620982cd0555 0x216e31d83590c6d 0x21762e583590e19 0x15ee2c1857b000d) (w 0x217e32a835b0cf5 0x8b2430c4690939 0x16a431c22f031a 0x1740b18865802a))) (q (q (w 0x1fac2a24867807e 0x2c000c23b0002 0x1b40338063001e 0x8aa007c09700d6) (w 0x10641bf40678312 0x13bc0ca84868477 0x25403781c28a8b 0x2e400347eb806e)) (q (w 0x21a616c824e8173 0x21ae254838f1095 0xdca436c03f0129 0xc9c437c3770516) (w 0x21ce12188718492 0x1cc432883590c9d 0x21de025885c90eb 0x984156487990ea))))))) (q (q (q (q (q (q (w 0x13ca43dc2c906ee 0x146c12782ff07ee 0x1c9439682c510fb 0xab43f3871f0e56) (w 0x181c2d3887b04ba 0x1c3b5802700ee 0x1bc42d873d0a36 0x19b42e38879012a)) (q (w 0x104c20b841b0bd6 0x1f8c2b345c790ea 0x1c9415a82cf0e3e 0x17b4289850306ee) (w 0x19fc20986810836 0x21d442d85c706b2 0xedc213476b8e7a 0x159c34281430fc7))) (q (q (w 0xad439c82cf0642 0x106c2f685130a06 0xd6433e84130d02 0x21d442d84170b8e) (w 0xab23b5c76b0e7a 0x172c013887b04ba 0x2542e383590ed6 0x21d442d841710f2)) (q (w 0x146c0be81da8b8f 0x1f9e0d8822a8ed7 0x216e28d81ed03b1 0x8aa2a4c549016d) (w 0x21ee1178879821a 0x21fe1ba826706e5 0x93c440c2ff09e5 0x220e28d82d30856)))) (q (q (q (w 0x221643d80e902d9 0x221e2f4835d0bd5 0x1822444c26906ed 0x169a445c60706b2) (w 0x17b2446c66300ea 0x136a447c5eb06b2 0xf2c25448918672 0x19bc1ac86809127)) (q (w 0xdfe1c4837e912b 0x225e29185310c61 0xdaa44cc26104b1 0xc0c22e489b8586) (w 0x227e0f18710913b 0x12b2450c4c50bed 0x1a02451c4a901da 0x5f423348a58992))) (q (q (w 0xb541ba48a7899e 0x22ae24485189153 0x3600681ab00d9 0x6ae26482eb0655) (w 0x14621fcc29107f1 0x11a424d48ad8a5e 0x22c60b2843c915f 0x12e41fe83e107ad)) (q (w 0x99613280149167 0x245ac3bd0881 0x2112000c2ed05d2 0xb4c43442ed8642) (w 0x10ec08883f8908b 0x9dc1ee48698882 0x10f41f8824e916f 0x6540ea48b98f96))))) (q (q (q (q (w 0xc7c24f48bb8316 0x133c28e48bd876e 0x230626584f2917f 0x4da461c01500bd) (w 0x231620d8815902a 0x231e013801f055d 0x127a464c40f0a31 0x122c28c48cb8352)) (q (w 0x233e0be845e919b 0x1082468c4bb0bd9 0xcdc1b348d38576 0x3541e083aa91ab) (w 0x236618f836691af 0xdaa46dc33506cd 0xaf42ad48dd857a 0x238606e80d891bf))) (q (q (w 0xc42471c2050455 0xcec1b348e584a6 0x23a625e851891cf 0xda2368c6d10bf1) (w 0x10cc25448eb856a 0x23be25d851891db 0xa72368c6d10be9 0x29c1b348f184a6)) (q (w 0x23d615a836291e7 0x108247bc0ed045d 0x1142ad48f9856a 0x97612e82aa91f7) (w 0x146247ec2bb0849 0x3640d048ff8926 0x234e29688d29203 0xdc2481c2530619)))) (q (q (q (w 0x23ca482c291051a 0x241e2be85e30632 0xd9a484c1b10341 0xaec1b1490b8f9e) (w 0xeac06f84b0921b 0x3541d5490f878a 0x117a489c3c51223 0x15f248ac47502f6)) (q (w 0x9641d449178632 0xea436d83b29233 0x246e1de84a88db7 0x178a48ec4711181) (w 0x1cac48e491f8366 0x148429685ff0bde 0xcb2490c5e70be6 0x38c1e7492380de))) (q (q (w 0x1182493c4b1124b 0x17b2494c47502f6 0x62c243492b866a 0x872496c45d08ce) (w 0x149c24d492f8132 0xfa224dc3b70916 0x2a447d4105820a 0x23ee475843e87d3)) (q (w 0xcb2498c2530729 0x24d6264893380ea 0xd9a49bc17d0de9 0xcfc4604939813e) (w 0x17fa49ec4771277 0x24fe198833509e6 0xdda4a0c33106d1 0x23024a1c37505fa)))))) (q (q (q (q (q (w 0xef421d49458e56 0x252636885fc928f 0x248649085270bf9 0x524a5c1b30959) (w 0x2d41bf40e181c2 0x5fe059817e86ff 0x120a178c23705e1 0xe3c2424483871e)) (q (w 0xe0605a8380890b 0xbca12cc23304b1 0x2c407f42f3846e 0x40e058810281ff) (w 0xbd2080c0b10201 0xe2c37b42f5846e 0x12061c784808def 0x121a37dc38f0df5))) (q (q (w 0x8d413e4487871e 0xfde1c683f684fb 0x1b7213dc23504f5 0xe2c1e646dd846a) (w 0xf3e1c583ce879b 0xfd21e9c38b07a5 0xe2c1e843f5871a 0x20a610c882887a3)) (q (w 0x203a412c04b1049 0x2c43fa480f871e 0x8ee05a823a8feb 0x151244cc2331131) (w 0xe1c23745458606 0x5de0568176870f 0x33a1c2c38507d5 0xe3440c40ab8156)))) (q (q (q (w 0xfae29686e4819f 0x226a237c2130df1 0x2b429f46e58a5a 0x14fe20987b4815b) (w 0x1f6a37cc2250ea1 0x143d14751897a 0x1ed61aa83108f47 0xca23edc36f1105)) (q (w 0x14c41b348198976 0x25361ab836a9107 0x24a7c35311b5 0x14b421040018462) (w 0x25461a9832a8463 0x96a3bbc7c90eed 0x14a445e425b8466 0xdb6296836c917b))) (q (q (w 0x14f205bc539016d 0x150c2a045398aa6 0x2be05780068a7b 0x1a05ec0bd000d) (w 0x2c400340b5816a 0x2ce05980068163 0x1a05dc0bb000d 0x176c00345418ba6)) (q (w 0x154e2eb80068a87 0x1a2cdc59b000d 0x175400345d38bba 0x1e2ac80068bab) (w 0x32a001c0030195 0x18fc2e740cb8b82 0x170611c837e8ab3 0x1bda1c0c3890701))))) (q (q (q (q (w 0xe2411d45cf81c6 0x15161c785448477 0x32a05ac2390169 0xa3406740cb8c7e) (w 0x15063218540819f 0x154a2a1c6490a85 0x168c2cd45538c8e 0x174e32585d28b37)) (q (w 0x1a2eac6450ba9 0x149423740078ac2 0x1586112879e88df 0x1f6a2ebc2170ea1) (w 0x148c4a745db85b2 0x6ae1ac81aa8bbb 0x17f237bc48b1179 0x9441554751919a))) (q (q (w 0x1f6e13b88f08f3f 0xbfc45ec30306e5 0xf844a285fe91e3 0x179c1db842107be) (w 0x254e2fb84050be6 0x14623edc4050fb5 0xbdc1b94955880a 0x17a24acc2f912af)) (q (w 0x17e44adc2cd0fb6 0x17dc4a9c2b512a6 0xdd24aec2fd06ee 0x256a4a9c5f712a6) (w 0xf44220495b856a 0x257e3f28111017e 0x93c2fe895d12a5 0x223c2f685e70be6)))) (q (q (q (w 0x247a4a9c5f50bd6 0x12b428c895d926e 0x223c24989530642 0x93c2fa84050bd6) (w 0x17b426285e70be6 0x179c1bf84630bee 0x178c190894a92a7 0x254c28f85250bfa)) (q (w 0xdfc22e84cb0bfe 0x23c42f385f3049e 0x23c62f385f3049e 0x23c24a9c4cb0a39) (w 0x179c2f9824f12b2 0x2ca438c87111e3 0x3a408689598006 0x8ac11784ab02f6))) (q (q (w 0x118c49b85e312ba 0x21c417885f30bce 0x23c412485e706fe 0x257612482f090e3) (w 0x23c24b0c4c50a31 0x9dc194496392ba 0x23c24b3c5e912cb 0x223c47f496990de)) (q (w 0x17d420288ff8bd6 0x21c42fb85ed098a 0x8ac0c4820e90e3 0x21a421f84a702be) (w 0xdd41698291068a 0x17f42f182d310de 0x148428f85250bf2 0x146c26584cf0bfe)))))))) (q (q (q (q (q (q (q (w 0xbc42f9845d08c6 0x9242f3837f10e2 0x20242ce487191e2 0x10724b5c331068a) (w 0x14741ba82d3058a 0x25be16986d092db 0x17cc496834312d9 0x23c412485e706fe)) (q (w 0x17cc43486d092e3 0xf444b7837512de 0x146c26584870182 0x17f44b4831512e2) (w 0x21c423488f10492 0x8ac0be820e8da3 0x12942f1834510f6 0x11d4437893712da))) (q (q (w 0x128c114496988e2 0xd6c3ed85ea92db 0xdc415a82c50bd2 0x119c4b488fe92df) (w 0x17d420285e706fe 0x17dc2f684c511e2 0x25ba47fc8710da2 0x131447885f512d6)) (q (w 0x17fc23485f70bda 0x178443886d108e2 0x6824b4c8ff099e 0x178c117896b91c2) (w 0x223c24985190dea 0x114c4b484a50bd6 0x101436888ff099e 0x17dc2f684c50bea)))) (q (q (q (w 0x9408046d190e2 0x75c084810091ff 0x258c368496983b6 0x258e0f287108da3) (w 0x17fc2fc83430f09 0x23c42fe851f0a4e 0x21ec0b289588f0b 0x21bc25084a50886)) (q (w 0xb4c2f985e70522 0xdfc267846706ea 0x23c416984750bce 0xcb41ea84dc92df) (w 0x1d40f384c50386 0x17dc19883450b3a 0x17fc282850308d2 0xb4c4b783750bc2))) (q (q (w 0x148429285f90bc6 0x23c43c284710bfe 0x137613b832e87ab 0x21c4368895d07a9) (w 0x17e21eac5ed11e2 0x1b4614682d31242 0x22723c2c3ed107d 0xbec233487185f2)) (q (w 0x147c2fe489d88be 0x23c623b84730bfe 0x22ca4aec06f0129 0x17a42fc896f84ee) (w 0x25c628e84170822 0x14724b9c40712c1 0x25d637884a90736 0x14724bbc7cd0a31))))) (q (q (q (q (w 0x101c28c49798822 0xaac011827c92f7 0x25c42fb497d8562 0x21c41bd85ff0bda) (w 0x1cb443e4971867e 0x178c1b988b30bfe 0x93c4b885f7126e 0x10442fc85e70be6)) (q (w 0x118243ec3d50a3a 0x17b413b887d1086 0xf542f9824f12e2 0x146243ec5f70bce) (w 0x22ce262840712ea 0xbb449bc6f10a31 0x101c2f985e71166 0x123428c48b3898a))) (q (q (w 0x17f42f585f7080e 0x21f4459847312eb 0x93c2fb85ed098a 0xdec1ea85e70be6) (w 0x110408887e490fb 0x6a410e48b38876 0x260620b851c92ff 0xf5443e89838bd2)) (q (w 0x21f4421845c90fb 0x179c2f9824f12e2 0x4541fb487d87aa 0x261e49d898589ee) (w 0x93c4b8895710f9 0x21f61ea85e70be6 0xf5443e8981110d 0xd04499859c90fb)))) (q (q (q (w 0x221e13b85e10662 0x246a448c1e71121 0xce4499495788e6 0x25400c80889267) (w 0x804116497180ee 0x2d405984629313 0x24cc2ce498b92e2 0x17fc25a85e71316)) (q (w 0x9dc26785e10996 0xbfc2fb85ed0bd2 0x221c1b9830105ee 0x17cc12785f70bd2) (w 0x17b426784b50bce 0x1fc42fc488790fa 0xcc438485f703ce 0xdcc1a0859d0bfe))) (q (q (w 0x262e4b885ba9267 0x12d44c588910b39 0xf842f684cf0bc2 0x132c2ff85f70bf2) (w 0x263e1668374931b 0x24cc17e8301131a 0x179c2f9824f110e 0x133c2f084cb096a)) (q (w 0x21bc43ec88f10fa 0x2340c98068910f 0x1dc2dd49338112 0xdd4147898d9266) (w 0x25be1bd896e9323 0x17dc3e684c5126d 0x22a61a288a8926f 0x7b44c9c0210201)))))) (q (q (q (q (q (w 0x248c04a81d703b6 0x22442f0833902fa 0x248e2fb84c507c2 0x248c2f181e909b5) (w 0x17dc26283e10672 0x265604c821e9247 0x17dc13b89230bf1 0x16741a289909247)) (q (w 0x260c43e82491246 0x1bc046492387aa 0x265e4bc83d49323 0x214a4ccc0030b75) (w 0x265c491485387be 0x92419388869247 0xa341ba488790fa 0x21f41a18887123a))) (q (q (w 0xcba491c9230bfe 0x9244c6499780de 0x22442ce828f0516 0x17e41f084cf0bc2) (w 0x132c2ff887d05a6 0x26362fb84c51246 0x22424cdc3bd10d1 0x16744cd85f907c2)) (q (w 0x13142f98375068a 0x11024cec5ff0bee 0x26723fbc3bd0fee 0x133c2f08887131a) (w 0xf54491851b0996 0x3740d0487d90fa 0x223c43e85ec910f 0x17e44ab85fc90fb)))) (q (q (q (w 0xcfc2ff85210a3e 0xfd4490492385fa 0x248c47885f9130e 0x21f42f385f3049e) (w 0xc844ab43f587aa 0xf544bc83f491e3 0x17e447885fc87eb 0xfd2491c5210a3e)) (q (w 0x93c49185ff0996 0xf5443e85e70be6 0x10444cd85fc87eb 0x24842ff85f90a3e) (w 0x17cc2f382910e56 0x21f41fa86d107aa 0x21f41fa86d106ea 0x21f61be84488da3))) (q (q (w 0xbac2fb846b0912 0x17fc2f585f50982 0x17cc12785ed067e 0x248636885fb0bce) (w 0xb342f4835b12b5 0x248649085fc9247 0x17da4adc4130a39 0x11ac260898d89aa)) (q (w 0x17ec2fe83310bfe 0xcfc2f685f90da2 0x26762f385f3049e 0x213a490c92112f2) (w 0x17cc127830305fa 0x20624cfc9210bce 0x105c2fb85e904ee 0x17ac2ff82eb0a3a))))) (q (q (q (q (w 0x17b419f8331133e 0x17ec2f385f3049e 0x17da40cc88f0da2 0x17d42f685eb1246) (w 0x93c17e83031236 0x24c24cfc5e70be6 0x267c1bb49a186fa 0x17cc12782fd1032)) (q (w 0x266240cc9210bce 0x24862f981b70372 0x267e26d83df087d 0xbac26082cd12cd) (w 0x1b442fd83310bd6 0x17b417e85f706ee 0x26742f385f3049e 0x1bd448f4967911e))) (q (q (w 0x267603a832a923f 0x1f341bb83e111f1 0x23e62ff85f90bee 0xac2498c4051261) (w 0x269601189a38f32 0x26a612e89a784fa 0xdf449189310bd2 0x23e448d85f50bee)) (q (w 0x17b419f85eb0922 0xed428d86d10bf6 0x206418189670952 0x179c2f9824f05fa) (w 0x23e626085189033 0x1082491c4010841 0x5d4226496787be 0x26b620085189357)))) (q (q (q (w 0x17d240cc81906e5 0x130445549af9232 0x26ce23484489363 0x178413b8075065d) (w 0x8140f885f70b3a 0x240e1758902936b 0x126a4d1c04b1345 0xdf41eb49b788d6)) (q (w 0x26ee25f85189373 0x135a4dec4c30a31 0x3a447b49bf87c2 0x101c13b829c9383) (w 0x1fbe19c87ee853b 0x17ac1758489061d 0x17ec40c83150bfa 0xf8c2a449c38da2))) (q (q (w 0x4340b643e387ca 0x17b21f2c22f0456 0x8b22a4c88f1386 0x20624e1c15f03da) (w 0x17cc12785490642 0x124428c45498bce 0x271624785189033 0x261623d898509e5)) (q (w 0x120a4e3c32106e5 0x130419449c9832a 0x27364b285f69397 0x272627989c909f1) (w 0x220a4ccc5f31331 0x4344cc49cf8142 0x274e48685f893a3 0x93a4eac2771371))))))) (q (q (q (q (q (q (w 0xca21a5c3490696 0xbf444049d785ce 0x2766102822c9103 0x8144edc1690459) (w 0x26c2f1855b0b3a 0x10ea4eec0a7014a 0x10f24efc26304be 0x1c424f0c43f04d2)) (q (w 0x11e422f49e38272 0x279e0b1899893cb 0x4124f4c09b0af9 0xedc21084270502) (w 0xa0623584d4820b 0x10861d982630755 0x40226ac2bb06d5 0x22fa4f5c1db03f2))) (q (q (w 0x7c40ec476b8ed6 0x27be0d1821c93db 0x17b246fc8df1299 0xdd2450c9751142) (w 0x9b4459494d908a 0x10441df88b292eb 0x5f40d049f18486 0x27d613b829e93e7)) (q (w 0x8ba4fbc33b06d1 0x23ac3fb49f982d2 0x27ee15d83688fef 0x266a4fec1b30451) (w 0xf1c127499b8822 0x28061e183a893ff 0x280e1d482611231 0x246c502c3031095)))) (q (q (q (w 0xa2c3644a07877a 0xf1c42546c985fa 0x6bc255484b848a 0x7d427b4a0988fa) (w 0x27142fd4a0b88fa 0x23e647c85fa938b 0x1212506c1af0959 0x6d42584a0f832a)) (q (w 0x2662509c3c51423 0x41c0b54a1588fa 0x9141248548942f 0x102c20087909433) (w 0x17ec260897a8f23 0x26624bdc5ed0bee 0x17aa50dc2070412 0x17ec4bd8a1d8922))) (q (q (w 0x274e1de89d292f7 0x240a50fca1d0bf5 0x11d45064a21891e 0x17ac24985f49447) (w 0x274e4e985f4944b 0x8c615d83e10461 0x28924ebc9d708b9 0xed411885f9077a)) (q (w 0x8c62fb850f1142 0x28961f881610885 0x15f2486c3351219 0x12ac0d985e311e6) (w 0x289e19a88a111e7 0xc94514c26713e1 0x17e45138a2b88e6 0x25ec1188315121a))))) (q (q (q (q (w 0x17ac24985f51142 0x1672118c5ef0bfe 0xcc419b84f71436 0x17d44e983c5121b) (w 0x289e20e851c93a7 0x23cc4e9c49313a5 0x25ec23883150996 0x17bc11885eb1142)) (q (w 0x28b608a84f691e7 0x26644798331127e 0x274c2558a09036a 0x8c423884cb0bd6) (w 0x17bc450897b062a 0x23ce1f889988463 0x17e415d83e11245 0x124c2fa83b5077a))) (q (q (w 0x12c40d989069247 0x17ac49183351142 0x241e2fb88a10bfe 0x167410180a10bc5) (w 0x248e0c68a1b1332 0xda4491896709e9 0x12b4265850f0576 0x11c425483b51146)) (q (w 0x275a491c8a112f6 0x248c2fc83bd06fe 0x17dc13b85070bce 0x241c23884a90996) (w 0x228c48688a112f6 0x8c448384710996 0x8c62f788a112f6 0x17b2483c17d03ad)))) (q (q (q (w 0x17dc20389610462 0xfbc27a42318bda 0x248e178845c921b 0x228436883231111) (w 0x8a2444c97b0462 0x5f4480493f83da 0x11a44c685fe92cf 0x1b4419188890952)) (q (w 0x2344450823112f6 0x1c542fc48898bfe 0x25ec36883231112 0xdca444c8a10462) (w 0x1b4419888a10646 0x2226444897b0462 0xf1c2658297144d 0x222423884a90786))) (q (q (w 0x25ec11886d10646 0x9d43cf42319142 0x222602280948f3f 0x1e7e186879f0651) (w 0x17d2450c0e9079d 0x17dc20287cd077a 0xc044c5859c91a3 0x15f4192809b05fa)) (q (w 0xbac186497b8bde 0x274e052857c931b 0x275e155826104b9 0xe52513c4690ead) (w 0x11fc2564a2f86fa 0x91423d884e88ff 0x28ce17d824e9463 0x28d61e483bd01b1)))))) (q (q (q (q (q (w 0xda251bc47b049d 0xad4168855b13a6 0x15f418c830c9473 0x10142fa83a904a2) (w 0xfec2fb838111a2 0x287c2f582eb11f2 0x23462fd85ef0bce 0x12a247cc985049d)) (q (w 0x27c1b4498584d2 0x23442f64a3b8586 0x28f60ca81d691a3 0xaba51fc9550bed) (w 0x12fc3cf4a418042 0x8c42f484170bee 0x23d424485ed05d6 0x260e11889829487))) (q (q (w 0x290e2fd8a430bd5 0x290a3abc46b0ead 0x23442fe85ef0f9e 0x25564aa85f49487) (w 0x12242fb84bf1486 0x23462fd88d10bfa 0x290e10181ff1331 0x60c0564a4589ee)) (q (w 0x291e0d9822a8307 0x133c2f081e50bc6 0x12e42fe84db03ba 0x29262fc85f707c2) (w 0x105c2fa849312ed 0x12e452485eb0a3a 0x8c42f485ff0bee 0xa1441c4a4991a2)))) (q (q (q (w 0x260e26589829073 0x17d424989610bd9 0x17dc3e685eb1306 0x17b24c1c8d11492) (w 0x24de4c18495126e 0x17ba4c1c2870875 0x28a44bd8a4986ce 0x24dc2f584930bea)) (q (w 0x28fe25a8a3e92f7 0x9242ad82d11165 0x17bc2be8325014a 0x17a45148a490826) (w 0x292649b83bd0462 0x104c28e8a3f0be9 0x201a51fc2310bd2 0x292451f4807858e))) (q (q (w 0x22ca4bdc93712f6 0x104c12782cb078e 0x29260b28998947f 0x28fc4cc82c70f79) (w 0xef44ab8a131446 0x17cc2f384930bea 0x39447949578826 0x10ec22088b308ea)) (q (w 0x25541de891b0962 0x23ce2fb84b90826 0x8c42f485eb12ae 0x17bc4bd88f50bfe) (w 0x17fa4bdc93711a2 0xc542f5895711e6 0x28e411885e90bfa 0x17a446885ef12f6))))) (q (q (q (q (w 0x23ce49b85fd0462 0x11024abc881049d 0x104c4a9497b81ca 0x234447982310bd2) (w 0x94418848f3926e 0x292e01380949473 0xa1c4af4a4d8566 0x104c41282b092bf)) (q (w 0x1bec0ca822a949f 0x20941574a51890e 0x294e209843b050e 0x8ac117818913a1) (w 0xfc40af843e93a3 0x118c4e881871332 0x294452983c1073a 0x15f2528c2490826))) (q (q (w 0x2944529c5e3014e 0x8b2527c495149e 0x57c21f8a51822a 0x27464e881871332) (w 0xabc13e88c70129 0x118c4e885e307d2 0xed41e0839d115e 0xd9c52788b312fa)) (q (w 0x1bc411885e90826 0x1e7a1cec4950f9e 0x104c2f6839d05ce 0x1bc42f582310bd2) (w 0x17dc25c84950f9e 0x260c459439d8bfe 0x9744af883e87d3 0x104c2f985e7073a)))) (q (q (q (w 0x23d424a82310bd2 0x22ca1cec4950f9e 0x90c209897d04c6 0x17bc1ce86f18596) (w 0x8c42f4893711a2 0x24dc209895311e6 0xe7646882310bd2 0x17fa457c9dd0af9)) (q (w 0x23461ce85ef1256 0x4161b0831d0209 0x105c1de86e30751 0x65c4cb808e863b) (w 0xa2450d84fb0906 0xf0412483ed04ea 0x13041d4897d0556 0x179c1c085fb0bda))) (q (q (w 0x167419886e3082e 0x13044bb831d066e 0xbac2f38381073a 0x17ac2fd84910bda) (w 0x8c42f485ef11a2 0x9241f689c8811f 0x17bc2a3808e8513 0x124426085f712aa)) (q (w 0x23e2f685fb0bd6 0x23a18ec4c112ed 0x23e2f785eb122e 0x151e20b82571401) (w 0x1b8e4688953011d 0x23ce1e281b50955 0x245e23484711291 0x17e436689610209))))))))) (q (q (q (q (q (q (q (q (w 0x17942fa88d109a6 0xe742f783330be2 0x11c448b85fd0916 0x4162fa808f11a2) (w 0x248c199c24907ed 0x41446084f70412 0x1b8c20b841306fe 0xcc411885e90bce)) (q (w 0x1674468808f0996 0x17bc1ce85ed066e 0x416175830e811f 0x17ea2f2c9d30ab5) (w 0xc762f68a1f063a 0x22bc18e895311a1 0x17c646885ef011e 0x8b427b819113cd))) (q (q (w 0x294c102872d0456 0x146c2f289e90b3a 0xcc404788d10be2 0x1462047c5ef073a) (w 0x1ce41ba439d8dd6 0x8c42f4808f1432 0x25f22f2c5e70be6 0x15241bb85f184c2)) (q (w 0x286439c85e5068a 0x17cc11885e9011e 0x12443cf45e58bce 0xddc18a85eb05d6) (w 0x17a40478a190e72 0x12dc2f385f30462 0x16742ff85ed0672 0xd441ba46e38bca)))) (q (q (q (w 0x8c42f48a190e72 0x90c2f285e70be6 0x23c37185fb0da2 0x17d41fd89c48bcb) (w 0x17942fb84b9082e 0x1b8e2ff82310bd2 0x1b443cfc32306ed 0x23c50c87390dc6)) (q (w 0x8c42f485e70be6 0x105c2fa83fb0ea2 0x17a42f285f70972 0xdd22f2c5ff0462) (w 0x286439446e38e56 0x23c2f285e70be6 0x17c2394c2310bd2 0x104c39488c18486))) (q (q (w 0x23c50c8739063a 0x179c2f982310bd2 0x25f412b89548e53 0x287418e84130bee) (w 0x1ca41b8872b0686 0x286439c85fb0982 0x179c2f982310bd2 0xc762f6808f0bca)) (q (w 0x248a394c5e512a6 0x132c50c88d188e2 0xdfc047831d0bca 0x17a439485e7082e) (w 0x17d426287510462 0x1ca41fd84170bee 0x23e2f682310bd2 0x8aa118c4131181))))) (q (q (q (q (w 0x3a4253831d9486 0x8aa2f2c43f0876 0x1ca61f784e71242 0x148c2ff85e58bca) (w 0x14c42f185290bfa 0x12b23a8c52d0bf2 0x1d4449088c188fa 0x10ec074815f1332)) (q (w 0x14c42f18729087e 0x14b42fc85290bfa 0x29123a8c5230bfe 0x13da48bc3c90942) (w 0x5944cc8a4308fa 0x245c21d844107de 0x290c14884f4922f 0x9b41e484a1049e))) (q (q (w 0x24de17e85f30bce 0x13ac1f789210955 0x178c48b89370876 0x17e429485fd0a62) (w 0x1d4429185ff0a5a 0x13dc1f68a369293 0xf1c1e48a4309f2 0x12ca4aac5f30bce)) (q (w 0x594490899908fa 0x257e21d844107de 0x10fc27a815f1429 0x248411449619486) (w 0x290c4b083ef086a 0x25244b0c95f0792 0x17f429885e30ea2 0x17fc29685f90a52)))) (q (q (q (w 0x290c11447518a46 0x252621c84a70792 0x290c4cc847d09f5 0x252421e88b102be) (w 0x1ca42f985e70d92 0xf24521822c9293 0x57c49049778872 0x25244bb843d0962)) (q (w 0x22c452149778e52 0x240c2fd498389f2 0x248417f84aa932f 0x260c1f683ef049e) (w 0x179c13386c912aa 0x17f429885e30be6 0x17fc29685f90a52 0x93a4c1c7510a46))) (q (q (w 0xa2c27a89c58606 0x10cc1e489551486 0x25562f985e704d2 0x290c4cc847d09e9) (w 0x272621e88b102be 0x12cc4e8c4ed0451 0x272421b83ef1242 0x1d444bb898312aa)) (q (w 0x14a42fe85310bc6 0x148c2ff852d0bf2 0x25b427a44378bde 0xf24214842f1486) (w 0x11f425547518a36 0x57c0b289211332 0x24844e884aa92ab 0x12a24b6c95507de)))))) (q (q (q (q (q (w 0xcb24bbc4f30d92 0x178403a8983866e 0x13e410281f10b3a 0x13f42f985e70d92) (w 0x148c2ff85310bc6 0x272c17585ea9393 0x6e452184f90662 0x11c42fd89c90962)) (q (w 0x25544b6844312ee 0x146c2fb82770ea2 0x17f42fc85ff086e 0x14a429685230bc6) (w 0x17cc2f385ef0a62 0x17aa21bc5e90bda 0x17ec2fa83151442 0x17f41e383bd07aa))) (q (q (w 0x23c29085f90a3e 0x10dc2f485ed06ee 0x240c4d743d5811e 0x11d42f585fb0702) (w 0x12c425583150646 0x57c0b289211332 0x13fc2f383d50882 0x17e421b85e90bda)) (q (w 0x178c28f85fd0a42 0xf562ff808f0a4a 0x17840d5c0750355 0x8bc49081ed0bd6) (w 0xcc41a0859d045a 0x178c2f6843906e6 0x179c42283210a4a 0x17ec28f85fd0be6)))) (q (q (q (w 0xf5416c82d307ea 0x17fc29085f9086e 0x22f425443f5811e 0x147c2fe87518642) (w 0xf5442283f5011e 0x179c2ff85210bf2 0xf5604784370be6 0xddc1ba83230e55)) (q (w 0x22f62f985e707eb 0x149c2fe83d5086e 0x3a41174903811e 0x129c25084fb1486) (w 0x25b651085f492ab 0x17a42f383811232 0x25544bbc5fb0bd6 0xbb436486d1051a))) (q (q (w 0x17cc2f3831504ce 0x26be395837292ab 0x178c4aa85f30bce 0x17e429385fd0a5e) (w 0x13841b949c9811e 0x23c29385fd0952 0x25544e482690a3a 0x14bc2fe85e31206)) (q (w 0x10dc2f685f90a4e 0x25b2481c3d5011e 0x17ac2fd843b077a 0xc8c17686d107da) (w 0x25562f985e7062a 0x10ec4b6c4eb0951 0x25541b8872b078e 0x17a42f685f30bce))))) (q (q (q (q (w 0x9b43714955886e 0xca2371c5f30bce 0xdfc23249c989fa 0xb9c17585fb12f2) (w 0x13ac11581871392 0x17ac1ba833109ca 0x59413b8a431332 0x10ec22085f707de)) (q (w 0x14ac2f185e70dc6 0x25541bb808f0bfa 0x23c21b85e90bda 0x290a371c90307aa) (w 0x10e421984fb11ee 0x17f429585e312ee 0x23c18a82ed05fe 0x179c422833f05a6))) (q (q (w 0x255616c86d10be6 0x25de422833f06e5 0x211419f895506e5 0x179c1ea89030dc6) (w 0x23c21b85ed0be6 0x1b444cb85ea87ab 0x17f427f83150646 0x10442fa83770a3e)) (q (w 0x1b8e04785210bf2 0x22f637188bd0bfd 0x9dc481c2eb1395 0x265e0af8a4892ab) (w 0x248c23c84eb0886 0x9b42f589550bf6 0xdd4198833f0e56 0x17e420885f706fe)))) (q (q (q (w 0x17f429585270bc6 0x146c2f985e7117a 0x10dc1ea86e30bfe 0xddc2f685e9011e) (w 0x1d421bfc08f086e 0x17e42fe8845085a 0x17cc2f385210a3e 0xbac4da442d811e)) (q (w 0xbb414685eb09f2 0x149c29785fd0bc6 0x176c36885f90bf6 0x17cc2f382670d92) (w 0x17fc28d808f09fa 0x11c44c246e3885a 0x1b8c1b947518da2 0xf541bf85ed0bd2))) (q (q (w 0x273245ec08f086e 0x22f419885eb05d6 0x17fc27e87510bf6 0xf541bf86e3085a) (w 0x17b42f4808f086e 0x149c4bb85f88ea3 0x17fc37187510bfa 0x10dc1ea837f085a)) (q (w 0x23c2f985e70bd2 0x179448b437f8bda 0x93c148843a87ab 0x179c1188937085b) (w 0x104c1ea82fd0be6 0x93c14289d6886f 0x1ca421d83bd078e 0x179c1ea82fd086e))))))) (q (q (q (q (q (q (w 0x17f429885e30be6 0x104c29185ff0a52 0xd921eac52d0bf2 0x13dc102859d066e) (w 0x252412788af08f6 0xad416382cb0d92 0x17cc2f3831507aa 0x17f429885e30bda)) (q (w 0x104c29185ff0a52 0x26621b2c52d0bf2 0x10fc0af89211182 0x25844af87290792) (w 0x93c23d894a87ab 0xd941ea82c70596 0x17f42fc85ff0826 0x14a429685230bc6))) (q (q (w 0x23c2f985e70a62 0x251c4eb436586fe 0xdd414283d58522 0x17f42f985e705da) (w 0x17e416684130a3e 0x17bc1bf808f0a42 0x17e4166837706ca 0x23c2ff837f0a42)) (q (w 0x1c9a21bc3650bde 0x179619182ed0e56 0x17bc1bf85f30bce 0x17e2371c43706ca) (w 0x17f41bf8527131e 0xd942f7808f0dc6 0x17e416682310e56 0x179c37185fd0a4e)))) (q (q (q (w 0x17bc1bf808f0be6 0x17cc392843706ca 0x17bc1bf85e7086e 0xef41d4408f86ca) (w 0xdfe16282ec86cb 0x13d221bc1b90961 0xb0c4fb46e38222 0x1ca617f84848e4f)) (q (w 0x65425547518956 0x22f60bf81a0915f 0x245e2ce833b1271 0x156c49bc9d30dc9) (w 0x7f44cc81631273 0xcec26d4949821a 0x17dc1f089490b3a 0x23c2868505045e))) (q (q (w 0x17bc11581dd062a 0x25563f885f69293 0x24e24a4c9490bf1 0x1f5a49cc99902ba) (w 0x24e24afc5110a0a 0x8b40728315035a 0x25864f483669273 0x63410081b11331)) (q (w 0x26d62828756930b 0x26142ce833b12a9 0x1434282893903ba 0x17fc4a485f9011e) (w 0x27a42ce49398bde 0x58c4cc81fd1293 0xd9c1b182c30ab6 0x8ac117810d0a0a))))) (q (q (q (q (w 0x21444cc4955811e 0x8bc08684ad032a 0x24ac4aa87cf0456 0x14141b349558bf2) (w 0x273618c85ea9393 0x17fc2f7893912a9 0x25560d689989273 0xd8c161855b02ba)) (q (w 0x23c282822d01ca 0x247c0f6892093a3 0x26144b0859c923f 0x24ac047850513a2) (w 0x2941b449618bf2 0x5742be855b0586 0x24ac04785051242 0x25843e7891f045a))) (q (q (w 0x17fc49c85f9011e 0xcd4441491f8bde 0x24ae0d4846e9243 0xf8a49cc31f0dc9) (w 0x20ca1dcc3b90776 0xd541b543bb87fa 0x12e43f843558632 0x1fc60a0821e87c7)) (q (w 0x20ce1a28341049d 0x273a4b0c4cf12f1 0x123c4de49cf866e 0x274e0c481da93a3) (w 0x25f24eec4cb12f1 0xbdc22e49e7850e 0x56c09949e985fe 0x285609f89629403)))) (q (q (q (w 0x53c0994a1b8152 0x287e17b82f0943b 0x4da51bc18909ed 0x13e23fac1350fea) (w 0x40c0984a45899a 0x293e06983aa9493 0xac2529c0790129 0x9843cc4a55809e)) (q (w 0xa0e141827c94af 0xdd252cc87f064d 0x5744c44a5b859e 0x100c10b851894bb) (w 0x29860fe822a94bf 0x16c02e80e704c9 0x3bc13888c284cb 0x1f408048c380be))) (q (q (w 0x34c0984a6383aa 0x299e086843e94cb 0x175a534c4910209 0x266c1934a6b80ea) (w 0xcb2536c2fd1452 0x5f43484a6f84ee 0x29c625e84b70c16 0x4721ecc0f507b1)) (q (w 0x28142544a73819a 0x29d607a83dc940b 0x29de05f814f0f7d 0x84253cc3b5084d) (w 0x76a53dc10d0312 0xa0c1584a7d833e 0xdf41cc428390ae 0x4dc01287f494ff)))))) (q (q (q (q (q (w 0x2a0e0a489629503 0x4da542c4150265 0x215a543c0b1015e 0x12a2544c233046a) (w 0x12c5264a8b8872 0x227e04e889e949b 0x4fc34782d10ad1 0x5043884a8d8282)) (q (w 0x2a460a1855c951f 0x1a82211c3b50845 0x10ec34d4a938f92 0x5aa54ac38b071a) (w 0xf408e4a9785a2 0x283e2778a0e9533 0x46a54dc0f5037d 0x27ac0eb4a9d8282))) (q (q (w 0x2a7e281871093d7 0xfda550c0cd0231 0x2cc0d04aa38222 0x2a9e1de83aa954b) (w 0x30405f80dd0ff9 0x6fa3fec1a101b2 0xb2c3cc4aa982ea 0xddc1a087389557)) (q (w 0x2abe01b811c955b 0x13ca211c4230755 0xfcc27c4ab1899a 0x17962f2872487e7) (w 0x95c3954ab38dde 0xdcc1bf8374956b 0xf9c05b4ab78dde 0x19403184250a66)))) (q (q (q (w 0x1b403582c10016 0x2e2898503001e 0xc8c13c87990559 0x12c39e86ef05da) (w 0x24ec491400f90ea 0x1e62031c4710996 0xc0c417406584c6 0xddc15a8739084e)) (q (w 0xc5418d8685156e 0x1cf437785130a06 0x2c43a83590c76 0x5c31c85c90cf2) (w 0x50c04b835910ba 0xdfc18184ac8017 0x9e417640178e72 0x105c00b8377055e))) (q (q (w 0xdda035c6ef156e 0x1ac00b86ef001e 0x12c39e86ef156e 0x132c0bf400f90ea) (w 0x1da4107851d0342 0x25408680c101ba 0x171c115822f07ca 0x3c34281a90c42)) (q (w 0x1bbc20f800b0346 0x12c08b83590c76 0x14c040887510ba 0xbf413086e08017) (w 0xac41bb8375055e 0x3e3778413059a 0x1da44458503113d 0x3c44a8143012a))))) (q (q (q (q (w 0xd6431d885d0096 0x3200bc73d10ea 0xd640d986850636 0x36c00b862107ca) (w 0x45c02980970016 0x1cf431d800f112a 0xd6443a885d0096 0xb3c13288548017)) (q (w 0x9c00d800b0ace 0x12c1ac86ef012a 0xd642c4887510ba 0x3603b80948017) (w 0x2174025800b0b52 0x1e62005c35910ea 0x106c52680250f3a 0x223c2e5800f812a))) (q (q (w 0xd64398800b0e5e 0x5e43a86ef0592 0x25400b88c70b95 0x106c39883590e5e) (w 0x2e43a800b111e 0x233a00bc37d0895 0x10ea029c4cd08e2 0x1b6209806b878e)) (q (w 0x100429782bf0da5 0xf9e29088e88583 0xa82225c3b3079d 0x14b426a451384a6) (w 0x17264f4892289ab 0x1aea31cc40111a5 0x14344c146798a5e 0x55c31646d38a2e)))) (q (q (q (w 0xc2a146e18ae6 0x52c4ac472f8d3e 0x424081473182a2 0xc2de482f8262) (w 0xc2e5485d8c1a 0x145c286832c912b 0x234e23587ee913f 0xc05880af0261)) (q (w 0x7c05748e98196 0x254249dc1330262 0x934491498385d6 0x9dc3694ab9871e) (w 0x3dc49d81d88da7 0x2af617c82f29577 0xf8a55fc2bf0775 0x16fa560c1e90672))) (q (q (w 0xc2df4ac381fa 0x141455f4ac58c4a 0x29de20a8a76957f 0x1bee22f889d0df5) (w 0x26d2563c4150261 0xa343f24ac98676 0x1882565c43d0882 0xdf445b4acd84ee)) (q (w 0x2b4602485be959f 0x2b1c569c0f90161 0x1f42df4ad5829e 0x2b6615e836895af) (w 0x187a373c6e70c01 0x96256dc62105d6 0x94c30f4add8842 0x37c0984adf8c4e)))))))) (q (q (q (q (q (q (q (w 0x14344c14ae181ca 0x2b9617c82f095c7 0x188240fc81f0905 0x29da573c61f0fb6) (w 0x204c0ec4a7787de 0xcdc2f64ae981ee 0x39406f812e95d7 0x120640f848095db)) (q (w 0x207e15e82c30cb5 0x2bbe19a83370b71 0x2bc6305807d0b99 0x17da571c33715c5) (w 0x145c37246d38da6 0x146c11d845e95e7 0x145c286832a95eb 0x1b9e37a86e695ef))) (q (q (w 0xa8257cc8450881 0x141446e4afb857e 0x1bdc2fc48dd8a2e 0x17f42be85f50bde) (w 0x2bfe37b861295fb 0x2b12580c20110b9 0x167a581c85d0426 0x8b2582c60b066e)) (q (w 0xc7c1f54b078212 0xdd4147809087d7 0x1240034b09868a 0x8544cc4b0b8086) (w 0x1b4c2f74b0d958a 0x1b4e2f685e90b3a 0x1a1a587c33b11b1 0x2bbe57785a90676)))) (q (q (q (w 0xd9a410c8210cb9 0x11ac2b94b1195de 0x141424e4b138aee 0xc7c4af4b158a22) (w 0x25401081d892bf 0x41c0804b1780fa 0x2c6e20885c09633 0xdcc58ec86f06a1)) (q (w 0x2c8605981d6963f 0x2722591c47109e9 0x2c5c59049c98a2e 0x145428284269643) (w 0x2c9e0f5822a964b 0xfda594c41b0505 0x13dc27a8b2b8522 0x2cbe03e8094965b))) (q (q (w 0x2b9a598c1510195 0x9141a84ae78a2e 0x2bbc3ea4b338486 0x2bbe599887e8fab) (w 0x2cd628b850511b1 0x13da59bc1b9045d 0x14145874b2b9656 0xe041d54b0f8a2e)) (q (w 0xb6c1274b39899e 0x1cac1a74b3b85aa 0x2cf6181834b0516 0x12ac256826d1249) (w 0xbfc1228926967f 0x109a493cb3f090a 0x840814b418806 0x2fc5708b43826a))))) (q (q (q (q (w 0x5c2570c0e501be 0x8a25a2c40d0282 0x21144f84b4783e2 0x206a4f8c245047a) (w 0xf1c221481b8822 0x13d459e84f89693 0xef4208843c967b 0x2676264899c9697)) (q (w 0x10fc221841107a1 0x11f40fa84f4969b 0x21141b84b4f899a 0x2d4e175899c96a3) (w 0x11f427d818d0955 0x2d5e16e824e96ab 0x2d661b98303163d 0x24825adc48f0729))) (q (q (w 0x13da490c35f0dde 0x104c2204b5d840e 0x2d860d9893e96bf 0x9743cc828512f9) (w 0x14a43604b638a36 0x188a3c5c78b0d2a 0x13ea38dc8970e36 0x1dca44bc34b0412)) (q (w 0x6cc0d047738996 0x1f3e3e785ee96cb 0x2d9e30b831b0afd 0x19b25b4c26907a5) (w 0x13c327889f04ee 0x674097489f8cc6 0x55c1714b6b845e 0x2db60128b6b02b2)))) (q (q (q (w 0x227c04a870d001e 0x18dc1278341111a 0x2a1a44fc3310cd2 0x2dbe20d8a89001e) (w 0x2dbc5b6808500fd 0xdcc4378377012a 0xc6c2e94085862a 0x8bc0d98b6d8af6)) (q (w 0x13c02182e302b2 0x21bc1bb80850092 0x3c5b64085862a 0x55c0d982e3009e) (w 0x214116822b02b2 0x21bc1bb81bd113e 0x2daa007c31506e6 0x7fc599408581f2))) (q (q (w 0x227e0d6822b03fa 0x1d625b5c1b30961 0x43444f800316da 0x2dbe123822b045e) (w 0x124001814b0109 0x2145b6870c810b 0x9a45b58b6f035a 0xddc1b9800f048e)) (q (w 0x2bc552400f862a 0x32c5b8c00316df 0x8bc0ca810d16e7 0x6cc3e484ad0456) (w 0xc5c18d858a96eb 0x165c18c869296ef 0xc7c2c34b7796ee 0x2de65bb86730cca)))))) (q (q (q (q (q (w 0x3e18a800f16ea 0x5445bac1b1045d 0x93a007c00f16f7 0x284423983cb10de) (w 0xc643178623095a 0x6840bf861f0636 0x30430d8625062a 0x187c18d862e8797)) (q (w 0xf2e06883cb036a 0x189c573cae70c51 0x3e409b87370832 0x67415a8ad10b7e) (w 0x188c0d78ac506ee 0x187c18d83190c5e 0x9a44e24b7d862a 0x12c41bb886f06e6))) (q (q (w 0xc643178623095a 0xf2c5be861f0636 0x3c312861b0b02 0x85c10981bd062a) (w 0x62c22b817e801f 0xf3c21c8a848797 0x924171445784d2 0x215c30e49c5848a)) (q (w 0x2df619b899c950b 0x2dfe2c283190c9d 0x1e725c0c18b0341 0x544097479d8832) (w 0xc642c84b8381a2 0xc643484b858d1a 0x80c1144b878b2a 0x840984b898296)))) (q (q (q (w 0xcfc1fb84fa9717 0xc6c2f54b8d8492 0x93c1348b6b0bfa 0xc5450c886f06ee) (w 0x17ba5c7c5f30bce 0x1b9c2be8b8f139a 0x85c28281bd001e 0x2e2e5c58134801f)) (q (w 0x68250dc5231435 0x4d20e5c8bd0396 0xac25c7c0e901c6 0x1b2a5c8c06508ae) (w 0x258a5c9c24304fa 0x132c5914b958142 0x15bc37286ae9647 0x1eee02487ba972f))) (q (q (w 0x2de25ccc2530f69 0x29fa5cdc3150962 0x14441cc4b9d84a6 0x143426e43998a2a) (w 0x2a242e144dd8a2e 0x3f40594b9f815e 0x2e8e0eb81d91743 0xf525d2c4190a39)) (q (w 0x12244de43d59072 0x211459d816c937b 0x2ea62048518974f 0x87a5d5c4090de5) (w 0xc925d6c1e30142 0xe025d7c2430492 0x8e411d43818472 0x33e08880ce8477))))) (q (q (q (q (w 0x2ba2e3c5c70ddd 0xc0c5074bb1846e 0xfe61c683f8941f 0x1e42492c38b1249) (w 0x13345054791881e 0x251e20889469417 0x258a41cc2351071 0xb5c5124bb38a4a)) (q (w 0xeee29083ba944b 0x1d5a036c2cb00d9 0x14841f147578a3e 0x2ed61ac8a6887c7) (w 0x29da532c41914c9 0x146c59c4a77818e 0x1f6e1ad87da9673 0x212a510c35b1441))) (q (q (w 0x12444c6484b848e 0x8c61338230976f 0x27ea48fc6ef123d 0x131c1ec49fb8a5a) (w 0x2d162938b4487b3 0x22423dcc7b91259 0x12fc1404891897a 0x28c61268a30925b)) (q (w 0x2a72541c52f1505 0x1f2459f4a9d842a 0x225e0638896967f 0x22e25dcc51f1155) (w 0x14b44d648b9818e 0x25fe294897e935b 0xca25ddc359065d 0x13141ee4bbd86b2)))) (q (q (q (w 0xe0e1c183b8977f 0x46a1dcc5231009 0x105428e4805842a 0x2b062978ac09783) (w 0xdaa5e1c35d0619 0x132c4c34bc58a52 0x2f1e10a854a930f 0x1fda5c8c41b1721)) (q (w 0xd4c1b347f78822 0x256606589589793 0x2eda4f6c4cd13d9 0xd5c4fd4bb786b2) (w 0xf6620483d893f7 0x273a496c5271259 0xd5c26a49cf86a6 0x28562928a1489ab))) (q (q (w 0x2ee254ec4031539 0x101c45b4bb9896e 0xd5e1ab89ac916f 0x27da4b9c35b12e5) (w 0x14c44b149ad8a46 0x25fe053897e92c7 0xa0a4c6c3591319 0xd644814283809e)) (q (w 0x240e2988b9486b3 0x2e425cac52f178d 0x14c43fb48c5918a 0x26ee24889ba8fef) (w 0x9f25c8c10b07ed 0x121c22f4bc7804e 0x22bc1154487913a 0x2f3603a89829797))))))) (q (q (q (q (q (q (w 0x14345e64bcf866e 0x4544748998979b 0x2f46220843f0716 0x156c1bb82bd0bdd) (w 0x110c5a688c304da 0x26642f48113022a 0x6cc5e884150826 0x8bc11688630362)) (q (w 0x17f25e9c2b5042e 0x14140d181b3093e 0x14144734bd58a22 0x9d41eb4bd78a2e) (w 0x3440248a4897b3 0x7fc11447c38f86 0x2f6e4748a49835a 0xaf42bb47c38f86))) (q (q (w 0x42c0814bdd8cc2 0x8a25efc1311716 0x23a25f0c8e9035a 0x252a5f1c1b1035a) (w 0x90c3f24be585da 0x2fa600285be97cf 0x16fc02488370265 0x84c0de86e7082a)) (q (w 0xe5a5e9cbd317d7 0x14444724bed876a 0x189c0078bef8a2e 0x215a5f9c0d717e3) (w 0xc42555c83b1556 0x8ba5fac5170a22 0x105409a8beb033a 0x19944d6867497ef)))) (q (q (q (w 0x6c44aa49ad8b4e 0x14144a4836a92ab 0x85c5e9800f0a2e 0x2fe610b89498bde) (w 0x261611789850459 0x2fee43983511299 0x6c40d980051486 0x2864117822d0b76)) (q (w 0x2fdc2f9898517f2 0x2fde5f582170a0a 0x10f25fcc18902fd 0x2faa5fec38b071a) (w 0x6cc1174bff90c6 0x278406b83d11803 0x42408a8131087a 0x2fac5fe8bff11d2))) (q (q (w 0x198412986ac97ff 0x2fac5ff822c9807 0x15225ffcbeb16ea 0x6cc5e8887305b2) (w 0x8bc11688630362 0x2ffc5f582170a0a 0x85c5ff89851292 0x144c2f5494997d6)) (q (w 0x105420985f50bd2 0x2fdc01b89490822 0x2f4c10b85170a2a 0x252615483b28a27) (w 0x105406b80d10f7d 0x2f465f383d0930b 0x2cfa5e9cad10269 0x94c57d4be781ae))))) (q (q (q (q (w 0x5ec5698ac495f7 0x2b443734ad397d2 0x4d25f5c213037a 0x6f43738beb17e6) (w 0x2fce109861f0426 0xa0c3cccb930f31 0x2fde01485348507 0x84c5f9861d0b7e)) (q (w 0x2fac09a80d70266 0x2fae60081bd0dce 0x17ac2f683371799 0x85c2ce85ef0bf6) (w 0x2fce06580ae979b 0x239430f4bff8006 0x1cdc20c8627180b 0x14445f58c010dce))) (q (q (w 0x3c10b81bd0a2e 0x10645f84beb8426 0x85c39b81bd0dce 0x2fc6109861f0426) (w 0x24ea603c09b0b41 0x94c5424c09804a 0xa43138bf504a2 0x16fc09a813301ae)) (q (w 0x1b9c007861f15a2 0x2a161098bf1037a 0x302e1d5842107a5 0x4c4606cb8b0161) (w 0x2562607c4190f66 0x4c11380f10212 0x156411e8043079a 0x4d40d0817b0166)))) (q (q (q (w 0x2f8a009cb8b0262 0x1bf42a040f18ab2 0x144428285d30aa6 0x68c5f58513001e) (w 0x2e2c5f585130026 0x2a12009ca85181e 0x2a140788131160e 0x62411340f19716)) (q (w 0x4c07881a1117a 0x2bca009ca85037a 0x9409740f1801e 0x15021e6c049012a) (w 0x3c38685c317de 0x4c20d8c0f079a 0xf362888b988027 0x1b02583c83906e9))) (q (q (w 0x325ccc6ad076e 0x8bc5424c0f8092 0x2a12009c013033a 0x85c2698513123e) (w 0xf8c2fb4c118026 0x152443f83311827 0x304411681dd10e6 0x144c2fc8a850a0a)) (q (w 0x144e10b8beb0026 0x8bc116820312a9 0x4c54285130bfe 0x25541154013842e) (w 0x58c0ae8a430a27 0x24da542c35f123e 0x85c2ad800f0a2e 0x84c2f18013150a)))))) (q (q (q (q (q (w 0xeea49bc41f042e 0x25f2542c0130272 0xddc2f48261082e 0x17dc54282b5057e) (w 0x14140d988730a92 0x2a1610b82130bc6 0x1444265886109e9 0x6cc2fe81a3001e)) (q (w 0x84c2f185050456 0xe041d44861842e 0x263427a82510a36 0x17b443085fb0906) (w 0x6cc2f58a850bfe 0x574088822b0ab6 0x3c28880c5021a 0x84c2f183b50026))) (q (q (w 0x141449b85ef1432 0x1d45374861842e 0x105c2f685e9150b 0x21fc28e85f70662) (w 0x167445e86d10996 0x290c0ff88e301ba 0x8ac00985170a1a 0x85c10985e3037a)) (q (w 0x2fae1d2845e9487 0xfc436801b00b5 0x8ac0ee8c129823 0x178c4aa8a430bfe) (w 0x72a609c2170426 0x37445e4c1581ba 0x8fc5d380c1182f 0xdd443f86d10a92)))) (q (q (q (w 0x21844aa8c130662 0x141449b85ef1432 0x84c2f181bd0026 0x2fea430c2170be6) (w 0x7f425585bb000a 0x286418e822b032a 0x25541da85f30a0a 0x17e40af81651332)) (q (w 0x4c10985e310c2 0x7f448b4bfb842e 0x141418e822b0efe 0x5a42ad800f0a2e) (w 0x57c0b2899912aa 0x84c2f188610bf2 0x85c5fd85ef0026 0x245e00d886690c3))) (q (q (w 0x8ac0868a43041d 0x84c2f181bd0026 0x3c5ea4a43842e 0x2f5610b82130bc6) (w 0x24de10b89370bf1 0x4c52185ef132e 0x265e10b82130bc6 0x24dc4bc84cb1799)) (q (w 0xaca521c2170bde 0x1b4c0d083a7104a 0xb9c4cb817b08c6 0x1d4196827512a2) (w 0x2bac2f6850d0a2e 0x16742f789370822 0xee42348bcd042e 0x16742f7850d03ce))))) (q (q (q (q (w 0xef425543a7842e 0xe9c521877e8da7 0x4c2f78937083e 0xe9e10b82130bc6) (w 0xdd41bb831d14d9 0x4c2dd8005174e 0x3142f985051432 0x178c1d389970182)) (q (w 0x17e23bfc2170426 0xdd4198877f1826 0x28642dd8005174e 0x265c06080c5074e) (w 0x85c2f980130a0a 0x17ba1d3c86117aa 0x262a3bfc217126e 0x43460980690662))) (q (q (w 0xe9c0098a610456 0x28642fc82130bc6 0x2f5410b85050efe 0x29844cc477f90c2) (w 0x1dfc0af816512aa 0x84c2f18013074e 0x6243fe43a7842e 0xe9c18ec31d0456)) (q (w 0x25540b2899914c2 0x84c2f1801302be 0xc723bfc217037a 0xc7606081ad14c2) (w 0x13bc430c5c11245 0x141450c86d110fe 0x37445e84cb0456 0x84c2f183a7063a)))) (q (q (q (w 0x2bbc0de82170026 0x25c07885ef0da2 0x3742ad88bd0afa 0x1dfc18e85f902c6) (w 0x4c10985e3074e 0x3c610b859d037a 0xc7407888791331 0x4c10985e3074e)) (q (w 0x1d9a078c1bd042e 0x17ac04a803715f6 0x3742ad8aa500ee 0x8ac086899902c6) (w 0x17d428b851501e2 0x1dfc18e85f90bce 0x4c10985e3074e 0x2f52078c1bd042e))) (w 0x3c40d985fd076e 0xe9c2fa82130bc6 0x3c610b877f0bf2 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2028466291749516060052333485178886),(1,1026919682631073931),(3,9664806928),(5,778327),(6,10537255051),(7,5973205051),(9,11811676219),(11,36876591452328371157786674),(41,1139547611231699131),(49,9335174031210750689505),(50,15638249671),(51,106115221594291),(53,9187564047075276095689),(54,1121528814205788361),(66,8412584591307429970059),(71,95663820357678),(85,1324114368224616454),(86,34458075442046894512341010),(87,13020487818),(88,13020520586),(89,13020586122),(90,1859722),(91,14315123789751604543522),(92,13020504202),(93,13020536970),(94,13020602506),(101,107214464712872),(103,15906513073),(108,126455515512999),(112,13423141001),(120,11677458491),(127,102266259734699),(128,95669055742090),(129,102266125508746),(130,4353949567035755921495),(183,1080969475564880016),(184,38690090848701209583083568),(187,1378164161628233746),(191,133053390684339),(193,34458075464564892649193490),(213,4243165518152532975645),(229,9261355500028216901798),(280,132505715466441),(285,16040878255),(300,13826064583),(301,596759038582145566411354333360),(302,71939572706206877792927938),(306,936858133631975564),(317,13826097355),(318,13691871370),(320,316950433490470860305430569052),(321,8781686120811240472714),(324,76473782579687914745856205),(334,3948026620171965292614),(352,508963937799643153),(370,1080987070167130256),(374,9187505493132019597506),(376,1736915),(377,16242082003),(378,1982675),(409,131957301878956),(421,9335079443521531822237),(426,4722803379867624931353),(427,4501537040870077489214),(428,517964540790104138),(434,9187564047074940698822),(438,4169401060405654323217),(447,75264044999737504878420162),(448,1982691),(449,2535600816102142132265419658395682),(450,13429788193594314162220),(451,13724918087124272185396),(460,463924642387058726),(462,74961886894908745120989246),(476,4612235521360111566877),(477,563012083009585200),(485,134704335896755),(486,3800466176732373311551),(487,1080992019110232232),(488,1117020816129196200),(489,1117024664621220008),(490,338961285274405783328362387993319444119746),(492,486447590205251631),(497,563012083009683516),(498,8855306451275415355536),(499,37783285803525794504884283),(500,9298244511517264969931),(501,4464621025928226742289),(505,9335178522163913654445),(506,9335174022963675136194),(507,131957301805228),(508,138554371711148),(528,1071983720075436198),(529,4827785482277681110368351236751408),(534,4888650044064862661540323073261762),(539,1121523865061171369),(549,594283158540450264216363139238),(555,70428415436174596618125454),(567,562985691509096496),(575,1121515068766748853),(576,75567014414489848808702132),(577,1117027414004367540),(578,1135041812513849524),(579,76171551124784806201032882),(589,544999334170386520),(618,508960090113040416),(622,3948013104425213616154),(649,869298093853868078),(665,14351864145614343323654),(666,1071983169044562062),(667,15089887040847405711394),(668,3186983),(669,11745312907),(670,3350835),(671,8892344067255361183910),(672,15436169318),(673,16241475698),(674,136355885326525),(675,1121523315976560841),(676,8301953677456122576942),(677,38689795484596856347287584),(680,1080949679992873053),(681,16107257968),(684,1876106),(688,8818570594063763251375),(701,1130520),(717,10470113308),(733,11678072878),(734,12483379258),(735,12886032448),(736,1884387),(737,13825556558),(739,16040599647),(740,1126034063570518233),(741,1130586),(742,15033516128),(743,136355079839911),(745,16644128888),(746,1130602),(747,4612167936026263920666),(749,626470506477604812164561510594),(750,563003285842886688),(751,1135006073687965820),(754,9335174022963675128002),(760,8781627574567988461769),(796,508966138500882511),(828,1135039056150757441),(865,8264925050529462878257),(866,864786795631353905),(867,126457662546031),(868,1026942225639678146),(869,1071970524325290126),(870,131956831797359),(871,38688024583651682209234961),(872,1094498417932353582),(873,1121530463808970936),(874,38690127764709004070862910),(875,38690127778219802952974398),(876,6161744005855139651682),(877,614090803816416130059610947782),(878,1026940026280878283),(879,589328375478400849638631948430),(880,8929021365024385925136),(881,9335178535356912246957),(882,4169401061505165950993),(883,105565599940671),(884,1523835),(885,16644882551),(886,131956831281259),(887,1835103),(888,138554640031945),(889,33249407921889691860066318),(890,102266258858047),(891,4464621029226963206169),(892,8523422688884410425519),(893,76171551124784806201073842),(894,38690090871220856651710520),(895,4612231016111619637304),(896,1139548161054187691),(897,1071984270166999215),(898,68311392898444387619962926),(899,9335178538109382574258),(900,132506252411087),(901,13892968602),(902,1130582),(903,138548062683182),(904,4722659249834732945440),(905,132504104665257),(906,132506252411081),(907,138550948356154),(908,1008911882130563130),(909,138553499058305),(910,123158188269658),(911,16912449631),(912,16912564348),(913,9298028310144627409052),(914,9335079445721628926146),(915,316950433158321369037293199377),(916,1135041812513890484),(917,9335079445721964413122),(918,1139548159443738797),(919,1089970077414260850),(920,68915929924028158407221423),(921,9597304910),(922,16778911919),(923,1076465869292830766),(924,8412728724089973891266),(925,8301989711202151415872),(926,1876063),(927,954875284611940490),(928,139105000005852),(929,138555109113975),(930,8781442908839042203787),(931,139101174358189),(932,9187573042176412975271),(933,136354475204704),(934,13892796555),(935,13893066891),(936,76171514204269013099806900),(937,9298028306845622304814),(938,1071970522580246698),(939,563016481593065532),(940,98967590600790),(941,136351925067834),(942,1139547611231617208),(943,16980492475),(944,9224241334399545000109),(945,137455262802098),(946,105562713473088),(947,78624410157102),(948,12550627418),(949,133603213525146),(950,1117025761380720704),(951,133053792837696),(952,1085473625686343855),(953,1139547611231699122),(954,136352327803005),(955,76473745654665222408388792),(956,136348099592257),(957,9298172437973059895374),(958,9335137992517120303182),(960,1139547611231748312),(961,136352327802993),(962,5132063720829920483788770644697288),(963,68009899673635630839889984),(964,1121524407836917846),(965,138555109933185),(966,136355549806721),(967,136354475802753),(968,1121524411997741135),(969,132504104698029),(970,139104395731117),(971,127558852591791),(972,8781686120812851085450),(973,589328375773548755368344617158),(974,127005338452110),(975,136904298856649),(976,131956831969391),(977,936862535369744523),(978,1089997560506671187),(979,1134992872366907451),(980,8486340029205837258813),(981,8929061886975671803965),(982,8781492448434473517195),(983,9297942725251046023214),(984,927847083804196911),(985,130857387450534),(986,531478088249958470),(987,126457662529622),(988,76171551124784806201295058),(989,1071959527463968907),(990,8892402627796627202221),(991,614091106047893552814687125672),(992,16107036775),(993,626469599377254084140883894444),(994,16241320039),(995,1126006022265544874),(996,16711983288),(997,1085498366644265136),(998,16107552879),(999,1117015864567865390),(1000,123152752181295),(1001,123156980162656),(1002,138553498763357),(1003,38690238458686994794610744),(1004,8855301943827295961232),(1005,3948067152569081397327),(1006,38690090871222504845148185),(1007,7084382987553988771984),(1008,9298010295746184970396),(1009,38690090848701209247350832),(1010,138554371571884),(1011,12953551017),(1012,1126002723596443802),(1013,4501284810151336165391),(1014,1085498366039531569),(1015,38690238436167345779466269),(1016,38689795484596856615723040),(1017,7711315545692685828144),(1018,8781487944834846146698),(1019,41377110001477604666076760561070604320),(1020,6530723898583773806624),(1021,36876480744837932821069866),(1022,623991300155740482876298608796),(1023,5111763965556690314089785361506460),(1024,76171218835662161023672476),(1025,9150422825756194070571),(1026,4058576456583313965070),(1027,8892357580805304344770),(1028,38690238463189493366611997),(1029,38688024583653332080656413),(1030,5276264235128024588330),(1031,1117027414004408500),(1032,1139548160517701813),(1033,1071960626908471438),(1034,1071952929991499918),(1035,106115489988777),(1036,38690127751196555317272638),(1037,1085497268072218825),(1038,6973445756352802979872),(1039,1080977166776803345),(1040,9298248997517256466510),(1041,1085491220020134095),(1042,13892706350),(1043,8596759265629327523896),(1044,1080959577744744497),(1045,38690090871215907775381529),(1046,1080943079768596527),(1047,71938059974096597565096074),(1048,75566571580014598082756672),(1049,8412728729037172129949),(1050,7084252354570109820987),(1051,11476779147),(1052,1026942225639629000),(1053,114363102478511),(1054,8855301946026721869968),(1055,614091106047893552814687387848),(1056,9039931536143424225474),(1057,134705275699413),(1058,8892357587952331268290),(1059,1116998273120764077),(1060,8412710709141372993730),(1061,9298280542513911234761),(1062,7084401006900636123292),(1063,75264635363109006095352008),(1064,1121515066820534441),(1065,8744779075131332714570),(1066,1013423729169449105),(1067,113813011087535),(1068,1085491219147604166),(1069,8818412964777196601498),(1070,837768498281513018),(1071,15369617503),(1072,1126034063570550996),(1073,12953493680),(1074,7674746346957356253324),(1075,7674746360701251584139),(1076,76171219038349435975999696),(1077,9298280542513307254996),(1078,10335953035),(1079,15101264077),(1080,1126033512673812693),(1081,16644841677),(1082,1687647),(1083,13892706399),(1085,12953518253),(1086,36876591452328371157786706),(1087,15101296841),(1088,1139548160517677269),(1089,3579091739248066830368),(1090,72544146228911994165379216),(1091,101167016583337),(1092,13892796561),(1093,12483027002),(1094,85767678812187),(1095,11677720622),(1096,4722929492202801815581),(1097,1121530462131003561),(1098,1026919682631073882),(1099,76473561164692741804105885),(1100,14564311239),(1101,38689795628729638756548625),(1102,1126033512673747122),(1103,121509525332149),(1104,1080992019110232241),(1105,136905573990569),(1106,131949650640955),(1107,133605831098555),(1108,123708816728209),(1109,38690127778220902934364222),(1110,36876591438814822623879230),(1111,1121523863249158325),(1112,8892402629997260972201),(1113,9298244511517264969932),(1114,9187564047074940551344),(1115,4501487493027436552234),(1116,596759038582087010818897346733),(1117,1126034609567867050),(1118,1089973376754548902),(1119,16309403835),(1120,1139547609419415733),(1121,1049453074198962316),(1122,8597218680074145185934),(1123,1071971074416271499),(1124,38690127764698557099524143),(1125,38690090871215907842564121),(1126,38690127778218153685532734),(1127,1126034063570518203),(1128,9335178538109382705364),(1129,38690238458685343916318749),(1130,38689205319406831901343773),(1131,1085498367583994025),(1132,38690090776634818377809945),(1133,38690238350587407987572768),(1134,3579064710501799034897),(1135,430846659723621842732498403360),(1136,126455716888743),(1137,139101174431901),(1138,4353895523840026140751),(1139,38690238350587407785787421),(1140,71939498793112749145948328),(1141,7711315536895518933024),(1142,9187577559523492823249),(1143,38690238445171796456726590),(1144,9187573055923462873301),(1145,136905574113449),(1146,7711315536895518933080),(1147,128106058088617),(1148,5132068675008003042503825859084482),(1149,4888650045271869600873291539251232),(1150,38689795687284131098124336),(1151,95669055742107),(1152,1035929081311772840),(1153,4612122903329330561053),(1154,130307229155533),(1155,1126033510123397274),(1156,106114818842790),(1157,614070852481505236435786383392),(1158,9335178535360469106861),(1159,9187550532427432263849),(1160,1071984270166999209),(1161,1121527164602957993),(1162,1126036812349587637),(1163,7674746360701922713739),(1164,71939646596776409689555138),(1165,1121530463808970968),(1166,1139547611231781084),(1167,9298240000218438680622),(1168,4612122917624928018464),(1169,1126034063570518228),(1170,1080992019110232231),(1171,5111783787408652626005323712725159),(1172,1126036812349456565),(1173,4612230989720387452953),(1174,4612231017211802509404),(1175,38688024583653881836445721),(1176,35667259750294327170621519),(1177,990908476791406732),(1178,3468402267055859392541),(1180,36574175444404033942659089),(1181,8781523974182225133723),(1182,1139544312227045589),(1183,869297544769175725),(1184,8154037394664548073504),(1185,15101239504),(1186,626471413319579506172942155970),(1187,1121528814205984976),(1188,71939609680760918351593615),(1189,136905573990593),(1190,8892357587952868163778),(1191,4722929486155488100384),(1193,16980533486),(1195,626473226450018476239028289730),(1196,1026919683100868776),(1197,16779190479),(1198,1163291),(1199,37783396492990287110930457),(1200,133606837903547),(1201,4612122903329330561056),(1202,36876185524866912287866959),(1203,8966153550553823953064),(1204,9224214307853307166858),(1205,1035929081311797422),(1206,9335174027911947329752),(1207,8375384821547146109007),(1208,120956816359563),(1209,4722897966455654572094),(1210,76171219038341188296474825),(1211,76473450448213247899869378),(1212,16779190503),(1213,8892402627796627038377),(1214,1071971074416672966),(1215,4464548950739855573017),(1216,16779108559),(1217,36876480686282890522845210),(1218,74962293209725405033259175),(1219,626471413319597518921848758476),(1220,106114684657821),(1222,4353949565386287145030),(1223,132506252443855),(1224,990895282651758619),(1225,95669055742095),(1226,38688024583653881299574809),(1228,810743601982406702),(1229,76171514199764864455123152),(1230,3468402267056396263453),(1231,4888650036809388863586282358145084),(1232,292188609947429304022713688143),(1233,8781686121363144245387),(1234,71939572706206877860036747),(1235,71939572706206877927170248),(1236,71939572706206877927145666),(1237,6604483882421530288210),(1238,76170591479679884573933600),(1239,9335079445721628868802),(1240,38690090857708407898202174),(1241,9039454100151123853394),(1242,4612231017210392862780),(1243,4612231017211802476632),(1244,36876480744838482845556810),(1245,38689869474259875979255870),(1246,38690090857708407897964603),(1247,38690238463189494776291388),(1248,15637946537),(1249,132504104689837),(1250,1080981022584717456),(1251,136904298954965),(1252,436899747295911968),(1253,4243174525901812154442),(1254,783679667449479193),(1255,436899197540114461),(1256,38689869474257676955795515),(1257,9224223320000834125978),(1258,302092130261716851470801526863),(1259,71939572746739824530636994),(1260,139101174366365),(1261,132504104698001),(1262,139104530342119),(1263,1085498367919333575),(1264,1085498367919333552),(1265,6530723898583639613472),(1266,9335178534809706602674),(1267,8781717646560535863494),(1268,1126033512673779925),(1269,76473782304933148607332490),(1270,1139516821147566234),(1271,6825871803763126665248),(1272,9298244507668705976521),(1273,133603213639846),(1274,33249408066022474269712398),(1275,38690238350587407248916509),(1276,132504104665233),(1277,508960090381475872),(1278,136902151209136),(1279,75264524651118265860980930),(1280,8892402596457995182222),(1281,71939646596776410427801794),(1282,76171514204269013838307544),(1283,623997044361412295409798979800),(1284,139104932921525),(1285,1139547609687875765),(1286,136905573990581),(1287,134706416558269),(1288,136904768684201),(1289,136904701575337),(1290,4611978784841914384401),(1291,7084346957107501006992),(1292,1013427025824710702),(1293,4612122903329330552849),(1294,8892402596458196713614),(1295,1777875),(1296,4243215057748501389391),(1297,136905506881717),(1298,1085495067303846033),(1299,9039481125597178724412),(1300,1135039612752437449),(1301,623997044472101772549070520537),(1302,9335178535360200933549),(1303,35667554925223303713710150),(1304,9335174029561080512725),(1305,9039931532844889342146),(1306,1121528814004191399),(1307,9335178535359059763379),(1308,896281203341721687),(1309,38689795628729639024959505),(1310,9224475521579966939290),(1311,623997044324460250020454170818),(1312,8781587041621250498699),(1314,1139540462862303419),(1315,16711688380),(1316,139101174407344),(1317,13624262795),(1318,130855776862347),(1319,8781695141208057569449),(1320,130305081344173),(1321,12550643854),(1322,1071971074416623791),(1323,15436816583),(1324,1117016417411735764),(1325,123709823770769),(1326,106114483200145),(1327,38690127764709003466596399),(1328,106115221594269),(1329,75564800543957036742049947),(1330,1040428282691272873),(1331,8892402629995650326701),(1332,517965640301740119),(1333,4612167953619255418909),(1335,36876185524866912287842330),(1336,1008904731211292768),(1337,6161707950666083065870),(1338,36876296263881447094837295),(1339,9335169526511208620205),(1340,8596759261230744076336),(1341,9298023808193931911324),(1342,1126002722589696154),(1343,35667554925223303646330918),(1344,8781487944834846253198),(1345,4612194960923368357905),(1346,302089711819709745462004637725),(1347,1071963375687286922),(1348,13893132463),(1349,9187577559522083479729),(1350,67707557569739948162424879),(1351,38689795484595757036986400),(1352,6862837375892594237487),(1353,15369437304),(1354,130857253339248),(1355,596750272947444991838423187624),(1356,33248374904215516744040465),(1357,36876185380734129878220847),(1358,508942495175229454),(1359,3505174140969902538784),(1360,6161707950666083065898),(1361,131957301805233),(1362,106664977285258),(1363,9187564047074940698790),(1364,6604483851631446155306),(1365,1085493967926673583),(1366,68917073748281311054282909),(1367,5276264235128024588326),(1368,1139544861982818491),(1369,9335174022962467061855),(1370,626467483757213892971438072002),(1371,9187505490382569357407),(1372,137455262802146),(1373,619041957887140688030858600621),(1374,16242155731),(1375,37783101309046415134425105),(1376,4612194984015260295197),(1377,864793944537784384),(1378,864790096045736000),(1379,1085464278964977830),(1380,37783396492990287110963229),(1381,9298244511517264707756),(1382,864749957629435968),(1383,302092130261712345671345496106),(1384,105564861489216),(1385,73449327897553578874961984),(1386,1085474174569652390),(1387,105565666893888),(1388,38689205319407381053177873),(1389,105560834465856),(1390,8781690634858309148838),(1391,1035933472713662528),(1392,1071958978312134825),(1393,34760196392146287500435482),(1394,1810643),(1395,7084013639051854217279),(1396,75566645218362758362513550),(1398,833262149740863630),(1399,138553566240924),(1400,123155704971322),(1401,4169401058204953346065),(1402,9003105614084372316335),(1403,414381199000592410),(1404,596759038582136557562832109744),(1406,74962256289213460691484718),(1407,594267438372170602137740836889),(1408,58337644503434217903071290),(1409,7084387492802749333567),(1410,8264979100320718872634),(1411,8412728726838685819080),(1412,1013422628717961364),(1413,11745222672),(1414,7084360467906450227263),(1415,37783396411906800039993369),(1416,76168082596386720312918048),(1417,9298248963432396005392),(1418,544999332492337208),(1419,137451571470475),(1420,97318457401482),(1421,16175194339),(1422,9298172444576304496796),(1423,1135030815652741276),(1424,1126006572088516762),(1425,1139547611231781052),(1426,508963937866735664),(1427,106115422945461),(1428,932353986262057098),(1429,76473782561672416456048812),(1430,9335178535360401997996),(1431,12550520971),(1432,7195099482442733838508),(1433,138553297805468),(1434,4464548965583329427481),(1435,136902151110825),(1436,9261310487122358526118),(1437,8412728724089973784721),(1438,626473226450018471840713294012),(1439,9187577558973266985127),(1440,4722875446807511826479),(1441,71937949248595609076981926),(1442,4464621031976145002543),(1443,1139516821147680944),(1444,9187564045973885362352),(1445,1121528814205984944),(1446,74962293209714411527602344),(1447,1139547610761617589),(1448,72846193360509896266252482),(1449,34760085716187645504610333),(1450,9335174027362191507637),(1451,72846193301957052991029393),(1452,1135041811373031580),(1453,4243246590093725286470),(1454,9335178535359059763357),(1455,1085495067505451184),(1456,1121502422638133421),(1457,75868581678501767857897666),(1458,136902151127206),(1459,1116994968142667834),(1460,1117024664621293736),(1461,136904768684225),(1462,136348703596631),(1463,13020627082),(1464,8412589097106416173224),(1465,1026921882191233192),(1466,12953452713),(1467,136354474958935),(1468,16644833369),(1469,12953444521),(1470,3579091738697908314141),(1471,113256207949902),(1472,134702523916454),(1473,869290946759827598),(1474,123152416579671),(1475,1089994262777110615),(1476,1139516820946280621),(1477,1071953480082833547),(1478,76473561182720885484126380),(1479,1071984816164249742),(1480,131957301805227),(1481,1071970524257697930),(1482,508942495779250208),(1483,72540862316605871957409824),(1484,9298276032309361516649),(1485,127558382714969),(1486,292188609947429303471884066854),(1487,96218475741262),(1488,873801144060993707),(1489,9224245838549129486490),(1490,16779108527),(1491,4624946526731039330177480918401192),(1492,38690127764705704931737647),(1493,3947882487389555646478),(1494,38689205188786497842970653),(1495,15034163405),(1496,14161338506),(1497,562985691509030944),(1498,63228026224727),(1499,517963990832963654),(1500,4612231017211601076286),(1501,4501415429385480650778),(1502,4501419935184466886730),(1503,4058765635258407272490),(1504,16779190447),(1505,4353827965996922167366),(1506,4464548966684519170080),(1507,13691871387),(1508,4722803382617142657056),(1509,1121523863517593781),(1511,36876480686282340498366493),(1512,76171477288263418171981992),(1513,8781514966982970359872),(1515,4612122915973982584861),(1516,7489927593561005318242),(1517,626469599377254078643258622120),(1518,9298086833846011830353),(1519,8781717634463827353766),(1520,589328374592849030665542664360),(1521,71939498851664492171223212),(1522,75264635309063060177043649),(1523,9187577558970179903655),(1524,13087801408),(1525,75566866831528410274480295),(1526,8596714223584733315110),(1527,463919145969901631),(1528,131404524937275),(1529,810742502202335370),(1530,48384350666815),(1531,8781686120810972037259),(1532,133053592060083),(1534,132507124932784),(1535,1026919682631073959),(1536,16711688368),(1537,9298194954321929101383),(1538,58032793237026040411971648),(1539,7084252339176946802713),(1540,8781523974182225010827),(1541,74962256325246109491724454),(1542,8781523974182225141926),(1543,11745337483),(1544,114358941212808),(1546,75869024256231152859619497),(1547,8929061902373264695465)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577738,get4 s2577738 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577738 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc7600981391649 0x2540138b9f1549 0x168446a8620874f 0x2a2402183a68eff) (w 0x21e610980f10c3a 0x20ec014819d026d 0x235410985be91ab 0x20ec43c80f10086)) (q (w 0x85c2af87370c3a 0xe9a43cc0f10426 0x55c2b18a89009e 0x2a1a49bc0f10026) (w 0x2a2441d893711aa 0x55c2b1804f0836 0x4c16182bb10f2 0x2a1a43cc2b501e2))) (q (q (w 0x2356027841b1512 0x3c400382bf0b86 0x24dc0ab85be926f 0x24de07880130426) (w 0x16c00a826f06ed 0x187415f855f02a6 0x254013801b1076 0x84c3118049056a)) (q (w 0x254607888790026 0x8ac1e788af064d 0xbf40a881ad113e 0x195415f856a913f) (w 0x20ec3ce889f010a 0xdd404a8027004a 0x12415a841f06ee 0x24dc4a8815102ae)))) (q (q (q (w 0x1992042c01301e2 0x106c52a825117ea 0x2142b482bf0ca6 0x3c49b895102ae) (w 0x21e415a80f10026 0x15a415f8652810b 0x227e1758bba90f3 0x68249bc17b0341)) (q (w 0x25460bd847517ce 0x255635483b70d79 0x262e0658003150d 0xc724cbc14b02a2) (w 0xc2a0431d810a 0x29b60a8814b1487 0x2bae34b8627035a 0x1a8457dc0030ba5))) (q (q (w 0x52c0d681b3164b 0x2b9c39b4b9f81ca 0x1e74575819d026e 0x214078821715a2) (w 0x3940d78ac5020e 0xeca573c0130426 0x2143ed4add95ba 0x2b9c3174bbb8c52)) (q (w 0x3c40098213173e 0x2f365448b6e95cf 0x13c54483a70a69 0x3c410b87370c3a) (w 0x2eec30f42178426 0x84c3108391042e 0x12441b879c842f 0x35c3d98aa5074f))))) (q (q (q (q (w 0x84c10b86270832 0x173210bcae701e2 0x2bdc198833706ea 0x166c03a870d05d6) (w 0xb8c4a88a610a86 0x8fc54480cb0b96 0x107c2e98b6f047a 0x5440a5815715ce)) (q (w 0x1cde00980f1042e 0x14542828a791795 0x1f2400180850272 0x4c0a887370296) (w 0x20de078821715ce 0xbac35e85c108c5 0x1b0419c8af705ce 0x6540c481ff00ea))) (q (q (w 0x298411585b70df2 0xc339868515ce 0x1cdc0a588370d42 0x4c078821702a2) (w 0x19e0338002842f 0x1ed239bc7e30c4d 0x21b23dac62304a2 0x31409b8173004a)) (q (w 0x4c07281bb033a 0x85c24a8bf1083e 0x84c2df80f115a2 0x2b4c1c08c0a906f) (w 0x3a451c879694f3 0x3c28b851114f2 0x68430f841f0026 0x12545f88137106e)))) (q (q (q (w 0x84c0788ad1042e 0x4e428a85050e6e 0x84c10b80850026 0x20dc06b8736906f) (w 0x4e410985150a0a 0x85c04280f10026 0x147426587a48e6f 0xe0c174867c906f)) (q (w 0xba61db85d10c82 0x125417488371731 0x265c1878181076e 0x109c21283b70d2e) (w 0x145c28a85110a0a 0x85c0428139001e 0x49c06b81250e6e 0x19aa174c0f10026))) (q (q (w 0x141406b82e90fc6 0x85c04281390a2a 0x19d2042c01301e2 0x8aa174c67108d6) (w 0x106457586970ac2 0x4c07887370426 0xe0e10b831d076e 0x5440a5869700cd)) (q (w 0x4c57581a10e6e 0x3c42a080850426 0x19e10b831d076e 0xc0d689370701) (w 0x19c6058389016a 0x52c0a880850706 0x107c10b84950e6e 0xc92033c0f10026)))))) (q (q (q (q (q (w 0x252c41d837f05ca 0xe042108c0b15ba 0xa40d0818b02f6 0x1240018137035a) (w 0x154a042c0d70f66 0x54434d808502b2 0x2160ab81590296 0x5540a780bd1589)) (q (w 0x4c07880670c56 0x10e441d42178426 0x28e2172c3ab15ba 0x187c00785170a22) (w 0x209c3cb431d8426 0x3c2888505063a 0x2b140d7862f0346 0x2143158155029e))) (q (q (w 0x4c07880670426 0xb941c0817b0342 0x85c02481370052 0x18ac0a78155158a) (w 0x84c06b87b3010a 0x21603380f10026 0x2a1a10bc4cb13c9 0x2fa40788857004e)) (q (w 0x2aaa18ec0950426 0x19c3158085054a 0xa9618e821301e2 0x187415288c7150d) (w 0x2541098be901e2 0x3c28b8511180a 0x2b4410980850c4e 0x2f32152c21301e2)))) (q (q (q (w 0x1a6c0278997035a 0x4c078806702b2 0x9c29a431d854a 0x3c40278085063a) (w 0xc76078804f012a 0x19ba1c1c2531319 0x1a9c18e865b11ca 0x144404282a502b2)) (q (w 0x3c4009800f0a2e 0x6b4115400f80ce 0x2e0c2a98003010b 0x1a6c2b081290246) (w 0x4c109862b0296 0x3c4007841500ce 0x4e18f8b14801f 0x52033c4150ebd))) (q (q (w 0x57c5b040f184e2 0x1f1c47f81d68247 0x205a094c1eb018a 0x2b242ff421382ca) (w 0x1d5a138c59d0bde 0x133c0ea42a58672 0x15860be86fa863b 0x174624380d50b81)) (q (w 0x19061f784811219 0xeea39bc31b17dd 0x3744f947e3857e 0x8ec5f1481792ce) (w 0x11ac35148378712 0x1cba472c6a10d3e 0xc2e9872108d6 0xc05a48e591ca))))) (q (q (q (q (w 0x5e44ac48ff8712 0x263600180ae926f 0x113a4f2c14b127d 0x11ac35b4a3986fa) (w 0xce43424a798d76 0x47c1144ac98b6e 0xc4a08fc1eb0f8e 0xaaa3e3c5170a22)) (q (w 0xf8a4ebc9d70466 0xcd41f14ad38672 0x145c2828a3a95cf 0x28ee0f483e28a2f) (w 0x24da500c4151401 0x2bde0ed81d903ee 0x2d860f9817903a5 0xd9a18ec17d0639))) (q (q (w 0x133427a4b8396f2 0x1f8a5e5c4811777 0xc6c5da4bd58292 0x13345958bba97c7) (w 0x2f2c19984829657 0x12c2199cb2b099a 0x1212133c26904ce 0x2f5a242c17d02f2)) (q (w 0x1ec5b04bd78136 0xccc0888bca97d3 0x2fd60748c0a97e3 0x6825e8cbd11595) (w 0x35456e4bfb81ae 0x304e18d849a980b 0xf243a8c75116d5 0x12ac39484b09833)))) (q (q (q (w 0x1fd401482e49837 0x2b74027879d026a 0xb961c0851b01ae 0x23fa1b2c51b06c9) (w 0x75a60ec1af036a 0x233a60fc4cd03ea 0x15ea51ec4cf147a 0x1752610c58d0006)) (q (w 0x121a611c6990006 0x30960d981b111fe 0x309e32a80030b85 0x1a92614c00f0385) (w 0x1782615c40d0812 0x24c2616c08f001e 0x2eaa617c48f06fa 0xdf41ec4c31801e))) (q (q (w 0x30d626681d49867 0x32c24a8a9316e1 0x2dc611581ff0406 0xf6a61bc4710955) (w 0xf6e26380f50812 0x2cda61cc4c70385 0x2dc65b88c3b82ca 0x30f6254836f09e5)) (q (w 0x30f41c7847b1089 0x30f621e84430a36 0x12a423d84eb16a1 0xde63958378987f) (w 0x2dc261ac1f11869 0x2ff44744b718366 0x130c25f86109883 0x174c29489b09887))))))) (q (q (q (q (q (q (w 0x3c2a185cd0b96 0x217400186ef0812 0x203c1b989991846 0x5640af838f0322) (w 0x2dc4458843d09f6 0x311626584cd0a36 0x2bea623c5290a31 0x14a446c4afb835a)) (q (w 0x30ce619854091b3 0x308400188d90b99 0x23663778afb035a 0x166c2e683370b95) (w 0x31260d6800315f7 0x162a625c0030b99 0x31362b485ab012e 0xc2cd809f000d))) (q (q (w 0x27c04d8554989f 0x31340d68c4e98a3 0xd246ccc4911b2 0xd6048808b0036) (w 0x1cbc05783ab1865 0xc61180cb10ba 0x30b446c8035031e 0x56406783750dde)) (q (w 0xe341c080e502d2 0xfbc1f6822d07be 0x133428d8b71188a 0x139c21e40358996) (w 0x63e28d82250117 0x1a46cc489188d 0x1a246254c338006 0x14a43778362988b)))) (q (q (q (w 0xad4198835f063e 0x19ec54285ac9893 0xd1c3be872b10be 0x312462282cd05b2) (w 0x32c42e8c21164a 0x12d45b881ad1846 0x57c4588331099a 0xd4272843b087a)) (q (w 0xa7a01ac51b031e 0x290a0c7c277007a 0x22c114477d8d2e 0x8aa045c0350a36) (w 0x22c6611885f83fe 0x132c4808bf90455 0xd4045816502b2 0xb345014a43899a))) (q (q (w 0x139c274843b06e6 0xea411980350456 0x290c26583810a36 0x290c42f8c449487) (w 0x22c0af8165006a 0x5d455081a09487 0x3d4204800f038a 0x16dc46c85b4838b)) (q (w 0xd7c37781c500ea 0x2dc44588409001e 0x59409c84cb096a 0xd7c3778c2d02be) (w 0x22c0ac84cd1486 0x21720e2c03511c6 0x57c0b281c510be 0xd601a808b099a))))) (q (q (q (q (w 0x1024244800f188d 0x19fc34186090d0a 0x132c25a8b71006a 0x290c1af86ef185a) (w 0xd60458159099a 0xeaa045c6ef0a31 0x3c1f341c58822 0x70600781c087cf)) (q (w 0x10da458c1410435 0x11f43c748d9878a 0x14f42a74a438e36 0x5de0c28177070e) (w 0x6161c7838b0951 0xe1e41686c50c55 0x14f623786790435 0x153e1b984e116b1))) (q (q (w 0x1b1620784090cb1 0x2a16297852b0d71 0x4c25acc3e107b1 0x9043dc41998332) (w 0xc725fcc239046e 0x1472624c1ed01f6 0x5f423045c78b8e 0x31363dd8b6e9897)) (q (w 0x8b2627cb8b1549 0x102c1504c5382ba 0x3144234c5584a6 0x315e264832c908f) (w 0x13fc0ef81a50435 0x2eb42d341a58a22 0xdaa5d6c531011a 0x199429886ef16f2)))) (q (q (q (w 0x2506298894098b3 0x146262dc4c91851 0x2a45d947b78f6e 0x317e03c8b2098bb) (w 0x31860a681530eb1 0x2fd638180d717e9 0x46408d80090155 0x2ae03c88888013)) (q (w 0x2605b85390011 0x25229cc1a31729 0xff41f34c638086 0x319e03b886c98cb) (w 0x136224bc4970439 0x87224bc4970a0e 0x53c3ac4c69801e 0x3c28c4c6b82aa))) (q (q (w 0x31be007808a98db 0x2cea638c2cf06ed 0xf5a639c3730682 0x1243864c7584ee) (w 0x31e6012870c98ef 0x119c63dc89d05e1 0x31e663c813298fb 0x211263fc0a30b0d)) (q (w 0x8043ac4c8191e2 0x6dc2564c8383fa 0x2de424e4c8588ea 0x32260f38ad2990f) (w 0x19ba645cb3b06ed 0x31e2646c4151506 0x31fc04a856502b6 0x61c3b84c8f98ee)))))) (q (q (q (q (q (w 0x8243ac4c918312 0x14c44f14c93840e 0x3c40e49e38cca 0x198a64ac531103b) (w 0x14c410f4c978992 0x31b264cc00f0cca 0xffc3354c97992e 0x327629782209937)) (q (w 0x1d6264fc4c318d9 0x4544264ca187de 0x328e1e38af8909b 0x132c2388af50a39) (w 0x329e4e3894c994b 0xdca654c00f0ff1 0x31e404a4a5994b2 0x32ae180809098f3))) (q (q (w 0xdcc1ba8b3b00ae 0x3294426891c995b 0x132c23884f6909b 0x32be20289d0994b) (w 0x13ea3dbc8750f6d 0x2b82658c375019e 0x32866508cb3882a 0x2eca65ac2030eb1)) (q (w 0x3c4f74cb78282 0x12c417f88b89973 0x1e2436984111596 0x22e633586370cde) (w 0xf6a65dc37b07b1 0x32fe1f08cbd84ee 0x10fc3e58291049d 0x330e20988749983)))) (q (q (q (w 0xa4414988c30885 0xb7c1bb837505da 0x50409f866f0aca 0x230e31b86690272) (w 0x2ea2662c3bb0cd9 0xd141764ba9801e 0xeea1a2c37506ee 0xe041d54cc7856a)) (q (w 0x31b2665c4111993 0x14c46374ccd8a62 0x11ec4034c6f8cca 0xdec1ec866c999f) (w 0x32941ef83491246 0xd2626584711646 0xf6265ac1ff1969 0x21c447c4cd187be))) (q (q (w 0x334e26582450492 0x21d266ac2df06e9 0x203c1b9498f931e 0x336617e8cc099af) (w 0x110266dc15f0cdd 0x103c6364cdd859a 0x13ec23e806899bf 0xbb41908b09051a)) (q (w 0x169c1a3834506e6 0x18dc33481dd03c6 0x33861c083ae9613 0x1994007897f0b0d) (w 0x25fe339860703ca 0x19d2671c27718ad 0x105c1ce497f92fe 0x6a42c34ce5801e))))) (q (q (q (q (w 0x6bc0da875899cf 0x11041f889fe99d3 0xb5c5ab49ff887e 0x19ba4ffc9ff16af) (w 0x14c465c4ceb951e 0x181c33a81e50cca 0x33b650f84629973 0x14c43884cef833e)) (q (w 0x267c29888ea99e3 0x198c19a89630272 0x12f433285310dde 0x23ae303867503ca) (w 0x267e0b381610eb1 0x70c0df80610305 0x4f409d821d001e 0x17ac33680f51766))) (q (q (w 0x3c33388eb082a 0x79425e86650a62 0x18622286070cea 0x1840c1c0a70b0d) (w 0x3e43ac40618cca 0x2dbc58580d10266 0x4e40a48951189e 0x18dc10e8bb30346)) (q (w 0x181c0f28531001e 0x19944bf80610cde 0x32dc2f548eb8cea 0x19d430388eb19e7) (w 0x2dba475c0610cde 0x68c04a8cf580ee 0xaec02189ad043a 0x106c646864f0aca)))) (q (q (q (w 0x14c4377800f0c6e 0x181c33a81e50cca 0x33cc47580610cde 0x18433786070cea) (w 0x278a030c6650306 0x23ae303867503ca 0x23ac65c8caf1171 0x1bbc007841f0cda)) (q (w 0x25fc30386650a62 0x32624d6c0610ce2 0x278e303867503ca 0x4e46278a2717cd) (w 0x198c19a8cb913c6 0x79433285310c6e 0x19c44bf86070cea 0x26b64d685eb00c2))) (q (q (w 0x19aa4f1c0d7189d 0x23ac30f4a2793a2 0x22e420689d091d7 0x1bbc00788eb1972) (w 0x25fc30386650a62 0x187c4d680610ce2 0x7943328531151e 0x187c4d686070cea)) (q (w 0x23ae00789d09173 0x1f145d4497f8a62 0x3c20c8a26935b 0x19c433285310dde) (w 0x25fc3354a2787f6 0x1994377866f0822 0x17ac65b83fb0ce2 0x19d430388b9144e)))))))) (q (q (q (q (q (q (q (w 0x187c0c1861f00c2 0x1c4430340618cca 0x261456348b98a62 0x22ae455867092ff) (w 0x5ec10b8bfb0b81 0x2e2c0818ac6944f 0x147426582e4991b 0x326633684050cd6)) (q (w 0x68c33285311951 0x131c4554cb98c0e 0x3c33689531932 0x199429886ef0c0e) (w 0x19bc030861f0ce6 0x225c40585a699e7 0x328421e89e10946 0x68c0d78ce918d6))) (q (q (w 0x14c4303800f0c6e 0x27863e285189017 0x132c4f04915922a 0x10142e089151943) (w 0x31ac5048789077a 0x131c3378531001e 0x1d723c4c6070cda 0x278448ac4710b92)) (q (w 0x170430384c7001e 0x18dc4f1866b080a 0x32843354cf78cda 0x1e2426389e319ee) (w 0x33cc405866d1932 0x181c00786370cde 0x187c33285310dde 0x32a4303478980c2)))) (q (q (q (w 0x1224338480b8a62 0x4c442381029943 0xe72423c0d71716 0x131c2988ca9801e) (w 0x211a679c3fd0c0e 0x187c3368cf31972 0x17ac3c486650dde 0x19943778cf2908f)) (q (w 0x88424c86e49973 0x289c64b8c610aca 0x278c09c8bf50702 0x14c4303800f0c6e) (w 0x19b41fe8673083e 0x187c423866d1972 0x1e2403086650dde 0x9b445044998bd6))) (q (q (w 0xd2a423c75d186e 0x1d7461b8ca504da 0x1dcc38081989143 0x2744338419988e2) (w 0x33a43fc819913a3 0x3c29883fd0346 0x132c4e841998c0e 0x3c33585c10332)) (q (w 0x19b41fe86070a62 0x159416189408333 0x128c56e84fb008e 0x42459183810e06) (w 0x202c09a813117be 0x68c674819901ae 0xf3c13684ac8333 0x19aa3fcca0908fa))))) (q (q (q (q (w 0x254c303800f13c2 0xff430384c70dde 0xc5437285649017 0x107c4a8875d18c2) (w 0x1e8c3648bac9283 0x11c3ce8025003a 0x9640b984ad0166 0xecc062847d0312)) (q (w 0xe0445e89130842 0x278c0d081391282 0x19b40cc880b01ae 0x17ac3c4841f0932) (w 0x181c00786370cd2 0x187c33285310dde 0x3b4488401d80c2 0x6662a5866e808f))) (q (q (w 0x1266298881d0c0d 0x2d123c4c17b042d 0x26f433847a387be 0x14c43778ca89017) (w 0x181c263881d8cca 0x31ba488c66d0812 0x25062048607098e 0xdec24c8cd109e9)) (q (w 0x132c30384790f12 0xf7413f83848933 0x784004427f87b2 0x12643ac80db19e2) (w 0x17143338941034a 0x10243398665001e 0x36e1c8860701ea 0xd2c40d82b518b1)))) (q (q (q (w 0x7740f184f90b4e 0x132c06d83ef0e22 0x199429886370cd2 0x1bbc00788ab0c0e) (w 0x131c33986650a62 0x2b206dc6070812 0x3c0df81c300e2 0x199c0c082070b4e)) (q (w 0x111430380f5098e 0xeac1ef8cba815b 0x6061e080d5087a 0x6961df82dd0881) (w 0x13d427b83ed1091 0x5ec23c80ad08c2 0x18dc33481810eb2 0x2b626581a50c0e))) (q (q (w 0x13dc1f68477049d 0x78c2d3834b09f2 0x132c31b866903ba 0x22341988ce2837f) (w 0x93c23b84f30cc6 0xb4416b82090c9e 0x2b41f7843f167a 0x18dc33484cb037e)) (q (w 0x120a056c1a50c0e 0x22aa048c091060e 0x4f409d8565015a 0x3c06d8139027e) (w 0x19cc33285310dde 0x181c3368409098e 0x3c00440ad9222 0x882004c0f50812)))))) (q (q (q (q (q (w 0x5040078009034e 0xe4454781df03c2 0x181c339866f0a62 0x244405686670b8a) (w 0x184332861f0cda 0x24346744009803a 0x19a426584711142 0x169c4f080ad8c6e)) (q (w 0x3c38881dd03c6 0x36e30384c7081a 0x3c26589ef1229 0x181c26389ad0c0e) (w 0x19c41be827e834b 0x169c29b80ad0a9a 0x6940ee81e303be 0x3d406d813d0276))) (q (q (w 0x103433685c1098e 0x181c2e286670cd6 0x2b620f84d30a62 0x2d2c1f781810eb1) (w 0x282430387110272 0x225a06dc66d077a 0x251c4ef8919199e 0x244c1d4875907de)) (q (w 0x78c2d383490702 0xef450480db03ba 0x181c31b8669015a 0x2b633285310dde) (w 0x325206dc1411171 0x274209dc6070282 0x334c491413d801e 0x132c0d2c4710303)))) (q (q (q (w 0x19a433585c1027a 0x69e33784030c6e 0x193a0dfc14119e1 0xa341438037055e) (w 0xf7c1fb8a9d0c72 0xed41e1834b09f6 0x244c3ac8a0908fa 0x78c2d383490702)) (q (w 0x3d431b866901b6 0x19bc09d81a70cda 0x1bbc3328531015a 0x2a841d540db8c0e) (w 0x5042018607001e 0x22f20efc0ad0cde 0x225c25181e19542 0x3c31b81df0786))) (q (q (w 0x2b433781410806 0x77e3038349018a 0xf7c08c80cd0845 0x169c1a4838103be) (w 0x69c06d81bf03c6 0x50433680f50276 0x24056866f0806 0x1bbc303800f003a)) (q (w 0x18430f86650a62 0x2630f86650306 0x105420c8cf30cdd 0x1044675401d8bd6) (w 0x3c6738220815b 0xfec40e40db8c0e 0x36a08cc607098e 0x464208866f0282))))) (q (q (q (q (w 0x19b42988673003a 0x22f200ec6ef0cca 0x81c0da80d1034a 0x36e31b86691926) (w 0x19b426383fb1999 0x2430f86ef0c0e 0xcc44fd41198cca 0x4643e2884d0277)) (q (w 0x19ac11d863701b6 0x7420c841b0c9e 0x187c33280610a36 0x36e00484150cde) (w 0x19ac30385310279 0x46409d8ca48233 0x106c337864f01b6 0x19941fd84150832))) (q (q (w 0x184004801d0dde 0x2aa43b940db8c3e 0x17044d681dd001e 0x7426385310cd6) (w 0x181c06d85eb01ea 0x199403080090cda 0x774056861f0dde 0x181c06d85eb0a62)) (q (w 0x2b630f86650012 0x24342148ce9186d 0x26b428d84711646 0x181c263866b034e) (w 0x11f40f041198cda 0x228409d814109ee 0x152c0f181a30b4e 0x19bc3278141043e)))) (q (q (q (w 0x2b408c8411082e 0x7406d85eb01ea 0x3c31b86690cda 0x199429886ef0c0e) (w 0xfec28d80610c3e 0x187c33281830012 0x7600786d48013 0x1860c4818d0341)) (q (w 0x87409c81a313c5 0x794292800f1766 0x3c673821c815b 0x187c30381e50a4a) (w 0xdda06dc6750ce6 0x2eca08cc9431982 0x31dc4ae413b9186 0x1d2423a8cee827b))) (q (q (w 0x12409980f90eb2 0x17046278b6f01a2 0x87405681390346 0x18dc28e84d11766) (w 0x19d40f28525001e 0x2b606d861f0c0e 0x2b409dc13b0bd5 0x19d4004861f0c0e)) (q (w 0x3c65740ad81b6 0xff464c866e834b 0x19b4303800f0a32 0x6fe63b8c78834f) (w 0x122430f852b034d 0x181c33884c30ce6 0x19c20d3c0ad12a6 0x3c28c848912a6))))))) (q (q (q (q (q (q (w 0x181c20484c90a56 0x187c33980ad0cda 0x69e33181a70bd6 0x2b74079804f0f39) (w 0x35c584813d0386 0x19c41c081a50cd6 0x132430f800f12a6 0x69c331866d0c0e)) (q (w 0x2eaa0d2c009015a 0x77e4618b090fd6 0x3d433184c9001e 0x181c30f81a50bd6) (w 0x2405681a70cda 0x1d641f78c3c834b 0xe5c1da8a0918d6 0x35c068866b06fa))) (q (q (w 0x4da0f0c637019a 0x4f40e180f318ee 0x254c33881e11612 0x181c264861f001e) (w 0x2405686630cda 0x17ac07a81de827b 0x1404297866f027a 0x132433681a509fe)) (q (w 0x187c303800f0cc6 0x4f60d380ad0012 0xfbc1768ce90eed 0x69631b866907da) (w 0x25142e082d91035 0x18dc334847100c6 0x69e37587b680c7 0x11c431b86690301)))) (q (q (q (w 0x70e06888bc8303 0xd1c52c884309f5 0x77e0ee81e30b4e 0x3c2c381a9043a) (w 0x140c004861f0c0e 0x786056813d0ce6 0x6fa104c139153d 0x139c26f84e51962)) (q (w 0x2405681e10a3a 0x78c104825a84ff 0xcfc2d3825704c6 0x25f44c783470e56) (w 0x18dc33483ed059a 0x9fc2f5819910ea 0x181c00785870352 0x140c05680090c3e))) (q (q (w 0x6660f08673027a 0x21d20f0cbd913ad 0x2b431b86691566 0x69a056c199027a) (w 0x105409d413d8822 0xd141768c728277 0x5242b281999152 0xf8444885a71766)) (q (w 0x149431b86690cda 0xdca09dc13b0cde 0x198a104c2d505da 0x19d405680090276) (w 0x36e06d861f0c0e 0x4f209dc20906e9 0x198c264800f0826 0x4f6339852b0c0e))))) (q (q (q (q (w 0x3c20c841b034d 0x19cc29586630992 0x14ac1fd8ce4834f 0xf7c65e42098ce6) (w 0x169c1a384f904b7 0x193c54781dd03c6 0x69c2f5866d0412 0x19cc295813d0cde)) (q (w 0x2b428d80090c3e 0x181c33184c901b6 0x19ac29789e0827b 0x8ec20c866f0302) (w 0x146c0078181882a 0x69e33184c907f6 0x9dc07a87fb0ce1 0x193c335866d00c6))) (q (q (w 0x242098411034a 0x132406d80ad07f6 0x1c42031c6070cc6 0x18c337852f1612) (w 0x181c09e81a70bd6 0x36c05680090c3e 0xfec28d818080c7 0x60446185ea8303)) (q (w 0x198c2648063027a 0x2430f8607001e 0x2012031c0db015a 0x1e8c339413d807a) (w 0x19ac54f8b0903be 0x21d420d84170bd6 0x187c3038cc30cde 0x18c06d80ad0012)))) (q (q (q (w 0x17ac20d887481b7 0x36c661866f0282 0x18e30f80ad00c6 0x1c244a186f1064d) (w 0x275a056c009059a 0xbb41488285128e 0x1c241668375015a 0x2b600486370cd2)) (q (w 0x335406dcc7f0ac9 0x315c406895c8303 0x3c33680f504ee 0x69620786630c0e) (w 0x69e1a088450689 0xcc464781a50bd5 0x187c03180090302 0x161a056c0ad0c9e))) (q (q (w 0xb7c08c41a58132 0x323c2f5813f0aca 0x4e431b86690302 0x187c0048063015a) (w 0x4660d285a6815b 0x2b40c081df868e 0x2b603180090c3e 0x161c03b80990b4d)) (q (w 0x60663b80950e1a 0xdd415a8cc50ce9 0x24ac2c342098012 0x2b4104866e84ff) (w 0x19a409d80da8413 0x50410440db8c6e 0x18c30f81810bd6 0x187a09dc0ad0cde)))))) (q (q (q (q (q (w 0x9fc303420998fe 0x2cec1a2427f8c3e 0x2642b285a70682 0x18dc33485870146) (w 0x5040df85ea85af 0xb5c339827f0272 0x18c004861f0276 0x4ee33a80ad0cde)) (q (w 0x19cc20189531015 0x3c0c080db0bd6 0x14bc03180090c0e 0x4ec30f80ad0cde) (w 0x2430f813b03be 0xb3c43a40ad80c6 0xdd42c380a30aca 0x20c13286de8277))) (q (q (w 0x31c402283411112 0x2642b285a7059e 0x4ec43a85870146 0x187c31b8669015a) (w 0x1c32041c0630012 0x26418085a712e2 0xdcc06d8587064e 0x18c30f800910fe)) (q (w 0x19bc0a0846e815b 0x1ee411d8b1b0bd6 0x19cc0d487570ce2 0xbc459d81e5068a) (w 0x169c1a383410cea 0x161c05180990aca 0x18dc33480ad0662 0x20c28d80090c0e)))) (q (q (q (w 0x1d62004c0630c3e 0x6b40d88c8318a6 0x58c64140638012 0x24031822b045e) (w 0xef40ac890080c7 0x32d462940838366 0x240d681b10eb2 0x8bc0b18cb4815b)) (q (w 0x2b600480ad0456 0x36e37687c10d49 0x4ee35884070cb9 0x60625c84bb0cfd) (w 0x1af20dfc4b70d05 0x172a0efc48d0922 0x1f541b342658bba 0x76c084821084ff))) (q (q (w 0x10244dd42d783ae 0xcd425d84d885bb 0x6fe25d81be860f 0xd2608a810d1695) (w 0x1a1a1c2c7d506d1 0x18821cbc6bf0982 0xff432d43bf866a 0x36c28c4423880e)) (q (w 0x158c15d85708853 0x6fc1cb446f903e 0x24642058696837f 0x91c1c5863f0caa) (w 0xcec28b43978712 0x145e1e283b08933 0x1a3a29bc3030909 0x9b4192454b8a42))))) (q (q (q (q (w 0x153625684ab05fa 0xb441e481670881 0x1bb61de84b08c73 0x1e262c082150af9) (w 0x1e8e06580030161 0x1ede1c7838d1775 0x1ee626084c50d61 0x25623e0cc2b0a31)) (q (w 0x2f223f5c16102ce 0x19723fdc5b1066e 0x23f2405c659097e 0x11bc1b5480d8282) (w 0x4f609f813c903b 0x207e20784030cb5 0x210e30e803d0abd 0x212631182150bdd))) (q (q (w 0x21362dd82150b7d 0x224635d83350d01 0x22862bb83350acd 0x187a455c7df0961) (w 0x16d245cc6650a62 0x1d40e048c38922 0x12f434348fd83c6 0x244e06a88bc9223)) (q (w 0x27ca495c6e90a31 0x8cc1d4494181aa 0x2d463e49518472 0x1a0c19b85b492bb) (w 0x19fc25f8682931f 0x24dc48047b98f72 0x19fc18b87fa935b 0x24dc60f47fb8d66)))) (q (q (q (w 0x6fc28c49bd8006 0x278623d84ac93a3 0x1aca488c4c91221 0xc545da48039006) (w 0x289e264867693df 0x19ca52cc4850959 0x1ad20efc1df1942 0x6060c08687098a)) (q (w 0x166a547c0050a81 0x12443544a9d8006 0x169a54fc7c50cd6 0xc2a948c39186) (w 0x113e175844e9543 0x2aa635a83350cfd 0x28e2559c4750da5 0x11d42554a398922))) (q (q (w 0x2cf65da86209613 0x10f25a2c3ed128d 0x41c3d14bab822a 0x21742638c22975b) (w 0x185426386b097b3 0x5944ac4bf59886 0x307e0f887b70666 0x196261ec95918f9)) (q (w 0x2c92627c605098e 0x2cb262cc20303fe 0x1a12630c0c503fe 0x2172637c6b3098a) (w 0x1a12639cc231752 0x1acc36085b714d6 0x12f43084c798c2e 0x10fc15a838498ff))))))))) (q (q (q (q (q (q (q (q (w 0x131c25c8618870b 0x14b429186ba8973 0x184c07a86ae991f 0x15dc1dd85709927) (w 0x21e41dd4c958ade 0x32660ef8518992f 0x328606080c502d9 0x184a15dc2bb0775)) (q (w 0x123c3524a919522 0x1c5e4888716995f 0x12f435f49118a32 0x12dc30a4cb58986) (w 0x197a65accb50c32 0x100c2a94cb9891a 0x32f60f68c529977 0x8a23fdc7fb0cd9))) (q (q (w 0x29c3154cc182be 0x13242bf4cc38b26 0x23fc61e4cc58b12 0xf1461b88bc999b) (w 0x1a6c5504cd181aa 0x29be2628a6e9543 0x230244ac67b1129 0x1e8c61a4cd3835e)) (q (w 0x159261ac7b7126e 0x30ca672c587014a 0x2942ab4c338ad6 0x2a72628cc510af2) (w 0x314a673cc210136 0xcd45ee4ce98406 0x22425eec36b06ce 0x19d2448c8a10dca)))) (q (q (q (w 0x2a82675c5990632 0x1fea677c15d02d2 0x12343ac47fb8812 0x3a44f9875099e3) (w 0x33ce0d880c101ba 0x1c4a5c1c7d51705 0x32e432747138362 0x198c249867c9973)) (q (w 0x19d424986ac99ef 0x33ee18c858e99f3 0x33f6342848d0cc5 0x33fe2db848d0b4d) (w 0x12342d38a6b0cd9 0x33f43a1875b18f2 0x161404d85a498f3 0x162419a85989a03))) (q (q (w 0x11bc1b188a1014a 0x1cba450c35f16f2 0x23d421f4d039772 0x1ae2682c1150faa) (w 0x16ca683c66f091a 0x16b2684c5930136 0x339e6738c210136 0x2cd2685c0611179)) (q (w 0xba426c4b35866a 0x18c2174c6750ce6 0xc1403443bf877e 0x2562182c087011a) (w 0x5741134d0d9526 0x34465d48c229a1f 0x308a25cc4b918fd 0x22524c4c5b11312))))) (q (q (q (q (w 0x1dca63fc20103fa 0x2c6c2b04d1392b2 0x133c4bc88bf12ce 0x19f44a786ac92cf) (w 0x6841d28466929f 0xb0c0a183ba9a2b 0x27ee19a89fa9a2f 0x34660d689591849)) (q (w 0x118a68dc2011a1d 0x8a268ec4ab073e 0x347e28d815f1756 0xf2e1e58a1f1295) (w 0x346c11581fd17fd 0x183c24586169a43 0x3042e889089a47 0x30960d68c248ba3))) (q (q (w 0x340e2ef8d031649 0x3496244848b0d51 0x1af2693c4d112f1 0x123c6324d29891e) (w 0x197415e857298cb 0x34ae268851c857b 0x1ad2696cd250a31 0x1ae2697c61901ea)) (q (w 0x1af435586b318ca 0x244a632c6170d82 0x48c4d649138182 0x22524d6c1b30f92) (w 0x34a43554d318bba 0x5e40944d259a4a 0x34ce69285189a53 0x30406a81cb12f1)))) (q (q (q (w 0x72e0d881650452 0x30660d880c11831 0x34d632b848f0cb9 0x1722660c2031981) (w 0x11c461b875d0736 0x1b8c5964d378996 0x245626589148dc7 0x183a69cc471167d)) (q (w 0x182257fc61715fe 0xf045654b05960a 0x24521e0c0bf02ca 0x100c5dc4d3b8b82) (w 0x34fe60c89ac9a7b 0xeba6a0c2011845 0x11544c08d439132 0xf145b284ab08a6))) (q (q (w 0x2ea246cc0d511b2 0x4440b64d45891a 0x16dc3ab85b49a8f 0x352e0ca8a469a93) (w 0x35361de86d30ea2 0x164c2ca8d3d0b2d 0x32d428c4d3d8b32 0x35461de8b6a9a9f)) (q (w 0x354e650819513f9 0x35563e489271179 0x24026abccb51a65 0x122c5d4417f82fe) (w 0x2ea42b74d598d2e 0x2ea43524d5b8aba 0x2ea43594d5d8c1e 0x58c54e4d5f8c2e)))))) (q (q (q (q (q (w 0x358e19b86829ac3 0x34a468a80031761 0x133c54988bf0ec2 0x1d864f980d502fa) (w 0x22fc69483a5090d 0x3456267817d13e6 0x2bc2438c4911fd 0x27cc5fc85d10252)) (q (w 0x3a41d5412982fa 0x16b454e4c4981aa 0x343e0f68d0e953b 0x8bc0f581ed1ac1) (w 0xd9a6b0c5ad0456 0x2c9418f848d19ca 0x146426c84690da6 0x31fc61085df066a))) (q (q (w 0x298411581dd0402 0x31fe20883c10e2e 0x28ae6a88a2b0da5 0x35025c1c35f1705) (w 0x298463f822b0812 0x2e0a63fc4110782 0xd7c5158c7f18a2 0x2984580822a98ff)) (q (w 0x185c0528b349603 0x15fc30c855d0c12 0xd7c5158c7f001e 0x25646ac8d0c9457) (w 0x59442e8c231202 0x2984115822f0402 0x124c3364b35822e 0xee42d74c7f8d4a)))) (q (q (q (w 0x338a1dcc4930d5a 0xee4303864f111a 0x1f5467b845d08d2 0x1c5c1af8c7f0796) (w 0x77408b87fd0b82 0x14644ad815f13fa 0x5ec24a8d0d1856 0x45c38b8b350ffa)) (q (w 0x146c1c243b99456 0x57c4fe81150772 0x31441af84951a1a 0x1c5c59a87fd02f6) (w 0x30ac1ce8a2b022e 0x1ffa1c2c7171456 0xc6446e43b9817e 0x3c4ad86050c0e))) (q (q (w 0xf2c28d88fa8797 0x167c30c833b0aba 0x21740af8229022a 0x1ff40bd83b9001e) (w 0x15fc08b8717166a 0x5ec1dc8385001e 0x28ac59a8c510ffa 0x185a1c2c1170e2e)) (q (w 0x15fc30c859f161e 0xe1469343b9801e 0x8bc0b2817e8797 0x10bc69547ff94c2) (w 0x624114818b0956 0x1ffc3fe880102fe 0xee46ab488d822e 0x45c3ff8c51111a))))) (q (q (q (q (w 0xe161e58c2b070a 0x20721dccc6d10b9 0x116462443cb9302 0x24241e587ff8a36) (w 0x8bc08b83e501aa 0x16441dd8592903b 0x325440e80a50b32 0x11bc1af8b790272)) (q (w 0x8bc48487ff1302 0xe141f280d511b2 0xfac309481d822e 0x3c2bf855d0c2e) (w 0x164c18c866e87d7 0x155c16185b2911b 0x167c393861291b3 0x1c9e00786190aba))) (q (q (w 0x228623788a106d5 0x2a9446ec0770e99 0xc9428e823d083a 0x12ac5b5847308a6) (w 0x184c0528af291f7 0x356c28c800f0afe 0x2e6c38b88fb0dd6 0xf9407480dd1212)) (q (w 0x2074366835f045e 0x19ba47dc117070a 0x169a515c6a70926 0x27dc579c5af0926) (w 0x15fc18c860693ef 0x27de4fb8518961f 0x2cd61b588e711b1 0x226e2bb889b0d75)))) (q (q (q (w 0x2e6e2ae86e50c25 0x236244dcb351135 0x169a1b0c3611012 0x27da46cc5790632) (w 0x2c3c256846906c2 0x1b3444d831519d6 0xe1438b8c51022e 0x226a1b0c81d11f6)) (q (w 0x31441af881d96f2 0x23ec1c2836113ef 0xe1447d8c510e4e 0x34943668d4e86c3) (w 0x244c6aa83eb022e 0xe1408b8a6107ca 0x202458743eb86c2 0x33ac256846911b2))) (q (q (w 0x314465a8b11062a 0xfac1af87d506c2 0x1d446a984aa86c3 0x20266288b348e4f) (w 0x1b0435d82c31789 0x2de462888090aee 0xe141f5835f06c2 0xd86628889a8587)) (q (w 0x8bc53081630195 0xe1668d8c6716de 0x347417b83c30649 0xfae0bd8a230956) (w 0x231a404cc7906ad 0x105c04a807f11ea 0x34244048d01008a 0x1f545bc87171706))))))) (q (q (q (q (q (q (w 0x2f5c2cf480986be 0x2024007857f0c32 0x1ff41f5880996f2 0x83c0bd8061032a) (w 0x8ac117815d02d2 0xb0c1c2835f022e 0x150c40c8062870b 0x100c63385bd001e)) (q (w 0xb0c4fc8c670aa6 0x34aa1f5c385196a 0x6543fe84ab0742 0x574107818900c2) (w 0x1d5a3feca47045e 0x166c2e9833b8676 0x16e244dc5430e42 0x34f41b3809b1a92))) (q (q (w 0x23661af87d516f2 0x185c2cf82a50c11 0x236400786190c2a 0x8ac11781dd02d2) (w 0xb0c1c283eb0ffa 0x79c44d42c3822e 0xe162de87210b36 0x1c8418f80a504c9)) (q (w 0x6cc2bd85d3000e 0x2ff445042658586 0x80461280030a36 0x645bc8305044a) (w 0x1dc04a819b0096 0x6c40d981ad06be 0x15fa132c2c304ca 0x2eac11643eb95fe)))) (q (q (q (w 0x6cc5c147fd82be 0xb0c132889b98a2 0x21746a28b2484cb 0x20452e8c831312) (w 0x1f82450c71702d2 0xd7c5bc88a11a0a 0x1044450c16913b6 0xb0c0d881b3035a)) (q (w 0x2ec68c48d984ca 0x15640d881b317f2 0x29745f98c0a91eb 0x319c05a88f50a36) (w 0x23d60d881b3035a 0x16402e826b0029 0x67405a8c0a84d7 0x23d41af880891f7))) (q (q (w 0xb0c0d988d904ca 0x146c0cd86fa9013 0x6cc0d688a10b82 0x99416181b11012) (w 0x228663685bc8df7 0x5742ef8ce71a61 0x319c04a801b04d6 0x1bec36688a1007e)) (q (w 0x1c5c4048b790dd6 0x6b41af811704ca 0x99616181b10366 0x1c8437dc00f1771) (w 0x20262a185d30b7a 0x186430a895f0c2d 0x349a46cc00f0afe 0x8043c948f584ca))))) (q (q (q (q (w 0x9440ce83b28f27 0x2de43ac8895176e 0x6b43c988ff0e5e 0x257e20881b10366) (w 0x257c44dc89b0585 0x257e13282c306be 0x1dc47f80310609 0xc60ce88fb1816)) (q (w 0x340a47dccbb1011 0x207c100885d001e 0x25400c804b060a 0xd8447dc8fb00ee) (w 0x6b41af8b7912be 0x99416181b10366 0x1464206877c86c3 0x6b43c9885d001e))) (q (q (w 0xd846928cb50362 0x226c16181b304ca 0xd8447d89f686c3 0xb0c0d881b3035a) (w 0x1ecc05d436184ca 0x10342a0489b833a 0x20224afcc671012 0x9ac3df803f07f6)) (q (w 0x1f840638113022a 0x276c0b488f512be 0x99416181b10366 0x100c68147e186c2) (w 0x6c135815d19de 0x23641c2803f012a 0x6c41b087e111f6 0x68c0d98265035a)))) (q (q (q (w 0x1f9422142658586 0x1d24192824304ce 0x48c5b288170792 0x121c44e81b3135a) (w 0x22fc4b08d291636 0x172a091c4cf02fa 0xb0e2a1870d14d2 0xd862ba803d0cbd)) (q (w 0x3c21c2c285178d 0x134c25c40ef81de 0x12e626586f081e3 0xe1a378c4cf1895) (w 0x104446b4387822e 0xe5e1fd83968e93 0x27c23f0c16319dd 0x1a5c53648d7848e))) (q (q (w 0x233e26788ce91eb 0x30e2381c4190e05 0xd7462a495f801e 0xa761ad829c86bb) (w 0x18e24b0c35316f9 0x131445b46398826 0x1f7624687dc916f 0x278a4c4c1791479)) (q (w 0xf2404149e38832 0x5c629381708107 0x2a6a367c2150d9d 0x2dc460c49f1898e) (w 0x1efe5fe87be93f3 0x27aa4c3c33f130d 0x133c2b049eb899a 0x190606286408ac3)))))) (q (q (q (q (q (w 0x14f251ec4cd1795 0x131c5d4453d801e 0x2a6e1228ca294db 0x4f2406c40f1019) (w 0x6d4668413d881e 0x24c6249893095ff 0x86a587c40f0235 0x31c4ff421b842a)) (q (w 0xd4e1a98a6893ff 0x249a3a8c1b30ea1 0x13345f849278f92 0x125e27f849694d3) (w 0x5c252ac41b14a9 0x148c183417187fe 0xd6e1ad8a6e860f 0x261a4f8c00f13e1))) (q (q (w 0x8f454d498788ee 0x2036297880c94df 0x47a54dc0c115fd 0x2ff466c411f835a) (w 0x27fe0b089fe95ff 0xa0a24bc511092d 0x149c21342838836 0x6cc6a68d3e884f)) (q (w 0x22541a987589623 0x2ee259ac1eb0e5e 0x2c9447284090026 0x308c61085df0e5e) (w 0x270c0e581a3035a 0xd7c08b81231622 0x2df459a822a96fb 0x48c0e58b1116f2)))) (q (q (q (w 0x9944e1811706be 0x2c9419d8a9c966b 0x7ac0b285df0e5e 0x8ac11781dd03de) (w 0x2394643433b9386 0x68c0d881ad164a 0x2c4459a8d250676 0x270c08b835f0246)) (q (w 0x41c42d412384ca 0x29e43ee433b927e 0x216e2c986b90cde 0x20761af81231039) (w 0x89c0ec81071325 0x89e03c81ef012a 0x45c1138c511039 0x7ac60a481d84ca))) (q (q (w 0x2c46115822f07ca 0x20743938885045d 0x48c13281171622 0xfc5bc82c28e4f) (w 0x150a40ec35f012a 0x17542a987210502 0x6fc40e807d0ba6 0xd7c11382818faa)) (q (w 0x8ac0e7881c910b 0x33cc5b941cf910a 0x291c117881d83d6 0x1c9c68781cf0f92) (w 0x73e0918265022e 0x8ba094c4cf0251 0x4a424a8761102e 0x73e1328117039e))))) (q (q (q (q (w 0xc14116810f02d9 0x6b40d8807903de 0x48c08b89f70e4f 0x1d8613281cf0366) (w 0x8b2140c35f0501 0x7bc04a830500aa 0x9943b0828100f2 0x73c0d981ad0246)) (q (w 0xc74083822c8247 0x133c0be8c2503da 0x48e13281cf0246 0x7520e7cd2513a1) (w 0x28f40888101183e 0x99626681f11a52 0x1b942b383370aad 0x150a140c3670aa2))) (q (q (w 0x1da457d870d1306 0x154603e806f06be 0x2c5c1168a4704c9 0x48c08b81f1099a) (w 0x12041248aa284cb 0x120665086e30906 0x1cbc54e8bcf10b9 0x15023b0c8950eb2)) (q (w 0x146c21f488586fa 0x1d824c1c3ef0c82 0x9945fa828102c6 0x80c0ff822f11c6) (w 0xd7c5bc81230456 0x238c0b18c508ec3 0x80c3b083b9045e 0x77c091822b03fe)))) (q (q (q (w 0x45c3e6826517ea 0x43c04884fa8ec3 0x814116816d1a8e 0x45c1b383310502) (w 0xa0667483b88123 0x1f345fa81df0122 0x2461af8b79022e 0x31b42ae80a50afd)) (q (w 0x24414087cd17ea 0x1f343b081b1035a 0x994091811717ea 0x100c64f409183be) (w 0xa06550885d0e5e 0x8bc0ff816518e5 0x31ca3b0c22b1982 0x1d840d881ad0f2a))) (q (q (w 0x48c0ef809117ea 0x3745b9409184ca 0x7fc3b0c203117a 0x6cc3e48a47045e) (w 0x24609182650122 0x9961fd8ca91735 0x15924e8c4c7172d 0x32e41b0803d091a)) (q (w 0x1594246857493ef 0x2bee6788b249547 0x19bc59ac1431861 0x2cd43594b7d8cda) (w 0x2a8c5be848d0d72 0x2c624fbc75b13ee 0x7c418e822d162e 0x9944a94b178996)))))))) (q (q (q (q (q (q (q (w 0x45c0918091162e 0x24458b8b9b13a2 0x132c1e581170246 0x2dd2132c1230122) (w 0x6b442f43cb82c6 0x238e4718c5090bf 0x1bac18280771141 0xd8a450c6e907f6)) (q (w 0xcc4450898108de 0x8b40b6810f0e5a 0x238c0d88c51040a 0x132c1af8b7904ca) (w 0x24458b885f12a6 0x31b2132c1170246 0x1c4c42e836397b2 0x9943ca89790dd6))) (q (q (w 0x217c4a983fb0996 0x45c0918091162e 0x217457d836284cb 0x2c5c1328ce90796) (w 0x2444a983fb022e 0x2762132c12310be 0x34dc42343638272 0x9940d98b71045e)) (q (w 0x246091809112a6 0x29b40e080750b61 0x9961f0868c8247 0x1a5434687d51259) (w 0x31b430548a18d26 0x110a4e8c71711c7 0x1fbc2c449d9876a 0x2c660a187e2962f)))) (q (q (q (w 0x159a59ac1a30fb9 0xd725bac55d0992 0x8dc22e4b7d807a 0x5c61f081709707) (w 0x22840f787270455 0x1a44048868f022e 0x77c04548a18122 0x100c3488695096e)) (q (w 0x2284305800f0d1e 0xfc2e6408b8122 0x319c2e648a1812a 0x19dc3f78b978b56) (w 0x2c9a450c8a115e2 0x270c6228b27835a 0x1fbc2d54b9b8e26 0x4346228a610cee))) (q (q (w 0x1a54235822b045e 0x2445cd860b0e26 0x2284045858b166a 0x1994348869508d6) (w 0x2ed2045c0910d26 0xa5c025873316da 0x6840e48095083a 0x5c42c847338a3a)) (q (w 0x1cce08b87329143 0x1a0c19c83e30d61 0x77439985b50d6e 0x250c15a84268e67) (w 0x1b0435d8b99049e 0x37457787330c9a 0xf940f781390186 0x1b34588822b045e))))) (q (q (q (q (w 0x109e0458873022e 0x1f5c18d88a10b1d 0x250a399c1df10b6 0x1acc12783e10fe6) (w 0x31c399864b0d72 0x1b34116813902da 0x1c9c57781a310e6 0x45c21381b10116)) (q (w 0xce44da8bb882db 0x7b454e8b25112a 0x6c4366816d03ba 0x45c2138727035a) (w 0x1aec5cc882a82db 0x127a3ebc6c10b32 0x1af435b831b12aa 0x68c3eb816d0b2a))) (q (q (w 0x19b20b6c1df084e 0x19bc0a1842782e2 0x19d433985650cd6 0x9641d7414382da) (w 0x89c06a80e915de 0x2c4411783e51302 0x250c193416d8702 0xeaa3ebc377044f)) (q (w 0x1f5c1718417033a 0x6c43938aef07a6 0x21cc0a1838102da 0x1f5a0a1c08b022e) (w 0x2e20b6c87305c6 0xc9c180824112e2 0x1a1a1e9c37310fe 0x1d5c393c59917c6)))) (q (q (q (w 0x1afc1f386b68fe7 0x109c337485b8c2a 0x305a213c6750cd6 0x50c11783e51942) (w 0x31b430948a1822e 0x1cce3998c6492ab 0x109a37dc6fb1521 0x22840d186fb0e66)) (q (w 0x50c08b8c650d9a 0x1bee6368618884f 0x1b3465a81df084e 0x1842213c1170286) (w 0x2d9c303473382e2 0x26d663686149143 0x45c0ef86cd084e 0xf92213c143196a))) (q (q (w 0x23ec5774a919226 0x6c4268898102da 0x23ee08b8a91035a 0xc6c5b38b170af1) (w 0x185a24ec46b093a 0x127624e86b914be 0x169a393c7270d81 0x198c6418a5f854a)) (q (w 0x774588c6750ce6 0x50c47d8426962f 0xa9444a41438116 0xa9639785df164a) (w 0x7740f781eb1ac2 0x1d62213cd0f0456 0x30844728b250fba 0x2cd60d181ad11f7)))))) (q (q (q (q (q (w 0x50c65e83cb084e 0x32c6338b6e884f 0xce42cf4b99841e 0x2ea66368b9b8c12) (w 0x2d4c30b47f38fe6 0x16dc5a9c6851592 0x2c5c393c7270fe6 0xb3c40f885b03ba)) (q (w 0x2e645308aef0fae 0x109c65a83cb03be 0x8ac117810d0286 0x77c1dc47f38116) (w 0x1f8420183b9996a 0x1bea3f0c22d18a6 0x77c1dc8a5d093a 0x6b43f08b17196a))) (q (q (w 0x109c1e587f30346 0x44c135449d8286 0x100c40f8aa1008a 0x9ac24e89b484d7) (w 0x1fcc0d687e1044a 0x50c1e58427196a 0xa9454e414383be 0x8ac0ee81ef03d6)) (q (w 0x9ae38989c3166a 0x68c0d6815f11f5 0x50c389822b045a 0x2bc1d68540854b) (w 0x91c13682610006 0x309c38482cd0fae 0x26c41fd840f081a 0x2c9444a885d001e)))) (q (q (q (w 0x43438988ff0196 0x2ea43ab43ad845e 0x127600789b0884f 0x109e21386190d0e) (w 0x1bee2db8b530d81 0x109e37d81dd084d 0x194441087ef0b49 0x197c33087578c0a)) (q (w 0x32d40ef8427081e 0x19cc52f8662884f 0x1f5c16684270cea 0x7741d68a6115de) (w 0x22c0a1826b054a 0xb3466f865c875b 0x1cbc5308aef0fae 0x8bc08683ad0c2a))) (q (q (w 0x9ac65a871303be 0xeb6152808b0286 0x77c1dc87930e4d 0x197a213c1dd196a) (w 0x1f5c166877b0eae 0x89a393c41f15de 0x309c38482cd0f96 0xfec20787270f26)) (q (w 0x89e0ee8b11084e 0x1f5c16688c90cb9 0x1cbc007879315de 0x6b411282270c2a) (w 0x9ac65a871303be 0xeb4152808b0286 0x110c13687d68117 0x32ac1b9414386ee))))) (q (q (q (q (w 0x6c41dc42278682 0x7b40f58b2484d7 0x7ac6798c44854b 0x12dc20188e3021a) (w 0x1a4434a868f0922 0x6cc11780910cca 0x20721d6c08b148e 0x109e08681b30f92)) (q (w 0x12de06080e90ea1 0x1c9e1078d211179 0x2f9459d802f10cd 0x1f2430185bd005f) (w 0x1d5e0d984ad0642 0x1f2431b802f0e19 0x20640d984ad0642 0xeb465a8757001e))) (q (q (w 0x24040ca84ab0786 0x109c1f287270312 0x12dc52387c9021a 0x22c08b81b3045e) (w 0x2cec48b886c805f 0xba3abc6490a86 0xf0c19087570f9a 0x65448084ab095a)) (q (w 0xeb41f287270312 0x109c08687c9022e 0x6cc11784b7148e 0x20c255402f8116) (w 0x20e0d98189032a 0x20c3a883bd02fd 0x8bc21384b7005e 0x45c04581b3148e)))) (q (q (q (w 0x217c60b822e805f 0x19f2045c22b03e2 0xeb61888bb504a6 0x1462045c08b005d) (w 0x22c140472797ea 0x217c11581f10406 0x2252045c1df005e 0x2c94397885d093a)) (q (w 0x3c37e86168503 0x183c0ce8c0a893b 0x181c3098b67093a 0x29a40d181df001e) (w 0x146c1c0885f0362 0x120608b822d0902 0x12761b9880f1961 0xa040ae84810a31))) (q (q (w 0x8b45348bf503be 0xbc42f808b0362 0x1cbc64f885c8503 0x1f3414081f10406) (w 0x217c08b808b0362 0x2172045c1df005e 0x2a741758c35133a 0x12741988347112a)) (q (w 0x1cbc0488c45045a 0xa0642f87130f2a 0x7c442e8bf51a21 0x1e5438987590502) (w 0xbc42f81df0116 0x8bc0f887608117 0x22c0d987c9148e 0x3092017c02f10be))))))) (q (q (q (q (w 0x5f4267831d020e 0xa063a589d08117 0x177c55083e710b9 0x17c43eb43e7835a) (w 0x105c663848186ee 0x18444398abf0c0a 0x185c37f800f0c1e 0x15743038b670c26)) (q (w 0x12760078619001e 0x24422f8c2bf06b9 0x4e41f3815d093a 0x8ac0d1808b0502) (w 0x24401787e7045a 0x1206439848087cf 0x1d0c24ec417198e 0x32e237ec6eb0cda))) (q (q (w 0x19b437e87518fc6 0x1aca37ecaa30e86 0x12343598751093a 0x2a8c37587430dfa) (w 0xf9c57d815d1a0e 0x6b43f380910502 0x8ac116808b0272 0xa0608b87cd005e)) (q (w 0x6b40af8afb18e5 0x259c115822d0e2e 0xbc08b87e70502 0xf9e68a88168503) (w 0x12763468a6d0c15 0x357463687330c31 0xf9c38b8d5f0272 0xa0408b802f044a)))) (w 0xdfb 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2028466291749516060052333485178886),(1,1026919682631073931),(3,9664806928),(4,12886425686),(5,778327),(6,10537255051),(7,516155),(9,4464634536725028732953),(11,36876591452328371157786674),(14,38690127764709004070862907),(23,1089977221286445103),(24,5030631864864080757281806458618013),(26,1139548710609158337),(35,1071983720075305129),(41,1139547611231699131),(48,12685058214),(49,102265118662742),(50,15638249671),(51,139104395681967),(53,9187564047075276095689),(54,1121528814205788361),(65,9187564022333110132913),(66,12953551029),(69,76171292622639555574964401),(71,95663820357678),(72,869265103337013295),(85,113812004118673),(86,139100704350294),(87,13020487818),(88,13020520586),(89,13020586122),(90,1859722),(91,14315123789751604543522),(92,13020504202),(93,13020536970),(94,13020602506),(101,107214464712872),(103,15906513073),(108,126455515512999),(109,16108011631),(112,13423141001),(119,1908873),(120,12483272827),(127,102266259734699),(128,95669055742090),(129,102266125508746),(130,4353949567035755921495),(140,85767678861345),(143,9224241334399343648935),(145,25922542368328163301147667972466556975),(148,76171477315263022818066606),(157,133054732320879),(158,355820107844632593),(161,9150670557827607167152),(182,9150666048179390709904),(183,1080969475564880016),(184,4612231016111888195632),(187,4427745561524495081490),(191,73148498426729669305155752),(192,2064507),(193,53332085841953),(194,16711983320),(199,272379150876856109217484234769),(204,9187505493130475708561),(210,47283362340893),(211,75264524628598619060584605),(213,4243165518152532975645),(223,16913416315),(224,549472143847866394),(225,8929061902373264679081),(226,1085495069049110694),(229,1090003616478535849),(231,623996742129907795523835510846),(239,16644980855),(240,39549198366138935933062314085122400354),(260,105558887899153),(265,132504104698025),(267,1139544311555596466),(269,4722659249834531618863),(275,1013427026764472460),(280,132505715466441),(285,16040878255),(300,13826064583),(301,8744238626131537256495),(302,71939572706206877792927938),(306,1008875043591921760),(307,136903225057464),(309,343045836832996328723886739821465596444766),(312,5111721869851849879584009670328366),(317,13826097355),(318,13691871370),(319,623989485401690742865248583712),(320,76171477090080288710311983),(321,1035941725493903498),(324,76473782579687914745856205),(334,481935193277063238),(338,9150454359204419666040),(349,4612194984015663063088),(350,8929151952371149709393),(352,508963937799643153),(353,133050168754264),(363,623997344747949569275357003930),(366,38689869460741929801596975),(370,9261355528618673389743),(372,623996742129448425062100811836),(374,9187505493132019597506),(376,1736915),(377,16242082003),(378,1982675),(386,846775696529506444),(387,563013731606028348),(398,133603280773290),(409,626472622208523625060424384684),(413,8818412964777934823578),(418,9187505493131415535773),(420,1121528813870096557),(421,9335079443521531822237),(425,517967289569181783),(426,4722803379867624931353),(427,4501537040870077489214),(428,517964540790104138),(429,481935743771074586),(430,463918595744325646),(432,9150512881256066572303),(433,139101174210609),(434,9261387053816065310918),(438,4169401060405654323217),(444,76472970819351584230146242),(447,75264044999737504878420162),(448,1982691),(449,35667554893689309155221583),(450,14832722075),(451,1080969473349263407),(459,15369617519),(460,463924642387058726),(462,74961886894908745120989246),(467,15503581323),(470,69517588577408213100191823),(476,41875712504025756317073772663863623774),(477,563012083009585200),(479,1135012665723953216),(480,9298244511517197738153),(485,12953395345),(486,3800466176732373311551),(487,1080992019110232232),(488,1117020816129196200),(489,1117016417411342493),(490,338961285274405783328362387993319444119746),(492,486447590205251631),(493,486447588594638895),(497,563012083009683516),(498,8855306451275415355536),(499,623996742166634682925601661102),(500,9298244511517264969931),(501,74962256289192564803190840),(505,9335178522163913654445),(506,9335174022963675136194),(507,131957301805228),(508,138554371711148),(528,1071983720075436198),(529,131955220668523),(531,9298280515572386455729),(532,72544035255679487308447806),(534,4888650044064862661540323073261762),(539,1121523865061171369),(549,594283158540450264216363139238),(551,36876591447815424607707186),(555,70428415436174596618125454),(567,1080977169931051089),(575,1121515068766748853),(576,1117023564572786895),(577,1117027414004367540),(578,1135041810500378803),(579,76171551124784806201032882),(587,37783396511001936975593504),(588,4612194978515822813201),(589,544999334170386520),(590,67706708663740283669430319),(603,9298280542510689689769),(604,1130537113307701449),(618,508960090113040416),(622,3948013104425213616154),(649,869298093853868078),(651,9187550532425552830630),(665,14351864145614343323654),(666,1071983169044562062),(667,1135041811104358579),(668,833228057832972320),(669,11745312907),(670,76171181365643983679062064),(671,8892344067255361183910),(672,15436169318),(673,16241475698),(674,136355885326525),(675,1121523315976560841),(676,8301953677456122576942),(677,1080987064529297504),(678,1121530462668038328),(679,1130538211745661084),(680,8929066390578051104865),(681,16107257968),(684,1876106),(688,9298276039463032807609),(701,1130520),(717,10470113308),(733,11678072878),(734,12483379258),(735,12886032448),(736,1884387),(737,13825556558),(739,16778797151),(740,1126034063570518233),(741,1130586),(742,15033516128),(743,136355079839911),(744,76171551124784803986423977),(745,16644128888),(746,1130602),(747,4612167936026263920666),(749,626470506477604812164561510594),(750,563003285842886688),(751,1135006073687965820),(754,9335174022963675128002),(760,4169428079254035374094),(796,1121528812259319953),(800,76473782579687914745594029),(828,1135039056150757441),(865,8264925050529462878257),(866,13825335343),(867,126457662546031),(868,1026942225639678146),(869,1071970524325290126),(870,131956831797359),(871,4722659247634904252433),(872,1094498417932353582),(873,1121530463808970936),(874,38690127764709004070862910),(875,38690127778219802952974398),(876,6161744005855139651682),(877,614090803816416130059610947782),(878,1026940026280878283),(879,589328375478400849638631948430),(880,8929021365024385925136),(881,9335178535360401998001),(882,4169401061505165950993),(883,105565599940671),(884,1523835),(885,16644882551),(886,1121528813870317752),(887,1835103),(888,134156727763131),(889,33249407921889691860066318),(890,102266258858047),(891,4464621029226963206169),(892,8523422688884410425519),(893,623996740063539188498229346391),(894,343045836589607410757880392521166350958639),(895,4612231016111619637304),(896,1139548161054187691),(897,127558852821167),(898,68311392898444387619962926),(899,9335178538109382574258),(900,132506252411087),(901,13892968602),(902,1130582),(903,138548062683182),(904,4722659249834732945440),(905,16174817449),(906,132506252411081),(907,16912957563),(908,1008911882130563130),(909,138553499058305),(910,123158188269658),(911,16912449631),(912,16912564348),(913,9298028310144627409052),(914,9335079445721628926146),(915,73146874852006115895132222),(916,1135041812513890484),(917,9335079445721964413122),(918,1139548159443738797),(919,1089970077414260850),(920,68915929924028158407221423),(922,16778911919),(923,4464575984433388576793),(924,8412728724089973891266),(925,8301989711202151415872),(926,1876063),(927,954875284611940490),(928,139105000005852),(929,138555109113975),(930,8781442908839042203787),(931,139101174358189),(932,132506655146153),(933,136354475204704),(934,13892796555),(935,13893066891),(937,9298028306845622304814),(938,1071970522580246698),(940,98967590600790),(941,136351925067834),(942,1139547611231617208),(943,16980492475),(945,137455262802098),(946,105562713473088),(947,78624410157102),(948,12550627418),(949,133603213525146),(950,1117025761380720704),(951,133053792837696),(952,1085473625686343855),(953,1139547611231699122),(954,136352327803005),(955,76473745654665222408388792),(956,136348099592257),(958,1035926881885814886),(959,475416127915354379815530004512),(960,1139547611231748312),(961,136352327802993),(962,5132063720829920483788770644697288),(963,68009899673635630839889984),(964,105564793724952),(965,138555109933185),(966,136355549806721),(967,136354475802753),(968,1121524411997741135),(969,132504104575133),(970,139104395731117),(971,127558852591791),(972,8781686120812851085450),(973,589328375773548755368344617158),(974,127005338452110),(975,136904298856649),(976,131956831969391),(977,1026919682631098536),(978,1089997560506671187),(979,1134992872366907451),(980,8486340029205837258813),(981,8929061886975671803965),(982,8781492448434473517195),(983,9297942725251046023214),(984,927847083804196911),(985,130857387450534),(986,67707188567316575732555840),(987,139103590383803),(988,1982587),(989,1071959527463968907),(990,8892402627796627202221),(991,74962293218737005958398120),(992,69517957543828079224799279),(993,626469599377254084140883894444),(994,16241320039),(995,47834259308607),(996,16711983288),(997,1085498366644265136),(998,16107552879),(999,1117015864567865390),(1000,123152752181295),(1001,123156980162656),(1002,138553498763357),(1003,136354543042760),(1004,8855301943827295961232),(1005,3948067152569081397327),(1006,4722911482202070384665),(1007,7084382987553988771984),(1009,4612194984014454849553),(1010,138554371571884),(1012,1126002723596443802),(1013,8892357563211104788625),(1014,1085498366039531569),(1016,38689795484596856615723040),(1018,8781487944834846146698),(1019,41377110001477604666076760561070604320),(1020,76473745650164369412497576),(1021,74959156776779787920597024),(1022,1085498367650832557),(1023,9261360026717252886697),(1024,76171218835662161023672476),(1025,1116994973847191595),(1026,4058576456583313965070),(1027,8892357580805304344770),(1028,76171477310755571611058270),(1029,133054732394574),(1030,4169450602749730758703),(1031,1117027414004408500),(1032,1139548160517701813),(1033,1071960626908471438),(1034,1071952929991499918),(1035,8966153550553823977646),(1037,1085497268072218825),(1039,131955220668463),(1041,1085491220020134095),(1042,13892706350),(1043,8596759265629327523896),(1044,1080959577744744497),(1045,38690090871215907775381529),(1046,1080943079768596527),(1047,71938059974096597565096074),(1048,75566571580014598082756672),(1049,8412728729037172129949),(1050,7084252354570109820987),(1051,8375691105908857102508),(1052,1026942225639629000),(1053,114363102478511),(1054,8855301946026721869968),(1055,614091106047893552814687387848),(1056,9039931536143424225474),(1057,7600923328665922953231),(1058,8892357587952331268290),(1059,76473745663680668939780273),(1060,1008911881324986431),(1061,9298280542513911234761),(1062,105564794339391),(1063,75264635363109006095352008),(1064,1121515066820534441),(1065,8744779075131332714570),(1066,1013423729169449105),(1067,113813011087535),(1068,1085491219147604166),(1070,837768498281513018),(1071,16980123829),(1072,1126034063570550996),(1073,12953493680),(1074,7674746346957356253324),(1075,7674746360701251584139),(1076,76171219038349435975999696),(1077,9298280542513307254996),(1078,10335953035),(1079,15101264077),(1080,1126033512673812693),(1081,16644841677),(1082,1687647),(1083,13892706399),(1084,8265069165717538734161),(1085,12953518253),(1086,36876591452328371157786706),(1087,15101296841),(1088,1139548160517677269),(1089,3579091739248066830368),(1090,1035903788315926627),(1091,101167016583337),(1092,13892796561),(1093,12483027002),(1094,131948912320601),(1095,11677720622),(1096,623994320662107730375135133728),(1097,1121530462131003561),(1098,98967590600794),(1099,76473561164692741804105885),(1100,14564311239),(1101,1071983717323743370),(1102,1126033512673747122),(1103,4501523517975896342554),(1104,136351924822074),(1105,136905573990569),(1106,131949650640955),(1107,133605831098555),(1108,123708816728209),(1109,616564265231515253681335664784),(1110,36876591438814822623879230),(1111,1121523863249158325),(1112,38689795484596856615796783),(1113,9298244511517264969932),(1114,9187564047074940551344),(1115,481939042305957930),(1116,123158188269654),(1117,1126034609567867050),(1118,1089973376754548902),(1119,16309403835),(1120,1139547609419415733),(1121,133051376918556),(1122,8597218680074145185934),(1123,1071971074416271499),(1125,38690090871215907842564121),(1126,38690127778218153685532734),(1127,134156727894203),(1128,9335178538109382705364),(1129,38690238458685343916318749),(1130,13892968586),(1131,1135039612752502985),(1132,76171477310755568859209784),(1133,38690238350587407987572768),(1134,13892821131),(1135,430846659723621842732498403360),(1136,126455716888743),(1138,76171477310752275358351477),(1139,38690238350587407785787421),(1140,71939498793112749145948328),(1141,4722884457306845331515),(1142,9187577559523492823249),(1143,38690238445171796456726590),(1144,9187573055923462873301),(1145,136905574113449),(1146,8486371567602402451558),(1147,128106058088617),(1148,5132068675008003042503825859084482),(1150,4501415417289309044765),(1151,124806650757288),(1152,1035929081311772840),(1153,4612122903329330561053),(1154,130307229155533),(1155,1126033510123397274),(1156,106114818842790),(1157,614070852481505236435786383392),(1158,9335178535360469106861),(1159,9187550532427432263849),(1160,76169189401042688831897662),(1161,1089998115900424361),(1162,1139547611231699128),(1163,7674746360701922713739),(1164,71939646596776409689555138),(1165,1121530463808970968),(1166,1139547611231781084),(1167,9298240000218438680622),(1168,4612122917624928018464),(1169,1126034063570518228),(1170,1080992019110232231),(1171,623997044361407791257462669479),(1172,1126036812349456565),(1173,6862765321050825408574),(1174,4612231017211802509404),(1175,38688024583653881836445721),(1176,3948071662766516789327),(1177,990908476791406732),(1178,3468402267055859392541),(1179,1026923531391565992),(1180,36574175444404033942659089),(1181,8781523974182225133723),(1182,1139544312227045589),(1183,869297544769175725),(1184,1094501715594903721),(1185,15101239504),(1186,626471413319579506172942155970),(1187,1121528814205984976),(1188,71939609680760918351593615),(1189,136905573990593),(1190,8892357587952868163778),(1191,76170812714512378306953248),(1192,130857454854339),(1193,16980533486),(1194,594267438630510599111091011678),(1195,626473226450018476239028289730),(1196,1026919683100868776),(1197,16779190479),(1198,137455262384266),(1199,481918149437243418),(1200,436899197137412125),(1201,4612122903329330561056),(1202,36876185524866912287866959),(1203,76171477315289411097051304),(1204,9224214307853307166858),(1205,1035929081311797422),(1206,9335174027911947329752),(1207,8375384821547146109007),(1208,120956816359563),(1209,4722897966455654572094),(1210,76171219038341188296474825),(1211,76473450448213247899869378),(1212,16779190503),(1213,8892402627796627038377),(1214,1071971074416672966),(1215,74962293209725405033259178),(1216,16779108559),(1217,626472622208528139655235109037),(1218,74962293209725405033259175),(1219,9335147007962980720844),(1220,1094498966815809690),(1221,71939498793112199188775054),(1222,8412589094906856013991),(1223,1089956879381831773),(1224,990895282651758619),(1225,95669055742095),(1226,38688024583653881299574809),(1227,71939498851661743459262606),(1228,810743601982406702),(1229,76171514199764864455123152),(1230,3468402267056396263453),(1231,1085466478122246230),(1232,292188609947429304022713688143),(1233,8781686121363144245387),(1234,71939572706206877860036747),(1235,71939572706206877927170248),(1236,71939572706206877927145666),(1237,6604483882421530288210),(1238,75264524637588223847415976),(1239,9335079445721628868802),(1240,38690090857708407898202174),(1241,9039454100151123853394),(1243,4612231017211802476632),(1244,36876480744838482845556810),(1245,38689869474259875979255870),(1246,76472970648190606449524875),(1247,38690238463189494776291388),(1248,15637946537),(1249,132504104689837),(1250,1080981022584717456),(1251,136904298954965),(1252,436899747295911968),(1253,4243174525901812154442),(1254,783679667449479193),(1255,436899197540114461),(1257,9224223320000834125978),(1258,302092130261716851470801526863),(1259,8781686126311013736650),(1260,1085497266528452713),(1261,132504104698001),(1262,139104530342119),(1263,1085498367919333575),(1264,1139547609419653304),(1265,1040438178899951791),(1266,869297544769167533),(1267,8781717646560535863494),(1268,1126033512673779925),(1269,9334894772295564476554),(1270,1139516821147566234),(1271,119304729878615),(1272,481918149437308975),(1273,133603213639846),(1274,33249408066022474269712398),(1275,74962256181106176900915247),(1276,1121529364297031849),(1277,4612194978517702271008),(1278,136902151209136),(1279,75264524673627466696597649),(1280,1085463728873414798),(1281,71939646596776410427801794),(1282,76171514204269013838307544),(1283,623997044361412295409798979800),(1284,139104932921525),(1285,1139547609687875765),(1286,136905573990581),(1287,134706416558269),(1288,136904768684201),(1289,136904701575337),(1290,4611978784841914384401),(1291,7084346957107501006992),(1292,1013427025824710702),(1293,4612122903329330552849),(1294,8892402596458196713614),(1295,1777875),(1296,4243215057748501389391),(1297,136905506881717),(1298,1085495067303846033),(1299,123153557487675),(1300,1135039612752437449),(1301,131956831346800),(1302,9335178535360200933549),(1303,35667554925223303713710150),(1304,9335174029561080512725),(1305,9039931532844889342146),(1306,1121528814004191399),(1307,9335178535359059763379),(1308,36876480731324933842026546),(1309,4612194984015327404061),(1310,76473708765686720051503284),(1311,623997044324460250020454170818),(1312,8781587041621250498699),(1313,1103505066894467201),(1314,1139540462862303419),(1315,16711688380),(1316,139101174407344),(1317,13624262795),(1318,130855776862347),(1319,8781695141208057569449),(1320,130305081344173),(1321,12550643854),(1322,114363102445743),(1323,15436816583),(1324,76171514087164425658630323),(1325,123709823770769),(1328,106115221594269),(1329,75564800543957036742049947),(1330,1040428282691272873),(1331,8892402629995650326701),(1332,626472622208523625060424384689),(1333,4612167953619255418909),(1334,4722897966455855734831),(1335,75264524673636264870224048),(1336,1008904731211292768),(1337,6161707950666083065870),(1338,36876296263881447094837295),(1339,9335169526511208620205),(1340,9298249016208954138736),(1341,9298023808193931911324),(1342,1126002722589696154),(1343,35667554925223303646330918),(1344,8781487944834846253198),(1345,4612194960923368357905),(1346,136355549028417),(1347,1071963375687286922),(1348,13893132463),(1349,9187577559522083479729),(1350,67707557569739948162424879),(1351,15436636262),(1352,599235523086565989850484686992),(1353,15369437304),(1354,130857253339248),(1355,596750272947444991838423187624),(1356,33248374904215516744040465),(1357,1139547610426065065),(1358,810742502202245148),(1359,16242229367),(1360,1080962878159519856),(1361,136349106495504),(1362,106664977285258),(1363,9187564047074940698790),(1364,138545579434077),(1365,1085493967926673583),(1366,68917073748281311054282909),(1367,5276264235128024588326),(1368,1139544861982818491),(1369,9187573055923462537397),(1370,626467483757213892971438072002),(1371,9187505490382569357407),(1372,137455262802146),(1373,619041957887140688030858600621),(1374,16242155731),(1376,4612194984015260295197),(1377,864793944537784384),(1378,864790096045736000),(1379,1085464278964977830),(1380,1116978477884440669),(1381,9298244511517264707756),(1382,864749957629435968),(1383,302092130261712345671345496106),(1384,105564861489216),(1385,4612194984015260254237),(1386,1085474174569652390),(1387,105565666893888),(1388,38689205319407381053177873),(1389,105560834465856),(1390,1071983720075477158),(1391,1035933472713662528),(1392,1071958978312134825),(1393,34760196392146287500435482),(1394,1810643),(1395,4612194984015663161404),(1396,75566645218362758362513550),(1397,8486335537155981230144),(1398,833262149740863630),(1399,138553566240924),(1400,123155704971322),(1401,126454307151900),(1402,9003105614084372316335),(1403,75566276283478535056892058),(1404,596759038582136557562832109744),(1405,1116991675178483831),(1406,74962256289213460691484718),(1407,72846562277375322143342768),(1408,7121280983148923166778),(1409,7084387492802749333567),(1410,1008908581582118970),(1411,8412728726838685819080),(1412,1121529913448792245),(1413,11745222672),(1414,7084360467906450227263),(1415,2914864813214439653390),(1417,9298248963432396005392),(1418,544999332492337208),(1420,4612194984014454841361),(1421,16175194339),(1422,9298172444576304496796),(1423,1135030815652741276),(1424,1126006572088516762),(1425,1139547611231781052),(1426,1116991675178483832),(1427,12953542837),(1428,932353986262057098),(1429,9335151511560124850348),(1430,9335178535360401997996),(1431,12550520971),(1432,7195099482442733838508),(1433,138553297805468),(1435,136902151110825),(1436,9261310487122358526118),(1437,8412728724089973784721),(1438,864754356280025152),(1439,9187577558973266985127),(1440,4722875446807511826479),(1441,71937949248595609076981926),(1442,9335174030110903369933),(1443,1139516821147680944),(1444,9187564045973885362352),(1445,1121528814205984944),(1446,74962293209714411527602344),(1447,1139547610761617589),(1448,72846193360509896266252482),(1450,9335174027362191507637),(1451,8892357580805304238225),(1452,4612194984015730008111),(1453,4243246590093725286470),(1454,9335178535359059763357),(1455,1085495067505451184),(1456,842272647530389658),(1457,75868581678501767857897666),(1458,136902151127206),(1459,1116994968142667834),(1460,1117024664621293736),(1461,136904768684225),(1462,136348703596631),(1463,13020627082),(1464,139104932995265),(1465,1026921882191233192),(1466,102264246067216),(1467,136354474958935),(1468,16644833369),(1469,12953444521),(1470,3800421136337515962385),(1471,113256207949902),(1472,134702523916454),(1473,1126034063570518211),(1474,123152416579671),(1475,1089994262777110615),(1476,1139516820946280621),(1477,1071953480082833547),(1478,76473561182720885484126380),(1479,1071984816164249742),(1480,131957301805227),(1481,1071970524257697930),(1482,508942495779250208),(1483,123155033882652),(1485,837755300987248698),(1486,292188609947429303471884066854),(1487,869296444787777656),(1488,873801144060993707),(1489,9224245838549129486490),(1490,16779108527),(1491,4624946526731039330177480918401192),(1494,1026919682966642856),(1495,15034163405),(1496,14161338506),(1497,562985691509030944),(1498,63228026224727),(1499,517963990832963654),(1501,1139544861982556347),(1502,4501419935184466886730),(1503,4058765635258407272490),(1504,16779190447),(1505,4353827965996922167366),(1508,4722803382617142657056),(1510,113811802939530),(1512,5111781311226268844891118148878504),(1513,8781514966982970359872),(1514,4612194984014454988817),(1516,837768498281513083),(1517,626469599377254078643258622120),(1518,5111677294942458833018332706963488),(1519,8781717634463827353766),(1520,589328374592849030665542664360),(1521,544998782938046489),(1522,75264635309063060177043649),(1523,9187577558970179903655),(1524,842272647530389643),(1525,75566866831528410274480295),(1526,8596714223584733315110),(1527,463919145969901631),(1530,16241868923),(1531,8781686120810972037259),(1532,1135044561695826115),(1533,127005942497455),(1534,132507124932784),(1535,1026919682631073959),(1536,16711688368),(1537,9298194954321929101383),(1538,1071983720075477161),(1539,7084252339176946802713),(1540,8781523974182225010827),(1541,74962256325246109491724454),(1542,8781523974182225141926),(1543,11745337483),(1544,114358941212808),(1545,4464634545523806363673),(1549,9298280542513306992820),(1550,136904432885932),(1552,98967590600728),(1553,98967590600810),(1554,76171551102239317522006188),(1555,927840490828922958),(1556,549472143847800858),(1557,15435948079),(1558,102266259095598),(1559,4243233079294843084879),(1560,481917598943272974),(1561,810742502202146832),(1562,76471679380617293550944424),(1563,1139547611231748280),(1565,136905372475561),(1566,75566829870479118196637864),(1567,5132066196709962170068373419524290),(1568,72846562092705195218010280),(1569,12483256435),(1570,1008905284121591904),(1571,36876702141797263219605566),(1572,1071983720075239593),(1574,8781523980230143115439),(1575,113262180917326),(1576,85771571437601),(1579,3468402267055859392538),(1580,9335169500120178032760),(1581,409860555399315482),(1582,4612122903329330561041),(1583,1126006572088516765),(1584,9335178535360402038965),(1585,11745312913),(1587,10537279627),(1588,4722659249834733010976),(1589,1085466478122491990),(1590,4722915986902753198139),(1591,16644006008),(1592,123709555335313),(1594,36876296268389996135407695),(1595,11745222742),(1596,9298276008122253238319),(1597,1126033512673730738),(1598,137455262777522),(1599,15436013674),(1600,616567590700032066023480500418),(1601,869298643206905942),(1602,1121529912375124149),(1604,4612194984015260246045),(1605,8412728726289198366865),(1606,72846562119726792982233254),(1607,138554572284001),(1608,1085473625216540847),(1609,1080966172666880043),(1611,554659402592785821868665602096),(1612,74962329616766514150228030),(1613,126451421405270),(1614,4169256928722756698144),(1616,1080963428250927248),(1618,1139547611231649980),(1619,9187564041576979857602),(1622,564568668108927922370963021969),(1623,126451824091242),(1624,9335151503315935133873),(1625,1085469777194246313),(1626,138554706968699),(1627,4612194960923368480800),(1628,136353267245134),(1630,106115422855313),(1631,37783101309053013278023727),(1633,1080969471202172961),(1634,12483256344),(1636,1090001967278514342),(1637,1090003616545956006),(1638,9224466536920633409704),(1639,626472924550663518751311913154),(1641,139104932790453),(1642,132506252443793),(1643,9150688575524651630772),(1645,869292046472314966),(1646,8892402627797768069296),(1648,1089998668676251814),(1649,32342234076958386618327066),(1650,79171347464225),(1652,139101174341777),(1653,138546787393625),(1654,1099011914909556914),(1658,106664977211547),(1659,15436013658),(1660,138553901154423),(1661,1035883995898519639),(1662,16643973210),(1663,136349911801884),(1665,5111781311526360184714160065200190),(1667,136355548946544),(1669,1089975026156241062),(1670,6789212565475876470904),(1673,626472924476817994559859818664),(1675,4612194984015662800913),(1679,9261351020068693541037),(1680,68915892990001016466546833),(1681,1117019163908300858),(1682,136355684073591),(1684,1126006022265544878),(1685,138554707394746),(1686,599232496971667882780742369342),(1687,1135009369000632363),(1689,614091407983714103151324545086),(1690,1089997567486255182),(1692,76473745663680668939780263),(1693,1139547611231731896),(1697,8560329705974532784294),(1699,8855504605810728960144),(1701,136905640911029),(1703,623994926674683664665053741118),(1706,623997044361407791257596919988),(1713,1089933788496764957)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577738 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31b430c83e30c21 0x26040b6887f0662 0xf2c38b86fd0ffe 0xf9c06e8909093a) (w 0x77408b802f044a 0x1aba37ec0910502 0x1bf4399c61314da 0xbc140822507ce)) (q (w 0x2e6c1f146fd822e 0x18440fe87518c32 0xf9c08681dd10ba 0x45c0178281044a) (w 0xf9c37e871718da 0xbc1408117044a 0x8941f3871712aa 0x1bf608b802f0502))) (q (q (w 0x1ffc3abc98113ed 0x1bac1e580dd1212 0x2bec0fe8c788ec3 0x43437e87610ef7) (w 0xbc140822507ce 0x7b461243e7822e 0x1d4237ec17d099e 0x1844309875183ba)) (q (w 0x218c0d8885d0402 0xa041f3822f0dfa 0x1bf438b8c6d005e 0xbc14083e7045e) (w 0x2bec1008c788ec3 0x1bf40d888630ec2 0xbc14083e7045e 0x18121f3c1170f9a)))) (q (q (q (w 0x1f5c15a82cd031e 0x5ec48088d70c12 0x4340b4885d0aba 0x2443058281045e) (w 0xf9c38989670c22 0xdca0c7c117005e 0x170428d89e910e2 0x209c3fe47618f7e)) (q (w 0x50c42287610822 0x89442e8b67022a 0x180c0c781a3035a 0x1d6c30586170c1a) (w 0x259c14080910c0e 0x45c01783e70e26 0x1dec00789108287 0x259c140822f021a))) (q (q (w 0x45c01783e70e26 0x2bc56e418f8286 0x1642112c0cb0006 0x24423b0c66d0636) (w 0xf9c08b871312ce 0x50e0a1800f005e 0x50c57d879318f1 0x1c4c4b3818f035a)) (q (w 0x50e08b802f07ce 0x4342e780611845 0x250c57f88690f36 0x235c38482cd06ea) (w 0x30ac36286450d32 0x50c1fd84090fa2 0x24414083e70e26 0x63e3a5849c8287))))) (q (q (q (q (w 0x93c43f85451245 0xa06392887313d2 0xa021f3c4cb0c06 0x10741f38a6d0c8a) (w 0x7c426581170b82 0x18444fa86088503 0xafc2ae8605007a 0xf2c1fd855d0c0a)) (q (w 0x63c14089810e66 0x6c4115809103e2 0x50c26589530186 0x48c33f418f805e) (w 0x8140c78a6d0dd2 0x8bc06e890902ea 0x6c411581dd03e2 0x1d5c37541238286))) (q (q (w 0xf2c11581f10246 0xbc0a184cb0362 0x8b40838c348247 0x63e42f81f1063a) (w 0x181c30b87dd0afd 0x8b437184690346 0xbc2658123031e 0x24aa140c1430456)) (q (w 0x254c091818f07f6 0xa040078143005e 0x26040ae89f68503 0x8b414086eb15f6) (w 0x48c0c7885f0996 0x308a140c02f0286 0x80c42e8afb14da 0x217c091818f0502)))) (q (q (q (w 0x19f2091c02f0286 0x2ae2140c5af00ea 0x2c6c61e83e78996 0x217c09187950e26) (w 0xbc0a184cb12a6 0x2c4c1b68a78805f 0x4c6104123962a 0x2244091401391ca)) (q (w 0x1a3c4db868a8247 0x302a0a1c6950d22 0x253a1b6c0d70832 0xc5c305449d87fe) (w 0x326c33747338c0e 0x32d4696827f062e 0x182c46985aa84ff 0x9fc34a86910cee))) (q (q (w 0x1a9c205865a84ff 0x7435547578d8e 0x2ed200ec6170d72 0x11ac609477b862e) (w 0x17fc2f585f50afa 0x11ae2fd85f90bfa 0x186430981710c1d 0x26da0b8cc6d0c22)) (q (w 0x1854309860f16ce 0x1f7600786070c32 0x182c2ae84990b3d 0x126600786190c26) (w 0x32d430b800f1931 0x1f8635c86ab07fe 0x23942ef89bf1541 0x7740f581ed1846)))))) (q (q (q (q (q (w 0x7b44cc47e7837e 0x278a3f7cc2d03d6 0x1fce06b84190f66 0x1ffe00788d90c15) (w 0x206635884050d51 0x207635a84050d59 0x9c62fd8271011d 0x194a410cbd10f7d)) (q (w 0x2082413c68b0816 0x311242dc7bf022a 0x2e7c06d8d030026 0x54411581a3035a) (w 0x22460a887e70296 0x2c9406d80131a05 0x7b40d181b1188a 0x2244431822d045e))) (q (q (w 0x27046054013923e 0x1ecc28e83811672 0x4c448c0d70832 0x2a82009c02f123e) (w 0x6b457583b907fe 0xee60a581510432 0x12640a18c5104fd 0x50e5bc81570fc2)) (q (w 0xe2447f86f90109 0x9fe0a5815106da 0x77c21441438286 0x4c224cc7ff196a) (w 0x42424c80d70832 0x8b4117820f0346 0x23d20a1c14310c6 0x2a8459288e50936)))) (q (q (q (w 0x2de41dc822b03fa 0x9fc0a581510286 0xffc34b88e88933 0x2a841b6849b87f6) (w 0x8040d8883704d6 0x1264431822d045e 0xbc48f80130286 0x50e017846a8027)) (q (w 0x2a843ac831b0dfd 0x2e7c57587531842 0x86411581a3035a 0x5443f3814b02a2) (w 0x24b20a1c02f0286 0x17fc2a4887f0662 0x17dc2fd85f90bfa 0xbc43981431122))) (q (q (w 0x6c43f340138026 0x4e009822d045e 0x32d40ef80db02e1 0xbc616813904fe) (w 0x1bec33941438026 0x50e00981430d7a 0x2a8459288e51825 0x7f464188f51842)) (q (w 0x5441dc822b0286 0x4c616827f0296 0x13c4094143805e 0x77c28c83fb0eae) (w 0x5c610787dd196a 0x6c4135849b1541 0x8040b8801c84d7 0x30b465a81df04d6))))) (q (q (q (q (w 0x8b4431802f0026 0xdb20b8c143045e 0x8bc0d881710702 0xbc0098c2d0286) (w 0x50e3f785128027 0x56420a88631881 0x25fa0a1c7130286 0x8b461681150212)) (q (w 0x50c063815f1386 0x8b2009c02f0026 0x4a2045c22b0116 0x27ca045c08b0dfa) (w 0x8ec2b08487023e 0x22fc0be84cf0116 0x18443a8822a8117 0x47c0a88b00823f))) (q (q (w 0x185c37f81a3045e 0x183c45086130c32 0x4c0458c2d001e 0x42442e411f805e) (w 0x218c11681310362 0x9fc06b841913c6 0x30b40078603023e 0x47e01780130116)) (q (w 0x22c094c7170739 0x20ba08fc11f0026 0x35c20c822d1716 0x36c08f417184fe) (w 0xbc0458c2d02e2 0x1744480408b8026 0x5f42678561082a 0x216a08fc5c1117e)))) (q (q (q (w 0x10540ac87711002 0x23a452887be84d7 0x2ff413581ad0362 0x3232135c41502b2) (w 0x1054565882101c6 0x38c3c9826a81c7 0x101430740e382b2 0x10142d8426b8c22)) (q (w 0x101433f427f8b5e 0x38c61643b98cfa 0x4c045802f023e 0x2b1c3d98c0c81c7) (w 0x22fc616815901ae 0x22c01780e30822 0x122c63640138026 0x38e09082ae8117))) (q (q (w 0x15fc30589390ab9 0x70e06081c2823f 0x806100814b0451 0x2faa235c1b11225) (w 0x325c34644998a36 0x6c40a889e28937 0x15263e0808e8a27 0x1df22e8c1ad14c1)) (q (w 0x195a045cb250116 0x6c40e146fb880e 0x68c415857c8dfb 0x34a41998a69127e) (w 0x17e41db81f1099a 0x4c01785eb0bfa 0x15f6692802f0bea 0x1bfe1168b2714d1))))))) (q (q (q (q (q (q (w 0x9408080bf031d 0x15f40be831d03ae 0x15f600984cd03e2 0x13343208d291869) (w 0x84c0c781f10426 0x15f600981f10afa 0x1bfe00981f10dfd 0x56420a8a7717c1)) (q (w 0x242461a42138426 0x170410b812d01ee 0x1bfc45f817d063a 0x7c43db857d0426) (w 0xbc61642138026 0x4c210bc213005f 0xc5c622457d9686 0x1a4237fc759164a))) (q (q (w 0x185a3a8c60b0986 0x289c30547338e66 0x21745ec808a8ea7 0x22e42f874716f6) (w 0x22a3dbc07506b5 0x4c10b80db0426 0x1d1c5bd8aa08117 0x29dc5fe87c28fbb)) (q (w 0x22c10b8159082a 0x63a045c0130426 0x8b41158a690362 0xbc0c7c85f03e2) (w 0x1bf41b642138026 0x10644a9875f0702 0x84e009808b0426 0x4c208875f005d)))) (q (q (q (w 0x23a2017c08b0426 0xbc0ac8a490f2a 0x254c01a81cb0716 0x22c109841112f2) (w 0x47c309402f8026 0x26dc30a40358c2e 0x22e30c86130c1e 0x2e5208fc0d11715)) (q (w 0x154c2bd81cb8352 0x6a42bd42138b7e 0x1b942af42178b7e 0x2bf23e1c2150c56) (w 0xd7c3e185e30352 0x239c2d047c38f12 0x1ebc13847e18c62 0x1f0c63387e1042a))) (q (q (w 0xfc2af427186be 0x9c405280a7012a 0x9c6426878900fa 0x1ebe31889b70c59) (w 0x2de413886cd039d 0x157a138c02f06be 0x1ebc31540a5814a 0x1b9c6a747af8c4e)) (q (w 0x1bac01782710d9a 0x1f860fb81d284e3 0x85c3f3c049165d 0xd7c5bc802f0246) (w 0x1e42a8412384e2 0x10c28680950aa3 0x2c2a091c2710246 0x15ea3ffcad10152))))) (q (q (q (q (w 0x1f456b8801814e 0x73a3ffc7ff012a 0xbc3ff812301b6 0x319c404412384e2) (w 0x186401a88e70b3e 0xd7c5bc800f0a2a 0x79418340358246 0x127435d8a790d02)) (q (w 0xd404587af1a66 0x32d4017835f16f2 0x29c2bf40358246 0xffc2c7408b8c02) (w 0x3c3d780a71a66 0x32d401a8cc30116 0xd7c5bc802f0246 0x17044c48210806b))) (q (q (w 0x319c3b581d701f6 0x21340be84cf00fa 0xd7c5bc802f0f86 0x4b445d4123806a) (w 0x2bd42b0848713e6 0x133c5fc817d0476 0x17044c48486825b 0x1f40e7c17d099e)) (q (w 0x48c047821304e3 0xd401788bf025a 0x15fc0d486f68247 0x3c30086130c1e) (w 0x1c5c214412d805e 0x48e3758123025a 0x4b62bd80a70b7d 0x36c094421384e2)))) (q (q (q (w 0xd4109808b001e 0x189a01ac02f0246 0x319c2a9408b919a 0x18841a9861e8247) (w 0x84e01781298c5a 0xbc10983170c3d 0x144446587888427 0x8542fa83b7005e)) (q (w 0x84c10a87cf0426 0x170463e421386be 0x84c183c17d04e3 0x26f2109c035099a) (w 0x10a626681d903f2 0x15ec10b86f70a81 0xd7c5bc42178fce 0xbc10b8212890f))) (q (q (w 0x15fc0d483ea8427 0x3c1098601001e 0x1f9c2a94213805e 0x184c10a85f9042f) (w 0x3c10983eb8c56 0xc1c0944213805e 0x4a62c0831f099a 0xc7e21480fb1379)) (q (w 0x4a601a802f0251 0x2e5437281a90aa9 0x16541a985888853 0x1334183449d8b0e) (w 0x2e540d4849c8ac3 0x84c04780350ac2 0x72c2c7449d8252 0x1276243849c8b1f)))))) (q (q (q (q (q (w 0x15e42c181fb18bd 0x133424e80a1014e 0x31f2094c129006a 0x1e42cd449d82fa) (w 0x2f8c34046f780fa 0x164c33785610d6e 0x154a01ac129006a 0x131c314412980fa)) (q (w 0x1ebe30088cd098f 0x23323e1c6cd0c4e 0x1ffe5ca81a9198a 0x202633e89cf0b5d) (w 0x1f0c2148c670ffe 0x1b341af802f16f2 0x10a601a8213011e 0x163c3ffc7ff011d))) (q (q (w 0x21b42aa458f811e 0x1f0c415c0a9014e 0x2960528580905f 0x20bc214483790da) (w 0x10a601a8213005e 0xbc313802f0f5d 0x1ebe01a86cd0426 0x20be2de84c90b95)) (q (w 0x2242dcb0506cd 0x1ffc2a04891862e 0x1ebc21480350d9a 0x10a43d788010426) (w 0x168404d85808853 0x163c3e147af80ee 0xd410986cd005e 0x1ffe46685408b1f)))) (q (q (q (w 0x284400c0770af1 0x1f0c2c788bb814e 0x10a40178213006a 0x232436b85409193) (w 0x200441746d78426 0x163c05080a70dae 0x84c01784290f86 0x22944664429806a)) (q (w 0xd430982130d9a 0xd629d84290d4e 0x22c28c848b1011 0x1f403b8891005e) (w 0x22e01a8213005e 0x36c045807d0dd1 0x84c3ff4035806a 0x150a045c0db006a))) (q (q (w 0x12d42e584c1093a 0x1802109c82f016a 0x84c0454429898e 0x22ec3d74035806a) (w 0x85436a408b825a 0xbc31786b90bfa 0x1f9c01a86ab0dd6 0xd400e80350ba6)) (q (w 0x15840e7401d8dd6 0x7401a8c6e839f 0xd603e85d2803b 0x187c18b8bb50c3d) (w 0x311a109c62d0c42 0x1bac48582150ff6 0x9fc10a89b0898f 0x158619b859d0b6a))))) (q (q (q (q (w 0x198c341821505b9 0x131c2b085ed0cfe 0x17a2263c53b039e 0xd7c10a87cf11be) (w 0x84c46e84c68ac3 0x15222c7c02f039e 0x10ea2a4c6eb0ac2 0x92c1c5838d05c2)) (q (w 0x20540a78003048e 0x3f402487bb17d2 0x319c2c78549082a 0xbc0e78213098e) (w 0x1972109c35f003a 0xa452044c784a6 0x15860208a008a93 0xb0e10984870585))) (q (q (w 0x121e28c88db1039 0x163e2a084050ba9 0x4240808415117d 0x133c0be81d703b6) (w 0x84e109801d0586 0x412161c8cd0cf9 0x3c30a80090e66 0x416692835f005e)) (q (w 0x2ed418884c70d51 0x14643bd8818898f 0x84c69281050012 0x1b9c1ce4105805e) (w 0xe766168c2b005e 0x125a36bc785049d 0xe7224bc33503ca 0x1ccc4e4439d8426)))) (q (q (q (w 0x186419a851906be 0x1cce20a895304d6 0x240078317090d 0x10544a9802f0e66) (w 0x189c24b86ac890f 0x254c2438d230916 0x74017839d082a 0x47a082c1050426)) (q (w 0x3c2de411f82aa 0x92c143883e873b 0x121e4be82ab0486 0x125e12482c70dad) (w 0xb0a399c5dd0e41 0xb0e1dc8609001e 0x10540aa80d10261 0x84c08282c28ef7))) (q (q (w 0x1ee40e786e8820b 0x21f43144105820a 0x2cc4f542138c4e 0x1ebe3e08c2c8f0b) (w 0x18723ddc18b146d 0x1bec35247c195be 0x1ee42a881048df7 0xd7c007885a8aa3)) (q (w 0x34942a88bf50a32 0xee44e7827e8f87 0x1dfe017877f0f86 0x1dc2de858f18d9) (w 0x2fd469281050efe 0x102c32c477f8aa2 0x1dfa37dc6fb080a 0x15462a8802f1122)))))))) (q (q (q (q (q (q (q (w 0x1dfe013801f0a69 0x5f42678c7b114d 0x1f3e2e085510f87 0x1ebe37386e90f5d) (w 0x942b0877f17b9 0x10544a984150e66 0xb0c00483170f5e 0x41400e802f0dd6)) (q (w 0x4163e786e90aa2 0xb0e05480a70aa9 0x4b6096882b106d 0xbc0458105005e) (w 0x31bc699408b820a 0x1034017862f042a 0x41604586ab0bfa 0x200c32f8361161d))) (q (q (w 0x258c36089530826 0x4fc08281cf0c2e 0x854096801d0aea 0xbc045862f0bfa) (w 0x41604585d310da 0x1af44a985dd0d81 0x10543398b7906a6 0x4b400e835f020a)) (q (w 0x4160458685005e 0x2012096c413090d 0x1dfc04a41cf806e 0x265c3a2800286a7) (w 0x8cc11a82aa881b 0x2e40dd8b6e8aa3 0x146c1a941bb817a 0x171c59780088ac3)))) (q (q (q (w 0x12c2b0800b0096 0x158643a800b0e1a 0x171e1c5838d0875 0x6ec11e82330db5) (w 0x12023a2c0b50ab2 0x1ebe3778561082e 0xc8c41c8877055d 0x105c1bb83750f5e)) (q (w 0x1ebe37785610e7a 0x1f3e14884e51165 0x244a3d7c7af10e9 0x67466447fb808e) (w 0x242358a9116d2 0x254012807d0f3a 0x2adc16784170096 0x1bbc16685610c6e))) (q (q (w 0x2c39e88750f5e 0xba23ffc00b0e1a 0x222c00481e71296 0x140c025809500fa) (w 0xc0c1b783310a16 0xd042d3872b0e3e 0xb2431b824f0ffe 0x1ebc43a82c50e7a)) (q (w 0x2c386800b0dde 0x320c2e8803085d3 0x169c4b883d316de 0xc040b8888f14d6) (w 0x1c7c39c8373156e 0x1cf4331866d1116 0x132c43a82cd0012 0x1ebc377851b099e))))) (q (q (q (q (w 0x1584005863705d2 0x15844c088748063 0x29ac0b8888e8603 0xd0418185a71296) (w 0x19b4445871f0e72 0xb34004873d0cc6 0x132c018836f10ea 0x2c31b8301099e)) (q (w 0x1bbc2b087af05d2 0xc601e8c308017 0x155a04ec09d0aa9 0x174a0b8c0990146) (w 0x2742bc42e98096 0x15c40518592813b 0x2bc05c8c0a8603 0xd061de8a028173))) (q (q (w 0x18443098a3b0c31 0xc0c23143d38b3e 0x191c127430385f2 0x3d461445038d36) (w 0x2760b8809c8a17 0x5c62bf80990b3d 0x1aea28cc00b0a31 0x9ea2aac5270a3e)) (q (w 0x1004357427b850a 0x2b0430945618846 0x182430886190b3e 0x1c7e07a8b0e8ddf) (w 0x18843148c890c61 0x1ae239ec62b0b42 0x25923d7c51f0a42 0x2a42b147ff8016)))) (q (q (q (w 0x16a2401c6530c3a 0x24d2404c5890132 0x29c2c8481d8016 0x2c1b3482b8c52) (w 0x20de38a883286cf 0x2b6241fca150add 0x11d448d485b8016 0x162c051856890eb)) (q (w 0x1e2c01742c38586 0x101c31448778016 0x2c636488b8c3a 0x18742058626911f) (w 0x22961e48a109123 0x108e21185610cb1 0x1aba16dc2db06ed 0x213a2b0c00b19c6))) (q (q (w 0x1494315484f830a 0x214459b48b38a42 0x2c01748518372 0x15562aa86c09177) (w 0x2c32f851f005d 0x996132868e805f 0xcaa464c0f512bd 0x14ac32f432b8016)) (q (w 0x14ac31048cb8c3a 0x2a1431548cd8d0a 0x1edc2d547838f06 0x234e34686770ca6) (w 0x236629685310c55 0x29616180a50c45 0x236e32f85270cb5 0x237e35985270d5d)))))) (q (q (q (q (q (w 0x238e34285270d01 0x239662285291649 0x18c22b0c0750ac1 0x1b063ba86c10a56) (w 0x157a1e9c3d30c01 0x8543f847758fc6 0x2d3447b84428fe3 0x15563d7855491eb)) (q (w 0x157c13b803d0545 0x1ebe005861d0c52 0x23de34385250c41 0x15ea194c00b0651) (w 0x34c28b48fb98ce 0x50415d45178832 0xda600583688577 0x19e645986790c61))) (q (q (w 0xd32459c0fd0161 0x1a521a6c24b049a 0x2d022a5cc8f0a96 0x13142c44909856a) (w 0x394423490b8b22 0x24ae47f8d129223 0x24b600584c512c9 0x241e48380250639)) (q (w 0xdaa186c00b0619 0x2c196436b8016 0xc460058310865b 0xc3a189c00b0625) (w 0x2c197430f8016 0xa7e005829e865f 0xa8a150c00b0541 0x2c44142a38016)))) (q (q (q (w 0x1b9600586e49107 0x1fda49ac00b1395 0x2c47547f78016 0x23e005808e91d7) (w 0x26ea49cc00b1339 0x2c616493f8016 0x25560058c56929f 0x29b2477c00b11dd)) (q (w 0x2c16e495f8016 0x22b600588ac85bb 0x1b52048c00b0121 0x2c39346d58016) (w 0xeb600583ac8e4f 0x50a473c00b11cd 0x2c3f741438016 0x4e00580128fdf))) (q (q (w 0x131a045c00b0115 0x2c00e44c78016 0x2e0058104803b 0xadc01c803b0001) (w 0x94c13b87db0546 0x1adc5b886be8003 0x269a01cc52d0a46 0xb3421f825d050e)) (q (w 0x4164a3825c8077 0xf5417642a38522 0x104c324869f0e12 0xade1668375059a) (w 0xf1c425896d1045 0xb3415b832300d6 0x39439742b78826 0x44425484b108fa))))) (q (q (q (q (w 0xc8c537806b078e 0x19241bc43d58d3e 0x131c34143798d3e 0xbb41f68947098f) (w 0xf543388379062a 0xadc324869f09fe 0x14740f584d086f3 0x10ec39784a70456)) (q (w 0x2bfc148816502be 0x1a7c1bb837505da 0x1afc292862d0c92 0x4cc047437986f2) (w 0x42414f8037007a 0x1a0c0c682770e5e 0x12b4476843909f6 0x11ec35884a91146))) (q (q (w 0x197428285010e56 0x15cc16c82b5056e 0x1a7c422832105be 0x18b215bc3790c92) (w 0xadc35f85251802 0x10de1e4843687ab 0xf5223fc1b708fd 0x10dc23f872f02be)) (q (w 0x1a7c1bc88450642 0x1afc292862d0c92 0x283c25542b7856e 0xdd439781b70456) (w 0x3004218842f02be 0x25da1bcc2b713f2 0x1afc1eac3f50bb6 0xadc1bc862d0a4a)))) (q (q (q (w 0x2e0a15bc69f0c92 0xfb412783798472 0x132c3a0891d08e2 0x117458d851c885f) (w 0x19d4292861e88ff 0x1b4c1f88c1c8bb7 0x211417685c1128e 0x189a4b2c3790712)) (q (w 0xc324b3c6ad0a4a 0x2594491497789fe 0x6cc0af822e92cb 0x26660bd8d0c92ff) (w 0x12ac1e4897f19da 0x25fe2e084950366 0xb3447f80cb0681 0xf040db83750ffa))) (q (q (w 0x10bc4bf83bd0da6 0xf064b2851b0646 0x146c1b282330681 0x8e41c4884486cb) (w 0x1a8c29286248ffb 0x1934292861a92cb 0x267619c881c92ff 0x33b24d8c2510621)) (q (w 0x25fc4a649b582f6 0xc8c21783c112ca 0xfc444385de8783 0x21141768af90876) (w 0xc430e43f18c9a 0xfa4368855f13ae 0x2b14422815502ce 0x4e44bf86290c02))))))) (q (q (q (q (q (q (w 0x32c4a640319596 0xc6565803102ca 0x25fc42287bd05d9 0x2632368c51b1a3e) (w 0x714166855101ba 0x1b44565803106ca 0x114c22883f10a4a 0xc8c217851b099e)) (q (w 0x12942508475071e 0x10c411740318782 0x26720e2c97f06ea 0x34bc08d43f184ee) (w 0x253208dc5050a02 0xc8c217851d038a 0xc41e084a5071e 0x248c23a8c3c8063))) (q (q (w 0xc60188372838b 0x12c423a80e51999 0x1ac1e381110952 0x1872035c18514de) (w 0xc21e0c6610a4a 0x1872018c2b7138e 0x26743db827504ba 0x18c431485a10c02)) (q (w 0xf1c434442f92fe 0x1b4629286b48863 0x141404788170235 0x119a08dc5250272) (w 0xf42bb8a1f0fd6 0x23c4b285250236 0x30f208dc3c10a0a 0x46c3d78a2502ce)))) (q (q (q (w 0x11d425084a50886 0xf04491808f04a6 0x146c2098b1b082a 0x23dc4b285050a02) (w 0x46e4a389670bb6 0x22fc3008c310c51 0xdc432884282cf 0x20e44eb829302ce)) (q (w 0xf2457f8139128e 0xc84191811b0876 0xddc1768291056e 0x59e018896512fe) (w 0x23c5e084cf085d 0x46c47b850502ce 0xadc19883211066 0xbb414889470646))) (q (q (w 0xddc018896512fe 0x1ad43db861882cf 0x149428e85b9099e 0x46c4eb83c102ce) (w 0xbb44198291128e 0xddc19083231072 0x25fc0188331056e 0xc0a08dc8f712ca)) (q (w 0x23c425685c10336 0x46c1b7884508e6 0x25944bf8031056e 0x3941fc84428237) (w 0xbb40354167817e 0xe2458d87fd0e56 0xde419f83431246 0x3332035c4cb08e2))))) (q (q (q (q (w 0x10dc0c28b330f26 0x46c1e384a908ea 0xfe615b803100d6 0xb641fc851b0861) (w 0xadc0c2803100d6 0x46c2a7894a87f3 0x1e4c15b803100d6 0xadc018806b0236)) (q (w 0xc0c4198b1e885f 0x10bc47f89590196 0x32141fc8437030a 0xadc018806b0236) (w 0x1e4c58e43038a3a 0x146c58d8871038a 0x46c0c284370606 0x71615b803100d6))) (q (q (w 0x11d4252887b1879 0x2c6c61d8923071e 0xadc035811b0a3a 0xc0e01881c50642) (w 0x8ac391818919d9 0x20cc0fe80ca87f3 0x8bc115815f07f2 0x21a42e084a1094e)) (q (w 0x133c2e38c3b1336 0x1ac08d83030a36 0x7141b78323056e 0x13fc18840318062) (w 0x716129831080d7 0x2ef20fec3391259 0x15ca181c2eb04ee 0xcd434143f98582)))) (q (q (q (w 0x10c62668ba4885f 0x50425681a30a79 0x208c1c08918886f 0x192434f884b140e) (w 0x2aba233c3bd0822 0x4e42fd82af019a 0xfa438183410756 0xc84169838115f2)) (q (w 0x192434f846705da 0xef4208850f0a22 0x14f61698b4488cf 0x1cbc42283ef128d) (w 0xbb448d88a508f6 0xef42338a090a7a 0x119e54f86490d3e 0x68c09c89e3011d))) (q (q (w 0x1afc26689808f5f 0x1ede2da81e90f56 0x87c3f887af0439 0x6bc5c084ac843f) (w 0x145c19182588f5f 0x43439747bd9426 0x6cc1e58a47045e 0x205e0f884268fd7)) (q (w 0x1b3a432c1b31522 0x1fc42fd48878146 0x9404c87ab0f3a 0x21b401f85b500fa) (w 0x119c35b84ff18ce 0x1eae2ca8543153e 0x8400c8b610609 0x18542da807d14a6)))))) (q (q (q (q (q (w 0x7742a18bb303d2 0x128428d891891e3 0x21bc14684fb09f2 0x2714133824f0e56) (w 0x350c509486f87ea 0x21ba4dbc3c5131b 0x77447886bf0702 0x1a7c11087f10346)) (q (w 0x2a7c28884ff0c92 0x28c23386b70292 0x5262ca87ab0ae6 0x1245c587d90f39) (w 0x23c20c80d70f7a 0x144410c87ab0292 0x5262a18a9f08ce 0x2bbc5f282d510cd))) (q (q (w 0x6c0ca81ff05ab 0x2194633886d0fd6 0x6cc523822f0df2 0x1a7c2a181490c5a) (w 0x52654f84670c92 0x219404a82cf118d 0x8bc5b786f90096 0x192434f81b3148e)) (q (w 0x10dc2fd47ab882e 0x18543ce854f0e4a 0x1f401287b706fe 0x2542a1800d118e) (w 0x260435b86490d3e 0x5243d5862d082e 0x150a21bc467153e 0x5260a484370096)))) (q (q (q (w 0x77a21bc3810765 0x2bfc1bb41498292 0x12b41e38a3288cf 0x1be452347ab8962) (w 0x192434f89e30f6f 0x1a4427f8091011e 0x18b40d985110292 0x22ec31647d9953e)) (q (w 0x150a3ecc7d909fe 0x28721d3ca9f074e 0x29c2ca47eb882a 0x21963ec81490d22) (w 0xd9c2b98c67131d 0x52434884ff0dca 0x65e0cb854c90df 0x2e1c2a1886510dd))) (q (q (w 0x65a2a6c1490ce2 0xc140468087035e 0x7ec54d872e810f 0x10bc04486bf0326) (w 0x21c1a488830662 0x1f643488077005a 0x5243388b87153e 0x358c441402d83be)) (q (w 0x21943ec86910b6a 0x21e0a48671170e 0x4440b583811891 0xad415e8b5f128e) (w 0x1f6410c81490d22 0xdac1de8411074e 0x1a4427f8087005a 0x19c45c3854310ca))))) (q (q (q (q (w 0x2a7c2a686b70292 0x104445a402d83be 0x2361f78a66810f 0x21a0a4c47b1235) (w 0x1b3a0c9c9470222 0x13344bc41978346 0xc161c08340857b 0x14621d3c4030a31)) (q (w 0x103c28c442f805a 0x5940b3822e8a9b 0x1f661fd851882cf 0x110a432cb6b1175) (w 0x8bc076816709e2 0x21be02487ea82cf 0x1462441c7b90a31 0xcc3f248b587fa))) (q (q (w 0x9bc136805f0886 0x335441b83471066 0x32b202fc8a905be 0x22b23f2c347040e) (w 0x9bc00a4837842a 0x231e2018836915b 0xe629480390d79 0xc4a3e3c2530f8d)) (q (w 0xc6c188431385d6 0x263e15f82a091e3 0x2fa403d87e11589 0x1f1a03dc00f0c02) (w 0x10641d947e185d6 0x26f653d812e9377 0x22da4dfc2eb0651 0x271e07989c186f6)))) (q (q (q (w 0x3f457488150005 0xc1e26783069393 0x1f8631687e10c41 0x180445f8b3d0c59) (w 0x153c25649cb801e 0x67c317862300f6 0xc5418d8319033a 0x272c28e8c0515ba)) (q (w 0x841c087e10c4e 0x25445f804b0eca 0x16fc007860115ae 0xafc14f407b8b02) (w 0x189c13b84110c56 0xfc3f0855f0c42 0x16fc28a80370eca 0x1ec56b876b0c52))) (q (q (w 0x2b5c04a800f0c02 0x25203dc00f0c02 0x2b5c2df807b0042 0x26da03dc00f0c02) (w 0xb340c9454f81aa 0xcc449686288fc3 0x27461c282ac9397 0x146203dc07b0c3d)) (q (w 0xcc419444c18982 0x278e175896093af 0x112244fc277113d 0x1d624f5c4ff09fa) (w 0x280a4fac0091416 0xa1415149f78702 0xc841918413129a 0x1b044bf82ed05a6))))))))) (q (q (q (q (q (q (q (q (w 0xa8e38d867912ca 0x46c47b82eb12ed 0x19e436085db062a 0x288447b49778e36) (w 0x176c60189769403 0x11144bf83050546 0x1c6c36086790236 0x280435643058546)) (q (w 0x19e408d83050822 0x1c6c36085db062a 0x2a92151c2a30782 0xfa413c84a7146a) (w 0xb4c2098a5510b2 0xef42088a0284f3 0xc3412882790f82 0x25fc176831509fe))) (q (q (w 0xe04151852512ca 0x46c2ed82eb088a 0x23dc38d86c10cf2 0x259450288228547) (w 0xa8c360811b088a 0x26fa182c71b0cf2 0xf1c12e88f704ea 0x208c1988a07060a)) (q (w 0x25fc27e82cd0826 0x19e408d844512ca 0x176c151871b0d82 0xc3649c85a0860b) (w 0x30bc292c6d10c51 0xf042ed8869076a 0xdc45038967060a 0x1c6c08d844512ca)))) (q (q (q (w 0x1b4636086790546 0x259a434c29d11ed 0x13fc1da83bd1342 0x176c360811b0a02) (w 0x1c6c33c83050782 0x21a41e049778a4a 0x149436882b5060a 0x94c48c896690d3)) (q (w 0xb641c0897710d2 0x46c222897f0da2 0x176c38d86c10cf2 0xa72368c3050782) (w 0x28141b888f7056a 0x94c151844512ca 0x259c2ed83050782 0x46c36885250822))) (q (q (w 0xa8e38d86c10cf2 0xdf415183b51261 0x1b4420889670a4a 0x46c2ed83050782) (w 0x46e38d86c10cf2 0xa8e56285311889 0xc161f784a91486 0x188a1e0c1af0545)) (q (w 0x149646c868f0a5e 0xa8a2edc08d02d5 0x19e606480c3018e 0x1b0631e85310c35) (w 0x2d3c5dd81f90545 0x14ac30046d18236 0x206c243471b8c2e 0x171c2a8872b13be))))) (q (q (q (q (w 0x1e0c4118413059a 0x1af2434c11b0f1e 0x119446cc62d0a56 0x16da232c2e705d6) (w 0xcc4186852b1272 0x46c41188cd068e 0x18b2186c7830f1e 0x6f400482eb1246)) (q (w 0x16da47bc8cd0b82 0x5d447b852b11fa 0x6f4004830d08ca 0x233419f834709fa) (w 0xd0c4be82570b82 0x154408d88230e56 0x104c3c782cd0b8e 0xd40ec42578f06))) (q (q (w 0x14ac56b81d8861b 0x13ac12b871b061a 0x208c43484e509e2 0x95e3c1878f0236) (w 0x152408081211725 0x25f41318cdd04ae 0xd0c395886907de 0x208c20985c70aa2)) (q (w 0x46c3c78783059a 0x9f4071810084af 0x5ba071c1070a92 0x140a186c41b0826) (w 0xb24232c73b0a5e 0xcfc1a180e3059a 0x12a2275c2970236 0x10e4403871b88f6)))) (q (q (q (w 0xfb414281048e77 0x1b0439d80e30486 0x46c27585250cf2 0x40c033810081c7) (w 0x46c1b885490a4a 0x1b0439d4105820e 0x13ae08d82cd0cf2 0x394259847b08c9)) (q (w 0xb241628121171e 0x13ac292816f02e6 0x41c18680e3020a 0x38e12b82970236) (w 0x1e8a082c4650a49 0x12b40c688a30212 0x11ec19f8b9109f6 0xb241628105049a))) (q (q (w 0x5be14b811b0a4a 0x14c434881ab0b55 0x16840d5862c861b 0x2c8c38c830d0357) (w 0x2fc1f781090da2 0x1196198811b08f6 0x3fc081804d17ed 0x10f41e486d081ff)) (q (w 0x4044c98bf68967 0x3fc47684b289d7 0x22e4165834b08ca 0x201c0a4847b0e3a) (w 0x104c5fe82cd0d82 0x95c0b7811b01c6 0x1a2c298862688cb 0xfbc08484fa8e77)))))) (q (q (q (q (q (w 0x3fc03384ea90d3 0x11ec0a4846510d2 0xb345fe86c1100e 0x95c08d816f0826) (w 0x9f412e416f81c6 0x15442a483ed078e 0x104c043843f16be 0x1adc297862c88cb)) (q (w 0x23de254825689d7 0x14bc33782eb0d01 0x21f435348fd95b6 0x21f627f84fd0d5e) (w 0x23f443e852f0425 0x1e0427588f708d2 0x13fc27e897d00ca 0x119429283710686))) (q (q (w 0x46c12b80e302de 0x12b40c687a28427 0x11a44498701165a 0x189c395837d0892) (w 0x13fc27e861b0c52 0x146c29283710236 0x634550487d830a 0x224c3808b2d095a)) (q (w 0x1a9c1be89b30a36 0x21f429785030d5e 0xcfc27f84fd11fa 0x46c29283710686) (w 0x21f446884ea90fb 0xcfc2e082130a36 0x5bc232852506e2 0x84e08d825701c6)))) (q (q (q (w 0x21f62a88ab512f9 0xd0c1098417030a 0x5bc232852506e2 0x38e12b811b01c6) (w 0x104c2e382cd0cf1 0x1a34298862882df 0x18b44f185a08427 0x142c04744658c46)) (q (w 0x14c42d580750eaa 0x634151889708ca 0x1c644ad84cb095a 0x13f421e84b30792) (w 0x22e420980e30a0a 0x93c23d8a8b0e3a 0xb2c08d86c1058e 0xb34109825702de))) (q (q (w 0x93c23d88ed03ba 0x1b040b782cb058e 0x38e166811b04ae 0x1c64198834b0619) (w 0x23b42598b2309f6 0x93c23d8a8b0826 0xb2c08d86c1058e 0xd2c0d582cd02de)) (q (w 0x2c8c27d87190662 0x2a2c07188ed0966 0x11ec38e88b90826 0x5bc16582c7049e) (w 0x46c12b82cd0d82 0xf240728b5e81c7 0xfb41e389a88357 0x154421f808716be))))) (q (q (q (q (w 0x63415142cb8826 0x13ea186c11b011a 0x10d425184f516c6 0x104c2a883c7077a) (w 0xc1421d44658596 0x46c209830d08ca 0xc1612b80e30356 0x1cac03683c712d9)) (q (w 0x15440b783051046 0x46c12b80e30826 0x10d621a84b0860b 0x13e4408808d0545) (w 0x53c0bf44a38236 0x1334256847d0546 0x9f414283710946 0x10ec12e83c9134a))) (q (q (w 0x1d7421a806d128e 0x38c2a882cb060a 0x1b612b811b0826 0x38e03683770a49) (w 0x93408d82410e49 0x38c16482c5020a 0x1b60368525052e 0x38e34885310c59)) (q (w 0x95e3c183230a49 0xc16359852b0c51 0x10d6592852b1589 0x1e3c20981ab0619) (w 0x1b411882568967 0x174c29585be89eb 0x15444bc825c8a17 0x1e3c16684f50826)))) (q (q (q (w 0x23b65db862c9127 0x23b42958bb70d79 0x944466806d062a 0x1334004878f10b2) (w 0x224e08d88930996 0x154412e853d049d 0x14f620982cd0642 0x1f7c65281251995)) (q (w 0xbfc17e86d30966 0x251c0c983ed049e 0x97415782cb077a 0x224c29e86c10826) (w 0x46c03684f502de 0xd240c48ccc91db 0x37c65284cb08c2 0xef41d483b10702))) (q (q (w 0xf6404740df8da6 0x23de4ee811a87b3 0x94447b8bb701c5 0x22e4209831501be) (w 0xbfc08d86c90e3a 0x1b040b7880705ee 0x1d540bf40df80da 0x1b44086843d094e)) (q (w 0x2fc1f7886909f6 0xbfc209811b018a 0x1d54480486980da 0x13ec368818901fe) (w 0xf2421984390546 0x1b46209811b0956 0x39421e84e70a39 0x23de08d818d0546))))))) (q (q (q (q (q (q (w 0x21a436881b50781 0x1b0440382ff0d92 0x5bc29e88ed01be 0x224c08d806d09ea) (w 0x1176265845c8783 0xbdc06f85c10782 0x1b04476880705fe 0x46c0b788930a7a)) (q (w 0x4121e0c4f500da 0x149414b8105858a 0x189430d824e858b 0xfd229ec5030a5e) (w 0x14f411fc24b047e 0x1e0c2928321058a 0x13d4036811b0782 0xf061be89ea858b))) (q (q (w 0x1a9c357889385d6 0x23b6297866f0d02 0x188431388930c51 0x13cc23488ed0c3e) (w 0x14f42758287050a 0x14942e0832111a2 0x46c28d84130f06 0x224e16284f500da)) (q (w 0x13cc2668a750c01 0xbac1be844908d2 0xbb4143891d09d6 0x140427f84fd0a4a) (w 0x187c11a82750236 0xb1431288390c42 0x13ea476c4f500da 0x10ec25083c90bb6)))) (q (q (q (w 0x46c16383ed0596 0x8c1a942cb80da 0x224c47682cb04fa 0xb1431288390c4e) (w 0x176e08b84f500da 0x125e24b82cd134d 0x176c476c78f0f06 0xb1411a84f50236)) (q (w 0x29522edc6251126 0x14941bf896594ae 0x23c03682c5046a 0x141431286290bb6) (w 0x23c4b2806c92cf 0x25de28286290bb6 0x115c4378a090005 0xa9c13e8029102a))) (q (q (w 0x46c4b38977058e 0x176c04782c51126 0x23b428286250c52 0x8d427a811b0c4a) (w 0x125a153c893058a 0x46c3c787830d42 0x224c162823509ea 0x2f3222bc2a70a56)) (q (w 0x2694165843b094e 0xa1c27a88391126 0x8d422b806d05da 0x2ac46494497858a) (w 0x23c22483dd08d2 0xdf44b282eb0d5e 0x1a0435386af09d6 0xa1c48e84970cde))))) (q (q (q (q (w 0x13fc27e883905da 0x13d408d85050a02 0x14bc162823504ea 0x2a5422b806d054e) (w 0xa1e153852f1126 0xa1c082c2cd0209 0x13d403682970642 0x129c47b428788ae)) (q (w 0xf5c1ef84fb0da2 0x1174071886906fa 0x13f436e82ff05ee 0x224c13a811b0a02) (w 0x20e439d852508ae 0x170427a806d058a 0xa9c29886790d1a 0x259416542a7850e))) (q (q (w 0x20e415389a504fa 0x115c14385250cf2 0xb1427a806d1126 0x9f40118a4a850f) (w 0x149406f894707da 0xa1c162811b0f1e 0x1e0c16689428047 0x37e011806d0642)) (q (w 0xa9e310852f0d01 0x412165c3750045 0x37c01184f5052e 0xd0c2e3853c820b) (w 0x414165811b1072 0xa1c20b802301be 0x8e03684f5058a 0x1b630f852f0cdd)))) (q (q (q (w 0x78206fc81b12ad 0xdf41ef850109fa 0x1eec2e0877301c6 0x12cc369873b0426) (w 0xfbc1518a4309ee 0x18e408d84130946 0xdd43c780230a4a 0x290c27b84b3095a)) (q (w 0x18e425183ef0546 0xdd43c785250826 0x1492082c11b0046 0x78601182d1059e) (w 0x187a143c95b0a49 0x95c16d42c58ef2 0xcfc1a1895b0a7a 0x8c08d8105050e))) (q (q (w 0x92c1fa410583c2 0x46c12b83210a7a 0x784082851b0aa2 0x25f2143c5250f06) (w 0xd0c39584a904c6 0xa1c1b8818509c2 0x154408d87830a4a 0xa1e0f081050a36)) (q (w 0x31c43c78a0d0545 0x10fc21d80e902c2 0x46c01184e509c2 0xa1c0f081050a36) (w 0x12b425984fa8597 0x10fc0b082a31486 0x18e4082851b0236 0x78416583710f1e)))))) (q (q (q (q (q (w 0x12b20b0c2870046 0x139c26f84a908ca 0xb2c1b8878f02c2 0xa1c0f081050236) (w 0x9445db88b882c3 0x78428d83ed12fa 0x38c38e8161062a 0xa1c08d81050996)) (q (w 0xbde52b897c8597 0x9d414a8055055d 0xdf407a82f707ba 0x251c0ad873b011e) (w 0x84c07182cb087e 0x140427e878f0e32 0x132c26680230a0a 0x784082851b0236))) (q (q (w 0x8c66a8161050e 0xdc3794055850e 0xabc38c8213011e 0x20e4395813902b6) (w 0x584118805515fe 0x13342a8828702de 0x8c0f081050a36 0x8e08d85050a02)) (q (w 0x8c30e85310ca5 0xc5451088b880ab 0x132c2e4410580aa 0x1c7408280e308e2) (w 0x1cec2e0878f0236 0x38c23885c8820b 0xc5408d871d1442 0x58645c80550f1e)))) (q (q (q (w 0xef450189dd0701 0x1e3c011811b020a 0xa8a082c6c10a4a 0x46c3b98187036a) (w 0x146c0b0416f8f1e 0x1494208873b1636 0x13f463a4105820a 0x15a20b0c37d0a02)) (q (w 0x8c01e88430a62 0x2d54151418780aa 0x46c21c814f02aa 0xa7a0f0c5250f1e) (w 0x10542808133006e 0x140427e8ace8267 0x19141768304850f 0xbb44654295820a))) (q (q (w 0xb2e08280230c66 0x9dc14380f30265 0xa1e15b88d88267 0x14ac355864305d9) (w 0x233215bc1050c4e 0xa1c099863b05da 0xad408d84cb052a 0xb4c20a8bfd0596)) (q (w 0x14ac3254133820a 0x13cc4a687870942 0x107c08d84d31102 0xc1608282d906de) (w 0xeca1ebc0050a15 0xbac5e18251130a 0xadc1de88cd0012 0x132c0998381050e))))) (q (q (q (q (w 0x10f41658305099a 0xc5408d84ff17fa 0x4ce20a810505a6 0x280c5e18253056d) (w 0x2334143838105d6 0x204426684cb0012 0x232c1eb84350192 0xc54011811b09fe)) (q (w 0xc1608282d306de 0xd9444a83830ef9 0x309c06582ed0e82 0xc845aa89f50ffa) (w 0x53c0aa83050062 0x46c27f81330872 0xb4c1b783150046 0xada099c415020a))) (q (q (w 0x142e58a2112a2 0xc5401882ed0c6e 0xe341658433082a 0xc1608282d30266) (w 0xf5c011844513ed 0x23642658bc08707 0xc1421984150706 0x27a21c1c1330236)) (q (w 0xdbc1eb894d0996 0x1704082838d060a 0xece08d81330706 0xa1c224ca210589) (w 0x23341c182b70766 0x4cc1c682cb060a 0x4ce08282d3062a 0x14042958361053d)))) (q (q (q (w 0xc14421829e860b 0xb2c14a88cd04ee 0x8c280824d0642 0x23c16f82d3056a) (w 0xc1608285050266 0xd861eb86a11299 0xe0e1de841112a1 0xf41c1835d056d)) (q (w 0x21140028637000e 0x23c16f82b50596 0xd8416985050266 0x46c26987870a56) (w 0x4141b7841f05b2 0x5ac28d8bfc85a7 0x46c06180c70e82 0xb6418282d285b3))) (q (q (w 0x4141b782df0266 0x4cc4a181048267 0x93c1368a0285a7 0xb641a1837485b3) (w 0xf5c16981050046 0x46c099851b0b8e 0x90c22482b6860b 0xe0446683050dae)) (q (w 0xc5408d851b0b8e 0x41414382d30266 0x90e1eb80231196 0xadc1628a211199) (w 0xade01188cb062a 0x32406180c70869 0xa261a18288860b 0xadc1c0841105b1)))))))) (q (q (q (q (q (q (w 0xf5c12183050512 0xa1c16980230236 0x28845474243820a 0xbb431b83830c76) (w 0x90c14383150596 0xcc41814289820a 0x1d0433486990cf6 0x46c27e82890caa)) (q (w 0x8fc08282870046 0x41412181330236 0x81c140832e847f 0x1a9430787a504ee) (w 0x13f432b877d0cfa 0x19fa103c0230236 0x13fc1298a21145e 0x1b6403042b78a02))) (q (q (w 0x13fc15b865906fa 0x225215bc0230a02 0x81c15b8c271442 0x3a425084fb011a) (w 0xfb421f843b076a 0xe0414483650686 0x146c26685c70012 0x46c1438243047e)) (q (w 0x4cc08283150046 0x4140998374811b 0x1aac2958626840f 0x37c42982d8847f) (w 0x4cc28084fd0822 0x233413b84cb05a6 0xf5c1038343052a 0xc4465811b060a)))) (q (q (q (w 0x8c082808d088a 0x37c0e2823e81bf 0x111401888cb058a 0xc5401184ff011a) (w 0x214c468408d820a 0x1a9a06fc4cb123a 0xbac18741338a5e 0x4ce0998626840f)) (q (w 0x81a11fcb3b06e9 0x234036831509fe 0x81c06f84ea840f 0x14f41a1850109fa) (w 0x23412b87830642 0x37e13b811b020a 0x1702082c4cb11a1 0x37c15342078736))) (q (q (w 0x14bc32d40df811a 0x1aba121c0230c3a 0x23412180df0a5e 0x90c06f862884af) (w 0xdca046c257011a 0xa7431440df868e 0x96612f825884af 0xdcc31082eb1395)) (q (w 0x13ac0368525011a 0x2341b9852484bf 0x8c3e08256850f 0x18ac2af82bf0c42) (w 0x23e4482894484af 0x11c412b83c30e56 0x46c12f84cb0f02 0x18942928783011a))))) (q (q (q (q (w 0xb6c4d742578c36 0x189430d825704bf 0x95e08d808d0a4a 0x14bc153829d0d5d) (w 0x24b4357428984ae 0xf0c3c084eb11fa 0x1e0c14482530266 0xa1c153872b0662)) (q (w 0x149434d864700da 0x95c297811b011a 0xdec1ca81328513 0x1e0446883b50786) (w 0x1e0c28084ff0996 0x1a6c323833f0e56 0xa1c12b852f011a 0x24d214ac11b0a4a))) (q (q (w 0xcc4357829d84ee 0x23f412b852f054e 0xa56143829509d6 0x12c413980eb0021) (w 0x94412981330786 0x97c14482b5052a 0xa1c3958783011a 0x1a6c32385250236)) (q (w 0x4603682570a5e 0x22e4162866907a9 0x44175811b0a3a 0x22036c2eb0c6e) (w 0xbac08d806d099a 0x3ae38a89ae80db 0x38c265847108fd 0x46a099c11b0062)))) (q (q (q (w 0x1e3c008808d01d6 0x1b409983d7060a 0x3aa036c01105ce 0x233408d808d030a) (w 0x1b431d801100da 0x2af2036c06d0e3a 0x46c3c7808d0f02 0x9ce23d82f284af)) (q (w 0x2343c0851b09e6 0xa1e12b811b0f1e 0x11ec0868b571155 0x46c04684f309f2) (w 0x1c7c5ab81868513 0x12a438c821308f6 0x7840478289099a 0xa1c21d843d0272))) (q (q (w 0x23408d850504ae 0x1b0433c878f0022 0xad43ed88b8830f 0x1eac27d830d03c3) (w 0x84c179824908f6 0x1c743608679011a 0x61c1de873b0792 0x46c3c7891d0022)) (q (w 0x247413984f30a36 0xbca12bc78f0236 0x2c6c18642738996 0xbcc3ae8b2311a2) (w 0xbe4127828b04e6 0x61c1e383c904ae 0x1e3c008808d0236 0x1d720c3c6c10cf2)))))) (q (q (q (q (w 0x1e3c046811b02de 0x5bc4dc80e282df 0x13f41de873b0b82 0x9dc3c780110a02) (w 0x584071416f8426 0x46c3c7808d0f02 0x1cec0a482f281c7 0x84c0b7878101c6)) (q (w 0x46c0c383df07de 0x1c743c78011011a 0x246c26f897881c7 0x61e12c83a882df) (w 0xef420880230702 0x4cc222816f128e 0x23408d878f01c6 0x27645ad42578022))) (q (q (w 0x22e41518253021a 0x46c28084f91022 0x95c39d821306fa 0x443c780e30266) (w 0xed449888b884b3 0xdf412c851b0876 0x4cc12b873b0426 0x784008878f01c6)) (q (w 0x95c109873b0e3a 0x443c7808d114a 0x13f4109827713ae 0x84a0f0c71d00da) (w 0x1cec0f083df13aa 0x1c74071813304ae 0x4428084fd0f1e 0x19143ff863a81c7)))) (q (q (w 0x10cc1b883310e56 0x183a099c38d078e 0x10ac19782810ebe 0x25b40b780df06e2) (w 0x4cc1ef827702c2 0x4403680e30062 0x58627e811b011a 0x1b4099896d16a1)) (q (w 0x441c6863b09fa 0x584071811b011a 0x1b407181330e36 0x13f408d808d0022) (w 0x2c3 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,149742021958992351863936548954799769665553),(1,1026919682631073931),(3,9664806928),(4,12886425686),(5,1117019161760890977),(6,10537255051),(7,516155),(8,131954281291855),(9,138555109679232),(11,36876591452328371157786674),(14,1117024664419303521),(17,13893107841),(22,16241320050),(23,1117005970238578766),(24,1121528813466951794),(26,136351992471672),(28,1089977221353717857),(29,596759038508336060572701835440),(35,1071983720075305129),(41,1139547611231699131),(42,123158188269646),(47,72846193360495599930286225),(48,12685058214),(49,102265118662742),(50,15638249671),(51,139104395681967),(53,70924406284358),(54,105561773989967),(61,12885426239),(65,9187564022333110132913),(66,12953551029),(67,1121528813870252208),(69,1117019160016003169),(70,14564196481),(71,11677450286),(72,106111462809647),(78,85771571175457),(82,123158188392481),(85,113812004118673),(86,139100704350294),(87,13020487818),(88,13020520586),(89,13020586122),(90,1859722),(91,14315123789751604543522),(92,74962256325246109491937418),(93,13020536970),(94,13020602506),(101,107214464712872),(103,15906513073),(108,126455515512999),(109,16108011631),(111,139103322177693),(112,13423141001),(113,123158188269647),(117,9335137994166656237762),(119,1908873),(120,12483272827),(127,8781686120811978916011),(128,95669055742090),(129,102266125508746),(130,1139547611231699156),(140,85767678861345),(141,16913006721),(143,1085498363825430667),(145,131951932612720),(148,131953945960560),(150,9150670554527931424966),(153,42041886283448010134080087447168499791),(157,133054732320879),(158,355820107844632593),(161,132504104566830),(164,9335174030110903435477),(176,9187546007380817698895),(179,72845935029516825448022185),(182,9150666048179390709904),(184,837755296960430113),(187,4427745561524495081490),(191,73148498426729669305155752),(192,2064507),(193,53332085841953),(194,16711983320),(195,8781695141208057848014),(199,1139547061274288315),(201,1121528813870252205),(203,6825871803762119802897),(204,9187505493130475708561),(210,47283362340893),(211,75264524628598619060584605),(213,9187564030580655333545),(221,136352462536842),(223,16913416315),(224,549472143847866394),(225,1089973376754507945),(226,531481386784841807),(229,4464621008332886638617),(231,5276264236777292029994),(239,16644980855),(254,4612167953620799184925),(256,869295894897729693),(259,16040927459),(260,105558887899153),(267,131953946124400),(269,4722659249834531618863),(271,571986935774972421884195864608),(274,589329282578656980075942346920),(275,1013427026764472460),(280,132505715466441),(285,16040878255),(287,8412728728488221622417),(289,131954281291854),(301,8744238626131537256495),(302,71939572706206877792927938),(303,9335079445721628819601),(306,1080987064260730976),(307,136903225057464),(309,126456320352314),(312,137455262810290),(316,5111783787105867710221116514025666),(317,14832746699),(318,13691871370),(319,126454307086364),(321,1035941725493903498),(334,4243233072696967970895),(335,495439944778072078),(336,495439944778039310),(338,9150454359204419666040),(349,37783101309056311812956207),(350,139104396042427),(352,508963937799643153),(353,123154966519841),(362,343046003027147288635783011438447001960587),(363,623997344747949569275357003930),(366,4722884455656503885871),(370,9261355528618673389743),(372,136353334550648),(374,9187505493132019597506),(376,1736915),(378,1982675),(379,8781686126311013736652),(384,1080943082922844193),(386,136354811347073),(387,16309338299),(392,64877092331590),(393,531487984055935046),(398,133603280773290),(399,9335079424827686338699),(404,549489738181656650),(405,549489738181656602),(406,549489738181591066),(409,626472622208523625060424384684),(413,8818412964777934823578),(416,616566986126441793166587314370),(418,9187505493131415535773),(420,1121528813870096557),(421,9335079443521531822237),(422,138553834864861),(425,1071983169044070539),(426,4722803379867624931353),(427,4501537040870077489214),(428,517964540790104138),(429,481935743771074586),(430,463918595744325646),(433,139101174210609),(435,576514084792107040),(436,576514084792041504),(437,576514084523606048),(438,9150666051479267565736),(444,137455330025667),(447,75264044999737504878420162),(448,1982691),(449,136905372786883),(450,14832722075),(451,1080969473349263407),(459,15369617519),(460,463924642387058726),(462,12483379263),(467,4722915986902954262575),(470,8486033761890248351823),(476,15435948122),(477,563012083009585200),(479,1135012665723953216),(480,4759782451802939383890),(485,12953395345),(486,3800466176732373311551),(487,1080992019110232232),(488,1117020816129196200),(489,76171181937670412097519674),(491,136352529645697),(492,6419953385241129238587),(493,486447588594638895),(497,563012083009683516),(498,8855306451275415355536),(499,139104530243810),(500,9298244511517264969931),(501,1080969471201894458),(504,4612167953620597694493),(505,9335178522163913654445),(506,9335174022963675136194),(507,131957301805228),(508,73145325262450780327764033),(518,589328374592813001318297878667),(528,1071983720075436198),(529,16107815023),(531,9298280515572386455729),(532,105565599522880),(534,4888650044064862661540323073261762),(535,8928800659505587011646),(536,139103724593327),(539,1090001967211135142),(549,594283158540450264216363139238),(551,36876591447815424607707186),(558,1139544862452629714),(563,72846562295391919676080304),(565,1089998116370202793),(567,1080977169931051089),(576,1117023564572786895),(577,1117027414004367540),(578,1135041810500378803),(579,74962293218733705947373766),(588,9003105614086855344295),(589,67707446605564675520987184),(590,137455262777531),(603,9298280542510689689769),(604,1130537113307701449),(608,4722897970854976249918),(611,73148498516765373538959447),(618,508960090113040416),(622,3948013104425213616154),(641,1080980472493310064),(649,1040438179503923369),(651,1121523314097250473),(652,576527830432464958),(665,14351864145614343323654),(666,1071983169044562062),(667,1135041811104358579),(668,833228057832972320),(669,11745312907),(671,8892344067255361183910),(672,15436169318),(673,16241475698),(674,136355885326525),(675,1121523315976560841),(676,1071971074416402571),(677,138554573062273),(678,4722915986900672561199),(679,1121523315976552617),(680,130855844044995),(681,16107257968),(682,138555110064257),(684,1876106),(688,72539681661931460221165597),(701,1130520),(702,8781487945385206186150),(711,15436169327),(717,10470113308),(733,11678072878),(734,12483379258),(735,12886032448),(736,1884387),(737,13825556558),(739,132507124932816),(741,1130586),(742,15033516128),(743,136355079839911),(744,12953493661),(745,16644128888),(746,1130602),(747,4612167936026263920666),(750,563003285842886688),(751,1135006073687965820),(754,9335174022963675128002),(760,4169428079254035374094),(800,76473782579687914745594029),(865,8264925050529462878257),(866,13825335343),(867,126457662546031),(868,1026942225639678146),(869,1071970524325290126),(870,131956831797359),(871,4722659247634904252433),(873,1121530463808970936),(874,4722915986902954598462),(877,614090803816416130059610947782),(879,589328375478400849638631948430),(880,8929021365024385925136),(881,9335178535360401998001),(882,508960090112655377),(883,105565599940671),(884,1523835),(885,16644882551),(886,1121528813870317752),(887,9298239979325233831994),(888,134156727763131),(890,102266258858047),(891,12550627356),(892,8523422688884410425519),(893,15436726383),(894,1089977225179422889),(895,9150593965844059193433),(896,1139548161054187691),(897,127558852821167),(898,68311392898444387619962926),(899,9335178538109382574258),(900,132506252411087),(901,13892968602),(902,1130582),(903,138548062683182),(904,4722659249834732945440),(905,16174817449),(907,16912957563),(909,1139547610493419733),(911,32341680539510592244146190),(912,16912564348),(913,9298028310144627409052),(914,9335079445721628926146),(915,8929061871582777819198),(916,1135041812513890484),(917,9335079445721964413122),(918,1139548159443738797),(919,1089970077414260850),(920,68915929924028158407221423),(921,9297780563230612717600),(922,16778911919),(923,4464575984433388576793),(924,8412728724089973891266),(926,9298239982623768707131),(927,954875284611940490),(928,139105000005852),(929,138555109113975),(930,9150666055327893946506),(931,139101174358189),(932,132506655146153),(933,136354475204704),(934,13892796555),(935,13893066891),(936,1089994267609227360),(937,123157785567328),(938,1071970522580246698),(939,131956832059503),(940,98967590600790),(941,136351925067834),(942,1139547611231617208),(943,16980492475),(944,8121040985),(945,137455262802098),(946,105562713473088),(947,78624410157102),(948,12550627418),(949,133603213525146),(950,1117025761380720704),(951,133053792837696),(952,1085473625686343855),(953,1139547611231699122),(954,475412501027287136226008105008),(955,76473745654665222408388792),(957,132502896591017),(958,1035926881885814886),(959,1071983169044177035),(960,1139547611231748312),(962,9334926302440758395018),(964,105564793724952),(965,138555109933185),(966,136355549806721),(968,1121524411997741135),(969,132504104575133),(970,139104395731117),(971,127558852591791),(972,8781686120812851085450),(973,589328375773548755368344617158),(974,127005338452110),(975,136904298856649),(976,131956831969391),(977,1026919682631098536),(978,1089997560506671187),(979,1134992872366907451),(980,8486340029205837258813),(982,8781492448434473517195),(983,136903694655654),(984,927847083804196911),(985,130857387450534),(986,67707188567316575732555840),(987,9187519005578558316719),(988,1982587),(990,9187519003930163273897),(991,74962293218737005958398120),(993,16309305531),(994,16241320039),(995,463918595878543423),(996,16711983288),(997,1085498366644265136),(998,16107552879),(999,75868987583448527729828048),(1000,123152752181295),(1001,123156980162656),(1002,138553498763357),(1003,136354543042760),(1004,1076430687873974334),(1005,3948067152569081397327),(1006,9335133471322555146352),(1007,7084382987553988771984),(1008,9187564043226247192749),(1009,4612194984014454849553),(1010,626466576952029083976605081745),(1011,12550791307),(1012,1126002723596443802),(1013,1085463729074946190),(1014,1085498366039531569),(1015,869298643609649198),(1016,4722875425365692899360),(1017,127005942481071),(1018,8781487944834846146698),(1019,5050916748227246654317405447618592),(1020,76473745650164369412497576),(1021,8929296115395498295465),(1023,4501487489728901693519),(1024,85221479514136),(1025,8265069192107898028065),(1026,4058576456583313965070),(1027,8892357580805304344770),(1028,85767947296801),(1029,133054732394574),(1030,4169450602749730758703),(1031,1117027414004408500),(1033,1071960626908471438),(1035,1121502422772441265),(1036,133056342933615),(1038,414381198463688733),(1039,131955220668463),(1040,623996742093050392252958212264),(1041,1085491220020134095),(1042,13892706350),(1043,1035951073422860384),(1044,1080959577744744497),(1045,105560230600737),(1046,1080943079768596527),(1047,12483379323),(1048,75566571580014598082756672),(1049,8412728729037172129949),(1050,7084252354570109820987),(1051,4501537040870949789743),(1052,1026942225639629000),(1053,114363102478511),(1054,8855301946026721869968),(1055,43525941669562376266309664),(1056,9039931536143424225474),(1057,7600923328665922953231),(1058,8892357587952331268290),(1059,76473745663680668939780273),(1060,1008911881324986431),(1061,9298280542513911234761),(1062,105564794339391),(1063,9187577558973267247304),(1064,136903694753961),(1066,1013423729169449105),(1067,113813011087535),(1068,1085491219147604166),(1069,4722803382616336891921),(1070,837768498281513018),(1071,16980123829),(1072,1126034063570550996),(1073,12953493680),(1074,127557845917824),(1075,7674746360701251584139),(1077,9298280542513307254996),(1078,10335953035),(1080,1126033512673812693),(1081,16644841677),(1082,9187573055923462799541),(1083,138555109933249),(1084,8265069165717538734161),(1085,12953518253),(1086,5132038959006451269743379106881740),(1087,15101296841),(1089,1089941486487584830),(1090,1035903788315926627),(1091,4722659247634904195089),(1092,13892796561),(1093,113262583472192),(1094,131948912320601),(1095,576527830432464955),(1096,1035941176878686272),(1098,98967590600794),(1099,76473561164692741804105885),(1100,14564311239),(1101,1071983717323743370),(1102,1126033512673747122),(1103,36876480731318336772235290),(1104,136351924822074),(1105,136905573990569),(1106,136905372663977),(1107,133605831098555),(1108,123708816728209),(1110,14563999881),(1111,1121523863249158325),(1112,38689795484596856615796783),(1113,106665178685611),(1114,4722915986902954631230),(1115,481939042305957930),(1117,16644579456),(1118,1089973376754548902),(1119,16309403835),(1120,1139547609419415733),(1121,133051376918556),(1122,8597218680074145185934),(1123,549504033309073455),(1124,481918149437284378),(1127,134156727894203),(1129,8265069172313467617339),(1130,13892968586),(1131,1135039612752502985),(1133,1117024662808698958),(1134,13892821131),(1135,136355549028458),(1136,126455716888743),(1137,136355549028442),(1138,9150593965844059193473),(1139,4722929486155286315037),(1140,71939498793112749145948328),(1141,576523981604839483),(1143,4722929497701635285054),(1144,545000431936913433),(1145,136905574113449),(1146,74962293209714411527741616),(1149,10537279512),(1151,124806650757288),(1152,1035929081311772840),(1153,4612122903329330561053),(1155,1126033510123397259),(1156,7711315545692282683439),(1157,1007640),(1158,9335178535360469106861),(1159,9187550532427432263849),(1160,76473745663680668939722921),(1161,1089998115900424361),(1162,1139547611231699128),(1163,7674746360701922713739),(1164,71939646596776409689555138),(1165,1121530463808970968),(1166,1139547611231781084),(1167,9298240000218438680622),(1168,4612122917624928018464),(1169,1126034063570518228),(1170,1080992019110232231),(1171,623997044361407791257462669479),(1172,1126036812349456565),(1173,76473745663674068514472104),(1175,38688024583653881836445721),(1177,990908476791406732),(1179,1026923531391565992),(1180,414381199000559645),(1181,8781523974182225133723),(1182,1139544312227045589),(1183,4722884457307113709630),(1184,1094501715594903721),(1185,15101239504),(1187,1121528814205984976),(1188,71939609680760918351593615),(1189,136905573990593),(1191,12483674158),(1192,130857454854339),(1193,16980533486),(1194,414381198463688730),(1196,1026919683100868776),(1197,16779190479),(1198,137455262384266),(1199,576525630670594095),(1200,436899197137412125),(1201,4612122903329330561056),(1204,9224214307853307166858),(1205,1035929081311797422),(1207,8375384821547146109007),(1208,120956816359563),(1209,4722897966455654572094),(1210,76171219038341188296474825),(1212,16779190503),(1213,8892402627796627038377),(1214,1071971074416672966),(1216,16779108559),(1217,626472622208528139655235109037),(1219,9335147007962980720844),(1220,1094498966815809690),(1221,71939498793112199188775054),(1222,75264192600716639919743142),(1223,4169459600052776476686),(1224,990895282651758619),(1226,38688024583653881299574809),(1227,71939498851661743459262606),(1228,8965946380572113043576),(1229,76171514199764864455123152),(1230,562999986166915101),(1231,1085466478122246230),(1233,8781686121363144245387),(1237,6604483882421530288210),(1238,75264524637588223847415976),(1240,109409326530647),(1242,1099011914909556917),(1243,9187519004479919038630),(1245,1040455772025512102),(1246,5111642646223656232253289531670670),(1247,4501523518525920698442),(1248,1022375945392742442),(1249,132504104689837),(1250,1080981022584717456),(1251,1022411130838671439),(1252,5071191729287289058059245665239179),(1254,783679667449479193),(1255,436899197540114461),(1256,8154397743114857177230),(1257,9224223320000834125978),(1261,132504104698001),(1263,1085498367919333575),(1264,1139547609419653304),(1266,869297544769167533),(1267,8781717646560535863494),(1268,1126033512673779925),(1270,1139516821147566234),(1271,119304729878615),(1272,481918149437308975),(1273,133603213639846),(1276,1121529364297031849),(1277,4612194978517702271008),(1278,136902151209136),(1279,75264524673627466696597649),(1284,139104932921525),(1291,7084346957107501006992),(1292,1013427025824710702),(1293,4612122903329330552849),(1295,1777875),(1297,136905506881717),(1300,1135039612752437449),(1301,131956831346800),(1302,9335178535360200933549),(1303,35667554925223303713710150),(1304,9335174029561080512725),(1306,1121528814004191399),(1308,36876480731324933842026546),(1309,4612194984015327404061),(1310,76473708765686720051503284),(1311,623997044324460250020454170818),(1314,1139540462862303419),(1315,16711688380),(1316,139101174407344),(1318,130855776862347),(1319,8781695141208057569449),(1321,12550643854),(1322,114363102445743),(1323,15436816583),(1324,76171514087164425658630323),(1325,123709823770769),(1329,75564800543957036742049947),(1330,1040428282691272873),(1336,1008904731211292768),(1337,6161707950666083065870),(1342,1126002722589696154),(1343,35667554925223303646330918),(1344,8781487944834846253198),(1345,4612194960923368357905),(1347,1071963375687286922),(1348,13893132463),(1350,67707557569739948162424879),(1351,15436636262),(1353,15369437304),(1355,596750272947444991838423187624),(1356,33248374904215516744040465),(1358,810742502202245148),(1359,16242229367),(1360,1080962878159519856),(1361,136349106495504),(1362,106664977285258),(1363,9187564047074940698790),(1364,138545579434077),(1365,1085493967926673583),(1366,68917073748281311054282909),(1369,9187573055923462537397),(1373,619041957887140688030858600621),(1376,4612194984015260295197),(1377,864793944537784384),(1378,864790096045736000),(1379,1085464278964977830),(1380,1116978477884440669),(1382,864749957629435968),(1384,105564861489216),(1385,4612194984015260254237),(1386,1085474174569652390),(1387,105565666893888),(1390,1071983720075477158),(1392,1071958978312134825),(1393,34760196392146287500435482),(1394,1810643),(1395,4612194984015663161404),(1398,833262149740863630),(1399,138553566240924),(1400,123155704971322),(1401,126454307151900),(1402,9003105614084372316335),(1403,75566276283478535056892058),(1405,1116991675178483831),(1407,72846562277375322143342768),(1409,7084387492802749333567),(1411,8412728726838685819080),(1412,1121529913448792245),(1413,11745222672),(1414,7084360467906450227263),(1420,4612194984014454841361),(1421,16175194339),(1424,1126006572088516762),(1425,1139547611231781052),(1426,1116991675178483832),(1427,12953542837),(1428,932353986262057098),(1429,9335151511560124850348),(1432,7195099482442733838508),(1435,136902151110825),(1437,8412728724089973784721),(1439,9187577558973266985127),(1440,4722875446807511826479),(1443,1139516821147680944),(1444,9187564045973885362352),(1445,1121528814205984944),(1446,74962293209714411527602344),(1448,72846193360509896266252482),(1450,9335174027362191507637),(1451,8892357580805304238225),(1452,4612194984015730008111),(1454,9335178535359059763357),(1457,75868581678501767857897666),(1458,136902151127206),(1462,136348703596631),(1463,13020627082),(1464,139104932995265),(1465,1026921882191233192),(1466,102264246067216),(1467,136354474958935),(1468,16644833369),(1469,12953444521),(1470,3800421136337515962385),(1471,113256207949902),(1474,123152416579671),(1476,1139516820946280621),(1477,1071953480082833547),(1478,76473561182720885484126380),(1479,1071984816164249742),(1482,508942495779250208),(1483,123155033882652),(1485,837755300987248698),(1486,292188609947429303471884066854),(1488,873801144060993707),(1489,9224245838549129486490),(1490,16779108527),(1491,4624946526731039330177480918401192),(1494,1026919682966642856),(1495,15034163405),(1496,14161338506),(1497,562985691509030944),(1498,63228026224727),(1499,517963990832963654),(1502,4501419935184466886730),(1503,4058765635258407272490),(1504,16779190447),(1508,4722803382617142657056),(1510,113811802939530),(1513,8781514966982970359872),(1514,4612194984014454988817),(1517,626469599377254078643258622120),(1519,8781717634463827353766),(1522,75264635309063060177043649),(1523,9187577558970179903655),(1526,8596714223584733315110),(1527,463919145969901631),(1533,127005942497455),(1534,132507124932784),(1535,1026919682631073959),(1536,16711688368),(1537,9298194954321929101383),(1539,7084252339176946802713),(1540,8781523974182225010827),(1541,74962256325246109491724454),(1543,11745337483),(1544,114358941212808),(1549,9298280542513306992820),(1550,136904432885932),(1553,98967590600810),(1555,927840490828922958),(1556,549472143847800858),(1557,15435948079),(1560,481917598943272974),(1561,810742502202146832),(1562,76471679380617293550944424),(1563,1139547611231748280),(1567,5132066196709962170068373419524290),(1569,12483256435),(1570,1008905284121591904),(1572,1071983720075239593),(1574,8781523980230143115439),(1575,113262180917326),(1580,9335169500120178032760),(1581,409860555399315482),(1582,4612122903329330561041),(1583,1126006572088516765),(1584,9335178535360402038965),(1585,11745312913),(1587,10537279627),(1588,4722659249834733010976),(1589,1085466478122491990),(1592,123709555335313),(1595,11745222742),(1599,15436013674),(1600,616567590700032066023480500418),(1601,869298643206905942),(1602,1121529912375124149),(1605,8412728726289198366865),(1608,1085473625216540847),(1609,1080966172666880043),(1614,4169256928722756698144),(1616,1080963428250927248),(1618,1139547611231649980),(1619,9187564041576979857602),(1623,126451824091242),(1624,9335151503315935133873),(1625,1085469777194246313),(1626,138554706968699),(1627,4612194960923368480800),(1628,136353267245134),(1630,106115422855313),(1631,37783101309053013278023727),(1638,9224466536920633409704),(1639,626472924550663518751311913154),(1641,139104932790453),(1642,132506252443793),(1643,9150688575524651630772),(1645,869292046472314966),(1646,8892402627797768069296),(1648,1089998668676251814),(1650,79171347464225),(1652,139101174341777),(1653,138546787393625),(1654,1099011914909556914),(1658,106664977211547),(1659,15436013658),(1660,138553901154423),(1661,1035883995898519639),(1662,16643973210),(1663,136349911801884),(1667,136355548946544),(1669,1089975026156241062),(1670,6789212565475876470904),(1675,4612194984015662800913),(1679,9261351020068693541037),(1680,68915892990001016466546833),(1682,136355684073591),(1685,138554707394746),(1690,1089997567486255182),(1692,76473745663680668939780263),(1693,1139547611231731896),(1699,8855504605810728960144),(1701,136905640911029),(1706,623997044361407791257596919988)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577738 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe340b08645187d 0x4403680e30266 0x4ce27e811b011a 0x18dc31d87db0c89) (w 0x12a41c78b510c86 0x58638d8371056a 0x5be31d829d0c89 0x44018806d0781)) (q (w 0x19f20f0c46901c6 0x1b427e81e10ffe 0x26ac0ea41e18662 0x1842109c4ff09fa) (w 0x16c433f82131272 0x110c0728a1703c2 0x2f040b7825f108a 0xc406f806d0962))) (q (q (w 0xe3c23483310e36 0x4cc0b084ef09c2 0x46c046801101c6 0x2112036c08d0952) (w 0x25440b0c947071e 0x1c6c036891b0822 0x38c008808d0236 0x28bc322406d8266)) (q (w 0x3ac321863704a6 0xef41c583b509fe 0x44071803100da 0x1b6280811b011a) (w 0x1b41eb830501d5 0x44046811b01c6 0x1b64a889188023 0x1400340e3877a)))) (q (q (q (w 0x10441c0890e8267 0x5820b7c3c90f02 0x90a0b0c91b0292 0x18cc32a805501d6) (w 0x46c011808d0022 0x53c36785e88023 0x5845a585631006 0x187461383ef13fe)) (q (w 0x10444a881490022 0x246c23e816f077a 0x1cfa011c6ed0346 0x23fc00183ed0a8e) (w 0x8c4038193128e 0x25440b7838f08fa 0x246c0a483bd0822 0x4458685188047))) (q (q (w 0x754581851880ab 0x1df42c784bf091e 0x25643d18c230e5e 0x13b40d5847d0006) (w 0x12c425483ef09be 0x171c00887810876 0x1c94622408d8826 0x123c25f805481d7)) (q (w 0x23fc4ac87730e5e 0x3ae05480ea80ab 0x15428c80671605 0x1dcc39784bf091e) (w 0x25643be858f0baa 0x171c00888ff0006 0x156209808d0792 0x2ea033c07d063d))))) (q (q (q (q (w 0x2341e380551346 0x4428c40558826 0x8c6698054811b 0x333a02ac4130aa2) (w 0x1ee4046411b871e 0x1c07586ce8293 0x3ae05d8011158a 0x5be027819d0269)) (q (w 0x104c1a9827d0a69 0x6ac02580ea8357 0xb44209816f129e 0x22940c284cd058e) (w 0x6bc0d184a90872 0xd52075c95b095a 0x18f431b85830586 0xad400880eb0c36))) (q (q (w 0x65a075c2cd05a2 0x179c003817f0152 0x1430d863d1512 0x2294075847d0236) (w 0xb344ad84cd0996 0x8c008805505a2 0x17a410a851880ab 0x1bec475865c81d7)) (q (w 0x195c26684cb0c0a 0x7e4634860482df 0x2640b7890d03ba 0x68c44b85850b4a) (w 0x18cc25484ad078e 0x22946698c2707de 0x3c261851882df 0x10540a78aba832f)))) (q (q (q (w 0x65c30281f901d6 0x11c469a865d0df6 0x22946698c2702de 0x5bc238880b0c66) (w 0x15400880230c3a 0x181437d888e81d7 0x34d407584b5099a 0x1874008816f08e2)) (q (w 0x1462011c02300aa 0x124428c40558df6 0x5be290866081d7 0xfca0d5c9ef0959) (w 0x291c0c741e183f2 0x84e44c84b0831f 0x4a121c63718bd 0x8bc0d986730a3e))) (q (q (w 0x2405681690cea 0xb7c0b38cd48027 0x169c2c3809b0cca 0x276c43181ef0eb2) (w 0x59e0098169197a 0x264332805f0b4d 0x187c3348637014e 0x25d202fc58702ce)) (q (w 0x1f9412187d70a36 0xb7c1bb83451152 0x267c0f986690c6e 0x1992009c01300be) (w 0x59c30f80130306 0x4e0b3861f0232 0x18c2d3809b0b0d 0x21b400d82d480bf)))))) (q (q (q (q (q (w 0x6cc391870d032a 0x17c33288bb148e 0x18c05686750a42 0x4c33786690c6e) (w 0xf2c59387588027 0x187a009c013197a 0x1c3202fc013034a 0x4c004807910da)) (q (w 0x1992009c05f0b4e 0x336a02fc01319ca 0x19cc45d87590a4e 0xdbc4e2893280c7) (w 0x12c45d83450962 0x1484006801f0032 0x169c10286750e1a 0x19a431b8587012e))) (q (q (w 0x19bc02f80130aca 0x6c411780e90e26 0x169c04b8586803f 0x4c2b2801f1906) (w 0x6c40d68062803f 0x7c116822b148e 0x4e00985650412 0x2c2200fc18d115d)) (q (w 0x2e542f5405f836e 0x1b4c39486ec80c7 0x2b620485188137 0x110a08cca6303ad) (w 0x148c473416796ae 0x69619b881c8307 0x14620f7c2190119 0x274404a41f38816)))) (q (q (q (w 0x105c1bb8a5706ea 0x90e13088388413 0x1a0212bc2af0562 0xa6c19884fd065a) (w 0x1bc12b865b04b3 0x1a6c04a837506ee 0xdda139c037056a 0xabc15883750486)) (q (w 0x196c03782588487 0x9cc1ba8209012a 0xcb212cc2b5006e 0x238c03582738532) (w 0xcc427e83230cde 0x13f4139406b862a 0x1a0433782738622 0x82404a865b00de))) (q (q (w 0xc5419884ff056a 0xd1c1a2855484fb 0xa061ba869b0c8e 0x196a143c04b0aa5) (w 0x1cac13e828700d6 0xddc34d864706ea 0x7c4590406b856a 0x1ac03780750c26)) (q (w 0x16cc28d80110c8e 0x1ae15a86810502 0x7b45508427166d 0x443238b2103d6) (w 0x1aba0f6c5550a36 0x9f620d85f90bae 0x1d413e82730cb5 0xcc427f81ed0c26))))) (q (q (q (q (w 0x19bc34085b3062a 0x1ac1ba82810d76 0x1aba0f6c2b506ee 0x1a04198865b06b6) (w 0x16cc309827d06ea 0x7b4094806f0502 0x1a3c15a806b0d76 0x8ac213872280d7)) (q (w 0x6e600881b9166e 0x1aba0f6c87b0021 0x9f630982739862 0x2a84144c1b303d9) (w 0xfd414080110372 0x196a0dcc69b0c8e 0xa14198883b0ac2 0x1a0434d864705da))) (q (q (w 0xa1413985f8850b 0x7ac30988630272 0x6e400881b70456 0xa042d9837706ea) (w 0x7c409c827c8373 0x2a840d8822b045e 0x1a9a139c5f910be 0x196c45b83a906fa)) (q (w 0x12040c78c930702 0x17e413982030d5e 0xdd4395826d04c2 0x1adc1bb869b0c8e) (w 0x217c3ee868112a6 0xad403581b90aaa 0x1ae34782590022 0x4da0dcc1dd1851)))) (q (q (q (w 0x170445342598a36 0x3f44f980d71762 0x9f60ca8be684e7 0x1462142c25718e1) (w 0xfbc3df428b891a 0x109c1174295817e 0x3fa14cc1b3148e 0x6bc5e688c501fa)) (q (w 0xf3a07fc0c5009e 0x12ac060829b84da 0x4ec28c429d9aaa 0x1adc01886bc8547) (w 0xac2018c5210a3e 0x1f1428c42a79212 0x9141368a58856f 0x5e40be8c1b079e))) (q (q (w 0xb2e0a78958858b 0xb4e0bc877b158e 0x2cc0cf87d90f65 0x5f42a1870d0922) (w 0x6ac2e542d58022 0x3ac2a141ab890a 0xb542c780eb82fa 0x2f0216ac0110e1a)) (q (w 0x1eca16cc2d303a2 0xafc1ae8a8f0832 0x2c2c2e182d90aa6 0x67c10a884d104a) (w 0x1c3401b85590166 0x13340d542d98b7e 0x5f42a1819b0a3a 0x28e20d5c0b30482))))))) (q (q (q (q (q (q (w 0xb64075424185d6 0x1444ac8cbd03da 0xebc20c8417078a 0xfec2e58241151e) (w 0x66c0bc81750356 0x5f42a180b5033e 0x1c3405982330ab2 0x1460be87b90baa)) (q (w 0x3ae20c88850ba9 0x6ae28e81d1026d 0x72604a81c90455 0x66c0e4884d05a9) (w 0x7260be87b900a2 0x172a0e8c9f91359 0x5d40d580eb089e 0x175425f870d0922))) (q (q (w 0x7240be8543033e 0x1b3428c405180a2 0x6ae248802c81d7 0x94c18941c98a32) (w 0xd0c26681e08483 0xb4e07e82d283c3 0x19fa16ac411154d 0x1d9a16cc683002e)) (q (w 0x8542f585f5079a 0x25428c807b1092 0x6fc0088a9f0df6 0xb9e2098a4c85b7) (w 0x1f419082db85b6 0x1940cf82d303a2 0x26c3e48c1b00a2 0xc540be819b02f2)))) (q (q (q (w 0x17ac5da85ec85e7 0x85403d42f98bf6 0xbe4181c519042b 0x93c19282790df6) (w 0x6fc0088a9f000a 0x7441e382f3062a 0x144032819f05a6 0x5e404d87c91836)) (q (w 0x273213cc17d0336 0x14643c48849042a 0x1f417386fb05b6 0x7440088a9f00ca) (w 0x1440df819f05a6 0x5e404d87c91836 0xc0a16dc19b02fa 0xb6c4118a190df6))) (q (q (w 0x9e42568537090a 0x74454f8011037e 0xb4c0bc817d0136 0x1440cf819b0f92) (w 0xbe461583028137 0xe043a48a9f0f72 0x2dc44528011062a 0x1f24169809b00ce)) (q (w 0x1440cf819b02fa 0x6fe00883028137 0x746025841b0f59 0x6fa13cc88d0d1d) (w 0x2edc2f642d38356 0xb9e3a7805085b7 0x2564162833b15b9 0x67c0cd817900ce))))) (q (q (q (q (w 0xb16028807d0136 0x1d7c0f88ba30839 0x26c0028299099a 0x144162854f00fa) (w 0x19f2162c17d0702 0x1942179c6a9176a 0x131c17cc3ad176a 0x193c1608564860b)) (q (w 0x5c335430d8c3e 0x2a7c3dc86710cda 0x113417582d8802f 0xbcc26382d98f72) (w 0x11a46708a9f002e 0x12c42558213062a 0x195c160856c802f 0xb62109c6270d4e))) (q (q (w 0x5f40d5817508d2 0x12b418a83048583 0xed410981ab0582 0x1f24162819f002e) (w 0xb9c028807d10da 0x5d40be819b0136 0x1adc1fc862c8427 0x1f443682130cba)) (q (w 0x1f241628017076a 0x67c028809b05ce 0x84e0ba817d0336 0x1adc31688370bf5) (w 0x17fc569859c8583 0x4418185f70bda 0x4418185f885e7 0x2bdc0ec81dd05e6)))) (q (q (q (w 0x1064033895901f6 0x84c56e89b70a36 0x108c1c087b90356 0xb9c3e482c500fa) (w 0x66c0cf80510136 0x19ba109c17d02f2 0x5c1da8213061a 0xb9c43687c9058a)) (q (w 0x67c0cd817d02ea 0x5e028807d0136 0x2782028c1ab1105 0x21e4347409b8642) (w 0x6ac4b9421388de 0xb9e2448518858b 0x1520abc157045d 0xc2c15040558e2e))) (q (q (w 0xbce24586d48543 0x2dca181c6e50aed 0xc1624a81b31526 0xc2e06e89111179) (w 0xc363ea88d30c15 0x322a187c5510c65 0x6d44a04311830a 0x31c6408192864b)) (q (w 0xcee39c8344865f 0x288a1a9c1af1565 0xd560bd847519da 0x2b721aec4a119d9) (w 0x16ea1b0c0d70832 0xd9600785e100fa 0xd941cac8250129 0xe8c42a43658bd2)))))) (q (q (q (q (q (w 0x20c00f80d91942 0x9c39180c100c2 0x18142de85e500ee 0x291c11788170c06) (w 0x1254549800f15e2 0x9e28288bb0366 0xea6302874d0b79 0xa6652381f10531)) (q (w 0x141445d800f0752 0x8542828091004e 0xbfc36f402786ca 0x3fc43284ab14ae) (w 0x1f2420d804f1512 0x1dfa17fc8bb0366 0x1c2c20d80250f3a 0x106c0278a89150e))) (q (q (w 0xc6c17c4365804e 0x146c0ed80170cbe 0x16143278511026e 0x1e7403e876b0cba) (w 0x1d9c007860501fa 0xd9401381170b86 0xc6c256865e85f3 0x309c0ca8bb5062a)) (q (w 0x74c28d88130ca2 0x3440cf819d03b6 0x3f43b5865d05f2 0x170c2c2876700fa) (w 0x45c1b286050c9e 0x8ba013c00f004e 0xbe645d81b30296 0x1f141b2c0270a31)))) (q (q (q (w 0x309c23e84750e2e 0x3445f386c70cae 0x196c45d81b301ae 0x106421b43a985f2) (w 0x12ac13683cf075b 0x26643d7818b1132 0x1f2424a81510e62 0x22ec5b286330366)) (q (w 0x6cc17c83a9045e 0x3442be42f99176 0x4243aa43a991d2 0x17041aa83a9075f) (w 0x8a420d87f30f92 0x35521d9c8bb0366 0x342c5f384e3032a 0x6cc3f982290766))) (q (q (w 0x35521d9c7351176 0x22ec0d980d705fe 0xf066858a4685ff 0xbfe45d81b305fe) (w 0xf0645d81b30781 0x2f9c092847d132d 0x6cc3e482ff0782 0x265a17fc41b1176)) (q (w 0x2d945f3812508ea 0x5440a582ff1332 0x125417c841b0766 0xbe645d81b30f92) (w 0xace11982350565 0x3745ff810d148d 0x8bc45d81b30f92 0xf9217fc8bb0366))))) (q (q (q (q (w 0xece06088bb0366 0x4e41da83a3054d 0x22ec5238863003e 0xb3c1428a5a854f) (w 0x3641d982a70d1e 0x6cc3e482ff0182 0xa1604780911176 0x105c153c8e1045d)) (q (w 0xa9a17fc8bb0366 0x3541f242a78366 0x2ffa153c2a70366 0xece1e5822f021a) (w 0xbfc1428045054d 0x266468542859176 0x8bc0b1815d148e 0x58e5b281b3092a))) (q (q (w 0x182c0ee89f10d19 0xbfe0b188ba854f 0xed626584710dc5 0x2d940ba8091054d) (w 0xf8432242a79176 0xcc41ba837f0c8e 0x257a1e0c4d909ae 0x1ad435686750926)) (q (w 0x260415383c10c32 0x30dc23484530e2e 0x77468580e90956 0x291c11783e510a2) (w 0x1f241428b6505fe 0xa1604788bb0366 0xf92153c10d1a19 0x1e6a17fc22f01ba)))) (q (q (q (w 0xa9a1e0c2cf1286 0x291c11783cb0312 0x222153c1b3092a 0xd1414781c100de) (w 0x19841078833097a 0xc8419182ed00d2 0x4340748851186e 0xf9417f81dd1a16)) (q (w 0x18cc0d987c9148e 0x24414286530c0a 0x22ec01382f9011e 0x22ec6008ca102ea) (w 0xbfc5b2408985f2 0xbe445d81b30112 0x6ac26086508113 0x33b40e0c65d0c9e))) (q (q (w 0x65400f894b073e 0xa9c086896b184e 0x291c11781630796 0x23c142881f0112) (w 0x9c45d81b305f2 0x217c1d98a468113 0x196c2908661050b 0xf0217cc1b30f92)) (q (w 0xc8c00f84170746 0x8bc63883b312d6 0x6cc3e48157148e 0x1f24142415796ca) (w 0x55c2a582858366 0x55e0448b6505f2 0xbe655085271649 0x15541e5885f19d2)))))))) (q (q (q (q (q (q (q (w 0x80c0ae89fc8767 0xecc153815682bb 0x34417f41578112 0x34ea153c1b102ae) (w 0xa9c45e8c37078a 0x27c2153c1b10182 0x5bc32d43c182ea 0x191c39c828082df)) (q (w 0x1484326833a8503 0x1c8c190816f0502 0x224153854b10a2 0x5be0d880c30182) (w 0x13bc4c088611179 0x8ac39c837509d2 0x9244c388bc8503 0x30411780dd0502))) (q (q (w 0x15543c6864b0362 0x254c0e142a78186 0xa9a19dc1b10836 0x24f445e42a78a4e) (w 0x21cc17f83f70502 0x155415386470676 0x6c40b788db0f1a 0x22406080bf0186)) (q (w 0xdbc240416f82ae 0x217c4a9880f1962 0x822140c22d0e4a 0x146c396836f050e) (w 0x2a8439282030502 0x1e3442f869b0c8e 0xba410442878aaa 0x1c9428d872d06de)))) (q (q (q (w 0x31643258b250502 0x217c14385270d42 0x22446d85550f1a 0x9f4030420982de) (w 0xa245508a4707ca 0x5bc0ab80890366 0x55c1f2427d8412 0xa0610481b302de)) (q (w 0x146c44c83810895 0x31845f383b504da 0x7fc5048a491182 0x6cc5c48c2708fa) (w 0x35c42f88bc850f 0xa9e20d89530366 0x1fe4174cbff1179 0xa1c20d8953054e))) (q (q (w 0x1f240b782811712 0x177a140c2090366 0x2492143c1b303da 0x321402f8b6504da) (w 0x352c59f405f82f6 0x62c14e42a78366 0x17c1538b650f5e 0x1fca143c1b3050e)) (q (w 0x6cc3e482870f6e 0x9f4290828107ca 0x55c0b782090366 0x18452340898112) (w 0x55c0f68d0c82af 0x55e24a81b316ca 0x5be0d680610455 0x2c94104c51f0bbd))))) (q (q (q (q (w 0x2bfc0af816f04fb 0xb34187870906ea 0x22420981570f16 0x8bc0af8d0c82af) (w 0x12540d98b6502de 0x55e04481571176 0xa06480834917fd 0xa046868a351a3d)) (q (w 0x1f2424a895b13fa 0x57c5ff42818366 0xa060d987c90502 0xa045238083045d) (w 0xe8c21d42818366 0x2bbc1a8879b0522 0xdd44708bff0ba2 0x104c16685c71286))) (q (q (w 0xa0445d878b02be 0x173c4f382aa850f 0xb341438cdd087e 0x55c14088bb0f16) (w 0x1afa0abc0890826 0x1c4c0ab40318062 0x217c47241578112 0xa065b887130f2a)) (q (w 0x2240ab8b711176 0xdd4118872a850f 0x104c16685c70e4a 0xa1c166830f053b) (w 0x55e044841302ae 0x1c4c3ca885f184d 0x309a143c1570112 0x291c117808302be)))) (q (q (q (w 0x198401781b30e26 0x55e0ab8089050e 0x2240ab8159045d 0x23a43ca8660850f) (w 0x6b40d981b1005e 0x10540ac8bfd050e 0x121a017c08902ae 0x337429f85cf01ae)) (q (w 0x6c447481b3059a 0x10540ac8bfd035a 0xe044a48134850f 0x80c14a898301ae) (w 0x23a4143878b12a6 0x6b40d981b11176 0xa1e20a815917fa 0x7a14acb8917b5))) (q (q (w 0x1fcc3b8841501fe 0x3fe43b8159050e 0xa5407f83af11d1 0xa1c3b8841517fa) (w 0x2fc1d440ff82b2 0x10545fe80ff0182 0x3041d440ff82b2 0xa9e20a815917fa)) (q (w 0x252c4ad835d09a1 0x32440ca85c11042 0x454153829511d2 0x3fc1668cdd087e) (w 0xbc14387710fe6 0x55c0ac841517fa 0x7c40c7402f8112 0x3fe45d85550113)))))) (q (q (q (q (q (w 0x5c5b24157805e 0xbc14c8156831f 0xa1e14c802e82af 0x7ae0f582090549) (w 0xa72042c27d010a 0x217c1408c270196 0x22ec38989c3010a 0xbe1438157005e)) (q (w 0x21645f8b1b0f85 0x2c405a8237114d 0x25720abc31d0197 0x7e40fb82d700fa) (w 0x5f4267802f018a 0x2bd424c80d88413 0x3040ca806106f2 0x32c0108a52850f))) (q (q (w 0xbc10880790ed6 0x5f445f82870412 0x72c32f4021899e 0x16942c283250132) (w 0x23c32d861d184e 0xbc0138419082e 0x22fc14380850412 0x840fd84cf02fa)) (q (w 0x241c0ab4021860e 0x862678021010b 0xbc00881c90c9d 0x72e1fd880b004e) (w 0x105c54f83fb0291 0x9c010802f0396 0x72e00b81a08293 0x4fc35781670add)))) (q (q (q (w 0x233a0b3c6450282 0x1ee44838191016a 0xc7408c8273096a 0x82606287b9096a) (w 0x82610481f50301 0x6040fd892f0b61 0x3544f981a30b22 0x308c0ee850d09fa)) (q (w 0x84631487b90212 0xa5c3468b510839 0x13bc010800b117e 0x13f40c08a1f00a6) (w 0x227422f86450d32 0x8443dc84b50b82 0x2652029c1cd0412 0x13b423b85b102ce))) (q (q (w 0x3b40c0859103f6 0x170406a89f301ca 0x18a402986f1114e 0x77434c87b909fa) (w 0x424611850d011e 0x7c40c040538412 0x1f42ea405380a6 0x1ee4029876b02cf)) (q (w 0x59c459876a80a7 0x14e32287b900a6 0x12d448386450161 0x14e3dc8053063a) (w 0x1ee45d880b5114d 0xe2418f818082cf 0x12d43dc8085039a 0x1e8a0b3c0d502ce))))) (q (q (q (q (w 0x59c22f8989071e 0x4240e689f301aa 0x9c425a87b9010a 0x1daa0b3c7b9096a) (w 0x13143dc81670ed2 0x24bc310416780a6 0x143427e85a91216 0x14c26281f103f6)) (q (w 0x1ee404281dd0346 0x1ba40c08167096a 0xe601c801080a7 0x241a042c415023d) (w 0x11c422e411f899e 0x8e5b8802282cf 0x1e7a0c0c41b0ea9 0xecc00841cd8592))) (q (q (w 0x826124898683f7 0x1fc2108c8010af5 0x1460442718a5e 0xa1e2098cdc84e7) (w 0x263a14ac383065d 0xa0400842a58802 0x55e08f81568503 0xf9a153c419149d)) (q (w 0x14a404542ab8712 0x5861c181608117 0x7aa0b1c29902c5 0x154412e41eb83e2) (w 0xbfe5f7802684bb 0x1c7a183c737004d 0x1244260431f801e 0x7ce24981f2864b)))) (q (q (q (w 0xa0a197c4dd004d 0x149c24f4283809e 0x87e297821e8677 0x1c9a1aec07d1391) (w 0x102c000436f837a 0xee209803a8003 0xabc20b8a5718e1 0x1161678045055a)) (q (w 0x3541d584171319 0x125404542ad878a 0x7ae0f580108117 0x58a179c52705e5) (w 0x6bc3fc4285850a 0xd061c1834086f3 0x26d21aec04906b9 0x3c1b743a388ea))) (q (q (w 0xea61e285c086df 0x7d60fc81f511fd 0x1e321d7c271011d 0xa0645d88770502) (w 0x8b40d6815f04f9 0x15c20d6c5550456 0x1a1a1d9c5750a4e 0x15d21e3c6850a3e)) (q (w 0x1fa1e6c5770a3e 0x7ac10280950036 0x174431811304fa 0xf2c16f816913b6) (w 0x30ca089c28103f6 0x50c01e83cd10be 0x1c4c01b8113005e 0x4243f5808e82d3))))))) (q (q (q (q (q (q (w 0x1e541e681ad007a 0x1414017871302d2 0xbe20b4c0370226 0x217c0478b7b0e8e) (w 0x5a41d98555007a 0xdc01785050226 0x2bbc47a41139176 0x8b408a87950f26)) (q (w 0xa7c017416982be 0x14040b482b50226 0x1aca0b4c8bb0502 0xf1c0b482770a3e) (w 0x1ad401787951176 0x22ec1e3816904ee 0x29ca0b4c795005e 0x9f4431816f0272))) (q (q (w 0x1c4c08988bb0a0a 0xbc0b48143081e 0x7ae03a8c5a835b 0x7741168139063d) (w 0x217461180f503d6 0x7ee0f88c3483d7 0x217c44a8a9d03d6 0x50c3898113035a)) (q (w 0x9f20d6c02f02d2 0xbc45d831f06c6 0x6b42e881430226 0x22ea0a1c1690e26) (w 0x50c61141eb84fa 0x1c4c0d685d110ba 0x7ec0f5414382d2 0x5a40d685d10286)))) (q (q (q (w 0x3fe07f81438e26 0x5a630985270c2d 0x253c09c831f11bd 0x6c45bd822f035b) (w 0x22ec0b4802f0226 0x8b20d8c14301fe 0xbe41018747035a 0x155442f81690362)) (q (w 0x44c0a180ff1176 0x44e14480ff805e 0x30407f81b30615 0x217c42382e90287) (w 0x12545498299045e 0x5a61c880ff0366 0x1c8c0ca8b3f02dd 0x44c0b48299148e))) (q (q (w 0x20407f81b30722 0x5bc539808e8227 0x8bc39181390df2 0x12545498299148e) (w 0x141428080ff0366 0x44c29086ad0102 0xf1461b846a8227 0x3fa0b4c0ff0366)) (q (w 0x5a40a141ad860a 0x8bc42f81ad0287 0x6cc08982990363 0x3fc0d981ed01fe) (w 0x3fc0d981b08227 0x16c149823e8363 0xf945d380e103d7 0x2f945f3826d0642))))) (q (q (q (q (w 0x5bc0ca801f1296 0x1a5432687230182 0x291c11781ed0362 0x3fc0d984951526) (w 0xa6401b85210a5a 0x44e04080ff0226 0x1bf20fdc03d0ae1 0x6b40b485c1122a)) (q (w 0x81607f81b31712 0xa5c45e841d12a5 0x5a407f81b3005e 0x1414280811c84fb) (w 0xa0401b81ea8503 0x22b404783e5174e 0x252c5f28be70642 0x3040b78195019a))) (q (q (w 0x4e40d8854b0e46 0xa64523822f03da 0x2a4c04081130c8e 0x141407f81b3092a) (w 0x16e429085b28227 0x6c40d685d103d7 0xa6411781ed01ba 0xa0608980ff0366)) (q (w 0x22f41148d471645 0x2fc1018b8902ba 0x3fc0c781b3018a 0x57413e81ac82bb) (w 0x6c2114c0ff031e 0x63c2a5815d82ba 0xeb20d8c0ff0502 0x23041bc817b1132)))) (q (q (q (w 0x2d9401782970182 0x57213ec0ff0366 0x57607f8281031e 0x1ab4144c03d0be1) (w 0xa7e29085770cea 0x1ac3378b7d0d4d 0x1154156829f0ae2 0x3a45bd84ab011e)) (q (w 0xd7c5b28505005e 0x174445e8163045e 0x6c4089815d03d6 0x3fc0d98281031e) (w 0x1ac0f681ac80d7 0x44c0ae81eb0ba2 0x245a035c0ff0366 0x18dc04a8b6f174e))) (q (q (w 0x125454980370392 0x9b4017879100d6 0xe8c5f383e50642 0x7c0b78b3f073e) (w 0x4340d681951296 0x3fc52381b3045e 0xe7c1d18cb5023a 0x1e444a587ef167e)) (q (w 0x33400f819517ce 0x291c08681ad02de 0xa640d9822f0272 0x219a089c02f01fe) (w 0x2dbc5d382ed0526 0x2a4c0078603047e 0x7c1368299092a 0x6b40ca894b0642)))))) (q (q (q (q (q (w 0x291c0d9822f021a 0x2f9c1f2811301fe 0x4340d6816f032a 0x3fc52381b3045e) (w 0x3c25e81f28227 0x184c35d866f0d4e 0x6cc4b88b6e82bb 0x190c0d8c83301fe)) (q (w 0x6cc24a8a9303e6 0x7ae01780ff0646 0x1c5c0f586370361 0xc8c39184951526) (w 0xab419080c100d2 0x2d9407484ab08aa 0x6cc11780dd096e 0x3fc14c811310a2))) (q (q (w 0xa2430341b180d6 0x6c20f5c55d0c1e 0xab40ae81eb001e 0x253c5b284ab08aa) (w 0x2dec06e84b701d2 0xa6411781130796 0x1ac07f81b3005e 0x57660080fe8227)) (q (w 0xde40d68b8902fd 0x3fc0d988470286 0x3fc089815d0532 0x6c61d084b082ff) (w 0xf920f5c29901fd 0x50c07f81b3050a 0x6b20f6c11303d6 0x7b45c480d704fa)))) (q (q (q (w 0x3fc0d981eb0286 0x6b20f6c17f0226 0x29245a3820302d2 0x44c0bf81ed13fa) (w 0x2a62089c0ff0366 0xada0bfc5690d86 0x182c3458751001e 0x253c11480911a72)) (q (w 0x5a43ab811300d6 0x29244fe8203035a 0xa5c07f81b3168e 0x29245a38205005e) (w 0x291a0b4c0ff0366 0x50c42f81ad0406 0x226044816901fe 0x22448f80910b99))) (q (q (w 0x2ca0a1c06b0226 0x35c20c8bfb0f66 0x12aa0b4c0ff0366 0x1bf40c587af0536) (w 0x5a404481b31aaa 0x3fc0c78b650286 0x8bc0a58b30831f 0x6cc0c7805f16de)) (q (w 0x63e0a1816901fe 0x6b410089e50e45 0x22407f81b300be 0x50c0b4818f01a2) (w 0x17c6a5892680bf 0x5a40d98b3f0112 0x17e0a1818f01fe 0x1a2c332800f03e5))))) (q (q (q (q (w 0x14ec48f80910c16 0x44c035802f00ee 0x10320a1c05f0112 0x49c09280dd032a) (w 0x12545498b3f11c2 0x1a545388142824b 0x83c398891f0122 0x4340928b6502de)) (q (w 0x2a4c14c8a47045e 0x1ac07f81b3092a 0x17c00280890226 0x49e0b180fe824b) (w 0x1a5409386c30935 0xa5c48f80910d1e 0x224089806b005e 0x1ebc44c8436824f))) (q (q (w 0x144c0a587311332 0x2d9409387f30832 0x1254549802f052e 0x17c00280ff0366) (w 0x3340bf405f824a 0x3c347802f081e 0x35c48f80910c16 0x1ac044812500be)) (q (w 0x111c0bb402f8226 0xf8c26b8071067a 0x12f42eb89f116b2 0x16ac132868d03ce) (w 0x2a4c305802f1a42 0x35407f81b3092a 0x247c04886950d1e 0x1ac092805f01ae)))) (q (q (q (w 0xbe0f580890226 0x5940d68083148d 0xbc07f815d02be 0x17e0cd8460805f) (w 0xc6467583350b11 0x26ea038c36b06d2 0x6a430b408381ae 0x3a453240898afe)) (q (w 0x28b42794091854e 0x329408a891c81ff 0x4564fd86088227 0x1842092cbb30d29) (w 0x7a430c4127916e 0x2d720a1c7a70b3e 0x554165415d88f2 0x1ee40be805282bf))) (q (q (w 0x131434c41638dd2 0xf7c40641658cf6 0x1d9400685be82d3 0x2c1c638400d852e) (w 0x5be57782cf008a 0x5de20982cd0a91 0x16820bfc409111d 0x188c2af809f001a)) (q (w 0xbf4364842c801b 0x260178008813f 0x63e33d84c90c19 0xc720d6c3b70675) (w 0x22da080c11f0202 0x1ee4173411f81e6 0x37c43f88408367 0x1f3c21d40df868e))))))))) (q (q (q (q (q (q (q (q (w 0xffc34b41e78a36 0xd0c19f872b0a06 0x2e8c13541eb8f42 0xe14047832d00ea) (w 0x139461583b904fe 0x171c39589df09e2 0xd1c198827b059a 0x8cc28483fb0a2a)) (q (w 0x1b2a0f6c0db04ea 0x1d5c36681eb009e 0x23a100c1ed07f6 0x14541668c2b1076) (w 0x7b637d820103da 0xd0c37d82cd12f9 0x2952100c1ed07f6 0x1d5c36681eb0592))) (q (q (w 0x1a920f5c1ed0402 0x10e41e741ed863e 0x5c0ea420184d2 0x3c30184cd0407) (w 0x24fc0358010840b 0x19141fe82050c6e 0xf0c281824f0c92 0xcfc08380c702c2)) (q (w 0x44459183730686 0x8041bb406b821a 0x762035c0bf00d6 0x1bc03a8611099a) (w 0x80613b86b082c3 0x31c05f80670175 0x4340888b230c92 0x83e03a832c840b)))) (q (q (q (w 0x197410082050c2a 0x1a0c2da872b039a 0xd1c19880c70c92 0x44459183730f72) (w 0x1f6428e4201821a 0xdcc25484e10f72 0x4340888b230356 0xbc0358011001e)) (q (w 0x106416c867c840b 0x97c2b386cf0bda 0x2640ea81750a3a 0x18ec30485890c42) (w 0x13842348107018e 0x2c8c0d583730952 0xbc008810d0222 0x5d603584b10346))) (q (q (w 0xcac194827702c1 0x14741fd8519004e 0x5d4175802f0022 0x13843dc8331020e) (w 0x2c8c0d583730952 0x586035810d0222 0x16a40ea82eb1355 0xd1c08381610b3e)) (q (w 0x12a427084690f72 0x2c8c0d5837300d6 0x804102810d0222 0x44009822082c3) (w 0x19b20bac02f0c3e 0x68c0ba802706b6 0x198c0ec84b100de 0x41c09c81610012))))) (q (q (q (q (w 0x1ac25484e10662 0x1caa035c373021a 0x5861a385ad0b46 0x1a7a0bac27712a9) (w 0xf0c39541ab8556 0x81623888a28403 0x8862d281e30c39 0xec2114c02f0119)) (q (w 0x99606a89f301da 0x7e427c810b0405 0x3fc0628cd7099a 0x3640e54269899a) (w 0x147206cc0bf094a 0x52626682970292 0x147420e80f70405 0x7e426680c5147a))) (q (q (w 0x24c09742038292 0x75428e841d033e 0x80c088810b03b2 0x42e26681f90292) (w 0x17da088c0270381 0xbac19282150ffe 0x147420c87b90662 0x5242118111099a)) (q (w 0x9a4085802f0022 0x187c031866e8383 0x12c40d181c10026 0x31424182ed0786) (w 0x147420c833f03c2 0x1cac017810b099a 0x2ca031c269018e 0x18c38081d500ce)))) (q (q (q (w 0x31c26681f9017e 0x18c01682c080c7 0x133428e84190f72 0xbc0a484230216) (w 0x198c16985ec80c7 0x147420c87b900c6 0x524211810b099a 0x21341624063805e)) (q (w 0x1431d86450c6e 0x133428e841900c6 0x524211810b0222 0x2d22031c02f0022) (w 0x31619f872b108a 0x192431b884d0649 0x1ac06280050c76 0xaf40f58bc101b2))) (q (q (w 0x18c32083ef121a 0xbc00880c704d2 0x7e40ab81f9099a 0x1a4c054857480c7) (w 0x316222884a80d7 0x3665a5828d010d 0x8140c2818d1255 0x1602085cca50eba)) (q (w 0x2862bc858b0142 0xdd2088c0990b55 0x222c28c41499066 0x42e089810a8383) (w 0x1ab20eac4cb077d 0x28ac249860f196e 0x32dc34a41e18012 0x4b20f5c60b0d1e)))))) (q (q (q (q (q (w 0x3fc1054203900e 0x103c0df40ff89ee 0x82e0538210840b 0x302a060c0c11079) (w 0x1aca108c3ab01da 0x274a0bac61702ea 0x9a65d1835d01fa 0x9ae5ff88ff05a9)) (q (w 0x9b61e4897b0961 0x16fa13dc3350d15 0x9f63908553196e 0x9fe2b383f10aad) (w 0x1a2a02fc05f095d 0xce4194428199f6 0x12ec2fb859d04ee 0x3cc07e8126850b))) (q (q (w 0x3c05a80490f3a 0x1472093c37b004e 0x3cc5df428988b2 0x9dc28a807d0ed6) (w 0x17ec2fb85bb004e 0x8541bd81270dce 0x1b9c3e185fa824f 0xa5c1b0428d842a)) (q (w 0xd841464293804e 0x49e0138297024e 0x17ac1758285004d 0xa160938293042a) (w 0xa66013829715b9 0x49c22283810509 0xa161c08292824f 0x1dac3b182690161)))) (q (q (q (w 0x1e4142817d099e 0x9a620c80d70f66 0x2d4024811f0f39 0x9c308829306f6) (w 0xa3208fc269001e 0x9c222876b138e 0x8542fb86e700f2 0x8544df85ea8527)) (q (w 0xa4c2fd802704ee 0x12ec08f82150bee 0x642dd411f824e 0x1e450c8a531266) (w 0x85428286e70bde 0xa4e29d85bc8033 0xa4c14dc0770b79 0xcc419a801904d2))) (q (q (w 0x660078127023e 0xe7208fc00f0535 0x14ea08fc11f0a76 0x9042a1412780f2) (w 0x9c288870d04d3 0x1274134429b899e 0x144414d80b50e1a 0x150408f8127004e)) (q (w 0x47e00c811f024e 0x16bc35287a503f9 0x47c00c80270cd6 0xae40004127899e) (w 0x150c43685730fb6 0x2ef4175869d0bb2 0xce426784bb04ee 0x9a000c027024e))))) (q (q (q (q (w 0x435882eb0f8e 0x9a000c127099e 0x9541cc41fd83fa 0x4c405b80cd0a66) (w 0x4e40a3807308da 0x12ec111835b09b2 0x199c0f4851b0a0a 0x19c41be85c50c6a)) (q (w 0x1ec19c8127099e 0x88a039c0270cda 0x7a42828073028a 0x1ce03d86371166) (w 0x3340e98bed003d 0x19cc63581cb02f2 0x1cc0d181a9189a 0x14542888a3b042e))) (q (q (w 0x1ec04c83390a36 0x19b40fe82ef06fa 0x22cc2678671024e 0x1ce2b285870c6e) (w 0x94c00083130b69 0x133c08f80270a22 0x1cc2d34001824e 0x608f8c630002)) (q (w 0x150c13b83590e19 0x1f437b83390baa 0x601384cf0002 0x17542a182eb03f9) (w 0x405a870d093a 0x76c0cf89bc80e7 0x12407e807d1746 0x1cc2cd40b7800a)))) (q (q (q (w 0x408f84d3016e 0x18441ad80268003 0x47c5cd829300de 0x17aa000c00f0002) (w 0x17d401385110482 0x1ce00c8001042a 0x1cc05bc5c10519 0x601780010032)) (q (w 0x37c11380331719 0xd1c1ba88a91676 0xce00085188033 0x1ce34180010d7d) (w 0x22cc2fd40df899a 0x76c03981f1042a 0x185406f864903ae 0x2e8c2fd411f801e))) (q (q (w 0x3c30a8649042a 0x185406f81c7005e 0x150a093c11f001e 0xc1c2ca41458092) (w 0x51457681cb0d7a 0x34433882850d52 0x7e410a872f0bf6 0x49c0ec89ed0312)) (q (w 0x47c007861501be 0x1f42a1407380e6 0x1ce039800f0c2a 0x220a06fc7b9085e) (w 0x47e039802d0072 0xb428c84090d61 0x442fd87b900e6 0x119c1ba4127805e))))))) (q (q (q (q (q (q (w 0x1f429d8126828f 0xc434841798a86 0x95c1bb40398072 0x67e16682428313) (w 0x71e35e852706dd 0x75e0c983bd030d 0x49c0bc82e51301 0x1ac41fe86b70276)) (q (w 0x146208fc11f1032 0xa1c0c341798072 0x7ba0ecc3bd010e 0x150a0f7c073005a) (w 0x4ac04a812704e6 0xa8a04ac1270832 0x1cc01680950302 0x86400887b9024e))) (q (q (w 0x4d402782a2812b 0x1064039802d012a 0x86400887b9024e 0x10640a28134812b) (w 0xe4151412b824e 0x1cbc08487470302 0x8b4431812b01a6 0x1ee40938073005a)) (q (w 0x90a01cc0950c5a 0xeec32e82b5009e 0x8ac0ff86bf0fc6 0x4e435884190d3e) (w 0x864370811f0d22 0x52c39781590d6e 0x256093803902a2 0x6dc35e85270391)))) (q (q (q (w 0x1adc39783fd012a 0x1cc0ac81510296 0x1ac43dc8671024e 0x13c0cf40398072) (w 0x14641fe813b0d6e 0x1a44039802d0d3e 0x1ee40938419023e 0xe601c80110d62)) (q (w 0x29145aa81c70c29 0xeec35f81ff0e56 0x52c35b83cf0e5e 0x7bc316815902a2) (w 0x192434f8139019e 0x47c3488127005a 0xad435887b90072 0x1af417986b6809f))) (q (q (w 0x7c43978b371966 0xe435480730e8e 0x49c1178863045a 0x1ee4039802d02f2) (w 0x1cc016808d009e 0x1cac0bc404f8f72 0x1cc01686490d3e 0xdd43dc811f0d22)) (q (w 0xb608f8691009e 0x1aa434187db0ce1 0x5643e5404f8072 0x1af429386b7082a) (w 0x192434f837707ea 0x1a440188011024e 0x13c32e4031823e 0x37c01882b50592))))) (q (q (q (q (w 0x47c34886b1005a 0x2d32016c0391032 0x84404184210552 0x7043f9841901ae) (w 0xe043dc807b0022 0x1c12018c02f0bc6 0x440188495116a 0x1ee4314839100f6)) (q (w 0x2f7c3b7802f0702 0xe043fd80d70242 0xc601785e30832 0x1c141fe893f0c3d) (w 0xe4403d8011092a 0xbc1c0802d0c52 0x10e441d81c08073 0xe4605876d009f))) (q (q (w 0xc409a87f50052 0x35c03d80110ff6 0xe0438187b90832 0x186c5d0802f0bc6) (w 0x2b0a018c02f0bc6 0x2ec0814039805e 0x2e2c014804e80e7 0x44108876d00e6)) (q (w 0x1c0c3dc861b00f6 0xc45fd84190072 0xbc2f180d70702 0x2b145c5889a8073) (w 0x35c31281af175a 0xe040188bfb008e 0xe401785e30832 0xc4024879c8063)))) (q (q (q (w 0x2b1405e802f0bc6 0x4c430d8c0b029e 0xe04048841901ae 0xe601785e30062) (w 0x10430e82a50abd 0x125438285bf009a 0x20c12883910072 0xc43ce80370702)) (q (w 0x2b42018c02f0bc6 0xe601785e3005e 0x2fec3f9817b02bd 0x11e12882a48083) (w 0x116402387350c39 0x3a4072879717f6 0xc431581731892 0x4d43ce81070abe))) (q (q (w 0x178c20c80d70072 0x5dc3da4047805e 0x187c246831b10ae 0xf72026c0290b02) (w 0x187456e837b159a 0x3cc314804d1116 0x5ec1a9862f00a6 0x41c0238155158a)) (q (w 0x35c01c81350f3a 0xbc2f180310832 0x186c01c879d0162 0x2c201cc02f0bc6) (w 0x18aa023c02f0c36 0x1ec0088041116a 0x178c01886290c4a 0x1340e0404f805e)))))) (q (q (q (q (q (w 0x4402780e502e6 0x10a409a810700f6 0x35c20c804701fa 0x178c01c80370f3a) (w 0x11e017861f091a 0xbc562835302e5 0x3941448bfa809b 0x11c317804d1892)) (q (w 0x4d43ce81070062 0x106406b8039006e 0x187a01cc02f0bc6 0x14c0d7862f0516) (w 0x2b141fe817b17f6 0x56c0a681530c56 0x18a42f1807b0022 0x2f4c01c8031005e))) (q (q (w 0xbc2f180d70832 0xe624681be8063 0xb2023c0750b41 0xce4107404d8366) (w 0x42c1008780809f 0x86447d80a080a7 0x62c59540738586 0x23626681190666)) (q (w 0xb2008c02f0021 0xea40b34091899e 0x11146954095986e 0x8d442c86328143) (w 0x254c01640bd8466 0x9141318202819f 0xed401640d387a2 0x1dcc1038c3681bf)))) (q (q (q (w 0x1c1c01640e5805a 0x92c126835081d3 0x1aca081c16f14b6 0xca083c6ab080a) (w 0xd0c43e40338022 0x64c43a826a8233 0x49e00888ee823f 0x1602095c0110a99)) (q (w 0x430c413180e6 0x4ee39e8600826b 0x196a0a2c0111161 0x440cb414b83f6) (w 0x4440f819682a3 0x57e008836482b3 0xb20b7c17b0059 0x118c016417388ea))) (q (q (w 0x5e6222838082ef 0xb20bdc4550059 0x1164016418188b6 0x65e228802c8317) (w 0xdaa0cfc0110445 0x441b341b38022 0x706265802c836f 0xbd20e3c4710059)) (q (w 0x4421241ef888a 0x7e600884da83e3 0xb20fdc44509a1 0x11cc016417d82fa) (w 0x7fe008821c83fb 0x1dba100c0110e21 0x11143b64203888a 0x83e222886a840f))))) (q (q (q (q (w 0xb2108c8a70059 0x24a40164217917e 0x87649e802c8433 0x223a104c2090059) (w 0x21c401642238022 0x8ae491802c844f 0xb2116c9e90059 0x445e4422f8972)) (q (w 0x9560088b408487 0x86a131c7730059 0x233c016421b8022 0x9ce18e802c84d3) (w 0xb2143c9f30059 0x1bc401642899646 0xa36008895e8517 0xb7214dcca50059))) (q (q (w 0x44367429f8022 0x77e22281de8547 0x230a152c445153d 0x111469242a7888a) (w 0xaae2228d348553 0x244a15bc9150059 0x11140e142b9888a 0x76008801c8387)) (q (w 0x1fea005c0110015 0x4442d42c1888a 0xb162228ce08587 0xb2164c76b0059) (w 0x41401642cb999a 0x59e0b3802c820b 0x7ca169c011110d 0x440e441f38022)))) (q (q (q (w 0x4403841c9888a 0x86010802c80e3 0x1ee216cc3530059 0x111460d42dd888a) (w 0xa5614a802c85cb 0xb2065c0cb0059 0x4402a415782ae 0xb9e3b1802c80ab)) (q (w 0xb2174c3550059 0x99401641138226 0xbbe495802c84cb 0xb20aec15d0059) (w 0x440bf41018202 0x44222805082ff 0xa16222828480a3 0x3aa179c011074d))) (q (q (w 0x4405640eb8022 0x7560ea802c815b 0xb202fc05f0059 0x1274016410b8216) (w 0x44222888285eb 0x106020802c85f3 0x4622280110099 0x232026c0530059)) (q (w 0x2540164053888a 0xb608f802c811b 0x25635d89210d01 0x8a208fc48f0451) (w 0x435a430587f6 0x101c019430b8cfe 0x54c0a680028067 0x54e4488228829b)))))))) (q (q (q (q (q (q (w 0xc4e28a8409011d 0x17fc04780010bd9 0x3c09a8608863b 0x18741f885a0826b) (w 0x170417443258c52 0x29c03942d985b2 0x274420b8a5680e7 0x24ca12bc09304ae)) (q (w 0x542194c24f051e 0xa5c0af432b8922 0xcb6556837282bf 0x2dd2035c06b0c5d) (w 0xcce21487530152 0x13ea111c82f0445 0x11c310416182c2 0x16dc03a8684808f))) (q (q (w 0xcf60ee82008677 0x188a088c0a70221 0x4460988111180e 0xcfe2c680990b59) (w 0x262a1a1c4110681 0xe2c0364351971e 0x2de45da406d848e 0x173405485be86a7)) (q (w 0xe240364355800e 0xd665bf865280db 0x1bb448d819104d5 0x8920aac155029e) (w 0x1b40da81af183a 0xc6c12882da80db 0x35407685fd058a 0x23c3c485eb036a)))) (q (q (q (w 0x19c2dd40ed805e 0x67a076c5f301da 0x20a402980a303ba 0x17f40d4886d0ab6) (w 0x19c03e80d50396 0xaf407685bb0f12 0xbc04785e30be6 0x1f9c46a40538862)) (q (w 0x6460bc8adc81db 0x3b606b841901da 0x31607183410189 0x14e02980ed0639) (w 0x38e0a188350c61 0x19ea0cfc4050451 0x319c39f41a9866a 0x1d041988bbc844b))) (q (q (w 0xbac13b86a3099a 0x1d6434c867b0002 0x1434013860d04d2 0x30c1c78389001e) (w 0x67a162c0c70192 0x1c0c34c877d054a 0xe2c06380c30192 0xe241c7826905ba)) (q (w 0x67c14f808e833f 0x3240638759058a 0xe241c782690186 0xb14114419f8d32) (w 0x28c1128c32853f 0x30c12380c9067e 0x18fc126824b018e 0xb1456281ff0b1a))))) (q (q (q (q (w 0x68c06180c9018e 0x58435142258f92 0x91c0ee81e503c6 0x1834112838d071e) (w 0x3240638ac5033e 0xb1418241618186 0x91e3818696844b 0xa7c20183ff011e)) (q (w 0xb6e162838b0712 0x10ec16683970451 0xe2c11282db0d36 0x58457d82c5071a) (w 0x324063819f031e 0x101434c41618186 0x123c0b2829e831f 0x63c093419f8efa))) (q (q (w 0xe24381877d091e 0x30c2ef82c50716 0x89633d80c9018e 0x30c2ef82c5024d) (w 0xa7e33d80c9018e 0x177216dc3130d31 0x1a84107831500e6 0x93416d829f0912)) (q (w 0x5843448ac50716 0x32406380c30bbe 0xe2413482250cf6 0x31742b54073871e) (w 0x10545fe813902b6 0x177c0b08689158a 0x183406480c70186 0x2a5c32a420f80e6)))) (q (q (q (w 0xfec207843b17fa 0xe341c580c70186 0x896162820f011e 0x9dc4aa89910b59) (w 0xd3434c83351206 0x2b140b086890cf6 0x32406380c30bbe 0xb9e1e082e6853f)) (q (w 0xb4402b829f0ca9 0x10ec5fe813902d6 0x1834106838d0716 0x32406380c300e6) (w 0x31c0cf4057841e 0x79417380c90186 0x31c06480c3158a 0x1a64162808f0c1a))) (q (q (w 0x89402b851b0822 0x30c2ef8073041e 0x23a02bc0c70192 0x19a2039c2c5051a) (w 0xb14114819f8922 0x704115420d82ca 0x9341c78389041a 0x91c16d405780ae)) (q (w 0x15c1c58389031e 0x1ce248807280af 0xff40d581510c19 0x54602b869b0d32) (w 0xe240a8848f048d 0x19a20a8c1ab0716 0x6ac34c815100e6 0x2b9c33d40738c1a)))))) (q (q (q (q (q (w 0x15c34d81610d12 0x2b1403985df03ca 0x183406380c90186 0x67c13440738d32) (w 0x546039838f0712 0x63e03984cd0e81 0xcc40c781a90bbd 0x32406381610d12)) (q (w 0x61437f419f8186 0x31c06180c9062a 0xd5c32a418582c2 0x5940b08689058a) (w 0x5460a880570d36 0x177c0f483e30d31 0x92c2d6834f031e 0x3240618ac5049a))) (q (q (w 0x15c34d8161018e 0x6141214057833e 0x15c055856b0152 0x1cc0cf867b02a2) (w 0x32456281610d12 0x15e01780c70186 0x1802039c16302bd 0x8a2054c0e30286)) (q (w 0x2ecc3a140c38e2e 0xe601c862e818f 0x32624981e10c4d 0xbc412282fb109d) (w 0x68c0d040e3943e 0x5462e081768287 0x57e33f8aa90485 0x1caa0b0c057049d)))) (q (q (q (w 0x15c36d416580ae 0x61602b884482ef 0x266a0c7c05705d9 0x15c001419f80ae) (w 0x6a602b8a3e8007 0xdfa0d5c05707e9 0x15c1a541e180ae 0x83e02b8b3a841b)) (q (w 0xd12112c057126d 0x15c419424580ae 0x92e02b82ca848f 0x8fa126c05704bd) (w 0x15c033423f80ae 0x93e02b8bac80cf 0xbba12fc05717fd 0x15c04f426980ae))) (q (q (w 0x66602b8198813f 0x9aa0c4c0570311 0x15c0a4426b80ae 0x6602b80188293) (w 0x132146c057194d 0x15c069404d80ae 0x10602b804081a7 0x69a016c0570059)) (q (w 0x15c08c41a780ae 0x53602b814c8233 0xca212bc05704ad 0x15c196429f80ae) (w 0xb2e02b8350858b 0xf6202bc05702a9 0x5841bd82610f2e 0x18f425482fd020a))))) (q (q (q (w 0xf7c007868d038e 0x55614d82890522 0x4445ef81e3075d 0x182c007802f0c46) (w 0x89c1cf839b0b56 0x1a3c06f820d02c2 0x18f40aa83bd0786 0xa24148860b0382)) (q (w 0x7045d240df8536 0x46608c837082ab 0x18c20a9c07b02a5 0x124c0044161819e) (w 0x6fc31381bd041b 0x16fa0dec4c9081e 0x83431341bf98ce 0xa5c192883084c3))) (q (q (w 0x70402384c90372 0xa5c07a83250c62 0x6e4198881c8373 0x6e612d85a104ee) (w 0xfaa075c11701d5 0xbfa12dc00f005e 0x2b940b342919142 0xa1406742db8226)) (q (w 0xbc03d86f50832 0x1824175832e85cf 0x1bc30885c105b6 0x1bd442e82e70526) (w 0xbc007800900f6 0x5b7 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8389353535),(1,98967590600843),(3,9664806928),(4,1523798),(5,136354878144609),(6,8265073695707525283873),(7,516155),(8,66528171900990),(9,704545),(11,16711639219),(12,76473413541197257288949905),(14,136355549855841),(15,136904768463029),(16,12550291534),(17,1139547611097399374),(19,639039),(22,75264524642104469267742834),(23,193),(24,15502671918),(25,4612235522460294537295),(26,136351992471672),(28,74960484915330946817327151),(29,72846267147479043204989104),(32,1085494516138762354),(34,123708951314577),(35,864776894657552411),(38,76473745609629226134683762),(39,4612235507614672707613),(40,63229301284926),(41,1040434329803448366),(42,9298194954326090104894),(43,9187564043225642967215),(47,75567051303468897700298866),(48,12685058214),(49,139103321940141),(50,15638249671),(51,139100771647627),(53,9150593972439249518625),(54,9187550532426089832620),(56,1134960438250438688),(57,13892501614),(61,12885426239),(65,127008761233583),(66,132502896582795),(67,1121528813870252208),(68,1116994966531817529),(69,15436030049),(70,9335174013065318703218),(71,11677450286),(72,16845856882),(74,76171181577333509076820000),(77,1139547610023633080),(78,85771571175457),(79,72846562326917117671702722),(80,138554438533235),(82,123158188392481),(84,1135012671697158205),(85,113812004118673),(86,549504032906395695),(87,13020487818),(88,13020520586),(89,13020586122),(90,1859722),(91,1035933479089356863),(92,74962256325246109491937418),(93,13020536970),(94,132506252238926),(96,1080969475833340048),(97,1135009368598495294),(98,623997044324505296463363424371),(99,76171476756746291688898592),(100,5111761500859396944667098388750368),(101,102815813943410),(103,16980492402),(105,74962293196215707743305896),(108,1121528813870227632),(109,16108011631),(111,626472924034078101502002348128),(112,13423141001),(113,136905305669843),(114,9335174029008237379698),(116,9335178538107167719538),(117,8855473050373008637999),(118,127006143799411),(119,1908873),(120,12483272827),(127,626473226745130338876258680988),(128,846779545961201778),(129,1135030815048302737),(130,1139547610090733682),(131,136354877866095),(133,1139547609688113266),(136,123158188490785),(137,1139547609687761010),(138,56219662807058773520629792),(140,76473339781259604524662991),(141,76473745672688416541237442),(143,549502383840616510),(145,131951932612720),(146,76170591209447962200899616),(147,563014831990071358),(148,131953945960560),(149,549504031027347503),(150,9150670554527931424966),(152,123158187483160),(153,13087408144),(154,16912957503),(157,9298239982625782726720),(158,355820107844632593),(161,11946737721),(162,4169256928723025199151),(163,8892402623948336414896),(164,1013424278791012509),(165,8855364976076176875535),(166,810745251450986635),(168,1099004767009914994),(169,8486430120990936580160),(170,139103724494962),(171,12617998450),(172,8855364961782727139375),(174,9335178522162302787698),(175,1134965386723917856),(176,1071962272752877632),(177,123),(178,1139534415615557826),(179,1139547610090717298),(180,8744265651027836411951),(182,9150666048179390709904),(183,12148170866),(184,837755296960430113),(185,136905640812658),(186,74960263545384967711875098),(187,74962256325246109491986630),(188,1859699),(189,134705409581170),(190,12550824050),(191,549504032906371119),(192,124808731189362),(193,563003285641101341),(194,1085491219483205826),(195,8781695141208057848014),(196,8781663610511900139662),(197,138003944464498),(199,1121520016837673154),(200,1071983718732972147),(201,1121528813870252205),(203,138005152817266),(204,1121520015293784209),(207,9298280541963484373200),(210,436899196600541213),(211,9187564039927443767453),(212,76171514199754417685233858),(213,1139547610023592130),(214,4464643552723061112888),(216,9187555036026388283559),(217,53332220182560),(219,53332488683552),(220,3894608915651711632163347192307759),(221,136352462536842),(222,69520318587436483108888623),(223,105563653546048),(224,16980598898),(225,837770697506103411),(226,531481386784841807),(227,139104933027954),(228,549502383840485438),(229,136901748523174),(230,136904298848457),(231,5276264236777292029994),(232,932347938948300939),(234,9261130278809323151424),(235,75264524673637914204815533),(236,75264524673637914204971184),(239,16643973235),(240,9187491977934554128578),(243,1130536013192208592),(245,623994323613987603633131610144),(246,69516998119449023671033870),(247,1728627),(248,508967238280806448),(249,549495785227149374),(250,1139535512979595432),(252,563017030879117372),(253,138555310948467),(254,136905641074802),(255,292768064666533920),(256,292766965087731744),(257,105561103163456),(258,864758206583922735),(259,1116998268691046464),(260,1139542662221308018),(261,698111272918720540),(262,12483223655),(263,1013426478418247825),(264,124258908332146),(265,1080987069696835665),(266,12885418031),(267,15973441650),(268,1126036810134626418),(269,292766964886405167),(270,1139540463198052466),(271,69822623928387930327318560),(272,7600923335263932358715),(273,837745404912975931),(274,102816351092904),(275,1126024166489366642),(276,67078129041470),(277,1126034062429552754),(278,1126024166220931186),(279,1130536011514323058),(280,132505715466441),(285,16040878255),(287,1013430876666085521),(288,4353949571983558238287),(289,436899747497443360),(290,1121520016233611421),(291,1013431425616593053),(293,1125998874433224818),(294,1139534415279964305),(295,98967926169768),(298,508963937866612783),(299,995414828620832923),(300,1130499725147291790),(301,16107044927),(302,8781686121363144261832),(303,98967590600871),(304,1035933479894704192),(305,1139547610090455154),(306,8781690619463871045746),(307,136903225057464),(308,9335173996571838972018),(309,9187564043223227007144),(310,9187564047073933918377),(312,508942496047685664),(313,103366643761266),(316,131956428636249),(317,8486511148949247336539),(318,76171181937644017308524576),(319,47153420190272548759887888),(320,1035951066443358295),(321,126457730162826),(322,127005338001471),(323,102816686588018),(324,1139547610761625714),(325,134154512982130),(326,1121528813467697346),(328,9150422786721316331578),(329,102266326695994),(330,9187564043226246914162),(332,1071983720075149375),(333,1139547609687883890),(334,1139543211977072834),(335,66498742439654143762342042),(336,35969601818099635010002958),(337,292764765259038737),(338,15436013683),(339,85769893863452),(340,136354877857907),(341,1035941171979771982),(342,136904701657257),(345,130855776837774),(347,1139547610090504306),(348,1040433780853383283),(349,37783101309056311812956207),(350,139104396042427),(352,8781690634856966725747),(353,436899746691678225),(354,1013428677307285661),(356,102815746965618),(357,8781699616766715854990),(361,292764765258981393),(362,1121528813870399654),(363,623997344747949569275357003930),(364,136905372377202),(365,9335173999870910726207),(366,1007731),(370,9298280537012527595635),(371,139103724585023),(372,136904365744242),(376,1736915),(377,549504033309048879),(378,137454121607282),(379,8781686126311013736652),(380,64878904459326),(383,56630755123263),(384,1080943082922844193),(385,76167639856523349068546080),(387,544992185599647769),(389,16912302143),(390,9298167932728326193248),(391,130855843946574),(392,9187491977384999534737),(393,11677851755),(398,16912859182),(399,3947959048583220944910),(405,63229301284923),(407,481935193411149850),(409,8265006138414580326433),(413,1116978477548396571),(414,851216067660742688),(417,9187564043226314383566),(420,1121528813870096557),(425,1117015860608458839),(426,1008911879312064545),(428,123159127466062),(429,481935743771074586),(432,127008761299119),(438,9150666051479267565736),(449,136905372786883),(451,1080969473349263407),(458,13892796462),(477,563012083009585200),(489,76171181937670412097519674),(493,486447588594638895),(497,563012083009683516),(500,9298244511517264969931),(504,4612167953620597694493),(529,16107815023),(618,508960090113040416),(651,1121523314097250473),(668,833228057832972320),(669,11745312907),(672,15436169318),(674,136355885326525),(681,16107257968),(701,1130520),(733,11678072878),(734,12483379258),(735,12886032448),(736,1884387),(737,13825556558),(741,1130586),(742,15033516128),(745,16644128888),(746,1130602),(750,563003285842886688),(751,1135006073687965820),(866,13825335343),(870,131956831797359),(873,1121530463808970936),(884,1523835),(885,16644882551),(886,1121528813870317752),(887,9298239979325233831994),(890,102266258858047),(891,12550627356),(893,15436726383),(897,127558852821167),(900,132506252411087),(902,1130582),(903,138548062683182),(907,16912957563),(912,16912564348),(921,9297780563230612717600),(929,138555109113975),(930,9150666055327893946506),(932,132506655146153),(933,136354475204704),(935,13893066891),(937,123157785567328),(939,131956832059503),(941,136351925067834),(943,16980492475),(944,8121040985),(948,12550627418),(954,475412501027287136226008105008),(955,76473745654665222408388792),(957,132502896591017),(959,1071983169044177035),(962,9334926302440758395018),(964,105564793724952),(972,8781686120812851085450),(974,127005338452110),(980,8486340029205837258813),(984,927847083804196911),(990,9187519003930163273897),(998,16107552879),(1000,123152752181295),(1001,123156980162656),(1002,138553498763357),(1005,3948067152569081397327),(1007,7084382987553988771984),(1008,9187564043226247192749),(1012,1126002723596443802),(1014,1085498366039531569),(1018,8781487944834846146698),(1019,5050916748227246654317405447618592),(1025,8265069192107898028065),(1026,4058576456583313965070),(1028,85767947296801),(1038,414381198463688733),(1039,131955220668463),(1041,1085491220020134095),(1042,13892706350),(1043,1035951073422860384),(1045,105560230600737),(1046,1080943079768596527),(1047,12483379323),(1055,43525941669562376266309664),(1057,7600923328665922953231),(1060,1008911881324986431),(1078,10335953035),(1087,15101296841),(1092,13892796561),(1100,14564311239),(1103,36876480731318336772235290),(1104,136351924822074),(1113,106665178685611),(1115,481939042305957930),(1122,8597218680074145185934),(1123,549504033309073455),(1124,481918149437284378),(1131,1135039612752502985),(1134,13892821131),(1136,126455716888743),(1144,545000431936913433),(1145,136905574113449),(1151,124806650757288),(1165,1121530463808970968),(1177,990908476791406732),(1181,8781523974182225133723),(1200,436899197137412125),(1201,4612122903329330561056),(1204,9224214307853307166858),(1207,8375384821547146109007),(1208,120956816359563),(1212,16779190503),(1214,1071971074416672966),(1216,16779108559),(1230,562999986166915101),(1233,8781686121363144245387),(1240,109409326530647),(1248,1022375945392742442),(1250,1080981022584717456),(1255,436899197540114461),(1277,4612194978517702271008),(1284,139104932921525),(1293,4612122903329330552849),(1295,1777875),(1300,1135039612752437449),(1301,131956831346800),(1304,9335174029561080512725),(1323,15436816583),(1325,123709823770769),(1342,1126002722589696154),(1343,35667554925223303646330918),(1344,8781487944834846253198),(1345,4612194960923368357905),(1347,1071963375687286922),(1348,13893132463),(1350,67707557569739948162424879),(1360,1080962878159519856),(1361,136349106495504),(1362,106664977285258),(1364,138545579434077),(1365,1085493967926673583),(1376,4612194984015260295197),(1380,1116978477884440669),(1386,1085474174569652390),(1387,105565666893888),(1390,1071983720075477158),(1392,1071958978312134825),(1393,34760196392146287500435482),(1394,1810643),(1399,138553566240924),(1401,126454307151900),(1413,11745222672),(1420,4612194984014454841361),(1421,16175194339),(1428,932353986262057098),(1457,75868581678501767857897666),(1462,136348703596631),(1463,13020627082),(1467,136354474958935),(1468,16644833369),(1474,123152416579671),(1477,1071953480082833547),(1482,508942495779250208),(1483,123155033882652),(1485,837755300987248698),(1486,292188609947429303471884066854),(1490,16779108527),(1495,15034163405),(1496,14161338506),(1497,562985691509030944),(1498,63228026224727),(1499,517963990832963654),(1514,4612194984014454988817),(1533,127005942497455),(1537,9298194954321929101383),(1543,11745337483),(1544,114358941212808),(1550,136904432885932),(1555,927840490828922958),(1557,15435948079),(1569,12483256435),(1575,113262180917326),(1585,11745312913),(1587,10537279627),(1592,123709555335313),(1595,11745222742),(1599,15436013674),(1614,4169256928722756698144),(1623,126451824091242),(1627,4612194960923368480800),(1628,136353267245134),(1631,37783101309053013278023727),(1642,132506252443793),(1653,138546787393625),(1658,106664977211547),(1659,15436013658),(1660,138553901154423),(1662,16643973210),(1663,136349911801884),(1667,136355548946544),(1675,4612194984015662800913)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577738 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1704304889f056d 0xa4c173806f0c22 0x1ec37a80270a1a 0x6bc017800f0012) (w 0xbfc30742b785b6 0x22842de80250f3a 0x1ec37a82930012 0xa4c049802f001e)) (q (w 0x3c017807b0dea 0x6b2049c135056e 0x144400786170112 0x412044c02f00f6) (w 0xb9c09a41ad8412 0x70c04681348527 0x1ec37a8093036a 0xa44004408d805e))) (q (q (w 0x2140584135801e 0x3c04986030ef6 0x216017807b0dea 0x1bd420c80890c1d) (w 0xbc0da88a100f6 0x96c570800f0126 0xbc03d86f50126 0x183c04681348113)) (q (w 0x4d2046c00f0526 0x214007860f01c6 0x60414c400f811a 0x3c20c8bfb0572) (w 0x34404680850112 0xbc03d86f50126 0x1ee033831c801f 0x5f41438bfb01aa)))) (q (q (q (w 0x3c11b8b6f042a 0x16ea042c1ef005e 0x85402980bf00f6 0x1ee142800f005e) (w 0x65453e80fb04bd 0x3542dd815700fa 0x5f4143809117f6 0x854042807b0516)) (q (w 0x17da03dc00f005e 0x94c28a851114fe 0xbc10a85f50bd6 0x216066802700f6) (w 0x72c2fe88f10f11 0x94c0078511010a 0xbc10a85f50bd6 0x2da042c02700f6))) (q (q (w 0x216042807b005e 0x15042ea8b9d0421 0x14542888bb10e1a 0x3c2e080cd004e) (w 0x29fc356408980f6 0x144400086751806 0x23601382970a2a 0x23433e8b9d0cc5)) (q (w 0x3f403382c90616 0x9c28a85110112 0x344066807b001e 0xcbc3224089810a) (w 0x1c345b7821105d6 0x1f43b480b51762 0x226007808900de 0x1c342bd83070a81))))) (q (q (q (q (w 0x72c03d807d006a 0x18ea01ac089001e 0x2cc3868b6d176a 0x68400782870396) (w 0x21401a853b0112 0x133412082f4806b 0x2d43b480010e42 0x3c03e80270a22)) (q (w 0x18c571884880f7 0xc742f6859d00a6 0x1e403782150bea 0x21603d802f001e) (w 0xa5c05a83610a81 0x214007807d004e 0x2d417a407b80f6 0x3c03e807b0122))) (q (q (w 0x1ee007807d0e1a 0x66c459825903b5 0x18dc03d800f033a 0xbc01a82150bd6) (w 0xbc10a85eb18ee 0x3c07e80ca810b 0xdf445b85ca8113 0x3cc01385d50a82)) (q (w 0x22400780fd01da 0x600085ca8113 0x1444046c1c50be9 0x1e2418d8215004e) (w 0x17b2049c085005e 0x17dc01382f51382 0x14c007802f042a 0xc0da85fd0126)))) (q (q (q (w 0x146c3f485bb01f6 0x3cc03d800f042a 0x992049c02f006a 0x2443f480031362) (w 0x21403d851100a6 0x3c07d8093006a 0x234044802f042a 0x21401385110636)) (q (w 0x22401782150f12 0x6d40d78002804f 0x85407d80270bfa 0x22401a800f005e) (w 0x22401782150b76 0x76c266831c804f 0x66c007802f042a 0x21601a807b004e))) (q (q (w 0x9c01a819b03b5 0x1c3a03dc07b001e 0x12401782150002 0x1ec28d84cd026e) (w 0x6740078027010a 0x3e0f98001806a 0x1bec013c0010451 0x1ee0008126806b)) (q (w 0x6ca042c2810cd5 0x22600082290542 0x9a046c0010391 0x108c013409381b6) (w 0x14600080508163 0x47205bc1c101d1 0x40ff40bf8002 0x33600087f68197)))))) (q (q (q (q (q (w 0x3272047c001011d 0x410f40db8002 0x156000805481d3 0x2b2076c00105e5) (w 0x417c40ad8002 0x476000812a81f7 0x42093c0010289 0x408f40118002)) (q (w 0x30e00080c2823f 0x9a000c00101d5 0x2445d240eb82c6 0x4d60e0815c8257) (w 0x6fa09bc09105e9 0x10440ec4145805e 0x6560d3828c82bb 0x75a0d0c02f0375))) (q (q (w 0x123401341a78822 0x46620b81188377 0x9a0dfc02f0e89 0x124c01341c39456) (w 0x7260468008838b 0x9a0ebc2a5004d 0x1ba401341d99886 0x9541c980be83df)) (q (w 0x32e0d180ca817f 0x23c09e886d0aed 0x1f40ed80f301fa 0x5f404880210e42) (w 0xdd20f9c02f0c62 0x1b1401341898312 0x856007862683ff 0x87e2e184010aa5)))) (q (q (q (w 0x1c32111c2230b79 0x9c114c5410926 0x94e40f80268483 0x1682058c6e90161) (w 0x25e04e855f012e 0x5212ac1b90c51 0x5602d805d01ce 0x1762ae80a30c01)) (q (w 0x23a073c12f011d 0xbc415412f82b6 0x47e16e811e82b7 0x23a0a7c14f011d) (w 0x77c07d40f781ee 0x96e28b808e84b3 0x49a132c1df004d 0x100455041278346))) (q (q (w 0xdb2140cc2704d6 0x3c30242858582 0x104406780c28523 0xa4e18b80088187) (w 0x472142c285011d 0x47430e4299891a 0x20e041808e823b 0xa63ce80290fe9)) (q (w 0x42150c419011d 0x313c01342b78812 0xb0620b80ce8573 0x41e3558107023d) (w 0x1f7a08fc415011d 0xd0c04386ed00ae 0xef42088187034e 0x1044136802c80af))))) (q (q (q (q (w 0x2a4066830c805b 0x5e438140cd8faa 0x69e09e856c830f 0x22136c5c102cd) (w 0x100434741c5838a 0x8cc0bb42db8ca6 0x1f4a0bbc239047a 0x24a0adc31302b6)) (q (w 0x345c2ae423d8dd2 0xbae19a82c285cf 0x23a05cc0b50171 0x45c0b540d181a2) (w 0x3f607e808e82d7 0x1b3206bc0d7011d 0x12404742ed822e 0x10e021808e8093))) (q (q (w 0x1072090c121011d 0x106c04742ef822e 0x3e607c808e85e7 0x1f7a17ac1170f99) (w 0x8ec04742f9822e 0xbee543808e8477 0x23a17eca89011d 0x2b5404742ff9276)) (q (w 0xc1e585808e860b 0x23a185cb8b011d 0x1e74047430d9556 0xa0e141808e8627) (w 0x23a18bc8c5011d 0x14ec047431b8ef6 0xc9608b8784863b 0x25a2194c11711c1)))) (q (q (q (w 0x1ef4047432d822e 0xcfe631808e865f 0x23a1a0cb29011d 0x744047412b8256) (w 0xd0e5fd808e83a3 0x23a080c1170201 0x303c047434586c2 0x106020808e8697)) (q (w 0x23a1a6c8b3011d 0x53404742cb8596 0xd3e540808e829b 0x23a0aac155011d) (w 0x45c0ad4187830e 0xa6014808e822f 0x2b72047c2910c1d 0xf405f415b91fe))) (q (q (w 0xa461998026817f 0x78616281e10489 0x9a042c0850bb9 0x5a414442c585ea) (w 0x21fa0b4c27103ba 0x5b604e816d068e 0xa262bb80a30b31 0xcce2c980990b65)) (q (w 0x15fa1a8c0ad0d65 0x4bc0a3405d80ba 0x1642097c11f05be 0x1c20a3c56f0146) (w 0x2bc16a4071856a 0xd3c1ca42df816a 0xa0c3bf831c86af 0x20941ab431d85e6))))))) (q (q (q (q (q (q (w 0xc76179831d01ae 0xd0617987990681 0xa121abc33903f1 0xb340c4428582f2) (w 0xc740b180008313 0xd765cb80a48003 0xd7e18e8c2b00e5 0x23740d043618dd6)) (q (w 0xa4c12183370b62 0xc7415b867f0c8a 0xade0b1831d06a2 0xadc3e880110d25) (w 0xc72008c1df063a 0xa4c0af42b7858a 0x12c4d882b082bf 0x33c056815e8527))) (q (q (w 0xd840b18417063a 0x1f44013415f8022 0xac40af83508563 0x17720afc163063a) (w 0x33c3a18cfd16f2 0x105c008815f0e96 0x58c15b401186c2 0x2b6056861082bf)) (q (w 0x9c2048bb70cfd 0xc9c124897d04a2 0x46418a82310012 0x57c166851d03f6) (w 0x58c0088417063a 0x5fc314411986c2 0x9d4022883e82ff 0x19fc2d886b5009e)))) (q (q (q (w 0x2b40bf80270812 0xb3405e88d70292 0x58c08c80cf02be 0x105c18e8297005e) (w 0x22027c01106c2 0x46602780ad891a 0x77c0a080cf018d 0x2eca063c4170d72)) (q (w 0x79456481f90fda 0x33c11787430292 0x31c166851d03be 0x46430b862f0c96) (w 0xbc008804f0a0e 0x461b08417063a 0x3600681450221 0x13e20b88dd0171))) (q (q (w 0x6fc0d082d1061d 0xa5c08888dd06aa 0x6ec00940b9882e 0x4418e82f502c6) (w 0x16dc04c8596818f 0x5dc02780c70c5e 0xd840088417005e 0x62402581a0809f)) (q (w 0x4405c804f017a 0xa5c0178361082e 0x13e17681ee8023 0x2660e0822d1461) (w 0x2e650f8ae50215 0x70410485c10455 0x42e16080c7838e 0x4a08cc0a904e1))))) (q (q (q (q (w 0x2640824177811a 0xde01b82ae8133 0x64c1a4811b09f5 0xaba08dc25f07de) (w 0xdc402417f87d2 0x364163813907d2 0x201bc3bd0826 0x26400840d9854a)) (q (w 0x401782608133 0x4106860e8313 0x79413d83e2837f 0x31fc67c8cf70926) (w 0x2640df80091456 0x62400080d90b82 0x26624880088003 0x105c067818982be))) (q (q (w 0x9f42de40018002 0x11c46441bf805e 0x345c2af81450152 0x18ac31486230c62) (w 0xc74000802f0c02 0xcd463383d2808f 0x1864308860905ce 0xc0a0fcc31d005e)) (q (w 0x33ac4e785b918ce 0x5040fc8bb30d0e 0xc240c141f9863a 0x20b463385b312c2) (w 0x184c34086bb12c6 0x7ac004831d03f2 0x40df815f008e 0x2ebc17b4001863a)))) (q (q (q (w 0x8c18a81b3056a 0x42098011052e 0x282404f811a808f 0xef41c182d5055a) (w 0x33c1188179008e 0x420982970046 0x104c05040238022 0x1ea023c0230002)) (q (w 0x18c431086270926 0xb4450d856c80f7 0x33e430785411346 0xbc03d835f0926) (w 0x30ac209851d045e 0x8c0238009063a 0xe0c16f40478002 0x1c4209817e80f7))) (q (q (w 0xef4011807b0096 0x4400080470012 0x1a2c106835e8047 0x2a3404340478046) (w 0x7f4369404b8272 0xdc10d81a90346 0x234067869503ca 0x3d402380090096)) (q (w 0x18f4311868d0fa2 0x420980230c16 0x44374831d005e 0x2406481ee8003) (w 0xbc17680d90216 0x8e0008011063a 0x2a9201bc2a506bd 0xfa44118329094e)))))) (q (q (q (q (q (w 0x9744d18b630076 0xdc28e80cf045e 0x8c20980bd059a 0x44000831d052e) (w 0x168405483568047 0x18a431081e107c2 0xbc30d862b0c62 0xf4a01bc0110dd2)) (q (w 0x180c30c81e11736 0x62420b80cf005e 0xee00880010046 0x78405480e9006d) (w 0x8c20b8189019e 0x11e01780110002 0x2ecc13a80451059 0x1aec34085b3133a))) (q (q (w 0xdc18e81e1008e 0x8c20b8189019e 0x11e01d80010022 0xacc0a080f5039d) (w 0xec02386470c8a 0x57c28780cf006e 0x105c000831d0312 0x79c66a403b8046)) (q (w 0x5e4156851d02d6 0xef420b831d005e 0x416680870fc2 0x11e01d80110046) (w 0x3744bc819705a9 0x335417c816b0da6 0x21c023802d013e 0x2f416683bd0fc2)))) (q (q (q (w 0x8c20b81cd0076 0xc7414b802f0002 0x82c44440018022 0x20446e83550b9a) (w 0x272006c111001a 0xda011c1e10206 0x400681890216 0x15ea016c011005e)) (q (w 0x11409980378146 0xb40118005046a 0xbc00681890216 0x2d8a011c0010022) (w 0xa3428e8323033e 0x2f4166829d0e12 0x400680230826 0x601782970022))) (q (q (w 0x722006c2a10509 0x4637480010846 0xbc30282210401 0x1ba40a940238002) (w 0xc431380090926 0x1862016c001005e 0x135465c403b822a 0x440aa801c808b)) (q (w 0x2ddc0228026808f 0x421180470e2e 0x2e413640458012 0x33dc4fd8656808f) (w 0x411e849319f2 0x4402280470012 0x17c44c825a808f 0x5ec0c5824f0596))))) (q (q (q (q (w 0x30741a1816f0302 0x124185831301f2 0xa8406b8add016a 0x402280470097) (w 0x412940458022 0x18740de8620808f 0x114000802f0c02 0x195c24980ec80bf)) (q (w 0x183a038c6e90002 0x11c2498cf91766 0x17c0a0807102d2 0x44004801d0dd2) (w 0x210c18f401d808a 0x11e0dc8145070e 0x180430e86290c42 0x9a202fc001005e))) (q (q (w 0x71c089813511e6 0x18140118cb70cc2 0x1802011c1410002 0xbc000861d008e) (w 0x11400880478c52 0x1c60178621005e 0x207c65c80010571 0x2ddc26a40878002)) (q (w 0x21e0228009010e 0x8c1988359036d 0x1c4008801d0002 0xea00ec087008a) (w 0x32dc675402382d2 0x74011816909aa 0x440228071010e 0x108c37481c2803b)))) (q (q (q (w 0x252011c01d0002 0x8c15080cf04f2 0x4400e802f0c56 0x84c0a580888047) (w 0x1ba4000881f0cb6 0x8e00e80230012 0x9dc0d281230b65 0x184c01186810d5e)) (q (w 0x7600e80010cb6 0xb6c3a981c50d15 0x492011c01d0002 0x17341858139019e) (w 0x188c30582a101ae 0x8c008801d005e 0x743a982c48077 0x11600e874b0076))) (q (q (w 0xbc311833d01bd 0x4465b86950c16 0xec0a080230c16 0xbc00e86230d1e) (w 0xc2c2a9401d808a 0xee15281ee8047 0x682022c0010eae 0x2a0c13f40718696)) (q (w 0x226375823c810f 0x2bbc02c80e101cd 0x12419f801b004a 0x15043ed800880b3) (w 0xad42ea85cb0b86 0x236000834b048a 0x4ec05480cb16dd 0x114017808d018e)))))))) (q (q (q (q (q (q (q (w 0x4ea04ac01d0112 0x16204fc02f0dde 0x21c5154059829a 0x31fc67c84930cae) (w 0x170417480590012 0x31c04f802f0276 0x22411e808d0002 0x16604a801d008a)) (q (w 0x8f402c80050451 0x1bac027c04f00b3 0x189c3d48270810f 0x6640048a2b0926) (w 0x21c0278059005e 0xafc05f4087803a 0x4302860f0aba 0x25401e81ec812b))) (q (q (w 0x1d5c02c802f070e 0x83432b80870ada 0x8343538001009e 0x20bc463404f809e) (w 0x1430d86470452 0x13e0178059009e 0xa8419f8043069d 0x21e027805981ae)) (q (w 0x2b72006c00d009d 0xa84000834b016a 0x4058409581ae 0x28612a8620813f) (w 0x2a0c3a140b1828a 0x34067875b1546 0xa8404f8031010e 0x3604f8d07009e)))) (q (q (q (w 0xbc10380470c41 0x33fa023c09f001a 0x1d0c0ee81e30032 0x11c3ad8cb704e2) (w 0x6600e809f001a 0x123401e831f0d65 0x2465c8aa3007b 0x11c0a0875b0032)) (q (w 0x341c006809f0002 0xa6c054400d813e 0x2a40b2802f03ba 0x941894019805e) (w 0x10e19f804300fe 0x50425681a301b5 0x134188813b03fa 0x340cc8043005e))) (q (q (w 0x11e027801d0022 0x640b282710275 0x11c1908323047e 0x13c01781990086) (w 0x66008801d001a 0x157c3148b190c61 0x10e000802f0c3a 0x99a023c0010095)) (q (w 0x9141b982470a72 0x44023804d0086 0x6400e804f001a 0xbc02680430232) (w 0x13c008800d008e 0x9a200cc01d0032 0xa6c1d288f300c2 0x71c06781650226))))) (q (q (q (q (w 0x14e45b74043820a 0x91c0a4829f00ee 0xc8c02f80430232 0x4402380190642) (w 0x34027801d005e 0x87443f80428023 0x207435d83df0662 0xc4c13b83f107b6)) (q (w 0xfc43680250d5e 0x1a0400485530922 0x27c02781990b66 0x196c00e8613001a) (w 0xaa00cc0110002 0x93c0878029069e 0x154c197815b0092 0xa8406b80230182))) (q (q (w 0x340278001005e 0x3600c8011003a 0xe1c0a5831f0d5d 0x184c32d8019001a) (w 0x36000802f0022 0x192c31b882f0375 0x460008005043e 0x7943264019801a)) (q (w 0x9c248827102ce 0x87c00c86e90012 0x186c30186470106 0x8e411b8233000a) (w 0x4017804f001a 0x6663381a0801b 0x6400ec02f0221 0x12440ec4023801a)))) (q (q (q (w 0x16440f8176804b 0x3404486e90002 0x1804058861c8053 0xae02c8001005e) (w 0xc9c1378c110341 0x10e1268209041e 0x1d0c19d8ac902e9 0x10c013848d1972)) (q (w 0xa401581711012 0x8c02c881f0dd2 0x22400980010032 0x12341484023801a) (w 0xbc401806b0802 0x8c00680130002 0xc4038809c8053 0x9601280128057))) (q (q (w 0x2240158001103e 0x9a021c023001a 0x28c2cb404781e2 0x11c024c48d1546) (w 0x10c02f816d0512 0x8c014802b103e 0x3400980010112 0xc0400c83328047)) (q (w 0x3401780230c56 0x514053835c8047 0x29409881110102 0x18aa021c02f0053) (w 0x83c02d40478666 0x12ac25680ef0642 0x83c57780148097 0x6c02581fd038e)))))) (q (q (q (q (q (w 0x6645b7803f10da 0x7f42528310802b 0x38c0cd81508037 0x10c02280150036) (w 0x83a00dc00d0046 0xfe12681ab0642 0x9400a81270275 0x16440f803f0152)) (q (w 0xbc0cc80470036 0x3401180430002 0xa3c67a8932802b 0x271413382e3048e) (w 0xc04315401b848a 0x51c1f081f0804b 0x17040d6805f0512 0xe1c3ab8245056a))) (q (q (w 0x40128045011a 0x5400680230086 0xbc02e4045805e 0x12440ac8094808f) (w 0x3400a80470026 0x1b2023c0450002 0x12e150834b0176 0x2ec05b83bb0bbd)) (q (w 0xeec144404d8166 0x51c0268971068e 0x11c025838700be 0x6d40d78069008a) (w 0xad44e282f10036 0xbc0128001048a 0x3400a80230086 0x27404b85808037)))) (q (q (q (w 0xbc00a801b0047 0x460088015801a 0x191200dc0050481 0xcac0b3864d197e) (w 0x8e431d801b0106 0x1ba43198233046e 0x4002821f0022 0x3400986030c8e)) (q (w 0xef40c3400d802a 0x1bec0ec4011801a 0x6e04585cc802b 0x5615480010029) (w 0x5400081790689 0x963628258802b 0x23a00ac0150002 0xdc18340458002))) (q (q (w 0xbc1a582fb0b7e 0x7600e800d023e 0x1bec00a80110075 0x4600a80010022) (w 0x3e2e1800f0a81 0x5600086c503dd 0xd2008c0990022 0x58201bc1630002)) (q (w 0x18a40de8033023e 0xbc300861d0c42 0xee0b1800d0002 0x3aa01bc6eb006d) (w 0xbac2ae40478d8a 0x1872025c6090c32 0x401786010142 0x13e19d8174809b))))) (q (q (q (q (w 0x4017811d0061 0x34208851d096a 0x7fc0384031806e 0x104428e84b50002) (w 0x10202cc037001a 0x16405480310196 0xdc2088011019e 0x4023802f001a)) (q (w 0xbc056862e8063 0x4fc01e40478062 0x2a8c0048cb90eb6 0xc400080710032) (w 0xce40ba403d808e 0x1d6c67f848d00ea 0x2465c874319fa 0x10440678031007a))) (q (q (w 0x440068001006e 0x200c24682048063 0x4017801900d6 0xc400e81630026) (w 0x76018802f0222 0xde009802f0071 0x1b1401b8049004d 0x4c00080710032)) (q (w 0xea01bc03102c6 0x4bc01586eb013a 0x340088031003a 0x5600a802b806e) (w 0x33f43ad848d009d 0x335400a83311972 0xdc015804d013a 0x40188013003a)))) (q (q (q (w 0xb0a00ac011001a 0x5144bc855f03aa 0xb4310804d037a 0xbc300861d0c46) (w 0x10c00680110002 0x69c633800e803b 0x35c182806c801f 0x114004402b8082)) (q (w 0x2e40b3402d8dd2 0x34633807a8063 0x402a4037802a 0x44006811f019e) (w 0x6d418282808073 0xe402080d70186 0x5400882d90002 0x89c0824039801a))) (q (q (w 0x71c06780ff1636 0x4416c802f0382 0xe201dc00d002a 0xe6374800103fe) (w 0x5400880010055 0x1a2a015c00d023e 0xac67b8cf9010a 0x47c06780090926)) (q (w 0xe400680110086 0x33c01b804a8057 0x182c302802d0822 0x4021800d0022) (w 0x33c58d8030805b 0xc600a8011001a 0x124c07a800f0cad 0x74374800918fe))))))) (q (q (q (q (q (q (w 0x4015802d0072 0x2ebc1708192801f 0x246c3698a2900da 0x25e401b8057032e) (w 0xbc018800f0822 0x3400880150002 0x195c1f8860e801f 0x31fc67c8af30926)) (q (w 0xe4000800919ee 0x334007802b8076 0x10c00e800f0076 0x3400a8001005e) (w 0x3c0ca802a801f 0x1d2200ec00d002a 0xa5413588f3032e 0x3c16c801d12f2))) (q (q (w 0x3e0068011002a 0x190c249840b0445 0x1400480010c66 0xa643254011801e) (w 0x2400883830106 0x8cc11c800d105e 0x40078633000a 0x2004c75f0003)) (q (w 0x1e4000400d80fa 0x462668000801f 0x200ac1db0001 0x244000401d83a6) (w 0xb60be80008057 0x2018c0f70001 0x7dc000403781fa 0xee3b480008073)))) (q (q (q (w 0x201ec2110001 0x2b5c0004041842e 0x11611280008087 0x2023c2730001) (w 0xa2c0004049850e 0x13619280008097 0x2027c6f70001 0x4a4000405585ae)) (q (w 0x166196800080af 0x202dc2bd0001 0x19c000405d8592 0x86010800080bf) (w 0x2033c1f50001 0x74400040698256 0x1b60e5800080d7 0x200bc0170001))) (q (q (w 0x18c000407182ae 0x1d6080800080c7 0x203bc1370001 0x2ac0004079869a) (w 0x1fe3a7800080fb 0x2029c0530001 0x344036400183e6 0x58c0494081836a)) (q (w 0x6e00d85d28107 0x170a042c08b020d 0xce006803b0066 0x21614b80850041) (w 0x21433b83530cc9 0x6a042c2970042 0x3aa005c00b001a 0x1bac042800b104e))))) (q (q (q (q (w 0x67400f82e48017 0x5c0358317003a 0x209400482fb00f2 0x2c2e0807705e6) (w 0x170403b82a5006a 0xa0c01a401b82c6 0x7600682a505ba 0x92c11d810d05fd)) (q (w 0x740158077008e 0x345b78079035e 0x2e00580810036 0x110200dc2a50105) (w 0xdc1a080650242 0x2c166812d05e6 0x79c52b8822803b 0x11040a78045002a))) (q (q (w 0x4b400e831b01a6 0x7600582cd05e6 0x4403180450029 0xde3758082803f) (w 0xd2023c00d0505 0x1bac0b18037003a 0xd60238034803b 0x47c020801d05ba)) (q (w 0x1da00ec6eb006e 0x7200dc5c10036 0xc5c1f44017802e 0xde412830d059a) (w 0x1dc023c2a501d5 0x146c01b86fb0b82 0x7c00b801b002a 0x2c00e80790102)))) (q (q (q (w 0x58c03b82a5006a 0x1dd4318400b8b82 0x56314862b0c3a 0xc418988250321) (w 0x2c06b82a100a6 0x1b2005c00b00d2 0x1b200bc1b501aa 0x2e5418a81a30362)) (q (w 0x9a00dc66509aa 0xfb4221401d8406 0xc60288012803f 0x187a01ac117004d) (w 0x6e327866f0036 0x147201bc2ef0011 0x6e008800b0036 0x14400d80370015))) (q (q (w 0x19bc15d866c8037 0x80c33286750c9e 0x3ec00d800b0922 0x9c248870c8037) (w 0x146006803785ba 0x58c008898103ad 0xa9a029c01b0023 0xf8c2b281e900fa)) (q (w 0x19bc19a866d1a2e 0x80c33a86630cca 0x2c02980730922 0x6e00582f50036) (w 0x2c00d81170062 0x2c17a82dd04ca 0xc602d80468037 0x11e0eb84110189)))))) (q (q (q (q (q (w 0x6c01882dd02f2 0xc64399403184b2 0x15ec02685cd0b96 0xc403f800b0e1a) (w 0x32bc1ad867c8063 0xc2026c48f0556 0x2e14121403180a2 0x19b433f805b1552)) (q (w 0x102400d8c2b0fa2 0xd200dc00b0062 0x4c248800b05ba 0xda009c02f0036) (w 0x63a00dc00b0d8a 0xf2406e8185003e 0xbbc036809b0eee 0x2c0048017036a))) (q (q (w 0xb7402f82650013 0x7e009800b0d8a 0x19b433a8bd50ac9 0x9c248864f0cde) (w 0x1b1416e8387002a 0x1b1416e8179008e 0x21b400f82650016 0x2c36282dd0036)) (q (w 0x6e16e801c802b 0x198c3378ac10ce9 0x9c24882a70cda 0x5aa00dc2dd0036) (w 0x760ae87e10e92 0xb740bc801b03ae 0x78400580111112 0x7461540118026)))) (q (q (q (w 0x5e4005801105ea 0x964008c0131112 0x1d84149401b802a 0x19b435985d5059a) (w 0x6c1fd840905ea 0x2c00a801103be 0xca008c02f0026 0x1754390870d0922)) (q (w 0xb740068013007e 0x50c16940158022 0x10c057857b000e 0x4c0048063008a) (w 0x540058011001a 0x1c8456080568013 0xec02780430baa 0x13200ac011001a))) (q (q (w 0x1c8403d80330672 0x1bc01d804f0baa 0x2400a82dd001a 0x50c15140098022) (w 0x10c05980af000e 0x3c011800d0016 0x2401240078022 0x95a004c02f0016)) (q (w 0x1c6388a5b059e 0xbc00980090022 0xb405c80b6800f 0x25bc3104009800e) (w 0x18a4004800100ee 0x630e80070c56 0x44bc81630429 0x1874003802b0c3e))))) (q (q (q (q (w 0x58c0dd861e8003 0x2c3d880010c5e 0x9c5ca8d068003 0x354033400f881e) (w 0x3c0d1804900e2 0x58c00480770b82 0x1c01080010016 0x86450f84ae8013)) (q (w 0x124001839f02e6 0x1dc0158c1d002e 0x9c00c8aa28007 0x1041d2806100aa) (w 0x3cc084813d0006 0x3402e81630b82 0x2403b8071016a 0x103c01680010056))) (q (q (w 0xa400580070042 0x4f455180268007 0x1dc58d80408013 0xe0038003001f) (w 0xb41318c1d01c9 0x2a8c079813c8023 0x8fc006802700ba 0xbc40258545016a)) (q (w 0x82403a801100ee 0x4067806302c6 0x2c0038021081e 0xe402a40038006) (w 0x2d40c68c1d001a 0x14741d2804900e2 0x22008c02d0056 0x17402c80f310da)))) (q (q (q (w 0x84207802d0056 0x260b1800b000e 0x44004800d0169 0x1c00180770b82) (w 0x1c00740018002 0xa5c01040018002 0x601780070002 0x8dc00040038472)) (q (w 0x160028000800f 0xc00384910079 0x9c00086370007 0x1914319840702c6) (w 0x1438640078002 0x42048644800b 0x58c0028003004e 0x417e80068007))) (w 0x6 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h75 h79 h80 h91 h95 h109 h111 h117 h123 h128 h136
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u76 := (R u91 (R u79 (R u75 Z544 75) 79) 91)
  have u73 := (R u91 (R u79 (R u75 Z550 75) 79) 91)
  have u67 := (R u91 (R u79 (R u75 Z555 75) 79) 91)
  have u107 := (R u91 (R u79 (R u75 Z557 75) 79) 91)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3436 u212 212)
  have u151 := (R Z3536 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2577738 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1540,(R u63 Z2814 63),Z4050⟩,⟨Z671,(R u34 Z1922 34),Z3013,(R Z4129 u109 109)⟩,⟨(R Z1072 u117 117),(R u98 Z2158 98),(R u63 Z3234 63),(R Z1072 u117 117)⟩,⟨Z1288,(R Z2539 u117 117),(R Z3925 u76 76),Z1288⟩⟩,⟨⟨(R u65 Z232 65),(R Z1631 u160 160),(R Z2880 u184 184),(R Z4069 u109 109)⟩,⟨Z793,(R Z1983 u167 167),Z3111,Z4150⟩,⟨Z1158,Z2261,(R u63 Z3266 63),Z1158⟩,⟨(R (R (R u91 Z1389 91) u95 95) u123 123),Z2627,Z3946,(R (R (R u91 Z1389 91) u95 95) u123 123)⟩⟩,⟨⟨Z329,(R u98 Z1732 98),(R Z2910 u128 128),Z4091⟩,⟨(R u82 Z907 82),Z2027,(R u63 Z3136 63),Z4167⟩,⟨Z1191,Z2368,Z3561,Z1191⟩,⟨(R Z1470 u157 157),Z2680,Z3992,(R Z1470 u157 157)⟩⟩,⟨⟨(R u1 Z423 1),(R u98 Z1827 98),(R Z2961 u123 123),Z4113⟩,⟨(R u82 Z999 82),Z2059,Z3209,(R u82 Z999 82)⟩,⟨Z1224,Z2446,Z3905,Z1224⟩,⟨Z1502,Z2755,Z4018,Z1502⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1546,(R u63 Z2821 63),(R Z4055 u109 109)⟩,⟨(R Z719 u80 80),(R u98 Z1938 98),(R u63 Z3019 63),Z4134⟩,⟨(R u82 Z1107 82),Z2173,(R u63 Z3238 63),(R u82 Z1107 82)⟩,⟨(R u82 Z1319 82),(R u98 (R u82 Z2577 82) 98),(R (R Z3930 u76 76) u109 109),(R u82 Z1319 82)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1654 u95 95) u128 128),Z2886,(R Z4074 u117 117)⟩,⟨Z797,Z1991,(R (R Z3118 u123 123) u128 128),Z4155⟩,⟨Z1165,(R Z2297 u173 173),(R u63 Z3270 63),Z1165⟩,⟨Z1413,(R Z2641 u123 123),(R Z3951 u109 109),Z1413⟩⟩,⟨⟨(R u79 Z340 79),(R u98 Z1739 98),(R Z2933 u185 185),Z4098⟩,⟨(R u82 Z914 82),Z2042,(R u63 Z3140 63),(R u82 Z914 82)⟩,⟨Z1202,Z2374,Z3641,Z1202⟩,⟨Z1479,Z2691,(R Z3997 u109 109),Z1479⟩⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u76 76),(R u98 Z1837 98),Z2965,(R Z4117 u107 107)⟩,⟨(R u82 Z1009 82),Z2065,Z3213,(R u82 Z1009 82)⟩,⟨Z1228,(R Z2459 u176 176),Z3909,Z1228⟩,⟨Z1516,Z2778,Z4022,Z1516⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u76 76),Z1552,(R u127 Z2837 127),(R Z4060 u117 117)⟩,⟨(R Z723 u80 80),(R u98 Z1948 98),(R u63 Z3030 63),Z4138⟩,⟨(R u82 Z1115 82),(R (R Z2195 u11 11) u171 171),(R u63 Z3243 63),(R u82 Z1115 82)⟩,⟨(R u82 Z1329 82),Z2594,(R (R Z3935 u76 76) u117 117),(R u82 Z1329 82)⟩⟩,⟨⟨Z281,(R u34 (R u1 Z1668 1) 34),Z2895,Z4078⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z2009 u111 111),(R (R Z3122 u123 123) u128 128),(R Z4159 u117 117)⟩,⟨(R Z1177 u95 95),Z2329,(R u63 Z3274 63),(R Z1177 u95 95)⟩,⟨(R u91 Z1425 91),(R Z2645 u123 123),(R Z3956 u117 117),(R u91 Z1425 91)⟩⟩,⟨⟨(R Z349 u67 67),Z1746,Z2943,(R Z4104 u109 109)⟩,⟨(R u91 Z948 91),Z2047,(R (R Z3175 u109 109) u117 117),(R u91 Z948 91)⟩,⟨Z1213,(R Z2380 u109 109),Z3854,Z1213⟩,⟨Z1491,Z2697,Z4005,Z1491⟩⟩,⟨⟨Z624,(R u98 Z1841 98),Z2992,(R Z4121 u107 107)⟩,⟨Z1021,(R (R (R Z2112 u73 73) u107 107) u109 109),Z3223,Z1021⟩,⟨Z1233,(R (R Z2482 u111 111) u128 128),Z3914,Z1233⟩,⟨Z1530,Z2795,Z4026,Z1530⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z1606,(R u127 Z2850 127),Z4064⟩,⟨Z789,Z1959,Z3081,(R Z4144 u117 117)⟩,⟨(R Z1151 u151 151),Z2230,(R (R u63 Z3247 63) u191 191),(R Z1151 u151 151)⟩,⟨(R u91 Z1369 91),(R Z2620 u179 179),(R Z3939 u76 76),(R u91 Z1369 91)⟩⟩,⟨⟨Z304,(R u98 (R u65 Z1695 65) 98),Z2904,(R Z4083 u109 109)⟩,⟨(R u82 Z901 82),Z2018,(R u63 Z3126 63),Z4163⟩,⟨Z1182,Z2339,Z3488,Z1182⟩,⟨Z1438,Z2664,Z3960,Z1438⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z1794 u67 67) u107 107),Z2956,(R Z4109 u117 117)⟩,⟨(R Z966 u67 67),Z2054,(R Z3200 u190 190),(R Z966 u67 67)⟩,⟨Z1217,(R u63 Z2394 63),Z3899,Z1217⟩,⟨(R Z1497 u95 95),(R Z2722 u181 181),Z4011,(R Z1497 u95 95)⟩⟩,⟨⟨(R u79 Z647 79),Z1882,Z2998,(R Z4125 u109 109)⟩,⟨Z1052,(R u98 Z2148 98),(R Z3227 u128 128),Z1052⟩,⟨(R u91 Z1262 91),(R (R Z2487 u80 80) u128 128),(R Z3918 u76 76),(R u91 Z1262 91)⟩,⟨Z1535,(R Z2804 u117 117),Z4030,Z1535⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z1541,(R u63 Z2815 63),Z4052⟩,⟨Z706,(R u98 Z1932 98),Z3015,(R Z4130 u109 109)⟩,⟨(R Z1074 u117 117),(R u98 Z2160 98),(R u63 Z3235 63),(R Z1074 u117 117)⟩,⟨(R u18 Z1290 18),(R u34 (R u18 Z2557 18) 34),(R Z3927 u76 76),(R u18 Z1290 18)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1632 u160 160),(R Z2881 u184 184),Z4070⟩,⟨Z794,(R Z1984 u167 167),Z3112,Z4152⟩,⟨Z1159,Z2266,(R u63 Z3267 63),Z1159⟩,⟨Z1394,Z2630,Z3948,Z1394⟩⟩,⟨⟨(R u79 Z334 79),(R u98 Z1735 98),(R Z2911 u128 128),Z4092⟩,⟨(R u82 Z909 82),Z2031,(R u63 Z3137 63),(R u82 Z909 82)⟩,⟨Z1192,Z2369,Z3613,Z1192⟩,⟨(R Z1471 u157 157),Z2681,Z3994,(R Z1471 u157 157)⟩⟩,⟨⟨Z460,(R u98 Z1828 98),(R Z2962 u123 123),(R (R Z4114 u107 107) u109 109)⟩,⟨(R u82 Z1000 82),Z2060,Z3210,(R u82 Z1000 82)⟩,⟨Z1225,(R Z2456 u176 176),Z3906,Z1225⟩,⟨Z1503,Z2767,Z4019,Z1503⟩⟩⟩,⟨⟨⟨Z146,Z1547,(R u63 Z2823 63),Z4056⟩,⟨(R Z720 u80 80),(R u98 Z1942 98),(R u63 Z3023 63),Z4135⟩,⟨(R u82 Z1109 82),Z2178,(R u63 Z3239 63),(R u82 Z1109 82)⟩,⟨(R u82 Z1323 82),(R u98 (R u82 Z2583 82) 98),(R Z3931 u76 76),(R u82 Z1323 82)⟩⟩,⟨⟨Z244,(R (R (R Z1655 u80 80) u95 95) u128 128),Z2888,Z4075⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z2005 u111 111),(R (R Z3119 u123 123) u128 128),Z4156⟩,⟨Z1167,(R Z2299 u173 173),(R u63 Z3271 63),Z1167⟩,⟨Z1414,(R Z2642 u123 123),Z3952,Z1414⟩⟩,⟨⟨(R u79 Z341 79),(R u98 Z1740 98),(R Z2934 u185 185),Z4100⟩,⟨(R u82 (R Z916 u66 66) 82),Z2043,(R u127 Z3151 127),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1210,Z2375,Z3813,Z1210⟩,⟨Z1480,Z2693,(R Z3998 u109 109),Z1480⟩⟩,⟨⟨(R (R Z588 u11 11) u140 140),(R u98 Z1838 98),Z2966,(R Z4118 u107 107)⟩,⟨(R u82 Z1010 82),Z2076,Z3220,(R u82 Z1010 82)⟩,⟨Z1229,(R Z2460 u176 176),Z3911,Z1229⟩,⟨Z1527,Z2779,(R Z4023 u107 107),Z1527⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u76 76),(R u63 Z1557 63),(R u127 Z2840 127),Z4061⟩,⟨(R u79 (R u75 Z761 75) 79),(R u98 Z1949 98),(R u63 Z3035 63),Z4139⟩,⟨(R u82 Z1119 82),(R (R Z2196 u11 11) u171 171),(R u63 Z3244 63),(R u82 Z1119 82)⟩,⟨(R u82 Z1331 82),Z2603,(R Z3936 u76 76),(R u82 Z1331 82)⟩⟩,⟨⟨Z287,(R u98 (R u65 Z1689 65) 98),Z2897,Z4080⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z2010 u111 111),(R Z3123 u128 128),(R Z4160 u117 117)⟩,⟨(R Z1179 u95 95),Z2330,Z3317,(R Z1179 u95 95)⟩,⟨(R u91 Z1427 91),(R Z2646 u123 123),Z3957,(R u91 Z1427 91)⟩⟩,⟨⟨Z353,Z1763,Z2945,Z4105⟩,⟨Z950,Z2051,Z3177,Z950⟩,⟨Z1214,(R u63 Z2385 63),Z3866,Z1214⟩,⟨(R Z1494 u95 95),Z2699,Z4006,(R Z1494 u95 95)⟩⟩,⟨⟨Z627,Z1850,Z2994,(R Z4122 u107 107)⟩,⟨Z1023,(R (R Z2115 u73 73) u109 109),(R Z3224 u128 128),Z1023⟩,⟨Z1234,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3915,Z1234⟩,⟨Z1532,Z2799,Z4027,Z1532⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z1628 u160 160),(R u127 Z2852 127),Z4066⟩,⟨Z790,Z1962,(R Z3092 u188 188),Z4146⟩,⟨(R Z1153 u151 151),Z2233,(R u127 Z3254 127),(R Z1153 u151 151)⟩,⟨(R u91 (R u75 Z1370 75) 91),Z2621,Z3942,(R u91 (R u75 Z1370 75) 91)⟩⟩,⟨⟨Z307,(R u34 (R Z1729 u2 2) 34),(R Z2906 u128 128),(R Z4084 u109 109)⟩,⟨(R u82 Z902 82),Z2019,(R u63 Z3127 63),Z4164⟩,⟨Z1184,Z2345,Z3496,Z1184⟩,⟨(R Z1446 u76 76),Z2665,Z3982,(R Z1446 u76 76)⟩⟩,⟨⟨(R Z401 u80 80),(R Z1795 u67 67),Z2958,Z4110⟩,⟨Z970,Z2055,(R Z3201 u190 190),Z970⟩,⟨Z1218,(R u63 Z2396 63),Z3900,Z1218⟩,⟨(R Z1499 u95 95),(R Z2724 u181 181),Z4012,(R Z1499 u95 95)⟩⟩,⟨⟨Z652,(R (R Z1899 u109 109) u117 117),Z3003,(R Z4126 u109 109)⟩,⟨Z1057,(R u98 Z2151 98),(R Z3229 u128 128),Z1057⟩,⟨(R u91 Z1265 91),Z2488,(R Z3921 u76 76),(R u91 Z1265 91)⟩,⟨Z1536,Z2806,Z4031,Z1536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z1542,(R u63 Z2817 63),Z4053⟩,⟨Z707,(R u98 Z1936 98),Z3016,(R Z4131 u109 109)⟩,⟨(R u18 Z1089 18),(R u98 Z2161 98),(R u63 Z3236 63),(R u18 Z1089 18)⟩,⟨(R u18 Z1297 18),(R u34 (R u18 Z2560 18) 34),(R Z3928 u76 76),(R u18 Z1297 18)⟩⟩,⟨⟨(R u65 Z237 65),Z1643,(R Z2883 u184 184),Z4072⟩,⟨Z795,Z1985,Z3113,(R Z4153 u117 117)⟩,⟨Z1161,(R (R Z2271 u76 76) u107 107),(R u63 Z3268 63),Z1161⟩,⟨Z1407,Z2633,Z3949,Z1407⟩⟩,⟨⟨(R u79 Z335 79),(R u98 Z1736 98),Z2912,(R Z4094 u117 117)⟩,⟨(R u82 Z910 82),Z2039,(R u63 Z3138 63),(R u82 Z910 82)⟩,⟨Z1196,Z2370,Z3632,Z1196⟩,⟨(R Z1473 u157 157),Z2682,(R Z3995 u107 107),(R Z1473 u157 157)⟩⟩,⟨⟨Z471,(R u98 Z1829 98),Z2963,(R Z4115 u107 107)⟩,⟨(R u82 Z1007 82),Z2063,Z3211,(R u82 Z1007 82)⟩,⟨Z1226,(R Z2457 u176 176),(R Z3907 u107 107),Z1226⟩,⟨Z1504,Z2768,Z4020,Z1504⟩⟩⟩,⟨⟨⟨Z158,Z1548,(R u63 Z2824 63),Z4058⟩,⟨(R Z721 u80 80),(R u98 Z1943 98),(R u63 Z3024 63),(R Z4136 u117 117)⟩,⟨(R u82 Z1113 82),(R Z2191 u171 171),(R u63 Z3240 63),(R u82 Z1113 82)⟩,⟨(R u82 Z1325 82),(R u98 (R u82 Z2586 82) 98),(R Z3933 u76 76),(R u82 Z1325 82)⟩⟩,⟨⟨Z275,(R (R (R Z1656 u80 80) u95 95) u128 128),Z2891,Z4076⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2006 u111 111),(R (R Z3120 u123 123) u128 128),Z4157⟩,⟨Z1168,(R Z2300 u173 173),(R u63 Z3272 63),Z1168⟩,⟨(R u91 Z1421 91),Z2643,Z3954,(R u91 Z1421 91)⟩⟩,⟨⟨Z342,(R u98 Z1742 98),(R Z2935 u185 185),Z4102⟩,⟨Z917,Z2045,(R u127 Z3154 127),Z917⟩,⟨Z1211,(R Z2376 u109 109),Z3817,Z1211⟩,⟨Z1481,Z2694,Z4000,Z1481⟩⟩,⟨⟨(R (R Z590 u11 11) u140 140),(R u98 Z1839 98),Z2972,(R (R Z4119 u107 107) u117 117)⟩,⟨(R u82 Z1011 82),Z2077,Z3221,(R u82 Z1011 82)⟩,⟨Z1231,(R Z2461 u176 176),Z3912,Z1231⟩,⟨Z1528,Z2793,(R Z4024 u109 109),Z1528⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u76 76),(R u63 Z1562 63),(R u127 Z2841 127),Z4062⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z1955,Z3071,Z4140⟩,⟨(R u82 Z1120 82),Z2223,(R u63 Z3245 63),(R u82 Z1120 82)⟩,⟨(R u82 Z1332 82),(R Z2615 u179 179),(R Z3937 u76 76),(R u82 Z1332 82)⟩⟩,⟨⟨(R Z296 u66 66),(R u98 (R u65 Z1692 65) 98),Z2898,(R Z4081 u107 107)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2011,Z3124,(R Z4161 u117 117)⟩,⟨(R Z1180 u95 95),Z2332,Z3318,(R Z1180 u95 95)⟩,⟨(R u91 Z1429 91),Z2647,Z3958,(R u91 Z1429 91)⟩⟩,⟨⟨Z382,Z1765,Z2947,Z4107⟩,⟨(R u91 Z952 91),Z2052,(R Z3198 u190 190),(R u91 Z952 91)⟩,⟨Z1215,(R u63 Z2388 63),(R Z3895 u76 76),Z1215⟩,⟨(R Z1495 u95 95),Z2710,(R Z4008 u117 117),(R Z1495 u95 95)⟩⟩,⟨⟨Z628,Z1852,Z2995,(R Z4123 u107 107)⟩,⟨Z1038,(R (R (R Z2116 u73 73) u107 107) u109 109),(R Z3225 u128 128),Z1038⟩,⟨Z1235,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3916,Z1235⟩,⟨Z1533,(R Z2800 u117 117),Z4028,Z1533⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z1629 u160 160),(R Z2855 u117 117),Z4067⟩,⟨Z791,(R Z1979 u167 167),(R Z3094 u188 188),Z4147⟩,⟨(R Z1154 u151 151),Z2240,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128),(R Z1154 u151 151)⟩,⟨(R u91 (R u75 Z1375 75) 91),Z2623,Z3943,(R u91 (R u75 Z1375 75) 91)⟩⟩,⟨⟨Z310,(R u98 Z1730 98),(R Z2907 u128 128),Z4086⟩,⟨(R u82 Z903 82),Z2020,(R u63 Z3128 63),Z4165⟩,⟨Z1187,Z2348,Z3498,Z1187⟩,⟨Z1447,Z2678,Z3986,Z1447⟩⟩,⟨⟨(R Z403 u80 80),(R (R Z1796 u67 67) u107 107),(R Z2959 u123 123),Z4111⟩,⟨(R u82 Z997 82),Z2056,(R Z3202 u190 190),(R u82 Z997 82)⟩,⟨Z1222,(R u63 Z2399 63),Z3902,Z1222⟩,⟨Z1500,(R Z2726 u181 181),Z4014,Z1500⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z1903 u109 109) u117 117),Z3004,(R Z4127 u109 109)⟩,⟨Z1063,(R u98 Z2154 98),(R u63 Z3232 63),Z1063⟩,⟨(R u91 Z1274 91),Z2499,(R Z3922 u76 76),(R u91 Z1274 91)⟩,⟨Z1538,(R u63 Z2808 63),Z4032,Z1538⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z1545,(R u63 Z2820 63),(R Z4054 u107 107)⟩,⟨(R Z718 u80 80),(R u98 Z1937 98),Z3017,(R Z4132 u109 109)⟩,⟨(R u82 Z1103 82),(R u98 Z2163 98),(R u63 Z3237 63),(R u82 Z1103 82)⟩,⟨(R u82 Z1316 82),(R u34 (R u18 Z2561 18) 34),(R (R Z3929 u76 76) u107 107),(R u82 Z1316 82)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1653 u80 80) u95 95),(R Z2884 u184 184),Z4073⟩,⟨Z796,Z1988,Z3117,Z4154⟩,⟨Z1162,(R (R Z2273 u76 76) u107 107),(R u63 Z3269 63),Z1162⟩,⟨Z1412,Z2636,(R Z3950 u107 107),Z1412⟩⟩,⟨⟨Z336,(R u98 Z1737 98),Z2921,Z4096⟩,⟨(R u82 Z912 82),Z2040,(R u63 Z3139 63),(R u82 Z912 82)⟩,⟨Z1199,Z2371,Z3635,Z1199⟩,⟨Z1478,Z2690,(R Z3996 u107 107),Z1478⟩⟩,⟨⟨Z472,(R u98 Z1836 98),(R Z2964 u123 123),(R Z4116 u107 107)⟩,⟨(R u82 Z1008 82),Z2064,Z3212,(R u82 Z1008 82)⟩,⟨Z1227,(R Z2458 u176 176),(R Z3908 u109 109),Z1227⟩,⟨Z1510,Z2769,Z4021,Z1510⟩⟩⟩,⟨⟨⟨Z159,Z1551,(R u63 Z2826 63),Z4059⟩,⟨Z722,(R u98 Z1944 98),(R u63 Z3029 63),Z4137⟩,⟨(R u82 Z1114 82),(R (R Z2193 u11 11) u171 171),(R u63 Z3241 63),(R u82 Z1114 82)⟩,⟨(R u82 Z1328 82),(R u98 (R u82 Z2587 82) 98),(R Z3934 u76 76),(R u82 Z1328 82)⟩⟩,⟨⟨Z277,(R (R (R Z1657 u80 80) u95 95) u128 128),Z2892,Z4077⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z2008 u111 111),(R Z3121 u123 123),(R Z4158 u117 117)⟩,⟨(R Z1176 u95 95),(R Z2302 u173 173),(R u63 Z3273 63),(R Z1176 u95 95)⟩,⟨(R u91 Z1424 91),(R Z2644 u123 123),Z3955,(R u91 Z1424 91)⟩⟩,⟨⟨(R u79 Z346 79),(R u98 (R Z1745 u66 66) 98),(R Z2938 u185 185),(R Z4103 u107 107)⟩,⟨(R Z941 u27 27),Z2046,(R u127 Z3163 127),(R Z941 u27 27)⟩,⟨Z1212,(R Z2377 u109 109),Z3849,Z1212⟩,⟨Z1483,Z2696,Z4004,Z1483⟩⟩,⟨⟨Z618,(R u98 Z1840 98),Z2989,(R Z4120 u107 107)⟩,⟨(R u82 Z1012 82),Z2083,Z3222,(R u82 Z1012 82)⟩,⟨Z1232,Z2472,(R Z3913 u117 117),Z1232⟩,⟨Z1529,Z2794,Z4025,Z1529⟩⟩⟩,⟨⟨⟨Z194,(R u63 Z1568 63),(R u127 Z2849 127),Z4063⟩,⟨Z788,Z1958,Z3075,Z4142⟩,⟨Z1129,Z2229,(R u63 Z3246 63),Z1129⟩,⟨(R u82 Z1334 82),(R Z2616 u179 179),(R Z3938 u76 76),(R u82 Z1334 82)⟩⟩,⟨⟨Z300,(R u98 (R u65 Z1694 65) 98),Z2901,(R Z4082 u107 107)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2015,(R u63 Z3125 63),Z4162⟩,⟨(R Z1181 u95 95),Z2333,Z3328,(R Z1181 u95 95)⟩,⟨Z1433,Z2652,Z3959,Z1433⟩⟩,⟨⟨Z395,Z1778,Z2948,Z4108⟩,⟨(R u91 Z961 91),Z2053,(R Z3199 u190 190),(R u91 Z961 91)⟩,⟨Z1216,(R u63 Z2390 63),Z3896,Z1216⟩,⟨(R Z1496 u95 95),(R Z2721 u181 181),Z4010,(R Z1496 u95 95)⟩⟩,⟨⟨(R u79 Z646 79),Z1866,Z2997,(R Z4124 u109 109)⟩,⟨Z1051,(R u98 Z2145 98),(R Z3226 u128 128),Z1051⟩,⟨(R Z1259 u27 27),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3917,(R Z1259 u27 27)⟩,⟨Z1534,(R Z2802 u117 117),(R Z4029 u117 117),Z1534⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z1630 u160 160),Z2859,(R Z4068 u107 107)⟩,⟨Z792,(R Z1982 u167 167),(R Z3096 u188 188),Z4148⟩,⟨Z1156,Z2242,(R u63 Z3265 63),Z1156⟩,⟨(R u91 (R u75 Z1381 75) 91),Z2624,Z3945,(R u91 (R u75 Z1381 75) 91)⟩⟩,⟨⟨(R u79 Z328 79),(R u98 Z1731 98),(R Z2909 u128 128),Z4090⟩,⟨(R u82 Z906 82),Z2021,(R u63 Z3135 63),Z4166⟩,⟨Z1190,Z2367,Z3553,Z1190⟩,⟨(R Z1469 u157 157),Z2679,Z3988,(R Z1469 u157 157)⟩⟩,⟨⟨(R Z405 u80 80),(R u98 Z1826 98),(R Z2960 u123 123),Z4112⟩,⟨(R u82 Z998 82),Z2057,Z3208,(R u82 Z998 82)⟩,⟨Z1223,Z2435,Z3903,Z1223⟩,⟨Z1501,Z2753,Z4016,Z1501⟩⟩,⟨⟨(R (R Z669 u73 73) u109 109),(R u34 Z1911 34),Z3007,(R (R Z4128 u109 109) u117 117)⟩,⟨(R Z1071 u117 117),(R u98 Z2157 98),(R u63 Z3233 63),(R Z1071 u117 117)⟩,⟨(R Z1286 u73 73),(R Z2537 u117 117),(R Z3924 u76 76),(R Z1286 u73 73)⟩,⟨Z1539,(R u63 Z2811 63),Z4033,Z1539⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
