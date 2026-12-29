import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s1302394 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 102816485367955) (lf 120960977617050) (lf 3490145)) (node (lf 12013756563) (lf 12685058205) (lf 57731273482311) (lf 119856431841296)) (node (lf 1302559) (lf 58829979639883) (lf 1666395641519816786) (lf 1597603)) (node (lf 102815948431499) (lf 8855446076609906966672) (lf 3440927) (lf 13825261646))) (node (node (lf 4765048839) (lf 12416606375) (lf 123709890978005) (lf 3539307)) (node (lf 10671562903) (lf 680003) (lf 1630362445917470794) (lf 13087473688)) (node (lf 1843345) (lf 7315497035) (lf 8657903705) (lf 16912769148)) (node (lf 7315234829) (lf 5973385299) (lf 3309875) (lf 15369715802))) (node (node (lf 11476885643) (lf 12416622745) (lf 6510338135) (lf 3375481)) (node (lf 50029859676187) (lf 1026937276964864194) (lf 68727060930605) (lf 13087506460)) (node (lf 1482925) (lf 114363102478534) (lf 139104060407996) (lf 13087752250)) (node (lf 96768768688294) (lf 48934106488855) (lf 3260741) (lf 16108003440))) (node (node (lf 3154370571) (lf 103366643826842) (lf 15101305041) (lf 3383707)) (node (lf 120409073901723) (lf 5973352521) (lf 1974385) (lf 13087522846)) (node (lf 2751782921) (lf 53331750363153) (lf 3326211) (lf 14631329882)) (node (lf 132503030849705) (lf 6510288921) (lf 3359063) (lf 132503030849705)))) (node (node (node (lf 1597575) (lf 3825639475) (lf 53332555817045) (lf 3342691)) (node (lf 29139004497941) (lf 16980091037) (lf 1612345298024710182) (lf 9664512016)) (node (lf 10671571094) (lf 99740291233316286277107722) (lf 8389566579) (lf 14630469667)) (node (lf 129204361715851) (lf 63227757764691) (lf 3195173) (lf 138552290541646))) (node (node (lf 891803995751907463) (lf 1515687) (lf 139103053766861) (lf 3408241)) (node (lf 711652314142883974) (lf 1728707) (lf 130307900137643) (lf 123155503644696)) (node (lf 417827) (lf 7315496973) (lf 1693423835615526968) (lf 113261375242286)) (node (lf 12685025453) (lf 14564368595) (lf 3359035) (lf 14630666330))) (node (node (lf 15944059559947) (lf 1531963) (lf 6376087631) (lf 3473785)) (node (lf 85232590957988797898440714) (lf 56630687899719) (lf 139104396091627) (lf 123155772080156)) (node (lf 1368103) (lf 13893189830) (lf 210015311609918) (lf 123157785346106)) (node (lf 1450033) (lf 12617996333166656897046) (lf 3211591) (lf 16107044966))) (node (node (lf 3288473613) (lf 33539064438813) (lf 106993846205060452603936802) (lf 3506559)) (node (lf 8043492070650799079562) (lf 14564270279) (lf 13577380161132188794928) (lf 123155906297886)) (node (lf 12416524455) (lf 132505178595533) (lf 3482023) (lf 1876163)) (node (lf 16174686381) (lf 119311240331416) (lf 3490135) (lf 16174686381)))) (node (node (node (lf 1335443) (lf 12416622771) (lf 68725718605853) (lf 3457383)) (node (lf 17044108140563) (lf 4228243487) (lf 7047274537) (lf 138548129792016)) (node (lf 1302673) (lf 129207314800843) (lf 8389566517) (lf 1876003)) (node (lf 8633859947400709554314) (lf 50033618214931) (lf 3326245) (lf 1876054))) (node (node (lf 1138699) (lf 1466519) (lf 139103322218701) (lf 3506545)) (node (lf 48932092846103) (lf 1679555) (lf 129207784521898) (lf 128653061865496)) (node (lf 1466531) (lf 14832771277) (lf 14020102025498824900668) (lf 11677769774)) (node (lf 1433647) (lf 14832836821) (lf 3506491) (lf 15033221216))) (node (node (lf 918828892453732493) (lf 11584825526706189451290) (lf 6375989279) (lf 3219847)) (node (lf 120407194837147) (lf 98530627489893313900199942) (lf 139104127639725) (lf 131951865233436)) (node (lf 11745435815) (lf 53331750412361) (lf 1056881) (lf 128655343566906)) (node (lf 62125695688721) (lf 5973401685) (lf 3342667) (lf 15704408170))) (node (node (lf 1812127763) (lf 68723570745373) (lf 827491) (lf 86871082516496)) (node (lf 10478020865789331144716) (lf 15638077641) (lf 132506990739664) (lf 128653464518686)) (node (lf 15637815465) (lf 132505178595473) (lf 3244301) (lf 16107044931)) (node (lf 132503030800529) (lf 51133398278171) (lf 3473755) (lf 132503030800529)))) (node (node (node (lf 73735) (lf 16443187381) (lf 53332555702301) (lf 3359083)) (node (lf 47830433718279) (lf 1515697) (lf 132506789159081) (lf 10939990040)) (node (lf 1286289) (lf 8634004080183119200394) (lf 134705476960436) (lf 16107044899)) (node (lf 7315234859) (lf 102158438020455122562727954) (lf 3408175) (lf 933974))) (node (node (lf 614411) (lf 3825639449) (lf 9298167940976811278492) (lf 3424627)) (node (lf 7969822186296669536392) (lf 1876169) (lf 62129722712109) (lf 86871887822876)) (node (lf 1482915) (lf 1695823) (lf 139104127525053) (lf 131953073193006)) (node (lf 4228243495) (lf 52232775721043) (lf 3547567) (lf 138553498501216))) (node (node (lf 5301739527) (lf 103916399583387) (lf 12987084341976450695256) (lf 3441021)) (node (lf 102815008776339) (lf 109964519030918) (lf 139104127393965) (lf 10940039198)) (node (lf 783718705347707014) (lf 62128917192781) (lf 3187075) (lf 13826023502)) (node (lf 11879702701) (lf 5973401625) (lf 3490127) (lf 16912449650))) (node (node (lf 5570453523) (lf 16980091067) (lf 1876195) (lf 102264245534736)) (node (lf 10478164998020038557708) (lf 8560262142083443769480) (lf 1085497268139327664) (lf 11677319203)) (node (lf 58827831894059) (lf 132505178546321) (lf 3375389) (lf 13825130574)) (node (lf 63225878454323) (lf 12765570287405265141786) (lf 3375457) (lf 63225878454323))))) (node (node (node (node (lf 1138823) (lf 12550824083) (lf 120960977551514) (lf 3514795)) (node (lf 14161240211) (lf 16980091061) (lf 1612345848116297798) (lf 123154966773776)) (node (lf 2080595991) (lf 50033081278475) (lf 1666395641519816754) (lf 13825761358)) (node (lf 129205167038635) (lf 8855446076609906933904) (lf 3490079) (lf 128656685744206))) (node (node (lf 11208417415) (lf 12416606359) (lf 123709890977997) (lf 3244397)) (node (lf 10268893319) (lf 811075) (lf 1630362445917470762) (lf 113259898847256)) (node (lf 1008893188419813520) (lf 6241787981) (lf 1693423836420964440) (lf 102266258800686)) (node (lf 11879686315) (lf 6241820755) (lf 3326259) (lf 14630568026))) (node (node (lf 13624369291) (lf 1515689) (lf 6510338127) (lf 3408249)) (node (lf 32437539397651) (lf 1630279) (lf 110016382146554406048989228) (lf 113260167282716)) (node (lf 1876141) (lf 114363102478534) (lf 1056863) (lf 113262180548666)) (node (lf 11812593834) (lf 52232641470535) (lf 3293509) (lf 1876082))) (node (node (lf 3154370567) (lf 103366643761306) (lf 15101272273) (lf 3408255)) (node (lf 120409073868947) (lf 7047094345) (lf 62129722695761) (lf 113260301500446)) (node (lf 3825606697) (lf 62127843385361) (lf 3350935) (lf 15033172035)) (node (lf 11879702673) (lf 5973286937) (lf 3408215) (lf 11879702673)))) (node (node (node (lf 1204363) (lf 7852171315) (lf 53332555817037) (lf 3359079)) (node (lf 810733705035423890) (lf 9298010295745849426076) (lf 1908841) (lf 128652524994576)) (node (lf 1302685) (lf 120410416455883) (lf 7852679253) (lf 14631067738)) (node (lf 129205167022219) (lf 63228026200147) (lf 3227941) (lf 14630469718))) (node (node (lf 22541666230281) (lf 1515671) (lf 139103053766813) (lf 3441009)) (node (lf 1253401) (lf 1859779) (lf 129758144512202) (lf 10201374744)) (node (lf 811043) (lf 14027432139) (lf 2072701) (lf 11677646894)) (node (lf 15906250925) (lf 14832804051) (lf 3391803) (lf 138553095848026))) (node (node (lf 24740957921293) (lf 34638576115755) (lf 6376087583) (lf 3506553)) (node (lf 87421711769747) (lf 56630687948871) (lf 132507057873101) (lf 15369207836)) (node (lf 56628003282983) (lf 1712209) (lf 1056893) (lf 12483076154)) (node (lf 26941189365777) (lf 12617996333166656798742) (lf 3342663) (lf 933990))) (node (node (lf 10035389090457605734408) (lf 68723570860077) (lf 106994141370980030466244642) (lf 3539327)) (node (lf 8043618171440365453450) (lf 15638012103) (lf 13577380161131920359472) (lf 10604027934)) (node (lf 15637749927) (lf 123709085573321) (lf 3514795) (lf 835651)) (node (lf 132503030833297) (lf 123159866572952) (lf 3359067) (lf 132503030833297)))) (node (node (node (lf 1597587) (lf 12685058227) (lf 68725987057749) (lf 3506535)) (node (lf 47830433718291) (lf 1432179320012783646) (lf 7584161865) (lf 85772107743256)) (node (lf 1843359) (lf 120410416439435) (lf 139104664330421) (lf 835619)) (node (lf 8633913990596238000266) (lf 63227757748243) (lf 3211559) (lf 835670))) (node (node (lf 2885787659) (lf 1368215) (lf 139103322218653) (lf 3539313)) (node (lf 31337759285257) (lf 1745091) (lf 1941613) (lf 131951596797976)) (node (lf 1859747) (lf 15906513101) (lf 14020102025498824769596) (lf 15369355310)) (node (lf 26941189349415) (lf 16443449557) (lf 3522875) (lf 128657893703776))) (node (node (lf 2080514059) (lf 11584834533905444192282) (lf 1843297) (lf 3375485)) (node (lf 102814874558611) (lf 98531217785703672605851654) (lf 139104396091597) (lf 10469916700)) (node (lf 96218610196615) (lf 62128917192783) (lf 1056865) (lf 131953878499386)) (node (lf 62125695672337) (lf 6510288983) (lf 3359055) (lf 138554169589866))) (node (node (lf 3422740499) (lf 12685107381) (lf 860261) (lf 9663963152)) (node (lf 10478164980977407000588) (lf 14027399305) (lf 132506990739632) (lf 131951999451166)) (node (lf 15637749897) (lf 132506252353741) (lf 3522833) (lf 16107724912)) (node (lf 16174686353) (lf 12765570287955625001034) (lf 3490139) (lf 16174686353)))) (node (node (node (lf 4764803079) (lf 12685058197) (lf 68725987057693) (lf 3391851)) (node (lf 47830836371475) (lf 12617973936) (lf 131957033566376) (lf 95667712540696)) (node (lf 1843357) (lf 8634058123378647646346) (lf 8658002025) (lf 16107462768)) (node (lf 4094042157) (lf 120410819158163) (lf 3211569) (lf 16912449622))) (node (node (lf 2885902347) (lf 3825541145) (lf 9298154428528259072156) (lf 3473779)) (node (lf 1269787) (lf 1745101) (lf 68726792478797) (lf 10940022812)) (node (lf 1417385) (lf 5302214727) (lf 139104597410012) (lf 11677876270)) (node (lf 11142112670088899674150) (lf 48934106587207) (lf 3178821) (lf 1876070))) (node (node (lf 3154370577) (lf 102816351084699) (lf 12987084341976450695248) (lf 3473789)) (node (lf 120407194820755) (lf 113263053914246) (lf 8855504637150434525356) (lf 95668115193886)) (node (lf 1384489) (lf 53331750395921) (lf 3227907) (lf 704579)) (node (lf 132503030849709) (lf 6510288981) (lf 3162451) (lf 132503030849709))) (node (node (lf 10403111059) (lf 139100906021045) (lf 1908965) (lf 13087408144)) (node (lf 12684861595) (lf 1663051) (lf 64329148555347) (lf 11678277678)) (node (lf 90067113590792198824411146) (lf 132506252353681) (lf 3522845) (lf 119860592590926)) (node (lf 11289668610479358230546) (lf 121510733373595) (lf 3408225) (lf 11289668610479358230546))))) (node (node (node (node (lf 1204359) (lf 837768498751226002) (lf 120410617757850) (lf 3539297)) (node (lf 14161436819) (lf 12684992669) (lf 1612345848116297766) (lf 9664503824)) (node (lf 10551960982613777399830) (lf 58829979607051) (lf 1666395090623021106) (lf 704547)) (node (lf 102816082649227) (lf 8855446076609772716176) (lf 3522847) (lf 131955220676686))) (node (node (lf 13355901063) (lf 1515699) (lf 139103322218715) (lf 3285391)) (node (lf 10671546515) (lf 1630403) (lf 1630362445917274154) (lf 10201251864)) (node (lf 319523) (lf 7315529805) (lf 1693423836420964408) (lf 11677491246)) (node (lf 12684992683) (lf 6241853525) (lf 3211577) (lf 128657491050586))) (node (node (lf 13624500363) (lf 1515673) (lf 6510338079) (lf 3424633)) (node (lf 50031738724379) (lf 47834058006599) (lf 110016824868412175078228012) (lf 10469687324)) (node (lf 1876149) (lf 13960339658) (lf 1056831) (lf 12482953274)) (node (lf 11812593830) (lf 47834326425623) (lf 3342661) (lf 16913309820))) (node (node (lf 5301985311) (lf 102816283967642) (lf 123709823844560) (lf 3441023)) (node (lf 120409073868939) (lf 99135754527527676485877768) (lf 13577380161132188991568) (lf 10603905054)) (node (lf 7046897705) (lf 62128917192721) (lf 3416479) (lf 15033983072)) (node (lf 16174686383) (lf 123709622493337) (lf 3424599) (lf 16174686383)))) (node (node (node (lf 1335435) (lf 4094107701) (lf 68725987057755) (lf 3408231)) (node (lf 954848893111279762) (lf 4228341807) (lf 7584161895) (lf 131951059927056)) (node (lf 10671562897) (lf 129206509478091) (lf 7852679221) (lf 15033172003)) (node (lf 6862972516324592599178) (lf 63227623530515) (lf 3260709) (lf 15033172054))) (node (node (lf 756688309946753158) (lf 12013854871) (lf 139103322218709) (lf 3457393)) (node (lf 31337759301653) (lf 11953940565911115726914) (lf 129758144512170) (lf 15369175064)) (node (lf 1368227) (lf 14832738507) (lf 68727329366109) (lf 119858445107246)) (node (lf 15906349229) (lf 16443416787) (lf 3440955) (lf 15033213024))) (node (node (lf 42333143965709) (lf 11584834534455804051482) (lf 6376054863) (lf 3539321)) (node (lf 87421711769739) (lf 47834057990151) (lf 132507057873069) (lf 10469818396)) (node (lf 56628003266567) (lf 53331750412365) (lf 8658067569) (lf 15369453626)) (node (lf 62125695688749) (lf 12617996332616565440534) (lf 3424585) (lf 16912449638))) (node (node (lf 14027202705) (lf 68723570860061) (lf 125359560868002) (lf 83572547584016)) (node (lf 1286173) (lf 13490512009) (lf 132507057856721) (lf 15369224222)) (node (lf 12416589993) (lf 132505178595529) (lf 3547567) (lf 1597542)) (node (lf 11879653521) (lf 1794139) (lf 3391835) (lf 11879653521)))) (node (node (node (lf 873787397950750854) (lf 16443154611) (lf 53332555767837) (lf 3539303)) (node (lf 17044108140551) (lf 1548473) (lf 7584161833) (lf 86871619387416)) (node (lf 10537345169) (lf 129206509461643) (lf 138554908639444) (lf 1335398)) (node (lf 8633913991695749628042) (lf 63228026183699) (lf 3260711) (lf 15704342614))) (node (node (lf 221195) (lf 101167016493206) (lf 8265136760400524181660) (lf 3359091)) (node (lf 10330573028832560988180) (lf 1679561) (lf 68727060930667) (lf 10201481240)) (node (lf 10773348927599370633250) (lf 14027432077) (lf 14020102025498287898684) (lf 11677777966)) (node (lf 3288719399) (lf 16443482325) (lf 3162431) (lf 131956428636256))) (node (node (lf 3154255883) (lf 103916399648939) (lf 53332555800657) (lf 3391869)) (node (lf 102814874558603) (lf 98531217821732469624815622) (lf 139104396091565) (lf 138548935098396)) (node (lf 11342766215) (lf 53331750412305) (lf 8657969249) (lf 12483182650)) (node (lf 62125695639569) (lf 53332287348761) (lf 3440975) (lf 16107061360))) (node (node (lf 5570224147) (lf 12685107373) (lf 893029) (lf 10939924496)) (node (lf 10478164998020038606868) (lf 15638143177) (lf 132506990543024) (lf 10604134430)) (node (lf 8560118009301034123400) (lf 132505178579089) (lf 3522841) (lf 1597554)) (node (lf 8855234388183685070992) (lf 12765570287955625000986) (lf 3539291) (lf 8855234388183685070992)))) (node (node (node (lf 188423) (lf 16443220149) (lf 68725718556701) (lf 3441003)) (node (lf 47830836371463) (lf 581699) (lf 128108407095464) (lf 102264782405656)) (node (lf 1253521) (lf 5436448843) (lf 8658002009) (lf 933923)) (node (lf 7315267629) (lf 116562394103954) (lf 3162419) (lf 123159932829786))) (node (node (lf 5033385995) (lf 1405154423310975000) (lf 9298167940976408625308) (lf 3506547)) (node (lf 17044376608787) (lf 1876173) (lf 68726792478765) (lf 95667980976156)) (node (lf 1482921) (lf 12322848423588720623686) (lf 139104597409980) (lf 138550143057966)) (node (lf 97318524510375) (lf 48934106587159) (lf 3195205) (lf 15705350250))) (node (node (lf 5301854225) (lf 846779546229620890) (lf 12987084341976450662480) (lf 3506557)) (node (lf 102815008776331) (lf 1646665) (lf 9298226494919463764140) (lf 102265185058846)) (node (lf 3288670247) (lf 62127843418129) (lf 3260675) (lf 1597526)) (node (lf 11879702697) (lf 5973385241) (lf 3277139) (lf 11879702697))) (node (node (lf 12013723795) (lf 139100906021037) (lf 1941733) (lf 113259361976336)) (node (lf 14832345243) (lf 50033081294923) (lf 64329148424243) (lf 12482723875)) (node (lf 102816082665643) (lf 8265082710607389065360) (lf 3359007) (lf 123159127523406)) (node (lf 12550840499) (lf 120410684874907) (lf 3440993) (lf 12550840499))))) (node (node (node (node (lf 1335431) (lf 1482805) (lf 1810525) (lf 3162467)) (node (lf 15944596496403) (lf 16980091053) (lf 1612345848116068390) (lf 15369109520)) (node (lf 10671579287) (lf 99739700883462732043010058) (lf 2007157) (lf 1335382)) (node (lf 129205167055019) (lf 1728595) (lf 3178789) (lf 13825359950))) (node (node (lf 13356032135) (lf 12416508055) (lf 139103053766869) (lf 3375473)) (node (lf 10671546503) (lf 1663171) (lf 1630361895557480490) (lf 119856968712216)) (node (lf 352291) (lf 7315628109) (lf 1693423836420833336) (lf 13087653934)) (node (lf 15906218155) (lf 7852499029) (lf 3326265) (lf 131956025983066))) (node (node (lf 909820593553113227) (lf 12416524441) (lf 6376087639) (lf 3449251)) (node (lf 50031738740763) (lf 56630151028807) (lf 110016824881924623227781164) (lf 119857237147676)) (node (lf 1026919682631073954) (lf 13960339654) (lf 778303) (lf 119859250413626)) (node (lf 11745444006) (lf 12617996333166656897094) (lf 3162439) (lf 15704342630))) (node (node (lf 1187857) (lf 1548349) (lf 63229100089443) (lf 3473791)) (node (lf 6862900449933387776138) (lf 14027399367) (lf 13577380161132188991536) (lf 119857371365406)) (node (lf 11879653543) (lf 123709085573325) (lf 3449251) (lf 1876035)) (node (lf 11879686289) (lf 123159866671256) (lf 3473751) (lf 11879686289)))) (node (node (node (lf 1597579) (lf 7852204085) (lf 53332555816989) (lf 3424615)) (node (lf 1237015) (lf 4228341791) (lf 7047274569) (lf 9664610320)) (node (lf 1302681) (lf 129207314784459) (lf 8389566549) (lf 15033720928)) (node (lf 8633913991695816810658) (lf 63228026216531) (lf 3309861) (lf 827478))) (node (node (lf 900812294115631238) (lf 1466535) (lf 123709890928797) (lf 3482023)) (node (lf 31337759301641) (lf 1646787) (lf 129758144315562) (lf 10201382936)) (node (lf 1400995) (lf 15906480331) (lf 14020102025498824900700) (lf 123156980039726)) (node (lf 8707709976289488486540) (lf 14295916693) (lf 3473723) (lf 15369764960))) (node (node (lf 9887797121270329483274) (lf 11584834534455803985946) (lf 6376054815) (lf 3187075)) (node (lf 102815008792731) (lf 56630687883271) (lf 139104127639757) (lf 128653330300956)) (node (lf 10846892702916925472774) (lf 62127843434573) (lf 8658067553) (lf 12483084346)) (node (lf 26941189333009) (lf 1777753) (lf 3490121) (lf 131957099724906))) (node (node (lf 1204243) (lf 68723570810909) (lf 1876069) (lf 85771570872336)) (node (lf 51131384569877) (lf 14564335817) (lf 132507057660081) (lf 10604036126)) (node (lf 11879653513) (lf 132506252353743) (lf 3383707) (lf 15705071722)) (node (lf 16174686377) (lf 51133398278219) (lf 3440987) (lf 16174686377)))) (node (node (node (lf 1105927) (lf 12685090997) (lf 68725987057741) (lf 3211625)) (node (lf 47830836387863) (lf 1548465) (lf 108807456308923179341512744) (lf 10200834072)) (node (lf 1286297) (lf 8043708269824413548682) (lf 138554908639412) (lf 15704809578)) (node (lf 1417261) (lf 102157552558725185994768402) (lf 3162411) (lf 16107044950))) (node (node (lf 352267) (lf 1515577) (lf 9298167940976811344028) (lf 3391859)) (node (lf 10330573028832560988168) (lf 1745097) (lf 62129722712141) (lf 138548666662936)) (node (lf 1384611) (lf 15906611405) (lf 139104664527037) (lf 128654538260526)) (node (lf 34637770743847) (lf 9003002018649834406036) (lf 3350935) (lf 15033319520))) (node (node (lf 5301739531) (lf 103916399648923) (lf 106390194929471084095537232) (lf 3416479)) (node (lf 120409073885339) (lf 113812943986823) (lf 132507057627309) (lf 10603487262)) (node (lf 11745419399) (lf 62127843434513) (lf 3162371) (lf 138550948364346)) (node (lf 11215841098488869093392) (lf 5973401673) (lf 3457359) (lf 138554572243056))) (node (node (lf 5570256915) (lf 12685107357) (lf 958565) (lf 95667175669776)) (node (lf 10478164998020038606860) (lf 15638012041) (lf 132506722107568) (lf 138549069316126)) (node (lf 1400875) (lf 132506252353737) (lf 3244315) (lf 16913031292)) (node (lf 1466419) (lf 12765570287955624935450) (lf 3318163) (lf 1466419)))) (node (node (node (lf 581639) (lf 9002857885867424759956) (lf 68725718491165) (lf 3457387)) (node (lf 10268893331) (lf 614467) (lf 1925227) (lf 10201096216)) (node (lf 1843353) (lf 6241755211) (lf 7852597337) (lf 1335410)) (node (lf 7315365933) (lf 119860928987282) (lf 3277107) (lf 14630559834))) (node (node (lf 5033517067) (lf 1515701) (lf 6510338139) (lf 3252619)) (node (lf 32437673631771) (lf 1876181) (lf 68727060930637) (lf 102265050841116)) (node (lf 1876137) (lf 114912858300615) (lf 139104597278908) (lf 12482797626)) (node (lf 96768768688294) (lf 52232775721031) (lf 3227973) (lf 16107044965))) (node (node (lf 5301985297) (lf 103366643826858) (lf 12987084341976316444752) (lf 3359103)) (node (lf 120407194820747) (lf 4899528713) (lf 9298240007367613317292) (lf 10603749406)) (node (lf 3825541159) (lf 62128917192777) (lf 3293443) (lf 14630469699)) (node (lf 97318524493969) (lf 6510288969) (lf 3293523) (lf 97318524493969))) (node (node (lf 14161207443) (lf 139100906021021) (lf 2007269) (lf 9664380944)) (node (lf 14832607389) (lf 58829174317131) (lf 63228563054643) (lf 12483584058)) (node (lf 129204361732267) (lf 8855378520966094717072) (lf 3408159) (lf 15369617486)) (node (lf 12148170899) (lf 120960977617098) (lf 3473761) (lf 12148170899))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f6e34181d10e5d 0x1f7614e82a30905 0x1f7e092812b0909 0xd123f0c2ef0581) (w 0xb9c1a247e38696 0x16c34447e58692 0x1fa6330860a8fcf 0x1ec22bec6610af9)) (q (w 0xf8435747eb891a 0x1ed41f086b28fdb 0x1fb63f687b08fdf 0x18aa3f8c6470c89) (w 0x13ac3f9c6450c8e 0x1fde32385fc8feb 0x1fee22e87f98c8a 0x123429147fd8a4e))) (q (q (w 0x15f62be85f88fff 0x20062b7865f0a91 0x197a401c6610c81 0x15242fc88058cc2) (w 0x1902404c45d100f 0x1ffc241880b8fd2 0xd94344480d891a 0xd94338480f8f92)) (q (w 0x170c2fb858e9023 0x1842409c2ad026a 0x201432046118ad2 0x1ffc40ac549100b) (w 0x206618883fe902f 0x1f8240dc2c30691 0x189a3f0c3470656 0x197e32f881d8cc2)))) (q (q (q (w 0x188a40fc56d0b09 0xab426285bf0c7e 0x20860c381c6898b 0xd1a3fac7f50ffd) (w 0x103c36848238696 0x19a42a448258f4e 0x15242b6866a904f 0xb0c1a345858b0a)) (q (w 0x20ae1b2845c9053 0x20b621f84410f15 0x20b43c684470f39 0x1f863f08348905b) (w 0x12722cec64f0b39 0x2074305482f85d6 0x14a43f984e69063 0x152c25a848d1067))) (q (q (w 0x1d743838014906b 0x20e62b78652906f 0x175a41dc6030c01 0x180c2ec45d78c5e) (w 0x20f622386e68bb3 0x17e42f5c6610bd5 0x16c62b585b0907f 0x15fc420c6570b55)) (q (w 0x16c62d885f29087 0x1c2e3b0870b0029 0x523b0c5eb0ca5 0x523bbc7210eee) (w 0x52422c70f0eca 0xb0237fc7410dfe 0x1522423c42306d6 0x10b416046658cca))))) (q (q (q (q (w 0xc2c20144318862 0x11343c648498852 0xd9c160484b8886 0x1bdc227879a909b) (w 0x1b8c2278778909f 0x114422686e490a3 0xaa41ff445190a2 0x11fc29d4851854e)) (q (w 0x191c2f2485388fa 0xf2c42bc58110ab 0x178633085e090b3 0x149c1e5885b8c82) (w 0x217e21482c090bb 0x1952430c5e10bf1 0x15ac2c148638cae 0x160e0ec81468ad7))) (q (q (w 0x21963e287210e7a 0x219643281dd0e79 0x219e3c88707028d 0x14f2434c5bb0559) (w 0x51a435c47d08fe 0x71a390c7c50e42 0x158c2c8486d8466 0x1fc2004563826a)) (q (w 0x113c22086e88b23 0x160e0ee858290df 0x9d414d81a304bd 0x21ce070810890e3) (w 0x21d63a484410e89 0x21de39781851089 0x38406e80d90e15 0x21ee0c381c090f3)))) (q (q (q (w 0xf2a43ec0dd0211 0x79414d487f90aa 0x220e220845a9103 0x17e4442c6610ba5) (w 0x17b632b85ec910f 0x222e1fa88898bc6 0x1ba2446c54b0ded 0x18442f3488f8aa6)) (q (w 0xf2c449c4871123 0x1b6c227872a912b 0x226615282d8912f 0x226e376844f0f21) (w 0x227636d828f0e45 0x2274148828d0db9 0x20f641e86e4913b 0x20f4227844b0f15))) (q (q (w 0x227e18983fe907b 0x2286370844f0eb9 0x228e3e5838f0f45 0x76c27a81a70381) (w 0x123424348a586de 0x22a637786f3114f 0x1234454883109d5 0x52418c6ef0de6)) (q (w 0x5237dc6fb0e4e 0x1b92381c7590e06 0x22a6437878d088a 0x22ae37a84670de1) (w 0x1e72456c4670f65 0x562457c6c90182 0xbc424e4159825a 0x712458c4f509e6)))))) (q (q (q (q (q (w 0x1b32459c15103ba 0x22d63a786ef017e 0x1ed2334c6030cd1 0x97a45bc5510aa6) (w 0x22ee13988b983fa 0x22f617782f509ed 0x18b245fc32b0709 0x2306275862d8ad2)) (q (w 0x1e72461c3d30e55 0x231636487b90822 0x231e0d281ad095d 0x232623e833309bd) (w 0x232e15b82bb0709 0x71241ac8350f61 0x20d40e488cd8452 0x20d6220823707b2))) (q (q (w 0x1904467c6610c31 0x43c41a86a891a3 0x233241ac86f0882 0x20d43da88d383ca) (w 0x20d622087b90f66 0x1b241368179049d 0x2ec07080d10e92 0x8ac08448d58a8e)) (q (w 0x1eda46bc5a911aa 0x15bc32085270a12 0x43c35483d911ae 0x20b443782370a86) (w 0x20d439787b30f72 0x191c31c48358882 0x235e41a878c90df 0x139c40ec81d0c31)))) (q (q (q (w 0x13cc3da48d98946 0x18d246dc4b3096a 0x207425146618cc2 0x1284467865291bb) (w 0x2386330862691bf 0x214420280d10879 0xa9c15482b10566 0x238e32085288567)) (q (w 0x196240ec81d0949 0x191632285330ace 0x142443a852704da 0x239e23e84dc91cb) (w 0x23a627b84f306d2 0x1e64070841b11c9 0x42c11581090d8a 0x20d446b82370a86))) (q (q (w 0x8ae46b83e11152 0x1a9246bc8630c85 0x22a408788350456 0x8ae41a879b105a) (w 0x206a41ac17d0385 0x193c2ab48e585f6 0x4d4000858711d7 0x23be285852691db)) (q (w 0x1902478c6570c6d 0x23d628188f38cc2 0x122247bc5090f35 0x7dc1e182350292) (w 0x182c31a85030a02 0x18dc32b860c8c17 0x18de28486f68c6b 0x23e60a481f70469))))) (q (q (q (q (w 0x155e2ac85570001 0x15661a282e71131 0xc18988fb8692 0x29c052801491fb) (w 0x9d40d1829a91ff 0x64a0cac1950322 0x24060e281c703b2 0x240e2b786190945)) (q (w 0x15bc17d86190949 0x14d403f8653080a 0x241647e88fe8c33 0x212c3bc89078212) (w 0x20b445482b30e0e 0x242e43186289213 0x70c14d81a50325 0x1cac0f284f6921b))) (q (q (w 0x5e41a587970916 0x93c22f87ff0a46 0x15942d485fb0c86 0x14cc32986550ade) (w 0x1e643c9850907c2 0x2ec070887504da 0x1a94362841b1212 0x1e343ca879b021e)) (q (w 0x22a408585470a86 0x236c30c4909905a 0x51c011816b108a 0x64c07082730212) (w 0xa6c0bb81a511fa 0x20b42a181c50386 0x1ecc3d7870f1152 0x139a30cc84b0efa)))) (q (q (q (w 0x19542b286290fd6 0x7943da84b50a6a 0x1ecc2a186190392 0x10f41ce84008c33) (w 0xd241a3830b1196 0x23f41008845004a 0x160c07082610212 0xa6c3a4811103ca)) (q (w 0x1ee43d7826704da 0xacc387810b0d92 0x243e012834691b7 0x8041ce88451196) (w 0x9cc13081090802 0x1c3c47e819301c2 0x36c2c881088403 0x160c0ec82008b23))) (q (q (w 0x4440e281c703ca 0x21143d781090046 0x8e2c8870f11fa 0x7641008157038d) (w 0x4443d781e50b06 0x18642038591108a 0x20b4425877d11fa 0x243445484410e1e)) (q (w 0x1864203802301c2 0x23f43dc822b11b6 0x11043be82b30e1e 0x20b4454884b1212) (w 0x161c04385568047 0x1a402a813501e2 0x151c0dd81cb039e 0x1a40a4823480d3))))))) (q (q (q (q (q (q (w 0x15bc2b285790b32 0x16ac0bc82070426 0x41c3a4828b0b52 0x20b405d80e111aa) (w 0x1eb43b1870d1152 0x99c22086c90f72 0x1a447f810880d3 0x1cbc354810b0f66)) (q (w 0x164442280170046 0xacc387810f11fa 0xa6c416884b0efa 0x22a411581110d06) (w 0x182a034c9090882 0x1ed423387ff1006 0x1edc3d8850907b2 0x4ec0d680a71162))) (q (q (w 0x8ac2a1829b00d2 0x1aa43d987b90f5e 0x43c47e8591108a 0x20b4454884b0efa) (w 0x140a034c9090882 0x166431c81bb11f2 0x16b40bc85650ace 0x38446a87490b56)) (q (w 0x1ec4084850908ce 0x20b42a380a70f6e 0x1a40e481bb9152 0x1ecc3dc8591108a) (w 0x1df447e80230e5e 0x110441688a91096 0x2112034c22b1212 0x6ec08481cb81b6)))) (q (q (q (w 0x1c3c47e81c911fe 0x22a442584410efa 0x20e430541bb905a 0x1ec428484670a66) (w 0x1c3c2a188ff0f6e 0x6ec14d82670882 0x8c3978069080e 0x1ee43d9877d11fa)) (q (w 0x212c11589090882 0x8e454882d0566 0x8d2034c1a30325 0x4bc0e341bb840a) (w 0xa6a0e7c901025a 0x4f4100c1ef0516 0xdb4160422b8276 0x15b62b685b28acf))) (q (q (w 0x12aa2b7c5090a65 0x11b425545798622 0x98407f843d066e 0x100c1d5839d010a) (w 0x1d1418880e1080a 0x20b43c8875d0ef2 0x22a422084430046 0x10f6047810881ff)) (q (w 0x160e0e281e51191 0x63441b8157068a 0x3fc124804101b6 0x4bc23684ab034e) (w 0xacc3bc83110f22 0x20b422084431152 0x29408440ff8046 0x101420183ab073a))))) (q (q (q (q (w 0xacc3bc831101fe 0x11042218023105a 0x11b425840ff9152 0x1e4438387790622) (w 0x3fc22084430046 0x11b207fc8a90566 0x14ba2ccc13308f2 0x3fc41645a98836)) (q (w 0x10402184b081ff 0x16ce25985308b5b 0x9c0d385830319 0xd241a284b10956) (w 0x1664425877d0622 0x3fc38787650046 0xc441a44583905a 0x37c2c188448c17))) (q (q (w 0x20b407f80e101b6 0x1fc1ce45839152 0x1d9420284030756 0x22a4084882d01fe) (w 0x212c3be45838b06 0x3fc41685830622 0x11043bc40238046 0x20b418880ff8efa)) (q (w 0x1fe429445839096 0x744275445f88be 0x1324256461986ca 0x1d76283853a8c73) (w 0x70a41cc0270389 0x9e412f48d5830e 0x12341b284ea91b7 0x23fe264853a91f3)))) (q (q (q (w 0x38400a88390319 0x1b4201859111fa 0x133c1608385084e 0x4bc23e84d10992) (w 0xb9c15284b10956 0x217a267c349068a 0x217e1ff8839884e 0xd241528599099d)) (q (w 0x133e41685830046 0x133c07fc84b01fd 0x110442244cf9152 0x14622c1c025106e) (w 0x794379484b8766 0x242610a853e9203 0x243628084b30eb9 0x1ba4488c05b0d05))) (q (q (w 0x2456283853e9227 0x187a48bc0e30801 0x246e2d789198c5e 0x24762a0821d0a75) (w 0x247e0d381ab0385 0x24860d281a90385 0x71a48fc91f0a82 0x1462491c1cf0082)) (q (w 0x12cc29d4925843a 0x24a632b861a924f 0x5e4127891b0945 0x248c233872b1237) (w 0x9c3c982670966 0x20dc43a853f0a76 0x2ec06f80e1075a 0xffc2c88403073a)))))) (q (q (q (q (q (w 0x1e543c887991072 0x22a426780230a8e 0xd1417382a5105a 0x246a495c0ff0692) (w 0x248c3d8872f08ce 0x14ec01382670966 0xeb400a88750a7e 0xe7405d80df01c2)) (q (w 0x1edc1ff85910806 0x1c3c3d787b31072 0xa94173892b0882 0x8c2a38349068a) (w 0x3fc41688a9099e 0x8d414c84f69237 0x122c3f581f70f6a 0x18342d7848304a6))) (q (q (w 0x186c30f85650ad2 0xbec2a38467094e 0x5e405d87b11236 0x133c3d989230e5e) (w 0x22a408480e110ea 0x160c01387b7105a 0x164400a82c3067e 0x3fc189870f1152)) (q (w 0x160e48d82a7105a 0xeb4495c2790a7d 0x16440708401073a 0x93c05d8906925b) (w 0x129430f85690b5e 0x13bc0e1872f02f2 0x12cc0d6819309b6 0x151c29f853b04ce)))) (q (q (q (w 0xbec15388a90046 0x20b448d83130616 0x133c3d987af0e1e 0x21d407f8583068e) (w 0x24c61d6839c925f 0x51c499c2430535 0x8c26a853709de 0xa229bc7af0e1e)) (q (w 0x13cc0b58173120a 0x1504143814703de 0x24bc28987af0a6e 0x542c18347125a) (w 0xa9c189870f0b22 0x22a441680ff1236 0x22a20b9c4410046 0xadc0b983850222))) (q (q (w 0x3fc1858583068e 0x5ce416891b0882 0xc2c26d81410a31 0x1ebc07f882d1236) (w 0x24942a04537899e 0x5cc160836d0a6e 0x160c1a3892d125e 0xc2c15388a90046)) (q (w 0x1ebc41680ff1236 0xdb41a341738882 0x5cc1fd89068a6f 0x20b445484410e1e) (w 0x5ce48d82a701fe 0x241a277c4ef09b5 0x246c153870701c2 0x5cc07f882d1152))))) (q (q (q (q (w 0x1c3e23384a68b07 0x20b407f87071209 0x5cc454891b054e 0x99c2598540920b) (w 0x16ac2a3824f094a 0x13bc48e45ab8c36 0x9c0a98347028e 0x1cac491891f0386)) (q (w 0x1e443ca817702f2 0x5540dd461b8e0e 0x36c3838867052a 0x14ec10e82870212) (w 0x15a430f84a50966 0x151c133824f0b5e 0x1c1c06d80150c36 0x3fc18582a70626))) (q (q (w 0x42405d882d07f6 0x160c43a88a9120a 0xbec26781730f2a 0xd1a0ddc0231236) (w 0xa6c01381ab09de 0xf842938237046a 0x7dc08786a50f22 0x187c2b485af04a6)) (q (w 0x14fc2598507094a 0x159432181bb0a82 0xfec00a861b0b56 0x241408480bb01b6) (w 0x1e54383858310ea 0xc2c18981730f1a 0x3fc48d82a705f6 0x8c2a38543105a)))) (q (q (q (w 0x13c2011c8a9099e 0xed42a040ff8966 0xa9c154840482e7 0x133e32785da8377) (w 0x117e1b2848d08bd 0x1e222b2c5070a4d 0x108442345698a12 0x16ae1b784648b07)) (q (w 0xa5c0e245af884a 0xbb417581748bb7 0xbb6212863682eb 0x13a230dc4b50a69) (w 0x191c3074707896a 0x174e40185d28c1f 0x1272401c0db0211 0x20b627884f502e2))) (q (q (w 0x1282423c3d90a4d 0x10c1a24875921a 0x241617483469153 0xd22426c36b1099) (w 0x1a6400a4907854a 0xa9c48346998d42 0x447585ba8d43 0x4dc00a45bb855a)) (q (w 0x23ae1bb82c0826f 0xb62483c27504c5 0xaec21c417582ea 0x180c31842d9886e) (w 0x10e61888340886f 0x1cf2486c4250a7d 0x15f422c491b8a7e 0x25c082491f820a)))))))) (q (q (q (q (q (q (q (w 0x20142934925889e 0x24b628488058a92 0x198a497c80708b1 0x15241f989358bda) (w 0xac11d80b6926f 0xbf418185ba9273 0x2494421824e85fb 0x10c18c4303817e)) (q (w 0x1372421c40107fe 0x38413044dd866e 0x24f60f784f29277 0x117249fc4b50941) (w 0x4124a0c3cb10c2 0x23aa4a1c0c7051e 0x6ac26e48eb86e6 0x17c24a2c4f709e2))) (q (q (w 0x129c1f9861f0c5e 0x15f62be845c8be3 0x187e14780bf0209 0x12341f087fb0a51) (w 0x25c1ea88588c5f 0xbec1a247fb924a 0xfd441f8458928f 0x1404301863c9293)) (q (w 0x10dc300463d8be6 0x1174443833c886f 0x252e02e8676910f 0x11624a6c5850209) (w 0x4122f2c5e50fee 0x2164082457d8afa 0x1fde1f08458820b 0x56242cc407125d)))) (q (q (q (w 0x19a42f4494f82ce 0x198c2a446698a92 0x254620d892e8cc7 0x103c39e827f0d79) (w 0x246e206891b081a 0x254e32a86570cc5 0x103449749558a5e 0x246e203891a92af)) (q (w 0x11622e2c5c50559 0x195632a86570bf6 0x17a232bc36f0689 0x44c36d45e98c06) (w 0x19dc02e86da92b3 0x94c2b6866a92b7 0x1fcc272495d8a92 0x1cd439c848d0ffe))) (q (q (w 0x258608f869a92bf 0x9324b1c34b09c9 0x45c34d424d84da 0x259e11b829a92cb) (w 0x14d24b0c3d912c1 0x180630086030cba 0x227232ec1ef0535 0x20fc22d49698226)) (q (w 0xcdc199846492d7 0x197e32f854892db 0x120a4b7c2791139 0x21541e44971891a) (w 0x16fe2df82ac92e7 0x242e272890b0a5d 0xffa4bac3150689 0xd0a4bbc30f0846))))) (q (q (q (q (w 0x218422b43438586 0x170c15648618796 0x13160ce84c48b87 0x15224bcc7f90a45) (w 0x7cc33b46678cce 0x17ce30185f292f7 0x1ce24bec0e50809 0x1ce24bfc735102e)) (q (w 0x252a4c0c73512e2 0x14ec39e494b86f6 0x201e403845a9307 0x24d62a4893507e9) (w 0x13ca4c2c4211031 0x216c1e349878916 0x262e09086769313 0x8122ccc2ab0b31))) (q (q (w 0x11fc28a42058262 0x146623f85188a2b 0x63216dc2a505b5 0x4bc0c7418d825e) (w 0x64e0978192831f 0xc5a0c8c12f0321 0xaa41ce4317854e 0xe7e154839e873b)) (q (w 0x145a417c47b105d 0xa9c18d451788fe 0x136e23e84da8637 0x126a18cc2a70631) (w 0x11f426f449b88f6 0x127623d849c89bf 0x212a154c2a91261 0x4bc034484b88fe)))) (q (q (q (w 0x11b6099846c80d3 0x125a3ffc5510ffd 0xa7416a449788e6 0xc2614f830885ab) (w 0x7ea183c29f060d 0x4940a741fb8252 0x131e23a84c6829f 0xe62261c4750985)) (q (w 0xa841cb43998542 0x5ee093817a872f 0xb42169c29d05a5 0x4ac23442d1853a) (w 0x11ae095846a88d3 0x250a277c47d09dd 0x155441549318896 0x20362a8880c9057))) (q (q (w 0x5d20cac12f0329 0x11044a04175854a 0xa7e14f82fc9283 0x221a17ec28f0605) (w 0x10fc4ab43038886 0x1fee22287fa910f 0x15f2220c44110c1 0x10fc4a44445888a)) (q (w 0x18be2a9862e8afb 0x222fc55508bd 0x1584000455f8abe 0x156e2ad80008ac3) (w 0x4d2000c55d0001 0x162409a455d8b0e 0x16262c581348b0f 0x4d22c5c58d0269)))))) (q (q (q (q (q (w 0x16d414941358b1e 0x16362de82ac8527 0xb92156c5c10559 0x1734172458f8b9e) (w 0x1526335854885cb 0x163a172c64705c9 0x16e42b9458f8c06 0x15d62dc85748ae7)) (q (w 0x181a2bdc5b90af5 0x193c2e345b58c9e 0x165e32785968b73 0x161a149c64f0525) (w 0x19442c645878ca2 0x156e31f855a8b1b 0x16fa2c4c63f0b11 0x18942ca45bd8c7e))) (q (q (w 0x631280008b2b 0xab22c5c6250b15 0x17dc2ef42ad8c4a 0x157e2fb855e8b7f) (w 0x168a2e0c5f70b85 0x16dc2d345a38b6e 0x15862db85608b4f 0x52096c12d0029)) (q (w 0x4cc00a41398272 0x4be09780148267 0x52098c1310029 0x1c5400a45b78db2) (w 0x171e38f80148b87 0x522e6c71b0029 0x1c5c00a45cf8d76 0x5633a80148bbf)))) (q (q (q (w 0x51a003c007028d 0x440a3400d801a 0x51e38081468023 0x11aa234c2a308d1) (w 0x11c4234446b8546 0x11ae238846a88d3 0x11b22fbc16b105d 0xaac099446d8556)) (q (w 0x51e3b481468267 0x16da277c33309dd 0x1db42e145b78dc2 0x171e3ba85c68b87) (w 0x173a2e6c7730b99 0x1dbc2ef45cf8d82 0x5633d80148bbf 0x120a301c54f110d))) (q (q (w 0x26243ff46079122 0x4ec24e84f68c4b 0x20b431fc8e70356 0x936062824c8c8f) (w 0x4c600680070261 0x1ca2327c301126d 0x1b6c33b865180ba 0x19d617088128cd7)) (q (w 0x19ee24784911025 0x6422dfc5bf0b41 0x10407446bb8082 0x3a413046c184c2) (w 0x1c0632f84e88db3 0x256a38ac11312b5 0x157c2d047178242 0x1c7e18583448e37))))) (q (q (q (q (w 0xf223b4c2791219 0x24ac39e476d8cd2 0x1dd649289588edf 0x239a430c4d31059) (w 0x221e27884f70356 0xd12448c3ff0e59 0x1c37d492b865a 0x3aa49bc00d0022)) (q (w 0x3044924943800a 0x46c34d86bd1293 0xf644b94957823e 0x9e42a0495b8b02) (w 0x1c0625a870092e7 0x10024c4c3870791 0x26361e480bb070e 0xa7a2c2c5851249))) (q (q (w 0x11241fa83f7072a 0x1836431860c853f 0xfd24c7c44b12b1 0x22241e449918ec2) (w 0xf6404b899387ea 0x3043958995871e 0x44c08f86db0d36 0x1cb421786bd080e)) (q (w 0x1ccc160873b0842 0x1084396898f0e4e 0x10be39387330582 0x9b406289910a65) (w 0x265e44c8346931f 0xd144ccc31b0006 0x93427e83f49337 0x3044ca424d8a66)))) (q (q (q (w 0x29c05286fa89fb 0x267e25984aa933b 0x137a4d0c3ad0a7d 0x12ac25889a3834e) (w 0x25bc0e48966934b 0x190439e84eb0a52 0x179c2f084110c5a 0x25c06083c9132a)) (q (w 0x1a6c1ec81130db6 0xe3c08d86bd023e 0x259e39a872b091a 0xe3c4ab809712b5) (w 0x47c34d81130db6 0xd2c4b389578e56 0x1ce439d842f08ca 0x142425a895e92b7))) (q (q (w 0x1db604b876c92cf 0x3044ca84110edd 0x149a3b7c1130db6 0x1dbc4b446458c8a) (w 0x1a6c4ab811b0d7a 0x256c1f283b30e56 0x10bc39387330582 0x23c4280476f8e76)) (q (w 0x1b6c20884fc92b7 0x1a6c08d81130d7a 0x44c38b44fd823e 0x11941bd87148e2f) (w 0x1c5621785ab0e52 0x12844d3c9190bcd 0xc041658467078e 0x266c39449a9871e))))))) (q (q (q (q (q (q (w 0x132439b87351352 0x13f439e853b0966 0xf3c1f6873b085e 0x1c5439584630766) (w 0x1dbc39387330582 0x1c564b3873889fb 0x150428384b312bd 0x1c5439e896f121a)) (q (w 0x2064200873701c2 0x12cc2bc476f8696 0x11b438a895f0e6e 0xf641a587330a12) (w 0x100a2bcc11f0d36 0x6b407084db0622 0x1cf4486853b12de 0xf643b783ad0af2))) (q (q (w 0x484232837f0e56 0x1cec4b4811f0d36 0x10bc39387330582 0x1ffc2e9833c8af3) (w 0xbec39487350596 0x174e394835707fe 0x119c3ff88d1127d 0x1cdc39a87158a12)) (q (w 0x1cec28485d31032 0x174e1ff82fb0e72 0x19dc2e987690e79 0xecc39589690242) (w 0xb042bc83cf0752 0x1cb421787270e66 0x25c43f457989fa 0x38419e86db0baa)))) (q (q (q (w 0x174e1ff840105f6 0xbec36d80e10805 0x179c2eb833d1296 0xb2c2e98387078e) (w 0xd2c34d872b07b2 0x11943948969023e 0xf2a2e9c7350b56 0x18742eac8551052)) (q (w 0x1cdc25984670942 0x1743948819105a 0x44c33b86db012e 0x1a6c17d812108c6) (w 0xea41f2872b07fe 0x15e439a85d3079e 0x10bc39387330582 0xf9627e872d0e76))) (q (q (w 0x207c08f87750d35 0x15e620080bb0a92 0x182a2e9c81b078d 0x1db44ac45d78586) (w 0x15e41c3811f0d36 0x10be217872b12c2 0x1cb21fec3fd0689 0xf961f284fd085e)) (q (w 0x1ca2217c50912fd 0x44c44b44fd8e2e 0x10444c743e587ca 0x130425f88128af3) (w 0x1da616485c4897f 0x1db606f80db0df5 0xb4e2b085cb05a5 0x9323b7c3111349))))) (q (q (q (q (w 0xfd2126c411018a 0x260a3bac0c10822 0x1502414c5070a12 0x87428c487f843a) (w 0x18f631e83f291a3 0x15024a5c48b09e1 0x1af2468c53b11a2 0x66426349598512)) (q (w 0x24da0ccc4a70942 0x1c42b044c78e66 0xc0425283f90076 0x103c4ac85408077) (w 0x7c16a4937880e 0x148c0b2849685ab 0x1fc423384fb100a 0x185c31181990cca))) (q (q (w 0x193c1c5858d0b7a 0x66633189290602 0x1cdc18084670941 0x172a24bc4b30992) (w 0x25ec27a45bd8ac2 0x115c2e5c34b06aa 0x131a30bc8271076 0xb520f5c1f103d6)) (q (w 0x11542c6833d0b92 0xd340cc41f187be 0x14ba0ccc45706a2 0x259435e42d5896a) (w 0x116c22e840f07c2 0x11561a988271076 0x3044a6801d053d 0x45408686bd0db6)))) (q (q (q (w 0x1cc422d83550cee 0x188c261410d8df2 0xf84086869a822b 0x20ec2f983df07b6) (w 0x132430b410d904e 0x122c07f429f8e7a 0xa7c28485230a5e 0x198c43186650fe2)) (q (w 0x209c41d84570696 0x59425e813481ff 0x148c2978533041a 0xe2c284892d0b82) (w 0x3fc39b864f0332 0x43422b8351069a 0x198c41d87f110c6 0x1c9439888270cca))) (q (q (w 0x3fe22a87390df2 0x7c2086c4690a05 0x132424b87370602 0x102420587250e62) (w 0x5961e9840d0e7a 0x59420689370e79 0x209c33185d91252 0x59622a873901fe)) (q (w 0x11720ccc2b711a1 0xec39b41f18b96 0x1be439284b30992 0xb3416285c503e2) (w 0x1cac1c783c9078e 0x17a42f9883b1252 0x1c9439888270cc6 0x103439e84090816)))))) (q (q (q (q (q (w 0x59422a873901fe 0xbc4279403b8e76 0x134c42140ff89ea 0x59619c87270992) (w 0x121c0b08019029d 0xab41a8848f05ca 0x183c39287310b2a 0x1a6c04b86da8033)) (q (w 0x106c35e81170216 0x101c39681650e7a 0x21541e383cb070e 0xcf20b0c2cb0cca) (w 0xdf20b2c323063e 0xaec27884f303d6 0x148c24588d1056e 0x150429d8507043a))) (q (q (w 0xe402c856083d7 0xd2c1bc833d0cee 0x7c637c872509e2 0xa7e399834b1059) (w 0xcf401c801d0ac1 0xab40f8829e855b 0x230c1e583c700ea 0x1c9437c872b0596)) (q (w 0x148c245848f0b8a 0xe640f5873d0a12 0x5840b280190bba 0xf1c1e583a300ea) (w 0x209c42a87f10bb2 0x1c9439882cb0cca 0x101c01d84530672 0x234200cc8c30e56)))) (q (q (q (w 0x1cd201dc53b075a 0xd4c40440198032 0x230c00c873900eb 0x140403c83968033) (w 0xc9c26241618a06 0x59624684e509d6 0x7ae193831f0941 0x14ca00cc019125d)) (q (w 0x230c00c41f18caa 0xa7e28482d48033 0x14f2162c27904c5 0x20c1ce42cd8506) (w 0xc3c4bb82d58806 0x221a172c2bb0846 0x1c5c39742f185ea 0xb2c1e340198032))) (q (q (w 0x1a6c1ec842e861f 0x137a18fc73d023e 0xc9e25884ab0306 0xd3613a818304c5) (w 0x2c04183190805 0x268a18cc843073a 0xd4625584b1066e 0xbec280852d0941)) (q (w 0x3442008403070e 0x116a1c5c41b0d7a 0xe5e20d826d0c02 0x100c1c382fb10e9) (w 0x132c25543998802 0xb5616a83fe8813 0x102e26888c70a81 0x10be268827d0a81))))) (q (q (q (q (w 0x5ee2ae859702f5 0x1156332886f0a01 0x125e15b82bb07c9 0x130e22c883f07ed) (w 0x14f2187c38f061d 0xcbc1ff44c58966 0xcc41604595866e 0x172e26a853c8b2f)) (q (w 0x15722eec2750535 0xd0a30bc46b0b6a 0x9b4126434385f6 0xf1c1a183f2849b) (w 0xb521a1c5e10bd6 0xd463b783510576 0x632311c3110689 0x134429e464f834e))) (q (q (w 0xed41d688188cab 0x21d61b2845a8e2f 0x13a21a8c31106a1 0xe1c2e948c7886e) (w 0xc3420445d39032 0x20641fe8402861b 0xc442e944098622 0x24de3fc84588ba7)) (q (w 0x17224a3c9470941 0xa0c26345c98b1a 0xc443f14959850e 0x258646b852292bf) (w 0x24ba1a1c38f0685 0x1cd24b2c72f1186 0xbac1a349678ffe 0x25ee047898892ef)))) (q (q (q (w 0x25fe242802105a1 0x159a4c1c32f09e1 0x7bc263456786d2 0x18fe197863e9313) (w 0x221a4c7c82d068a 0x18fc41649839306 0xd1c17588868c7f 0x268e41d84589337)) (q (w 0x15924d2c59f03f5 0x10dc22e4565846e 0xf4c22e49ab89ca 0x26be1618822935b) (w 0x17842e949b188ba 0xd2c397845d0bf2 0x1ca44b284070812 0x1cac46184098032))) (q (q (w 0x1cbc4b2840d0e5a 0x155c17188688ba7 0x2741e280370906 0xe1c20080bb129a) (w 0x14b4281850100f2 0xd1417d84a70942 0x23c4307845d0696 0x198c33285f91252)) (q (w 0x1cc439a84671002 0x104c20386f90e4a 0x2594206872d082e 0x1cdc00c87290e5e) (w 0x1cec39e85d30e56 0xe2a01bc72f1186 0x119c331892911e2 0x34420183110e6e))))))))) (q (q (q (q (q (q (q (q (w 0x1cb4203841b0d7a 0x1ca43978965081a 0xdc36d87350032 0x117201bc73d0e76) (w 0x25e422e40d19046 0x11744d783c685c7 0x200441385f90bd2 0xe3c39780190e52)) (q (w 0xe2e396873b0e56 0xf1615d84d311a1 0xe2e39788c30715 0x122c27184f10e71) (w 0xd1c25982c30906 0x183c22e84a10696 0x198c33285f91252 0xbec39b84671002))) (q (q (w 0x101c39783ff1032 0xe2c00c872912ca 0xff2296c73b0e6a 0x23c422e83990696) (w 0x200433185f91252 0x1caa2e9c73708ce 0x14b42e9838b0812 0xdc4b284070e5e)) (q (w 0x1cd400c87290716 0xaa429f44098e76 0x16b4041818d04b2 0xc4420584030962) (w 0x6439484071032 0x25942cc80370716 0x147c4bf8482806f 0x21a42dc84cf02c2)))) (q (q (q (w 0xf4c392873107be 0x24a4478860f03d6 0x1cdc23386630cca 0x641f6872f006e) (w 0xe9439d87350716 0xb0201bc9650812 0xaec26d41eb90c2 0x21241fe83fe8717)) (q (w 0x10dc275430b8616 0xf221fec3651056 0xe3c1e34409871e 0x10de24684ea8817) (w 0xf92267c8150a51 0x22241e6452d920a 0x46c01b43cd87e6 0xb0c334840a8b5b))) (q (q (w 0x24ac21d45b9868e 0xf3c2dc872a8ba7 0x1ca401b8497109a 0x1cb439387330032) (w 0x16c62d8824e8b73 0x21342dc85d308c9 0x1ca43938733092e 0x16b62d680370032)) (q (w 0xc7e395831f006d 0xbd41748439110d 0x1ccc24b884d07ca 0x213418f871f0e4e) (w 0x643948037092e 0x16e62d687270e66 0x1ccc24b884d0c45 0xeec29145d38e4e))))) (q (q (q (q (w 0x21bc3f884830a02 0x122c23386650c1e 0x174c39b89450e6a 0x119418f872b0a12) (w 0x125c42685ad0b72 0x1ccc00c8729006e 0xc7e39d873d0e4e 0xeee39d89570e59)) (q (w 0xc2c29645ad806e 0xc7c2d6842508ca 0x1c9c3998497109a 0x6600c8729006e) (w 0x1cba01bc9590535 0xc7e00c84fd0aa6 0x262227ec95b0bc5 0x15b4127452d83d2))) (q (q (w 0x16e62a980188b5b 0xeee2dc83bb0e5d 0x265a042c0850739 0x100413c80e7000a) (w 0xecc1d4890d113e 0xc2c08d81130582 0x1ccc393842506de 0x1cf439c836f120a)) (q (w 0x154c2a585510e5e 0xc2e1dd8019063e 0x1cbc39e85af0e71 0xc7c2a9854b0aa2) (w 0x6600c83bb0616 0x2272185c1ab0a79 0x116218fc10b04ee 0x131a1ddc41b0c02)))) (q (q (q (w 0x20aa2dcc5dd04e6 0x7c22e9c365118e 0x9c440941f18836 0x19a63fc89668c03) (w 0x205608c86771056 0x1af420d866908b1 0x642a28509102a 0x1fd624687f48cd3)) (q (w 0x1404281838d03f5 0x1574304859d08d2 0x1cea1c6c4bf0ac6 0x143c25f44698a12) (w 0x124c1c6450f8a22 0x9c4137826d092a 0xa7c29785230ffe 0x19842a285090a66))) (q (q (w 0x1fc42fd88630bf2 0x824086438d8bfa 0x12d443484bf0b6a 0x14c420984170926) (w 0x14cc29385230ffe 0x17e433085450a12 0x17f43f885fb10c6 0x144611d8528821b)) (q (w 0x1cea2cec545092a 0x1cf439787390cd2 0x12fc13785328b6b 0x13ac27484950a3e) (w 0x17fc2fd862d10c6 0x1af433b836508b6 0xf8434d8117023a 0xa6c0e483db07be)))))) (q (q (q (q (q (w 0x151437c87250e62 0x143c29a451f8032 0x56c2fd88630a66 0x22741b285b908b6) (w 0x1a6c08e810f0cee 0x99c14b83df07c2 0x1c9439885b50a3e 0x1ce400c85450df2)) (q (w 0x19a228fc73d0e5e 0x45c34d873b07c2 0x1ce428f841b0d7a 0x16d228fc72f0e7a) (w 0x147c122869b07c2 0x614131451f8e5e 0x16e625a88d88b6b 0x19a62498495097d))) (q (q (w 0x15f240ac18b04c9 0xe3c4454823881e 0x7940e248618816 0x100c04183fe9117) (w 0x227e3f885228107 0xea61d883a90801 0xc6a1d8c5e111c5 0x231e1a383490656)) (q (w 0xfe61fc8889078d 0x12c4256832f062d 0xf9c15b83ea9113 0x14a4405848687cf) (w 0x6a40d5854087d7 0x98c040825e9017 0x238e1d6851891b3 0xd3c19e832109c9)))) (q (q (q (w 0x1fa431386130bb2 0x24ae41c8400869f 0x1402178c2f10c7d 0x69c0e146358c6a) (w 0x4ec0ed88b0928b 0x1ffc479850092af 0x12140d984a291e7 0x18b4308891909ce)) (q (w 0x256e32d81b38a86 0x101420183ab0b2d 0x25960ab81ce8b2f 0x259e097812d038d) (w 0x12aa0e5c0df0395 0x165a327c4b10c9e 0xb9e1a4834505ce 0x52e0a6814b11d9))) (q (q (w 0x14fc29e83370869 0x25fe233850092f3 0xa7614e85c905a1 0x23b22e4c3310709) (w 0x1772151c2a308e2 0x17c341447183d2 0x156c2b8804e9313 0x15c60d684de809f)) (q (w 0x265e285850d1025 0x26be05380a5106d 0x25f41ce83ab0805 0x25f64d781088757) (w 0x136a4d9c5070ffd 0xa6c29e89b58356 0x235e46b8530936f 0x14da4dcc2230211))))) (q (q (q (q (w 0xdb44cd453785ae 0x109c4d0892a9337 0x22624d0c1bb056e 0x119c25149bb86da) (w 0x26fe3d289bd82f2 0x14c24e0c1130045 0xba444c49c3896a 0x271e4e0883c938b)) (q (w 0x126024804b11d9 0x12c2025c4670a05 0x19c2476c4ad065e 0x19f24e4c05f00ca) (w 0x27264e486e300b6 0x13aa4e5c3530cf9 0xd4c4d549cd86ae 0x2fc36149ab8aaa))) (q (q (w 0x1b424e7c7430dc6 0x27463a986f3017e 0x23b4256857104c5 0x121c0dc88008ae3) (w 0xfda0dcc2cb0fd2 0x151c2a2840f12d6 0x274e148873a92d7 0x1f0c00680070b8d)) (q (w 0x7740ec800693ab 0x7740ec813093af 0x1c09781c093b3 0x1c0968147001a) (w 0x1c37f49db801a 0x276a4eec74d001a 0xf4c2be49db828e 0x27861c7857c93bf)))) (q (q (q (w 0x276a4eec01113b9 0x1bb441a89db8022 0x1c00685b693c7 0x279637680110dda) (w 0x279e29e83b50a31 0x23d429249e98a82 0x151446b852491eb 0x7024f5c4b5091a)) (q (w 0xccc47349ed8452 0x4224f7c4f309ee 0xd544b549f181b2 0x14242bc49f38602) (w 0x3144f949f5871e 0x24de49b852693ef 0x89425681ad04bd 0x15e2236c18308da))) (q (q (w 0x85c12f4579871e 0x5b40b481c093f3 0x13444f3842e82d3 0x96c084416d84fa) (w 0x69c112825e885f 0x27ee3f4848493cf 0x277e2a2838f13bd 0x255a0b9c1730a31)) (q (w 0x8444fc49fd89aa 0x5ce0b9851693f3 0x27fe1aa83650f09 0x2806206840f0da9) (w 0x19e435f89f30e8d 0x37c501c7510e86 0x280a502c0bb01ba 0x280e05d80d901b6))))))) (q (q (q (q (q (q (w 0x173c37f89f310f1 0x280c00a85df0e06 0x22c243cc0bb140a 0x248a501c143099a) (w 0x272c22e4a0582ae 0x272e2a385451056 0x151c2a281d10ba5 0x208e2a28822940f)) (q (w 0x1cda504c3e10d25 0x23ac27b49f393e6 0x28361b2862e9417 0x1ce2507c05f0e85) (w 0x19dc39a872f141a 0x103c35f4a118d36 0x17dc1a34a138e92 0x285e0708262942b))) (q (q (w 0x1ca435e89f30e5d 0x1eaa4f9c6770e5a 0x280650086c70836 0x2866340805f0ef5) (w 0x1f422b4c5690f0d 0x14243474a1b8a12 0x287e02f8a1d8d22 0x24de2a38545126d)) (q (w 0x264a510c3e10a12 0x179420449938a8e 0x288e19b84da8bcb 0x54e4f281530389) (w 0x10ea444c1871111 0x2312512c2b5056e 0x288c29f48c59402 0x86610c8a018a7a)))) (q (q (q (w 0xd2c1ab83450dc5 0x289e1f085d29447 0x5f40c28153025d 0x54e13981c30dc2) (w 0x76e0f081db13c9 0x6ac09d814113c5 0x83419186748dc3 0x14bc272819b02c6)) (q (w 0x66e2a684e70a62 0x8ec11c83e3097d 0xe0415a8382841b 0xe0e24684e68703) (w 0x19d6104807303f5 0x23fa4f1c2790535 0x119243fc4c910fe 0x7bc4f14a2991d6))) (q (q (w 0x28b6264853c9457 0x8fc44e82831101 0x216642c853e945f 0x178a1bcc3790581) (w 0x35c20045e390c6 0x18d631a84829463 0x1b9a519c1790945 0x154c3dc4a35881a)) (q (w 0xe3c1e64a378a96 0x230e461872e879b 0x1caa51cc3d90d39 0x1e3251dc69b07b2) (w 0x1a9437283e10226 0x28fe14783d9147b 0x1a541e981130d51 0x28f61478a3d147e))))) (q (q (q (q (w 0x1aa251fc3d90d31 0x1a92520c3d307b2 0xdfa521c78d07c2 0x4b21bfc2b70576) (w 0x290a522c0db01be 0x18342424a439482 0x764143829a8c1b 0x29260a889e4948f)) (q (w 0x1b92525c10f1479 0x47c3748a4d87a6 0x28f6525828f147a 0x292e142828113c9) (w 0x2792527c1890385 0x2722528c1ef03d2 0x7121bdc36f06f6 0x266a0b8c17102d6))) (q (q (w 0xc6c3f2499b856a 0x20fc441431b856a 0xd1c17d834b07ee 0x21e241fc4470692) (w 0x38406781111112 0x211409986a10212 0x9244f8887d025a 0xb2c4a040cf8226)) (q (w 0x1714030856090f3 0x220e28982c090fb 0x1372277c1ab09dd 0x153438344dd88fa) (w 0x4c600881308e0f 0x186a2b7c54b0add 0x111c204461b8a9a 0x22260a189fc8813)))) (q (q (q (w 0xc3a225c44b0ee9 0xbbc482430f8892 0x1126011851e85df 0xa8a221c4431355) (w 0x50c236412b8256 0x5b60a0816c8547 0x2652236c8511085 0x6ec2cb451f888e)) (q (w 0x19162a286448b2f 0x280a15fc2bf1341 0x154440b47758276 0x210e2a5892c902f) (w 0x12fa482c54d1215 0x111c1fc44bf88ea 0x174e2aa85d287f3 0x7c2334c4730cd1))) (q (q (w 0x11d4287490b8a9e 0x496092814a8a1f 0x28420a5c4730cf5 0x154c171467b8046) (w 0x24b62a98a2685c7 0xc5a18cc8510631 0xc5e25584ad008a 0x102a098c1470261)) (q (w 0x154414f440b888e 0x255e0a18956853f 0x21821cbc54f072d 0x111c1e64861888e) (w 0x265622689a8879b 0xd0a0dcc44d0371 0x15440b24447888e 0x11360d384da82cb)))))) (q (q (q (q (q (w 0x82c0fd803d0e35 0xfd41f980710132 0xe3c20485050a02 0x277201ec54708ce) (w 0x1407340718e9a 0x107425f40e78006 0xfce1c788228417 0x10f62a2843d1281)) (q (w 0x204a38dc4070801 0x3c420a8419033e 0x30e061808701e6 0x2782095c0570255) (w 0x2506207819f818a 0x67e51e8545033d 0x250a4d0c4670909 0xb9a4a1c1090006))) (q (q (w 0x276c26349a98622 0x13dc27a847b035a 0x192c20d89a29357 0x131c26a85290e7a) (w 0x151411b8243047e 0x277651e828d0a8e 0xeee2a385450775 0x11642fc88cf128d)) (q (w 0x119c51e85470a8a 0x53a4a3c28d0e6a 0x183c24284830042 0xd1417d84a10c3a) (w 0x251c20a858d0b26 0x56c39a873b08ce 0x1cf426489590e6e 0x277414d82670776)))) (q (q (q (w 0xd541ad83610e52 0x1c9433b872f0d7a 0x122c0858a3d0e62 0x44c27a84b309ee) (w 0x16361a5828d0222 0x251e11f82830535 0x278645989dd93b6 0xd5434849f189aa)) (q (w 0xd543614a038f12 0x9b41dd4a118cde 0x28f45018a11144f 0x1140d3819294a7) (w 0x29561a281c30952 0x142452bc8d70a45 0x122c51e85450f6e 0x121a52cc7b90966))) (q (q (w 0x296252dc6530fd2 0x294c3dc86c904da 0x12cc2c689f114aa 0x42c27b84f508f6) (w 0xd2c12481110226 0x27c651e8a268b1b 0x54452582290535 0x1ae4124889d038a)) (q (w 0xa3c25986f713e2 0x294e11f829a944f 0x1bb45258a5993b6 0xd2c51384f494bb) (w 0x8fc4ed4a278b1a 0x28945144a5f8486 0xadc530c439144b 0x14d41658a5a94c7))))) (q (q (q (q (w 0x151451484070dca 0x13dc245828f0dda 0x298c37184f50966 0x17dc24e82b705ea) (w 0x1ae413685b70026 0xa6c145813d0dee 0x71437781570292 0x13d426686ed14be)) (q (w 0xa3c124889d09ee 0xbd6124889d149e 0x6b4266c2b511cd 0x544114829b093a) (w 0xbd4124889d038a 0xa3c51386e90236 0xd2c2c684f509ee 0x7140a889da944f))) (q (q (w 0x289c26a8a2f1453 0x163444e86ed09ea 0x16361a5828f0492 0xc3c244860908d5) (w 0x22142f087e9055a 0x151422b84410bf2 0x10344ef44418a8e 0xd144dd834888d7)) (q (w 0x42411981c48913 0x50c0d388b08c13 0x1cd24ddc8b30386 0x44c397843d0596) (w 0x28f414686090e56 0x12cc45846098b1a 0x1e243be86c313e2 0xa6c14181130216)))) (q (q (q (w 0x22cc4dd8a5f13b6 0x18243948a278efe 0x11043db4609851a 0x228c1c782cb0e3a) (w 0xe5c3cd471d8542 0xc3a527c6c50f1a 0x17bc3d887b710aa 0x151438e83f50afa)) (q (w 0xe5c3d5471d8a8e 0x1bc38e86c70f3a 0x9242a380eb118a 0x2912075c0bb147a) (w 0x12cc52780eb0566 0x151c4ed88b10506 0xa6c0ab81490b1a 0xdf44d540eb8452))) (q (q (w 0x3ac0a282b9057a 0x44414682290536 0x9240208193093e 0x26ec513810b0226) (w 0x18240e281c31166 0x122c11b852881d7 0x69c0d284f30536 0x28f41248545031a)) (q (w 0x13541cb873c8567 0x144402442bd8966 0x3d407b80870112 0x99c143873d0836) (w 0x122c1be8335035e 0xaf427984f501fe 0x1a6c39287310df2 0x17f43f886050af6)))))))) (q (q (q (q (q (q (q (w 0x151451e845d00b2 0x19dc394872f0a8e 0x22c2043c58d051a 0x3d639984f302d6) (w 0x1db41148155006d 0xe5c39e84c913e6 0x16342a380f50966 0xa3435e872f0176)) (q (w 0x10415940378222 0x90c11f84c681eb 0x84c0408204835f 0x21c0d7829b046a) (w 0x1af405d8249006e 0x3d40838111021e 0x28f422e85fd0fe2 0x1cbc2a3858d0a8a))) (q (q (w 0x261c2944037851a 0xda043c5fd0fe2 0x1824075810b0226 0x117415e8086806f) (w 0x151c2a28237035e 0xa3435e858d147a 0x4ec0d688b0810f 0x22c2075c28d0e66)) (q (w 0x6ea07ac28d0e66 0x1cb441c80090eda 0x20a4203872b033e 0x3d409e828b0e76) (w 0x3ac399824901fe 0x44c39780870536 0x3ae146810b0d7a 0x119c24188e50941)))) (q (q (q (w 0x132439d87370e6a 0x3ac25983970e7a 0x233c3f486bd0a46 0x11742fe87f10bf2) (w 0x16342a28a3d0216 0xdc089872f0a8e 0xe3c44840eb851a 0x92c17d8505070e)) (q (w 0x119c39584a30942 0x14e439d87370e6a 0x12cc1cb873d0992 0x17e433088cf051a) (w 0x151c2a28a3d08ba 0x13cc24580ea81eb 0x1cbc043829b01ea 0x44c2c6810b0d7a))) (q (q (w 0x13b41a34087851a 0x12a44f740eb8bee 0x514458848901d6 0x26ec45981c30516) (w 0x3ae0e2810b02ae 0x3d623d847d09e5 0x276c14d828301d5 0x22cc4dd80f514be)) (q (w 0xde1248037010e 0x21e3c482cb0f99 0x1bb4075c9bb14bd 0xdc1478249113a) (w 0xace0d689568497 0x71415ec1511161 0x71444e43358dda 0x12721bec249006e))))) (q (q (q (q (w 0x13dc17a84cd899a 0x28bc37b83970dd2 0x12cc2a386ed13b6 0x54452e86b9066a) (w 0x227414d82b306fa 0xa3c01b858d0492 0xc3c37242f58496 0x16dc04185e10dce)) (q (w 0x14c40c484a90ca6 0x1b8c37a86370386 0xccc1b7846111ce 0x1bdc1cb86e905ea) (w 0x29744ed86b9145e 0xdf40a881570dde 0x99c15983350966 0x151c2a2824b0536))) (q (q (w 0xa3c376858d147a 0xde1248037113a 0x7c62a3854503e1 0x92e2fd88630c35) (w 0x42159c2cb0879 0x103c0cf42f59166 0x1cec395872d033f 0xcce14686bd0e5e)) (q (w 0x11744e589ff0d19 0xc3a19ac5470a8a 0x22521bec2cb1126 0x13ec24143978a8e) (w 0xacc3cb44ed878e 0xace1aa8a3d020e 0xb2c24683b10795 0x21e21d8c5470a8a)))) (q (q (q (w 0x16361a985118a8a 0x182637481210ce1 0x8f230dc35306ae 0x185a38ec5870b4a) (w 0x1fc43ff810d041e 0x12343e6410d8bfa 0xfae2a283ea8c2f 0x36c3c6840b0f39)) (q (w 0x2942f487b70212 0x114243812d0c26 0xd1c1a281c30586 0x1a0c1ab877d0d42) (w 0x52451e87eb0f62 0x44408981c502ae 0x103c340476d8696 0x42422c80db1053))) (q (q (w 0x4b430980a51076 0x70c1618045090e 0x12343508347068a 0xd4c1b2867d0cde) (w 0x151c2a2876d101e 0x55c0a48037147a 0xd2c088810b038a 0x1e9c0cf87d48edb)) (q (w 0x29408480db0f2e 0xd140e180450b9a 0x1b443da868d13fe 0x55c01b834b0eda) (w 0x4440858113038a 0x20fc17d85588edb 0x1e5c3d3840f12d6 0x151408480bb01b6)))))) (q (q (q (q (q (w 0xb2c2204559814a 0x28f44fb840f0f2e 0x1f243b887190292 0x110440187a68883) (w 0x1bc05285590f0a 0x42c36881c502ae 0x44c3da81110d1a 0x4222acc76d006e)) (q (w 0x1e5a43cca450566 0x31441184410722 0x28f43c288790f4e 0x1a343da87c902ae) (w 0x110602288fa8723 0x173400783910386 0x55c01b86d10ab2 0x4440858113038a))) (q (q (w 0xe343d445598eda 0x1d7c3cf87ab1047 0x151422e896b0e12 0x21843db48798a8e) (w 0x1b4a448c78d0f3a 0x17e436286c70686 0x2314448845d10f2 0xad415b843511a2)) (q (w 0xb0c19f889914aa 0x28f412485470a8a 0x15643b6810b0226 0x23ec17d80db0176) (w 0x110409680a50212 0x7140ab86a10386 0x1b2441f86c6867f 0x15ba41fc5450d8a)))) (q (q (q (w 0x1edc3dc83f70ec2 0x99c41f88790f3a 0x297c468829b118a 0x5fc25484350572) (w 0x231c19588cb070a 0x23ec17d833f068e 0x29408480bb01b6 0x1a840e18441025a)) (q (w 0x55c01b8a3d0a8e 0x4440858113038a 0x1712096c5590eda 0x1edc15683c70712) (w 0x2bc2ec85e90b1e 0x121c1cb8613069e 0x1df43c682cb07d6 0x1d8c3d687b10d52))) (q (q (w 0x151c2a287eb0e1a 0x10f215cc06f147a 0xf1c45388a301b6 0x11742fc87e90bc2) (w 0x242a195c5470a8a 0x151c136833f8a12 0x200c3d1434f947a 0x110605287cb033e)) (q (w 0x1dec3c488390a75 0x1e1c259819f069e 0xb2c28384e50efe 0xcac22087ff091a) (w 0x1fc42ff862d0026 0x151451e845d0bfa 0xe0416d82f90a8e 0x44401680370936))))) (q (q (q (q (w 0x55c15c83e702a2 0x44c0878559025a 0x4e3b681c50292 0x139411c819d0255) (w 0x18bc02c848509d6 0x1de433f859d091a 0x1fc400986a50f26 0x17fc2fe87e90c5a)) (q (w 0x1bc15c845d0bf2 0x52451e85470a8a 0x4440878113038a 0x4e09685590eda) (w 0x157c2e283290185 0x20dc3cc80310a16 0x1de4163805908ee 0x166c2d281d7047a))) (q (q (w 0x83c09a85630b0e 0x1394294819d02c6 0x229c3ee87df09d6 0x15ec3f4862d0fe2) (w 0x17e42ff85fd08ee 0x151422e82e30c0a 0x52451e828d0a8e 0x1e343c9848d02ae)) (q (w 0x15643b68113038a 0xf2202cc013025a 0x13ec018855f0126 0x1a8c3c38703026a) (w 0x11dc0ce8163041e 0x1f743ef82cb059e 0x121427584e50a52 0x151424688a70ffe)))) (q (q (q (w 0x17e43f485e10a8e 0x17f43f885ff0c5a 0x4244bd892a8063 0xd3c3d187cd148a) (w 0x170c3e5800f033e 0x17e42f080310f76 0x28f42a3854508ba 0x422018c1570292)) (q (w 0xe5c3ce808f0396 0x1df43db82cb06fa 0xbe401887eb0f62 0x28f402c82db07ce) (w 0x55c016849b0292 0x1db40e28151021e 0x44409683810ab2 0x4e0098113006e))) (q (q (w 0x1fa445382cb0d89 0x1b0c364845d0bf2 0x156409680130d9a 0x1514089810b0eda) (w 0x7140a48a3d0a8e 0xc614189e48027 0x1bdc02cca470536 0xb1c0b182370a1e)) (q (w 0x1fc445384eb0a52 0x17fc2fe87e90c5a 0x117417184430bf2 0x52451e85470a8a) (w 0x123436b86df02a2 0x1bcc30d81c50dde 0x1be1478013006e 0x157a018ca470061))))))) (q (q (q (q (q (w 0x176409a833d0072 0x184c04980990472 0xe5c1f581d303aa 0x1b941658831114e) (w 0x47c09086950ce2 0x1b8c30d806f0dd2 0x52451e85470a8a 0x123437586d70dbe)) (q (w 0x4c37981c50dde 0x1b9a01cc28f006e 0x101c20880bb0802 0xf1c07c80f1070e) (w 0x2b42bd85e90092 0x185430980930132 0x28f42a388a7072e 0x123437586d70dbe))) (q (q (w 0xa3c37b82390476 0x2b631b86f480df 0x82c29940c3851e 0x1ffc32188630a62) (w 0x1bdc03782c90186 0x8e414d82670062 0x28f42a282370476 0x1b5c36f81510292)) (q (w 0x71437780370de6 0x484338811f0d2a 0x4c147811b0d72 0x104430586e68063) (w 0x9b44f586450de2 0xfac16186f70186 0x1be147848d147a 0x1bc0a8822900b1)))) (q (q (q (w 0x52408d86b90062 0x4c37981c50dde 0xc601c828f006e 0x192c161883b01a1) (w 0x151c2a2852907d6 0x229a037c48d147a 0x192c3f4883b1362 0x28f42a385450c82)) (q (w 0x17e408689fa8187 0x27c422c84b50982 0x151c2a2826d0836 0x13aa068c48d147a) (w 0x1a54316811d1022 0x11642ce81630bfe 0x1514061841b01a2 0x1b5c36f8a3d0a8e))) (q (q (w 0x1bc246828f0dd6 0x1394164850e8187 0x17fc3f4862d114e 0x20ac11d82e30bf2) (w 0x45c338869506ca 0x1bdc06186b90232 0x1ba4037823700b2 0x28f42a385450062)) (q (w 0x1b5c36f81510292 0x1bcc0e286ef091a 0xe414780370026 0x4e14780130dca) (w 0x1712018c24912d1 0x44433d40398a16 0x92444e8969021e 0x1661468013006e))))) (q (q (q (q (w 0x2602024c04900d5 0x1ce423384b70ed2 0x1be39a87250e62 0x12b425580450319) (w 0x158c03787370187 0x139427584b3033a 0x1cac24687ff0a16 0x1fc42cc87350e76)) (q (w 0x17fc2fe87e90c5a 0x8e41b2882b0bf2 0x1cbc34d867702b6 0x43c088828712b2) (w 0x151c2a2829b12d2 0x1ce4124889d147a 0x4c39886f9006e 0x16602c8237051a))) (q (q (w 0x53a037c1130891 0x16403740d18b26 0x92401b8013113a 0xd3c39d4013851a) (w 0x1cbc01bc73d051a 0x227408586bd0062 0x8d202cc28d0492 0x56409c806f83fe)) (q (w 0x1c9c47e899d0a6e 0x193c17f873681e3 0xe2417d80df0b8a 0xc0c21e8093055a) (w 0xd541658511078e 0x20e416e80f10e52 0x166439d872b0666 0x17e444285e100b2)))) (q (q (w 0x151c2a2840708b2 0x1cc437c8733147a 0x1cbc39387350e4a 0x7bc263810b0062) (w 0x7cc33b81e9035e 0x2274087869b0026 0xb0202cc28d0492 0x144c269831901e2)) (q (w 0x1c9c399853f0a82 0x7bc263887f035e 0x42c018833303d2 0x92444e8013052e) (w 0x1cbc01b8059051a 0x227408586bd0062 0x18c28d0492 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(9,11811676219),(10,657604719695413264),(12,95663820357678),(17,1835103),(24,132502828605499),(28,123314750656774361684967490),(29,139104060408019),(30,2268352339660451890939053325606752926706107787283620184089),(36,24846642980786600741089406530492738447876611440646),(37,13651113095330943262770),(39,1541626551262151097847801211600902),(52,1053944579265749130),(55,828761848379785363),(56,837768498281513018),(58,38689795628729638756933694),(65,120960977551507),(66,14228807859),(67,1135020364117237831),(86,138549069258782),(97,8707921672960638042284),(103,56523739179598271273287743),(104,1765436345381347334),(115,837756402579759239),(117,1085492866938437807),(122,16175112368),(127,132506990485680),(130,232759326963731768409197854742),(138,14610325769466728251436),(146,2089335797133173826439968242941962),(151,873792345753075846),(152,1026919683100868776),(153,124804368777350),(154,14905419600110310195234),(155,873791246241448070),(156,873797843311214726),(163,107214464712872),(165,259998541189180248672323338274),(169,57128644851804548166205470),(172,95668787273862),(176,916177787583101432530488442964),(178,500916249433730844048614312445708524388418),(180,101716571013289),(182,139103993028781),(184,15637799081),(185,134706013634740),(186,7342632900436203716742),(189,2028384577127457100133599765872650),(199,1053944579064430763),(200,1053937981860438154),(201,1053944578930204810),(202,1053943479552794762),(204,139104060408009),(205,34714767393885933500583382057903757640672481845282),(207,34760196392146287500681245),(215,101716503920686),(217,8620303888645783627377463232553007),(220,124826313710124323868106799),(221,14698438810),(229,8265127720761850642528),(231,1053944579131490442),(237,8892141388779454971934),(245,76473450448206100537344194),(248,37783211944479808920453149),(253,1378133375302656018),(256,623994624443480996675914637468),(258,102266662445202),(262,20771479616325678146481940790360948761),(268,76473413581726355199271084),(277,9298244482926741102748),(293,13023964328121953124412),(294,517286693199637728055689100903967705489437),(329,1751934893556088862),(334,247614002861602096447494873094),(335,14020088509202183315548),(337,129205167136941),(340,16443400338),(345,39880065150566202390311843840752312337),(350,8892393618396201476263),(351,1139531116543705242),(354,139100771664026),(358,139104597409973),(360,12027664488512367419398),(361,2068998919981883390543564107759622),(362,120960977633482),(364,1135030266232520860),(365,13826056326),(369,4280113052794485407824),(370,129207717552333),(371,8412701699742960730266),(374,68010231800578658364448798),(375,14564319433),(376,623994626214566606479017214155),(378,1026919682832433299),(382,26296350451642499535708185),(385,38689205292379186219532358),(387,12175256455500821782538),(388,12175328519691929477130),(389,1139544858761240749),(390,1085496717980852429),(391,103367400792108542938767439),(395,8707921672962785788108),(396,8634067138824843673804),(397,1053962173465305226),(399,103915527053375),(403,76171182131347189529133243),(410,106394327491063442544721983),(415,37783175050994961713954845),(417,8377150211930636942867534420050007),(422,129205167038618),(423,4612203985715077799965),(424,9298240006267967594703),(444,72846193301957052991029393),(445,1085491219281461295),(447,1080981022584717456),(448,1080987069898670224),(449,13577380161132188983344),(453,1080994218402029740),(454,480499473612556158816159750003381940535325),(456,21925022523850686874433403267207513380782749474845),(460,7505387898412236316570225952514146),(462,14228807826),(463,14631461010),(468,120411087610010),(469,8080583734224185606283),(472,279805581965369832403850690582),(477,37782916796574629567627293),(482,139104395952333),(486,34760011924705551143452694),(498,8301953677456122576942),(499,15034163352),(505,284755528844466903999616098330),(508,27506309415048039130251290),(510,316946806048821131826755403793),(516,12618090910408166268950),(517,12618090910408166268998),(535,842271548085887126),(536,9335079445721964413122),(539,13577380161131853250608),(540,1058466322915647686),(546,316941969755170284161674199062),(547,1022601344229814078840305811543),(548,1135039062526509102),(549,12765709898993713274909),(550,1080994218401956011),(552,13825720415),(554,38689906390261073732845630),(559,34155954870292205648936977),(564,95665901183022),(565,37783175050993312379428890),(566,8634067138824709456076),(568,132503702012077),(580,132505044336774),(587,1013427025824710702),(589,16108036264),(590,15638003880),(607,2535581007851665260734022372622370),(609,316941969976585272188461465626),(610,139104597016685),(611,810743601982406702),(614,9298226494919799046312),(615,4722834908913844338744),(621,1080994218401956012),(622,1135037413930541228),(623,1135039063399170220),(630,59489889685172163831209950598811803718),(631,130307833077937),(638,1544798451580813394),(648,255044967790932805512935759894),(650,16913440980),(651,16913440948),(652,16443408564),(655,34760011924705548257411097),(662,1085466478122483758),(667,132505044328583),(676,237503102304318),(683,14351864145614343323654),(685,14647012050793696149510),(686,14315123789751604543522),(687,14942159955973048975366),(688,15089733908562725388294),(690,1693488162481897560),(691,8892357580805304344770),(692,138552290484302),(693,3514655),(694,3547451),(695,1711436585595797564),(696,76171182131347188388020378),(697,3547409),(698,3547417),(700,2596457949340327102683570799861789),(701,3547421),(702,38689205310399632647012378),(705,68917073748282960456048834),(706,38689094607401245508583449),(707,14499591230488700059682),(708,14647165183078376472610),(709,14794739135668052885538),(710,279805582297415733729370300438),(712,120960977199251),(714,130306826453197),(715,8412701700842472407194),(716,227),(721,3350835),(723,3350841),(724,114852675792886373586575389),(725,1085491220020134095),(726,15975159623998677270554),(727,9335137992516986142927),(728,12802319643320634392602),(729,14020592919508079771708),(730,846779546028163211),(731,711649014735487006),(732,316950433158366410535554383914),(733,2028448957264014187361744988487686),(734,12064467880474358923270),(735,2777395),(736,14942313105852063088706),(737,80273610948710),(738,15052993570294320398402),(739,80273610948722),(740,8855446083207178027152),(741,1139544862318100653),(742,1080944184179867760),(743,702641815480746012),(745,34156139337734042256015377),(746,127247117292271189629788182),(747,129207314800711),(749,12685009062),(750,102816686669997),(751,1053922586415644778),(752,3383639),(753,3121495),(754,2596433184796368979650289248952342),(756,3514711),(757,3383643),(758,3416411),(760,264948790558054204299589271594),(761,3514715),(763,15637995687),(768,170157800514327138535910292746713447022621),(769,563003285842886718),(771,1544791853705740358),(772,86867861291024),(773,129207314800838),(774,1715928639545819174),(775,3449191),(776,3481959),(779,138546787524713),(780,111225898279992692725637137),(781,711630868967972894),(783,10551960980964509982742),(785,129207314809039),(786,287236245069065002984273494086),(790,3481969),(791,34155954870293304623693849),(794,35063091988392191936053318),(795,1134993975368638494),(796,1139543212648317098),(798,287236849347507371761057022026),(799,76171219020332837100937416),(802,37783211921961810783600696),(803,76171219020332837100945608),(807,8670987639222433071242),(808,927837183837200401),(810,1139544861915447469),(811,132506252337354),(814,132503769120937),(815,202868486029374),(816,3383667),(817,228707009282110),(818,230906032537662),(819,233105055793214),(820,309519165997612314212440637474),(821,927837191354318894),(826,1378133375638200343),(844,684627416971264024),(848,1695939),(861,1053937981860438171),(864,539798683541831705747122258066),(876,539798683541831698600162377866),(880,8744598960287524306974),(893,783706608773414958),(895,837749804301860922),(896,316950433158366405036788400176),(897,927821796849270862),(899,13577366650333239574576),(901,981864992377716826),(903,13355960682153647882282),(906,37783175123059703584325706),(907,1103511116020621519),(909,120410617364573),(910,30225248653401504820248600),(911,120410483581133),(912,1135006073687965820),(942,139104060407925),(951,76171182131347190535807180),(954,132506923172013),(955,1134987379708313724),(1005,8264925050529462878257),(1006,196819561537603),(1007,196819561537571),(1008,8412692695292820635842),(1009,13893189713),(1010,13893189833),(1011,79171682689055),(1012,3383655),(1013,123152886472800),(1014,123155503693913),(1015,1080987066072694873),(1016,3449209),(1017,3088753),(1018,38689906381256622854504496),(1019,12987084341976450695193),(1020,3088737),(1021,29319661174409643805589529),(1022,38689906309194081014251576),(1023,1693417239149863000),(1024,227057741840446),(1025,120407194779795),(1026,4722888952109372784696),(1027,4722803383716721328190),(1028,4722803383716452892734),(1029,139102986313901),(1030,4280153588489935061062),(1031,1080943082252017745),(1033,2028448957264014187371642338213922),(1034,1058448728715903115),(1035,4280153588489666625598),(1036,1058466873409683663),(1037,13893189703),(1038,1661887643308867626),(1039,3547423),(1040,129205167055014),(1041,3936378274536089636861533962397485437844471837),(1042,8855419025868775497821),(1043,235304079048766),(1044,8043428987816261165072),(1045,12987016787982040104977),(1046,1085497267870892232),(1047,15637995688),(1048,594258976149584119129943883806),(1049,38689795678274732215959600),(1050,102816149790893),(1051,80273610948694),(1052,9335079443522806939842),(1053,3514721),(1054,14631026783),(1056,3416379),(1057,4612203984067488104504),(1058,1008886590141939808),(1059,13872528067959399579673),(1060,1139531116141191322),(1061,16443449524),(1062,8412728724089973891266),(1063,138549069316191),(1064,14765744323),(1065,16980418780),(1066,3449175),(1067,2810143),(1068,626471411289951197278331666494),(1069,3088727),(1070,316947712374210425078300475414),(1071,76472970792326687528386754),(1072,34760011924706101771681818),(1073,3416445),(1074,1135006074023149614),(1075,98967590600790),(1076,14315123807345938333762),(1077,16980418748),(1078,11745443991),(1079,3449203),(1080,102816686686381),(1081,120409073901718),(1082,106390195001530327535157265),(1083,67706745750898610778406958),(1085,1058448728581857446),(1086,16617053857906804222925970538349346822),(1087,1139543212648267957),(1088,132503769120943),(1089,76473598022154291630325941),(1091,9298244509318241714380),(1092,139104395583661),(1093,16174669990),(1094,138549069357086),(1095,123155906568222),(1099,95668115595310),(1100,13423403142),(1101,15369224287),(1102,102266259619903),(1103,1896085819652636760),(1104,13087522911),(1106,8892344067255361183910),(1107,1612350795918393382),(1108,114363102093451),(1109,1053929181136314398),(1110,8634085096041432768608),(1111,8265123215508995563547),(1112,1085497267870630056),(1113,1433769),(1114,837756402579324955),(1115,16107962497),(1116,103366643851434),(1117,12550840490),(1118,132505715417264),(1119,8855446076609705607312),(1120,15680308985534809243696),(1121,123156979982382),(1122,1135030266030686301),(1124,1135039063399211180),(1125,1080987070167130256),(1126,12416581807),(1127,3383659),(1128,139104060408020),(1129,16174751919),(1130,129205167063215),(1131,13909421561056567590972),(1132,103366643761299),(1133,139100771729578),(1134,1661887643309064234),(1135,1715930838837510218),(1136,3039601),(1137,16443400372),(1139,1135037413930401964),(1140,76171219020335036056862892),(1141,8892357587952331268290),(1142,129207784546474),(1143,13872528067409711112248),(1144,3416435),(1145,35063092028924588582436946),(1146,38689906390264372535951410),(1147,138546317779030),(1148,111225898279992142969831441),(1149,13893189766),(1150,14698537099),(1151,1139544862318485724),(1152,797233351916126238),(1153,1860046026913366058),(1154,37783212016548400826384464),(1155,102815948423322),(1156,1139531664621740211),(1157,37783211944483109133058077),(1158,1139544861244612796),(1159,114363102060679),(1160,1008885487811026975),(1161,1008893187614048303),(1162,139102986403957),(1163,990912328639144083),(1164,3481963),(1165,73751374862455614747664430),(1166,139104060407989),(1167,2596388618048186536242780907454486),(1168,12685009069),(1169,1053944579131490459),(1170,10551929457416385806361),(1171,139104597278829),(1172,3416427),(1173,76472970792326687394119834),(1174,34156139337734039571472401),(1175,4722803383716721393726),(1176,1288079525166702614),(1177,12617908393),(1178,38689094629935189986885658),(1179,4280081524847911886904),(1180,10330573020586223779857),(1181,986391685037965471),(1182,132506990739625),(1183,13356005721448725102666),(1184,316947410253449497213042909213),(1185,8043618173089700036743),(1186,130303940485293),(1187,16980025520),(1188,86441553801714655652192281),(1189,132506990542953),(1190,4722789855321559089174),(1191,97318457368710),(1192,38690238350587407786033181),(1193,209465555796030),(1194,38690238436163497690366014),(1195,132506990272685),(1197,7727877866085110128723784175968303),(1198,38689094494809606832078874),(1199,129207314800721),(1200,1715941834557816920),(1201,13577744960948678787176),(1202,1053944579131261063),(1203,873794544776331398),(1206,130307229155533),(1207,1139514621251797055),(1208,1612350795918622790),(1209,139104060407995),(1210,129206576603275),(1211,128107064975561),(1212,76473561110659443088392348),(1214,87421510303830),(1215,13651113095330943262802),(1217,9298244509318241714379),(1218,8670983144970466771151),(1220,1008885487811289135),(1221,123706735443984),(1222,846817485871376203669716557846),(1223,76171219020332837100970184),(1224,14056842373115293614106),(1225,227808473537925018619830550550),(1226,284758853980834210783664201807),(1227,2373326680062230796825448426045474),(1228,70730204164734479723225288),(1229,1135039612953682121),(1231,129207784521837),(1232,13208386729564038815782),(1233,15827882929327721644120),(1234,1801471740275482642),(1235,2974039),(1236,8670996655768946098330),(1238,12987084341976450654288),(1239,87421308977238),(1241,1693488157649854552),(1242,1080994218401956017),(1243,76473561182725832682471608),(1244,101716839358618),(1245,132502963740845),(1246,109412029912708484048576559),(1247,7342811698350990658017191619158063),(1248,1302623),(1249,114852675792886373922201660),(1250,14564253830),(1251,1785951),(1252,113260302041135),(1254,111225898279992691517685777),(1255,7600896314770914394139),(1256,8855274911783164182555),(1257,95665162543135),(1258,810742502202163314),(1259,1026919682966675591),(1260,68915929865480813361356946),(1261,8412526042313250930856),(1262,9335079418780842295464),(1263,34760196396652087761952794),(1264,1139536061862895788),(1265,139100771778736),(1266,810742502202261534),(1267,1067456478330691757),(1268,139104060145844),(1269,309520072839559995418412023864),(1270,101716638163114),(1271,9298244509318241452204),(1274,316950433232094832887673085981),(1276,102816753819818),(1278,1139543212178137261),(1279,1080977166776803345),(1280,9335151511563211866284),(1281,9298086833846011830353),(1282,1053944579131400327),(1283,34156139337730742043402257),(1284,702645111263797276),(1285,72846340947976033335263408),(1286,34155954870293303012827153),(1287,927843781712404497),(1288,7600761199081552486428),(1289,8264979100320718872634),(1290,128107064975527),(1291,986391685037899935),(1292,981897978128842799),(1293,128651250016362),(1294,138548129734672),(1295,1134986278786949167),(1296,37783175050993860524572697),(1297,7453196236647626424337),(1298,41875570492507998084282132150068199580),(1300,1026919682899566764),(1301,1139543209426747561),(1302,1139544862318485692),(1304,990912328639144093),(1305,13355929156955920621615),(1306,8043492053604476100638),(1307,16913268865),(1308,837753099548024890),(1309,95667712892974),(1310,5973205051),(1311,5608467799828595417175),(1312,123155503587415),(1313,15033630809),(1314,8080547694432385982598),(1315,139100570378413),(1316,6641616091039436881950),(1317,851272699154243614),(1318,86867928883230),(1320,1085466478122352670),(1321,12617949360),(1323,38690238436163498361421884),(1324,8412562071110269894824),(1327,1026922431678636204),(1328,23021338347661456369435631926623548306756984127644)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1302394,get4 s1302394 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1302394 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10da01bc7e912e1 0xd9441585ff0c5a 0x151439781110cee 0x4c0e48a3d0a8e) (w 0x1ce439a8249113a 0x2274089828d0062 0x103c26140318492 0x248c0ab896680b3)) (q (w 0x3c61fd83110b22 0x3e605280a712cd 0x22a4022886d0211 0x3c4340410d868a) (w 0x424085866f033e 0x1a3c33f810d01f2 0x19c41a286a10492 0xc4147801303c6))) (q (q (w 0xd941a981e30cfa 0x3c61a580310026 0x4ae34183570ef9 0x4c08681e30226) (w 0x436078834b0062 0x72a096c38f07f1 0x4b43ce8311140a 0xb0c17d81090176)) (q (w 0x1a841a3834501f2 0x44c3db878d0256 0x4c51e824903c6 0x434078834b0062) (w 0x4ae1028234821b 0x102c3ff82ed0dcd 0x1fa423285e90c82 0x226424382e90c26)))) (q (q (q (w 0x8d40a483470586 0xd2c51e800503fe 0x7740ec89e5047e 0x78c33883570dc6) (w 0x3c437480310026 0x1bbc24686e50dea 0x16da0a7c28f021a 0xd14189831112ca)) (q (w 0xa0c219853e831b 0x31428386370d72 0x1b9c1c7812d0c4a 0xd140c682c305f6) (w 0x28f41248547068e 0x7740ec89e50696 0x78c33883570dc6 0x3c437480310026))) (q (q (w 0x43437286f50dde 0xb3431b418d851e 0x139c3ff84b30a0e 0x179c2f0862d0c82) (w 0x27940e48a3d0a8a 0x4c01881dd03b2 0x434377848d0dea 0x1c5437b419d851e)) (q (w 0x100437882fb084a 0xb0c373860b0682 0x1fc0ce83cb0812 0x6340a7808f00f6) (w 0x151c37786f50dca 0xd5c371834b147a 0xc400981e30ce2 0xa3c078810d0dd2))))) (q (q (q (q (w 0x43624686ee81e3 0xc44372840b0dcd 0x189c02280690bc2 0x12340a484eb038e) (w 0xd1416186f51062 0x28f41248545068e 0x1bbc07884e10392 0x1a614780310026)) (q (w 0x15ba0a7c2cb0ddd 0xa3c086418d84da 0x1ffc0a784ec821b 0x151c37786f50dca) (w 0xa3c03486e3147a 0x1fc431387e90bc2 0x72408684eb0c56 0x1a62a280f10026))) (q (q (w 0x43614184610a7d 0x18dc086882b0dd1 0x20ec3f887ff0a0e 0x123427586310c56) (w 0x279403486ef0dea 0x78c0ec81dd0ce2 0x28f414785470a8a 0x3c401880130392)) (q (w 0xe1418887e480d3 0x14f4198843509de 0x43646583810a7e 0x14240a7c89f0c55) (w 0x1fac3db87b909d6 0x4c0e48a3d0a8a 0xd3c366419d81e2 0x185c0ebc48d0f96)))) (q (q (q (w 0x17fc31684eb03ff 0x1514086819d08ba 0x4c0e48a3d0a8e 0x7fa105c0f109c2) (w 0x13ac27484b30a7a 0x151422e85ff0c5a 0x4c0e48a3d0a8e 0xd0c3ce41ff81e2)) (q (w 0x13b2146c3450622 0x148c146877d0596 0x17843f487f1136e 0x189c3158407066e) (w 0x674275853f0a7a 0x1fac3d887b70f1a 0x151414b820b03fe 0x13840e48a3d0a8e))) (q (q (w 0xc400981e301e2 0x12b447684de833b 0x1a4085819c83ff 0x82e24687ca833b) (w 0x67603481130339 0xa36006801112cd 0x7640ee814713ae 0xae611c8a0c855b)) (q (w 0x72451e85450fe9 0x13aa163c0f10026 0x72451e8545029e 0x170a078c0f10026) (w 0x7644eb800d0022 0x29c11a414f83ba 0xe0417c42cd82ae 0x3c47e883905b6)))))) (q (q (q (q (q (w 0x170c0528802859f 0x1504166802d059e 0x67c25987cd0f46 0x1ec42e983e703ae) (w 0x42c3668113021e 0x3c40a78215043a 0xb1c34487cb0f26 0x1a40e48a3d0a8e)) (q (w 0x77424d81e308fe 0x4c018819d0a0e 0x854166402d89c2 0x4a034c47f13ae) (w 0x23ea016c02d0532 0x174a078c003062a 0x10243c6419d896a 0x1e620ebc7b70f3a))) (q (q (w 0xc04253421591ee 0x151c2a28058843b 0x13241fd84aa80b3 0xc440868344858f) (w 0x1a414b81cf06a2 0x44c2e6859902ae 0x8fc0f180df01b6 0x1a60f287c1055a)) (q (w 0x103c3ea89df0f2d 0xb40f281130f6a 0x23ea086c0130062 0xb6e00182cf8086) (w 0x1b44034810d0f4d 0xc401681e50492 0x1a608580bb0026 0xc4c3d380c500b1)))) (q (q (q (w 0x23ec3da86d105f6 0x29c07c81130216 0x28f435080690212 0x4c01881e5005a) (w 0xacc08987b480b3 0x1f240f1868d0212 0xc40f280590f0a 0x2182034c02d0026)) (q (w 0x1f543da82cb081e 0x44c3cb87a70da2 0x28f42e680db0196 0x2ec02c87850f92) (w 0xc401681e500d2 0xac03540cb8026 0x9a41848135009a 0x15842af82510ba2))) (q (q (w 0x15c04985730ada 0x1acc28883030c0a 0x1b441658335033e 0x42c3cb810f06aa) (w 0x5dc24f87b50faa 0x71c0e7811303ee 0x32c00b8157059a 0x15141568207047e)) (q (w 0x1a340e48a3d0492 0x1f043b8871903c6 0x1643c287c90f7e 0xb4009803103ca) (w 0xe42015c0690176 0x1a3408987b506aa 0x3c02c878503c6 0x3343688041038e))))) (q (q (q (q (w 0xc40f280690056 0xb4480802d0026 0x4e14780130062 0x5440e082550469) (w 0x22042ee827313b6 0xae0f280f511a6 0x24da016c0130dba 0x5c44f7403187c2)) (q (w 0x1ec03e8265030e 0x177413989e513c6 0xb4469888103ca 0x2202016c0130dba) (w 0x4c36e88d302a6 0x222a016c02d03ca 0xdbc09140578466 0x9cc4ed405986e2))) (q (q (w 0x15c015406984ea 0x13dc02c87428057 0x148c1e5848b0596 0x151434e8a39012e) (w 0xeea02bc0130a8e 0x15c08f874907a6 0x194c32c85e10fe2 0x1d1428484b30a62)) (q (w 0x1afc3ab8755057a 0x151403882810506 0x54401681e501ea 0x99c01580130e9e) (w 0x3ac0f288811376 0x7940e281e501ea 0x294414884c6805b 0x1f614885b680af)))) (q (q (q (w 0x50445d86bb04c1 0x1f437d40cb84e6 0x33606089de80fb 0x1cb435e872f0e56) (w 0x8d2075c2910e76 0x1403d810d82b2 0x182c4e4866a82a7 0x3a40518235004e)) (q (w 0x32c14d81f3022e 0x4f411f815300fa 0x7f413982610082 0x5c6016889d1176) (w 0x67e264842512e5 0xaa424b89851391 0x2722128c5450a2a 0x125c21083af1032))) (q (q (w 0x67c128821f011a 0x7cc2a280d70246 0x9840a980cb0536 0x8fc44e81fd04e6) (w 0x2360b8802d027a 0x1b9c374846b0dc9 0x1cf20b8c6f50dee 0x1cb4397872b08d6)) (q (w 0x21fc0b882910e76 0x234074811b01fa 0x32c05d804102a6 0x8fc0fe88bb04c2) (w 0xb444e813d04e6 0x8dc296829a811b 0x246c1f08509126e 0x1a6c396872f0e7a))))))) (q (q (q (q (q (q (w 0x24da10fc5170e76 0x18dc1f0840d046e 0x1a5437386e90536 0xa4452886f50dee) (w 0x234016889d043e 0x87c26489e8843f 0x13244b94251811a 0xace0f78932851f)) (q (w 0x227413b811704a1 0x7bc02b42bd805a 0x15e046802d03d2 0x1c006801100f9) (w 0x18dc52681f080fb 0x1bdc35c86e90dea 0x99c46280eb05bb 0xb415e80570536))) (q (q (w 0x91414a821e81d7 0x91412840eb81d6 0x15c07589e312de 0x1f2075c02d113a) (w 0xb404682430eea 0xc5a128c05701ea 0x13d41b783730b32 0x15bc2f1830e857b)) (q (w 0x1a5437183d90822 0x1b9c35c86f50dde 0xf9414886e50dee 0x47c2a2836f06ee) (w 0x15bc1ec896085d3 0x1a5437284110c6e 0x1bdc37386b90dea 0x122c24c83e50522)))) (q (q (q (w 0xba427b42ed8a8a 0x46c15e84cb05da 0xa6c13389e3023e 0x3d412885dd00fa) (w 0x2274075808d00ae 0xa444f2407d805a 0x23401681af01d7 0xf9445e846484a3)) (q (w 0x13d426a84d70876 0x151408d849711d6 0xaf614887270286 0x1cf4325840d1345) (w 0x13d424584d50a52 0xba62a3854509ee 0x135439e850913a5 0x1fc4294848b09e6))) (q (q (w 0xd2c22e87fd0bfa 0xaf439783e105d2 0x1cb411b85470a8a 0xb412282910d36) (w 0x22c215ec25100ae 0x16427b42e98286 0x1494180848b0dc6 0x19642f587f107ee)) (q (w 0x1bd431b852f0ca6 0x1bdc20889070176 0xba425981a709aa 0x151c2a2811b0d72) (w 0x91411b8057113a 0x1f4378802d04a2 0x87a174c2bd0dce 0x87e49b85070b96))))) (q (q (q (q (w 0x103437b84d50a81 0xf84373821f080e 0xaf417486950dd2 0x8dc122829504a2) (w 0x3ae07584c6843f 0xb444e821f0bba 0x1caa10fc057011a 0x194c2f5844b071e)) (q (w 0xa442a285090a66 0x1cf435e873b0822 0x140215ec2910e5a 0x1bbc37288ab071e) (w 0x18dc29986530cc2 0x1bdc35c84110dea 0x99c18f82bd0dce 0x87c121829b13c6))) (q (q (w 0xb444e854500fa 0xf64291407d80ae 0x47c2458695043f 0x1fc416e89ef0dca) (w 0x1bd431b85450cb2 0xdbc1b9846c857b 0xb76280838709ea 0x27bc372848b043d)) (q (w 0xb7433086410a8a 0x106c374811f0d2a 0x14c429984b3080e 0x1bbc31b88ab057a) (w 0x151437b86b90dea 0x22742ee89e300fa 0x15c14d831f04ce 0x47c461421f805a)))) (q (q (q (w 0x108c16e42bd9476 0xf9433083e912da 0x1cbc320811f092e 0x126415e81f10a46) (w 0x142423389ef0916 0x1cf435e873b0e6a 0x151410f82910e6e 0x22742ee89e300fa)) (q (w 0x15c14d831f04ce 0x290c0f8421f805a 0x27241bd811d0dd2 0x9642cb42dd8522) (w 0xb74188836d0962 0x1ae4133889d00fa 0x1664016831f0522 0x1bbc148873485bb))) (q (q (w 0x1bdc148873c85d3 0xbb416e829a85db 0x1bd431b821f027e 0xb444e89e30522) (w 0x47c37442dd80ae 0xbe61ec83d30d2a 0x13d424584b314ad 0x18dc17c82dd09ee)) (q (w 0x151414886f50dca 0x278c176829b04ce 0xb76016889d00ae 0x125c1f284991415) (w 0xb96393813f05ca 0xb9439788c303e1 0xb7435e873b0a12 0x99c03e8545043e)))))) (q (q (q (q (q (w 0x278c176829b063e 0x3ac0168057113a 0x234016889d0bba 0x5cc2e540eb80ae) (w 0x89412e421f89aa 0x1ae427a80d7034e 0x1ff449b834b0836 0x1bd410f82ed0c6e)) (q (w 0x2342a3854507c2 0x8dc44e807d00ae 0xb41218251052a 0x23607582450d2a) (w 0xb761b789e709e9 0xa5412182511392 0xb444e805701d6 0xa4404686e90242))) (q (q (w 0x50c02b88b0811b 0xb96075824304a2 0xbfe1f0841b126d 0x48433b82dd0ca1) (w 0x1af428482ff0e5e 0x241c17680d713a6 0x1a6c17281a709aa 0x90c128808d0db6)) (q (w 0x3ac11b8245052a 0xb444e805700fa 0x14bc0778530805b 0xe2416f8089097e) (w 0xf2c1e480b7016a 0x24e42a38545012e 0x218c4e9872b012e 0x190432185750bc2)))) (q (q (q (w 0x1ce42a285270c9a 0x1c9437c86db005a 0x48435e8a3b0cee 0x1a6c05582ed0236) (w 0x18342984057823e 0x1f62a284b508ce 0x23632084110685 0x1cac1a887ff0e5a)) (q (w 0x1ce42a3884d057a 0x151424b87270e66 0x3be32880eb8e76 0xd8c1ec83dd0539) (w 0x1ffc010831d06ae 0x1fc424184a109ca 0x19643f488cf0c5a 0x1f429886530cb6))) (q (q (w 0x3bc39b84b508ce 0x15141748599091a 0x1cc436d82ed0e72 0x147a010c73b04ce) (w 0x8434d40ef8822 0x48408f86bd0cee 0x15c11b829b063e 0xd8c25f4021805a)) (q (w 0x9462a284e709d6 0x8341f186010a61 0x18ac43187f10ffe 0x107420f82510c52) (w 0x94611c848d0a8a 0x14bc3ff83dd0419 0x18a431588630fe2 0x3ac39b420d8a8a))))) (q (q (q (q (w 0x139c4e684b50e52 0x46c35e8251041a 0x15140ad811f0d36 0x72439287310df2) (w 0x166439c82e9091a 0xbb401680570042 0x12d4256873681d7 0x8ec128820d09ce)) (q (w 0x46c08f86bd0d36 0x3ac0fa81a30356 0x1cc437c85450b32 0xba424681c90e4a) (w 0x1ce417680570042 0xa7a010c067005a 0x262a02bc50107de 0x8617684690042))) (q (q (w 0x3ae14c883514bd 0x8363e185090f89 0x443bb850913a9 0x9461068007001a) (w 0x94416ec1d91069 0xb7e0108243047e 0x297a16ec2dd0041 0x15c49f42e5855a)) (q (w 0x190c467866110c6 0x123423385250c82 0x1f143d087bb0f7a 0x15e2a287c10f86) (w 0x11f402b81870959 0x8dc01682e50b32 0xb7416f8021047e 0x34008813280af)))) (q (q (q (w 0x82099c479000e 0x5dc12f402181d6 0x27ac23382670946 0x1dfc1a887bd096a) (w 0x233c1ec80970762 0x1494112864110ce 0x151402b87bb091a 0x4cc4f282df046e)) (q (w 0x1f0416e823f0486 0x1f0c12286ad005a 0x4c2010c0210f8a 0x7642ee405783fa) (w 0x1f5c28487d481d7 0xb7e0de829a85bb 0x139a172c2731176 0x119c246850311c2))) (q (q (w 0x77414d42e98a8a 0x98c02180e885db 0x118c1a2430391b2 0xa9c15883268613) (w 0x151443a42ab8556 0x55411a42b18a8e 0x1bca18fc1f5062b 0x5440e34327805a)) (q (w 0x45c34a432b80ae 0xcd606982648667 0xcde0f381ed00ad 0x1bbc22c87f90ffd) (w 0x151c2a28a4d015a 0x1ba401686f30a56 0x1b842cc84ac867b 0xd0e00986dd030e)))))))) (q (q (q (q (q (q (q (w 0x1b74065887113c9 0xe840cd434f8026 0x194c29185250a02 0x233c3f8886f0c4e) (w 0x22ac24684a30c3a 0x151437586d70dbe 0xdce37a86f1096a 0x14f41bbc6f7015a)) (q (w 0x6940c181a702e6 0xb411f86f313ca 0x4c36e86ef0486 0x50410c41a582ee) (w 0x90c13a89e48433 0x8940d2825f13f2 0x23d20d2c0130dba 0xf64372437d8a8a))) (q (q (w 0x15143fb43818d2a 0x106c37443858a8e 0xe4608c81210d72 0x27921cbc3d90811) (w 0xe2c28c43af84fa 0x1ff21c5ca0113d2 0x151c2a283e106ca 0xfae1fd830287cb)) (q (w 0x3e004800f0b6d 0x15ba0edc1db0381 0xfbe2a384111322 0xfbc37b827b075d) (w 0x1b940a886f5071e 0x38c11a86b90dce 0x99c05d807b01a6 0x80c0d288d904ca)))) (q (q (q (w 0x23621d7c0130dba 0xe3c1f743f992de 0x1b9c37286f507df 0x99c13280bb01c6) (w 0x1ae41fc86f711b2 0x1b7410183af066a 0x9dc36e43358026 0x9d40ff43af8026)) (q (w 0x55c0aa834f005a 0xfbc37380e50b6e 0x2ec13381a50dee 0x1ae437286f50b32) (w 0x4c36e8265075e 0x9f45244335866a 0x1b7419a896f04f6 0x71c4b743358026))) (q (q (w 0x1bc40db807c869f 0x1bcc0ff848d06ee 0x71c36d802d04ea 0xcd41a786f7015a) (w 0x99c2cc86ef0dea 0xcaa0dbc0130dba 0x1b740db86ed04fa 0x12d4174432b8026)) (q (w 0x1bbc0e486f105d3 0x76c37981bf1042 0x18dc37b81fd03ee 0x1b740db86f50656) (w 0x255c37941bf8026 0x18ec3088485091a 0xd0c0d688ab0a06 0x5240a880570dde))))) (q (q (q (q (w 0x1bb41958637037e 0x1b740db86f503ee 0x16640ff41bf8026 0x22ac37741db805a) (w 0x194c33085030657 0x76c37884b50a62 0x9d437b86370de6 0x1bd40df896f005a)) (q (w 0x1b742a281b703ee 0x1f20dbc2670026 0xb437986ef091a 0x1f6284814904ce) (w 0x6dc00988b90db9 0x76e2468326837f 0x4c36e81b704bd 0xa7c1d2819a866b))) (q (q (w 0x6ac4f44343896a 0x1bdc4f1834f8716 0x190432987ff0686 0xdf431d86610c5a) (w 0x1b7c37888ab0a06 0x1bd40d286eb0dae 0x6fc00986dd036e 0xb4379833503ee)) (q (w 0xbe4372433583b6 0x139c31587f10ffe 0x278c0e489e90966 0x1b740db81a50a8a) (w 0xb437981bf0026 0x6ac25641bf83b6 0x69414d81db83fe 0xcd401681b70b32)))) (q (q (q (w 0x74433841bf837e 0xd0e0d2829a866b 0x1bba068c58701a1 0x166425841bf837e) (w 0x141c29f80fd07d6 0x1bd40df863704c6 0xd3c00986dd036e 0x97c0fe81a513c6)) (q (w 0x6dc37a81bf0c6e 0xc9c27080130dba 0x1bcc1c58376836f 0x1b740c3817d02ee) (w 0x6fe37781b70026 0x1b8a193c1510389 0x129c16582fb0692 0x151c2f088cf0796))) (q (q (w 0x1b9a1d2c1b702ee 0x245c1d7c5e1072e 0x191429384070c82 0x27ba1fcc6f7015a) (w 0x15141fc4423899a 0xfe61ec80130dba 0x1b8c165861b1061 0x1b9407480270c16)) (q (w 0x984377815302b2 0x59c0c881f50232 0xa6c0e481a3037a 0x69400986dd0a8a) (w 0x52401686f3036e 0x1b8c1a886e68347 0x229c2b782cb0822 0x190432187e910c6)))))) (q (q (q (q (q (w 0x166437282f90ffe 0x18dc03e86f10dde 0x9dc13c86b90dee 0x1b740a481a304ce) (w 0x1bd401686f30026 0xb241c484be80fb 0x218c1e583c90a62 0x8e432086430bc2)) (q (w 0x1a541c083f90ffe 0x1b5c36f807f013e 0xb437985470a8a 0x1bdc37286ef011e) (w 0xe1c38d41a38c6e 0xe5c1e4856f0dce 0x190432185e110c6 0x28c34a83810ffe))) (q (q (w 0x27940ad81a30b6e 0x9e413986f70c6e 0x6dc2a3826704b2 0x23c37a802d0de6) (w 0x4c36e8871046a 0x69403e86e50dde 0x27a408d81708347 0xd2430584a901d2)) (q (w 0x644338805f0dc6 0x4f40ee81ed0db6 0x2ec14d8871036e 0x98403d85b7004a) (w 0x8d400986dd0346 0xcf20b8c1a500fa 0x61c0fa81210722 0x4c36e86f706ee)))) (q (q (q (w 0xb437981b702ee 0x186c288433d8dde 0x1b437483470dc6 0xb437981f50242) (w 0x141c32087fe86ef 0x1bc450088ab074a 0x5c419e8377030e 0x94051869507b2)) (q (w 0x98414d807b0b6e 0x21c437786e50346 0x1b7403e8235011e 0x1bcc0db81a50026) (w 0xd340ca407d805a 0x694376805702fa 0x1b7403e81b704b6 0xb40df41718026))) (q (q (w 0x1f40db825503fa 0xd0a0d1c0130dba 0x4c36e807d04aa 0x216c3ff41a5836e) (w 0x27a43738637072e 0x1bd40fe84a90622 0x1a540b8813b0322 0x12341fe86e9023e)) (q (w 0x1b8c2a285470392 0xb437986db00be 0x1bb40d283370ce2 0x1f412a82f90dde) (w 0x1b9400986dd036e 0xebc31341bf8346 0x232442684e5057e 0x12ac1a28a230966))))) (q (q (q (q (w 0x96c02f86e3037e 0x1b6c101800f0dea 0x16640b8813b0322 0xff4374811f0d2a) (w 0x1b9417c86ef091a 0x72437683370ce2 0x151c01686f3034a 0x6dc03e82550a8a)) (q (w 0x3e0d180130dba 0x14a428680af0091 0x18ac2b987f10a46 0x1ffa024c4eb0c66) (w 0x1bdc31b86e7011a 0x12a437189e90622 0x1241a58a2306ae 0x1ae434a800f0126))) (q (q (w 0xff4374811b023e 0x1bbc37282f9091a 0x6940e483370ce2 0x4ec0ad81a30322) (w 0x1bd42db801702e2 0x1f40fe820304aa 0x1bac36b86df0dda 0x4c36e85470a8a)) (q (w 0x3e01686f3036e 0x1bd431b83730ddd 0x98413c80498dee 0x10401686f302ee) (w 0x4c36e800f0316 0xe2c024407d836e 0x62c01686f302ee 0x9540fe800f0302)))) (q (q (q (w 0x1f400986dd036e 0x152c4a9856e801f 0x1f61b784f68093 0x99c00780490de9) (w 0x1bdc374841b0046 0x23613b86b904f2 0x1424246895b0a61 0x982057c4b50a9a)) (q (w 0x270434a417184f6 0x1a620c0c6a5089e 0x1a620d1c0a5014e 0x1c356800d0022) (w 0x1c2ef41a58d5a 0x6de3de8011001a 0x6fe0088007025d 0x4400680070e05))) (q (q (w 0x9a409242558efe 0x640098722824b 0xbe605f86c684d3 0x1e7219eca0f0cf1) (w 0xbe2180c77d0602 0x17c3c342f9818e 0x154c40343438d1e 0x154c1f0892e86af)) (q (w 0xdce01187b70d6a 0x3400880071089 0xe062a9880886ef 0xe4606280c70d71) (w 0x1a7436e80970e89 0xdde3d78376874b 0x3400880070b85 0x444ea43af8f76))))))) (q (q (q (q (q (q (w 0x1a2c02d86f087f3 0x1a0402d86e68867 0x1a3c02d86f4886f 0xdc61b884f6887b) (w 0xfa2148c291001d 0x16c41fb43b38766 0x19fc02d86e487d3 0x105c20985c08883)) (q (w 0x112e48186408887 0x452230c0131001 0x2fc36241158b12 0x11a62d6854888c7) (w 0x20f2235c56709e9 0x201a23cc4510622 0x11fe362841b06aa 0x19fa243c28510cd))) (q (q (w 0xd9c38f449b91f2 0x130e1a588c08983 0x201a243c281090d 0x8c3c683650836) (w 0x290c49744cb8a9a 0x84c1088880899b 0xbdc17984f68423 0x3fe07f88388427)) (q (w 0x1192179ca431009 0x109441e42f7909a 0x8c17944d78046 0x137e009892e85e7) (w 0x13963f285c90689 0x219a273c11f0d49 0x16c33f44ed850e 0xdc60f9837089e7)))) (q (q (q (w 0x1b9402d81210cfd 0x13b614184ec8a1f 0x144603180610abd 0x14563bc805f0cfd) (w 0x129a1bac37506f1 0xde623386631252 0xca401981a1009d 0x93c29a8091012a)) (q (w 0x15b4431861f01ee 0x18142fd881f0af6 0xce05f826d0026 0x13e36985090da9) (w 0x32207bc3d308b1 0x1e22064c55b0aee 0x1743be41a180ca 0x6d40e280188653))) (q (q (w 0x1f5a0dac1c90292 0x1743c4452786ca 0xca619486e88a5b 0x1a422a3c05b0d19) (w 0x16c337455980b6 0x157e50889ac8ab7 0x157c20d8a031359 0x14b434840f781ee)) (q (w 0x19f41a9868c8a5b 0x30448f455f93fe 0x106c1c682b08ac7 0xd400f80c88563) (w 0x24941e483cb00ee 0x18142fc881f0bc2 0x77c193401f812e 0x51c00681be806b))))) (q (q (q (q (w 0x17cc1de83f480ef 0x4400680e88193 0xc74031887c828f 0xfd41fb83950742) (w 0x201c49785ed05c2 0x6fe060840f0cc6 0x77e34785d30fa9 0x24bc41380c91299)) (q (w 0xc7620785628193 0x25342f483f10791 0xfe21cac827125e 0x157c40443a18f86) (w 0x1f5c20687a6877b 0x1a44206868087e3 0x158e51a86f687f3 0x15de098807704c9))) (q (q (w 0x106620c84150b89 0x19e22c4c07903f5 0x103c064458f80b6 0x5e423440c7818e) (w 0x11dc23985228193 0x1e2c0df86c488e7 0x1e643ad878f0e0a 0x164626d854088ef)) (q (w 0x3400380110b9d 0x1c00885cc8b27 0x1dc4409459b801a 0x1e922cec7190f7e) (w 0x27222d6c7d3081a 0x7bc09845b1823a 0x171613c886b0716 0x1e6a2e4c287043d)))) (q (q (q (w 0x1a0a23fc67f08fe 0xf4c40243298652 0xcd619a86f28bb3 0x262223fc47f0ef1) (w 0x5040fa45e383e6 0xb422445e7827a 0x1a4402e86f68be7 0x1fac4e646018f12)) (q (w 0x118e23187448c17 0x19c437283d307f9 0x1b32306c3350de6 0x4744884611937a) (w 0x18561b288088c27 0xa6a30dc5470de5 0x17cc00c462583d2 0xf5404b83948be7))) (q (q (w 0x18a602d866c872b 0x4400680070e15 0x1b3406387a28c67 0x7cc09140c78e9e) (w 0x1f042cd46438536 0x19161f086a28b37 0x19b2319c7a10c65 0x116c322835507c2)) (q (w 0x1dc46d435588b2 0x1ada22dc86b00ae 0xf8434e464587c2 0x1a8c4e789248c97) (w 0x1b0c20d87888cd7 0x16c492866c8cf7 0x1f5c20d86d08cfb 0x1ab642187a88d43)))))) (q (q (q (q (q (w 0x1dea370c05909e9 0x252436a46fb80ca 0x1332381c6b70f36 0x210c1d044cd918a) (w 0x1dec1f987868e37 0x1e9a361c7790d86 0x1b1c3d587091046 0x287c49b47238ebe)) (q (w 0x1e6c10a85328e4b 0x253442a898c8e4f 0x1992399c0970cca 0x1d8604b85d58baa) (w 0x52c278826b0b65 0x1d822d9c5230916 0x1db640487698696 0xa443bac8430de9))) (q (q (w 0x255427185228eff 0x17523d0c6650fe2 0x6722eac8090696 0xfe42d687a703a2) (w 0x1cca0cec52b081a 0x10361ea892f080e 0x30a2e4c1410b91 0x17242cc87338992)) (q (w 0x1036148840c8f4b 0x1e1c20488571261 0x103403287430ef6 0x193a3bdc09707aa) (w 0xf542ea40f181e2 0x1dee3bd8291012e 0xf540d086030df5 0xf54148840d0baa)))) (q (q (q (w 0x1b431141a1812e 0x12c403b8a5303ea 0x21ac188859902da 0x32c1c5406d84f2) (w 0x1bee13c886b00ae 0x32c43f80fd0c85 0x97c1308077047e 0x9e443585c900ae)) (q (w 0x7d408c80e88f0f 0x8fc529818b02a6 0x15c319825f04c2 0x1efe13c886b02da) (w 0x25cc02b84d90899 0x2ec20382c504c2 0xe543df894d125e 0x9e4435840d0f0e))) (q (q (w 0x114c0d8877b0342 0x25c1ea80ab0522 0x13661a58438881b 0x28c413082bf0109) (w 0x20aa042c0d70856 0x1c243af87a7003e 0x3b41ca80850d02 0x278c0f681ef0246)) (q (w 0x1dec12481a104f2 0x114c1ea840d0486 0x149a00fc0ab0522 0x117422c83f9033a) (w 0x67638d872081db 0x1e5c3c98215102d 0x210c3ea41a19486 0xd4c33d43958fae))))) (q (q (q (q (w 0x185a206c45908ba 0x2014294804f0836 0x1b32215c6650fe2 0x1f4a293c04f0ffe) (w 0xe5233dc75702f2 0x16ca215c4590856 0x190432982390826 0x2014497834b0646)) (q (w 0x68428488091002 0x1d6c3a28a430f26 0x114c3cc879b0e0a 0x1c6e00f80ab0522) (w 0x32a3afc5090a61 0xcdc2ee40cb83fa 0x1d412a477b80ae 0x1ffc3dd47bf8b36))) (q (q (w 0x7f42cd805704a2 0x1a3450e87fe8fcb 0x205c3dd47f5901e 0x7f42cd805704a2) (w 0x106c12584588fef 0x92e3ec87d10da6 0xa6c13081ef00ad 0x11c4362827701ae)) (q (w 0x8dc3cb841b0f16 0x201440b892f0c06 0x1e6c3c88793042a 0xf8438d801f0522) (w 0x189614386248e37 0x28aa3fcc2831211 0x1e1e3c388038486 0x128c25981991059)))) (q (q (q (w 0x119c20389290696 0x24bc331880902f2 0x1e1c39987450f2a 0x16642e487910f26) (w 0xa4422981b10f32 0xf8438d801f0156 0xc2e1858a008333 0x133a32ac2870ca9)) (q (w 0x1e4c3cb8733891a 0x1d4c50686788f23 0x1d43bc48078e9e 0x1fe410240758f2e) (w 0x13440b986548ef3 0xa4403a4173850e 0x1d60cc801f07c2 0x1b140a684150539))) (q (q (w 0x138c08c84850906 0xd941ac8a330cfe 0x119c1af89290c1e 0x198c3328809125e) (w 0x1e4c3cb87450f2a 0x1d1a0a6c78f0f32 0xc4423b43599426 0x25d433f864f0232)) (q (w 0x534404834b06ca 0xce40d885990f2e 0x7c148807507c2 0x1b423b44158332) (w 0xff433f811903da 0x1e5c0d889e30392 0x8fc121886689a3 0x278a268c16d09a2))))))))) (q (q (q (q (q (q (q (q (w 0x32c3c8834f046e 0x1e4c3cb848d09a2 0xf840d882790522 0x1c6c0cc841500ea) (w 0x18dc2d9401f803e 0x194c3bf86f50472 0xd2c20b84130c82 0x1bbc1c0892f1002)) (q (w 0x1bdc36b86df0522 0x1d600f83e10dba 0x12fc298826b0269 0xd7c20986530886) (w 0x24bc400823b0472 0x1b7c31b88430702 0xf8437b86eb0dae 0x66637982910dea))) (q (q (w 0x209c41d87a108ad 0x1b7403a819884d7 0x24744f24075803e 0x7bc27a41998c4a) (w 0x22ac51984b30332 0x1b740d887a50de2 0x249c1c141998dde 0x8ec2e08135039a)) (q (w 0x133c283850b0a1a 0x1bcc246881706be 0xd2c20383230332 0x1b5c36f8381125e) (w 0x189c1f080750dd6 0x1bd433189291002 0x73600f86ef0522 0x141c14385cb0de5)))) (q (q (q (w 0x133c40289e5091a 0x73411b823f0486 0xa4403a83e10dde 0xd943794075803e) (w 0x4640fe867114a2 0x23406b829b04c2 0x1174373841b0d72 0x209c41d8603125e)) (q (w 0x18dc40b408d88a6 0xa44526808c839b 0x7c37b8075011b 0x8dc1f087748827) (w 0x7c14886f70826 0x11740dc85f88827 0x1b9403686e306a6 0x9840c5815301d2))) (q (q (w 0x7b43bd86fb11b6 0xff4338811903ce 0x278c0e486ed091a 0x104c3c386f304f2) (w 0x6c422980ab00ea 0x7c526801f0dde 0x1e1c39986f28373 0x6e411b83e10dde)) (q (w 0x2ac00f80750826 0x7e14884530362 0x272203ac1ab03e9 0x7c31441b98622) (w 0x104e246861886a7 0x25d420ac3110c9d 0xd2c462844101ee 0x2004404892f0bf2))))) (q (q (q (q (w 0x105e14884530362 0x105c221c3d30881 0x105e1a98599022e 0x290c497841b0d25) (w 0x114c35b811908af 0x7c20b811d0522 0x1f3c16e804a882f 0x12d450d44d18faa)) (q (w 0x1f1c28489c289c7 0x16ce3e487cd0f96 0x52a27dc4fb0fb1 0x82419084bd0712) (w 0x28cc22a85030a46 0x119c284884306f2 0x1a9452186b502f2 0x1a7435b86b10d5e))) (q (q (w 0x200432086970d3e 0x172e33188f11252 0x221c23d89770c8d 0x186402d87f48c33) (w 0x3dc1a588c50e3e 0x11042218381125e 0x45c40086410bf2 0x114c148801f0b96)) (q (w 0x106c3cd4381882e 0x110e1e986c50e4e 0x105c2e5811d0701 0xe0600f829108a6) (w 0xcce1c0801f0665 0x106c13680ad0a65 0x200432983330d72 0xa441c086dd0dee)))) (q (q (q (w 0xe0608c86288667 0x16c34a44178d2a 0x7c20b45cb8cda 0x3243584417822e) (w 0x6c432182670f4a 0x1a5434980bf0522 0x17240d240c98d3a 0x114c064823f0486)) (q (w 0x32600f84170666 0x492078c31101e1 0x11a4242807303f2 0x1ac40bc846712ba) (w 0x1abc2cc848d01e2 0x183c03280610d46 0x6fc4a686650d4e 0x1aac14881b10d6a))) (q (q (w 0x1a4c05f869f0d2e 0x1acc34e8695082e 0x1682039c01f0192 0x7441fe40c98a22) (w 0x1f7c3ee85ba824b 0xd7c030848d074e 0xc4441280c70ffe 0x27404d89750c9e)) (q (w 0x11cc2ea834b0646 0x19041e9892f1012 0x6c4332860f1002 0x31e08e8440813b) (w 0x166414885b1013a 0x105c19981b10f4a 0x119c1cc409d80e6 0xbec0bc870e837f)))))) (q (q (q (q (q (w 0xd1434586890d1e 0xd2c4e4858f00b6 0x31c1e98809023a 0xa4404e86631252) (w 0xd2c0cc409d80e6 0x29344978809080e 0x1cc3318929048a 0x31e04e82910666)) (q (w 0x1bcc40086270825 0x47433880c70dde 0x1ce1488073013a 0x103404ec6a1125d) (w 0xe02063c8010bf2 0xa442298457003e 0xa7a0ccc01f0d6e 0x171c2e785df0836))) (q (q (w 0x13ca191c7770b9a 0xf4c2ea433387a6 0xe0614884f31392 0x20042fc80f708fd) (w 0x20244af88c481ef 0x16a21d3c453125e 0x8543cd8311133e 0xe9c1e984770d8a)) (q (w 0xe9e400865301ee 0x4742cc81170522 0x1b2c2c9440d8332 0xf4c497841b082f) (w 0x1034065872110ce 0x45c14881b108e2 0x10360398199048a 0x20243fa83650d41)))) (q (q (q (w 0x115e4008641125e 0x1e5c36284cb0f35 0x114c22b83d30cfe 0x45c148811d08d3) (w 0x76a206c40d0332 0x100a0c1c5dd0306 0x101c462834b0c7e 0x110c229892f1012)) (q (w 0x5ac24c823504ae 0xe9c329808f11d2 0xa44400838101ee 0x4ec2cc8073022e) (w 0xa6c133811d027e 0x664122840d03de 0xa4408b811d08d2 0x12c3dd41998332))) (q (q (w 0x21fc16380e883b7 0x1dc0a980410196 0x11c402b88db04c2 0x27a2163c27910d6) (w 0x166416385e700ea 0x45c13c89e30362 0xe06039819906a6 0x9e425881b90605)) (q (w 0x20ec199845c8373 0x151c3f184e90c62 0x12cc0dc84a91392 0x7bc2cc89e9069e) (w 0xd4c08b8381027a 0x66413c89e30392 0x1b435141b980e6 0x62c0a9806501d2))))) (q (q (q (q (w 0x69446d82610196 0x7cc0f381ed066e 0x278c0dc8119023a 0x9e4435801f0362) (w 0x27a20dcc19900e6 0x90c0d281e793ce 0x9e40dc823f048a 0x666039801f0332)) (q (w 0x66434a82450119 0x66437b8073003e 0x7bc2cc82c6811b 0x123430641b993c6) (w 0x45c0dc86f30dde 0x1a54122811d011a 0x6c400f80730332 0x1ce22984cc803f))) (q (q (w 0x3da046c13b0401 0x16640d8807301e2 0x80625980c28333 0x218c14d852f03d2) (w 0xe140f885fb04ce 0x1afc3aa841b0a12 0x664009869d0eae 0x114c0d88a430216)) (q (w 0x28420f4c599003e 0x24bc4048a030836 0x191420d8a088607 0x20042fc830306aa) (w 0x1f341bc87d88667 0x106c17d867b0fa6 0x148c15b804f05aa 0x1c7c443848b093a)))) (q (q (q (w 0x202432084070696 0x20041998073125e 0x1622039c4531486 0x162c28185010b3e) (w 0x8ec11c82710cc2 0xe1449b81f10bf2 0x1d54233841b0a12 0x1d5c3a8874f0d7e)) (q (w 0x4c34e86fd0e96 0x290c085822b00e6 0x7a600f845303d2 0xcce33783650da1) (w 0xd4e1a583470abd 0xd5634886150fad 0x19b21c0c10b003d 0x1fbc31683e10826))) (q (q (w 0xe9e22b86670fda 0xf861c081e908a6 0x1d2c37e864b0561 0x1d543a980130e7e) (w 0x4c3ab86790d7e 0x1a4409287d6881b 0xe0420683e0824b 0x185c09241e983d2)) (q (w 0x142440b41258fae 0x7c08881e88703 0x1a720f4c01f021e 0x18bc36643e1900e) (w 0x133a206c6930da2 0x1734221c48d0026 0xbfa23bc5c30dfe 0x1d5c3aa86bf0a12))))))) (q (q (q (q (q (q (w 0x1ca23fc0130d3a 0x42c23f82430332 0x7a411b8245003e 0x114c085847f074e) (w 0x7a41228237003e 0x1c2a039c01f0222 0x23c2e389af0bca 0x179428a4199814a)) (q (w 0xc20f4ca190686 0x1dda018c1a504a2 0xe9e2e386991442 0x93a050c0a10345) (w 0x4c12941a38026 0x94e0098292849f 0x8620a7c7bb029d 0x5040b94219842e))) (q (q (w 0xa4e2a785a882e7 0x104a1c1c5510705 0x3d445844138aa2 0x8614880208997) (w 0x5ea0a0c141043d 0x2040a94127824e 0x54e00983e88103 0x257208ac4750229)) (q (w 0x154c3fe417b8026 0xfa62aa83fc843f 0x21218ec43f0639 0xfac131408584fe) (w 0x936009824c84ff 0x1c8a057c467015d 0x4c01e43eb8f3e 0xb9611f82e4807b)))) (q (q (q (w 0x7a21fec54d0e01 0xcfc3bb41e9918a 0x7a219fc5c70b9e 0xcfc02283490756) (w 0x9cc07a807702ea 0x9941308267052e 0x44408582330462 0x23c08784531486)) (q (w 0x7c05280a7020e 0x9820f4c07308e2 0x41c0f482950446 0x7a0f4c01f00e6) (w 0x10fe03981e910e6 0x13a600f81e90211 0xd0c50c89df0cfd 0x231449786c300be))) (q (q (w 0x4c21a1c0bb08a6 0x22ec256825f08fa 0x1ac05980f2895b 0x9c411d8115009a) (w 0x14242b788470a5e 0x18cc3d586c7040e 0x1ea434086a70f16 0xbec1a583f70e12)) (q (w 0x5640138349068e 0xd0c256825b046a 0x138414d81c903de 0x11c40f481110b32) (w 0x17ac302857b0ae6 0x1fc42fd88630bf2 0x10fc46284590bfa 0x114c0d88a430216))))) (q (q (q (q (w 0x7c27480bb021e 0x1a026c073093e 0xcfc11a80f502aa 0x95c14b827300d7) (w 0x290c085804d04ce 0x11c40f4810f08a6 0x7c27480d901ba 0x9440ed404d80e6)) (q (w 0x7dc09881b70742 0x11c414d825f03de 0x95c14b806a8167 0x32c0c880b304ce) (w 0x13a406e80d9009a 0x231422c85f90cc2 0x290c0858471087e 0x43c22981b100e6))) (q (q (w 0x97a026c1e9003e 0x3d411282a300ee 0x231439286c280d7 0x159c4c740b388a6) (w 0x50c00480b30636 0x1ac4978031074e 0xb641cf808b076e 0x38406e80d9118a)) (q (w 0xa5428b84e90176 0x8dc121823f0532 0xf9c088810b009a 0x43c22980731486) (w 0xf540cc404d803e 0x22e05380a112fa 0x94420b84b50525 0x2860db859b0e42)))) (q (q (q (w 0x2ce05380a5025d 0x1e143c085690ffd 0x62c059810881e7 0x1cc2cc82ab0ae2) (w 0xb7208ac01f009a 0x4c6299853509c6 0x1fd20a1c4d10f91 0x12343e3419986ca)) (q (w 0x76e0cc870709d6 0x50e0e481f70286 0x4c4133829b04c2 0x198431688630fe2) (w 0x17e42ff85fb0bfa 0x49422988c501da 0x65402283aa83d3 0x7a4052823104ca))) (q (q (w 0x114c0878a43022a 0x7c08581110362 0x7c0848073009a 0xa6c0a1825e822b) (w 0x218c3f8813104ce 0x17ec2fe86610c5a 0x116409285f90bfe 0x43c08881951486)) (q (w 0x45407088c501ba 0x114c00f810b00e6 0xa6a098c1b1009a 0x96412d812f063e) (w 0x1664155818303fe 0x41c06e80d90262 0x1cc0268111022a 0x1f3a08ac1b1003e)))))) (q (q (q (q (q (w 0x1c643cb87c9007a 0xa544dc82608263 0x50e08a801f00e6 0x1a3c34286730719) (w 0x6640ed81d1081a 0x17f43f885ff0c5a 0x4c435941db824a 0x290c22b81db0faa)) (q (w 0x19842f585e108a6 0xfac2be82a10bf2 0x2ec07088c501da 0x50c2298a4308ae) (w 0x13408781110216 0x45411b801f00e6 0x1d9c158868681db 0x105c3fb846f0e22))) (q (q (w 0xd3402b859b0742 0xa8c018413184c2 0x4c407088c508ae 0x44408580ed024a) (w 0xa5411f8243046e 0x13408a810f1486 0x136229801f00e6 0x1acc3cb82dd108d)) (q (w 0x5449685cc80e7 0x8c408440ed8d32 0x7c026827904c2 0x6442e2825e822b) (w 0x9e406589e90356 0x1e8c1c187a6824b 0x17fc2f5862d07ee 0x1a02098c4590bf2)))) (q (q (q (w 0x20942e9867f025a 0x12c416182fb0262 0x77c076825b0052 0x59c0b784b3046a) (w 0x7242f381f513d2 0x166405d84531486 0xcb428984348053 0xa3c03b84ab0a7a)) (q (w 0xa431c81ef0992 0x364092816d0b32 0x45408380e101ba 0x9e443584530362) (w 0x7c08781110216 0x1da014c04d13c6 0x277c34040d9834e 0x1b4206ec68f0cfe))) (q (q (w 0x1f543d3879707e6 0x19bc20780dc81db 0x3b60768a070d02 0x209419983651051) (w 0x3b408ac92f1012 0x98c02b80bb09aa 0x12cc06c825f142e 0x90c11f89e91486)) (q (w 0x42c088810f0052 0x9e4435801f08a6 0x179c1a74029809a 0x105c4a0807081db) (w 0x4b631988670742 0x10d415a83311059 0x5142a0853d076a 0x1d1c223833c8263))))) (q (q (q (q (w 0x17e400987450eaa 0x1b3a0a1c459125e 0x1ea20b6c6d30c22 0x5b420787a3137e) (w 0x4c331892902db 0x12cc277814306b2 0x3b4229812d0262 0x4c42c41438362)) (q (w 0x252a0b7c0710a32 0x1fc419e85230ace 0x116449785fd0026 0x150429e84070a0e) (w 0x2940374191828a 0x14dc37f815900df 0x24bc009833d11fa 0x29408641ab8362))) (q (q (w 0x1fe418c839d0a6e 0xb040d584070802 0x5bc0a2819109a6 0x7bc0a182bf0376) (w 0x42c0d880ed0c4a 0x7c0878a430222 0xa4026829b08a6 0x1d4c2e98678821b)) (q (w 0x101c28c853e8323 0x6ae08a892f057e 0x30c25981910026 0x5cc3d285e70b32) (w 0x6c414d81c9021a 0x4440858029009a 0x114c00f810f1486 0x76e24683e8821b)))) (q (q (q (w 0x1d4c3a7867903a2 0x4540f4c01303bf 0x1d3c209867884af 0x17fc009862d0ea6) (w 0xea12dc459125e 0x20242af884909b6 0x101c20081df0026 0x4c038403b84b6)) (q (w 0xec12b42938f7e 0x17ac330803c8077 0xd641c285f90bc2 0x1d5437e869d0e8e) (w 0x1d443a2873f0e9e 0xf62298a430026 0xd2c27a84b302d9 0x198c40483591252))) (q (q (w 0x114c521803d125e 0x109c29c846a82db 0x233c330833d0732 0xaae3a784670376) (w 0x21bc1e486750a09 0x122c30e852910aa 0x12cc27b85a30942 0x13d420c82fb070e)) (q (w 0xd2c1b084030802 0x190422c845d080e 0x19e423382ab0bf2 0x1d3c3aa874b0d7e) (w 0x4fc3a887450e7e 0x1e540df87928557 0x8d404783c90f32 0x1264160839b040a)))))))) (q (q (q (q (q (w 0x10041c384f702d6 0x21bc494834b078a 0x198c404840710aa 0xaac009892f0cca) (w 0xa5c09f816d0376 0x43414182870076 0x444229810f1486 0x134014801f0216)) (q (w 0x1c23385c28077 0x214c1cc8011001a 0x198c203886f1252 0x6dc009892f0cca) (w 0xec09680710742 0x43c521810b0052 0xa1c1418453003e 0xef201dc04d021a))) (q (q (w 0x137c20384030622 0x1e940ef8013022a 0x265a086c04d0362 0x65c25b8493092a) (w 0x74450383e907ca 0x1d2c33c869d00e2 0x1d4c39f87550dfa 0x6ac09fc0130ea2)) (q (w 0x6fe0a080708357 0x50409682bf02dd 0x90c11f82950356 0x134086803b046e) (w 0x290c088810b0052 0xee229801f021e 0x21441028315026d 0x96c06f80db080e)))) (q (q (q (w 0xd4a086c13d04ae 0x1de411a8159004e 0x24bc40480db080e 0x6c408681e9022a) (w 0x4440858029009a 0x41c229810f1486 0xa4a013c01f0076 0x141c2ec40f181e2)) (q (w 0x157c19c853f029a 0x4fc4978809080e 0x290c0888029009a 0x8dc229801f021e) (w 0x9c14a823f0486 0x4c0788114821b 0x4340b980710266 0x6c40138243047e))) (q (q (w 0x4440858029009a 0x7c229810f1486 0x291429c8850804f 0x8d40b58155127a) (w 0x5b414d80db040a 0x43c085813d03de 0x1e9400f803b020e 0x6c4014804d004e)) (q (w 0xa0c0a18a5281e3 0x290c088810b025a 0x1e9400f8453021e 0x9c31280290362) (w 0x1a086c0f1009a 0x24bc0ac840710a6 0x1c41028013046a 0x14fc1e28882825b))))) (q (q (q (w 0xcf2099c1451072 0x1d0437f81330a6e 0x144c29b8318827f 0x14fc1e281390266) (w 0x4c497840710a2 0x36c0968283027e 0x290c088810d01be 0xec0838453021e)) (q (w 0xa40d887a5003e 0x3c402680270c4a 0x219c48a85d88077 0x4c49784070282) (w 0x90c11f8295037e 0x290c013803b046e 0x13400f8453021e 0x22fc1a4401f8052))) (q (q (w 0x179c5294027868e 0x19a429840298506 0x1fc4431841d0a46 0x199433180490472) (w 0x1424009826d1086 0x1e7446284468077 0x1df41a587b306a2 0xe0c4e684eb096a)) (q (w 0x148c32086490c5a 0x14242cc87eb0f62 0x2904341810b0f6e 0x1f6c3dc878d021e) (w 0x7c0d881110f6a 0x4d8226 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(7,10603716638),(8,1026919682631073939),(9,516155),(10,657604719695413264),(12,95663820357678),(15,70375254507567),(16,9298172425882526007359),(17,1835103),(19,8855446075509992636560),(20,1139542659268198544),(21,16174768303),(22,16174530623),(24,5111612930524372717771967779299384),(25,3936255772883612713417317975465829321886867472),(26,11745435793),(27,1860048775424000070),(28,123314750656774361684967490),(29,174245343383711539885586200857215072706585),(30,70730204065627246884036671),(36,4612203984067756539964),(37,13651113095330943262770),(38,9298239964479948046383),(39,138548935041052),(43,1026923531391565992),(44,8892272009660182266008),(52,8412566580757278351528),(53,596758130264273698527408160936),(54,626470204098535413623326884008),(55,828761848379859091),(56,837768498281513018),(57,113648325283735774079877176),(58,8855504605810728960144),(59,1026919682631098536),(62,1085495068646301872),(64,828758000223346835),(65,120960977551507),(66,139102919286941),(67,1135020364117237831),(69,4421959005077772496788526044266588),(70,76171218804135863852015772),(78,5111761478491907765276557250854974),(80,7707939643711617656605253402067041),(86,138549069258782),(87,309519770608105091763265830959),(89,873792346625597578),(97,8707921672960638042284),(99,5111761493604513600185143707500606),(100,11326598124673876353042),(101,128655411290286),(102,284755528881373902945917329437),(103,56523739179598271273287743),(104,247603725590029680316829155334),(108,1067478468093370536),(110,65891770268190263990239248),(115,837756402579759239),(117,102816686661805),(118,76473413581726354662342800),(119,309519769796358240940650086425),(121,13873086582490900660302),(122,16175112368),(123,623984045235574551670631940158),(124,873794545648853130),(127,626470506366924345523415040176),(130,232759326963731768409197854742),(138,4868318093886949531325047417536574),(146,9335106446426054705290),(147,247605539200129040543652315146),(149,6863017556718577172626),(151,873792345753075846),(152,626470506366906329473557635228),(153,76473450407667105881620661),(154,14905419600110310195234),(155,873791246241448070),(156,873797843311214726),(160,139104395690157),(163,564566551012904980684949651611),(165,259998541189180248672323338274),(167,98967926202470),(169,232760536037143348928926007322),(176,916177787583101432530488442964),(178,500916249433730844048614312445708524388418),(180,101716571013289),(184,1139513522210095258),(185,16980467885),(186,7342632900436203716742),(189,4722789853673566847002),(192,10201325592),(193,76171182131347188388135085),(198,14020088509200773636125),(199,1053944579064430763),(200,4868238862096329502957021142925360),(201,1053944578930204810),(202,1053943479552794762),(204,931007080724327424217991282769),(205,34714767393885933500583382057903757640672481845282),(206,623976187808150934638456979512),(207,9335137998014946959547),(208,76171182081766904314904638),(209,1414163272302936090),(210,810742502202212376),(215,101716503920686),(217,8620303888645783627377463232553007),(218,51681207656487),(219,1053941280395296874),(220,76473450263543120370319516),(221,14698438810),(229,8265127720761850642528),(230,5111558443933421869005267150553118),(231,1053944579131490442),(235,12618581872587074895894),(237,34155954870293305160499217),(243,9334899280843732582573),(245,76473450448206100537344194),(248,37783211944479808920453149),(253,1378133375302656018),(255,9298240006267967209642),(256,8670987630425534726253),(261,7651336297),(262,16913309813),(264,132503299317935),(265,132504641470601),(266,16912392278),(268,1139542662825058485),(270,13355924648408021327914),(271,4280081525947423653944),(277,9298244482926741102748),(293,41875428337348086576982048854042673212),(294,63145348290971402350547985950191345693),(295,1414162721943142426),(296,1135006073687965813),(297,213859239837726),(298,927840490828922958),(308,102266259095598),(309,2596457949340253329219724446990398),(319,66800641758581733673123996),(326,68915929865478614002499718),(327,1139543212648267963),(328,10603716655),(329,39881018510493931053702301986249752664),(334,247614002861602096447494873094),(335,14020088509202183315548),(337,129205167136941),(340,16443400338),(342,125356406612143),(344,170160293405068542437554179787337528221713),(345,16174776489),(348,34155954870293302811500561),(350,11677671470),(351,1139531116543705242),(354,139100771664026),(355,5132046385134016889819271919812764),(358,828760199716397191),(359,113809856487558),(360,12027664488512367419398),(361,2068998919981883390543564107759622),(362,120960977633482),(365,13892804747),(366,138554572185712),(367,846777896760860839),(369,4280113052794485407824),(370,102816485335207),(371,8412701699742960730266),(372,2535588437306359771240219344781360),(374,103366442475689),(375,14564319433),(376,623994626214566606479017214155),(377,8264825962541768753208),(378,1026919682832433299),(379,68917073743777711762563266),(380,981870484633411611),(382,26296350451642499535708185),(383,37783211944466064555089945),(384,8265123242997524987979),(385,5111677298569826727285816853987390),(387,12175256455500821782538),(388,123709622444234),(389,9335151511563211866289),(390,1085496717980852429),(391,103367400792108542938767439),(395,8707921672962785788108),(396,8634067138824843673804),(397,1053962173465305226),(398,316941969865886777400950497302),(401,7707939643711617548504566680567905),(403,11812593833),(404,1008919576833032288),(405,128653464461342),(409,8855139796093801996316),(410,8855148803289835233310),(411,1026923531391606929),(422,129205167038618),(423,9335133493863080427697),(424,9298240006267967594703),(425,1080972771884539985),(426,5111761474865130360475865255182398),(427,436900847076114494),(440,132506722099345),(441,1008889887065866302),(442,8892357580805304238225),(443,1008905284121591904),(444,316947410622438425180424880170),(445,1085491219281461295),(446,35063091988389440807960626),(447,1080981022584717456),(448,37783175123057503957090366),(449,1657386792527913008),(453,9335133493863080427692),(456,711654509138894875),(458,76171181577331859809353784),(459,12618090910408098652182),(462,14228807826),(464,98967590600818),(466,837756402310529047),(468,120411087610010),(469,8080583734224185606283),(471,98967590600806),(472,279805581965369832403850690582),(473,134704738664600),(477,37782916796574629567627293),(478,594273483849931492667354185790),(482,139104395952333),(486,34760011924705551143452694),(496,594267439516053382294871162936),(498,35063018169868706654658577),(500,34155991763781452579602449),(503,309519769796358258534916530202),(504,9298239996914467348573),(508,9298140877039728304144),(510,37783101309054662612598832),(516,12618090910408166268950),(517,12618090910408166268998),(522,71032730817082911062605962),(523,810742502202245148),(524,123314123386407213708361757),(529,76171219033846932370194600),(533,58491143576014790315465231565505151032),(535,842271548085887126),(536,9335079445721964413122),(537,1053929183887835183),(539,981871589849776175),(540,1058466322915647686),(542,86871083204655),(544,86871082975279),(545,38689795655751236520992824),(546,316941969755170284161674199062),(547,1022601344229814078840305811543),(548,1135039062526509102),(549,1697916440328028202),(550,1080994218401956011),(552,13825720415),(554,38689906390261073732845630),(555,5111761478492498133144509994434622),(557,9334899280843396972712),(559,34155954870292205648936977),(560,227057741840443),(561,837755298369495067),(564,623994321105041276018616942654),(566,8634067138824709456076),(568,132503702012077),(569,206716776783960),(571,4868238862701899384060636616654904),(572,129206240657503),(575,76169189527162169223274552),(579,103915124400214),(580,132505044336774),(587,1013427025824710702),(589,911167394966421455234942025776),(590,15638003880),(598,71032730677460326558285992),(607,2535581007851665260734022372622370),(608,123709756661965),(609,15680673785351567638576),(610,139104597016685),(611,810743601982406702),(613,132506990280872),(614,5111721883150034034963668148142142),(615,4722834908913844338744),(616,111834936554358909220741170),(619,139103053267039),(620,1058466322848464977),(621,1080994218401956012),(622,1135037413930541228),(625,1053911040134094957),(626,8855446083207043825808),(627,15100198936),(630,139100905865302),(631,130307833077937),(633,79170608947231),(637,1134975283670835283),(638,1544798451580813394),(647,123705662029871),(652,16443408564),(655,34760011924705548257411097),(659,13873086536305171169308),(662,1135020365459718175),(667,132505044328583),(675,1080943082922696735),(676,237503102304318),(683,14351864145614343323654),(684,1134986279256449055),(685,702640709861367836),(686,14315123789751604543522),(687,1080977169931051089),(688,15089733908562725388294),(689,9298140884736309698590),(690,1693488162481897560),(693,3514655),(694,3547451),(695,1711436585595797564),(698,3547417),(699,8412557569709464420506),(700,2596457949340327102683570799861789),(705,68917073748282960456048834),(706,38689094607401245508583449),(707,14499591230488700059682),(710,279805582297415733729370300438),(711,837748699420811295),(712,76473413581743948660441260),(714,130306826453197),(715,8412701700842472407194),(716,227),(717,1080962878159519856),(718,594245071879327059109264850984),(723,3350841),(725,1085491220020134095),(726,9298212975316300472413),(727,9335137992516986142927),(729,114857251103395483231240252),(730,846779546028163211),(731,711649014735487006),(732,316950433158366410535554383914),(734,12064467880474358923270),(735,2777395),(736,14942313105852063088706),(737,80273610948710),(738,76473192009123889749041324),(739,80273610948722),(740,16980517037),(741,711652313672310808),(742,1080944184179867760),(746,512545865469466838990804467734),(747,129207314800711),(749,12685009062),(750,102816686669997),(752,3383639),(753,8892339547157757026351),(756,3514711),(758,3416411),(760,264948790558054204299589271594),(761,9298167915134260592686),(763,15637995687),(768,1135020366399406204),(769,563003285842886718),(771,1544791853705740358),(772,86867861291024),(773,911191573482813743968937181201),(775,3449191),(777,1008890435613351967),(779,138546787524713),(781,1080950781652107311),(783,10551960980964509982742),(785,129207314809039),(790,3481969),(793,981883686357368922),(794,35063091988392191936053318),(795,1134993975368638494),(798,287236849347507371761057022026),(799,76171219020332837100937416),(803,76171219020332837100945608),(808,927837183837200401),(811,132506252337354),(814,132503769120937),(815,202868486029374),(816,3383667),(817,228707009282110),(818,230906032537662),(819,233105055793214),(821,47524079486250547640523421628393570335),(830,708147646965437013634884821018),(854,65891069278403566311555128),(861,1053937981860438171),(864,539798683541831705747122258066),(876,539798683541831698600162377866),(880,72846488427326089177825432),(897,708177870553942005196874301471),(899,13577366650333239574576),(906,37783175123059703584325706),(907,1103511116020621519),(910,30225248653401504820248600),(911,120410483581133),(912,1135006073687965820),(915,14020660473500275490876),(921,38689795655751236521017400),(942,139104060407925),(943,14020102025498757791804),(944,4219253743424906207533427616636953),(948,4198775729018956614865915641847833),(950,4198775729925872345012670199750681),(951,76171182131347190535807180),(976,2596457949340253315707825784758334),(978,1139543212647989422),(1005,8264925050529462878257),(1006,196819561537603),(1007,196819561537571),(1008,8412692695292820635842),(1010,931007080724521115290885750872),(1011,79171682689055),(1012,3383655),(1013,123152886472800),(1016,3449209),(1017,3088753),(1019,5111761487862964705440462034108478),(1020,139102986346675),(1021,29319661174409643805589529),(1023,1693417239149863000),(1024,227057741840446),(1025,139104395681961),(1026,4722888952109372784696),(1028,4722803383716452892734),(1029,139102986313901),(1030,4280153588489935061062),(1034,1058448728715903115),(1035,4280153588489666625598),(1036,1058466873409683663),(1037,13893189703),(1038,1661887643308867626),(1039,3547423),(1043,235304079048766),(1045,12987016787982040104977),(1047,15637995688),(1049,38689795678274732215959600),(1050,102816149790893),(1051,80273610948694),(1052,9335079443522806939842),(1053,3514721),(1054,14631026783),(1056,3416379),(1057,4612203984067488104504),(1058,1008886590141939808),(1060,1139531116141191322),(1061,16443449524),(1062,8412728724089973891266),(1063,138549069316191),(1064,14765744323),(1066,3449175),(1070,316947712374210425078300475414),(1071,76472970792326687528386754),(1072,34760011924706101771681818),(1073,3416445),(1074,1135006074023149614),(1075,98967590600790),(1076,14315123807345938333762),(1077,16980418748),(1079,3449203),(1081,120409073901718),(1083,67706745750898610778406958),(1085,1058448728581857446),(1087,1139543212648267957),(1088,132503769120943),(1092,139104395583661),(1094,138549069357086),(1095,123155906568222),(1099,95668115595310),(1100,13423403142),(1101,15369224287),(1104,13087522911),(1106,8892344067255361183910),(1107,1612350795918393382),(1109,1053929181136314398),(1110,8634085096041432768608),(1111,8265123215508995563547),(1113,1433769),(1114,837756402579324955),(1115,16107962497),(1117,12550840490),(1118,132505715417264),(1121,123156979982382),(1122,1135030266030686301),(1125,1080987070167130256),(1126,12416581807),(1127,3383659),(1128,139104060408020),(1130,129205167063215),(1131,13909421561056567590972),(1132,103366643761299),(1133,139100771729578),(1134,1661887643309064234),(1135,1715930838837510218),(1137,16443400372),(1139,1135037413930401964),(1143,13872528067409711112248),(1145,35063092028924588582436946),(1149,13893189766),(1150,14698537099),(1151,1139544862318485724),(1154,37783212016548400826384464),(1157,37783211944483109133058077),(1158,1139544861244612796),(1159,114363102060679),(1160,1008885487811026975),(1161,1008893187614048303),(1164,3481963),(1168,12685009069),(1170,10551929457416385806361),(1171,139104597278829),(1172,3416427),(1173,76472970792326687394119834),(1174,34156139337734039571472401),(1175,4722803383716721393726),(1178,38689094629935189986885658),(1179,4280081524847911886904),(1180,10330573020586223779857),(1181,986391685037965471),(1183,13356005721448725102666),(1185,8043618173089700036743),(1186,130303940485293),(1187,16980025520),(1188,86441553801714655652192281),(1190,4722789855321559089174),(1191,97318457368710),(1192,38690238350587407786033181),(1193,209465555796030),(1194,38690238436163497690366014),(1199,129207314800721),(1201,13577744960948678787176),(1206,130307229155533),(1208,1612350795918622790),(1209,139104060407995),(1212,76473561110659443088392348),(1215,13651113095330943262802),(1217,9298244509318241714379),(1220,1008885487811289135),(1225,227808473537925018619830550550),(1226,284758853980834210783664201807),(1228,70730204164734479723225288),(1229,1135039612953682121),(1232,13208386729564038815782),(1234,1801471740275482642),(1235,2974039),(1236,8670996655768946098330),(1241,1693488157649854552),(1242,1080994218401956017),(1248,1302623),(1249,114852675792886373922201660),(1250,14564253830),(1251,1785951),(1252,113260302041135),(1254,111225898279992691517685777),(1256,8855274911783164182555),(1260,68915929865480813361356946),(1261,8412526042313250930856),(1262,9335079418780842295464),(1264,1139536061862895788),(1265,139100771778736),(1266,810742502202261534),(1268,139104060145844),(1270,101716638163114),(1271,9298244509318241452204),(1274,316950433232094832887673085981),(1278,1139543212178137261),(1280,9335151511563211866284),(1286,34155954870293303012827153),(1290,128107064975527),(1291,986391685037899935),(1294,138548129734672),(1298,41875570492507998084282132150068199580),(1300,1026919682899566764),(1302,1139544862318485692),(1305,13355929156955920621615),(1307,16913268865),(1308,837753099548024890),(1309,95667712892974),(1311,5608467799828595417175),(1312,123155503587415),(1313,15033630809),(1314,8080547694432385982598),(1315,139100570378413),(1317,851272699154243614),(1320,1085466478122352670),(1321,12617949360),(1324,8412562071110269894824),(1327,1026922431678636204),(1328,23021338347661456369435631926623548306756984127644)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1302394 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17c206dc4fd078d 0x1e744628301071e 0x5dc02283ab11f6 0x294118884504ca) (w 0x119c3c68107014e 0xc02022c7b70f62 0x18f406d82fb1036 0x1e343ce88c5071e)) (q (w 0x1edc23387b90a12 0x1ec43d9804510e6 0x8c440a8844808b 0x36e08380a7014a) (w 0x37e29184810a01 0x21842f787f110de 0x102a078c38f07ea 0x178433087f101be))) (q (q (w 0x37e1c786530cb2 0x984112865d00ad 0xd3406f856f04ce 0x1e7446280f10176) (w 0x1ec43dc85090f5e 0x42c02280db10e6 0x1edc3c6810f1482 0x30c3d940458226)) (q (w 0x52c2598197097a 0x107c20e85230a62 0x12432086530472 0x4c13684611086) (w 0x16643d880450e92 0x1b240d887b70a12 0x1c3435487630216 0x1ee43c6810f1482)))) (q (q (q (w 0x116026801f0226 0xdda026c24313c5 0x9e40a080cb1006 0x232c223877c81e3) (w 0x17843ce8979061e 0x1012086c53f080e 0xafc50b839d0952 0x8d4101810d01c2)) (q (w 0x1d40b3850701b6 0x1fc44f187ff01da 0x20cc313862b046e 0x9e44f484b30706) (w 0x1e340878a410216 0x1f6c01487b10f6e 0x44c3da87eb0222 0x30c25c87b280eb))) (q (q (w 0x14f42e08287026a 0x13ac259835d06c6 0x1434285823b0706 0x205c26786270a0e) (w 0x1d43a4801308c2 0x1a0c3da87db0fd6 0x1c3435487630222 0x1e340878a410f5a)) (q (w 0x44c3d885990f6e 0x7f449d813080eb 0x9e407884c913d2 0xb242b080388187) (w 0xc14049809908aa 0x1e740eb838f0816 0x1e343d6870d0ec6 0x199442a87b708ce))))) (q (q (q (q (w 0x14ec14b80fe81b7 0xdb442f40ed8a7a 0x1154245838709e2 0x36c07685070a46) (w 0xbec190805f0efa 0x24a425183790966 0x198c320846702f2 0x1e9400984610f66)) (q (w 0x1ec403a80c30e92 0x1a0c08581b10f6e 0x1d943d786a90222 0x44c3c6810f1482) (w 0xb4a022c045003e 0xf2c03180610726 0x25c03284930792 0x290435488170a46))) (q (q (w 0x2004320870d0ec6 0x1424309866510aa 0x3240fd4061803e 0x7e40a540638412) (w 0x140c25d84bd0712 0x14242338a3308aa 0x199443786671232 0x30e3098a4280eb)) (q (w 0x16c3be83710d05 0x1424291848b00ca 0x7c3dc88010c82 0x1edc03087b50186) (w 0x7c3c686e90f72 0x2872030c0450522 0x1bba061c63700b6 0x148c30d848d0fce)))) (q (q (q (w 0xa4440080c30c82 0xf642e540c9887a 0x326064844101b7 0x11c40658a5113dd) (w 0x6c437880750dba 0x1b7c36b848b0522 0x10444aa40758dee 0x13c431184b30dce)) (q (w 0x1bbc03a837b1392 0x122c11b86f70d72 0x201440086410a46 0x40c1e540758522) (w 0xa84094806281db 0x199443784550a06 0x18c24080ec80c7 0x19f405e80bf0fce))) (q (q (w 0x201429180750ab6 0x30c320881f10aa 0xa4440085490cca 0x1b3407786ae80c7) (w 0x1d645a87a30f9a 0x18e21e80630191 0x18a05ec5790d4d 0x48408f844101b6)) (q (w 0x18602280610236 0x1ada031c3d90cd9 0x15944f140c387b2 0x32613c8125121a) (w 0x5e40bd84ff094d 0xbec02180c90dba 0x109420083ff0176 0x10241e486e7070e)))))) (q (q (q (q (q (w 0x190400f86e90362 0x246441385e91002 0xa4437a86f10cce 0x141c48686e68087) (w 0x7dc2828503071e 0x9e4251817711b6 0x32c4f484b30656 0x1bc437a81b104f2)) (q (w 0x115416480388193 0x1744183838f0816 0xc8402f80550ac2 0x1b5c45583791466) (w 0xf6433886eb0dbe 0x209c2f486e50d2a 0xa4437a86671232 0x1b7437786f102f2))) (q (q (w 0x199c48c81210192 0x24c148866510de 0x1841ec80430132 0x7c374811f0d2a) (w 0xe0a01cc0450dca 0xcd437989e90966 0x10e13c81b10052 0x90c11f829900d5)) (q (w 0x10a02ac2790372 0x6c437780550cbe 0x1ba4090811b0522 0x8041c14043803e) (w 0x200431385990dde 0x10c3d283350de6 0xa440d8803902e6 0x7c374812100c2)))) (q (q (q (w 0x11344f44039808a 0x9e407880cb058a 0x75c05d87491092 0x1b2404b8925017e) (w 0x47408c8a430d52 0x19402d877d0d06 0x1e34413856b0bd2 0x132021c01f0362)) (q (w 0x98406c81a70b8a 0x9e44f4886b058a 0x113411288da809b 0x11944f1846d00b2) (w 0x212c154812512da 0x1094071890d01ca 0x9e44f4811f0236 0x1102035c0cb009a))) (q (q (w 0x2ec413856b0cfa 0x4840d880cb009a 0x18401c8043023e 0x163a026c0450522) (w 0x19f42ad8093817e 0x134413856b0882 0x10c08d8121023e 0xe403080450522)) (q (w 0x13600f89108087 0x1df445785d70795 0x209c032894d0bd2 0x46452186a9012e) (w 0x114148804d023a 0x7c3c680430072 0x278c0e48382809b 0x2ec16280d90486))))) (q (q (q (q (w 0x15ac313861b0cfa 0xa4441388010fce 0x6c4014827910d6 0x1c5c1bf40998966) (w 0x2434425851908ca 0x2644f440c9884a 0x13cc13c81b10052 0xe402281b100aa)) (q (w 0x48408d80610086 0x19f2021c04d023e 0x209c2ad856b0126 0x47c02184410522) (w 0x114026811b0242 0x25c30f40398072 0x13044da89728087 0x28e43a24045884a))) (q (q (w 0x28e405e8692809b 0x1e9a02ac50907b2 0x18b41c14061849a 0x4c1ec88048127) (w 0x1c40d2825110ce 0x2f651f84768133 0x36e26788430c2d 0x39637b87030f55)) (q (w 0x1e6437a89490da5 0x231402440ed8d6a 0x262077c7b70f72 0x219a04cc2370486) (w 0x8fc0ce81a507b2 0x12d41c140f1846e 0x290c3f584ce81ff 0x1e541ec86b08207)))) (q (q (q (w 0x3400880bc821b 0x1ffa006c867000e 0xaf4008c3830fe6 0x1cdc39a8509096a) (w 0x774432873b0e72 0x112205ec13d0392 0x1ffa092c0391166 0x142425a812991ae)) (q (w 0x1cdc39e87351476 0xfba096c73b0e72 0x22cc09641318182 0xa6c1338125023e) (w 0x2f61218039017a 0x1cb416184d90e51 0xe5c1e589cd09d6 0x190432485e10c5a))) (q (q (w 0xf6424680970ffe 0x44c34d87350db6 0x1cac33b8509023e 0x7b439d87390892) (w 0xe40e481dd10ca 0x1122092c0bd027a 0x4c4396412d864e 0x4c639d873d0d7a)) (q (w 0x194209fc15110f5 0x19dc36d813106a2 0xa2c09f80190e56 0x4b408d81130242) (w 0x4ec09e80390b32 0x49414d8267017a 0x8b412e40bd8486 0x3e40458764824b))))))) (q (q (q (q (q (q (w 0x10bc11a408b820e 0x22e0de81850116 0x55c06781070249 0x22e14c808b038e) (w 0x22c01ec03d0e91 0x22e087810b0026 0x1ecc1fe85090f41 0x115c1b987b90f6a)) (q (w 0x231408881c90116 0x22e0878a430216 0x8dc1bb803101e1 0xf6009803c8063) (w 0xf422b81030729 0xa6c11b8031106a 0x112405e808b14a6 0x42c46281110072))) (q (q (w 0x37a045c10f1486 0xe8431980a107a6 0x7640a7886704a2 0x8d404f86d8819f) (w 0x7f406787ae81bf 0x37a067c1d900ae 0x33c12f81bd030a 0x1d140668754819f)) (q (w 0x33c3a486bf0e8e 0x3364628013001e 0x1ed43d98653053d 0x11a440087b90f6e) (w 0xa644628123019a 0xc6c01340cd83c6 0x174012802781e6 0x2ec03d80dd0152)))) (q (q (q (w 0x6f40c2823504c2 0x1f9412f800f1486 0x290c22c85fd0fe2 0x1f0417487ba819f) (w 0x15c10687c50f86 0x17401340dd83ee 0xd4c22e85fd0fe2 0x98403d80a9004a)) (q (w 0x97c0de8185046a 0x16b41fc80dd004f 0x3c52181c9019e 0x12d42848010819f) (w 0x1ed43d987b101bf 0xfe2078c7b90f6e 0x24bc3fb8563004e 0x72452180f1019e))) (q (q (w 0x1d5c25a8752804f 0x1e9a067c1910ea2 0x180c2fc83f91056 0x496400892f06aa) (w 0x3c401380cf0026 0x33408b8a430392 0x9e0ec829903c6 0xf41b980db0729)) (q (w 0x23145218237106a 0xc612288c50062 0x117c3e685090f95 0x33649b8a1d05ba) (w 0x9442cd83e50349 0x185c284820a825b 0x17f410f87f10a52 0xfe41f8882b06ca))))) (q (q (q (q (w 0x119c47940cd819a 0x1ec43ce8509071e 0x1e343db87b50f66 0x180c35641318f72) (w 0x46409880cd06aa 0x8dc1228a430062 0x22c0138a530536 0x9e01c8449017a)) (q (w 0x6ec0c280b310e5 0x4c06780e1142e 0x724078812308d2 0x15c06e87bc8063) (w 0x33c06b82610117 0x1d8435940cd8026 0x157c0cc87970de6 0x200440486410696))) (q (q (w 0x3c4018810b019a 0x78c0ec81c91486 0x38c05183228063 0x22ec1308235030a) (w 0x1fc405087e505ca 0x7642fd85fd10c6 0x1a42050c1170536 0xccc20d87d71056)) (q (w 0x33c050845908ba 0x45c14d81e30392 0x106c1b289048143 0x1b1433f84b5091a) (w 0x1e6c3cb87950f26 0x78c05083d3042a 0x8d2050c1170536 0xb9407188770146)))) (q (q (q (w 0x1d2402b826104be 0x76405087af06ee 0x3fa050c4490536 0x1ed43d987b10c4e) (w 0x4c23488010f72 0x2f401881170142 0xa6c0f181c9004e 0x1da018c0390892)) (q (w 0x285c050c12d0d0e 0x48c234847f106a 0x5f405040cd846e 0x4c1f080d704c6) (w 0xe5432081988143 0x33405088011012 0x105a050ca43046e 0x94439081a505fe))) (q (q (w 0x8dc23f8835019b 0x10aa067c245047e 0x46406788010bf2 0xa6411f82370142) (w 0x97a050c2451486 0xdf43a481f702fa 0x210c3f584670026 0x1ed43d987b10a12)) (q (w 0x2841bb87b90f6e 0x914521823f046e 0x112405e80270062 0x61c25640278072) (w 0x19e40ed87488063 0x28600987530e9e 0x1ec2067ca430249 0x1ee43db87b50702)))))) (q (q (q (q (q (w 0x35e52180a1019e 0x3763a283d30e91 0x1b22050c0130142 0x1edc3ce874913ea) (w 0x38623487b90f1a 0x72405080d7022e 0x45c52140d78536 0x3c62af80f71012)) (q (w 0x1ed4341860b0ef9 0xd44400862701e2 0x7242cc80a101ae 0x7640f180310536) (w 0xf8206bc5990536 0x1d2207bc01311aa 0x11fa092c3770546 0x3dc08c80cd0546))) (q (q (w 0x8fc11b8013024a 0x3c2066c2450532 0x33e2cc80cf06a2 0x3de3dc88430f6d) (w 0x4642668351018d 0x166406680f7019e 0x35c1228a43046e 0xe42248027017a)) (q (w 0x19240e48092804f 0x12d41ec87ff0536 0x1cd434d85090042 0x6439b873d0e56) (w 0x8d2049c73b0e72 0x6f40c280e900f6 0x13ea063c25f04c2 0x129425387ff096a)))) (q (q (q (w 0x178446787f10792 0x123427586270c56 0x12d440e8706819b 0xd2c17d80cd0f9a) (w 0x94047890f0692 0x129419d80f2819b 0x178446787f10796 0x35e1c186270c56)) (q (w 0x35e06b84b50a59 0x35c344805d0f01 0x112a066c08f019a 0x1e4c3ff84b508ce) (w 0x33410a879b0f32 0xe4c00089a4819b 0x21bc1e484d100a6 0xbec253861d10aa))) (q (q (w 0x81c02e87850692 0x1e5c2cd868d08ce 0x1f243ea87190ee2 0x9400b808f019a) (w 0x1924261890e8003 0x17424687ff0f06 0x1f4c34587c70a12 0x600087d10f9e)) (q (w 0x119c25a88dd0705 0x1abc35a86b7002f 0x1e6400b8792819b 0x5e06683d90f36) (w 0x3363cb83d90d65 0x2a4000810d002e 0x5dc0de80e3046a 0x22c063825f04c2))))) (q (q (q (q (w 0x3c14d80eb0392 0xe404982490042 0x1bd40e686f28117 0x8d405480010dde) (w 0x9840bb81bd01c6 0x9243fb80c704be 0x3fc0a740018392 0x5c0bb88bb10ca)) (q (w 0x408680cd0392 0x189c01c81d90532 0x36c10540019002 0xf643574017899e) (w 0x3b43d440d78f26 0x1ada06dc0e50a12 0x8541ec86b50a12 0x5c06b848d0a4a))) (q (q (w 0xa6c11b807380e6 0x22c40086410002 0x24c090811b017a 0xe4013811f0226) (w 0x1d3c1ec80de8003 0x1d143ab87550ea6 0x2492045c7510d3a 0x1bdc35b8093817e)) (q (w 0xe0c40b84b5042a 0x9b42d940df8026 0x138c3e940e58f9a 0x3941c1881701be) (w 0x1e6a06fc0130a4e 0x35c1c184b50186 0x1bca061c0df021a 0x1e5c35989d1124a)))) (q (q (q (w 0x1904329856b0186 0x4c40088270c4e 0x258c1a0408b8116 0xbec32482c30c5a) (w 0x1c543ff885d0e86 0x12d4284848d0762 0x1d4c3a783a51472 0x1d443a287570eaa)) (q (w 0x190403940c38026 0xa6c11b80c31002 0x46c000808b0392 0x60138113023e) (w 0xc2039c18303e9 0x8414d807301d6 0xc40ec88d48043 0x1cc010801880e7))) (q (q (w 0xb2c1a887428043 0x178420483cb0e8e 0xf6428487ff0c82 0x1d543a9874f074a) (w 0x166434e87450eae 0x36c1a880f280e7 0x189c320856b139a 0x205c4008827143a)) (q (w 0x1d2061c599091a 0x1743c0879306a2 0x30c3e586ef0d12 0xd4403040758b32) (w 0x1e1442085ed10c6 0x1b44492805d0afe 0x1a3435989d10de6 0x1d43ea87d70f2e)))))))) (q (q (q (q (q (q (q (w 0x1ada030c0130b32 0x1d634986b5031a 0x1e6c362826d0e4d 0x1194203807507b2) (w 0x189c32984eb0696 0xf3c009848d1002 0x1cc03080d7019a 0x2640bf89ec80c3)) (q (w 0x1840e48a530536 0x4010803904d2 0x46c05e80390b32 0x9c0908113023e) (w 0x1c840f884688003 0x9d41bb841704a2 0x86521826704e6 0x1d2433c82b10d7d))) (q (q (w 0x1d4c3a5873f0dfa 0x9e00987570eaa 0x1aa4364803b0e91 0x1c343dc87b70f6a) (w 0x9c23480758ec6 0xeea010ca430042 0x4440104027896a 0x9aa010c10b021e)) (q (w 0x166c20d83d303e2 0x105c43382510e42 0x9dc139827506ee 0xf4c013409984ce) (w 0x1d5c3a987490d7e 0x9e00987510e8a 0x1d5a061c24b0f6d 0x142431b86b70126)))) (q (q (q (w 0x24e29388170186 0x684049809d0f69 0x209c2b586411486 0x9c40086530b66) (w 0x2760cd85248127 0x142425a841d102e 0x1b243d987eb0092 0x1c343dc87b70f6a)) (q (w 0x47423487ad0ec6 0x190432985b30126 0x9e01388010c4e 0x69414980130ed9) (w 0xa14521837700e2 0x45c2438a4b0502 0x841338099004e 0x9e28481f08043))) (q (q (w 0x1d543a486bf07a6 0x4c04c87450eae 0x61c0ff404984ce 0x33c03a409384ea) (w 0xec35440759486 0x25443b1870d0f6e 0x1bdc02186b68133 0x19042b585270132)) (q (w 0x116204cc801104e 0x1bcc368841b0066 0x1c643b887d70d66 0x44403980990f6a) (w 0x290c0d0807500ce 0xd4407883288067 0xcc08e810f01c2 0x33a019c5990092))))) (q (q (q (q (w 0xa1403983770026 0x45c08c810b0502 0x166401080930066 0x405e80390892) (w 0x1fc43ff83ae8043 0x12d41ec85310cb2 0x944390859b034a 0x9cc13a81b710ce)) (q (w 0x1424094403384ce 0x1d4c3a784b51472 0x1d443a287570eaa 0x8f402180ac8093) (w 0x83c0e985870b4a 0x149c0b18215143a 0x190400b881708e6 0x1f7c413856b1002))) (q (q (w 0x4c332860f091a 0x119c1e08970802f 0x1a4c34a86b50c3e 0x270c3cd406787b2) (w 0x5c0868067042a 0x199430788010ca6 0x1d600988270ad6 0x1acc37980430da1)) (q (w 0x16cc03a87970133 0x200441386530ad6 0xcc04580490026 0x24c263403384ce) (w 0x1aba024c27304ea 0x1dac3e687cb0076 0x190429380170e26 0x19aa00bc0131002)))) (q (q (q (w 0x1adc02a805d06a2 0xf6433686950d6a 0xf8c25f403b8026 0x14940ea823907ba) (w 0x1e6c33f86a50a62 0xec3ef87dd042a 0x15ac00b80d7091a 0x209c32086530c1e)) (q (w 0x4c2cc88010cca 0x1614379401780e6 0xee3cb86b313a2 0x1cc0098061002e) (w 0x99c2cc80330092 0x46c08f81130242 0xe405e80010042 0x157411d82fe8003))) (q (q (w 0x1cc437c872f0a12 0x5e13782710e76 0x3d4010c94513b5 0x22040f2823f0996) (w 0x5a024c2b30067 0x1424485801904a6 0x1cf4397869b0d7a 0x5e08080490e76)) (q (w 0x91408788810be5 0x154085801680ab 0x5c01985f2802f 0x402a8a430566) (w 0x9c35e40178072 0x1cec00c873d0e5e 0x3d44598068804f 0xe452180270067)))))) (q (q (q (q (q (w 0x9dc14b82670002 0xcc2f94027802e 0xe40138297021e 0x132a013c0170002) (w 0xeec35f40338846 0x15600987570e92 0x42418181cb01dd 0x18625484890466)) (q (w 0x194c3dc875f0f6d 0x70a034c8010606 0x71401c826900c2 0xe41348111059a) (w 0x194c027853080c3 0x1d22027c80112a2 0x1aa437486c905fa 0x70c0bb804f0f1a))) (q (q (w 0x21a027c4b300aa 0x1eac1a582c30872 0x2fc18e84450ff6 0x1bdc35b8757012e) (w 0x13c3dc879b0daa 0x844019805500c2 0x132c25981ad0516 0xe4134829704ce)) (q (w 0xa54013822b1486 0x28a2027c001002e 0x3d40278281050a 0xe40138269052e) (w 0x23ea027c001002e 0x55c03481c30952 0xcc2598267038a 0xba02ac4cb035a)))) (q (q (q (w 0x8cc05c402f8426 0xf3c0e28157005e 0x6b4145821b00aa 0x45c016822b0996) (w 0x9a4027811d021e 0x5c14a8297004e 0x6200bc0010072 0xe4089802d0092)) (q (w 0x2892013c001002e 0x10e415782b7117a 0x16427b85f7093a 0x36c298402f81ea) (w 0x200441386530ad6 0x142404185c68093 0x254c29a8531080e 0x62425486010092))) (q (q (w 0x12cc01c802d0032 0x7140ab802f0386 0x8ac26581ad0066 0xac0138267052a) (w 0x484016801903ca 0x5c08d811f0226 0x1bba000c0390002 0x1d3c35786cd0086)) (q (w 0x2643a940178f26 0xd8c2e040278f2e 0x1d2441586788057 0x19c43b0866c805b) (w 0x4844e4402f8cfe 0x57401f81268093 0x1a2449687b0807f 0x45c08c811b0d5e))))) (q (q (q (q (w 0x4d41ae802a809f 0x12608980488057 0x15609e82430119 0x1214250803f0945) (w 0x143432087e9119e 0xf641be85291066 0x91446d869b03ee 0x177425980d9046e)) (q (w 0xd3c233813b032e 0x32c39b838b13d2 0x1cc413c886b0492 0xfe39c848d0e76) (w 0x1cac461858d0e5d 0x3a4036872880b3 0x25c0c5808100b2 0x3c34d84ad04c2))) (q (q (w 0x44408e81ed066e 0x1cbc1f486770232 0x64395859904f2 0x6bc39c8735091a) (w 0x264a02cc1c902e6 0x1cb4203838f0182 0x146404b80c90a7e 0x1af4007869b0052)) (q (w 0x44c08f8121092e 0xa6c15e80590236 0x1cec01f8173035e 0xe439580190e6a) (w 0xfe000827910d6 0xfec19681130869 0x14f425582c70a26 0x8fc14784c901fa)))) (q (q (q (w 0x116c02b81710196 0xacc43585990282 0x401f805984f2 0x90c01089e8807f) (w 0x21ac010c9e314a6 0x41c11a406184f2 0xd3c02b817105ca 0x18414c81d903ba)) (q (w 0x1e9a030c27910d6 0x1e5c3e78785132a 0x1f22034c0110faa 0x13bc4878069009e) (w 0x21407e85410966 0x7240548a430246 0x9e4185850703c6 0xf4c0ed404f80f6))) (q (q (w 0x21dc2e685c3002a 0x6c402780a3106e 0x6140f181c900c2 0xb9411a807b1176) (w 0x15c1a781710532 0x21ac01f81dd03b2 0x150200ac00104f2 0x11421283190b2a)) (q (w 0xaa400a811b018e 0xb94289823500f6 0xd3c185805702e2 0x21ac14c81d903ba) (w 0x401f806104f2 0x413c886b0042 0x77409f4015807e 0x5413c81730062))))))) (q (q (q (q (q (q (w 0x56000803f0b32 0xacc0f2888914b1 0x9e4435803f002a 0x1fac4d040158002) (w 0x1ed43db87b10f66 0x5401c82688043 0x1c40e489468063 0x157201cc0130142)) (q (w 0x19e40e981d50572 0x1bf43a7869d0e92 0x94c05087530e96 0x55c522403f8026) (w 0x23f40e780f90212 0x202420388510abe 0x2802022c92f022a 0x205c0a485070bb6))) (q (q (w 0x1143da87b10042 0x290c01f86650c1e 0x6c40898111021e 0x42c0188a470202) (w 0xb52027c0150002 0xc4431184e51196 0x13c0858115077a 0x444087803f1486)) (q (w 0xc40d881010226 0x13141c1404f802a 0xdda030c1c9052e 0x18414d82831166) (w 0x118440b86270a0e 0x13c3a487b50f62 0xfc5218001148e 0x4040898111021e)))) (q (q (q (w 0x13e00a80310362 0x8dc02281030f69 0x44401f8a430216 0x404089804f048a) (w 0xfe00a80310362 0xebc1bb8a0d0d0d 0x5cc0d2859b13b6 0x8dc0188001007e)) (q (w 0x44c1218245047e 0xfe02782990222 0x48c01c828905d9 0x1d241f08237148e) (w 0xc4c0c940458026 0x55c11488fb148e 0x46401e81c50386 0x16343a1804503c6))) (q (q (w 0x1d3c3a98745074a 0xf600980dd0e92 0x28401c81c9064d 0xf4122811d148e) (w 0xe5c2128746807b 0x190425985e10a82 0x280428385230022 0x1c4141829b0392)) (q (w 0x12343aa8a471166 0x6c068404f8ea6 0x2dc1e584850112 0x17843f48939016a) (w 0x193432081970aea 0x8fc1218529001a 0x13433c804f046e 0x48435f869d074a))))) (q (q (q (q (w 0x123401e811b023e 0x1bf43a7875108ce 0x1d143aa87530e96 0x5400080130e9a) (w 0x3601f80310362 0x69440487690525 0x6e4f2886706ee 0x20ac1a5802f0abd)) (q (w 0xbe413883b1012 0x142c015c4b90055 0x205c1c1823b09d6 0x1aa408186830fd6) (w 0x1eb43b1870d0f66 0x18b401787b70f62 0x157a01eca430cce 0x1acc40480970baa))) (q (q (w 0x13e3cb87b50de6 0xa2414d81c9007a 0x290c00d82070246 0x340008a471166) (w 0xf600a8031007e 0xf414181e30535 0x3401f8a430036 0xc40008a471166)) (q (w 0x169c20c403d802a 0x12140af823d06be 0x202422c850d0fba 0x11cc3ff848d0e66) (w 0x166c1d7837708ce 0x20ec20b83a1036e 0x199430787f1104e 0x101c38f859080d3)))) (q (q (q (w 0x116408a834b0abe 0x1b6413883b1012 0x13ac285815f0055 0x1fac40b87330706) (w 0x1eb43d886670c5a 0x1a0c3da870d0ec6 0x1b43db87b30042 0x81c141829b0392)) (q (w 0x22cc332860f00d2 0x860188001148e 0xae43383d306ed 0x1e5c1e9849b0f25) (w 0xf04241406987a6 0x1ba43f584670c3e 0x1edc3d887b30d92 0x1a43a4878d0f6a))) (q (q (w 0xac141829b0392 0x2ac08e81170042 0x209c2b5803f007a 0x199c31686650c1e) (w 0x452388b3001a 0xc2a010c0150062 0x692015c507052e 0x279420b80710086)) (q (w 0x1ffa01ec28309da 0xa6c33287f10056 0x9c52388b3007a 0x15ac08f811b002e) (w 0x25414e402b904e 0x187c4e683dd12e2 0x1b1433f86a508ce 0xb8403387990dca)))))) (q (q (q (q (q (w 0xc94015804d021a 0x7241c184eb08ea 0x5c246803d0536 0x46c08f8121004e) (w 0x452388b30042 0x209c2b5803f0062 0x199c31686650c1e 0x5a010c015001a)) (q (w 0x1a22015c0270e66 0x20ec08187331056 0x1672021ca43104e 0x23bc286880906b6) (w 0x1ed4346848f0922 0x133c02187c90faa 0x290c33287f105e6 0x6c0cb802b0232))) (q (q (w 0x10e413856b1486 0x24402985bd05a1 0xf8c4b8805d012a 0x19fc35284670c3e) (w 0x19c3cc86e50d8a 0x13408687dd0fbe 0x9c00b802b091a 0x90c021811b0242)) (q (w 0x8411b823f048a 0x209c332856b0c1e 0x3601f8015001a 0xa6c141803500e1) (w 0x86009804503c6 0xa0c52188b30035 0x8409181e30536 0xc401f800d02e6)))) (q (q (q (w 0x18200dc001002a 0xbc3d888170a0e 0x13c333862d1486 0x464144829b1486) (w 0x340b980210036 0x400a8031007e 0x166c22183ae8037 0x8dc11f824300e2)) (q (w 0x5cc00a8a430036 0x14a200dc001001a 0xb8c3f8850d0e3a 0xb424683650bfa) (w 0x19e406e815b03a6 0x1d2c37e874f0e92 0xe405087550ea6 0x257c2af40218026))) (q (q (w 0x28a2016c809022a 0x184017c29b0506 0x1ebc3d888170a0e 0x45c1228031005a) (w 0x2ac01086670c5a 0x474000800d02e6 0x1ed201ac0150036 0x8408b8035005a)) (q (w 0x5cc00d80ab023a 0xb60008015001a 0x19fc1b2816506ad 0xf4c3ad878f0f26) (w 0x199c31683db07be 0x6d41ae84ea806b 0x26c2ab88a710d2 0x7600e80530782))))) (q (q (q (q (w 0x1fac1eb83d10c3e 0x1c3436486e90d06 0x1e343d887ad0ec6 0x209c2b580350e92) (w 0x199c31686650c1e 0x1e5c1e987b4806b 0x45c010802d006a 0x14ac00d80ab023a)) (q (w 0x5cc24f803f002a 0x14fa00dc00d0002 0x178420386411366 0x861cb80c10a3e) (w 0x141c2a084b30021 0x1d1c4868425005b 0x1a740e482970042 0x8608d86bf023e))) (q (q (w 0x8452f874d005d 0x1d543a9874f074a 0x4c007874d0e8a 0xf2010c11f02e6) (w 0x141c030829b1166 0xac00b87ff046e 0x199c2b587f10c5a 0x46c0b988270cca)) (q (w 0x47c08d803b023e 0xfc01880150042 0x5e00d8001001a 0x183c316801d1299) (w 0x19b43328667017e 0x1a5c34f86930d2a 0x35c1ec848d0d56 0x7600983d707a2)))) (q (q (q (w 0x18401e8a5310cd 0x2c429285071166 0x25342b587f10c5a 0x118c41386650cce) (w 0x7424686e50d4a 0x334026801301ae 0x46c08f8121002e 0x400681730036)) (q (w 0x3601f8031002a 0x79444480f513c1 0x6000800d0062 0x98c1308203025d) (w 0x4e18888fa801b 0x3200ac36900a1 0x113c3ca400d8b6a 0xb429f40178de2))) (q (q (w 0x238c49383828037 0x48420083350052 0x1bdc46784d70c4e 0xb9c17d8715094e) (w 0x114444d80090046 0x1bd43778467112e 0x39a00ec9c10de6 0x1b740bc801d0236)) (q (w 0x166420a8017112e 0x113c34a83d90006 0x27042288023023e 0x16ac07383a8803b) (w 0x18fc0f584d70236 0x8c32b836f0a6e 0x86228889b0012 0x225c010801d0a1d))))))))) (q (q (q (q (q (q (q (w 0x11440118599082a 0x243200ec9c10006 0x39c1a8871701f6 0x188c4d48657109a) (w 0x740ab81cf0622 0x2400180230b32 0xe4e084511136 0x18d200ec06b0045)) (q (w 0x148c010c3b9077e 0x18dc25a81b30c92 0x1bd4455801d109e 0x123444b80170a86) (w 0xa622786f30dde 0xa008c0210021 0xa014c9c10052 0x7ea015c9c1003a))) (q (q (w 0xe8c03c81610b7e 0x1404025829f0412 0x192431d865b0a4a 0x213c10a84b50366) (w 0x1e5c233848d0056 0x150c01487990f26 0x5c001824907da 0x191a014c9c1112e)) (q (w 0xa41b780590a6e 0x114426080031136 0x24aa014c0231382 0x96413d88e3056e) (w 0x135c2a0853b11a2 0x22ac008402b9136 0x1bd405684b5091a 0x4622786f30dde)))) (q (q (q (w 0x1e5c233848d0b71 0x213c00887990f26 0x242a1844d0056 0x5dc01184c1002e) (w 0x55c0e281c9038e 0x270422880290006 0x1c13d81328023 0xdbc29b81e10c8e)) (q (w 0x71c0e2817d0022 0x8c260802902ae 0x2704228889b0012 0x96448640118006) (w 0x166418884b10ede 0xd9c42685970e2e 0xc4432b834506d6 0x226c22880030022))) (q (q (w 0x271c00480231382 0x1bd438a86f28007 0x113c2db40098dde 0x113c3774011906e) (w 0x113c37940298f26 0xf64004402b8f2e 0x237c14f40098dca 0x24227879908ce)) (q (w 0x10940c0884f096a 0x101420082fb080e 0x8c03d807f013e 0x440158029107a) (w 0x25fa004c0170006 0x203432083c30cc2 0x22ac31b80210ffe 0xb6227848d0dea))))) (q (q (q (q (w 0x1fc426d875d0a45 0x129c00d861d050e 0x1a5419a817907b2 0x150c22788ab0dba) (w 0x47c0908441091a 0x8c22884c1003a 0x225c00b802b107a 0x135c04182fb09ae)) (q (w 0x6e0018011107a 0x6cc01086490ffd 0x113c37a88ab015a 0x253c14d401d891a) (w 0x12c11b81f7046a 0x99c324863b0a4a 0x85423380af0366 0x213c25a801d0f32))) (q (q (w 0x5c2a188970036 0xac0018009091a 0x76446640098052 0xbd200dc4db148e) (w 0x15044688513050e 0x226c26b801b0a76 0x20f401184510982 0x2600480030022)) (q (w 0x1fc431386530139 0x24fc1ee861d119e 0x12d424685430e2a 0xb0c01b401b88ce) (w 0x160c14f83410ca6 0x119c0118083080e 0xbec00d84e6803b 0x1e3c3cc8215003a)))) (q (q (q (w 0x213c01687050eb6 0x226c45080170012 0xa441e802308a2 0x2600180110056) (w 0xc441a884d70105 0x166400180110012 0xe72004c451107a 0x8c20284030842)) (q (w 0x20f40058313059e 0x2622880030012 0x4615282a70681 0x2601181130011) (w 0x5e15d832f05a9 0x10942d589c5068d 0x24011836f0006 0x11e4178401b907a))) (q (q (w 0xdbc38f889b0612 0xb0200ec83d0046 0x742d584211336 0x8c1b7871f1142) (w 0xc009889b107a 0xe41e80090036 0x2631f847b1305 0x13c2001c9c10005)) (q (w 0x1142009c47b08fa 0xe00180230226 0x6e310856d0345 0x1f5a00ec4c9062d) (w 0x93a010c5510a96 0x17d42b6843302f2 0xa62a887848047 0x1e9a015c5510f9d)))))) (q (q (q (q (q (w 0x154c3be402d8aa2 0xc62a886f2805f 0x9a40bc85530f65 0x1f2201ac0030492) (w 0x1c14640378aa2 0x9e436088da800f 0xee00189348073 0xfda01ec003078d)) (q (w 0xc1e4403f8006 0x6600180188087 0x54a022c00304d1 0xc00f404b8006) (w 0x1360018394803f 0x2013c003004d 0xc08240018006 0xd1419789988007))) (q (q (w 0xa027c36f09ea 0xf2001c545012e 0x31402540518c0e 0x14e02d80188097) (w 0x12ba02cc1470aed 0x54023406184fe 0xe3c01d4015868a 0x11e02f80188077)) (q (w 0x11b201ec4fd0079 0xf202fc4d30992 0x119c16586350a42 0x1d541e68746807b) (w 0xf6404b804280cf 0x239c26e80168087 0x98435d825e802f 0x1ae08d88b680d3)))) (q (q (q (w 0x97c1108a4700ad 0x1da036c1510f82 0x1b40be81bd128e 0x166a036c1510f82) (w 0x544036827b04fa 0x544139859a80db 0x1dcc00640719242 0x1732006c07102ae)) (q (w 0x97a039c0d301aa 0x1d6038817d045e 0x1f5203cc04104bd 0x10443cb80210076) (w 0x1e42e680e30f4e 0x5443e0807500ae 0x2ec038806d0fae 0x55c00680730da2))) (q (q (w 0xee16f88d8801b 0x34036c5450001 0x166a038c1c7001b 0x85c0e081690352) (w 0x90c13a859a80e7 0x8944f14075842e 0x80c4ec80010042 0x1e63b987c103fa)) (q (w 0x1e400680750469 0x904123859a80eb 0x13410c838a80ff 0x1d403f86b307b2) (w 0x1e5c038818702fa 0x1b403c8235046e 0x90c2cd400d801a 0x1cc12f404d847e))))) (q (q (q (q (w 0x89c111804d02fa 0x22cc003404d801a 0x5f43e0877304e6 0x1f8417b400780e2) (w 0x17428984250f0a 0x1ac3468a010072 0x40f188b70042 0x1ec2e68025055a)) (q (w 0x5f43e0823104c2 0x1dcc0c280b30de6 0x1c40038187001a 0xec2e6400d838a) (w 0x614003800d02ae 0x1372003c071009a 0x22da006c1ad0a72 0x960008a370b92))) (q (q (w 0xe609d84d50995 0x1ec201dc3751311 0x62c030404d915a 0x1ae2a9801e80c3) (w 0x90c11f8377035e 0x1ba4447801e80e3 0x244c035804480e7 0x116022894703e6)) (q (w 0x1ae01a85530e91 0x22da008c0110eb1 0x1e600080758242 0xc2029c8b300a5) (w 0x154434680530226 0x1e4000806d116e 0x15442a3801880a7 0x2064260859080f3)))) (q (q (q (w 0x10c0168387084a 0x25c2c08855072e 0xa0c0898031004e 0x47c35987970b36) (w 0x62021c021116e 0x15fc0e089291466 0x44c14d80270452 0x150440584b3034e)) (q (w 0x2182013c2870ea6 0xb41a380c50586 0x101c2168425109a 0x5cc0158467004e) (w 0x47c35983d90086 0x1dcc3cb87d50da2 0xdc2a887c10ea6 0xa445b80210236))) (q (q (w 0x86029800100da 0xa013c54b0e41 0x110433c866d05f2 0x18c220400380b6) (w 0x47c08d800300b6 0x2444683710622 0xb0c16b8113093a 0x28dc1b78345068e)) (q (w 0x46c188843a8007 0x16ac15a82b71336 0xd1400189c51132 0x451b836f068e) (w 0xe010806d0032 0x46c004ca370001 0xe010800300aa 0x400c85531221))))))) (q (q (q (q (q (q (w 0x6408580730232 0xae2a980008053 0xb617e86130d51 0x140aa80a70255) (w 0x23f409b4005827a 0x314084879d014a 0x18842b681a30176 0x1d9447d82fb094e)) (q (w 0x1e34016888f000a 0x41598267009a 0x1ecc01087b70e92 0xb616d8108800b) (w 0xc4c25389a703ad 0x41c00a8a4305f6 0x1bc09c802d011e 0x250a00ac765129e))) (q (q (w 0xa0c29b80a70266 0x1edc0268014805b 0x223c087802d0f66 0x251c0f9868300b6) (w 0x1d94364800506ee 0x64038818f0056 0x1e94035806d0052 0x172401080030002)) (q (w 0xd1a002c0210006 0x90c1b7807d105e 0xecc29f40158532 0x5d41a34029852e) (w 0x13c1d4816b01ce 0x13d426982c1093a 0x10c42d5802900fa 0xdbc009811f0236)))) (q (q (q (w 0x4e08987a5002a 0x10dc1c88023007d 0xe9403387448047 0x7dc1a282fb0046) (w 0xdbc00c80a9046a 0x8c005831a8047 0xbac16b84f7129e 0x16bc20383470586)) (q (w 0x44c00982ef0b56 0x4408f80150242 0x1e94002836f0236 0xe010806d0006) (w 0xc03680490031 0x2e2a58000800b 0x143be802f003d 0xe03680190006))) (q (q (w 0x2c3c48a4713c1 0x8400181e501ea 0x276c4fe8788800b 0x1411f82430016) (w 0x8400181e501ea 0x1f450a88a4800b 0x8fc12189db06de 0x28da009c1e501ea)) (q (w 0x44ed80130072 0x79407a823f0486 0x7e52389dc8027 0x79400980f50012) (w 0x4f451440239166 0x2982014c1e501ea 0x127415b88bd05d6 0xcc1b7807d01ea))))) (q (q (q (q (w 0x13d40d68029003e 0x8c1b7811b0022 0x3d400280131102 0xe010800303ca) (w 0x2002c8b70001 0x1e00180070aa2 0xc2008c27903cd 0x1d4036811300f2)) (q (w 0x1e0028001000e 0x3f41da83fb0869 0xc3451684c90956 0x8fc4408195051e) (w 0x236c13080770082 0xacc435859900ae 0xbc00482790b92 0x7e00080070006))) (q (q (w 0x15c0b8808101d1 0xacc435805900c2 0x9e40cf828f0992 0x9cc013402188e2) (w 0x48400585588047 0xa60898001111a 0x7c089811b0042 0x1c03680190006)) (q (w 0x126400b804e8043 0x2c3c4807d0dc2 0x47c000802703de 0x1c00f81130236) (w 0x21ac02b8068802f 0x32c00b82790566 0x1c00184710042 0x8c09f80168043)))) (q (q (q (w 0x79444089e304e6 0x1c00184710042 0x443c440178002 0xc009800b04aa) (w 0xe121823f000e 0x1c2e4801504a9 0x5c121823f003e 0x5c00180190052)) (q (w 0xf12001c06d003e 0x147402840078852 0x1ecc026803d0a36 0x1edc3c687b10596) (w 0x21fc471400b8aa6 0xacc1bb401191fe 0xc1c3800a8027 0x2e0008a370022))) (q (q (w 0xd4062801b0439 0xddc3a486c91166 0x99c14182790512 0xc3a008c7b30006) (w 0x1e3442a810f1486 0x220430e8069008a 0x12cc11f87f90942 0x44159854106ee)) (q (w 0x7402687b30602 0x16641e285c90f6e 0x400183390f3a 0xc62008c7b10012) (w 0x132402f84d3075a 0xc19c85410a7e 0x1c005846c802b 0x1e45b80030672)))))) (q (q (q (q (w 0xddc00388b30f49 0x541418279050e 0x2400088b70aa6 0x22dc2a98010800f) (w 0x251a003c0070002 0xe4514400b8bc6 0x24008c1e5128e 0x5e13c8140802b)) (q (w 0x64001800b0011 0x15142a987af002a 0x4a005c0050002 0x154c0048279002e) (w 0x4e00580050002 0x154c005802506ed 0xc04025400b8002 0xec27c40178f3a))) (q (q (w 0x5c21388390932 0x99c144800d0d92 0x1ecc00582b303de 0x4c3d2874900d6) (w 0x1ebc3b280150032 0x400485450aa6 0xce40038407000a 0x152c30040058006)) (q (w 0x1a32003c1130242 0x4402340098aa2 0x4446800f0dda 0x44c22986090006) (w 0xc4000400b800a 0x2e00281130016 0x140018339000d 0x4400440078002)))) (w 0x17433b86870002 0x484005800700ca 0x50006 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h7 h55 h59 h60 h61 h80 h91 h95 h96 h123 h124 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u123 (R u91 Z3057 91) 123) 127)
  have u115 := (R u127 (R u123 (R u91 Z3062 91) 123) 127)
  have u107 := (R u127 (R u123 (R u91 Z3063 91) 123) 127)
  have good : Claims4 f s1302394 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1267,(R (R Z2325 u111 111) u125 125),Z3762⟩,⟨(R u65 Z449 65),(R u96 Z1538 96),Z2597,Z3908⟩,⟨Z724,Z1866,(R (R Z2933 u59 59) u61 61),Z3992⟩,⟨Z1057,Z2061,Z3463,(R Z4108 u115 115)⟩⟩,⟨⟨(R u1 Z104 1),(R u91 Z1369 91),Z2356,Z3809⟩,⟨(R u91 Z544 91),(R u34 (R u1 Z1668 1) 34),(R (R Z2721 u55 55) u61 61),Z3927⟩,⟨(R u96 (R u80 Z823 80) 96),(R u34 Z1911 34),(R u60 Z3088 60),Z4016⟩,⟨(R u18 Z1095 18),(R u34 Z2119 34),Z3560,Z4126⟩⟩,⟨⟨(R u65 Z237 65),(R u91 Z1423 91),(R u63 Z2388 63),Z3858⟩,⟨Z622,(R u98 (R Z1745 u66 66) 98),Z2768,Z3948⟩,⟨(R u82 Z910 82),(R (R Z2005 u111 111) u119 119),(R (R Z3227 u125 125) u128 128),Z4052⟩,⟨(R (R Z1177 u95 95) u119 119),Z2179,Z3637,Z4146⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z1496 u95 95) u125 125),(R u80 Z2476 80),Z3881⟩,⟨Z660,(R u34 Z1810 34),Z2859,Z3968⟩,⟨(R u18 Z973 18),Z2029,Z3327,Z4084⟩,⟨Z1215,(R u60 Z2242 60),Z3716,Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u18 Z1290 18),Z2330,Z3774⟩,⟨Z471,(R u96 Z1542 96),(R (R Z2620 u55 55) u59 59),(R Z3912 u115 115)⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),Z1877,(R u60 Z2966 60),Z3997⟩,⟨Z1065,Z2067,Z3489,Z4113⟩⟩,⟨⟨(R Z139 u71 71),(R u123 (R u91 Z1376 91) 123),Z2363,Z3827⟩,⟨(R Z560 u107 107),(R u98 (R u65 Z1694 65) 98),Z2736,Z3931⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1924 34),(R u60 (R Z3096 u59 59) 60),Z4022⟩,⟨(R u82 Z1113 82),(R u98 Z2145 98),Z3589,(R Z4130 u121 121)⟩⟩,⟨⟨Z249,Z1447,(R u63 Z2396 63),Z3862⟩,⟨Z643,Z1754,Z2781,Z3952⟩,⟨Z917,(R (R (R Z2010 u71 71) u111 111) u119 119),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4056⟩,⟨Z1182,(R Z2193 u59 59),Z3644,(R Z4154 u115 115)⟩⟩,⟨⟨(R u7 Z356 7),Z1508,Z2511,Z3885⟩,⟨Z666,(R u98 Z1827 98),(R Z2883 u55 55),Z3972⟩,⟨(R u82 Z998 82),Z2040,Z3335,Z4090⟩,⟨(R u96 Z1223 96),(R (R Z2273 u107 107) u124 124),Z3722,(R u96 Z1223 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1316 82),Z2339,Z3789⟩,⟨Z513,(R u63 Z1573 63),(R u60 Z2656 60),Z3917⟩,⟨(R u96 (R u80 Z811 80) 96),Z1892,(R u60 Z2978 60),Z4002⟩,⟨Z1072,Z2077,Z3496,(R Z4117 u107 107)⟩⟩,⟨⟨Z194,(R u123 (R u91 Z1383 91) 123),Z2369,Z3831⟩,⟨Z575,(R u98 Z1731 98),(R (R Z2752 u119 119) u125 125),Z3935⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1942 98),(R Z3199 u61 61),Z4026⟩,⟨Z1129,(R u98 Z2154 98),Z3595,(R Z4135 u115 115)⟩⟩,⟨⟨(R Z299 u66 66),(R Z1472 u61 61),(R u63 Z2402 63),Z3868⟩,⟨Z648,Z1768,Z2788,Z3957⟩,⟨(R u91 Z948 91),Z2016,(R u63 (R u60 Z3269 60) 63),Z4060⟩,⟨Z1192,(R u60 Z2226 60),Z3670,(R Z4159 u121 121)⟩⟩,⟨⟨(R u1 Z417 1),Z1520,(R u34 (R u18 Z2551 18) 34),Z3897⟩,⟨(R Z692 u16 16),(R u98 Z1837 98),(R (R Z2906 u119 119) u128 128),Z3976⟩,⟨(R u82 Z1009 82),Z2047,Z3375,Z4095⟩,⟨Z1227,Z2283,Z3738,Z1227⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u82 Z1329 82),Z2344,Z3801⟩,⟨Z521,(R u96 (R u80 Z1649 80) 96),Z2692,Z3921⟩,⟨(R u96 (R u80 Z817 80) 96),Z1901,(R (R Z3015 u121 121) u124 124),Z4009⟩,⟨(R u18 Z1083 18),Z2089,Z3538,(R (R Z4121 u107 107) u121 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u60 Z1410 60),Z2379,Z3837⟩,⟨Z615,(R u98 Z1737 98),Z2757,Z3940⟩,⟨(R u82 Z903 82),Z1958,Z3223,Z4030⟩,⟨(R u7 Z1146 7),Z2171,Z3620,Z4140⟩⟩,⟨⟨(R u7 Z307 7),Z1481,(R Z2458 u16 16),Z3876⟩,⟨Z656,(R (R Z1796 u107 107) u115 115),Z2799,Z3962⟩,⟨(R Z966 u115 115),Z2025,Z3318,Z4080⟩,⟨(R u96 Z1210 96),(R u60 Z2233 60),Z3686,(R Z4166 u121 121)⟩⟩,⟨⟨(R u1 Z426 1),(R u96 Z1530 96),(R u98 (R u82 Z2577 82) 98),Z3902⟩,⟨(R Z697 u16 16),Z1850,(R Z2911 u128 128),Z3981⟩,⟨Z1038,Z2056,Z3451,(R Z4103 u107 107)⟩,⟨Z1242,(R Z2302 u61 61),Z3758,Z1242⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u91 Z1273 91),(R (R Z2326 u111 111) u125 125),Z3763⟩,⟨(R u65 Z450 65),(R u96 Z1539 96),(R (R Z2615 u55 55) u59 59),Z3909⟩,⟨(R u7 Z735 7),Z1867,(R (R Z2934 u59 59) u61 61),Z3994⟩,⟨Z1058,Z2062,Z3465,Z4109⟩⟩,⟨⟨(R u65 Z128 65),(R u91 Z1370 91),Z2357,Z3813⟩,⟨(R u91 Z546 91),(R u34 (R u1 Z1669 1) 34),(R (R Z2722 u55 55) u61 61),Z3928⟩,⟨(R u80 Z825 80),(R u34 Z1916 34),(R u60 (R Z3092 u59 59) 60),Z4018⟩,⟨(R u82 Z1103 82),(R u34 Z2122 34),Z3561,(R Z4127 u115 115)⟩⟩,⟨⟨(R u65 Z238 65),(R u96 (R u91 Z1425 91) 96),(R u63 Z2390 63),Z3859⟩,⟨Z624,Z1746,Z2776,Z3949⟩,⟨(R u82 Z912 82),(R (R Z2007 u71 71) u119 119),(R u63 Z3235 63),Z4053⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),Z2181,Z3639,(R Z4148 u121 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z1497 u95 95) u125 125),(R u80 Z2479 80),Z3882⟩,⟨Z663,(R u34 Z1811 34),Z2871,Z3969⟩,⟨(R u18 Z981 18),Z2030,Z3328,Z4085⟩,⟨(R u96 Z1216 96),(R u60 Z2243 60),Z3718,(R u96 Z1216 96)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z1297 18),Z2331,Z3784⟩,⟨(R Z506 u66 66),Z1551,Z2647,Z3913⟩,⟨(R u96 (R u80 Z806 80) 96),Z1880,(R u60 Z2968 60),Z3998⟩,⟨Z1069,Z2070,Z3491,(R Z4114 u107 107)⟩⟩,⟨⟨Z158,(R u123 (R u91 Z1377 91) 123),Z2365,Z3828⟩,⟨Z565,(R u98 (R u65 Z1695 65) 98),(R (R Z2747 u119 119) u125 125),Z3932⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1932 98),Z3177,(R Z4023 u107 107)⟩,⟨(R u82 Z1115 82),(R u98 Z2148 98),Z3591,Z4132⟩⟩,⟨⟨Z261,Z1458,(R u63 Z2398 63),Z3863⟩,⟨Z645,Z1763,Z2782,Z3954⟩,⟨Z924,Z2011,(R u63 (R u60 Z3265 60) 63),Z4057⟩,⟨Z1185,(R Z2195 u59 59),Z3651,(R (R Z4155 u115 115) u121 121)⟩⟩,⟨⟨(R Z379 u16 16),Z1509,Z2513,Z3886⟩,⟨Z669,(R u98 Z1828 98),(R Z2884 u55 55),Z3973⟩,⟨(R u82 Z1000 82),Z2042,Z3337,(R Z4091 u115 115)⟩,⟨Z1224,(R (R Z2274 u107 107) u124 124),Z3733,Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u82 Z1319 82),Z2341,Z3791⟩,⟨Z516,(R (R Z1574 u27 27) u32 32),(R u60 Z2664 60),Z3918⟩,⟨(R u96 (R u80 Z813 80) 96),Z1893,Z3010,(R Z4005 u115 115)⟩,⟨Z1074,Z2080,Z3500,(R (R Z4118 u107 107) u115 115)⟩⟩,⟨⟨(R u1 Z200 1),(R u123 (R u91 Z1387 91) 123),Z2371,Z3832⟩,⟨Z579,(R u98 Z1732 98),Z2753,Z3936⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1943 98),(R Z3200 u61 61),Z4027⟩,⟨Z1130,(R u98 Z2157 98),Z3596,Z4136⟩⟩,⟨⟨(R u7 Z302 7),(R Z1473 u61 61),Z2435,Z3873⟩,⟨Z650,Z1769,Z2793,(R Z3958 u121 121)⟩,⟨Z949,Z2019,(R u63 (R u60 Z3270 60) 63),Z4061⟩,⟨Z1198,(R u60 Z2229 60),Z3680,Z4161⟩⟩,⟨⟨(R u1 Z420 1),(R u96 Z1527 96),(R u34 (R u18 Z2557 18) 34),Z3898⟩,⟨(R Z693 u16 16),(R u98 Z1838 98),(R (R Z2907 u119 119) u128 128),Z3977⟩,⟨(R u82 Z1012 82),Z2051,Z3399,Z4096⟩,⟨(R u96 Z1228 96),(R Z2297 u61 61),Z3739,(R u96 Z1228 96)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u82 Z1331 82),Z2345,Z3803⟩,⟨Z525,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R Z2695 u115 115) u124 124),Z3922⟩,⟨(R u96 (R u80 Z819 80) 96),Z1903,(R u60 Z3082 60),Z4010⟩,⟨(R u18 Z1087 18),Z2097,Z3546,(R Z4123 u107 107)⟩⟩,⟨⟨(R u1 Z211 1),(R u60 Z1414 60),Z2380,Z3839⟩,⟨Z618,(R u98 Z1739 98),Z2761,Z3942⟩,⟨(R u82 Z906 82),(R u7 Z1971 7),(R (R Z3224 u125 125) u128 128),(R Z4031 u121 121)⟩,⟨(R Z1151 u55 55),Z2172,Z3632,(R Z4142 u115 115)⟩⟩,⟨⟨(R u7 Z308 7),Z1490,(R Z2459 u16 16),Z3877⟩,⟨Z657,(R (R Z1798 u107 107) u115 115),Z2802,Z3963⟩,⟨Z970,Z2026,Z3321,(R Z4081 u107 107)⟩,⟨Z1212,(R u60 Z2235 60),Z3697,Z1212⟩⟩,⟨⟨(R u65 Z443 65),Z1533,(R u98 (R u82 Z2583 82) 98),Z3905⟩,⟨(R u80 Z700 80),Z1852,Z2920,Z3982⟩,⟨Z1044,Z2057,Z3458,Z4104⟩,⟨(R Z1256 u27 27),Z2311,Z3759,(R Z1256 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1286 u121 121),(R (R Z2328 u111 111) u125 125),Z3764⟩,⟨(R u65 Z452 65),(R u96 Z1540 96),(R (R Z2616 u55 55) u59 59),Z3910⟩,⟨(R Z747 u16 16),Z1872,(R (R Z2938 u59 59) u61 61),(R Z3995 u107 107)⟩,⟨Z1063,Z2063,Z3467,Z4110⟩⟩,⟨⟨(R u65 Z129 65),(R u123 (R u91 Z1371 91) 123),Z2358,Z3823⟩,⟨(R u91 Z550 91),(R u98 (R u65 Z1689 65) 98),(R (R Z2724 u55 55) u61 61),(R Z3929 u107 107)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1917 34),(R u60 (R Z3093 u59 59) 60),Z4020⟩,⟨(R u82 Z1107 82),(R u34 Z2128 34),Z3582,Z4128⟩⟩,⟨⟨(R u65 Z239 65),(R u96 (R u91 Z1426 91) 96),(R u63 Z2392 63),Z3860⟩,⟨Z628,Z1751,Z2778,(R Z3950 u107 107)⟩,⟨(R u82 Z914 82),(R (R (R Z2008 u71 71) u111 111) u119 119),(R u63 Z3236 63),(R Z4054 u107 107)⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),Z2185,Z3641,Z4152⟩⟩,⟨⟨(R u7 Z320 7),(R (R Z1499 u95 95) u125 125),(R (R Z2482 u111 111) u128 128),Z3883⟩,⟨Z664,Z1824,(R Z2880 u55 55),(R Z3970 u107 107)⟩,⟨(R u18 Z985 18),Z2031,Z3331,Z4086⟩,⟨(R u96 Z1217 96),Z2262,Z3719,(R u96 Z1217 96)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u18 Z1299 18),Z2332,Z3786⟩,⟨(R Z507 u66 66),(R u63 Z1568 63),(R u60 Z2652 60),Z3914⟩,⟨(R u80 Z808 80),Z1881,(R u60 Z2969 60),Z3999⟩,⟨Z1070,Z2074,Z3493,(R Z4115 u107 107)⟩⟩,⟨⟨(R Z188 u66 66),(R u91 Z1381 91),Z2367,Z3829⟩,⟨Z568,(R u34 (R Z1729 u2 2) 34),(R (R Z2748 u119 119) u125 125),Z3933⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1936 98),Z3194,Z4024⟩,⟨(R u82 Z1120 82),(R u98 Z2151 98),Z3593,Z4133⟩⟩,⟨⟨Z262,(R Z1470 u61 61),(R u63 Z2399 63),Z3864⟩,⟨Z646,Z1764,Z2783,(R Z3955 u115 115)⟩,⟨Z936,Z2013,(R u63 Z3266 63),Z4058⟩,⟨Z1186,(R Z2196 u59 59),Z3654,(R Z4157 u115 115)⟩⟩,⟨⟨(R u80 Z399 80),Z1510,(R (R Z2538 u115 115) u121 121),Z3895⟩,⟨Z671,(R u98 Z1829 98),Z2897,Z3974⟩,⟨(R u82 Z1007 82),Z2043,Z3339,(R Z4092 u115 115)⟩,⟨(R u96 Z1225 96),Z2276,Z3735,(R u96 Z1225 96)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u82 Z1323 82),Z2342,Z3792⟩,⟨Z517,(R u96 (R u80 Z1644 80) 96),(R u60 Z2665 60),Z3919⟩,⟨(R u80 Z814 80),Z1894,(R (R Z3012 u121 121) u124 124),(R Z4006 u115 115)⟩,⟨Z1075,Z2083,Z3503,(R Z4119 u107 107)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R u91 Z1388 91) u95 95),Z2377,Z3833⟩,⟨(R Z588 u16 16),(R u98 Z1735 98),Z2755,(R Z3937 u121 121)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1944 98),(R Z3201 u61 61),(R Z4028 u115 115)⟩,⟨(R u7 Z1135 7),(R u98 Z2160 98),Z3606,Z4137⟩⟩,⟨⟨(R u7 Z303 7),Z1478,Z2446,Z3874⟩,⟨Z652,Z1770,Z2794,Z3960⟩,⟨(R u91 Z951 91),Z2020,(R u63 Z3272 63),(R Z4062 u121 121)⟩,⟨Z1201,Z2230,Z3683,(R Z4162 u121 121)⟩⟩,⟨⟨(R u1 Z421 1),(R u96 Z1528 96),(R u34 (R u18 Z2560 18) 34),Z3899⟩,⟨(R Z694 u16 16),(R u98 Z1839 98),(R (R Z2909 u119 119) u128 128),(R Z3978 u121 121)⟩,⟨Z1021,Z2053,Z3439,(R Z4098 u121 121)⟩,⟨Z1231,(R Z2299 u61 61),Z3741,Z1231⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u82 Z1332 82),Z2348,Z3805⟩,⟨Z530,(R u34 (R u1 Z1663 1) 34),(R (R Z2697 u115 115) u124 124),Z3924⟩,⟨(R u96 (R u80 Z820 80) 96),(R u34 Z1906 34),(R u60 Z3083 60),(R Z4011 u121 121)⟩,⟨(R u18 Z1089 18),(R (R Z2114 u107 107) u121 121),Z3553,Z4124⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1415 u27 27) u32 32),Z2381,Z3840⟩,⟨Z619,(R u98 Z1740 98),Z2762,Z3943⟩,⟨(R u82 Z907 82),(R Z1979 u55 55),(R (R Z3225 u125 125) u128 128),Z4033⟩,⟨Z1156,Z2174,Z3633,Z4144⟩⟩,⟨⟨(R u7 Z309 7),(R Z1494 u95 95),(R Z2460 u16 16),Z3878⟩,⟨Z658,Z1799,Z2804,Z3965⟩,⟨(R u18 Z971 18),Z2027,Z3323,(R Z4082 u107 107)⟩,⟨(R u96 Z1213 96),(R u60 Z2239 60),Z3703,(R u96 Z1213 96)⟩⟩,⟨⟨(R u65 Z446 65),Z1535,(R u98 (R u82 Z2586 82) 98),Z3906⟩,⟨(R u80 Z701 80),Z1854,Z2922,Z3985⟩,⟨Z1051,Z2059,Z3460,Z4105⟩,⟨(R u91 Z1262 91),Z2320,Z3760,(R u91 Z1262 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1288,Z2329,Z3765⟩,⟨Z460,(R u96 Z1541 96),(R (R Z2619 u55 55) u59 59),Z3911⟩,⟨(R u80 Z751 80),Z1874,Z2965,(R Z3996 u107 107)⟩,⟨Z1064,Z2064,Z3488,(R Z4111 u121 121)⟩⟩,⟨⟨(R u65 Z130 65),(R u91 Z1375 91),Z2361,Z3826⟩,⟨(R u91 Z555 91),(R u98 (R u65 Z1692 65) 98),(R (R Z2726 u55 55) u61 61),Z3930⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1922 34),(R u60 (R Z3094 u59 59) 60),Z4021⟩,⟨(R u82 Z1109 82),(R u34 Z2134 34),Z3587,Z4129⟩⟩,⟨⟨(R Z244 u71 71),(R u91 Z1428 91),(R u63 Z2394 63),Z3861⟩,⟨Z634,Z1752,Z2779,Z3951⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R (R Z2009 u71 71) u111 111) u119 119),(R u63 Z3246 63),Z4055⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R Z2191 u59 59),Z3642,(R Z4153 u115 115)⟩⟩,⟨⟨Z353,Z1500,Z2499,Z3884⟩,⟨Z665,(R u98 Z1826 98),(R Z2881 u55 55),Z3971⟩,⟨(R u82 Z997 82),Z2039,Z3333,Z4088⟩,⟨(R u96 Z1222 96),(R (R Z2272 u107 107) u124 124),Z3721,(R u96 Z1222 96)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u18 Z1303 18),Z2333,Z3787⟩,⟨Z512,(R u63 Z1569 63),(R u60 Z2655 60),(R Z3915 u121 121)⟩,⟨(R u96 (R u80 Z809 80) 96),Z1886,(R u60 Z2977 60),Z4000⟩,⟨Z1071,Z2076,Z3495,(R Z4116 u107 107)⟩⟩,⟨⟨(R Z190 u66 66),(R u123 (R u91 Z1382 91) 123),Z2368,Z3830⟩,⟨Z573,(R u98 Z1730 98),(R (R Z2750 u119 119) u125 125),(R Z3934 u115 115)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1937 98),(R Z3198 u61 61),Z4025⟩,⟨Z1126,(R u98 Z2152 98),Z3594,Z4134⟩⟩,⟨⟨(R Z270 u2 2),(R Z1471 u61 61),(R u63 Z2401 63),Z3866⟩,⟨Z647,Z1766,Z2787,Z3956⟩,⟨(R Z938 u27 27),Z2014,(R u63 Z3267 63),(R Z4059 u115 115)⟩,⟨Z1188,Z2223,Z3658,Z4158⟩⟩,⟨⟨Z406,Z1519,Z2541,Z3896⟩,⟨Z690,(R u98 Z1836 98),Z2901,(R Z3975 u115 115)⟩,⟨(R u82 Z1008 82),Z2045,Z3341,Z4094⟩,⟨(R u96 Z1226 96),Z2281,Z3737,(R u96 Z1226 96)⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1325 82),Z2343,Z3794⟩,⟨Z519,(R u96 (R u80 Z1646 80) 96),Z2670,Z3920⟩,⟨(R u96 (R u80 Z815 80) 96),Z1900,(R (R Z3013 u121 121) u124 124),Z4008⟩,⟨Z1076,Z2086,Z3517,(R Z4120 u107 107)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1394,Z2378,Z3835⟩,⟨(R Z590 u16 16),(R u98 Z1736 98),Z2756,Z3939⟩,⟨(R u82 Z901 82),(R u98 Z1948 98),Z3221,Z4029⟩,⟨Z1140,Z2166,Z3613,(R Z4138 u121 121)⟩⟩,⟨⟨(R u7 Z304 7),Z1479,Z2456,Z3875⟩,⟨Z654,Z1779,Z2795,Z3961⟩,⟨(R u91 Z960 91),Z2021,Z3317,Z4064⟩,⟨(R Z1203 u32 32),(R u60 Z2231 60),Z3684,Z4164⟩⟩,⟨⟨(R u1 Z424 1),(R u96 Z1529 96),(R u34 (R u18 Z2561 18) 34),Z3900⟩,⟨(R Z695 u16 16),(R u98 Z1841 98),(R (R Z2910 u119 119) u128 128),Z3980⟩,⟨Z1023,Z2054,Z3445,Z4102⟩,⟨Z1235,(R Z2300 u61 61),Z3756,Z1235⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1337,Z2349,Z3806⟩,⟨(R u91 Z541 91),(R u34 (R u1 Z1666 1) 34),Z2700,Z3926⟩,⟨(R u96 (R u80 Z822 80) 96),(R u34 Z1910 34),(R u60 Z3085 60),(R Z4012 u121 121)⟩,⟨(R u18 Z1094 18),(R (R Z2116 u107 107) u121 121),Z3559,Z4125⟩⟩,⟨⟨(R u1 Z213 1),(R u96 (R u91 Z1421 91) 96),(R u63 Z2385 63),Z3854⟩,⟨Z621,(R u98 Z1742 98),Z2767,Z3945⟩,⟨(R u82 Z909 82),Z1985,(R (R Z3226 u125 125) u128 128),Z4051⟩,⟨(R (R Z1176 u71 71) u95 95),Z2175,Z3635,Z4145⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z1495 u95 95) u125 125),(R Z2461 u16 16),Z3880⟩,⟨Z659,(R u34 Z1803 34),Z2805,Z3967⟩,⟨(R u18 Z972 18),Z2028,Z3325,Z4083⟩,⟨Z1214,(R u60 Z2240 60),Z3704,Z1214⟩⟩,⟨⟨(R u65 Z447 65),Z1536,(R u98 (R u82 Z2587 82) 98),(R Z3907 u107 107)⟩,⟨(R u80 Z713 80),Z1855,Z2932,Z3986⟩,⟨Z1053,Z2060,Z3462,Z4107⟩,⟨(R u91 Z1264 91),(R (R Z2323 u111 111) u125 125),Z3761,(R u91 Z1264 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
