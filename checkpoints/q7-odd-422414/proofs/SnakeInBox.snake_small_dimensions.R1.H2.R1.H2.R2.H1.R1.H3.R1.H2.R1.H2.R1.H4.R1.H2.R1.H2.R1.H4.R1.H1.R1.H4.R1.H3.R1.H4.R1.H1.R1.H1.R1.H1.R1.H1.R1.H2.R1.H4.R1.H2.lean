import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2394391 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1745097) (lf 1941693) (lf 141838208024582)) (node (lf 221195) (lf 1712209) (lf 3457359) (lf 221195)) (node (lf 11879686315) (lf 136904298930389) (lf 1835104) (lf 11879686315)) (node (lf 101717107957927) (lf 136904835915945) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 1138699) (lf 127008023044231) (lf 3293443) (lf 1138699)) (node (lf 160532187676712) (lf 1728595) (lf 3440993) (lf 160532187676712)) (node (lf 96218744414351) (lf 6510321749) (lf 105563585773596) (lf 96218744414351)) (node (lf 101717107974297) (lf 16175177933) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 13892706443) (lf 15638012041) (lf 3408175) (lf 13892706443)) (node (lf 100616656707719) (lf 14295916693) (lf 3342701) (lf 100616656707719)) (node (lf 132504104607919) (lf 12986944728738600517712) (lf 126456051843126) (lf 132504104607919)) (node (lf 3422904347) (lf 132506990543024) (lf 3422904347) (lf 3422904347))) (node (node (lf 117110136316053) (lf 15906480331) (lf 3375425) (lf 117110136316053)) (node (lf 15637749927) (lf 53332287348809) (lf 3219847) (lf 15637749927)) (node (lf 3825639475) (lf 15571148966) (lf 131955757547606) (lf 3825639475)) (node (lf 4362592303) (lf 2039929) (lf 4362592303) (lf 4362592303)))) (node (node (node (lf 9799024774) (lf 56630151028807) (lf 1056863) (lf 9799024774)) (node (lf 8117414155484147122316) (lf 62128917192783) (lf 3424599) (lf 8117414155484147122316)) (node (lf 11879686285) (lf 123709622395033) (lf 85772107743256) (lf 11879686285)) (node (lf 12282380454) (lf 1117020816129196200) (lf 12282380454) (lf 12282380454))) (node (node (lf 10403045515) (lf 1646665) (lf 3482023) (lf 10403045515)) (node (lf 12081004712) (lf 118211795902611) (lf 3359079) (lf 12081004712)) (node (lf 96218677297294) (lf 15101305037) (lf 126454307012636) (lf 96218677297294)) (node (lf 136902151184567) (lf 62129722695729) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 113811198697607) (lf 5302214667) (lf 3211569) (lf 113811198697607)) (node (lf 127005875298439) (lf 16443416725) (lf 3482023) (lf 127005875298439)) (node (lf 1080961229026328744) (lf 15101305049) (lf 117660629778496) (lf 1080961229026328744)) (node (lf 1414164371210584090) (lf 6644457523) (lf 1414164371210584090) (lf 1414164371210584090))) (node (node (lf 954862087519273109) (lf 15906611405) (lf 3522881) (lf 954862087519273109)) (node (lf 15637749897) (lf 66526963769417) (lf 3408255) (lf 15637749897)) (node (lf 7852236853) (lf 66528037642343) (lf 136354475212896) (lf 7852236853)) (node (lf 1581121) (lf 13872528070710125068344) (lf 1581121) (lf 1581121)))) (node (node (node (lf 2617434119) (lf 12027736546106405347334) (lf 8658034801) (lf 2617434119)) (node (lf 1581213) (lf 132505178595533) (lf 3211609) (lf 1581213)) (node (lf 1433647) (lf 9150562459341049888920) (lf 113259898847256) (lf 1433647)) (node (lf 35737953558553) (lf 199018853187658) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 13624369291) (lf 7047159881) (lf 3162391) (lf 13624369291)) (node (lf 30239724199943) (lf 1744981) (lf 3309929) (lf 30239724199943)) (node (lf 62126769446959) (lf 1008927826794610844) (lf 105564793733166) (lf 62126769446959)) (node (lf 136902151184565) (lf 13577380161132188794928) (lf 136902151184565) (lf 136902151184565))) (node (node (lf 5570224147) (lf 1679437) (lf 3506487) (lf 5570224147)) (node (lf 3288670247) (lf 12617996333166656897094) (lf 3309941) (lf 3288670247)) (node (lf 1466419) (lf 843875) (lf 136352327729216) (lf 1466419)) (node (lf 4362575901) (lf 203416228479026) (lf 4362575901) (lf 4362575901))) (node (node (lf 10256632912558071889926) (lf 12322848423588720590862) (lf 3227973) (lf 10256632912558071889926)) (node (lf 352267) (lf 136903762043093) (lf 3539327) (lf 352267)) (node (lf 12685090997) (lf 66528037642313) (lf 12685090997) (lf 12685090997)) (node (lf 11806492703664705601584) (lf 136904835801273) (lf 11806492703664705601584) (lf 11806492703664705601584)))) (node (node (node (lf 11208351879) (lf 127008023060679) (lf 8657969217) (lf 11208351879)) (node (lf 1843393) (lf 132506252353741) (lf 3490139) (lf 1843393)) (node (lf 11142112670088899641358) (lf 1558297154291384346) (lf 131951596797976) (lf 11142112670088899641358)) (node (lf 66524816023593) (lf 1941613) (lf 66524816023593) (lf 66524816023593))) (node (node (lf 112160656171146) (lf 15638012103) (lf 3309861) (lf 112160656171146)) (node (lf 10847144907794660253702) (lf 7852499029) (lf 3457387) (lf 10847144907794660253702)) (node (lf 106114751783085) (lf 778319) (lf 136351119769646) (lf 106114751783085)) (node (lf 9150449853405433594024) (lf 132507057660081) (lf 9150449853405433594024) (lf 9150449853405433594024))) (node (node (lf 12013756563) (lf 6241787981) (lf 3391803) (lf 12013756563)) (node (lf 7046897705) (lf 14497276102) (lf 3424633) (lf 7046897705)) (node (lf 417811) (lf 1612345848116068390) (lf 131955220676686) (lf 417811)) (node (lf 12685058205) (lf 1675405039931916340) (lf 12685058205) (lf 12685058205))) (node (node (lf 972878684850651272) (lf 936862535504150670) (lf 3211591) (lf 972878684850651272)) (node (lf 11678343306) (lf 123709622509721) (lf 1490998) (lf 11678343306)) (node (lf 1499191) (lf 136905372803303) (lf 1499191) (lf 1499191)) (node (lf 12953526449) (lf 136904768684216) (lf 12953526449) (lf 12953526449))))) (node (node (node (node (lf 1138823) (lf 1745101) (lf 16443613405) (lf 1138823)) (node (lf 10537361555) (lf 53331750412365) (lf 3490127) (lf 10537361555)) (node (lf 12684992683) (lf 123709622493337) (lf 1884262) (lf 12684992683)) (node (lf 101167352135846) (lf 136905372803273) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 5033287691) (lf 963883583378350214) (lf 3326211) (lf 5033287691)) (node (lf 1417385) (lf 5839167571) (lf 3473761) (lf 1417385)) (node (lf 96768768688294) (lf 6510321741) (lf 113260167282716) (lf 96768768688294)) (node (lf 136901614297269) (lf 16175177901) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 113811198697611) (lf 1663051) (lf 3440943) (lf 113811198697611)) (node (lf 127005875314855) (lf 14832836821) (lf 3285391) (lf 127005875314855)) (node (lf 132504104607917) (lf 12987084341976450695256) (lf 131953610063926) (lf 132504104607917)) (node (lf 1414164371881738282) (lf 132506722107568) (lf 1414164371881738282) (lf 1414164371881738282))) (node (node (lf 810733705035423890) (lf 13758980237) (lf 3440961) (lf 810733705035423890)) (node (lf 12416589993) (lf 66526963769431) (lf 3416479) (lf 12416589993)) (node (lf 7852171315) (lf 127558852591782) (lf 136353804124246) (lf 7852171315)) (node (lf 516151) (lf 66528305946681) (lf 516151) (lf 516151)))) (node (node (node (lf 1543626759) (lf 56630687948871) (lf 1056831) (lf 1543626759)) (node (lf 1269903) (lf 62128917192781) (lf 3473751) (lf 1269903)) (node (lf 15906250925) (lf 136904298930329) (lf 95667712540696) (lf 15906250925)) (node (lf 1515577) (lf 1117024664621220008) (lf 1515577) (lf 1515577))) (node (node (lf 11476787339) (lf 5436416071) (lf 3514795) (lf 11476787339)) (node (lf 1368103) (lf 14363033811) (lf 3424615) (lf 1368103)) (node (lf 1450033) (lf 15101304989) (lf 131951865233436) (lf 1450033)) (node (lf 136901614297257) (lf 62129454063665) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 13892968591) (lf 614411) (lf 3408183) (lf 13892968591)) (node (lf 819750800968704134) (lf 9003002018649834406036) (lf 3391859) (lf 819750800968704134)) (node (lf 1080969475564880044) (lf 15101305041) (lf 123158187999296) (lf 1080969475564880044)) (node (lf 1548349) (lf 203417436569682) (lf 1548349) (lf 1548349))) (node (node (lf 30238247673875) (lf 8707854109071898132620) (lf 3547567) (lf 30238247673875)) (node (lf 1400875) (lf 66526963769369) (lf 3441023) (lf 1400875)) (node (lf 12416622771) (lf 62129454243913) (lf 131956831289446) (lf 12416622771)) (node (lf 35738222010417) (lf 13872528070709319761976) (lf 35738222010417) (lf 35738222010417)))) (node (node (node (lf 4764917767) (lf 118211393167559) (lf 8658034785) (lf 4764917767)) (node (lf 1843357) (lf 123709085573321) (lf 3359067) (lf 1843357)) (node (lf 26941189349415) (lf 9150593986187708924056) (lf 117657945423896) (lf 26941189349415)) (node (lf 66524816023607) (lf 199018853187626) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 13624500363) (lf 99135754527527676485877768) (lf 3178789) (lf 13624500363)) (node (lf 56628540203047) (lf 5973385299) (lf 3342697) (lf 56628540203047)) (node (lf 62126769446957) (lf 794719) (lf 123156980039726) (lf 62126769446957)) (node (lf 106115288604825) (lf 13577380161131920359472) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 5570453523) (lf 5436448843) (lf 3522871) (lf 5570453523)) (node (lf 3825541159) (lf 12617996333166656897046) (lf 3342709) (lf 3825541159)) (node (lf 434227) (lf 1892455) (lf 117661569302606) (lf 434227)) (node (lf 4094009373) (lf 2007157) (lf 4094009373) (lf 4094009373))) (node (node (lf 31337759301641) (lf 114912858267791) (lf 3293509) (lf 31337759301641)) (node (lf 96218878664843) (lf 119311441764505) (lf 1245208) (lf 96218878664843)) (node (lf 16443187381) (lf 66528037642281) (lf 16443187381) (lf 16443187381)) (node (lf 11806492703664705568816) (lf 136905574121688) (lf 11806492703664705568816) (lf 11806492703664705568816)))) (node (node (node (lf 13355835527) (lf 127008023109831) (lf 8657838145) (lf 13355835527)) (node (lf 12953297049) (lf 132506252353737) (lf 3539291) (lf 12953297049)) (node (lf 11142112669538808283150) (lf 1558297154291318810) (lf 136349643374616) (lf 11142112669538808283150)) (node (lf 66524816023577) (lf 7584194637) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 112161729912970) (lf 14564335817) (lf 3326245) (lf 112161729912970)) (node (lf 10847144912192706764806) (lf 14564368595) (lf 3178861) (lf 10847144912192706764806)) (node (lf 132503030849709) (lf 6376054863) (lf 105565330604086) (lf 132503030849709)) (node (lf 9150418326558640242840) (lf 132506789224625) (lf 9150418326558640242840) (lf 9150418326558640242840))) (node (node (lf 14161240211) (lf 7315628109) (lf 3473723) (lf 14161240211)) (node (lf 11879653543) (lf 14430126278) (lf 3449251) (lf 11879653543)) (node (lf 100617462112403) (lf 1612345298024710182) (lf 136353267253326) (lf 100617462112403)) (node (lf 12684992669) (lf 16712114389) (lf 12684992669) (lf 12684992669))) (node (node (lf 1269787) (lf 114363102478478) (lf 3490121) (lf 1269787)) (node (lf 1417261) (lf 136903762043081) (lf 1572928) (lf 1417261)) (node (lf 31339772796967) (lf 132506789404873) (lf 31339772796967) (lf 31339772796967)) (node (lf 106115490054320) (lf 2007261) (lf 106115490054320) (lf 106115490054320))))) (node (node (node (node (lf 1204359) (lf 14228750536) (lf 16443613373) (lf 1204359)) (node (lf 10537361547) (lf 62127843434573) (lf 3359063) (lf 10537361547)) (node (lf 15906218155) (lf 136903762026649) (lf 1966192) (lf 15906218155)) (node (lf 12349530290) (lf 136905372803241) (lf 12349530290) (lf 12349530290))) (node (node (lf 9597722763) (lf 1035941177416278150) (lf 3350935) (lf 9597722763)) (node (lf 1482921) (lf 5704933395) (lf 3490145) (lf 1482921)) (node (lf 96768768688270) (lf 6510321693) (lf 117658213859356) (lf 96768768688270)) (node (lf 106115288719529) (lf 132507057627309) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 11745222791) (lf 630859) (lf 3457327) (lf 11745222791)) (node (lf 100617059360903) (lf 16443449557) (lf 3375473) (lf 100617059360903)) (node (lf 132504104607913) (lf 12987084341976450695248) (lf 136351656640566) (lf 132504104607913)) (node (lf 1414164371881738266) (lf 1085497268139327664) (lf 1414164371881738266) (lf 1414164371881738266))) (node (node (lf 954848893111279762) (lf 14832771277) (lf 3473729) (lf 954848893111279762)) (node (lf 15637815465) (lf 53332287348761) (lf 3359103) (lf 15637815465)) (node (lf 4094107701) (lf 15503769766) (lf 126458870415456) (lf 4094107701)) (node (lf 516143) (lf 13872528070710125199448) (lf 516143) (lf 516143)))) (node (node (node (lf 2617368583) (lf 56630687883271) (lf 778303) (lf 2617368583)) (node (lf 1261710) (lf 62128917192777) (lf 3490135) (lf 1261710)) (node (lf 15906349229) (lf 136903761928345) (lf 100065759117336) (lf 15906349229)) (node (lf 35737953558581) (lf 7315677227) (lf 35737953558581) (lf 35737953558581))) (node (node (lf 13624270987) (lf 5973286983) (lf 3547567) (lf 13624270987)) (node (lf 56628003282983) (lf 14228807826) (lf 3457383) (lf 56628003282983)) (node (lf 35737416622125) (lf 14832803997) (lf 136349911810076) (lf 35737416622125)) (node (lf 136901614297241) (lf 13577380161132188991568) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 927837190347636870) (lf 113813212455051) (lf 3424567) (lf 927837190347636870)) (node (lf 1035923583082487942) (lf 1761367) (lf 3424627) (lf 1035923583082487942)) (node (lf 1080969475564880040) (lf 15101272273) (lf 126456722931776) (lf 1080969475564880040)) (node (lf 4362575925) (lf 203417436569650) (lf 4362575925) (lf 4362575925))) (node (node (lf 47830433718291) (lf 1695823) (lf 3178821) (lf 47830433718291)) (node (lf 368683) (lf 103972048106303450790821912) (lf 3473791) (lf 368683)) (node (lf 12685058227) (lf 62129454243881) (lf 136354877866086) (lf 12685058227)) (node (lf 11806208975238779568176) (lf 136905641238745) (lf 11806208975238779568176) (lf 11806208975238779568176)))) (node (node (node (lf 4765048839) (lf 127007486189767) (lf 8658034753) (lf 4765048839)) (node (lf 1581209) (lf 132505178595529) (lf 3391835) (lf 1581209)) (node (lf 11142112670088899674150) (lf 5570650139) (lf 123155503644696) (lf 11142112670088899674150)) (node (lf 66524279136281) (lf 199018852991018) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 112711552966797) (lf 14027399367) (lf 3195173) (lf 112711552966797)) (node (lf 56628003266567) (lf 7852433491) (lf 3391851) (lf 56628003266567)) (node (lf 62126769446953) (lf 6510338127) (lf 126455514972206) (lf 62126769446953)) (node (lf 136902151184553) (lf 132507057856721) (lf 136902151184553) (lf 136902151184553))) (node (node (lf 12013707411) (lf 6241755211) (lf 3326265) (lf 12013707411)) (node (lf 3825606697) (lf 12617996333166656798742) (lf 3252619) (lf 3825606697)) (node (lf 3557187603) (lf 1612345848116297798) (lf 123159127523406) (lf 3557187603)) (node (lf 12953559221) (lf 8121131093) (lf 12953559221) (lf 12953559221))) (node (node (lf 14563877013) (lf 113813078204559) (lf 3342661) (lf 14563877013)) (node (lf 11678351531) (lf 123709622509769) (lf 1277980) (lf 11678351531)) (node (lf 16443220149) (lf 13282196222757367775272) (lf 16443220149) (lf 16443220149)) (node (lf 106115557171377) (lf 136905574121656) (lf 106115557171377) (lf 106115557171377)))) (node (node (node (lf 13356032135) (lf 118211393151111) (lf 3162371) (lf 13356032135)) (node (lf 15100780697) (lf 1008921229322191048) (lf 3318163) (lf 15100780697)) (node (lf 97318524510375) (lf 1558297153620230170) (lf 95667980976156) (lf 97318524510375)) (node (lf 94300641405253634983526424) (lf 7584194605) (lf 94300641405253634983526424) (lf 94300641405253634983526424))) (node (node (lf 1171471) (lf 15638077641) (lf 3162407) (lf 1171471)) (node (lf 100617059377319) (lf 14832804051) (lf 3244397) (lf 100617059377319)) (node (lf 106114751783081) (lf 1843297) (lf 113261912113206) (lf 106114751783081)) (node (lf 9150449853405299277976) (lf 132506990739664) (lf 9150449853405299277976) (lf 9150449853405299277976))) (node (node (lf 14161436819) (lf 14027432139) (lf 3522875) (lf 14161436819)) (node (lf 12416524455) (lf 1777753) (lf 3506553) (lf 12416524455)) (node (lf 12081062034) (lf 128108608413863) (lf 123159664394326) (lf 12081062034)) (node (lf 532543) (lf 16712114357) (lf 532543) (lf 532543))) (node (node (lf 237595) (lf 114363102445710) (lf 3359055) (lf 237595)) (node (lf 7315267629) (lf 119311441666201) (lf 1687630) (lf 7315267629)) (node (lf 11437260579666835947558) (lf 132506789404841) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 178126521466952) (lf 2007229) (lf 178126521466952) (lf 178126521466952))))) (node (node (node (node (lf 1204363) (lf 1630279) (lf 134156258083004) (lf 1204363)) (node (lf 85772310036618) (lf 53331750412361) (lf 3408215) (lf 85772310036618)) (node (lf 12685025453) (lf 136904298930377) (lf 2031736) (lf 12685025453)) (node (lf 12349530278) (lf 1080992019110232232) (lf 12349530278) (lf 12349530278))) (node (node (lf 13624254603) (lf 1035945575462789254) (lf 3449251) (lf 13624254603)) (node (lf 1482925) (lf 712787) (lf 3514795) (lf 1482925)) (node (lf 96768768655502) (lf 15101305045) (lf 123155772080156) (lf 96768768655502)) (node (lf 106115288719513) (lf 1974385) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 13892706439) (lf 647243) (lf 3522863) (lf 13892706439)) (node (lf 127005875364007) (lf 14564368533) (lf 3457393) (lf 127005875364007)) (node (lf 864788446912544936) (lf 12987084341976450662480) (lf 113262583201856) (lf 864788446912544936)) (node (lf 1414164371881672730) (lf 7852548179) (lf 1414164371881672730) (lf 1414164371881672730))) (node (node (lf 954862087250813074) (lf 15906513101) (lf 3506497) (lf 954862087250813074)) (node (lf 15637881001) (lf 66526426882073) (lf 3383707) (lf 15637881001)) (node (lf 7852204085) (lf 1908841) (lf 131956428636256) (lf 7852204085)) (node (lf 4228309039) (lf 13872528070710125199416) (lf 4228309039) (lf 4228309039)))) (node (node (node (lf 4764852231) (lf 12027664488512367419398) (lf 210015311609918) (lf 4764852231)) (node (lf 1286297) (lf 123709085573325) (lf 3539287) (lf 1286297)) (node (lf 8707709976289488486540) (lf 8265118743802991411352) (lf 105563317338136) (lf 8707709976289488486540)) (node (lf 35737953558569) (lf 6644391979) (lf 35737953558569) (lf 35737953558569))) (node (node (lf 11476885643) (lf 7047028807) (lf 3383707) (lf 11476885643)) (node (lf 56628540153895) (lf 14363025554) (lf 3506535) (lf 56628540153895)) (node (lf 35737416622121) (lf 14832738461) (lf 100067235512366) (lf 35737416622121)) (node (lf 106115288703129) (lf 13577380161132188991536) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 1204243) (lf 13691871370) (lf 3473719) (lf 1204243)) (node (lf 1035927981128999046) (lf 48934106587159) (lf 3277173) (lf 1035927981128999046)) (node (lf 1080969475564863656) (lf 123709823844560) (lf 131954281152576) (lf 1080969475564863656)) (node (lf 4362575917) (lf 203417436438578) (lf 4362575917) (lf 4362575917))) (node (node (lf 47832447000599) (lf 12322848423588720623686) (lf 3195205) (lf 47832447000599)) (node (lf 385067) (lf 123709622509781) (lf 3506559) (lf 385067)) (node (lf 16443154611) (lf 66527500754985) (lf 136355548954736) (lf 16443154611)) (node (lf 11806492703664705601592) (lf 136905641238713) (lf 11806492703664705601592) (lf 11806492703664705601592)))) (node (node (node (lf 11208302727) (lf 113812943986823) (lf 8657969249) (lf 11208302727)) (node (lf 1843353) (lf 132506252353743) (lf 3473755) (lf 1843353)) (node (lf 11142112670088899674126) (lf 1558297154291384394) (lf 126454038577176) (lf 11142112670088899674126)) (node (lf 66524816023605) (lf 199018181902378) (lf 66524816023605) (lf 66524816023605))) (node (node (lf 94568470126730) (lf 14564270279) (lf 3260709) (lf 94568470126730)) (node (lf 56628540137479) (lf 6241853525) (lf 3441003) (lf 56628540137479)) (node (lf 11215908654132681343016) (lf 778327) (lf 131953073193006) (lf 11215908654132681343016)) (node (lf 7084382990303170461848) (lf 132507057856689) (lf 7084382990303170461848) (lf 7084382990303170461848))) (node (node (lf 14161191059) (lf 7315497035) (lf 3359035) (lf 14161191059)) (node (lf 7046832169) (lf 14497276114) (lf 3375481) (lf 7046832169)) (node (lf 450611) (lf 1612345848116297766) (lf 126457662455886) (lf 450611)) (node (lf 12953559213) (lf 8121131061) (lf 12953559213) (lf 12953559213))) (node (node (lf 14564139161) (lf 114363102478534) (lf 3162439) (lf 14564139161)) (node (lf 11544125578) (lf 136904298930391) (lf 1425454) (lf 11544125578)) (node (lf 9002857885867424759956) (lf 13282196226605859799080) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12953559225) (lf 136905573990584) (lf 12953559225) (lf 12953559225)))) (node (node (node (lf 109962438189190) (lf 127007486173319) (lf 3187075) (lf 109962438189190)) (node (lf 123158188490904) (lf 1080987069898653896) (lf 3375457) (lf 123158188490904)) (node (lf 97318524477583) (lf 1810525) (lf 100066027552796) (lf 97318524477583)) (node (lf 106115288719541) (lf 1639371844329504812) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 11745222795) (lf 15638143177) (lf 3359023) (lf 11745222795)) (node (lf 127005338443943) (lf 16443416787) (lf 3309933) (lf 127005338443943)) (node (lf 132503030849705) (lf 106390194929471084095537232) (lf 123157516910646) (lf 132503030849705)) (node (lf 4094058539) (lf 132506990739632) (lf 4094058539) (lf 4094058539))) (node (node (lf 945853788618653843) (lf 14832738507) (lf 3350935) (lf 945853788618653843)) (node (lf 11342766217) (lf 53332287348821) (lf 3187075) (lf 11342766217)) (node (lf 12215279762) (lf 15571148998) (lf 126458199326806) (lf 12215279762)) (node (lf 4362592311) (lf 136355885252788) (lf 4362592311) (lf 4362592311))) (node (node (lf 221203) (lf 113813011087502) (lf 3440975) (lf 221203)) (node (lf 7315365933) (lf 136903762043033) (lf 1753174) (lf 7315365933)) (node (lf 11437260579666835947542) (lf 136904835915977) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 1679561) (lf 1941725) (lf 1679561) (lf 1679561))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15c627b813109f5 0x9ea2b9c23b0409 0xeca2bac27f046a 0x139c25445778ae2) (w 0x15e626d84428953 0xda42b4457b8956 0xbac28b457d8aca 0x160627384608aff)) (q (w 0x15bc2b382eb0a31 0x11a621684688b07 0x15922c2c2eb09e5 0x13622bfc56d0afe) (w 0x1626231858789b6 0x8122c2c5850a0d 0x77c29742fd85fa 0x136c250452f83c2))) (q (q (w 0xda41f244d989b2 0x10bc272840e8b17 0x13922c6c4d7085f 0x163e207849f09ce) (w 0x12a426b4591868e 0x115e27384568b27 0xd6c256c4290959 0x165e2c6858a8b2b)) (q (w 0x61221fc581087d 0x8f41c545998316 0x1676070838a8b37 0x9f42cfc25d0ae5) (w 0x139427384c48b43 0x169605981148b47 0xfa22d3c3250a55 0x13bc20743e98b1a)))) (q (q (q (w 0x16a60e8852a8b1b 0x49409480db019d 0x16b60f285308b57 0x15da2d0c5a104fd) (w 0x3bc08b457786d2 0x16c60c9817c8b5f 0xd7611c835d0711 0x99e1e18267077d)) (q (w 0x16ce11a823b05b1 0x8d411282910409 0x16de22b84608b6b 0xde42dcc0c706c1) (w 0x153c298853b0a9a 0x6bc05445bb8aa2 0x16fe0ee81f08b7b 0x12022e0c4a70949))) (q (q (w 0x129c24144818992 0x170e0ea80a88907 0x124a213c4270899 0x171624f849389ce) (w 0x2222cc4e308b1 0x109423a45c7810a 0x9da2e4c43b03fa 0x13ac20745cb8436)) (q (w 0xca4193820489d7 0xbf617982fc8b9b 0x22222c4290889 0xa3c10245cf8082) (w 0x174e21584508ba3 0x1212244c4db0911 0x10b4223448589ce 0x17560638188888f))))) (q (q (q (q (w 0x15a22ebc2ff07ed 0x176629f854b0326 0x10ae21584a50689 0x492252c1390151) (w 0x11b40fe45db8096 0x284212843a88db 0x10ee09e84a4884b 0x151a252c03f0119)) (q (w 0x79c29845dd8b9e 0x177e025808c8a63 0x222f0c14103f5 0x139c23e45e3805e) (w 0xa6c2e6447d893e 0x1256271849489cf 0xa641a745e5890e 0xf6c1c185cd040a))) (q (q (w 0x17a61fb83f90bcf 0x15422f5c4150ac5 0x15422f6c4110832 0x15a22f7c54b0826) (w 0x17be2f7841b082a 0x17c629f84130a89 0xb541ac84ad0915 0x11362bc844c85ab)) (q (w 0x13922bcc0c70251 0x139620781f10b02 0xd622c0c1d10a51 0x104c2b645f386d2) (w 0x16d41e145f58aca 0xcbc0ed80888bef 0x17ee15482d68bf3 0x8f41c442f385e6)))) (q (q (q (w 0x5722fec3c1077e 0x4f409345ff82de 0x129c2774601817a 0x8ec11f83c289df) (w 0x181621484c68c07 0xa7e1008203053d 0x1332303c21f04f9 0x974127460989b6)) (q (w 0x183607181468c17 0x2a2307c4d707d5 0x16dc0e246118202 0x137c20e45b783de) (w 0x184e05080010866 0xf02265c4e30995 0x3bc08d46158256 0x107c20e80008c2f))) (q (q (w 0x9ec11a8226883b 0x40407b441f84fe 0x146a080c129024e 0x81230cc1910326) (w 0x10b422e461b852a 0x1176059835a885b 0x119230ec36907d5 0xccc28044298852)) (q (w 0x10240e885b688cb 0x10a426345b7881a 0x131e0ab85b68853 0x2230fc0db0199) (w 0xb141ef4621808a 0x12e626484b88c47 0x132608181070249 0xe52312c0db0249)))))) (q (q (q (q (q (w 0x138c25a462781de 0x9f2271c44b096b 0x136c25b4629852a 0x18ae1cb84cd899a) (w 0xf0a316c42d0385 0x12c27b462f8256 0x18ce04b84f28c63 0xd3a31ac1d70151)) (q (w 0x4c42824637852e 0x18ee2b885048c73 0x61230ec4090c39 0x6542a8463d82a2) (w 0x1906023808c8c7f 0xb5c10982ef0409 0x8dc112464385b6 0x191e16d82d70c8b))) (q (q (w 0xbd4324c21305b1 0x12ae26d84aa8c97 0x81226dc15d0309 0x16cc16b864d8586) (w 0x12c13d464f84ca 0x151c02385dc8ca3 0xf0407283888bbb 0xbd41024653877a)) (q (w 0x87416d465585de 0xc1e18382048caf 0x6f230ac3990c29 0x195416c46598146) (w 0x197615e82048cb7 0x52e0a680a30295 0xe1a0a6c3510a99 0x197e1f983f701ce)))) (q (q (q (w 0x9fa330c2930ba1 0xa5c13b46638096 0x61406e80cc8ccb 0xce427e46678312) (w 0x19ae19c855a8cd3 0x154a336c29b0409 0x282337c339066e 0x6400445c98b92)) (q (w 0x39c1fb46718052 0x8dc16b467387e6 0x67c21d467585b6 0x19e60ad81848cef) (w 0x13a233dc58f0685 0xbdc16b467d892a 0x1a0608680a88cff 0x7061cb81c107a1))) (q (q (w 0xf0a341c145077d 0xc0c102468586f2 0xd9c1e143098612 0x66c0f983eb0256) (w 0xc1e18083068d0f 0x812336c2990cd9 0x1a2630183bf074a 0x4a2345c21b05b5)) (q (w 0xa413d46258c4a 0x17141a1468d8062 0x174c246468f8632 0x6d405445d382fe) (w 0x30c1be83608d23 0xa1e14383468d27 0x13be20784ef0919 0x7f2274c4e9081d))))) (q (q (q (q (w 0xed41f9447588ea 0x1236253848c8d2b 0x72434bc42d09e1 0x11ac2294699881e) (w 0x9ec00d827688a7 0x89a34dc29708d7 0xd3a34ec27708d6 0x1a541a7469f85ee)) (q (w 0x168e2d1840e8d43 0xd52351c1ab0151 0x38c0c346a586d2 0xd8406e83f88d4f) (w 0x30c1b046a98702 0x7f2356c3810d57 0x74111447188e2 0xd92357c35f06c2))) (q (q (w 0xfca2cec35f0b3a 0x6413e46b186f2 0x1ad607083868d67 0xf92239c47303f9) (w 0xe1405443e589b2 0x1266253849889b3 0x22234bc697081d 0x1a5c0e246b78076)) (q (w 0x103c33e8318838b 0x1a5e105826e8cfb 0xfda35cc3790779 0x7a431d46bb8352) (w 0x162e208858a8c77 0x16c201ac0350bf1 0xccc34745b183be 0x108621080008bf3)))) (q (q (q (w 0x282000c4230001 0x10d405044238866 0x10d621b80a08867 0x7f2050c4390141) (w 0x11ec11941fd88de 0x10de278840e8467 0x8ca207c4ed081d 0x137c23b4233894e)) (q (w 0x10c626f84308873 0x10ca21ec4df0879 0x13840fe443389c2 0x11be26a847083fb) (w 0x108221ac4c30869 0x12742394421893a 0x115622f845488e3 0xd72000c45f0001))) (q (q (w 0x10442bb435d81c2 0x91c34b445f8502 0x66c03e85b688e7 0x11ee0e881ee88ef) (w 0x118224ec0050ccd 0xe8432944a7885e 0x13561d180a88987 0x9dc26fc02d049d)) (q (w 0x12e420744e184fa 0x13c624a84e889db 0xfaa2bbc4a703e5 0xd9c2c4c1f30b12) (w 0x16de1e083bd0256 0x166206fc0df003d 0x41c0a3459982a2 0xc5c24c84ae8d1f))))))) (q (q (q (q (q (q (w 0xc5e123820b06aa 0x9f20d8c1b10d21 0x1a460168003044e 0x1af634e8697849e) (w 0x122a258c4710961 0xd4416883910972 0x1afe15382470416 0x2a2360c01f00f1)) (q (w 0x10a41d946c382e2 0x17424e442983e6 0x1b1600d82da893b 0xa72363c3670779) (w 0xcbc10246c984ca 0x1094260432d865a 0x1b361bd835e8d97 0x1b3e11c82350779))) (q (q (w 0x1b461e0823d077d 0x1b4e12c825504dd 0x9bc011800b0001 0x81c16c400184e2) (w 0x96c12a83908017 0x1b5621284b284ab 0x23236bc16f0151 0x8e41b046d9809a)) (q (w 0x1b1c1aa46db86ca 0x88611082d88d8f 0x61236ec46103e5 0x82c16846df80b2) (w 0x1b8e11a82d88dc3 0x7ea215c42b0b19 0x7406546e58352 0x572373c36106be)))) (q (q (q (w 0x1ba60c4818702d6 0xbec16c46eb8192 0xe0c10242198432 0xbec17882048ddb) (w 0x1bc61bf835e8ddf 0x1bce1af82370d5d 0xc3618683050409 0x15ce16182650ae5)) (q (w 0x1bd61ee81a307e9 0x2a237bc1ab07f1 0x97c34f46f987ba 0x171418d46fb84ba) (w 0xa9c37046fd8686 0x22277c4ef0dc3 0x86c1af46ff80ba 0x9dc11b869c8e03))) (q (q (w 0x1c1610e82d88e07 0x1c1e10083db0cbd 0x1c261c283790199 0xf2c1e8816307b1) (w 0x1c2e1ed820482c7 0xb4c16880130421 0x5423c820e8423 0x170a00ac35703fa)) (q (w 0x804198447983ae 0x4cc09a84248b87 0xdbc05783568e1b 0xdbe12f864c815f) (w 0x19362c684990635 0xf0a30dc2910c35 0x137c13e470f81c6 0x138226fc21b0b96))))) (q (q (q (q (w 0x97c32e47118426 0x1c4e38583f68cbb 0xe5a238c47109a1 0x87c1b140f181e2) (w 0xaec156421f8192 0x1c5610d82d886c7 0x167238bc05b0d15 0xd1a38cc35f047e)) (q (w 0x5cc05443e587ca 0x1bc610a86f08e37 0x7ca38ec0db0195 0x11841a383eb0756) (w 0x13ac21785c10b0e 0xa9c16943ab8b1a 0x1c8615382d08e3f 0x1382391c3690765))) (q (q (w 0xfda392c1ff046e 0x10b40e3472787ba 0x81413483bc8e53 0x1cae1d181b084d3) (w 0x3941f6868f080d 0xa3c183468f877a 0x134621084d08e5b 0x4da397c3ed0779)) (q (w 0x52209bc4330892 0xea0a4c0a5014e 0x1f418c403b84c6 0x10ce0cd854484c7) (w 0x112616c82bb0b41 0x1c7232bc657043a 0x17e238ec019023e 0x4ec0924731864a)))) (q (q (q (w 0x1cd607b81228e67 0xb4239bc04b04f9 0x16222f2c31d0bca 0xd622c4c13106d2) (w 0xda42c9c3eb0b26 0x1cee07080ce8e73 0xeb239ec1070781 0x120c142826f04ae)) (q (w 0xa1625484c5095e 0x6442ec82ff0a29 0x1b1e25686c68e7f 0x17f201bc109006d) (w 0xb623a0c0a30276 0x28c07b474386c6 0x1d1608085ab019e 0x9f23a3c5ab005e))) (q (q (w 0x27a305c6630c16 0x1dc10183130352 0x1840d080788cc7 0x1d26017810080c3) (w 0x7e43a5c077013d 0x1d3e06381868e9b 0x1d1412786630309 0xcc2d546638426)) (q (w 0x1d1613e827b0436 0xd7c1b280e10195 0x112622482da8197 0x16d4329826104f5) (w 0x1cfe39f853e8ea3 0x136a3a9c21b06c9 0x1ba406680a501ba 0x2d4056861289b7)))))) (q (q (q (q (q (w 0x1d5e0ab83ce8eab 0x4523acc4cb079d 0x55c0be475b888e 0x10fe21f81148ebb) (w 0xef4367823f05b1 0x8fc11c82d88ebf 0xb5c00d86448ec3 0xb74005464585b6)) (q (w 0xf541eb85c88ec7 0x6400d836487ab 0x1d9e18982d68ecb 0x1c460ff85b30e21) (w 0xd8210bc2170c51 0xb141fa462986f2 0x181e02386068ed3 0x17323b5c3510725))) (q (q (w 0x97c1274215842a 0x1dbe11c82268edb 0xf323b8c237044d 0xe0c1de477386a2) (w 0x1dde14484fc8eeb 0x14be29785310a75 0x48a298c62d086d 0x17e2316c1250ce2)) (q (w 0xfc31045f9854e 0x19c615e82ac8c43 0x3323bcc09509f5 0x14ea3bdc0190096) (w 0x1b6c111477d83c6 0x38c06e81228eff 0x1d263a481288f03 0x2a23c1c3a30e81)))) (q (q (q (w 0x7743bc47858342 0x199c38b804c8ef3 0x2402c81890242 0x1c5e0f284f68243) (w 0xc4c331829f0ca1 0x3740d480990bfa 0x6240638225023a 0x6f208ec105046e)) (q (w 0x47414fc09f05ee 0x476053818901ba 0x3da331c19f0151 0xb5c0418717023a) (w 0x164090805b05b6 0x1d4208ec7790012 0x8943a6864305de 0x48616d82d7046e))) (q (q (w 0x154409087390a9d 0x7742a680a90346 0x2ac041818b0816 0x81c16b82dd01ba) (w 0x624063805b05b6 0xa7a090c1f900b2 0x4940fc8121014e 0x62406e80830ef2)) (q (w 0x2402d82d700b2 0x1ddc1a3411d823a 0x1c5a090c40d0816 0x31c026411d823a) (w 0x1a2c3bd404d8c8a 0x62408e80dd009a 0x476004805b00b2 0x13ea14fc40b0e61))))) (q (q (q (q (w 0xaec189464383ba 0xda4144855a8c8b 0x12b424f8359068a 0x102c18c84970926) (w 0xbac2844493881a 0xc9424947318a5a 0xbc09287168927 0x474014864303f2)) (q (w 0x31c3288646823b 0x16b60ee85ac8e73 0x124a3a6c7610711 0xf0c27a850500fa) (w 0x140428180910352 0x894371876109f6 0x62405580c7023e 0xb64150805d040e))) (q (q (w 0xfc004804b05ae 0xa7a249c1dd011a 0x101a371c2a100fa 0xc4c08282c50586) (w 0xb6c02682370246 0x7dc27a80a90dc6 0x6a40cf81a503f2 0x1de427d85010122)) (q (w 0x774046803f0096 0x13608e849305ba 0x1340ee809909f5 0x5ac0c4404d8e2e) (w 0x1de42d681bd018a 0x124e0228126823b 0x69407180dd0b5a 0x79424984f68dc7)))) (q (q (q (w 0x134371811d03f2 0x4740628716823b 0x114080411d809a 0x4740d485ad018a) (w 0x1df2026c04d0006 0x78c27c411d83ba 0x9ba026c04d03c7 0x1140464493848e)) (q (w 0x1d4600d808c8dc7 0x7fc10182ad0ecd 0x1dde0d286628ecf 0x18423bdc2c30661) (w 0xd442a0477d81c6 0x1e260ef84fa8f0f 0xfd41fb823f0d69 0x1e2e101829c8d6b))) (q (q (w 0x3da3c6c2890689 0x28c3c081270056 0xeba3c0c0e301ba 0xde41df478f86d2) (w 0x1e4e336834e8f23 0x1a862e686a1080d 0xc6a3cac447091d 0x141124797848e)) (q (w 0xe2a3ccc2ad05b2 0x1e6e1f880e7047e 0xd823cec0ef0725 0xdfc102479f8702) (w 0x89c12f84e08f43 0x76c20347a38d3a 0x165420747a5865a 0x1f4326459586a2)))))))) (q (q (q (q (q (q (q (w 0x7416c464d83ca 0xb8c17385148f4f 0x146c17285688f53 0xbac28947a98f52) (w 0x1740ae45138aba 0xeec09247ab82de 0x21a3d6c23d070e 0x16c316802f0122)) (q (w 0x1ea428985628f5f 0x6142b1c1a90a27 0xb5c017808700b2 0x24404c808b024a) (w 0x144a3d4c7af05ba 0xb5c02c85ff0d76 0x17fe16e8099030a 0x1eac17586bb0a0d))) (q (q (w 0x2642ff8501030a 0xb743d481f909e6 0x154a2ffc64303c6 0x60a3d4c51105ca) (w 0x1342b147af82de 0x61401f86fe8ac7 0x1bfe04686e305ae 0x61c08f83fd03f5)) (q (w 0x144c35dc6bb011a 0x2642ff85630dfe 0x158e16e81e30c86 0x17fe09c81d703f5) (w 0x48a340c6810781 0x158c27b402b8056 0x1d122b1c77903ca 0xac09346ff8086)))) (q (q (q (w 0x1dbc3d6827c8057 0x7fc12785748e8b 0x1eb6101830e8ef3 0x16c33847b183fe) (w 0x9e013803a8ce3 0x1c7a01dc2950ee9 0xce4239471f866e 0x1b8619c86e088e7)) (q (w 0x1cfa392c23b0e49 0x105c3c6473f83d2 0x1bae00286ea8f1b 0x1bfa277c33909dd) (w 0x10442cb46ff8006 0x179619b85e48b2f 0x16221f2c41307c9 0xcec18b458983c2))) (q (q (w 0x16de20a85b6862f 0x1c82343c4150d0d 0xbec3244721866e 0x192619a878c85f7) (w 0x1afa3c6c04b0c15 0x10642c4433b8676 0x1afe31287448b13 0x93a3a2c1d109c9)) (q (w 0x31437447b38062 0x1ede01e808c8f6b 0x158c205807d0bf1 0x1ee61a883568bf3) (w 0x1cd23ddc39b0b91 0x1ef630080bd007e 0x1efe0cf81d503f5 0xe8c3dec7bd0152))))) (q (q (q (q (w 0x1f0e08280f68f83 0x6123e2c02f0119 0x1f0438b47c782da 0x1f2614081e30782) (w 0x1f0e091802b0f85 0x190a3e5c19f03f5 0x120c23947c98f92 0x1e3425785470f9b)) (q (w 0xb341b3876f06ae 0x141a883bf0a9a 0x153409380ab000e 0x49406380f7020a) (w 0x16b43e481dd024e 0xefa3e7c1e3000e 0xd5405583670f86 0x11fc255835106b6))) (q (q (w 0x82c3e4803d04e2 0x16b43e7804b0a8e 0x7742a6840d03ba 0x1dfe3bf836488ff) (w 0x1f3c025847f018e 0x78c00285ad059a 0x2340258646859b 0x61c02e8059018e)) (q (w 0xb342a4804d030a 0x16b40f181dd000a 0x3143e28008859b 0x18840f18125024e) (w 0x17f2166c5ad059a 0x49408284c90dca 0x41609380c70c02 0x1ddc23fc6790151)))) (q (q (q (w 0xb3408286010012 0xbc0f18127018a 0x191a082c08d024a 0x1340c2800900ba) (w 0x180602c815c8993 0x332082c1050e2d 0x18860c3815d000a 0x1f2616687bf03c5)) (q (w 0xa7426487ad0d75 0x6a404a80990116 0xefc36880c70712 0x1a04081810d0246) (w 0xfc022804b03c6 0xb343e480a9020a 0x88c06383648713 0x6a43e086d10e82))) (q (q (w 0x2a41c481fb009a 0x12c16681e30f92 0x61a082c105008a 0x1a060d28389817a) (w 0x1c5c16681e3020a 0xb3611282d8820b 0x1ad2351c1a30d45 0x1d060c386bb818e)) (q (w 0x2340c2816f0c01 0x1de63bc82268c03 0xcc20f47ad8f1a 0x1f2637a80a88f83) (w 0x1aec05e81750c69 0x6a43728717030e 0x5d60f181050c86 0x18b22fcc3250bf1)))))) (q (q (q (q (q (w 0x61c02c80c50bc6 0xb52026c04d030a 0x1b6c1c542d5881a 0x61c0d2838b86c2) (w 0x78c3218175020a 0x26409085008bc7 0x13742e086430ac6 0x158c205836907d6)) (q (w 0x5d428385030316 0x178c082804b0a0a 0x4860f18187024e 0x140a26ec1050a09) (w 0x178e0f18121018e 0x14022c9c40b0b25 0x1b6e32186358132 0x12bc2e083250685))) (q (q (w 0xda439b820706b2 0xa2428384fd09ea 0x103420586db0a06 0x31c05581750ac6) (w 0x190c04881e30242 0x41608285050502 0x1f14046804d0ef1 0x314063804b024a)) (q (w 0x1f143c681e30242 0x1322026c04b024a 0xa8c23a44c9800e 0x1234119800105a2) (w 0x12bc14280730906 0x82c2c9835905aa 0x159428a85550aba 0x103420585690afa)))) (q (q (q (w 0x140a000c04f0ac6 0xd1c24f84a90be6 0x13f2039c40d0816 0x158c03985030416) (w 0x31426480010a0e 0x26404a84dd009a 0x2ac0f180c70c86 0x13fc08281750242)) (q (w 0x48406380c50992 0x191a000c04d03c6 0x1ce06380c50e86 0x3f406a8167026d) (w 0x161c1d983ad07d6 0xf9425184a10c0a 0x794206840b068e 0x4de1b481dd0ac6))) (q (q (w 0x1cc11282010559 0x31c062855d0c8e 0x178c09b85068467 0x78c09081750466) (w 0x137408286430132 0x15a209bc001009a 0x1b416942338bf2 0x2841e380210842)) (q (w 0x3540b385110012 0xfac105820d01fa 0x162c1ab83b3075a 0x103420583690be6) (w 0x181424f84a9090a 0x140c25085870946 0x158c206840b068e 0x78c06380c50156))))) (q (q (q (q (w 0x5d409b82330a02 0x13740828121012a 0x43218099009a 0x149426480728003) (w 0x12a42f982070416 0x148c2938347093e 0x134000852d0a52 0x264048810509ba)) (q (w 0x5d42b1840d0816 0x31c06280ab0c86 0x79427b81e30242 0x13636a83748003) (w 0x22039c047042d 0x1bf2082c187018a 0x24427a807d064a 0x90c2b1840d0816))) (q (q (w 0xa2432184fd0ca2 0x48636d82810e2e 0x4de38b843b0001 0x78c0ee867709f5) (w 0x177a0b3c7170002 0x15720bac1050dbe 0x1b5c35d41dd8e3e 0x4f40c381850a0e)) (q (w 0x78c0b386430272 0x59e1d387170002 0xecc26284a90f71 0x4ac205857d0aca) (w 0x59c1f081210002 0x101c327873883cb 0x17e414f855f0542 0xec41b483990a52)))) (q (q (q (w 0xd1c25186050766 0x23403d803103ca 0x614055816f02da 0x67c048874f030e) (w 0x78c2b1840d0816 0x59c09080010256 0x1c5c01f80990006 0x1c5c09e81390152)) (q (w 0x19e4082403f8002 0x78c01f8137033e 0x91c18e403f8e2e 0xfe01f8642820b) (w 0x1412090c247072d 0x1c5c00086430282 0xafc16b4001807e 0xe601c810e807f))) (q (q (w 0x11d209bc36907cd 0xb0c1fb413d8e1a 0x640c3416787b6 0x8f411d83f883c7) (w 0x836153831683cb 0x7ea10bc15702fd 0x3bc08a4233828a 0x55c03e81c8850b)) (q (w 0x12ac3dc852901de 0xa14220844308b2 0x15ec1ab429f83ce 0x15040008351050a) (w 0x2cc2814285853e 0xa16142829f89f2 0x1920adc15b0305 0x13da032c17700ea))))))) (q (q (q (q (q (q (w 0x1c240ad4075850a 0x8320adc0050152 0x78c046417786a2 0x1d40ad80870012) (w 0xcb41bc83670256 0x8cc0a183f50706 0x1d62f081fb080e 0x2a426d815f00c9)) (q (w 0xcb403a8003000e 0xfd41fb838306f2 0x7ec0a1840702ce 0xfd2032c5e10466) (w 0x1960fd8065076e 0xd443ce84cd0799 0xde4373407582ae 0x8cc37c806482b7))) (q (q (w 0x11e4032c1fb0286 0xfd4202868282bf 0x1960af8065070a 0x1920afc2470aa9) (w 0x7dc03241678e56 0xe0c1f886a083c7 0x7e41df420d87de 0x78e03281e3041a)) (q (w 0xfcc1ed84030f25 0x8360f183a1060e 0xfbc1c181f70d41 0x78c1d08307041a) (w 0x138c0be41e380ca 0x79c1a880b30f3a 0xad425841f782ae 0x8bc06b837704ae)))) (q (q (q (w 0xd6c1cb83d1079a 0x3bc0fb811506ae 0x12e4256844506a2 0x5f422584cb089e) (w 0x8360f380b302ae 0xa720d8c1b100c9 0x1406781270096 0x24067802a8467)) (q (w 0x1e9404386e2850b 0x8cc36882850006 0xde420384f704ca 0xefc36883c107de) (w 0x78c03281b50352 0x59c0d881d70286 0xe607c8038836b 0x3e613f87b30119))) (q (q (w 0x10407c82d7044d 0x44414e80390006 0x1e941328331057a 0x1b441e0837907e2) (w 0x78c03283fb077e 0x59c0d881d70286 0xfbc1df4039836a 0x50c0eb8039080e)) (q (w 0xe603281670362 0xefc20381430e35 0x8342b640658d06 0x67c37380f98a8a) (w 0x59e0c583a70152 0x7dc3ce85f109d9 0x19ea0d8c35108ca 0x11942b2857f0bea))))) (q (q (q (q (w 0x16f400081b1036b 0x198c27b818b0dce 0xc940d8852883c7 0x7dc2b242338002) (w 0x67c37382330a7e 0x8ce27b818b0152 0x1592132c4130b21 0x7dc28641b18362)) (q (w 0x78c048823283ef 0xbac106854483c7 0x3e20fbc57f03ee 0xd840d881f704ca) (w 0x6cc0d280dd0002 0x62c1d384f703c6 0x24429640f988ca 0x11442e08341064a))) (q (q (w 0x1514000815702fa 0x6ce000875c8363 0x104c23280010b21 0x6c6232818b0362) (w 0x40d98453086d 0x78e20982eb0a1a 0x1c0410384930ab5 0x1e9c06741f786be)) (q (w 0x6cc227848103ee 0xb7428981e30a8a 0x2ac232818b0362 0x15540af826e8363) (w 0x57e1af8701040e 0xb7428987a7019e 0x11940af41e388ca 0x7de07b812482bf)))) (q (q (q (w 0x1572119c0030032 0xd7c0af82070e42 0x12340f18233019e 0x6cc22784510902) (w 0x2ac0d781b10a7e 0x1ddc3c087c30152 0x2641cc818b01f2 0xe8c0fc83c30502)) (q (w 0xefa032c03900ca 0x57e0fa80f98802 0x6c61758413067d 0xffc1df81430eed) (w 0x6ca0f1c15f00ca 0x6c428685170166 0x10dc2c684530b82 0x13dc00081670826))) (q (q (w 0x59e0c5833d08ca 0x2cc08a844d0365 0x429f856501de 0x6bc0b384e70a66) (w 0xa040f186e70152 0xef409581410286 0xc7c1ff8683077e 0xe40c5815f00ca)) (q (w 0x19407c81fa80cb 0xe64121839482bf 0x454055818682cf 0x3bc000845b088a) (w 0x6bc31e81c8835f 0x16ba0d7c0ef0002 0x104c21b84470f6e 0x6bc03d807d0a5a)))))) (q (q (q (q (q (w 0x6be000833d08ca 0x2cc0d8c75b086d 0x14b428f85290826 0x17c20f1c33d08ca) (w 0x116420781c902ae 0xcf42328441088a 0x2cc2b641f58002 0x1dac0da42338a8a)) (q (w 0x108425f8095073e 0xc640e3805303a6 0x116425a82450496 0x13a432686990932) (w 0x3411984130b1a 0x1f40fa85af022a 0x6bc37381e3064a 0xcf423283a701de))) (q (q (w 0x51409580390002 0x57c0a0863509ee 0x712029c0650122 0xf742f740658002) (w 0x57e1538756828b 0x6be31c85710a9d 0x6d620c84150add 0x19620e2c1930aed)) (q (w 0xba414341d3814e 0x7d61b8847483c7 0x2ea026c0d90099 0x2ee08a8117001a) (w 0x2ea008c0110171 0xe4a05cc423087a 0x10c09240bb8972 0x8ce1bc83f4822f)))) (q (q (q (w 0x10da05fc0bf0f3d 0x8e41de42458e52 0x90400f426f8ca6 0xa1e00c873a850b) (w 0x98a151c001085d 0xad41ec4263864a 0xc5e21e842285ab 0x10aa18cc40307e5)) (q (w 0xdda198c001064a 0xcfe1ab835b045e 0xd0600080ef0a61 0xf421b8c3db0c35) (w 0xbb216ac3cd05aa 0x1bb20fec1fd0922 0xbb61e083c3074a 0xf421bac0ef0385))) (q (q (w 0xac39a437786a2 0xe1c11f83f6872b 0x1aaa1d2c6f507ba 0x1b2c1cf40e781ce) (w 0xf6612b839e875b 0xe5a1f2c24304f1 0xf9e1a884e9096a 0x60e0b681710305)) (q (w 0x13da1f5c2470c4d 0x48c27b4403824e 0x4340838790880b 0xd0c1718506821b) (w 0x13f414485048877 0x1864219850c887b 0x186431f850e8867 0x112e17284f28887))))) (q (q (q (q (w 0x1392226c57909ed 0x168c1d9444f8262 0x140420d84fa88a3 0x11e606d86e688b7) (w 0x10ec242c32509e9 0x13e2248c58f0877 0x1532250c5070326 0x1522251c54708e6)) (q (w 0xfe2258c55d0836 0x106c28044bf8316 0x13360e884f48993 0x61a26ec07d0a45) (w 0x62c0c344e38186 0x4640f980ab09cf 0x14361bc83f889db 0x10ac24a82530635))) (q (q (w 0x43a129c32309d2 0x3840c3410f8396 0x14c6001822481c3 0x14ce20a81310389) (w 0x482227c419089d 0xa9c1e8455d81de 0x106c3a2456382ae 0x1fc04084208aef)) (q (w 0x1086192852080ff 0x1ee22bcc3a10d71 0xa441e0457b8166 0x162e0a181fa8aff) (w 0x163e28882eb0ab5 0x1c9a2c2c5850685 0xa242c145938346 0xcf41a183450b1e)))) (q (q (q (w 0x168e17285168b1f 0xb622dec2890b21 0x3bc0d845e18e32 0x178610d85e08bc7) (w 0x1274374801d09b5 0x17d60d284e28be3 0x183a2c5c1d70b15 0xedc02945f9885e)) (q (w 0x7543e5816f080e 0xb6c11b83128c1f 0xda42fc423785ae 0x189e10d85a08627) (w 0x18e6311803f07bd 0x172c1e0826109c1 0x74066463d8436 0x11461b484508c7f))) (q (q (w 0x1e2310c6210309 0xb942b046438582 0xb9429245618a32 0xb9427f45258a12) (w 0x3240c3464d89e6 0x1966020808c8c9f 0x71a0d7c111035d 0x40e441c78002)) (q (w 0x70e00081c28393 0x124a2d7c0010b5d 0xccc13144938672 0x78e19a81e284c7) (w 0x14ca199c4110f1d 0x434c433583ce 0x7160ef81c48a67 0x1d120efc0010489))))))))) (q (q (q (q (q (q (q (q (w 0x410b42458002 0x78e20981e2842f 0xdd2331c3390f2d 0x10540e243758002) (w 0x19de100878a838b 0x1a0e362801b0e85 0x434cc4850cf5 0xcf404a85130d43)) (q (w 0xe8c1e046ab8122 0x1a8604886a08d77 0xff606d83fd0dc9 0x6a427181870d6a) (w 0x42f146c58072 0x2a40eb81fb0256 0x1b140d481870156 0x5243e541d78d56))) (q (q (w 0x4440eb814983aa 0x1b620eac6ab0072 0x1c02c805d0d16 0x17142c741d782ba) (w 0x17c410d832504c6 0x1cc416c82d70542 0x25404886a105ba 0x3820fdc11103aa)) (q (w 0x7ec029874d034a 0x1dec16c40e183aa 0x2a4307835d0ece 0x6142c5818708fe) (w 0x14c2fa80950122 0xb6432282da88ff 0x67c0eb818906ba 0x14c375876108fe)))) (q (q (q (w 0xcf408881fb01c2 0x1882070c09503aa 0x140eb86b507fa 0x6a40c3818502ba) (w 0x44407080390292 0x52631a80e183aa 0xe2a0eac07d0a51 0x1d3c27b41d7818e)) (q (w 0x5260a484f683f7 0x6960eb81a50e9d 0x159c2b2857d0f71 0x434c850083af) (w 0x24404c80950a26 0xc4c0c585fe87fb 0x1a6223fc5650152 0xdcc1ea45138122))) (q (q (w 0x17fc0c585f907d2 0x96414680a901f6 0x96623f867b0b22 0x144c0c380ab03ad) (w 0x9640cf84eb0956 0x52434080010a0e 0x2ac2f9419f8a0a 0xb640c381d7840e)) (q (w 0xbac16e84f3034e 0x140c00084eb0956 0xd5212cc3fd033e 0xd4427584ab0016) (w 0x9642b2857d0002 0x141c1fe819f05ba 0x19242e2866284b3 0x1652175c07d064a))))) (q (q (q (q (w 0xb640c382070156 0x15ac2c18001034e 0xff40cf825905ba 0x1e0c3de419f8132) (w 0x67e0cf81490282 0x6960cf81a50291 0x26402e8677046d 0x69c13982230312)) (q (w 0x61c35d801b0012 0x2a41b2802b024e 0x5240a080c70f7e 0x69402985f506f6) (w 0x66c2c4402b833e 0x62402e86e880a7 0x52621f81f08283 0xb8c0cfc2d709fd))) (q (q (w 0x3fc19941a585ba 0x11d4386842509ca 0x165c0cc81970572 0xa3421784c50626) (w 0x3fe132867b0516 0x69416c81d70281 0x3fc16e82e309fe 0x140c27584ab09f6)) (q (w 0x151a07fc0010056 0x3fc2824105820a 0x58409e40ff8a0e 0x94c032828d0566) (w 0xcc413181ef0cf6 0x744192857700fa 0x163424c842f08c2 0xaec166413d8002)))) (q (q (q (w 0xdda0b0c2ad0402 0x16542a64197854e 0x7cc09585f68333 0x136a0ccc199094e) (w 0x58432341a7800e 0x69e25281a682c3 0x7c09d878500f1 0x130c10241d7824a)) (q (w 0x3bc12583e68403 0x4c115846d083a 0x136c027871f0e42 0xc8c190858d091a) (w 0x10bc24f83470686 0xac27f84f70b5a 0x204124831c8447 0x11b421c841d0422))) (q (q (w 0x1c7c39080130456 0x88c00482a7009e 0x163424c848d09fe 0xc8c1908347034e) (w 0x16b4217849f0686 0xbcc10040818056 0xe8c20086b68447 0x8dc04f82030ca6)) (q (w 0x191c02a87250446 0x2424e866705ae 0x3fc0d3833d0102 0xd1c1408343063e) (w 0xac2d6842f093e 0xb642f881a48103 0x20416e82e309fe 0x1c434385468103)))))) (q (q (q (q (q (w 0x13bc02781790bbe 0x88e38f87210026 0x88c2a6868700e1 0x4c115846d0862) (w 0xa040bc871f0e42 0xc841918009009e 0x164423084d7091a 0x3fc217858d0cf6)) (q (w 0x20427f82e30002 0x412027c02b034e 0x151c15082470382 0xac1a885df0c8e) (w 0x13ac304858d0932 0x1c600084e9096a 0x62c3a6862f03e5 0x1740a08185017a))) (q (q (w 0x88e00085df0c8e 0xa0411180710a99 0x4217859108c2 0x13c07f802b0012) (w 0x802038c1a70102 0x662040c2030522 0x2ac1ae818b0002 0x1740a08207030a)) (q (w 0xb740d282d90552 0xac027800900e2 0x136a027c0ff034e 0x1740c24071893a) (w 0x69e21d84fe8333 0xa040d3868d02c1 0x42178591093e 0x13c2e3804f010e)))) (q (q (q (w 0xb040eb809e834f 0x21415680bd0aea 0x136c0188029005e 0x240d286e902c2) (w 0xb8c27f82dd067a 0xac07f804f034e 0x13fc0008490834f 0x6143a582d683af)) (q (w 0x75c041805b00b2 0x13c0d3833d0106 0xa420f404f8056 0x13c28340298062) (w 0x75e0498086834f 0x1192111c33709fd 0x8de002800303ae 0x62422b815106e9))) (q (q (w 0x5240f880ab08c2 0x526077840d0812 0x8dc04641f183a2 0x94e19c8556846f) (w 0x156212cc0050d05 0x96411b42658672 0x17341a742378446 0x222139c46504b3)) (q (w 0x7c4296406780ce 0xae626681ee8567 0x1194383866104e5 0xb3604c84648583) (w 0xbce0f884770a15 0xbcc28480530a39 0xace159853880a7 0x5262c081490a69))))) (q (q (q (q (w 0x14c29581f10a6d 0x54431d82b30292 0xb5c16e82370cce 0x177c24e80970126) (w 0x88c16684fb08ca 0x74c0a781f680a7 0x62417c804b017a 0x16436f82d70cce)) (q (w 0xb34232805300b6 0x14e11182370012 0x192c02982f70581 0x101a029c4650446) (w 0x41c156810b057e 0xd2c31682d7029e 0x136c3288625069a 0x23404c8031005e))) (q (q (w 0x88c02980070082 0xae2017c23708ca 0x1872029c40d0812 0x12a41b483590ec6) (w 0x526231858708c2 0xd3c0f8c3fb07e5 0xb6411282350472 0x14c0a4866b05ee)) (q (w 0x13ec129866f08ca 0x62c04c80ab0126 0x58402e81990312 0xbc33782650c8e) (w 0x802017c23708ca 0xbdc029c2ef05ea 0x119414b8273052e 0x88c232864b00bb)))) (q (q (q (w 0x6263378149805e 0xbc34f8053069d 0x1d7a029c18908ca 0x14c23285cd07fe) (w 0x196a029c189005e 0x14c14d8299044a 0x119401781490312 0x74c0cc402f846e)) (q (w 0x2404c82db028e 0x1d4c34980c70c7a 0xbdc17c82f50b3a 0x86c13e802d0e2a) (w 0xbc11b84650b96 0x196a029c6690446 0x1194334828f0436 0x138a017c053005e))) (q (q (w 0xbc111405381ce 0x98438e83c0805f 0x172c3a9862709be 0x84c2e640e78bc2) (w 0x62615e82d68293 0x140a0e9c2cd09f5 0x7cc23185870c3a 0x7de20684090c76)) (q (w 0x1cdc10e87470bbd 0x141a109c02f0096 0x10cc282821303ee 0x26407384fb00ba) (w 0x9cc16e82f905de 0x88c334802f08ca 0x39e001824e80bb 0x174232864b0cd1))))))) (q (q (q (q (q (q (w 0x1bca02ec33709fe 0xbec13941f786f2 0x17423283490cd2 0x88a109c33709fe) (w 0x119402e82130d3e 0x84e04b846480bb 0x101a10ec07d098d 0x87427a42378d2a)) (q (w 0xbc27c84650126 0x74c01782130866 0xbdc38a8668805f 0x197a0e9c02f08ca) (w 0xa5c14981d3007e 0xbc23282f70cc2 0xbe111805d0cd2 0x110c29d403f885e))) (q (q (w 0x89400d82d880bb 0x13c200dc08d05b2 0x4ec27b41d3805e 0x8761c286f68427) (w 0xa8a111c1ad0309 0x10542ad4253805e 0x6d42a742658a8e 0x14c416c41b58bda)) (q (w 0x170a00dc01b010e 0x106c2a7408783fe 0x16a42a74273882e 0xa8e21981f28527) (w 0x13ea159c02f09c9 0x26c0dd42a38546 0xae601784ea8137 0x13ec160c4150a0d)))) (q (q (q (w 0xbce017867c859b 0xd1a168c02f05a1 0xbc1a142f9805e 0xc6e017831a8667) (w 0xb4a19bc02f0689 0xbc18e42d3805e 0x9c60178270863b 0x10da19cc02f0cf5)) (q (w 0xbc2744343805e 0xd1e017858c868b 0x14ca1a4c02f081d 0xbc369434b805e) (w 0x846017821086b3 0x16521aec02f0b21 0xbc1224373805e 0xdde017842a848b))) (q (q (w 0x712032c02f00c9 0xbc1a041c5805e 0xcc601783308683 0x6c21bdc02f07cd) (w 0xbc0ef41b1805e 0xf56017858483bf 0x113a19ac02f0669 0xbc07043e7805e)) (q (w 0xc4e017831281c3 0x13a015c02f0055 0xbc082404f805e 0x3fe01780fe820b) (w 0xeaa1f4c02f0b79 0xbc22843ab805e 0x4f6017813c87fb 0xb4a017c02f034d))))) (q (q (q (q (w 0x1db20d3c40b0ba6 0xb4e3d1869d0006 0x492200c019019d 0x6da143c123050e) (w 0xa642bc440982e6 0x10361d186b88533 0x8741ed80a90cda 0x1bd414c83070d62)) (q (w 0xcdc12d83b0881f 0x96e145849f098a 0xa0e1418323066d 0x452145c761070d) (w 0xe8c39e442b81a6 0x10c61ed86b0885f 0x10de002849d0c8d 0x13b205cc42b0171))) (q (q (w 0xf9a215c469088e 0x3bc1a543e783c2 0xbe423e82708877 0x1da410242718512) (w 0xe041b086f101ba 0x13e0278550887f 0xbca221c2970819 0xa9c18e42f3854e)) (q (w 0x18dc32585cc889f 0xfcc0a280a888a3 0x114422d41458746 0x159c20c854a88a3) (w 0x52416c427384e6 0x11441398661069e 0x6d438a87068293 0x1534106853a88af)))) (q (q (q (w 0x114422b44638992 0x83429f41498292 0xbdc22d420d8aca 0x47c1b244518292) (w 0x10bc311840688af 0x115c232c147014e 0xe841e083bd06fa 0x1734102821b0c4e)) (q (w 0xa5c17782f50402 0x52422885ef036a 0x11461ed83f28293 0x3dc00180430f81) (w 0x106c2a6404381ea 0x40c20340f58aca 0x85427044778746 0x3bc0558404842b))) (q (q (w 0x10b425681c706ae 0x1f4131849b092e 0x152c29082a706a2 0x13ec14b84c8838f) (w 0x10161c2870e86af 0xf0c1d083830d79 0x1b0a23ec3c10d0a 0xb4c203447f885e)) (q (w 0xe0c1bc83b707de 0x5141de42d388fa 0x10140a4847f05a6 0xc620a2c2cd06ae) (w 0x18dc2e6803b0706 0xfe20a2c2cd028a 0xeb403a43b7876e 0x106c29f818f031a)))))) (q (q (q (q (q (w 0xd44315856280eb 0x118c07780750a76 0x3ec09d84f70c42 0xfdc1e983dd0152) (w 0x97c1a784b101ea 0x90c348824f04a2 0x1ae41de869d070a 0x11f40a283b70076)) (q (w 0xf840a483a706ae 0x10642824075859a 0x1d627d8075028b 0x9462f7840508fd) (w 0x13da12fc72500e9 0xdc1e043578252 0xc441d0826b013a 0x72201bc5cd040a))) (q (q (w 0x17c03e80ef02a2 0x12c216852109ee 0x1c8424780930116 0xdc15d82c70582) (w 0x81c03a82dd000e 0xa5c12f827b0cca 0x173c0a484ff0bde 0x17bc14b869b04f6)) (q (w 0x1a7414c8204806f 0xd8204ec2970602 0xb14119860d023e 0x1ae420683a1040a) (w 0x1a7413d847d06f2 0x52403a825f006e 0xaee1bc835e84d7 0x44429f841b0b75)))) (q (q (q (w 0xe9c0d1815b0366 0xb060c5835307c2 0x2a41d1810d080d 0x2ac24784530582) (w 0x81c21f83610e42 0xb741bc82330576 0xa442b981490962 0xaee03a861b058a)) (q (w 0x118c160c1910a7d 0x14542ed84f70c42 0xd9c1f881c70836 0x1e940e58107077e) (w 0x28c1d18477080e 0xf841d3825f014e 0x1d416281490962 0x4c26843b781ea))) (q (q (w 0x614160820c8027 0x106c28a85db09ee 0x5b40ec8043038e 0xeec05484070396) (w 0xfd41b38385076a 0x3d425883e1074e 0x2a407180f8838f 0x68c06740e382e2)) (q (w 0x1f0c09280a90032 0x1a8c23140f98f02 0xee402180f909ee 0x62c1f880e3080e) (w 0xf841d383b7038e 0xb14148830d0ae6 0x27413582bb0c36 0xdc0a4807504be))))) (q (q (q (q (w 0x10e2e88272806f 0x15c42d787950e41 0x81c01e865109ee 0x10642a4827704f6) (w 0xc0402182dd0292 0x9cc12f81b500ea 0xde01b8505006e 0xa441d0868f08f9)) (q (w 0x177a021c0750292 0x1cdc10385e500f6 0x20434b409d85ba 0x5242f781b5052e) (w 0x27207cc03704be 0x13fc121809d854e 0x10c0a48075006e 0x1d4183825f06de))) (q (q (w 0x1064282803701f2 0x1d418085d109f6 0x4a106c0f904be 0x1c7c390816300da) (w 0x4e15384890c12 0x101c0e383f101c5 0x4c25b83910732 0x145401083b706a2)) (q (w 0xac41628305049e 0x90c16e859f0522 0x12c413980f9082a 0xdc1b780f50292) (w 0x13ec20d825f00ea 0x2740214013841a 0xdbc0098691049e 0x3e410682730962)))) (q (q (q (w 0x90c12f80750292 0x22404f4013806e 0xb14163823304a2 0x93c102830d0062) (w 0x10341b783a1004e 0x17bc13982bb0d72 0x4c01b825f00ea 0x14b420a85208043)) (q (w 0x1794013c07d0126 0x9f410384ff054e 0x93c0da802d052e 0xb740a482030602) (w 0x8401b824300ea 0xdf423283c0805b 0x182a018c1b5077a 0x9c2f2820708ae))) (q (q (w 0xf0401884ff054e 0xc241b78261049a 0x5240da8311052e 0x90c12f807505ba) (w 0xb40108013006e 0x176c33c80ca8087 0x1b605380f7029e 0x464220845906e9)) (q (w 0x13dc02f81af02a2 0x41c03485db0116 0x1b4054810303b6 0x2ac00484070396) (w 0xd941f6879b0702 0xf413a876506be 0xb4155830b0816 0xa6412682610292)))))))) (q (q (q (q (q (q (q (w 0x8401b8075060e 0x148202fc0430026 0x1792034c52b0832 0x1a2036c2a700fa) (w 0x1684103806d0126 0xb74183829900be 0x4c01b824300ea 0x52427f8043005a)) (q (w 0x97c01b836f0042 0x17ac2a4401380ea 0x1dc407387028043 0x122a016c4e10dde) (w 0xcec37083990d8e 0x99201bc3510416 0x10e22d8013060e 0x153420a83070ad9))) (q (q (w 0xd3422d405f88b6 0x143c037853a80d3 0x146c037854480db 0xc72036c06d082a) (w 0x91c2438495004e 0xbbc01082a70086 0x1d622d83010406 0x12e408a861507d5)) (q (w 0xc7424d8497088e 0x31c27b802701de 0x1b410383650156 0x1b8438f872100be) (w 0x8412382a700ea 0xbbc18083030086 0x116c16e840b0406 0x444018402780d2)))) (q (q (q (w 0x5cc3d7403180d2 0x10e0638183080e 0x13e427d81c50a0d 0x176219805c80db) (w 0x4ec054804300d9 0x4ac072803109ee 0xc603483c1077a 0x81432a823f0de5)) (q (w 0xca41d080308087 0x9c22d80130086 0x17c01b80208063 0xc410081ff05ea) (w 0x116c013806905ba 0xc1c010c01304ca 0x6440f6402788b6 0x6142a685170a82))) (q (q (w 0x75418e849b08d2 0xa9c12381d902da 0x4c20585570152 0x55c0d340318396) (w 0x1f1c29e806f0322 0xdc2a38511054e 0x10bc01880a90026 0x3941f683f1080e)) (q (w 0xe841e083bd0256 0x13fc01381f70652 0x4c01082f70616 0x86034845b05ba) (w 0x84013c14509f5 0xc62dc84f68043 0x96201bc7990555 0x1e4a021c383076a))))) (q (q (q (q (w 0x8401380430632 0x116c021845108b6 0x1e4a021c021004e 0x9c22d83fb08a2) (w 0x17e01083f30042 0x6c03182af0595 0xd543e684ae8037 0x13fc28183510416)) (q (w 0xa040b8801b0bf6 0xd3c3c98407012e 0x24c00983f70b9a 0x179c1bc838306ce) (w 0x9c22d804300be 0x13f200dc2cd0042 0x2a2009c01b0026 0xf7427e861b081a))) (q (q (w 0x6e35884310d52 0x1be2010c03f0db9 0xfe41f983a3080a 0xe1426a4027877a) (w 0x13640134043804e 0xf6c0c4840680bf 0x9ec348824d040a 0x17c21780090082)) (q (w 0x10601383830086 0x61c24e82d705a5 0x16ba031c3c10c3e 0xb5c32e827b007a) (w 0xe0c1f782d3080e 0xd2422283c10256 0x55c2a040698026 0xa841e583cf06a2)))) (q (q (q (w 0xf4c13e876f05ae 0xae4304806907ee 0xd2422285af007a 0x104031852f09ee) (w 0x17c21780270276 0x4c02183c10256 0x140c1a883548083 0xf413e820700c7)) (q (w 0xd2425584450b5e 0x4c29784f70572 0x4ec095802706ce 0x10e021805f0782) (w 0x1c1421782d30309 0x104002804302ba 0x18a020c02700be 0x138410382b90956))) (q (q (w 0xe8408e83670026 0x1041ee83f70346 0x12c0804043804e 0x10c1e081470dfe) (w 0xe141698705019e 0xfdc0b881a3014e 0x6c013804107ba 0x170419b85008037)) (q (w 0x4c27d81ef08ce 0x152c23d8526804f 0x10e1bb80418026 0x186c19683db046d) (w 0xfc230405f852a 0x7bc210406383de 0x76c01380130082 0x47401f84610152)))))) (q (q (q (q (q (w 0xa040b881cb0026 0xc7c02140278316 0x62c013823700be 0xdc423083f70ce6) (w 0xa5c1408013007e 0xc3054027823a 0x2a43d2809e8087 0x1a600286e880bf)) (q (w 0x6b40d1821d00bd 0x1a5414a829707ee 0x6e00d8371004e 0x66c288402789fa) (w 0x1abc11a835e80bf 0x1d6302834880db 0xd12044c1310041 0x10241fc408b8eb2))) (q (q (w 0x12e41a4409d87e6 0x49420081228197 0x38e14482f8819f 0xcfa072c3250635) (w 0x120c1a340e782f6 0x3e6153810481eb 0x46615382470639 0x11d2091c6a50a99)) (q (w 0x11ca092c2df05c2 0x1f4072414581ea 0x32e065839681cb 0x52605183a30bf9) (w 0x4520a7c1570695 0x10f428041638262 0x155c0cb855282db 0x5ce1a8856482e3)))) (q (q (q (w 0x5ee330872d0e0d 0x1d628280750765 0x159a0c1c7730a05 0xafc15641898ac2) (w 0xc3a0d3c36307ee 0x1a1416286030cda 0xfe20dac2330a1a 0xc01441c7860e)) (q (w 0x72e06384f68053 0x2f40b785ff0151 0x6a40c381850e82 0x2f41ca416f8056) (w 0x97413e41a98152 0x38431a41d984fe 0x18d2070c16f09ee 0x3860708505082e))) (q (q (w 0x336066863f0d65 0x5be28384130a01 0x31427b402b8056 0x9b4377801a83db) (w 0x9e01c80268037 0x1692100c0990025 0x105c07141e783ce 0x836180845081c7)) (q (w 0x11ea10ec41704b5 0x7840b142358002 0x13e009804e82c7 0x10a211bc04b0f59) (w 0x10441fe42518832 0x97620d83aa84b7 0xc4a0f0c1e10855 0x105c138425f8822))))) (q (q (q (q (w 0x9960d183a484c3 0x4f2135c41707d1 0xf24090413d8836 0x2640154271863a) (w 0x9ce20b85008057 0x38205ec0bd09ed 0x1402015c02b0072 0xa9c04540e186ba)) (q (w 0x9de06d86a684eb 0x27a14ac20b05a1 0x15cc13442998106 0x90403c42698586) (w 0xaae1ff83bc8483 0xabe11e83bb070d 0x2741b3801300e9 0xfbc3a74075823a))) (q (q (w 0x128a04ec0a3055e 0x41a480210902 0xdc33f811d89fe 0x2741fc85b90316) (w 0x4c0a5809700ea 0x7fc14080a30256 0x29c203820307be 0x41c085834f051e)) (q (w 0x1c2c2cd40758132 0xa8a04ec0a3047a 0x11a40098001012e 0x4ac09c80130686) (w 0x101c03a809d041a 0x41c085834f0002 0x4e404c814a8273 0x7e404b81b68273)))) (q (q (q (w 0x29c09c83df038e 0xd3c03a809d0146 0x4e6083810b080e 0x71c2d9818b0239) (w 0x29c1ef82050cc2 0x154208ec0130502 0x842a7854d026e 0xfe009803f09ae)) (q (w 0x153c2a687230aa1 0xdac3dd41378026 0x6de1d983b106da 0x15b4212839b03e9) (w 0xecc1d881b701b2 0x4dc15981650a0a 0x41a48605007e 0x16e408e82b1041a))) (q (q (w 0x4e401580130296 0x3ec0958075013a 0xd3c140840707a6 0xa8a01fc1070216) (w 0x11a404b81bd0c42 0x16b405180a70686 0x18e435740758026 0xa6c14b820d00ea)) (q (w 0x1e4c1dd813b0286 0x101c053812b007e 0xfe083810b069e 0xfc19483270f41) (w 0xbcc27084dc80eb 0xcac18f82010002 0x140a04ec03f0652 0xabc1b3809d02ee))))))) (q (q (q (q (q (q (w 0xc7c03a85cd0472 0x13fa03ac03f0146 0x173411c807505b2 0xfe01f81f1007e) (w 0x1d629181d10a8d 0x27600981d301f1 0x148200ac01506a9 0x6540cd851f0056)) (q (w 0x1f40e881de81b3 0x3ee242833881f3 0x11d206cc0d90a11 0xb8c1ae410b845a) (w 0x16ac00e8042823b 0x79a021c04b0252 0x1a3432c413781de 0x1e4406d815a8273))) (q (q (w 0x3a414240db8c52 0x50e0d6818681d3 0x820a5c02b09f5 0x18ec01041778256) (w 0x3140018100832b 0xb2410240498092 0xc3403c81e507ee 0x1240d680cd03b2)) (q (w 0x7406080c90032 0x65200bc143002e 0x660c5802b0026 0x11c03486010d69) (w 0x4024814b0032 0x14141bc821e8033 0x193c0c582508183 0x52c098821f06ce)))) (q (q (q (w 0x316000804909ee 0x30406282810c0d 0x31600287b48183 0x1400181d70c81) (w 0x9f400e80688193 0x1bbc3824069808e 0x1402066c0690522 0x33400b80e10c9a)) (q (w 0x4c00080690502 0x30400c80c90056 0x7bc095810e802f 0x1f4227401983e6) (w 0x7641024069848e 0x168c2b240c18436 0x31c375877e8193 0x40c0868286819b))) (q (q (w 0x10341bc806c81c3 0x43e0b585d48207 0x52e13f80330c15 0x14820b5c1ff0985) (w 0x6bc2d741b780fa 0x55415283d083a7 0x12ec25e841d08de 0x35c1d4839f075a)) (q (w 0x8bc011800f01fa 0x111c3dc811b0362 0x132c1a484ad0686 0xd440658257068a) (w 0x8e08f84f6801f 0x124a080c10109ed 0xc8c23640f581ea 0x9cc282411b8642))))) (q (q (q (q (w 0x5562428332823f 0x1be28a806f03b9 0xf920b7c03902dd 0x1eac16b41d7840e) (w 0x77614b827a83b3 0x29c051809b0b15 0x4a04dc0390056 0xd82009c20102de)) (q (w 0x4c08f416f88f2 0xca410a40138402 0x48e091854e823f 0xeba0efc01303e5) (w 0x4c0f741e58026 0x7be00983b283cf 0xce20f8c0130b7d 0x4c1a141f38026))) (q (q (w 0x7e600982b883eb 0xd1a100c0130689 0x4c1a442038026 0x85600984ee841b) (w 0xd7210fc01304a5 0x4c1b9422f8026 0x8f600982448473 0x192122c01306ed)) (q (w 0x4c1a040658026 0x94e00982b284a3 0xdea12bc0130661 0x4c0d842738026) (w 0x9fe00983d48363 0xba07fc01301fd 0x4c141402f8026 0xa1600982f28507)))) (q (q (q (w 0x782010c0130041 0x4c0a741e18026 0x8d60098234829f 0x512065c0130195) (w 0x4c04541458026 0x3ee00980fa8117 0x18a07cc01301f1 0x4c21d40638026)) (q (w 0x5de0098176850f 0x652044c0130111 0x4c13a41958026 0x66009801884eb) (w 0x3a08ec0130239 0x4c07a400f8026 0x4e009815481eb 0x1e20aac4a109f5))) (q (q (w 0x60402a800501be 0x88c17f81d881bf 0x9020c0c1ad0bae 0xfe40ae80df00aa) (w 0x48206fc1ad0b26 0x91c138412186a2 0x90604284a483b3 0x2ea123c4330041)) (q (w 0xb5a05dc20d06a2 0x8e42944037806e 0xdd40b4808a8473 0x5a60fa842d02a6) (w 0x98e2b482630a59 0x992138c3690f71 0x15cc20340a5814a 0x15342bd853a84cb)))))) (q (q (q (q (q (w 0xa6e0ab8286851f 0x13da142c07d0509 0x1cbc2034045808a 0x162c04a81ba8547) (w 0x13ec0c580188377 0xf14308810907f2 0x28c05382450502 0x660fa84690706)) (q (w 0xe8c1e284bf02ed 0xaac20341098706 0x1e940ed823f0476 0x5de05386230746) (w 0xf6c33682a30f25 0x76c1d1832b080e 0x111c09b85648477 0x13dc37381f5045e))) (q (q (w 0x1a24140812b0276 0x5e416e83ed0546 0xf6c01c87890146 0xda11fc3a3080e) (w 0x55c13a42a38b66 0x9b415184ff054b 0x1e4409d815a8547 0x57c27f42ab8146)) (q (w 0x7e43ba8609006e 0x9c13682ab0546 0x101c1e983db047e 0xe8c01c878902f2) (w 0x152a01bc23b03b6 0xe41d181090032 0x8ec01c8789065a 0x140200cc037063e)))) (q (q (q (w 0x64140831f048a 0xdc11d80390f12 0x7cc244806e8033 0x1bbc18684ff03f2) (w 0xc7c197801905ba 0xe43c4823b006e 0x1b3201bc1770033 0x1be1d1832d0d9e)) (q (w 0xf4c04d87890549 0xe8c0ed806f080e 0xf7c15f8037033e 0x1bc2038019014e) (w 0x15b201bc3a303b6 0x4dc2a6406f826e 0x7d4223806f038a 0x1e0c0a484f70256))) (q (q (w 0x6404d8789006e 0x5e401c81ba8033 0xb5a01bc0a3014e 0x1be11080e90c86) (w 0xab402b80e900f1 0x1be16b822100de 0x7d4234822f0081 0xefc140806f05ba)) (q (w 0x641d181490782 0x28c0bc81b90f12 0x102037c0a7006e 0xb740fa846901f6) (w 0x19c43a886c080f3 0xb6415e82ad00ae 0x101c043807905ae 0x25c31c806f020e))))) (q (q (q (w 0x6e43c480190746 0xdc0518179014e 0x8d42db852c80af 0x7cc11784210502) (w 0x98a037c1f508d2 0x85c03782e3059e 0x11a422984950082 0x13fc3c481f50402)) (q (w 0xdc00c83a3012e 0x5e401b815500ae 0x148c0e880628083 0x1f414d40578a8e) (w 0x4ec12384f70a42 0x1be3c481790256 0x2ac1b2820701e9 0x114c0bc805d0366))) (q (q (w 0x1e6140878903ea 0x1e402b8297013d 0xe8c03781490782 0x10402e87890032) (w 0x45a020c03702f2 0x4840ea405d81e6 0x1e24106814f0972 0x9c1f6826480df)) (q (w 0x33c07080eb00de 0xaac01b80190146 0xefc1e081790082 0x12ac2bd406f8746) (w 0x13dc14d81f903aa 0x641df836700de 0x10415580370f12 0x37c1790746)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,63),(5,14497275975),(7,32947028933567490736603174),(8,10847144907794660253719),(9,193524516266072),(10,7261360160768925175141195976376392),(11,136903090692231),(12,132502762266679),(13,9187564034428946186432),(16,35738289111088),(17,97317987409966),(19,136905372663886),(20,1035945575932190859),(21,1581239),(22,9187514495932623872204),(23,1117019163707097185),(24,127558852468782),(26,923333041904107668),(27,132504104575031),(28,16712081601),(29,1121528814205788361),(31,1121520016770343085),(32,136355616497719),(33,1035941725963935914),(34,9597673518),(36,113811735830663),(38,36271648864101102483046444),(39,74961887183172657987985472),(41,15503646889),(43,7600923335263932366904),(46,932341891634405515),(47,7600743172037384085561),(48,7969952807180618113160),(49,35738289143864),(50,4026941466),(51,4462655056206179551408873255616652),(52,190221350723613),(54,1044962121505972430),(55,132502963724343),(56,1035943925054292102),(57,132505044328583),(58,927847086824210493),(63,27179311110),(64,9150670554527864299720),(68,508942496181977135),(69,63777177845810),(78,7600923297329841684506),(80,222104838832168),(82,1121528264047124661),(87,13208413748962376736809),(92,50180425800181940729301195231133532202),(93,59380540620842),(94,100616656707630),(95,136904701239465),(96,8523364152535823220878),(98,12282355847),(100,8486511163792654278743),(101,53881036324906),(102,1040449175492681903),(108,702645112874147868),(109,9187564045975428710574),(111,9187451426844196528281),(113,1585329197751664719),(114,190222021771293),(115,59822521210098784730594229708680224808),(120,199018181902347),(122,43985767284798),(124,4362420253),(125,85768417247294),(127,1117024664419754081),(128,91268995694638),(129,9187564043225508987053),(130,12766074746088867758106),(133,1837517581872365639),(134,1121528813870096557),(135,1040433231030558895),(140,190221350723610),(141,213311766110280),(142,544988887064903742),(143,1040455223813472463),(144,199018517487658),(145,886437612163876186140134916160),(146,1837521980254511180),(155,1360143716006101039),(156,13960339595),(158,62128917061661),(160,14161469606),(161,136901479940249),(162,463918595744325694),(165,932353986262294670),(166,126456722907200),(167,3691331610),(173,9187564043223361241256),(175,203417436479543),(176,1035946125620822150),(177,11142342363015744405542),(179,199027511091242),(180,45084137922607),(181,1117025214175772877),(182,131956429406289),(183,1044962119358226606),(184,13651626560120932646962),(185,126458870390880),(186,932346290217803914),(189,9187559539076864024783),(192,136903627563161),(193,203425087127602),(196,8855446079355061403737),(202,1080959572443119672),(203,203416564064306),(204,116010826260627),(210,115456841883737),(211,136903359135890),(212,824257699667894444),(215,131954280636463),(216,279249568330498086),(217,170428060852262),(218,75264524642103368145567896),(219,105563585773595),(224,13652220971491749609499),(225,172627352502314),(226,66524816007216),(227,1121523865665241272),(228,172626681348122),(229,127005875298350),(233,1360219041746509838),(234,126454307012635),(235,936862531476611143),(236,13357000998270917754906),(238,1085491219147604110),(239,1441187619047669808),(240,15975704562301630013454),(241,1585333595798102089),(242,1657386792527921200),(243,1441187619047702584),(246,100616522227758),(247,1657386792259289136),(248,175926223011888),(249,53332488683582),(250,3539006),(251,9187564043225710379214),(252,3440702),(253,127005942538286),(254,36271058496239748084465688),(256,3407934),(257,3506238),(262,3473470),(264,846849518089030855946956030024),(265,132503030833198),(266,463919145969901630),(267,170428060852246),(268,136904701567177),(270,1855545175393804336),(271,413),(273,136901480038553),(279,53332220182590),(281,1121530463808970936),(282,175926222979101),(283,8486466158037849686150),(284,8486204873935331573788),(286,4362469405),(288,11745337483),(290,53332488618046),(296,4026941487),(297,35738289143856),(298,199018182058061),(299,6510215197),(300,123709555343560),(301,4464621029225822404656),(302,36574175444400737622671416),(303,4464621029226359275576),(304,4169401058206027399182),(307,132506722082992),(308,1085495068377948360),(309,508960090113040446),(311,9150670557827942711495),(312,1612355194636263462),(313,56629815394346),(314,63777513390130),(315,12282372265),(319,1585403418477600860),(321,193520556695629),(322,50583373856797),(323,3355828250),(325,1080992019110355112),(327,108207347222574408523055151),(329,1080969474155085885),(330,12618036865563303231567),(332,1008911880050376851),(333,3691372570),(335,126456051392551),(341,9187564045975428710573),(362,13726043988679308247090),(373,62128917176349),(374,9187564032779745624237),(381,136903627759817),(382,119311441690777),(387,136904298930380),(390,136903761952921),(395,162181455118376),(410,544997681681326127),(427,93469629595694),(428,1504253408134668358),(433,14564352146),(440,1121531013564604623),(452,101167352111273),(453,1117024664486740134),(458,96768768704678),(492,1639371844329496620),(499,62126769537071),(513,96768164479022),(518,1121528813870252205),(519,9187564043776405807287),(526,213856219643910),(527,8486466158039661658246),(529,213308745809960),(530,224853617901608),(531,3449143),(534,3547451),(538,220455571390504),(539,8486470661088258408595),(540,3187015),(545,9187564043226247192749),(547,3547439),(548,118211393142926),(549,83569393999959),(550,1040432130646196270),(551,190221350682650),(553,3547447),(554,3350841),(558,13208332681418425950255),(559,111228887008355488753393767),(564,3547457),(565,114363102478471),(568,205064556347464),(570,224306009833544),(574,9187564033879257505968),(577,3514703),(582,3514711),(585,183623811194950),(588,3514715),(592,136351656190009),(597,3449191),(598,3481959),(602,3416427),(604,3481963),(621,1035928531287294086),(627,12282282041),(646,1121528813870317752),(658,7895909108658951888924),(686,199018181943343),(689,203416228519991),(702,9150621011627119288416),(703,1085497266461581488),(704,1035913683047817277),(713,136903694672053),(716,12281389107),(720,977397681265098894),(723,1080949679992873053),(727,166029477404686),(728,11437526296992653131814),(729,14430118089),(730,8892366588004559020166),(736,3514721),(740,3099395317540793450536),(748,9150593972441799458873),(750,864771402401169472),(751,13892968602),(752,1117024664487125199),(756,1121528813467664568),(765,118761685950611),(772,3449203),(773,932353986262057098),(774,864792845160399020),(776,98967926169768),(777,1918659564040838266886),(779,1360121175480778766),(780,1116976274834137143),(783,1035925232752582790),(792,13892706350),(793,1843224),(803,1035946125889749126),(804,1585329197751697487),(808,114363102478511),(809,9150670557827942711496),(811,118211392684167),(815,9187577558973267247304),(819,1035928531555958918),(822,132506252378321),(826,14430126281),(827,123159598211278),(828,101167352160403),(831,136904298914002),(834,1121528813870252208),(837,127008023134415),(841,132506654793897),(846,8486466158589753508040),(850,13208413754460270772294),(852,136904701575337),(854,136904701305001),(856,1121530463808970968),(863,576949579437753854169768378502),(868,1008927826593300680),(876,927837191085834374),(879,101167351947411),(884,12282282130),(885,15503646855),(887,136903762043084),(890,136904768413877),(893,1121520016703463627),(902,1842034374364004401),(904,14430101705),(905,1121515068162900152),(906,127008090284239),(909,134702590951592),(912,188022394642502),(914,14564319433),(920,9150287705671201398812),(921,1085463729074946190),(927,67707852753721205614714937),(932,96218408771726),(934,1117020816129319080),(935,127005942538415),(938,31131758528153741401669642),(952,1035947225669755014),(956,69521130766659259036942470),(958,101716906614955),(960,12416573609),(961,1117025214175502509),(963,126456051818550),(964,12885418039),(974,199018853187631),(980,7896134288640320413774),(984,1008925627905581208),(988,196819561537574),(996,1121523862846406824)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2394391,get4 s2394391 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2394391 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x3bc0ea80b30361 0x4ac09d84f70536 0xdc3c4801900de 0x5e41d180410556) (w 0x12cc07382d48033 0x63c21a8425099e 0x440be4037831a 0xe842bf401182fe)) (q (w 0x1be15382108083 0x142428a83250509 0x21e225850080f3 0x4ec286871b0d61) (w 0x64c0f3409b827e 0x64c171825c8147 0x33e0a58128814f 0x1522070c11f069d))) (q (q (w 0xe5427b409d813a 0x1c00286d881cf 0x3242af40058106 0x408e855a800f) (w 0x3a600082028193 0x8ba079c00103e9 0xbfc2f041078002 0x408a41098e2a)) (q (w 0x45e00081de822b 0x7ca08fc00103cd 0x40fc413b8002 0x5260008200827f) (w 0x8520a5c0010419 0x412241558002 0x5f6000825282ef 0x6c20bfc00104e5)))) (q (q (q (w 0x412f419f8002 0x6e6000826a8363 0x96a0ddc00104b9 0x405c41db8002) (w 0x8600080208173 0x32a0efc0010c2d 0x40a240cb8002 0x22e000808a828b)) (q (w 0x18a07dc00101f5 0x404440638002 0x65600081948113 0x3a0f3c00104e9) (w 0x407a400f8002 0x476000811c81eb 0x15a0f9c0010471 0x405340578002))) (q (q (w 0x28e00080a2814f 0x2ea03cc00100f1 0x40b440bb8002 0x46000801082d3) (w 0x6a000c0010139 0xa5c0bd401b8072 0x5660ac8286813b 0x47a0bdc3e70a09)) (q (w 0x47e07984690942 0x7d63dc84ad0295 0x1462078c24901e1 0x108c20e806b011e) (w 0x1ae0f48293039a 0x73c2568609006d 0x52c09f802106a2 0x13f20f4c1c502fa))))) (q (q (q (q (w 0xe6405d404b8096 0x594118804c83f3 0x127c0f8811701c6 0x43c3a7404d88c2) (w 0x7660ec81c8821f 0x80616c836305b5 0x49e093877d0251 0x6ba094c6750409)) (q (w 0x452101c12b0782 0x2e2069c0d501a6 0x73c0f840b9839e 0x1bc21c811a81ab) (w 0x41c24687210456 0x140a037c0e90276 0x5b4083411582aa 0x4ee39984f68237))) (q (q (w 0x15aa08ec11d0a0d 0x41a0f8c5570372 0x55427e420d851a 0x49c3a742118a06) (w 0x15b41448144824f 0x47210ac55b0ade 0xc5c00842218502 0x31c08781268023)) (q (w 0x66e0cd8234824f 0x420d2c1410349 0x6942ad422b81a2 0x2ac01e81de834b) (w 0x8be1b2827d03bf 0xb74171871509fd 0xa2402681ee8463 0x139c0dd404d898a)))) (q (q (q (w 0x156c2ac80c7034a 0x73409a8010818f 0x3540264011839e 0x44051404d88c2) (w 0x35607681c28023 0x42062c0c509ed 0x55c0e28193066a 0x87c230856b0a82)) (q (w 0x32a008c13f084e 0xb540df839307b2 0x73c21284c109a6 0x32e09f8609039a) (w 0x3b607680fd0725 0x32c06b80d103e9 0x3461a880630042 0x1832024c04909ed))) (q (q (w 0x7dc342850d0136 0x1b61bc806d0206 0x26e0c78135022d 0xe2206bc1a30cf1) (w 0x3b401b40fd8356 0x40e0f4835101a2 0x30208bc2dd0235 0x832060c71505e2)) (q (w 0x3c22e413585d2 0x5a418a81c8801f 0x5a6079842d02a6 0x2843aa807f02b1) (w 0xe5c1ce824b02d2 0x52425a87870176 0x2b62a080b5015a 0x5205ac16d02ed)))))) (q (q (q (q (q (w 0xda41918321026a 0x155c2ac855b06a2 0x1e7200ac13f0956 0x5b4064400f801e) (w 0x13fc17280788193 0x30617d80c080f3 0xa6c121865109ed 0x95c03e80e50502)) (q (w 0x39607484990e62 0x1c5432f83d30305 0x1e409f860905f6 0x4c16e80e502ae) (w 0x24404a80e90b82 0x95c29140138a02 0x1e6009816d0122 0xb74292800b0925))) (q (q (w 0x41c074848305d6 0x4c0b68091012a 0x5dc04885a700f2 0x2e280801302da) (w 0x170427a832504fd 0x24404a803901d2 0x51a005c5010016 0x44422f40138222)) (q (w 0x1e608884da8073 0x13da048c1110ccd 0x177c27b40958f06 0x4d60ba84f681cb) (w 0x13da0a3c23709ed 0x4440ad41598d7e 0x5a63c084f682b7 0x187a038c11100e1)))) (q (q (q (w 0x2fc27b41758222 0x60e0888436817f 0x13da0d2c60b09ed 0x44406d41a98352) (w 0x656088819481b7 0x13da021c04309ed 0x4440b740cd819a 0x17602e84f682df)) (q (w 0x13da0d5c24109ed 0x44400241bb8e92 0x43e08784f6800b 0x13da025c04b09ed) (w 0x33c27b40fd81fa 0x44609384f6819f 0x1c4a063c0c709ed 0x2c27c412786fe))) (q (q (w 0x13ec005c0990056 0x2660bc811e8057 0x8aa08fc07b01c9 0x840d981cf039a) (w 0x55c079845300c6 0xc3409383f8837f 0x72609881e4824f 0x10c075811f029d)) (q (w 0x442b6404382f2 0x4cc0e686128023 0x8403180b700a2 0x3cc22981b3042e) (w 0x14610f84610136 0x6440fe820901e9 0xa24078805107c6 0x87c24f801501c6))))) (q (q (q (q (w 0x18241e683d1056a 0x12d412a8157027e 0x5e400883510292 0x540538214802b) (w 0x78c07685c8802b 0x7a42ac80af07ae 0x2d412a80150ade 0x12d4255821f093e)) (q (w 0xf341e882b50292 0x18240bc801106a2 0x14200ac157027e 0x17642b3855501e2) (w 0x441a883d1002a 0x12d409f860902f2 0xb5a00ac1570292 0x4fc3048171022e))) (q (q (w 0xb541708470814f 0x14416b818d09fe 0x192407882dd04aa 0xa8415a80a701c6) (w 0x127c1a883d1079a 0x55c0a484b5043e 0x29e1f0813f0c12 0xa0c07a83210215)) (q (w 0x63414486490e1a 0x6fc0f88557009a 0xf8410f849f014e 0x12ac081856a809b) (w 0x4fc3048149096a 0x14439f82d6814f 0xf4407884ff0542 0x15942aa8173032e)))) (q (q (q (w 0x541f080a7009a 0x5e4005804309f6 0x52425a813f0c12 0xd442b5401582ae) (w 0x8b4078820e809b 0x1a940d88051016e 0x133c16a819304e2 0x12ac21184350872)) (q (w 0x118404d8149096a 0x18241a883d1043e 0x73c0e68157027e 0x5e40088099032e) (w 0x460ab813f0c12 0xa8433f819709fd 0x4fc304835107a2 0x25c28b405182ae))) (q (q (w 0x4402881bf0322 0x46005801509f6 0x3c410b80b700d5 0x2bc0c980a30b62) (w 0x1564053804d01da 0x13ec008856b03d2 0x114c10f84610016 0x12d409f84ab01e6)) (q (w 0x4602181570292 0xa3c09b83a90f39 0x5e42a6854f029a 0x4dc0f581b2802b) (w 0x10e0ab82510166 0x58c05080b100fd 0x10c2b5804d8136 0xa6c12881cd039e))))))) (q (q (q (q (q (q (w 0x2c0ab801501de 0x114c223821f08c2 0x12d409f84ab01e6 0x2008c0110292) (w 0x81c07a4015836e 0x744047852c8087 0x6fc0c980990c32 0x424279405186a6)) (q (w 0x53c1c7844e80d7 0x13fc2b180e500f6 0x1824074849900d6 0xd4c0df8191027e) (w 0x4f4047852280d7 0xb6204dc5550a22 0xa2407182dd0086 0x87c04d8501093e))) (q (q (w 0xd4c28281bf0322 0x1bc2aa404380d6 0x28e07185008137 0x26c051811b0acd) (w 0x57c1e983f705ba 0x127c035804309fe 0x62c09f8609043e 0xac0288353037e)) (q (w 0x6fc0c886330022 0x46015801106a6 0x111c10f84610099 0x73414d80ef01e6) (w 0x14140ab8251039e 0x392008c0110056 0x39a021c6310376 0x714026c0ab0256)))) (q (q (q (w 0xdc068406b8b62 0x73c035856d06a2 0xac00c83a70132 0x12d425580f308a6) (w 0x55c09f86090292 0x14601580510022 0x53a035c29f0365 0x2c408980a100fe)) (q (w 0x3cc22981cd0366 0x1440e2812f025a 0x141c015819300c6 0x114c0bc806a80a3) (w 0x1bbc0da406b81e6 0xe8435480dd024e 0xd8406d815b02de 0x35401b409986f2))) (q (q (w 0x6cc0268020806f 0x4407984530032 0xd440658036809b 0x12d425580f3085a) (w 0x4fc30481570292 0xf841d38503031e 0xac026801100a2 0x6cc0c58232806f)) (q (w 0xd8405480ab07ba 0xdc1bc8019017e 0x14400880f308a6 0x3bc059800e8033) (w 0x12d4255854d029a 0x62007c13f0292 0x3403f403780d6 0x7ac05085af033e))))) (q (q (q (q (w 0x3bc1438251039e 0x3c01b818d031e 0x3cc223800b02ae 0x5e400c80990032) (w 0xbb2006c0510022 0x7b4080400f8426 0x39431880830012 0x6600684f88023)) (q (w 0xd540558207019d 0x15a40b9857d04e2 0x6407f85670aca 0xde09f84ab0c62) (w 0x62008c1ab0021 0xdc026c6310222 0x12640e0844e806f 0x12d409f860901d2))) (q (q (w 0x27a028c2a70292 0x4600581810022 0xa60a3802901c9 0x6401b80170022) (w 0x17602e81a88023 0x100c30881a303f5 0x640e580fd089a 0x4601b80110c62)) (q (w 0xc1c127803f00b9 0x7fc37d8226806f 0x2a413e827b006e 0x12400880a5013a) (w 0x27412c403781fa 0x141a01fc2f705f6 0x2ac10381f30336 0xac27980430892)))) (q (q (q (w 0xdc07984690126 0x4404b80190c62 0x4600c80490052 0x442014c7790349) (w 0x4600c80110c62 0x90c1c8839904dd 0xde14b81dd04fa 0xcc09d81590f91)) (q (w 0x44024841f0052 0x93406b80088053 0xa44007827b0152 0x44014801b05e2) (w 0xbf4030401b8092 0x234042801f013e 0xa6200fc2050c62 0x7c09a80090342))) (q (q (w 0x1c4402180bd0152 0x124318800b011a 0xbc0b98050803f 0x12427f841f0486) (w 0x1c44040801e8053 0x4404a86310052 0x5ac09c824e803f 0x4400f829703ba)) (q (w 0x9a00fc6310032 0x18c400f80fd0036 0x13400c801104da 0x5fc14081d68023) (w 0x4c40ed86a501de 0x159c2b4856502e6 0x4fc255800b0a96 0xe413c401b8022)))))) (q (q (q (q (q (w 0x5fc0918243040e 0x15342a8814d01de 0x87c262800b0a9e 0x7e008813f0956) (w 0x6bc0ca823d01b1 0x7c0058093012e 0x4400c80ff0036 0x8f4049852c8053)) (q (w 0x7c014856f0262 0x6407f80110036 0x7e01e81d28037 0x3cc223800b0036) (w 0x544143401b8022 0xa6046809100f6 0xce23581670ca5 0x52425a814d006d))) (q (q (w 0x16bc0fc8202806f 0x111c0778037007a 0x13c2a580f3052e 0x6c008800b0a9a) (w 0x66c27a40378032 0x24c319821f08c2 0x6401785010a0e 0x3bc0194037806e)) (q (w 0x195c27f80730442 0x12d401b801b008e 0x1402019c0110292 0xce019801b052e) (w 0x204019824f08d5 0xdc001801b00e6 0x111c0e680b88037 0x4c407983e70112)))) (q (q (q (w 0xde10d822e8067 0xe63908207045d 0x13fc2238281006d 0x9b403780f3020e) (w 0x6c11883530022 0xca021c5010a0e 0x152c2b3803381de 0x67a023c00d0016)) (q (w 0x4400580ef035e 0x6c029838b0156 0xb7401c40498032 0x111c01b84ff01c2) (w 0x4407480f3091a 0x10c024801b052e 0x4341b884068037 0xde05483a3081a))) (q (q (w 0xe64121803b0d39 0x67a01cc0bb02fe 0x150c0778131015a 0x44006800b0a76) (w 0x2c00f80288077 0x440798447002e 0x232014c03b0036 0x7840c5803d0dbe)) (q (w 0x3cc01581310112 0x143c0ae82228077 0x1bc16e82e50b26 0x152c2ee80c109fe) (w 0x641a9826d0016 0x34a021c01b0052 0x6740e483cb071a 0xfdc22a836707a6))))) (q (q (q (q (w 0xb74172812507f2 0x1a2c27f82a700de 0x8740c58165034e 0x34098808907ce) (w 0xd4c1f0801104da 0x3cc223821f098a 0x12600d813f0c12 0x23c27f818900dd)) (q (w 0x3e400f852b0182 0x9b4005804901de 0x111c021802906a6 0x11c00d801101e6) (w 0x7e01483530022 0x141400c803b0021 0x9dc009401f803e 0x164020809f006a))) (q (q (w 0x244038812900aa 0x2c0c082f100f2 0x9b401380170022 0x50c3d840358036) (w 0xa0423e802d02ea 0x5c0088035020e 0x64136802705ba 0xda016c01f0036)) (q (w 0xde435686f504d2 0x9b40138725005a 0x140400d8019003e 0x3bc01f8038803f) (w 0x6c008800b0a9a 0x4ac0f0402d852e 0x1dc42d0847d007a 0x3cc013803f0602)))) (q (q (q (w 0xb400b82970022 0xa400d801904da 0xcc1494017803e 0x34005809302f6) (w 0x5c008802b06a6 0x1ab40094027803e 0x44006800b09f2 0x7c14b86850886)) (q (w 0x46013801b002e 0xb741038261018d 0xf416b82db0a0a 0x3fc0e581110282) (w 0x4406440138022 0xac00c801309fe 0x5c144811c802f 0xac00c801309fe))) (q (q (w 0xd6427e40138a0a 0x8a40a9870d08ea 0x81c112808b0042 0xfe416c83d30316) (w 0x120c16e82b707e6 0xa84074810702ee 0xa2c0b680110c8e 0x4400980fd0056)) (q (w 0xb5a00bc019018a 0x7ec018814107e2 0x4c00c80170396 0x88c06f8186802f) (w 0xb743d4801b835a 0x640b68011020e 0x7e0098011002e 0x33400d8145000d)))))))) (q (q (q (q (q (w 0xb74144801109fe 0x4c00b801f0372 0x72c0b040078032 0x4e00880c50dd2) (w 0x1e28080070a09 0x61c05580ef02c5 0x224079818b088e 0x1414003802b0032)) (q (w 0x5e00884fc800f 0x1f411a859900c9 0x87c23084f503a2 0x6401580930037) (w 0x743744007800e 0x440c1820102c2 0x7e13381c6803b 0xde4006803109f1))) (q (q (w 0xde42074021800e 0x1404062802e804f 0x3dc1ab40298032 0xe00181ed008a) (w 0x52c25c80ef0241 0x44006853d0a82 0x8d42cc81c2801b 0x118407784f503a2)) (q (w 0xb6079842d043e 0x12e42aa81730ab9 0x842017c0110296 0x13fc017850705c6) (w 0x44014800d003a 0x43c03b81bc801b 0x3340fd814105ae 0x2c00c81cb0d26)))) (q (q (q (w 0xa6003800d0022 0x111c04681df0dd1 0x440028009010a 0x3400c86eb0052) (w 0xac00c801b01e6 0x191a00dc093001b 0xc00081050542 0x4400581b7012a)) (q (w 0x1d341e14001800e 0x2340b4866d0046 0x664154814100b6 0x1c00880130c8e) (w 0x2c02f80568053 0xb9c0aa402b8022 0x18c11a85810a12 0xbe015821f08c2))) (q (q (w 0x13fc017806901b1 0xac04a80030052 0x3a424c8001012e 0x3400c801b000e) (w 0x7ec08781bc8003 0x404b803106fa 0x3400c80070016 0x3bc0ec40018a0e)) (q (w 0x440058547036e 0x3bc07c84f48007 0x12e424c801b0006 0x3cc0a580e9085a) (w 0xfc413340018002 0x16d42d9829d05b2 0x2a40468023001e 0x20c0cc82a90282))))) (q (q (q (q (w 0x44009864701ae 0x6406280fd0042 0xe00080070126 0x13cc17281150095) (w 0x242808083011a 0x13fc00c80c5011e 0xc00080930042 0x1b2403340038356)) (q (w 0x2a4206810d0cee 0x30c04686f5004a 0x1ba404283790432 0x14003800900f2) (w 0x1403c40098022 0x23c004806d0022 0x400380930016 0x1600180110032))) (q (q (w 0x5c281808702a9 0x1bac047801d09fe 0x24c0018019000a 0x3ec16e80de8007) (w 0x640d68223030e 0x25c28080010006 0x26005809e800b 0x14040028003067a)) (q (w 0x2a4336800e800b 0x4c17b80d70bf6 0x400c80fd000e 0x2ac1b387b8801b) (w 0x62c0958187003e 0x155c03a805702fa 0x64008800b0a8e 0x52c25680070006)))) (q (q (q (w 0x52007c0050002 0x342009c0110016 0xa5200ac14b0972 0xb741ad81e7078e) (w 0x6142f480ab02a2 0x82c00a818b030e 0x3a424683e1074e 0x46200ac14b095a)) (q (w 0x1c009801503aa 0x126427f80030032 0x34000800f01d2 0x160008021000a) (w 0x6400e802d0025 0x22002c003000a 0x400180190302 0x44005806c8007))) (q (w 0x9c0014009800e 0x1400c80070012 0x2 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h8 h55 h59 h61 h72 h75 h79 h80 h95 h123 h125 h126 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have u109 := (R u127 (R u126 (R u125 Z3153 125) 126) 127)
  have u93 := (R u127 (R u126 (R u125 Z3154 125) 126) 127)
  have u29 := (R (R (R Z3902 u8 8) u72 72) u93 93)
  have u45 := (R (R (R Z3908 u8 8) u72 72) u109 109)
  have u53 := (R (R (R Z3913 u8 8) u72 72) u117 117)
  have u57 := (R (R (R Z3915 u8 8) u72 72) u121 121)
  have u113 := (R (R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117) u121 121)
  have good : Claims4 f s2394391 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u98 Z1736 98),(R u126 (R u125 Z3212 125) 126),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u45 (R u29 Z638 29) 45),Z2011,Z3684,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u82 Z1103 82),Z2261,(R (R Z3909 u8 8) u72 72),(R u82 Z1103 82)⟩,⟨Z1369,Z2682,Z1369,Z1369⟩⟩,⟨⟨Z194,Z1792,Z3325,Z194⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2064,Z3760,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1167,(R u45 Z2330 45),Z3946,Z1167⟩,⟨Z1423,(R u126 Z2793 126),Z1423,Z1423⟩⟩,⟨⟨(R u79 Z341 79),(R u98 Z1841 98),Z3538,(R u79 Z341 79)⟩,⟨Z951,(R u98 Z2152 98),Z3817,Z951⟩,⟨Z1217,(R Z2457 u16 16),Z4044,Z1217⟩,⟨(R u29 Z1464 29),(R (R Z2909 u119 119) u128 128),(R u29 Z1464 29),(R u29 Z1464 29)⟩⟩,⟨⟨Z501,(R u98 Z1937 98),Z3614,Z501⟩,⟨(R u82 Z1000 82),Z2228,Z3868,(R u82 Z1000 82)⟩,⟨(R u18 Z1290 18),(R (R (R Z2642 u113 113) u119 119) u123 123),Z4120,(R u18 Z1290 18)⟩,⟨(R u63 Z1562 63),Z3071,(R u63 Z1562 63),(R u63 Z1562 63)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1752,(R u63 Z3235 63),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z722,Z2019,Z3719,Z722⟩,⟨(R u82 Z1114 82),Z2267,Z3918,(R u82 Z1114 82)⟩,⟨(R (R (R Z1393 u75 75) u95 95) u123 123),(R Z2697 u114 114),(R (R (R Z1393 u75 75) u95 95) u123 123),(R (R (R Z1393 u75 75) u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z231 65),Z1799,Z3335,(R u65 Z231 65)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2094,Z3784,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u126 Z2369 126),Z3955,(R (R Z1181 u95 95) u119 119)⟩,⟨Z1427,Z2872,Z1427,Z1427⟩⟩,⟨⟨Z345,(R u53 Z1868 53),Z3546,Z345⟩,⟨Z963,(R u98 Z2163 98),Z3830,Z963⟩,⟨(R Z1231 u72 72),(R u80 Z2474 80),Z4068,(R Z1231 u72 72)⟩,⟨(R (R u29 Z1473 29) u61 61),(R u57 Z2932 57),(R (R u29 Z1473 29) u61 61),(R (R u29 Z1473 29) u61 61)⟩⟩,⟨⟨(R Z511 u66 66),(R u98 Z1948 98),Z3619,(R Z511 u66 66)⟩,⟨(R u82 Z1012 82),Z2240,Z3882,(R u82 Z1012 82)⟩,⟨(R u18 Z1306 18),Z2652,Z4139,(R u18 Z1306 18)⟩,⟨Z1606,(R Z3094 u59 59),Z1606,Z1606⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1769 u33 33),(R u63 Z3269 63),(R u1 Z102 1)⟩,⟨(R u80 (R u79 Z806 79) 80),Z2040,Z3726,(R u80 (R u79 Z806 79) 80)⟩,⟨Z1129,Z2273,Z3928,Z1129⟩,⟨Z1400,(R (R (R u53 Z2721 53) u55 55) u61 61),Z1400,Z1400⟩⟩,⟨⟨(R u65 Z238 65),(R u34 Z1813 34),Z3422,(R u65 Z238 65)⟩,⟨Z934,Z2117,Z3799,Z934⟩,⟨Z1191,(R Z2377 u109 109),Z4019,Z1191⟩,⟨Z1433,(R Z2883 u55 55),Z1433,Z1433⟩⟩,⟨⟨(R u1 Z421 1),Z1905,Z3578,(R u1 Z421 1)⟩,⟨(R u18 Z971 18),(R Z2191 u59 59),Z3848,(R u18 Z971 18)⟩,⟨Z1235,(R u57 (R u53 Z2499 53) 57),Z4077,Z1235⟩,⟨(R u29 Z1503 29),(R (R (R u57 Z2938 57) u59 59) u61 61),(R u29 Z1503 29),(R u29 Z1503 29)⟩⟩,⟨⟨(R Z533 u15 15),(R Z1983 u55 55),Z3635,(R Z533 u15 15)⟩,⟨(R u53 (R u29 Z1043 29) 53),Z2252,Z3886,(R u53 (R u29 Z1043 29) 53)⟩,⟨(R u82 Z1325 82),Z2664,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R Z1630 u16 16),Z3117,(R Z1630 u16 16),(R Z1630 u16 16)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1780,(R u63 Z3273 63),(R u65 Z126 65)⟩,⟨(R u80 (R u79 Z813 79) 80),Z2051,Z3739,(R u80 (R u79 Z813 79) 80)⟩,⟨(R Z1154 u55 55),(R (R u45 Z2299 45) u61 61),Z3936,(R Z1154 u55 55)⟩,⟨Z1412,Z2753,Z1412,Z1412⟩⟩,⟨⟨(R (R Z295 u66 66) u72 72),(R u98 Z1828 98),Z3495,(R (R Z295 u66 66) u72 72)⟩,⟨(R Z940 u17 17),(R u34 Z2134 34),Z3806,(R Z940 u17 17)⟩,⟨Z1210,(R u63 (R u45 Z2396 45) 63),Z4032,Z1210⟩,⟨Z1442,Z2901,Z1442,Z1442⟩⟩,⟨⟨(R u65 Z449 65),(R u34 Z1916 34),Z3591,(R u65 Z449 65)⟩,⟨(R u18 Z985 18),(R (R (R Z2221 u75 75) u111 111) u123 123),Z3860,(R u18 Z985 18)⟩,⟨(R u57 (R u29 Z1254 29) 57),(R (R Z2619 u55 55) u59 59),Z4110,(R u57 (R u29 Z1254 29) 57)⟩,⟨(R u126 Z1545 126),(R (R Z2991 u50 50) u62 62),(R u126 Z1545 126),(R u126 Z1545 126)⟩⟩,⟨⟨(R Z615 u75 75),(R Z2006 u111 111),Z3644,(R Z615 u75 75)⟩,⟨(R (R (R Z1075 u81 81) u93 93) u117 117),Z2256,(R (R Z3901 u8 8) u72 72),(R (R (R Z1075 u81 81) u93 93) u117 117)⟩,⟨Z1341,Z2678,Z1341,Z1341⟩,⟨(R u80 Z1649 80),(R (R Z3122 u123 123) u128 128),(R u80 Z1649 80),(R u80 Z1649 80)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1739 98),(R u126 Z3220 126),(R u65 Z24 65)⟩,⟨(R u79 Z645 79),Z2013,Z3686,(R u79 Z645 79)⟩,⟨(R u82 Z1107 82),Z2262,(R (R Z3912 u8 8) u72 72),(R u82 Z1107 82)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2690,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z207 1),(R Z1794 u97 97),Z3327,(R u1 Z207 1)⟩,⟨(R u82 Z906 82),(R u57 Z2067 57),Z3761,(R u82 Z906 82)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u45 Z2331 45),Z3949,(R (R Z1177 u95 95) u119 119)⟩,⟨Z1424,(R u126 Z2794 126),Z1424,Z1424⟩⟩,⟨⟨Z342,Z1852,Z3539,Z342⟩,⟨Z952,(R u98 Z2154 98),Z3823,Z952⟩,⟨Z1223,(R Z2458 u16 16),Z4046,Z1223⟩,⟨(R (R u29 Z1469 29) u61 61),(R (R Z2910 u119 119) u128 128),(R (R u29 Z1469 29) u61 61),(R (R u29 Z1469 29) u61 61)⟩⟩,⟨⟨(R Z506 u66 66),(R u98 Z1938 98),Z3616,(R Z506 u66 66)⟩,⟨(R u82 Z1007 82),Z2229,Z3875,(R u82 Z1007 82)⟩,⟨(R u18 Z1297 18),(R (R Z2645 u119 119) u123 123),Z4122,(R u18 Z1297 18)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z3087,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1763,(R u63 Z3236 63),(R u1 Z99 1)⟩,⟨(R u80 (R u79 Z752 79) 80),Z2025,Z3721,(R u80 (R u79 Z752 79) 80)⟩,⟨(R u82 Z1115 82),Z2268,Z3922,(R u82 Z1115 82)⟩,⟨Z1394,(R Z2699 u114 114),Z1394,Z1394⟩⟩,⟨⟨(R u65 Z232 65),(R u34 Z1800 34),Z3337,(R u65 Z232 65)⟩,⟨Z917,(R (R (R Z2111 u97 97) u109 109) u121 121),Z3787,Z917⟩,⟨Z1182,(R u126 Z2371 126),Z3957,Z1182⟩,⟨Z1429,Z2878,Z1429,Z1429⟩⟩,⟨⟨(R u79 Z346 79),(R u53 (R u45 Z1872 45) 53),Z3574,(R u79 Z346 79)⟩,⟨(R Z964 u81 81),Z2166,Z3835,(R Z964 u81 81)⟩,⟨(R Z1232 u72 72),(R u80 Z2476 80),Z4070,(R Z1232 u72 72)⟩,⟨Z1500,(R (R (R u57 Z2933 57) u59 59) u61 61),Z1500,Z1500⟩⟩,⟨⟨Z515,Z1955,Z3620,Z515⟩,⟨Z1023,Z2242,Z3883,Z1023⟩,⟨(R u82 Z1316 82),Z2653,Z4154,(R u82 Z1316 82)⟩,⟨Z1617,(R Z3096 u59 59),Z1617,Z1617⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1777,(R u63 Z3270 63),(R u1 Z103 1)⟩,⟨(R u80 (R u79 Z807 79) 80),Z2042,Z3733,(R u80 (R u79 Z807 79) 80)⟩,⟨Z1130,Z2275,Z3929,Z1130⟩,⟨Z1401,(R (R (R u53 Z2722 53) u55 55) u61 61),Z1401,Z1401⟩⟩,⟨⟨(R u65 Z239 65),Z1824,Z3488,(R u65 Z239 65)⟩,⟨Z935,(R u34 Z2119 34),Z3800,Z935⟩,⟨Z1197,(R u63 (R u45 Z2385 45) 63),Z4025,Z1197⟩,⟨Z1437,(R Z2884 u55 55),Z1437,Z1437⟩⟩,⟨⟨(R u1 Z426 1),(R u34 Z1906 34),Z3579,(R u1 Z426 1)⟩,⟨(R u18 Z972 18),(R Z2193 u59 59),Z3849,(R u18 Z972 18)⟩,⟨(R u57 (R u29 Z1242 29) 57),Z2594,Z4103,(R u57 (R u29 Z1242 29) 57)⟩,⟨(R u29 Z1508 29),Z2965,(R u29 Z1508 29),(R u29 Z1508 29)⟩⟩,⟨⟨Z573,Z1991,Z3639,Z573⟩,⟨Z1052,Z2253,(R (R Z3895 u8 8) u72 72),Z1052⟩,⟨(R u82 Z1329 82),Z2665,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R Z1631 u16 16),(R (R Z3118 u123 123) u128 128),(R Z1631 u16 16),(R Z1631 u16 16)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1789,(R u63 Z3274 63),(R u65 Z127 65)⟩,⟨(R u80 Z815 80),Z2054,Z3741,(R u80 Z815 80)⟩,⟨(R Z1155 u55 55),(R (R u45 Z2300 45) u61 61),Z3938,(R Z1155 u55 55)⟩,⟨Z1413,(R u53 Z2756 53),Z1413,Z1413⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),(R u98 Z1836 98),Z3496,(R (R Z296 u66 66) u72 72)⟩,⟨(R Z941 u17 17),(R u98 Z2145 98),Z3810,(R Z941 u17 17)⟩,⟨Z1212,(R u63 Z2399 63),Z4035,Z1212⟩,⟨Z1444,Z2904,Z1444,Z1444⟩⟩,⟨⟨(R u65 Z450 65),(R u34 Z1922 34),Z3594,(R u65 Z450 65)⟩,⟨(R u82 Z997 82),(R (R (R Z2222 u75 75) u111 111) u123 123),Z3861,(R u82 Z997 82)⟩,⟨Z1264,(R (R Z2620 u55 55) u59 59),Z4112,Z1264⟩,⟨(R u126 Z1546 126),(R u126 Z3003 126),(R u126 Z1546 126),(R u126 Z1546 126)⟩⟩,⟨⟨Z618,(R (R Z2008 u111 111) u119 119),Z3658,Z618⟩,⟨Z1076,Z2257,(R (R Z3903 u8 8) u72 72),Z1076⟩,⟨Z1343,Z2679,Z1343,Z1343⟩,⟨(R (R Z1654 u95 95) u128 128),(R u126 (R u125 Z3209 125) 126),(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u126 Z3221 126),(R u65 Z25 65)⟩,⟨(R u79 Z646 79),Z2014,Z3716,(R u79 Z646 79)⟩,⟨(R u82 Z1109 82),Z2265,(R (R Z3914 u8 8) u72 72),(R u82 Z1109 82)⟩,⟨(R (R (R Z1390 u75 75) u95 95) u123 123),Z2691,(R (R (R Z1390 u75 75) u95 95) u123 123),(R (R (R Z1390 u75 75) u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z221 65),(R Z1795 u97 97),Z3328,(R u65 Z221 65)⟩,⟨(R u82 Z907 82),(R u57 Z2074 57),Z3762,(R u82 Z907 82)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u45 Z2333 45),Z3950,(R (R Z1179 u95 95) u119 119)⟩,⟨Z1425,Z2795,Z1425,Z1425⟩⟩,⟨⟨(R u79 Z343 79),(R u53 (R u45 Z1860 45) 53),Z3540,(R u79 Z343 79)⟩,⟨Z960,(R u98 Z2157 98),Z3826,Z960⟩,⟨Z1226,(R Z2459 u16 16),Z4048,Z1226⟩,⟨(R (R u29 Z1470 29) u61 61),(R Z2911 u128 128),(R (R u29 Z1470 29) u61 61),(R (R u29 Z1470 29) u61 61)⟩⟩,⟨⟨(R Z507 u66 66),(R u98 Z1942 98),Z3617,(R Z507 u66 66)⟩,⟨(R u82 Z1009 82),Z2230,Z3880,(R u82 Z1009 82)⟩,⟨(R u18 Z1299 18),(R (R (R Z2646 u113 113) u119 119) u123 123),Z4135,(R u18 Z1299 18)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z3092 u59 59),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1766,(R u63 Z3246 63),(R u1 Z100 1)⟩,⟨(R (R (R u79 (R Z776 u75 75) 79) u95 95) u111 111),Z2028,Z3722,(R (R (R u79 (R Z776 u75 75) 79) u95 95) u111 111)⟩,⟨(R u82 Z1120 82),Z2269,Z3923,(R u82 Z1120 82)⟩,⟨Z1395,(R u53 Z2707 53),Z1395,Z1395⟩⟩,⟨⟨(R u65 Z233 65),(R u34 Z1801 34),Z3339,(R u65 Z233 65)⟩,⟨Z924,(R (R (R Z2115 u97 97) u109 109) u121 121),Z3789,Z924⟩,⟨Z1184,(R u126 Z2374 126),Z3959,Z1184⟩,⟨Z1430,(R Z2880 u55 55),Z1430,Z1430⟩⟩,⟨⟨(R Z349 u72 72),Z1882,Z3575,(R Z349 u72 72)⟩,⟨(R Z966 u81 81),Z2170,Z3837,(R Z966 u81 81)⟩,⟨(R Z1233 u72 72),(R u80 Z2479 80),Z4073,(R Z1233 u72 72)⟩,⟨(R u29 Z1501 29),(R (R (R u57 Z2934 57) u59 59) u61 61),(R u29 Z1501 29),(R u29 Z1501 29)⟩⟩,⟨⟨Z516,Z1958,Z3632,Z516⟩,⟨(R u53 (R u29 Z1032 29) 53),Z2247,Z3884,(R u53 (R u29 Z1032 29) 53)⟩,⟨(R u82 Z1319 82),Z2654,Z4156,(R u82 Z1319 82)⟩,⟨(R Z1627 u16 16),Z3111,(R Z1627 u16 16),(R Z1627 u16 16)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1778,(R u63 Z3271 63),(R u1 Z104 1)⟩,⟨(R u80 (R u79 Z809 79) 80),Z2043,Z3735,(R u80 (R u79 Z809 79) 80)⟩,⟨(R Z1151 u55 55),(R u45 Z2294 45),Z3931,(R Z1151 u55 55)⟩,⟨Z1404,(R (R (R u53 Z2724 53) u55 55) u61 61),Z1404,Z1404⟩⟩,⟨⟨Z293,(R u98 Z1826 98),Z3489,Z293⟩,⟨Z936,(R u34 Z2125 34),Z3803,Z936⟩,⟨Z1200,(R u63 Z2390 63),Z4028,Z1200⟩,⟨Z1438,Z2897,Z1438,Z1438⟩⟩,⟨⟨(R u65 Z440 65),(R u34 Z1910 34),Z3587,(R u65 Z440 65)⟩,⟨(R u18 Z981 18),(R Z2195 u59 59),Z3854,(R u18 Z981 18)⟩,⟨(R u57 Z1245 57),(R (R Z2615 u55 55) u59 59),Z4105,(R u57 Z1245 57)⟩,⟨(R u126 Z1539 126),(R u57 Z2968 57),(R u126 Z1539 126),(R u126 Z1539 126)⟩⟩,⟨⟨(R u80 Z604 80),Z1997,Z3641,(R u80 Z604 80)⟩,⟨(R (R (R Z1071 u81 81) u93 93) u117 117),Z2254,(R (R Z3896 u8 8) u72 72),(R (R (R Z1071 u81 81) u93 93) u117 117)⟩,⟨(R u82 Z1332 82),(R Z2671 u50 50),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨Z1643,(R (R Z3119 u123 123) u128 128),Z1643,Z1643⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1790,Z3317,(R u65 Z130 65)⟩,⟨(R u80 Z816 80),(R Z2059 u72 72),Z3756,(R u80 Z816 80)⟩,⟨Z1156,(R (R u45 Z2302 45) u61 61),Z3943,Z1156⟩,⟨Z1418,(R u53 Z2757 53),Z1418,Z1418⟩⟩,⟨⟨Z300,(R u98 Z1837 98),Z3498,Z300⟩,⟨Z948,(R u98 Z2148 98),Z3813,Z948⟩,⟨Z1213,Z2435,Z4038,Z1213⟩,⟨Z1446,(R (R Z2906 u119 119) u128 128),Z1446,Z1446⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1932 98),Z3596,(R u65 Z452 65)⟩,⟨(R u82 Z998 82),Z2223,Z3863,(R u82 Z998 82)⟩,⟨(R (R (R Z1286 u81 81) u93 93) u121 121),Z2630,Z4115,(R (R (R Z1286 u81 81) u93 93) u121 121)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R u126 Z3004 126),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z2009 u111 111) u119 119),Z3680,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u18 Z1089 18),Z2258,(R (R Z3906 u8 8) u72 72),(R u18 Z1089 18)⟩,⟨(R Z1363 u59 59),Z2680,(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u126 (R u125 Z3210 125) 126),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1746,(R (R u126 Z3229 126) u128 128),(R u65 Z28 65)⟩,⟨(R (R Z669 u93 93) u109 109),Z2016,Z3718,(R (R Z669 u93 93) u109 109)⟩,⟨(R u82 Z1113 82),Z2266,(R (R Z3916 u8 8) u72 72),(R u82 Z1113 82)⟩,⟨(R (R (R Z1392 u75 75) u95 95) u123 123),(R Z2696 u114 114),(R (R (R Z1392 u75 75) u95 95) u123 123),(R (R (R Z1392 u75 75) u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z227 65),(R Z1796 u97 97),Z3333,(R u65 Z227 65)⟩,⟨(R u82 Z910 82),(R u57 (R u45 Z2076 45) 57),Z3763,(R u82 Z910 82)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u126 Z2367 126),Z3952,(R (R Z1180 u95 95) u119 119)⟩,⟨Z1426,Z2859,Z1426,Z1426⟩⟩,⟨⟨(R u79 Z344 79),(R u53 (R u45 Z1866 45) 53),Z3543,(R u79 Z344 79)⟩,⟨Z961,(R u98 Z2158 98),Z3829,Z961⟩,⟨(R Z1229 u72 72),(R Z2460 u16 16),Z4067,(R Z1229 u72 72)⟩,⟨(R (R u29 Z1471 29) u61 61),(R u57 Z2920 57),(R (R u29 Z1471 29) u61 61),(R (R u29 Z1471 29) u61 61)⟩⟩,⟨⟨(R Z509 u66 66),(R u98 Z1943 98),Z3618,(R Z509 u66 66)⟩,⟨(R u82 Z1011 82),Z2233,Z3881,(R u82 Z1011 82)⟩,⟨(R u18 Z1303 18),Z2647,Z4137,(R u18 Z1303 18)⟩,⟨(R u63 Z1571 63),(R Z3093 u59 59),(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1768 u33 33),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R u1 Z101 1)⟩,⟨(R u80 (R u79 Z804 79) 80),Z2039,Z3724,(R u80 (R u79 Z804 79) 80)⟩,⟨Z1126,Z2271,Z3925,Z1126⟩,⟨Z1399,(R u53 Z2719 53),Z1399,Z1399⟩⟩,⟨⟨(R u65 Z237 65),(R u34 Z1802 34),Z3341,(R u65 Z237 65)⟩,⟨Z926,(R (R (R Z2116 u97 97) u109 109) u121 121),Z3791,Z926⟩,⟨Z1187,(R u126 Z2375 126),Z4017,Z1187⟩,⟨Z1432,(R Z2881 u55 55),Z1432,Z1432⟩⟩,⟨⟨Z406,(R (R (R Z1903 u97 97) u109 109) u117 117),Z3577,Z406⟩,⟨(R Z967 u81 81),Z2174,Z3847,(R Z967 u81 81)⟩,⟨(R Z1234 u72 72),(R (R Z2482 u111 111) u128 128),Z4075,(R Z1234 u72 72)⟩,⟨(R u29 Z1502 29),(R (R (R u57 Z2935 57) u59 59) u61 61),(R u29 Z1502 29),(R u29 Z1502 29)⟩⟩,⟨⟨Z522,(R Z1979 u55 55),Z3633,Z522⟩,⟨(R u53 (R u29 Z1038 29) 53),Z2250,Z3885,(R u53 (R u29 Z1038 29) 53)⟩,⟨(R u82 Z1323 82),Z2656,Z4163,(R u82 Z1323 82)⟩,⟨(R Z1629 u16 16),Z3112,(R Z1629 u16 16),(R Z1629 u16 16)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1779,(R u63 Z3272 63),(R u65 Z117 65)⟩,⟨(R u80 (R u79 Z810 79) 80),Z2045,Z3738,(R u80 (R u79 Z810 79) 80)⟩,⟨(R Z1153 u55 55),(R (R u45 Z2297 45) u61 61),Z3934,(R Z1153 u55 55)⟩,⟨Z1407,(R (R (R u53 Z2726 53) u55 55) u61 61),Z1407,Z1407⟩⟩,⟨⟨(R (R Z294 u66 66) u72 72),(R u98 Z1827 98),Z3493,(R (R Z294 u66 66) u72 72)⟩,⟨Z937,(R u34 Z2128 34),Z3805,Z937⟩,⟨(R Z1203 u8 8),(R u63 (R u45 Z2394 45) 63),Z4030,(R Z1203 u8 8)⟩,⟨Z1441,Z2898,Z1441,Z1441⟩⟩,⟨⟨(R u65 Z441 65),(R u34 Z1911 34),Z3589,(R u65 Z441 65)⟩,⟨(R u18 Z983 18),(R (R (R Z2219 u75 75) u111 111) u123 123),Z3858,(R u18 Z983 18)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R (R Z2616 u55 55) u59 59),Z4108,(R u57 (R u29 Z1248 29) 57)⟩,⟨(R u126 Z1541 126),(R u57 Z2969 57),(R u126 Z1541 126),(R u126 Z1541 126)⟩⟩,⟨⟨(R u80 Z610 80),(R (R Z2005 u111 111) u119 119),Z3642,(R u80 Z610 80)⟩,⟨(R (R (R Z1074 u81 81) u93 93) u117 117),Z2255,(R (R Z3900 u8 8) u72 72),(R (R (R Z1074 u81 81) u93 93) u117 117)⟩,⟨Z1337,(R Z2673 u50 50),Z1337,Z1337⟩,⟨(R u80 Z1644 80),(R (R Z3120 u123 123) u128 128),(R u80 Z1644 80),(R u80 Z1644 80)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),Z1791,Z3318,(R (R Z190 u66 66) u72 72)⟩,⟨(R u80 (R Z829 u72 72) 80),(R Z2063 u72 72),Z3758,(R u80 (R Z829 u72 72) 80)⟩,⟨Z1161,Z2329,Z3944,Z1161⟩,⟨Z1421,(R (R Z2779 u50 50) u62 62),Z1421,Z1421⟩⟩,⟨⟨(R u79 Z340 79),(R u98 Z1839 98),Z3536,(R u79 Z340 79)⟩,⟨Z950,(R u98 Z2151 98),Z3816,Z950⟩,⟨Z1215,Z2456,Z4041,Z1215⟩,⟨(R u29 Z1452 29),(R (R Z2907 u119 119) u128 128),(R u29 Z1452 29),(R u29 Z1452 29)⟩⟩,⟨⟨(R Z455 u75 75),(R u98 Z1936 98),Z3613,(R Z455 u75 75)⟩,⟨(R u82 Z999 82),Z2224,Z3866,(R u82 Z999 82)⟩,⟨(R (R (R Z1287 u81 81) u93 93) u121 121),(R (R (R Z2641 u113 113) u119 119) u123 123),Z4118,(R (R (R Z1287 u81 81) u93 93) u121 121)⟩,⟨(R u63 Z1560 63),(R (R Z3015 u114 114) u121 121),(R u63 Z1560 63),(R u63 Z1560 63)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z2010 u111 111) u119 119),Z3683,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u18 Z1094 18),Z2259,(R (R Z3907 u8 8) u72 72),(R u18 Z1094 18)⟩,⟨(R Z1364 u59 59),Z2681,(R Z1364 u59 59),(R Z1364 u59 59)⟩,⟨(R u98 Z1735 98),(R u126 (R u125 Z3211 125) 126),(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
