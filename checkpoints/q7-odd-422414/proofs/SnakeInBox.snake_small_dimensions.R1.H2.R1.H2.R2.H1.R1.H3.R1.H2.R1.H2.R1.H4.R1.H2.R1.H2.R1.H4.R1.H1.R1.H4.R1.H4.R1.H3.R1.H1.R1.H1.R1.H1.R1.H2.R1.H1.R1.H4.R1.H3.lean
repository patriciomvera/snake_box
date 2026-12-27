import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2577738 : Store4 := (node (node (node (node (node (lf 1138823) (lf 13893181639) (lf 4722929499901061333084) (lf 1138823)) (node (lf 50031738724379) (lf 133605092925651) (lf 13825064984) (lf 50031738724379)) (node (lf 97318524510351) (lf 15638225063) (lf 13087752250) (lf 97318524510351)) (node (lf 136901614297269) (lf 138005152948451) (lf 138554706460786) (lf 136901614297269))) (node (node (lf 13356032135) (lf 8560262142083443769480) (lf 1056887) (lf 13356032135)) (node (lf 1482921) (lf 4353854988144777773126) (lf 14362001436) (lf 1482921)) (node (lf 132503030849709) (lf 16712016073) (lf 868416) (lf 132503030849709)) (node (lf 102816351084699) (lf 139104933028083) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 11745222795) (lf 1695823) (lf 8658067569) (lf 11745222795)) (node (lf 11879653543) (lf 136903762043093) (lf 1876131) (lf 11879653543)) (node (lf 8929043885775664726162) (lf 132507057627309) (lf 15369617486) (lf 8929043885775664726162)) (node (lf 103916332548268) (lf 7986896951) (lf 103916332548268) (lf 103916332548268))) (node (node (lf 14161436819) (lf 1071971074416623758) (lf 13825064976) (lf 14161436819)) (node (lf 11879686315) (lf 6376087639) (lf 133052584837166) (lf 11879686315)) (node (lf 4353710855362368028694) (lf 16040714415) (lf 16241279066) (lf 4353710855362368028694)) (node (lf 1663171) (lf 2056315) (lf 1663171) (lf 1663171)))) (node (node (node (lf 1204363) (lf 118211393151111) (lf 139105067245805) (lf 1204363)) (node (lf 1269911) (lf 963886882651390098) (lf 868376) (lf 1269911)) (node (lf 96218744414351) (lf 15235342503) (lf 12483076154) (lf 96218744414351)) (node (lf 1116994424628740264) (lf 138005018599603) (lf 1116994424628740264) (lf 1116994424628740264))) (node (node (lf 10403029131) (lf 113263389532354) (lf 1007735) (lf 10403029131)) (node (lf 1876149) (lf 119311441748167) (lf 16107044892) (lf 1876149)) (node (lf 131953275027624) (lf 9150666052578913616040) (lf 16912449600) (lf 131953275027624)) (node (lf 846779546229620890) (lf 139104664576181) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 13892706439) (lf 4058707078016750108686) (lf 8657969217) (lf 13892706439)) (node (lf 15637815465) (lf 16711885013) (lf 16644333688) (lf 15637815465)) (node (lf 16443154611) (lf 1957999) (lf 136353267253326) (lf 16443154611)) (node (lf 4362592303) (lf 4722911483303528562744) (lf 4362592303) (lf 4362592303))) (node (node (lf 1237015) (lf 62127843434513) (lf 868368) (lf 1237015)) (node (lf 11879686285) (lf 1810649) (lf 12214337590) (lf 11879686285)) (node (lf 101717107859607) (lf 4722875450107926020144) (lf 16108003440) (lf 101717107859607)) (node (lf 1646787) (lf 8389615675) (lf 1646787) (lf 1646787)))) (node (node (node (lf 1597587) (lf 14027399367) (lf 139104664527037) (lf 1597587)) (node (lf 10335993998) (lf 14832804051) (lf 16912449560) (lf 10335993998)) (node (lf 1071953480082866318) (lf 1071984269831225510) (lf 133053390143546) (lf 1071953480082866318)) (node (lf 4501284810151336230938) (lf 1126034063570518194) (lf 4501284810151336230938) (lf 4501284810151336230938))) (node (node (lf 11476885643) (lf 14027432139) (lf 974911) (lf 11476885643)) (node (lf 11745435815) (lf 118761685926086) (lf 11678277678) (lf 11745435815)) (node (lf 102816619602099) (lf 59930564976683) (lf 1876163) (lf 102816619602099)) (node (lf 1126002723126591642) (lf 9298276040563618513076) (lf 1126002723126591642) (lf 1126002723126591642))) (node (node (lf 10134659219) (lf 131405666967751) (lf 196624) (lf 10134659219)) (node (lf 58827831894059) (lf 4501428942933745877018) (lf 11677466670) (lf 58827831894059)) (node (lf 12685058197) (lf 7449960527) (lf 14362165334) (lf 12685058197)) (node (lf 292768064666533936) (lf 136905641238745) (lf 292768064666533936) (lf 292768064666533936))) (node (node (lf 118209782145171) (lf 132505178595529) (lf 16912449552) (lf 118209782145171)) (node (lf 15906218125) (lf 1859683) (lf 12214550582) (lf 15906218125)) (node (lf 101167352135830) (lf 132506789224625) (lf 16107044970) (lf 101167352135830)) (node (lf 1745097) (lf 8255266907) (lf 1745097) (lf 1745097)))) (node (node (node (lf 11208351879) (lf 15638077641) (lf 1139548161054572732) (lf 11208351879)) (node (lf 1859747) (lf 14564368533) (lf 12482723868) (lf 1859747)) (node (lf 35737416622097) (lf 1908841) (lf 13825065024) (lf 35737416622097)) (node (lf 103916399648923) (lf 1126033512673722546) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 112711552835723) (lf 15906513101) (lf 4722915986902753198142) (lf 112711552835723)) (node (lf 12282355879) (lf 118211594469526) (lf 1597603) (lf 12282355879)) (node (lf 133603213631667) (lf 1941613) (lf 16644595832) (lf 133603213631667)) (node (lf 68723570860061) (lf 8121147507) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 12013723795) (lf 131405532717199) (lf 12214255632) (lf 12013723795)) (node (lf 102816082649227) (lf 68725718605853) (lf 11677679662) (lf 102816082649227)) (node (lf 65424767508519) (lf 16175194319) (lf 138552827412566) (lf 65424767508519)) (node (lf 576496490592534576) (lf 136905574121688) (lf 576496490592534576) (lf 576496490592534576))) (node (node (lf 118209782145159) (lf 1080978823360118984) (lf 12214255640) (lf 118209782145159)) (node (lf 4058562945784431853582) (lf 1941733) (lf 133053121708086) (lf 4058562945784431853582)) (node (lf 35737953558553) (lf 1085498367650955440) (lf 133057014022256) (lf 35737953558553)) (node (lf 1876181) (lf 16980598971) (lf 1876181) (lf 1876181))))) (node (node (node (node (lf 1204359) (lf 14430052551) (lf 4722929499901061333052) (lf 1204359)) (node (lf 12550627475) (lf 118211795902611) (lf 14362001432) (lf 12550627475)) (node (lf 97318524477583) (lf 15637995687) (lf 113262180548666) (lf 97318524477583)) (node (lf 136901614297257) (lf 138005152948435) (lf 138555109113976) (lf 136901614297257))) (node (node (lf 7305658333200028598407) (lf 1663051) (lf 1056879) (lf 7305658333200028598407)) (node (lf 1876137) (lf 4353854988144777773078) (lf 737308) (lf 1876137)) (node (lf 132503030849705) (lf 16712016041) (lf 16107044928) (lf 132503030849705)) (node (lf 138001260109995) (lf 136905641320661) (lf 138001260109995) (lf 138001260109995))) (node (node (lf 13892706443) (lf 4058707078566841499718) (lf 8658067521) (lf 13892706443)) (node (lf 12416524455) (lf 14564384969) (lf 1335402) (lf 12416524455)) (node (lf 8929061900174174208146) (lf 139104127393965) (lf 13825294414) (lf 8929061900174174208146)) (node (lf 138551150149804) (lf 7986667575) (lf 138551150149804) (lf 138551150149804))) (node (node (lf 7748434236364146507923) (lf 1071970524325265550) (lf 14362001424) (lf 7748434236364146507923)) (node (lf 12684992683) (lf 6376087631) (lf 136351119769646) (lf 12684992683)) (node (lf 4353710854812276670486) (lf 1974385) (lf 16643981402) (lf 4353710854812276670486)) (node (lf 1728707) (lf 8389615731) (lf 1728707) (lf 1728707)))) (node (node (node (lf 1335435) (lf 13893165191) (lf 139105067245789) (lf 1335435)) (node (lf 1269903) (lf 1089987672217763986) (lf 16107044888) (lf 1269903)) (node (lf 131403384971407) (lf 16040648871) (lf 15369453626) (lf 131403384971407)) (node (lf 136351858475176) (lf 138005018468531) (lf 136351858475176) (lf 136351858475176))) (node (node (lf 10403045515) (lf 112163810721930) (lf 1007711) (lf 10403045515)) (node (lf 1026919682631073954) (lf 119311441748119) (lf 16241279004) (lf 1026919682631073954)) (node (lf 131953275011240) (lf 61030211084387) (lf 13826023502) (lf 131953275011240)) (node (lf 1126003273486450858) (lf 139104933028053) (lf 1126003273486450858) (lf 1126003273486450858))) (node (node (lf 113811198697607) (lf 114912858300615) (lf 3178821) (lf 113811198697607)) (node (lf 12416524425) (lf 16711885001) (lf 16912769148) (lf 12416524425)) (node (lf 12685090997) (lf 7584211051) (lf 138552290541646) (lf 12685090997)) (node (lf 4228341815) (lf 4722911483303528431672) (lf 4228341815) (lf 4228341815))) (node (node (lf 47832447000599) (lf 14027448525) (lf 16107044880) (lf 47832447000599)) (node (lf 15906250925) (lf 1810641) (lf 13087719478) (lf 15906250925)) (node (lf 100617327796375) (lf 4722875450107657584688) (lf 16242221170) (lf 100617327796375)) (node (lf 1679555) (lf 8255332459) (lf 1679555) (lf 1679555)))) (node (node (node (lf 873787397950750854) (lf 14564270279) (lf 139104664395965) (lf 873787397950750854)) (node (lf 1368227) (lf 16443416787) (lf 1335324) (lf 1368227)) (node (lf 1071953480082833550) (lf 127558517047462) (lf 136351925076026) (lf 1071953480082833550)) (node (lf 4501284810151336165402) (lf 1126034063570387122) (lf 4501284810151336165402) (lf 4501284810151336165402))) (node (node (lf 13624369291) (lf 14832738507) (lf 909407) (lf 13624369291)) (node (lf 100616656707719) (lf 972895731106496662) (lf 12215148598) (lf 100616656707719)) (node (lf 133602945179827) (lf 4501501009324950700106) (lf 1597546) (lf 133602945179827)) (node (lf 1548349) (lf 9150688575524852891828) (lf 1548349) (lf 1548349))) (node (node (lf 10403094675) (lf 114912858267791) (lf 229392) (lf 10403094675)) (node (lf 102816082665643) (lf 4501428942933745811482) (lf 13087653934) (lf 102816082665643)) (node (lf 16443220149) (lf 7449960495) (lf 131955757547606) (lf 16443220149)) (node (lf 4722659250934311747632) (lf 136905641238713) (lf 4722659250934311747632) (lf 4722659250934311747632))) (node (node (lf 12282159239) (lf 16174948559) (lf 229400) (lf 12282159239)) (node (lf 8707709976289488486540) (lf 1089996469384528034) (lf 15369420854) (lf 8707709976289488486540)) (node (lf 101167352037526) (lf 1085498367919587536) (lf 16241279082) (lf 101167352037526)) (node (lf 1876169) (lf 8255266875) (lf 1876169) (lf 1876169)))) (node (node (node (lf 13355835527) (lf 14027399305) (lf 1139548160517701820) (lf 13355835527)) (node (lf 1417379) (lf 16443482325) (lf 524316) (lf 1417379)) (node (lf 62126769446959) (lf 16712081641) (lf 14362001472) (lf 62126769446959)) (node (lf 138001394393267) (lf 2007157) (lf 138001394393267) (lf 138001394393267))) (node (node (lf 13691363466) (lf 15906611405) (lf 2056431) (lf 13691363466)) (node (lf 11745419399) (lf 1777753) (lf 13825761358) (lf 11745419399)) (node (lf 133602945163411) (lf 68727060930667) (lf 16913031292) (lf 133602945163411)) (node (lf 68723839311901) (lf 8121147479) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 14161207443) (lf 1071971074416656582) (lf 12482723856) (lf 14161207443)) (node (lf 837765199746654370) (lf 16980353237) (lf 15369355310) (lf 837765199746654370)) (node (lf 4353710855362368127014) (lf 16175194287) (lf 1876058) (lf 4353710855362368127014)) (node (lf 576496490458316848) (lf 136905574121656) (lf 576496490458316848) (lf 576496490458316848))) (node (node (lf 963870385950048390) (lf 1728595) (lf 12482723864) (lf 963870385950048390)) (node (lf 4058562945784431820814) (lf 2007269) (lf 136351656640566) (lf 4058562945784431820814)) (node (lf 66524816023607) (lf 1990771) (lf 136355548954736) (lf 66524816023607)) (node (lf 1026937276964864194) (lf 16846315707) (lf 1026937276964864194) (lf 1026937276964864194))))) (node (node (node (node (lf 1335431) (lf 13490512007) (lf 4722929499901061201980) (lf 1335431)) (node (lf 12550627467) (lf 133605092909203) (lf 737304) (lf 12550627467)) (node (lf 131403519221927) (lf 16040878279) (lf 117660227125306) (lf 131403519221927)) (node (lf 101717040857256) (lf 134706483585203) (lf 101717040857256) (lf 101717040857256))) (node (node (lf 11275411590) (lf 58829979639883) (lf 1056863) (lf 11275411590)) (node (lf 1482925) (lf 4353854988144777674774) (lf 1875996) (lf 1482925)) (node (lf 97318457409704) (lf 136905372803273) (lf 16241279040) (lf 97318457409704)) (node (lf 138001260109979) (lf 136905641320629) (lf 138001260109979) (lf 138001260109979))) (node (node (lf 113811198697611) (lf 4058707078566841499662) (lf 8658034801) (lf 113811198697611)) (node (lf 15637749927) (lf 16711885015) (lf 16107462768) (lf 15637749927)) (node (lf 12416622771) (lf 1080994217999302828) (lf 131955220676686) (lf 12416622771)) (node (lf 4362592315) (lf 2039929) (lf 4362592315) (lf 4362592315))) (node (node (lf 12080816274) (lf 1712209) (lf 737296) (lf 12080816274)) (node (lf 15906218155) (lf 6376054863) (lf 138550143057966) (lf 15906218155)) (node (lf 101717107957927) (lf 4722875450107926216784) (lf 16912449626) (lf 101717107957927)) (node (lf 1859779) (lf 8389615723) (lf 1859779) (lf 1859779)))) (node (node (node (lf 1597579) (lf 14430036103) (lf 139105067180253) (lf 1597579)) (node (lf 1237135) (lf 1089988771729391762) (lf 16241279000) (lf 1237135)) (node (lf 792729753094504590) (lf 130857454813382) (lf 12483117114) (lf 792729753094504590)) (node (lf 136351858458792) (lf 133605898215603) (lf 136351858458792) (lf 136351858458792))) (node (node (lf 11476787339) (lf 113263322349706) (lf 1007679) (lf 11476787339)) (node (lf 1368103) (lf 119311441649815) (lf 16643981340) (lf 1368103)) (node (lf 1466419) (lf 61030211084363) (lf 14362894422) (lf 1466419)) (node (lf 1126003273486450842) (lf 139104933028021) (lf 1126003273486450842) (lf 1126003273486450842))) (node (node (lf 13892968591) (lf 131405666967755) (lf 3162451) (lf 13892968591)) (node (lf 15637881001) (lf 1117012018962530504) (lf 100067235512366) (lf 15637881001)) (node (lf 12416622741) (lf 7584211023) (lf 14362034262) (lf 12416622741)) (node (lf 4228341807) (lf 4464643554372395663416) (lf 4228341807) (lf 4228341807))) (node (node (lf 12282159251) (lf 132505178595533) (lf 16241278992) (lf 12282159251)) (node (lf 12684992653) (lf 1777873) (lf 113261912113206) (lf 12684992653)) (node (lf 828762948696850582) (lf 132507191877809) (lf 16644874360) (lf 828762948696850582)) (node (lf 1745091) (lf 8255332443) (lf 1745091) (lf 1745091)))) (node (node (node (lf 9597689991) (lf 15638012103) (lf 1139548161054703836) (lf 9597689991)) (node (lf 1400995) (lf 14832836821) (lf 11677319196) (lf 1400995)) (node (lf 1071952929991475342) (lf 130857454583974) (lf 138550948364346) (lf 1071952929991475342)) (node (lf 4501284809600976371738) (lf 1099011914909499570) (lf 4501284809600976371738) (lf 4501284809600976371738))) (node (node (lf 13624500363) (lf 15906480331) (lf 909375) (lf 13624500363)) (node (lf 12282306727) (lf 118761685926038) (lf 12483584058) (lf 12282306727)) (node (lf 133603213615283) (lf 4501501009324950503466) (lf 16107724912) (lf 133603213615283)) (node (lf 35738222026781) (lf 9298262528114529304756) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 12013707411) (lf 131405532717255) (lf 1335312) (lf 12013707411)) (node (lf 96218878664843) (lf 4501428942383386017818) (lf 113261375242286) (lf 96218878664843)) (node (lf 9002857885867424759956) (lf 7449731119) (lf 133055269191766) (lf 9002857885867424759956)) (node (lf 576496490592567352) (lf 136905641107641) (lf 576496490592567352) (lf 576496490592567352))) (node (node (lf 14429642887) (lf 16174948557) (lf 1335320) (lf 14429642887)) (node (lf 1433647) (lf 1876195) (lf 12214681654) (lf 1433647)) (node (lf 100617260679318) (lf 1085498367919587504) (lf 16643981418) (lf 100617260679318)) (node (lf 1745101) (lf 8255135803) (lf 1745101) (lf 1745101)))) (node (node (node (lf 11208417415) (lf 15638143177) (lf 1139544861982818492) (lf 11208417415)) (node (lf 1482915) (lf 9003002018649834406036) (lf 1597468) (lf 1482915)) (node (lf 62125695688721) (lf 16175145161) (lf 737344) (lf 62125695688721)) (node (lf 103916399583387) (lf 68727597867123) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 1171471) (lf 14832738445) (lf 2048238) (lf 1171471)) (node (lf 12282290311) (lf 66526426882073) (lf 14362632278) (lf 12282290311)) (node (lf 133603213598867) (lf 139104396091597) (lf 117661569302606) (lf 133603213598867)) (node (lf 139100906021045) (lf 8121147447) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 12013756563) (lf 936862535504150670) (lf 524304) (lf 12013756563)) (node (lf 783720904639398026) (lf 16980353229) (lf 11677810734) (lf 783720904639398026)) (node (lf 4353710855362368126998) (lf 1958095) (lf 868442) (lf 4353710855362368126998)) (node (lf 680003) (lf 136905573990584) (lf 680003) (lf 680003))) (node (node (lf 1269787) (lf 63228026216531) (lf 524312) (lf 1269787)) (node (lf 4058562945234340462606) (lf 16040927459) (lf 138550679928886) (lf 4058562945234340462606)) (node (lf 66524279136281) (lf 4501537042520553046098) (lf 138554572243056) (lf 66524279136281)) (node (lf 1630279) (lf 138555311407290) (lf 1630279) (lf 1630279))))) (node (node (node (node (lf 1597575) (lf 14430101703) (lf 4722929499900524331068) (lf 1597575)) (node (lf 102264984453258) (lf 1089988771796639938) (lf 1875992) (lf 102264984453258)) (node (lf 131403519221903) (lf 16040878247) (lf 12482986042) (lf 131403519221903)) (node (lf 136351858475188) (lf 138005018599635) (lf 136351858475188) (lf 136351858475188))) (node (node (lf 13423149193) (lf 113813212455051) (lf 1056831) (lf 13423149193)) (node (lf 1876141) (lf 4353854987594686316566) (lf 868380) (lf 1876141)) (node (lf 131953275027628) (lf 136905372803241) (lf 16643981376) (lf 131953275027628)) (node (lf 138001260044443) (lf 139104664576213) (lf 138001260044443) (lf 138001260044443))) (node (node (lf 11745222791) (lf 4058707078566841466894) (lf 8658034753) (lf 11745222791)) (node (lf 12416589993) (lf 136903762043081) (lf 16241680498) (lf 12416589993)) (node (lf 12685058227) (lf 1135037413527748780) (lf 133054732320846) (lf 12685058227)) (node (lf 4362592311) (lf 66528440393785) (lf 4362592311) (lf 4362592311))) (node (node (lf 14228553877) (lf 44535523123217) (lf 1875984) (lf 14228553877)) (node (lf 12685025453) (lf 14832836817) (lf 102266795671606) (lf 12685025453)) (node (lf 101717107957911) (lf 4169459615997977296944) (lf 1876074) (lf 101717107957911)) (node (lf 11953940565911115726914) (lf 8389615707) (lf 11953940565911115726914) (lf 11953940565911115726914)))) (node (node (node (lf 1335443) (lf 7896134315035445444742) (lf 139104664527069) (lf 1335443)) (node (lf 10403111055) (lf 14564368595) (lf 16643981336) (lf 10403111055)) (node (lf 1071953480082866342) (lf 130857454813350) (lf 131953878499386) (lf 1071953480082866342)) (node (lf 1531963) (lf 1126034063570518226) (lf 1531963) (lf 1531963))) (node (node (lf 13624270987) (lf 1679437) (lf 974959) (lf 13624270987)) (node (lf 100617059377319) (lf 118211661586583) (lf 16912449564) (lf 100617059377319)) (node (lf 63225878470707) (lf 59930565173323) (lf 1597530) (lf 63225878470707)) (node (lf 1126003273486385306) (lf 136905641074869) (lf 1126003273486385306) (lf 1126003273486385306))) (node (node (lf 927837190347636870) (lf 114912858300559) (lf 3187075) (lf 927837190347636870)) (node (lf 1400875) (lf 4501428942933745877066) (lf 102266258800686) (lf 1400875)) (node (lf 16443187381) (lf 7584210991) (lf 15369683030) (lf 16443187381)) (node (lf 4228309039) (lf 4722911483302723125304) (lf 4228309039) (lf 4228309039))) (node (node (lf 14429642899) (lf 14027448521) (lf 16643981328) (lf 14429642899)) (node (lf 15906349229) (lf 14765719760) (lf 117659958689846) (lf 15906349229)) (node (lf 101167352135846) (lf 132507057856721) (lf 16913309820) (lf 101167352135846)) (node (lf 1679561) (lf 8255332411) (lf 1679561) (lf 1679561)))) (node (node (node (lf 10134610055) (lf 14564335817) (lf 1139548161054703804) (lf 10134610055)) (node (lf 1466531) (lf 16443449557) (lf 12214255644) (lf 1466531)) (node (lf 1450033) (lf 130857051930790) (lf 1597504) (lf 1450033)) (node (lf 103916399648939) (lf 9224471048769685307570) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 7453250302387237781643) (lf 14832771277) (lf 778303) (lf 7453250302387237781643)) (node (lf 100617059360903) (lf 118761685827734) (lf 1335360) (lf 100617059360903)) (node (lf 102816619585683) (lf 4501501008774590709802) (lf 16241942642) (lf 102816619585683)) (node (lf 68723839311931) (lf 9298276040562678857908) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 10403111059) (lf 113813078204559) (lf 11677319184) (lf 10403111059)) (node (lf 102815948431499) (lf 1810525) (lf 117659421818926) (lf 102815948431499)) (node (lf 1499191) (lf 1974511) (lf 136353804124246) (lf 1499191)) (node (lf 576496490592567344) (lf 136904835801273) (lf 576496490592567344) (lf 576496490592567344))) (node (node (lf 14429905047) (lf 16174948553) (lf 11677319192) (lf 14429905047)) (node (lf 4058562945784431853606) (lf 1908965) (lf 131953610063926) (lf 4058562945784431853606)) (node (lf 1515577) (lf 1085498367919390896) (lf 16912449642) (lf 1515577)) (node (lf 1876173) (lf 16980599027) (lf 1876173) (lf 1876173)))) (node (node (node (lf 13355901063) (lf 14564270217) (lf 1056891) (lf 13355901063)) (node (lf 1417385) (lf 1761367) (lf 13825064988) (lf 1417385)) (node (lf 62126769446929) (lf 16175145129) (lf 1876032) (lf 62126769446929)) (node (lf 138001394393259) (lf 68727597867093) (lf 138001394393259) (lf 138001394393259))) (node (node (lf 43433863553039) (lf 8707854109071898132620) (lf 8658067577) (lf 43433863553039)) (node (lf 6715398561535624495238) (lf 14564384981) (lf 1335386) (lf 6715398561535624495238)) (node (lf 6863008549520194945170) (lf 139104396091565) (lf 13825163342) (lf 6863008549520194945170)) (node (lf 139100906021037) (lf 7986896983) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 14161240211) (lf 1071971074416656526) (lf 1597456) (lf 14161240211)) (node (lf 837764100167843978) (lf 138553297895628) (lf 131953073193006) (lf 837764100167843978)) (node (lf 4353683833214512447510) (lf 1958063) (lf 16107044954) (lf 4353683833214512447510)) (node (lf 1630403) (lf 136904768684216) (lf 1630403) (lf 1630403))) (node (node (lf 50029725442067) (lf 102158438002440724053245970) (lf 1597464) (lf 50029725442067)) (node (lf 97318524510375) (lf 15638225095) (lf 12482773050) (lf 97318524510375)) (node (lf 66524816023577) (lf 4501537042520552914994) (lf 136355683172466) (lf 66524816023577)) (node (lf 118211393167559) (lf 2072701) (lf 118211393167559) (lf 118211393167559))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x161608e811f09a1 0x161422b811b08b9 0x161610b81fa88af 0x7622c3c11903b1) (w 0x162e0bc8589823e 0x16360e481c70999 0xdaa2c7c17f03b1 0xfd421c4591823e)) (q (w 0x71c0bd815a8b27 0x165e0bb81708b2b 0x9822ccc0c50651 0x8c42c2459b802e) (w 0x4a2cfc2610b3b 0x7fc10481fb044e 0x168e132836a8b43 0x12a22d2c11b03b1))) (q (q (w 0x73426845a7836a 0x16ae02681128b53 0x16b61f883f30a0d 0x16be0e281c709cd) (w 0x16c627183bb09ad 0x16ce1dd83c309f5 0x16cc2ab83bd09dd 0x167e2cf82628b67)) (q (w 0x3e22dac0b509ed 0x71426745b781a2 0x4f400945b98392 0x1dc04845bb812e) (w 0x16fe0db81d28b7b 0x3da2e0c14f076d 0x8e41ba40f78236 0xada2e1c43b06f2)))) (q (q (q (w 0xada2e2c211042e 0x4fa185c43d0616 0x39420b45c7828a 0xa3c2ce45c981c6) (w 0x173605c830e8b97 0x134427483570636 0xe4a2e7c5270a46 0x12f400945d18742)) (q (w 0x13427645d38a5a 0x10400945d5899a 0x133427584b30baf 0x14ec2eb84e48bb3) (w 0x7140eb45d78996 0x141c1f385148bb7 0x14bc25f80128bbb 0x15941708558897f))) (q (q (w 0x132c29d80128bbf 0x145c25b80128bc3 0x140425a80128bc7 0x1796103825a896b) (w 0x179e16e82db03f5 0x17a626c804d0a7d 0x17ae17182e50a99 0xbe417d81c1082d)) (q (w 0x10f22f6c0a70152 0xd8426845ef86c2 0x9ac0fd45f18a32 0x17d628f85190be7) (w 0x17de27782e109e1 0x17e62a782e10ab5 0x13060fd84c10025 0x10522fdc12d0321))))) (q (q (q (q (w 0x160a2fec2f905f6 0x13b22ffc5590776 0x13a2300c549077a 0x4a301c51b0786) (w 0x155a259c4eb0966 0x181628d84ef02f6 0x5d2303c3c309f9 0x13408846098172)) (q (w 0x18361f184048c17 0x12f62a784bd0155 0x183e17c82fb082d 0x132e2b784cb0155) (w 0x184628283bb0a25 0x10f2309c3a107b9 0xbec1c8461587f2 0x6c230cc2f50c2f))) (q (q (w 0x10c2f1461b805a 0x10c02084d48c3b 0x24c04b81748c3f 0x21404184be8c43) (w 0x189602080908c47 0x187428c4627810a 0x77c0f182b88c3b 0x18ae0e784d08c53)) (q (w 0x18b628c84e9009a 0x18b40e481c70ba9 0x18be02680908c5b 0x18c629383b90a49) (w 0x18ce27483bd0a4d 0x18d628d83bf0a49 0xe4231bc3490879 0x10fc29346398742)))) (q (q (q (w 0x81c130463b8886 0x18fe22385568c7b 0x9dc29585410bcd 0xe841ec464184e6) (w 0x111422485268c87 0x191e18d85528c8b 0x1572324c33d06ed 0x16b62d6850d07ea)) (q (w 0x192e05c835f0629 0xd4326c0b90229 0x1141b0864f84be 0x6dc0da84ae8ca3) (w 0x12ac0da85108ca7 0x195e06c81148cab 0x196628e827d0a49 0x6ec272465b87f6))) (q (q (w 0x6ec2bb465d892a 0xd5428c465f894e 0xc5a331c4d10cc3 0x4a332c1df03ca) (w 0x1472258c4b109a6 0x4a333c51b05c2 0x4a310c6290c42 0xe3a25dc52b0976)) (q (w 0x442334c2f505f6 0x19b6022866b81b2 0xf6a337c34106e5 0xde2338c2f705f6) (w 0x137a339c217043a 0x137233ac57106a6 0x19d633a834f0696 0x4aa33bc39d0795)))))) (q (q (q (q (q (w 0x82c130467981c2 0x19f60dd81d48cf7 0x19fe0dc80d10325 0x61e0c580a1030d) (w 0x62e21b84250b0d 0x642340c2bd0795 0x31c0924683825e 0x1a1e0c584648d0b)) (q (w 0x4a344c33b0801 0xd1a345c07500de 0x6e40c9468d85f2 0x5140a581ac8d1f) (w 0x1a4e08b83768d23 0x1a562ba817b0a41 0x10dc219811901f1 0x1a6619d84068d2f))) (q (q (w 0x37a34dc01f04c1 0x45c0eb469d81c2 0x1a860d981d48d3f 0x762351c0ad02c1) (w 0x1a9e08986a5822e 0x1aa60bc817b091d 0x7ea355c17d0795 0x4bc0ca427184e2)) (q (w 0x7620cac4370856 0x6d40ea46ad82f6 0x1ac621b84250d5f 0xeca0adc12f02b5) (w 0x1a40b046b3852e 0x106c0a984148d6b 0x38c07381108d6f 0x1aee06081108d73)))) (q (q (q (w 0x106c20a81530765 0x1afe0ab86048d7b 0x75a360c31d06e5 0x5ec0c546c38366) (w 0x1b1e14d841a8d8b 0x112e225844f0899 0xbba226c39d0a95 0x134258444f84e6)) (q (w 0xc641e746c98092 0x10dc21285888d97 0x137c08c846a8b13 0x1b3e07a811b0d9b) (w 0x1a62366c4570d99 0x115c1b446d18372 0x1b560be85268da7 0x19a36bc41b0a51))) (q (q (w 0x536031814d0532 0xff40d4810901b9 0x17c14280a50296 0x5c415c80c3031a) (w 0x10f400982c500e2 0x95c12c802f05de 0xafc0fd424f849e 0x1b6615c82b503fe)) (q (w 0x17c36dc2070571 0x93c04880330026 0x199c03b84b70a2e 0x1b76171851c849f) (w 0x95c15c46df8a32 0x1b8602e80610122 0x178c30e80330121 0x90403b824f0dc2))))) (q (q (q (q (w 0xada127c6670dbe 0xada371c2c303fe 0xa3c14882ef0496 0x1b9637186d903f6) (w 0x6340a5814f0839 0xb1437081710186 0x89c177824f0026 0x1b941358233046a)) (q (w 0x1dc25b851f0a2e 0x93e05e86670dbe 0x90412e85c50be9 0xa3c00c824f0a2e) (w 0x199c01082b70572 0xda2370c6df003a 0x1b6c28c46e58676 0x1b9e33380770dba))) (q (q (w 0xd74374c20704c5 0x199c02f861d0dd7 0x1b7428c86e1049e 0xd742f246ed8dce) (w 0x187414185f50bcb 0x1b8c37386ed0122 0x93c333851700ee 0x93e36e85190dc2)) (q (w 0x146428b826f0be9 0x1b860dc849a8beb 0xafc373c2070561 0x1bb612085f50cce) (w 0x1bbe00e80210571 0x97a378c29503f5 0x1792379c04d06c2 0x1bb636f86670dda)))) (q (q (q (w 0x146437ac5f50bc9 0x1bde333851d05c6 0x187628c80490c39 0x147417185190dd2) (w 0x199c21d86f70506 0xd7421e46e98dda 0xb8c37bc5190ddb 0x1492374c6e90a3a)) (q (w 0x81c3334195832a 0xbcc18646f98dbe 0xae4062828506ba 0x1464026868b017e) (w 0x93c28f851d05c6 0x1ba401780130df2 0x1bee3338517096e 0x17d414182bf0565))) (q (q (w 0xb8c28c835d04c2 0x1be4333868b0a3a 0x145c25b80130df6 0xd7413782608567) (w 0x1bec37c86dd0a32 0x1bf6052812a8d17 0x2fc1ee8111030a 0xbcc18680c50652)) (q (w 0xafc15882810526 0x90413085f504e6 0x199c25b851f0a2e 0xd437d86f9049e) (w 0xd7437482b30d16 0xada127c6dd0a32 0x147c28b86ef0b96 0x7437c86e90cce))))))) (q (q (q (q (q (q (w 0xd7413042b3849e 0x6437c82b30b97 0x1342127c6df049e 0x10ac34742b3822a) (w 0xae428d468b886e 0x147404382e100be 0x13a2374c0330d1f 0x10f40ba83f7032a)) (q (w 0x93c12a808700ba 0x8b427f803300fa 0x65601985170dd2 0x1ba615f82c303f5) (w 0xd8408a46f9856a 0x33c06884d1045a 0xcc1278517032a 0x8b20cac4ff0a42))) (q (q (w 0xaca116c0330a2e 0x95434580cf01a2 0x1f4127822d0d1e 0x126c27f85210066) (w 0xae20cac1950a52 0x16842e542558412 0x7d4118851b0106 0x8b428e822b05c2)) (q (w 0x12dc28f8517032a 0xb2c0fd41958066 0x6560ca8090845b 0xa14159c2f3062d) (w 0x12dc28f85170572 0x146c12c8257049e 0x654120861d05c2 0xce434941958a3a)))) (q (q (q (w 0x96604f818c84af 0x168629286770a51 0xada0cac1950dbd 0x974135868b8dd2) (w 0x187414186f484bb 0x654170851b04ba 0xb8c28c85170a3e 0xb8428d82b90a3a)) (q (w 0x53c1da41958a3a 0x49a12ec3d907be 0x652093c129013e 0x1b743338519040e) (w 0x656097837e8253 0x147417182070a31 0xb8c30e85190b96 0x172e094851d00de))) (q (q (w 0x147c28b824d0565 0x98a126c24f096e 0xa04126824f86ba 0x4a4037861d0562) (w 0x14642e585f5057e 0xf7a094c51d05c6 0x35409580c70192 0x4a2126c113022a)) (q (w 0x14741718519040e 0xace17883328253 0x17ca094c1290ccd 0x13413144b784de) (w 0x9cc12d45cb86c2 0x31405f45f386b2 0x18a403b8665061a 0x1c0f281df0972))))) (q (q (q (q (w 0xb8429685cb06ba 0x174a333c1df0a5e 0x4a347c4bf05c2 0x199a23ac47f08ea) (w 0xb8c2ad466783c2 0xe6c1e546938a82 0x54c1db46dd8726 0xb8c2b146df8826)) (q (w 0xb8c25d46f58a92 0x9dc0fd46fb897e 0xf6417d825c8dff 0x13c417184ec8e03) (w 0x120417184848e07 0x1c1e09c81748e0b 0x17ac29f82e10a79 0x10ec09c81b08e13))) (q (q (w 0x141417085068e17 0x153404084a08e1b 0x10dc21281d88e1f 0x118408c84d48e23) (w 0x1362389c6cd06b2 0x121238ac4d705c2 0x101a38bc48305c2 0x109419d871985b2)) (q (w 0xb842af471b8856 0x84c107471d8aa6 0x1c8614d838e8e3f 0x752391c1b50bb5) (w 0x1372392c42d083e 0x3341ee472787e2 0xfc42af472987b2 0xfec09c83988e57)))) (q (q (q (w 0x1cbe1dc84388e5b 0xad2398c27d05a1 0x110c33e4733858a 0x1cd622381d48cfb) (w 0x10e21a3c23b068d 0xcec19947378892 0xde2199c3e50696 0x10ec35e47398636)) (q (w 0x8b6164822c8d7b 0xd1a37fc2750dfd 0x1cee1bc837301d6 0x10f239ec225066d) (w 0xfdc20a473f87f6 0x1aee35d81148e83 0x1d0e019802b04bd 0xf3a3a2c45703b1))) (q (q (w 0x4e41c8474782fe 0x1d2e1f384d88e93 0xc3a3a6c2650485 0x10e23a7c0b5063e) (w 0x10c048475187d2 0xdbe1b783d88ea7 0x12523aac27905dd 0x19f424a475785b2)) (q (w 0xac400f82b48eb3 0x1d7615e86aa8eb7 0x1d7e010801f02e5 0xbba3b0c31906c9) (w 0x16e42684763858a 0x8ec11c82ee8ecb 0x1d1e3a384d08ecf 0x5ca3b4c223059d)))))) (q (q (q (q (q (w 0x16c0b8476b818e 0xc3c06183de8edb 0x2d4187476f8646 0x83a3b9c3230ee3) (w 0x1dd6186830f0042 0xc5a3bbc20b062d 0xf622ccc30d0b32 0xe843a047798636)) (q (w 0x1df632e84d08ef7 0xe3c1cc8149076d 0x1dfe0bf81d4876f 0xb4a0f3c44b03cd) (w 0x1e061fa844b8102 0x1e0e2dc81390b19 0x1d023c2c0770b19 0x1e261d3878785b6))) (q (q (w 0xdca3c5c5e70e81 0x13c048478d8636 0x1e460bf87348f1f 0x91a3c1c78309a1) (w 0x5e40ec479383fa 0x1e5e1a484388f2b 0x2fa0a1c0970285 0x78c14440bf8126)) (q (w 0xece17d83b28513 0xbca1dac2fb0769 0x77c10742f38132 0x50604b8140841f) (w 0x36a145c1e30515 0x25406f40db812a 0x37604a80dc81bf 0xa32143c1e3050d)))) (q (q (q (w 0xbec1d8428d83c6 0x4fe04b813e8763 0x8aa2e0c2fb0b81 0xbe41a2422b83c2) (w 0x8a60f08228868b 0xca22cec1e10b39 0x25c2e3432985ee 0x1b2602186c88b8f)) (q (w 0x1a72359c2fb0d65 0x77c38f469d812a 0x1b7e14d86de8e3f 0x19b213fc1dd04fd) (w 0x7142df466d86c2 0x19fe1f4867e8b7f 0xb3a36cc6290db1 0xf0c21c479987ce))) (q (q (w 0x936020824c8f37 0x4a049c0930025 0x264009409d813a 0x25604a80128133) (w 0x4a04bc0970025 0x131c009409b8136 0x13162628012898f 0x4a249c4930025)) (q (w 0x130c00944c98992 0x4e22a80128987 0x2aa002c0050155 0x3c055400b8016) (w 0x2ae25c80aa801f 0x1b7a179c2f505e5 0x79404c445585f6 0x2ae29880aa8133))))) (q (q (q (q (w 0x131225cc537098d 0x127424944c58a6a 0x131e29c84c88927 0x4a261c5330985) (w 0x110c2df401388be 0x13261de859488bf 0x13422cac1cd0cfd 0x7f412d45bf8b1a)) (q (w 0x171e0b385c68cff 0x10f236fc73f0ec9 0x10ec36f479d87ee 0x2c00280968f3f) (w 0x1e8e1f884388f43 0xdda3d2c225059d 0x110c26847a78476 0x1eae1fb84e50f53))) (q (q (w 0x3723d6c03101b9 0x1ebe0d881ad01c6 0x176a3d8c00900be 0x111c26847b3836e) (w 0x89416a47b589c6 0x1c8614887208f6f 0x1ee61c882930731 0xcca3ddc7b10511)) (q (w 0xd5c26a84df044a 0x1e8a199c43d06ba 0xbf421e47bd86a2 0xbf614f85b107b2) (w 0x10f23dfc6750871 0xd4421c47c186ae 0x1f16017822a8f87 0x10f23e3c26104b6)))) (q (q (q (w 0x13723e4c2b1060a 0xbc427284d90666 0x1f2e37384d48667 0xcce16d83330e41) (w 0x1e0c1c982970ea9 0xccc120843d06ae 0x1f3626984db03f6 0x1f2426b82fd0871)) (q (w 0x10e217ec3f106a2 0xafc11687c98b62 0xd4426d84d305fa 0xeec21c42fd87e2) (w 0x1f4626e83510f9f 0xac43e9c1fd0485 0x1f463e884d70fab 0xe8c17784e304ca))) (q (q (w 0x8943e682fd052e 0x13741a884d907e2 0x134c26d81fb0666 0xde4075868c85fb) (w 0x1bb426a47cd86e6 0x8943e842fd85fa 0x138c26a835109b2 0x1e0c17782650746)) (q (w 0xf943dc8333052e 0xbf41c783a709ca 0x137426984db03f6 0x1b9c33a87c88fa3) (w 0x1e0c1f287d1089e 0xa5c1d383a309ca 0x137417e87b9071e 0x134c26d81fb0666)))))))) (q (q (q (q (q (q (q (w 0x1f461ab827885fb 0x1de413c47d78dbe 0x13543eb87bd0b62 0x137426c82810526) (w 0xccc17e828f05de 0x1f5e26984db03f6 0x1f6633a87a309b9 0x10643edc0ef0689)) (q (w 0xf623c3c7870fbb 0xcec3ec85b10ec2 0x137c33a878709ca 0x1f5c1ae844f0dbe) (w 0xa0426c829309ba 0xbf414782ef04ca 0x134c26d81fb0666 0x135417184d885fb))) (q (q (w 0x1d8614087148667 0xbf617e86ed0665 0x75a369c2650da5 0x112c24a47d78cba) (w 0x112e11284cf05ae 0x137238cc1b90e31 0x1c6424a47d98f86 0x136426784df0676)) (q (w 0xf841fd83f709ca 0x1de23efc4dd05fa 0xa043ea43a38746 0x99436f83a30f92) (w 0x1b404c47d585de 0x1e7c21c47e180e6 0xafc11685b10fc7 0x89422587df0faa)))) (q (q (q (w 0x7ec26e84d506a2 0x10ec1f084d309b6 0x112e17e84d907f6 0x13740dc869909bd) (w 0xbfc2fd83948fab 0x9cc2f987cd0dbe 0xa6c16b82230faa 0x20427281b90522)) (q (w 0x125404082d3092a 0xcec36945fb85ae 0x137c3eac6750da7 0x17ec177844f0fbf) (w 0x1f8a2fdc4e509ba 0x1d1a3f1c3e10cea 0x1f8c13987cd0632 0x8b423b84e30b62))) (q (q (w 0x112c2fd82bb057e 0xf8426984db03f6 0xfec26783f70876 0x1f2a17ec2fd09b2) (w 0x1d8438a82e3057e 0x136c0fd84d905fa 0x16c43ec42fd89a6 0x17ee3be84068897)) (q (w 0xfc416b874787fe 0x1d5c3a347618676 0x10f41ab84df0676 0x1f0426f474787e2) (w 0x1d1e3a384dc8efb 0x75a3e5c0610511 0x1a941bb47e38376 0x1f9e1de84388fcb))))) (q (q (q (q (w 0x2c00780050961 0x1fae19c82b28fd3 0xe6c268817f0795 0x8e423b878b057a) (w 0xb7426d84d305de 0x138c166843105fa 0xf2e17e84d703ea 0x1d943c187bb0725)) (q (w 0xbf40fa83cb0742 0xbbc13a87be8797 0xb3416e84dd07e2 0xf2c17e81f50b62) (w 0x75a3ddc74709ca 0x6cc26f84d108ae 0xe843bd8419067a 0x139416e83cb0f76))) (q (q (w 0x1eb21e5c2fd0e8e 0x106c0d681ab0686 0x2d40c647ad85ba 0x6f403b870702e2) (w 0x16fc3b287830f5a 0x1e0e350841a8b7f 0x133a3d6c1390f59 0x13343d687bb8d5e)) (q (w 0xfc424a86a10fce 0x13742df84d102fe 0x139417e847709c6 0x1eb633a83cb0e8e) (w 0x5fc3d6833d0f05 0x138c2df847709a2 0xbf43a384e505ba 0x8e43b145bf8796)))) (q (q (q (w 0xb741e585bf0ef6 0xf2e17e874709ca 0x9d43ef45bf8f3e 0xfdc27284dd05fa) (w 0x6dc3bf47478796 0x138c2df847709a2 0xfec26783f709ca 0x1b40b845bf8796)) (q (w 0xc6c39d47838276 0x1b461f886d08f3f 0xde23d6c12d0b2d 0x137a3efc31b0d3e) (w 0x6dc16c87df0da2 0x1b7c3a384d1092a 0xfec27284cf0b7e 0x13741e5843b07ee))) (q (q (w 0xc7c07381248797 0xcf41b983770836 0x6cc39a45bf86ae 0xf2c26c46d18836) (w 0x1b7e14282b88797 0x81c13086c900de 0xb8c26a835d04d6 0xae23a3c4d90e2a)) (q (w 0x1d1c1e547df841a 0xb241d142fd85fa 0x1d1e22484d08797 0xbf43d5877d05fa) (w 0x134432e840485fb 0x1eae03780948efb 0x13641f682d70ef9 0x139417e84e1073a)))))) (q (q (q (q (q (w 0x134c26d81fb05b6 0x1fb61ac843c8efb 0x13723bec77d09c5 0x8943cc47ef8d12) (w 0xdf419784008fe3 0x204168432f859e 0xcec2fd84e48803 0x139416b84df09ba)) (q (w 0x136416d877907da 0xa6c3be82fd09c2 0x134c26d81fb052a 0xd961a683648bf7) (w 0x10123bec12d06fd 0xfb416c87f38376 0x1fde27187f5873a 0x1fe6039806d0961))) (q (q (w 0x9e23fdc34d0871 0x1dc15b47fd86ba 0xbbc3fe843c8fff 0xb643f747fd8bf6) (w 0x640494801873a 0x19de1dc86769007 0x201e268880582fe 0x76a404c3ed0e5d)) (q (w 0x19dc27284190366 0x137c268817f08ae 0x1a8635084189017 0xaec14b880b08ed) (w 0x134c26d81fb0ffa 0xbf427084e30bf6 0x11dc15e88068ffb 0x1d660bf8758900f)))) (q (q (q (w 0x10e23fec7c10ff9 0x5dc0ec480b87d6 0x203e0bf8588901b 0xfe426787650d5d) (w 0x5fc24a867709ca 0x20462688477057a 0xd44409c2250485 0x201c1fc84e4902b)) (q (w 0x7f440948078eca 0x10d43c282b709ba 0x13941fc87ba8f0b 0x11dc0bf87850eb2) (w 0x99426a84d1092a 0x1ff440884d705de 0xbf427085fb09c6 0x13941f088008eb3))) (q (q (w 0x76424a876507f2 0x134422b847702fe 0x138c3ac844f09be 0x1ff42fd82fd09c2) (w 0xe74272475989b2 0x200639784e28f77 0xfe426786af0929 0x13440bf880509ca)) (q (w 0xafc26b8477100e 0x136c0fd87590576 0xbf427084e309a6 0xbcc2cc46af8ffa) (w 0xafc26a844f040e 0xbf426c871505c6 0x17ec26984db03f6 0x1abe35787fd0876))))) (q (q (q (q (w 0x137a3acc1bb0f21 0x1f4421e47918ff6 0x7ec16487d185de 0x17ec37684d309b6) (w 0x17ec3aa47fb8d5e 0x134c26d81fb0592 0x20341ee47fd8d5e 0x1f763ee8414900b)) (q (w 0x204627288078756 0xa7c409c31b0ee9 0x1e1426b481789a6 0x9e417984d1102e) (w 0x136c0fd82c905fa 0x1354132843b09a6 0x205e0b482b48f0b 0xc6c14983df061e))) (q (q (w 0xefc26684d70ef2 0xbcc1a884390782 0xbf427087fd09ba 0x1e1426a843b07c2) (w 0x136c0fd82c905de 0x1abc3fd85fb09a6 0x137436984e48f0b 0x1b4e21a876507f2)) (q (w 0x1f5626f87d509b9 0xf740bb874509a1 0x1b4c3ea84e50756 0xbbc3c2844f09be) (w 0x7ec16485fb0ff6 0x136435784d309b6 0x1c6e0dd871a8da7 0x134424a84dd1022)))) (q (q (q (w 0xb2422784df09b2 0x133c0da81d68e8b 0x115c3a287d707f2 0x137c21b849509a2) (w 0x1b4c19982c9089e 0x136c0fd85fb0d5e 0x54c1d945fb89a6 0x1b4e1f682ce8d5f)) (q (w 0x106a3a2c01b0571 0x1f62357c4150d5e 0x1e1627183b907da 0x9fa3eac4db0fd1) (w 0x9ec3d241e783ce 0x1f5e13d82ce84ff 0xadc158805b0515 0x13723fdc2030fd3))) (q (q (w 0x80c18647fd86a2 0x85410883729023 0xddc10c83749033 0xea61d483909037) (w 0xac23efc0790fbd 0xe74344481d8406 0xc5c10a830e8d13 0x6c40df80dc903f)) (q (w 0x1c2e385873e9043 0x1362411c17703a9 0x83415b48258e4e 0x20a60a38140904f) (w 0x106a415c1b1035e 0x1843d8482d8332 0x197632e877e8f63 0xbbc13b82750bf5))))))) (q (q (q (q (q (q (w 0x1fee0f887fa8eff 0x7bc1ab831d0f99 0x13843c284d8905f 0x20c609c816e8f0b) (w 0x1f523ffc2030ffd 0xb0c2254833837e 0x112e3c282fd0efe 0x137422583f109b1)) (q (w 0x1dfe16187c88897 0x13323c8c44b0f21 0xef42d887c98ffe 0x1e1417e84e30f22) (w 0xd343c282fd0efe 0x112e412844b09be 0x16c63fe87cf09c5 0x135c3ec83bd0f91))) (q (q (w 0x1e1417e84e30b62 0x762225c44b05d2 0x1c9c22545b18d9a 0x1d4413444b89b2) (w 0x1dfe03a82b68e4f 0x10523c2c021017d 0x1e141864791867a 0x5140a14785861e)) (q (w 0x2f43e4c17502e6 0xd5c3cf47cf80e6 0xadc01e87928f3f 0xa3c2ce47938122) (w 0xb1c16081fa8ffb 0x2096190830c8fff 0x209a408c3211021 0x84c3ba483580f2)))) (q (q (q (w 0xa6c12e4837861a 0x20ee18d87791073 0x161614a82370b09 0x20f60f8832504b9) (w 0x740618169017d 0xf6a41fc2b70626 0x502420c3ad0302 0x210e0d581af00ba)) (q (w 0x21160f8821904b9 0xf72423c13702e9 0x54c1da48498302 0x21360c183de9097) (w 0x7d42fd484f8646 0x8cc3b1485183e2 0xfb43e148538462 0x1f0e26c84dd09c2))) (q (q (w 0xd923e9c2650fa5 0x135c3b0876304ca 0x137c19d87c3077e 0x136c12e83190636) (w 0x112c26c84dd09c2 0x1fa23b0c4e510a2 0xefc26b87630fa6 0x134c19085e70f86)) (q (w 0x8941a884e109b6 0x1d8442884d909ba 0x1d343b147d38896 0x1fec41f85e703fa) (w 0xf7c3e183bf09ae 0xbcc27084db0fa6 0x1374112835109a6 0x1d363b0844b09b2))))) (q (q (q (q (w 0x1f623b0c01f0e3d 0x1d3416284d7077e 0x112c27084d907da 0x1f0e1d288488e9b) (w 0xd923e9c0ef0831 0x4e40d643658676 0x20fe19f84168fb3 0xe42419c14b1065)) (q (w 0xbf23e5c38f0f96 0x2126225874d0642 0xf641cd87ef09c9 0x1d3417e82cb1092) (w 0x1d2e272874b0896 0x137c3f7c6ff105d 0x214426d84d30e96 0x13623a5c74d05fa))) (q (q (w 0x1d2e3a584e50eae 0xe843abc32107b1 0x1d3417e82cb0e96 0x88c33f444b8896) (w 0x19d233fc2a1059e 0x81c186474b8636 0x9f4150474d86ba 0x8242cd82b68543)) (q (w 0x20be1d581fa8b37 0x6b2403c80703f5 0x54c0d6484980b2 0x7c40ff87e890ab) (w 0x2166016825e90af 0x2fa306c39d0c19 0x1c415a485b8032 0x8d41b9485d850a)))) (q (q (q (w 0x9b6136827090bf 0x982138c2850569 0x1f1610385e50f8a 0x4fa430c1ff0f8d) (w 0x217c3e64863828e 0x219609e81b090bf 0x10e2433c1fd0549 0xa3c145474b8e96)) (q (w 0xadc02d86e690d3 0x8742cc486b840e 0xcf4357486d861a 0xfb43df46af83ea) (w 0xd74100882490df 0x21c606080be904b 0x106420a82390fb5 0xc8c0c183da8fb7))) (q (q (w 0x21d60fa834490e7 0x96a43bc27d0545 0x7f415348798ed2 0x1aae1ce86aa90f7) (w 0x135a43ec2130f8d 0x21fe1bd83bf10ae 0x2206225820709a9 0x135c13e83bf0cfd)) (q (w 0x9ec04686da8cff 0x2204130825b0ed2 0x112c26a8851096e 0xb641f184d309b6) (w 0x1da624a84e509b2 0x214425b82bb0cfe 0x134c26d844b09aa 0x139426c82d907c6)))))) (q (q (q (q (q (w 0xefc3df467f892a 0x1da426b84e507c6 0x1da441d87f68ed3 0x136433f82ef09a2) (w 0x112c26a8851096e 0xdec24a84d309b6 0x1974268467f89ca 0xbbc16584e308ee)) (q (w 0x135442884b705be 0x7bc26984db0896 0xd7433f84e105fa 0x138a32ec44b09aa) (w 0xefc437467f857a 0xfb440082c509ae 0x1da627084d90cea 0x135c1b983bf0e95))) (q (q (w 0x12dc11682c5067a 0x197426984db10a2 0x1d2e22584d506b2 0x11dc268817f0fc9) (w 0x134c26d8851096e 0x19742fd833d06b2 0x1d2c271844b09aa 0x21f23a5c4e107da)) (q (w 0xd643a587bf83de 0x135442884b70ed2 0x136426984db0896 0x1da63fd85e68e97) (w 0x214425b874b05de 0x112c26a84d309b6 0x80443c47f78cba 0xfb43fb84d704fa)))) (q (q (q (w 0x13842f382d709b2 0x214425b874b05de 0x112c26a84d309b6 0x13641f687970cba) (w 0xbbc27085e710fe 0x136c42884b70e96 0x197422584d509a6 0x1e5e10087c68e97)) (q (w 0xd7432e879d0e95 0x1efa225c44b09aa 0x1ea4225465d86b2 0x1d1c225474b89ca) (w 0xcf43c6474789be 0x1ea626d84d3045a 0xdcc3dfc40f07b1 0x1ea417785e7064a))) (q (q (w 0x112c3da84db09a6 0x1de23d4c7470e96 0x134c37f87f78756 0x1ea417687b509b6) (w 0x1d1e225874b0e8e 0x1344224835709bd 0x9f4369444b8896 0x112e22587468da7)) (q (w 0x8b23a3c31b0619 0xa5c1da474b84d6 0x1ed60a983da8f53 0x5bc0b9806d0285) (w 0x87406483289003 0x7402d809290df 0x21f605d811290f3 0x13b243fc3f109e9))))) (q (q (q (q (w 0x13ea440c4f506a2 0x6ec27e488382fe 0xadc147859e910b 0x1b92443c2550412) (w 0xf9434c46e58696 0x1a7e34f81108d33 0x1f02444c11b03ad 0x2c259488b87f6)) (q (w 0x125a446c4f3001e 0x223e16e8885910a 0x1f02448c35109e9 0x40c438489387ee) (w 0x1f1c27648718032 0x7bc10982171122 0x8d43e348918692 0xd242ea8260912b))) (q (q (w 0x13d41a884ed06a6 0x2236002888c912f 0x226614b828f071d 0x44a44dc1190f65) (w 0x442180c30106e2 0x9cc27b489d8242 0x13d41a884ed0696 0xa3c1444897912e)) (q (w 0x228615084f8913f 0x228e27b834b09e9 0x228a450c3f71141 0xd2412f88a584e6) (w 0x51c20c48a7808a 0xc0c45087cc9153 0x81c2778637022a 0x13c427a834b09ee)))) (q (q (q (w 0x229c1258227006a 0x10bc1a482bb008a 0x18de44b81fd0866 0x18dc266835309e9) (w 0x44c34e81148c6f 0x22861fc841a8d3b 0x2244453c1f50599 0x1bca448c897040e)) (q (w 0x133431b88910456 0x8b231bc4f506a6 0x1e3427984eb067a 0x13dc1a488a50c6e) (w 0x1bca448c4f50696 0x1e3444887cd046a 0x13dc45286370636 0x13d41a9834b099a))) (q (q (w 0x2c418746378692 0x18de31b88809123 0x8aa44bc04d04c1 0x20c25948a58462) (w 0x13cc44648ab810a 0x22b609e81ac911b 0x22be0d5808501b9 0x6aa458c0b1021d)) (q (w 0xdda459c1af00ba 0xefc43b48b581ce 0x22de040859490ef 0x9a45cc22505a5) (w 0xbc419b40278196 0x20e641c83d89177 0xada45ec1490281 0xc5245fc2b110f2))))))))) (q (q (q (q (q (q (q (q (w 0x5e40c546a38d46 0x1a5e06886969183 0x1094461c17903a9 0x51c0e148c5886e) (w 0x6d446248c781ce 0x23260b581b0918b 0x954465c869056d 0x16404b48cd8412)) (q (w 0xe3c0a4813e919f 0x229413048d18732 0x172a469c5cb114b 0xc434e48d5840e) (w 0x1ff415b48d7822a 0xd446a47fd84c2 0x23660da88c291ab 0x1eca46dc0d91055))) (q (q (w 0x2e40b948dd823e 0x2386056816291bf 0x238e04a80930229 0x23960ef81e10b95) (w 0xd8402688d50221 0x18f61b0863c91ab 0x239e21b84250f29 0x23a603a806f097d)) (q (w 0xc3418b80c5017d 0x95414782b691d7 0xd7433d42558412 0x120c03784748cf7) (w 0x23be103831691db 0xae2478c20711d5 0x194c0ea48f39196 0x23de08d879491eb)))) (q (q (q (w 0x23e617a82f70e99 0x81c37587fd0db5 0x23ee113825e8ffb 0xdcc40c821d056d) (w 0x1ca40a5818491fb 0x104c42548ff87ba 0x39407880369203 0x6400d831681e3)) (q (w 0x241603082b49207 0x241e039806d0ba5 0x1ea410c8210359 0x242484c0010012) (w 0x1cc467490b920e 0x1cd2486c17302de 0xc6c187490f8376 0x119446087169223))) (q (q (w 0xf407d49138252 0x19ee024867a922b 0x75a489c2e11225 0x4a40da89178232) (w 0x4dc38684650946 0x10dc212806d02e2 0xd0e1a1841a9233 0x243448c80bd097d)) (q (w 0xb84297891309e2 0x24662c785629227 0x119248dc17f0315 0x1b4347491d8b0e) (w 0xe742b2468f80e6 0x8042f3491f8ac2 0x5dc48e81289243 0xb8421b84251226))))) (q (q (q (q (w 0x10dc212880c9227 0x4a417084650232 0x4a41708686923b 0x10cc21285a28d0f) (w 0xf7414d82ee8867 0x97c11381fb045a 0xc6c190871d0866 0x1a1c0bf856306ba)) (q (w 0x10c29785f90632 0x46438b87091226 0x247409482e108ca 0x89c1ae825e8867) (w 0x17e41ef82ed045a 0x244c02182e10a5e 0x2464219891d0e12 0x4a423287170232))) (q (q (w 0x10ce1708437084a 0x168e12f82270459 0x5e4343c4370cf9 0x4a438b868f0bee) (w 0x1c32489c2e10946 0xb8425183f9118a 0x177c21e87170252 0xd8434785f71226)) (q (w 0x244e21987090e2a 0x1c3431180210d4d 0x10dc2128179118a 0x98438b81290946) (w 0x244c048870906c2 0x1c542f582e10bd2 0x6840ba46a78866 0x84491c115123b)))) (q (q (q (w 0x2441b082610c46 0x10942cb81d4924b 0x4a438681b5086e 0x2494043805d0946) (w 0x24438486a709e2 0x17ac17085e91226 0x24222cbc4330e2a 0xd404881150172)) (q (w 0x17a412f85970066 0x10cc38a83610bd6 0xf7a2cbc2e10e12 0x2e427846a7901a) (w 0x1c5c219871511ce 0x165c139871d023e 0x4a417084650e12 0x31c17683de8e1b))) (q (q (w 0x454070812b0192 0x1c34089859704e6 0x17a4384871506c2 0x24642f582e10866) (w 0x165c139871d023e 0xb8409484650e2e 0x10ce3848437084a 0x165e1fc83a10e91)) (q (w 0x16422f4c32506e5 0x16461a6844904d2 0x13a22f5c4410ea1 0x15322c6c58d0c56) (w 0x15f2315c4f10786 0x1425c470d8892 0x12fa3a8c56b0016 0x442473c00b000a)))))) (q (q (q (q (q (w 0x24c087491386be 0x2ac0058005012a 0x43c01588029233 0x7e43e548038222) (w 0xfec0a0492585f6 0x2462493c1af0352 0x9f41bf4919801e 0x24a6148828a86ff)) (q (w 0x1a62495c2690dc9 0x178a496c1bb05b2 0x364002892f801e 0x24ba498c51f01a6) (w 0x24be28f80050016 0x1702495c4271255 0x178a2e0c3910f72 0xd6c0874933808e))) (q (q (w 0xde411c868c926b 0x24ac291493786ea 0x24ee112851c9273 0x24ca49ec05d02e9) (w 0x11c04a49338082 0x24d41ad811301aa 0x2142f149358242 0x73427f493f8106)) (q (w 0x2e405e84d1127e 0x72c49f84fe9283 0x25042c684e90176 0x16a62d484fe9283) (w 0xc5c0ba813b05e5 0x13a4268835f1266 0x250e28b81cb039a 0x251628e827d0a35)))) (q (q (q (w 0x6aa4a3c81f041d 0x30c08749498296 0x251c4a1494b818e 0x253e1128248929b) (w 0xa22421c1bf1085 0x254e1c989518522 0x242363c6c70765 0x25043834955805a)) (q (w 0x256608f892a92af 0x6ba4adc0470121 0x25224aec0d30d72 0x30c0864949828a) (w 0x1b1c1d8495f818e 0x1b1e1af81148763 0xb140c64961816e 0x259603b860892c7))) (q (q (w 0x18844b3c05d0c11 0x16e44a0496980ee 0x1740ba896912d7 0x13a4b4c0770c42) (w 0x2e44b5496d8172 0x16a62dc85a892d7 0xac018896b0d8e 0x1bfc1bc496992d2)) (q (w 0xad4030860892d7 0x31c06f88b092df 0x5d40a2818d013e 0x10416280b906be) (w 0x18844b780770b7a 0x1dc4b485bd0082 0x5140ba49698b52 0x25be2d4818d016e))))) (q (q (q (q (w 0x11c000835f0d39 0x25a64b485a9016e 0x16bc27f81cb09d1 0x4a4b8c9690b5f) (w 0x6a24b9c0470082 0x257c0c281450296 0x22400980d912eb 0x25cc4b8807500ee)) (q (w 0x1bbc01088ca92ef 0x10ec1fd811512f3 0x71c22c497b9292 0x684363497d88ba) (w 0x25f431080b702ea 0x25cc4bb8091010a 0x4dc30446c792e2 0x5360a682b492e7))) (q (q (w 0x1b1c037897312f9 0x1d44ad46c792e2 0x25f6085843c92ef 0x25dc04a806f0122) (w 0x5324bfc97101b2 0x254037897f0346 0x25fe4b880d912ee 0x6244c0c0cd061d)) (q (w 0xb1439481848313 0x25c41fc83b50312 0x14840e384f48313 0x148c13483649307) (w 0x13da1b2c4270a52 0xd940e384fd12b2 0xf6418c87791306 0x61c0a7862d058a)))) (q (q (q (w 0x25c436383f90312 0x5d421e81090216 0x1bc04881090216 0xa14179828300c2) (w 0x3644bb809512fe 0x1dc310410b92e2 0x178c0e384eb0313 0x3644bb810b0022)) (q (w 0x71c455410b92e2 0x1b1e04186210bc6 0x9a4acc0b702e9 0x9e15b8023043e) (w 0x69c10fc35f0879 0x1762085c9710216 0x3d40238933038e 0x1042de89748bb3))) (q (q (w 0x25ec3634975810a 0x5140a581a90112 0x25d42ec895f030a 0x25824afc9710216) (w 0x1dc3108961808e 0x25c4085897512be 0xc4b6884692bf 0x25dc162818692ef)) (q (w 0x1340858975056a 0x1bc4b880830122 0x25cc0c2497592be 0x6a421d814b1296) (w 0x1bc4ba80610362 0x25c4085895f0106 0x21ac1eb874c8217 0x25d614181fa92bf))))))) (q (q (q (q (q (q (w 0x2444bbc95f009d 0xbcc00180090106 0x30c0c6862907f6 0xadc18183d892f7) (w 0x25fe1458293051e 0x260e49781c90fa9 0xfec4bf89630569 0x18824bfc0c3031a)) (q (w 0x2616042897992f2 0x163403b897b12fd 0x25e24bdc9710216 0x52c0d480850106) (w 0x1dc4b883fb12f6 0x25e6085858d02ca 0x188401082c5056d 0x6c40c680850106))) (q (q (w 0x30c0b289791292 0x42c2c6807712e2 0x188402187d092f3 0xa3c14882b70036) (w 0x1c1c14581f103ea 0x664048819b108e 0x163403b817512e2 0x1b340ed47d18216)) (q (w 0x253c30e497b884e 0x1f044bd851d0a42 0xf43e882b903fa 0x6cc0cc819b0122) (w 0x211c0bb8437086a 0x163403b817512e2 0x26044b141998216 0x3340c647d1856a)))) (q (q (q (w 0xbbc13c830f0ef2 0x7d4149828f0522 0x10c3e8828b03e2 0x6c46587de8fa3) (w 0x10ec17987d10c42 0x1c1c314808b035e 0x211c0cc8175028a 0x16344b8807712f2)) (q (w 0x83401341998216 0x6642de80850c42 0x163403b8971108e 0x1882013c9790216) (w 0x5d20ccc02d0036 0x2140d086210dde 0x1dc15c81990b7a 0x20c09b814c8ddf))) (q (q (w 0x6320a6c0770dde 0xbcc06e80a512ee 0x211c14280910186 0x18a400180090106) (w 0x1634013814d00ee 0xa2a377c9710216 0xadc00c828f0e0e 0x24401681990c42)) (q (w 0x1634013814d00ee 0x53637789710216 0x68431080bd02e9 0x9c377814d010a) (w 0x42c4b8858d00ee 0x42e00d8090804f 0x5040d6414d856e 0x1bbe467878e8333))))) (q (q (q (q (w 0x662085c0750215 0xfec45641998d22 0x22b605e87068fa3 0x23ca226c44d0a8d) (w 0x109c35548f387f6 0x135a355c2bd0862 0x105a4a7c4ef039e 0x16449349638742)) (q (w 0x183427d49718352 0x25e61b088d292ef 0x69e21e81a70229 0x105c4bdc23b0689) (w 0x71c446497f8832 0x71c24d4981925e 0x71c28e4987892e 0x71c27e498989e2))) (q (q (w 0x25f40d8498b8a52 0x7bc0f882de931b 0xfec02f8392931f 0x25ec20c49918fa2) (w 0x21f6481887c92f7 0x264e1fd82f3061d 0x265600b801d0225 0x37a4cbc34f06d5)) (q (w 0x252c4ccc113005a 0x266e06380c3013e 0x1fbe0f881e90fdd 0x106a360c3570d81) (w 0xd5c1ba499d8bce 0xb8c404499f8636 0x10061fa84009343 0xbba4d1c35706ed)))) (q (q (q (w 0x87419449a58dfe 0x26a61eb80cd134f 0xde24d5c323061d 0xfdc31c49ad86b2) (w 0x13ec15e84788c73 0x26c610c8328935f 0x72e0e581c509d1 0x14a24d9c0931219)) (q (w 0x14842f881171256 0x45408683a10a46 0x63c0b58143126a 0x178c06a8517039a) (w 0x4360e2807300da 0x434495c0b902dd 0x237c046845d125e 0x24aa086c1c507ba))) (q (q (w 0x4361ee810d0292 0x14842f883a106c9 0x2434126806d0286 0x2bc193817302de) (w 0xf7c18c810d0142 0x145c0e6818f07ba 0x250a086c1c508ba 0x11c026808d041e)) (q (w 0xc6c190824d0d3a 0xd960e2818f06be 0xc3c21e838105e5 0xf640e2851706be) (w 0x7c40fa8278926b 0x2e41b289349287 0xaec28d82bd0a4e 0xd960e2847d0396)))))) (q (q (q (q (q (w 0xd9403b896911bd 0x5ba1b2c1cb031e 0x18842e949358292 0x19361af864c92d3) (w 0x10724dac02d021d 0x26de0fa82db068a 0xd960c783650b51 0x44a31ec0450c79)) (q (w 0x31408949b5936a 0x20c4b449b98192 0x26ee03b85bd010a 0xda24dec327126d) (w 0x258a4dfc449023e 0x104335496387ee 0x27060e384ec8cd7 0x14cc21b842d0f6d))) (q (q (w 0x22ac396853704fa 0x71c0f188e50a56 0x1b1c04980990ba6 0x2143118083127e) (w 0x12ea363c09100fa 0x27024e1c09311ca 0x17c607a85f106c2 0x6b40d780d9119d)) (q (w 0x13bc0e3851a9383 0x271e1a98438938b 0xbca2dbc3530b6d 0xa7c21942f383ca) (w 0x21e60f188788867 0x24a2480c29b1201 0xbe41a3492980be 0x1e361ab878c868f)))) (q (q (q (w 0x1eca483c077120d 0x110437247b38886 0x21961fd88648dcb 0x18323d0c00f0f41) (w 0x110434c460d887e 0x21de17088768d33 0x1632458c35f1161 0x10ec4c945d98bb2)) (q (w 0x23be1ae88ee9327 0x20f24acc07912b1 0xefc150483d83e6 0x197610b865c8543) (w 0xeda485c5bd1215 0x10fc33b43b78cd2 0x7760ee81e68cef 0x1a220f3c3e90e31))) (q (q (w 0xc3e7468987d6 0xc061ab83008e33 0x23da3e7c44911b9 0xd7447848dd838e) (w 0x1d761e1875c91e3 0x1cba47bc09f1379 0x10fc3fa472f887e 0x101622184048feb)) (q (w 0xb3a4dec2e105a9 0xfc419b49c985c2 0x27360e480f89397 0x221a3cac1c70f29) (w 0xd6c21e4887800e 0x24b6224892c939f 0x1e1a4e8c3511341 0x7242d2478787ee))))) (q (q (q (q (w 0x1f9622387e493a7 0xa823d0c0ab0f41 0xb1c42b42a185c2 0x264609e8990858f) (w 0x1f12344c4450d11 0x110c44d47c586ba 0x1ff61ae87fc9137 0x237246dc00911b5)) (q (w 0xf8c39748dd8892 0x27561a8873c8e5f 0x234a3dec2e30f79 0xb8436949d7809a) (w 0x1b4e22489d285c3 0xd12405c3bf1015 0xcc11549d381ca 0x1d1600b874493b3))) (q (q (w 0x37a4edc1bb0809 0x277608789b501ca 0x277e00680110bc5 0x44a4f0c2a10a39) (w 0x51c0b849e38172 0xbdc17c837493cb 0x27a6046817293cf 0x44a4f5c01702e5)) (q (w 0x27b605c89e993d2 0x5d24f7c05f0731 0x24cc4f8c06d0276 0x16a405c811313e7) (w 0x27d60e281cb031e 0x4ec49780d50135 0x18224efc9df0266 0x72c49989f780da)))) (q (q (q (w 0x27e60e2818f0b52 0x5944a6c2f31299 0x11c02689ed004e 0x27d44fc81cb00da) (w 0x7140c785a91266 0x27d6179830e93db 0x16a40e589ed13c5 0xd7c2d449e3831e)) (q (w 0x278e0c789e313db 0x200a4f6c18f13d9 0x207c19449f98062 0x1b404a4329861e) (w 0x7d41488754903f 0xc1c1c8475583e2 0x27f618d83da93f7 0x7360e681c509a1))) (q (q (w 0x27fe48680b70125 0x72c0c7807312dd 0x1b403988e292df 0x280e13e89bc9403) (w 0x28161b0804b0d35 0x5b2503c00f11c5 0x131a0b6c0b700e6 0x15b4002800b001e)) (q (w 0x734499864c9413 0x72c0c0892f01c2 0x282e4f181c5018e 0x41c082893d0121) (w 0x1344a6410580da 0xc5a083c1c5039a 0x9c083493d928e 0x1b40ba813b0006)))))))) (q (q (q (q (q (q (q (w 0x4140c780090d3a 0x7340e589e31416 0x72c0e285270172 0x22ec49e4105839a) (w 0x10d42168241044a 0x7340e580b906be 0x41e06781c50a42 0x146437982ed0219)) (q (w 0x1043268035020e 0x237c486807300ee 0x14741af80b90cca 0x41e0e681cb038a) (w 0x149a086c7730255 0x41608281c5020e 0x1c2e989070c51 0x73446f81ca820f))) (q (q (w 0x251e0a286089177 0x72c45d80c7031a 0x4141e281cd13c6 0x31c37e818c9177) (w 0x4141e2836313c6 0x277c1798328929b 0x324433864a93bf 0xd9421b843113be)) (q (w 0x146c034836313c6 0x4544a6816f00ee 0x24cc08283c513da 0x72c45d806d00e6) (w 0x73405c81c5039a 0xe742ac41058396 0x1b404e48bb8aaa 0x6040ba896f129b)))) (q (q (q (w 0x24bc0e5890d028a 0x41429181230242 0x25be0e289e3039a 0xc3c49e83710de5) (w 0x10dc218886693bf 0x72c2de851b06ca 0x1b2c3254867838a 0xd94218842710ce)) (q (w 0x1a40c0852702ee 0x484497814502ea 0x10408a80310246 0x148c05c866512de) (w 0x278c0e68105038a 0xbcc099816f0396 0xd401885bd13be 0x25bc0008041022a))) (q (q (w 0x148c0908123125e 0x72c0e280b90cca 0x72e08281cd13c6 0x5c21b2c3f70751) (w 0x71429143a9804e 0x7340e5835b020a 0x71614982b4820b 0x9820e5c35b0c29)) (q (w 0x6aa0e6c1130606 0x4e42e046cb87f6 0x25be19f841a90cf 0x278e19f83b1107d) (w 0x2624f6c2690dc9 0xbd4002800b001e 0x283609887a09417 0x2c507c00f0125))))) (q (q (q (q (w 0x284e14983b49423 0x285625682d90ac5 0x10dc218887b04c5 0x10dc21882a690f7) (w 0x286616c8698942f 0x1b2a50dc1bb0d31 0x740b846cb8272 0x5c250ec1391062)) (q (w 0x287e00e80b3141a 0xec4510c3f9082d 0x18a410986f08763 0x27b2378c2b50572) (w 0xaf443b4a23823e 0xfe44bd8a20944b 0xec443a83b292f7 0x27aa1d8c97b07f2))) (q (q (w 0x85c1ef48758032 0x4c41da49eb8432 0xaf433b43b58272 0x28a60388170944f) (w 0x5c40b980b51419 0x28b603b88de9457 0x44c34e803513bd 0x2e449e804d0c9a)) (q (w 0x277e179843b0e32 0x6b23a3c43b0e8d 0x1d22517c3f9037a 0x1bb242ac3fb10aa) (w 0x109448b4a3187f6 0x245e23e81bb086e 0x1bcc119863d0455 0x1144239891708ee)))) (q (q (q (w 0x184c35449178e2e 0x1dc23c871102ee 0xd8438988570dc6 0x1c5c161847d0482) (w 0x98404682b690af 0x179c0ff82c310ae 0x121c38b89170922 0x276a42bc2eb08fe)) (q (w 0x276c23e4917873a 0x215e42b87049467 0x23b614f807511d9 0x11d20e6c04d0399) (w 0x14243800b001e 0x1ec41c94a35890e 0x142614a3787f6 0x28e62b3800f0016))) (q (q (w 0x28ee00780050129 0x3c00580050975 0x4140c94a3d8a82 0x1d963b2844a947f) (w 0xcd22dbc1050b6d 0x29061f980d106a6 0x1a0a521c3f30325 0xd5c3c2468387de)) (q (w 0x3d4523c31b148b 0x292e01f85469493 0x29361f783eb0a19 0x57609783c102b9) (w 0x293e27380d109e9 0x56e08283c102b5 0xc3a3a8c00f0ea1 0x4142f54a5186ae)))))) (q (q (q (q (q (w 0x64608281908bd7 0x27fa529c13506c9 0x9f40ca4a5580da 0xf041e18554832b) (w 0xbec17b83d894af 0x1b3c22b852294b3 0x117c38681d294b7 0xd541a9854288bf)) (q (w 0x1124223857a94bb 0x78c0f683b694bf 0x4e41c943b783ca 0x298e4da890c94c3) (w 0x962532c35f01b9 0xfd41694259814a 0x29a61f6854c94cf 0x1dda535c37b1001))) (q (q (w 0xf1c2014a6d8176 0xc3c4dc8328878f 0x17ae1a585ea94df 0x24f2538c0450221) (w 0x20c2e94a739206 0x29de08b87b294eb 0x7524d5c0b11355 0x6dc2218a79820a)) (q (w 0x267c072893694f7 0x48c09084bc94fb 0x2a06082843894ff 0xa22541c44303a9) (w 0x29ea144c3990f72 0xcc416947b982f6 0x5e42414331880e 0x146c2778a7b150b)))) (q (q (q (w 0xf2c37f4a878a0a 0x2a2e38781909513 0x28622e5c0350b95 0x4142c94a8d8372) (w 0x2a3e22481d88b27 0x25aa548c4b705dd 0xfdc10f4a93864a 0x1a0e0828682952b)) (q (w 0x2a1e5438a950ab1 0x15541f7812f1515 0x12840da84ef150e 0x1062543c51b0a0a) (w 0x29e2545c3f70742 0xd341b44a79836a 0x2a561f98a8086d3 0x208a54bc11b0f65))) (q (q (w 0x2a660db8443020a 0x290254dc3530aa1 0x8ec0fd4a41844a 0x118a339c3770ce6) (w 0x4144e34a9d8232 0x1b9613286e4938f 0x4fa4fac35713e9 0x6d4250413f80c2)) (q (w 0x19ce14a8672953f 0x742550c27306f1 0x2a7c26b8a9d020a 0x13bc282851b150a) (w 0xbcc1894a85950e 0x2a8e1128a66950f 0x1552531c0b914c5 0x3343b84aa58772))))) (q (q (q (q (w 0x51c0a5816e8ee3 0x45c0bb8a62954f 0x110c08287b303aa 0x2a743d94aa9836e) (w 0x2ab638785049557 0x14142ac852d1551 0x135a554ca850a36 0x146c2828aa91556)) (q (w 0x1343264aa98ab2 0x1c640c9893d019e 0xbcc05c8a9f155a 0x2a1428d81050f3a) (w 0x2aa42a6850507ea 0x2a7c38781929553 0x3442a683f5020a 0x141428d8aa909ae))) (q (q (w 0x2bc40041938aa2 0x1c3e19c8a40815f 0x176a520c3570325 0x29042a98449153e) (w 0x135a282c51b0a0a 0x146c282835f153a 0xfc4e641938326 0x29060bd81d48a0b)) (q (w 0x2a762b983510a8d 0x2a7e1f283e70ab9 0x2aa61dd83bf0afd 0x1a92555c1190d59) (w 0x38c0e146a582ee 0x202a556c1ad0362 0xcec4df4aaf86a6 0x6ec24f49bf8696)))) (q (q (q (w 0x2ace1cd84049563 0x2ad607780e7133d 0x157a55bc04b0229 0xbcc3bb4ab98696) (w 0xd441a585448eef 0x2af618d84f69577 0x7cc17b85310ee9 0xc8c18a453185ea)) (q (w 0x240648083dc957f 0x11e2392c1790e49 0x11f2441c6a91106 0x1222354c6a90daa) (w 0x10e236ac48106a2 0xf7a560c44b14ba 0x72423b4ac38636 0x2c51d4ac588fa))) (q (q (w 0xe843e54a3b8156 0xfb41f88572958f 0x2b2e06087849593 0x1d42566c17b0b49) (w 0xfc42a147518ad6 0x4642824acf8a7e 0x25be0df896e8a0b 0x2b4628c803f08b9)) (q (w 0x7242f14ad381f6 0x6ec2be4ad58962 0xf8c2aa4ad78952 0x2b6e1df84aa95b3) (w 0x2b7629f8081093d 0x200256fc3e90ac9 0x3041ba4ae1816a 0x125c1de84ac95c7))))))) (q (q (q (q (q (q (w 0x2b9e06789cc95cb 0xc32574c0b51061 0xa22575c1e503be 0xfac2b04aed8132) (w 0x2b5a1f5cac90aba 0x28ba2d2c1d50b4a 0x160a564c00b141a 0x2b7a577c4ad0376)) (q (w 0xee42a34adf87ea 0x2bce0da845295e3 0x155a566c4471599 0x262552caa9154a) (w 0xf942b84aa9817a 0xfc42bb4af58afa 0x15c254fca9f0aca 0x21fc278472b8e56))) (q (q (w 0x150c19d854490ff 0x13b40bd854895ef 0x22340bd8a0895f3 0x181e3038558911b) (w 0x75a56dcadb0941 0x2140494afb8392 0x1400784c495fb 0x3bc49b4aff8016)) (q (w 0xe944fe4b0186ea 0x2c161f8851c9607 0x1472583c6330871 0xcf43c64b0990ee) (w 0x2c360708a3a9617 0x15d2587ca690aa9 0x13c2588c51301a2 0x158a589c563077a)))) (q (q (q (w 0xa2258ac57507e2 0xfcc27a4b178f42 0x3442b84b1989ce 0xef42c14b1b8a1e) (w 0x2b7c2ee4b1d89fa 0xfbc1f485808bbb 0x14541f1851095bf 0xeec2a44adf95be)) (q (w 0x12141fa847a963f 0x13dc1de857a9643 0x3c5058b169647 0x239e00788e6962f) (w 0x22e257fc56915fd 0x156c47348b987e2 0x2c961dd84bc91cf 0x153258fcb1f0a79))) (q (q (w 0x1282593c5630776 0x15ea594c4ad0776 0x2002595c5530776 0x1e8431c4801954e) (w 0x2cbe00b8706965b 0x2cc60b482af062d 0x2cce03880790131 0x11ba59ac595093d)) (q (w 0x1fec2cc4b378772 0x2ce610388f910da 0x2cee3e480bd12d1 0xc32570c0a115c1) (w 0xee42bd4b3d85ee 0x2bc65788548967f 0x81c37382930fd1 0x2d0e10382b69683))))) (q (q (q (q (w 0x2c0558005141d 0x167e0f0859e941f 0x2d16103835d0dd6 0x71635981c50765) (w 0x268a5a3c31f126d 0x81c1ac85e5112a 0x7c156871e912b 0x167e2cf82629693)) (q (w 0x2d2e05a80c9061d 0x24325a6c6990abd 0x1ff2486c9b3017a 0xe341894b4f8086) (w 0x2d4e54084b496a3 0x2cec435805f0f1d 0x1dc15a829f0e32 0x5a4332809a8f1f))) (q (q (w 0xfc2a44b3b80da 0x292c2364b5588de 0x276611989d89497 0x16321d4c0770751) (w 0xfec53045f18be2 0x296e07a8a5a94c3 0x14c23a7c3570e9d 0x7cc3f74b578692)) (q (w 0x41e00681068fdf 0x1d224ddc29f1375 0xd7c2e6474987f6 0x290e0828a428b9b) (w 0x2ada40ac2e31029 0xfc44ea4ab786c2 0x275e1b089d693ab 0x2152340c3bb0d01)))) (q (q (q (w 0xd7c53148558262 0x161e0e4858694c7 0x21123c3c2db0f0d 0xfe4410484583e6) (w 0x219e1fd88669043 0x278a4f2c14b13c9 0xa3c3aa49e3814a 0x6561f681948eab)) (q (w 0x28da22fc10508bd 0xfcc4e34a37827a 0x2a4e0f88a92938f 0x1412555c1c91555) (w 0x73c566450586aa 0x2b360398b3a839f 0x74a07cc35501f1 0x71c35641d38392))) (q (q (w 0xcc61f283308d5b 0x225a083c011020d 0x4140ae489786c2 0x22e617188b882bb) (w 0x21123c3c3a70f0d 0xf0c0ca4217842e 0x7361b081cc832b 0x2aaa422c1e91525)) (q (w 0x111c3564a93888e 0x19ce4f386728d5b 0x261240fc073103d 0x6c465498580ee) (w 0xeec23747458e8a 0x2c9450448cb88c6 0x2c961fc87c09557 0x27b2197c3e3065d)))))) (q (q (q (q (q (w 0x78c1c7411d823a 0x2d6604084ae9677 0x2d6e28382d90931 0x2d762a882bd0911) (w 0x25a492c3f71249 0xd7c1944b5f826e 0xd7c4f44b618172 0x1044dd49e98172)) (q (w 0x4dc0b989ff016e 0x41c03b83a9004e 0x28405749ff853e 0x2ce61ae8b38815f) (w 0x5d24fdc43b13f5 0x7ea5a8c9a916a2 0xe411f481d903a 0x8fe4cc810e8073))) (q (q (w 0x3e24ccc0811171 0x4dc5144b63807e 0x2d960698a3a9453 0x211a5b3c17f0da5) (w 0x219c4d94b6980da 0x219e1fd83b70132 0x26ce0ba80610f91 0xfe40d781bf1591)) (q (w 0x6c4517893096d7 0x23944714a2f87f2 0x2c16582852096db 0x2b265b580d71591) (w 0x252573cae70361 0x2dae0d781ad026e 0x2dbe04280830925 0x12fa1f9c3f30a41)))) (q (q (q (w 0x98a5b8c4b507ea 0xa041c94b7386c2 0x2dde038884696eb 0x14621f9c3f309fd) (w 0x1ede290851d0f6e 0x131a5bcc0410b79 0x21625bdc083010a 0x18742de4859806a)) (q (w 0x5240a3841c96fb 0x1843b641438286 0x22a60a488a88edb 0x27ba56ccad90ab1) (w 0x1eb40c849ef80ba 0x4043419183aa 0x1c8c25647ad8006 0x31c5b24b7f884a))) (q (q (w 0x3ea5b2c113022a 0x6940ba4b8194b6 0x242c3d680bd0dda 0x1a3c38480490866) (w 0x2c6c4e641a58002 0x1eb600188cc8d1f 0x15123a2c0030e89 0x1192466c55f05c6)) (q (w 0xb8c48f4b8385c6 0x2d44486491f889a 0x2f403c80070002 0x20d415f828b041a) (w 0x2d460d287df0006 0xd5c18b83870f81 0x83415f828b16a2 0x69405e87df106a))))) (q (q (q (q (w 0xf44e641a58006 0xd840268b6c8fbf 0x2d4606c81b0939b 0xbba5b6c3a716e9) (w 0xa0436c4b758bce 0xe625c2c26b096e 0x144a5c3c13b050a 0x2bcc22d4b7f96fe)) (q (w 0x2082579c1d50b12 0x25d436c4821826e 0x296236cc6e30022 0x78412d4975858a) (w 0x77c1584b8983be 0x4443664b8b83c6 0x6cc57d4b8d822e 0x2e4638d85de971f))) (q (q (w 0x2bce21b842515e5 0x4a45c9c17f0ced 0xbdc17c8372972b 0x140c1718506972f) (w 0x1594171854a9733 0x127c0f385029737 0x103447e41e78a7e 0x2cf443648fd8bce)) (q (w 0xfe45c8855090db 0x153425081290326 0x49259ec6ed0866 0x8b44d685cd0682) (w 0x2e542ab878d0636 0xbcc2aa85df0e9e 0x1c5c0c983fb07f2 0x14b42fc82ef0576)))) (q (q (q (w 0x10cc59e85530dda 0x22ec4ed85de9723 0x4a40c983fb07f2 0x2e56219842b0942) (w 0xb5c21986ed0aae 0x10343e64b9d9722 0x2e743c6831b0476 0x1bb459e85531722)) (q (w 0x1f36384835d0866 0x21ac45f809911dd 0x2ccc36f4b91840e 0x1db236fc2f30132) (w 0x1b415c812504b2 0x1d3c05c88950126 0xb0c36f859911de 0x7840178b91058a))) (q (q (w 0x23e42f2820704c2 0x2cce3e681a506ba 0x79a5c1cb8308c1 0x1f3c28341e795ee) (w 0x2e0a0f3c1e705c6 0x1c14094817f0b12 0x1d8c57bc6f5119a 0x1e3a5cecb330f9a)) (q (w 0x1dc15a80090f62 0x25b64b681748f63 0x21430d4b9f8b7a 0x79a30dc9bb0272) (w 0x25b20f3c8cd084a 0xa2c2de800900c2 0xba415a89290522 0x1f345998077034a)))))))))) (q (q (q (q (q (w 0x186c0f34929973a 0x217437d81291706 0x179c5cd81a51252 0x1dc17482b70406) (w 0x1a4c3e6829f020e 0x79a4b6cb33173a 0x179c5cd896d07f6 0x2e0c09482b70406)) (q (w 0x41c03b869305d2 0x24a45ce87cd053e 0xb8c25149299666 0x2e6c33e82e3893e) (w 0x1c140bf87e5067a 0x1d8c59984370dea 0x41c09482ef0dd2 0xd5c5cb87cd053e))) (q (q (w 0x247c202496d9252 0x4a441d81bb0dea 0xb5c21582e905c6 0x1dc47e8b331736) (w 0xd5c5cb896d0f82 0x1f3414f81071252 0xe2c1818174923f 0xba4599c2b5056e)) (q (w 0x25b447e891f0e76 0xa7c03b81070f82 0x24a41ab8b970f9a 0x23f64d488de8f9b) (w 0xd7459c8b3107b9 0xa04373491f8dce 0x1bd2494c4b70dd2 0x4a414987790eb2)))) (q (q (q (w 0x1ba415a82e30e0a 0x1f3421b82750dfe 0x1a4c14f810700ee 0xbb43e647599736) (w 0x17c0308b9e92db 0x250c1458b318012 0xad43e681a50eb2 0xa2a0d2c07712da)) (q (w 0x1f3410f87b11286 0x1f0403b896d056a 0x46448d8b7e8eb3 0x1d5414988510ef2) (w 0x2e43c780090516 0x1d640d283f91366 0x4a45c18705084a 0x69603b896d056a))) (q (q (w 0x9ac47c82070d15 0xa7c03b8107034a 0x1a2e38481a58f9a 0x1c723acc77115c1) (w 0x6943458273167a 0x1bfc0f341a58f9a 0xad41408b830252 0x1c244b68b9b00ee)) (q (w 0x10cc08387cd0d26 0x79e0d283f707f6 0x64c03b88f91709 0x6943e683fb03ce) (w 0x5ca0d2c433020e 0xc2c08f81e7901a 0x25b446680771706 0x1f0421b84250e12))))) (q (q (q (q (w 0x6960d286ed0252 0x1f1411a887106ed 0xd642f288ef168a 0xac2185c2f31672) (w 0x10ec12887dd0526 0x1e3e15988988d17 0x17943e282271721 0x15b429c81fa8f63)) (q (w 0x7623e6c2c50586 0xb145c548998e26 0x179411987c49237 0x2b860ff85e692db) (w 0x1164266869709cd 0x1a5e09481a509ea 0x13f422c87cf09cd 0xfc2db4b3d89ee))) (q (q (w 0x116426684e716ff 0x2e6a5c2c4ed09ea 0x1bea487c437121e 0x1bee003800d0022) (w 0x10dc19e86bd0fc9 0x162446646bd8252 0xafc48786bd119b 0x2e0c17186f50252)) (q (w 0x1ba40d287030d52 0x2e6a35ec6930df6 0x4a4487c4370cfa 0xcf43684b9d85c6) (w 0x4a421b8b9d07ee 0x1bec37486bd119a 0x1a4c37a8b830d52 0x1af60d281290e06)))) (q (q (w 0xb8a368c1a50e05 0x179c5ce4b9f8d0e 0x1bd40be86930df6 0x1af635e86d110ae) (w 0x1b4609481a51105 0x694381817b173d 0x2e765cd81290dea 0x1a4c35e86fb16ea)) (w 0xd7b 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1026919682631073927),(5,1026919682631073931),(7,1026919682631073939),(9,80273610948624),(19,14429921343),(28,71334740861516989502693515),(73,873790146729820294),(74,873792345753075846),(75,873796743799586950),(76,124804368777350),(77,873793445264703622),(78,873797843311214726),(85,107214464712872),(87,8929061902373466005673),(95,819750800968704134),(109,102266259734699),(110,95669055742090),(111,102266125508746),(120,8744666513181148037259),(123,34156212980577554080808998),(124,2914864813214439653390),(130,516155),(131,13087727702),(133,118210855911559),(134,75264487780147015120724140),(142,4612194984014454841361),(147,16107577518),(148,778304),(159,950361788171845811),(160,1089971177462849682),(161,76473487377727441545355410),(166,972895727348007047),(173,517946396499173414),(174,517946396499173398),(182,828762948696924295),(195,16644513974),(196,968374534997622918),(197,427877702486581265),(200,3712052378170168827655000110358554),(201,14362820694),(202,4280162589091381600311),(204,619043166591594869076782170258),(210,1499231),(211,8781492448434473623694),(226,9150688575523980214422),(229,139104395681967),(230,1049453076279591087),(231,544997681681326127),(233,4722659249834531618863),(238,282280555275775397087943393298),(243,55314481242012073526280240),(263,963883583378350214),(267,1135044011537080521),(271,2048175),(276,13826097355),(277,13691871370),(278,1121521666105114818),(287,8781487945385206186150),(294,75264487780141517025624203),(295,113813011087502),(298,968391031765778567),(299,1085498366039531569),(300,16644513965),(302,76171514204269013838266580),(310,8892357580805304344770),(312,1094493471136465043),(319,63775338472162517446254671),(323,133055269994707),(324,9224466535823403532434),(325,133055135768722),(326,133055269986450),(336,517963990832963654),(345,8375371309099063795786),(355,1121529362552316105),(368,517964540790104138),(369,13825204252),(377,1982691),(382,133604085973038),(384,8892380107049778143374),(389,5030636813601406962544304476250294),(404,9150666055327558205606),(407,21270183525948022788615549289702842450),(408,2596457946619469236292358288793626),(409,113261375381550),(417,9335178522163913654445),(418,131957301805228),(419,138554371711148),(434,1139544311555596466),(436,4722875449006535335984),(439,9187577559523492823249),(447,36876591452328370083913778),(465,1121529914053034197),(468,118209782366271),(472,626472622208523625060424384684),(473,1117027414004367540),(474,9298262511619103187123),(475,1135044561695826115),(483,316950433490470862504117895225),(485,136905507086549),(501,1982587),(505,12483256384),(512,3468402267056396263453),(514,4612235521359776063548),(537,778327),(549,95663820357678),(550,9298248997517256466510),(551,132505916866767),(554,136355885326525),(555,11677868081),(559,76171181365643983679062064),(570,80273610948632),(585,80273610948636),(600,783706608773414958),(601,819735405792378934),(602,837749804301860922),(603,1026937277300465858),(604,1089951383434608754),(605,927821796849270862),(606,963869287847886934),(607,80273610948698),(608,64080595611984007657504902),(609,80273610948714),(610,1080944184179867760),(611,1116972981198831736),(612,544971292731129894),(613,1135006073687965820),(642,355820107844632593),(664,130857253388494),(706,1026942225639678146),(707,576496490189807633),(708,508958989057720337),(709,38689795484596856279998481),(710,12215238719),(711,4722911454162846089241),(712,508963937799643153),(713,4722897968105123438651),(714,4612167936026263920666),(715,9335174031210079281335),(716,74962256325244460224544966),(717,8781623074816718921863),(718,1026940026280878283),(719,71939498959765728715653262),(720,623994924534829826915877519416),(721,5050909319684744318398105423822987),(722,76171181649373509183799343),(723,1080925487582650427),(724,12483674175),(725,1071970522580246694),(726,1523835),(727,12483739711),(728,8855220852088854003768),(729,136353804632183),(730,1080956830509563958),(731,481917598943272974),(732,102266258858047),(733,8965991420966902775942),(734,118209782169742),(735,76473782548150620511641774),(736,76171551124784806201073842),(737,1130536013192077488),(738,118211527385238),(739,837771247530205330),(740,1139548161054187691),(741,932353986262294667),(742,127558516924591),(743,8338468814848948355118),(744,9335178538109382574258),(745,963850593868234838),(746,819733752497750062),(747,9297816617319285096494),(748,100065357193279),(749,576496490458341424),(750,16912957563),(751,138552827412575),(752,1134987379708313724),(753,80273610948672),(754,118211460325578),(755,1139536064882999490),(756,9187564047075276095689),(757,4612217505313006010427),(758,139105000005818),(759,16778911919),(760,131403853971519),(761,132505044336838),(762,116562258935872),(763,117659958763574),(764,15369683039),(765,918844286824349742),(766,139105000005852),(767,1135043459901522039),(768,1117005969500332110),(769,117659958960192),(770,1117010367546572857),(771,1135024766056366199),(772,100617260753046),(773,1071970522580246698),(774,563016481593065532),(775,139105000005820),(776,1117010367815278650),(777,1139547611231617208),(778,16980492475),(779,1126033512875180210),(780,137455262802098),(781,75566829811910882765136006),(782,80273946034240),(783,78624410157102),(784,7932924192900087103622),(785,102814740168794),(786,96217603424395),(787,102816082477195),(788,14430003350),(789,117659958960218),(790,100065155334207),(791,113811198787734),(792,136355683164224),(793,136351656632384),(794,133055269232704),(795,119309226336310),(796,1139547611231699122),(797,16644055165),(798,968388282986913931),(799,1117010363989803073),(800,1139543211708653646),(801,1139547611231748312),(802,16644055153),(803,1121524414682103894),(804,9335137999663073435824),(805,127556637876399),(806,100617059385486),(807,71938761044950838993338507),(808,936862534228893835),(809,138542827675707),(810,1089973372055986237),(811,8781492448434473517195),(812,133046746112064),(813,1130506316646342720),(814,132505715466441),(815,138545579171901),(816,113257147269167),(817,113261375512640),(818,15973507238),(819,13893132383),(820,137455262802130),(821,1071959527463968907),(822,932347939015483531),(823,8892402627796627202221),(824,16711983288),(825,72846562277375322143342768),(826,16107552879),(827,563016481593032760),(828,131953275003048),(829,13960339591),(830,562985691710423069),(831,9150368735829206351897),(832,4722911482202070384665),(833,517946946456313882),(834,101716705263788),(835,563002184586166301),(836,4612231017211802509404),(837,42041703736804678549937052502491521228),(838,138554371571884),(839,594267438040160716415503294478),(840,1126002723596443802),(841,15369617503),(842,136346555850807),(843,837765194578313230),(844,563012083009683516),(845,8781587041617827709063),(846,8781487944834846146698),(847,589312355476981717459817447484),(848,626473226745130303683765452856),(849,589329583702820771377747255318),(850,833263246433067070),(851,75264192533108759976198192),(852,16643465271),(853,37783396492984789552783385),(854,66524816007216),(855,76473782579687914745856205),(856,427877702687981597),(857,1117027414004408500),(858,5571448169104933314598),(859,1139548160517701813),(860,1071960626908471438),(861,1071952929991499918),(862,9150553448842857611359),(863,1117010361103884343),(864,132506990543049),(865,851250702679785520),(866,4464539943540130963473),(867,56523739179593322934091839),(868,113809252540462),(869,1094478076094898346),(870,131953072807985),(871,131945757810735),(872,16643776569),(873,62126769504303),(874,13825335320),(875,9224435007325731782720),(876,8412683685344585105555),(877,118211594543254),(878,5071204103247183447985966744797240),(879,8375790192247954292870),(880,68723772203067),(881,118211393167510),(882,941321049181347888),(883,118761685926095),(884,1026940026482163906),(885,118211393175694),(886,2048207),(887,62266837853094002950226054),(888,8412710711340798935190),(889,114363102478511),(890,136353267253343),(891,16777855040),(892,8412683686993852907670),(893,13826023519),(894,131953543487656),(895,1085492868750647490),(896,9298280542513307254996),(897,113261912252470),(898,13825204248),(899,1094477526070509718),(900,14362984543),(901,1094477526070542490),(902,1135039056150757441),(903,8744238626131537256495),(904,52231164854320),(905,1076455973688188977),(906,117659421892654),(907,14362075160),(908,133053390708871),(909,37783101309055213106634781),(910,131955757547615),(911,977398780709625990),(912,1126033512673812693),(913,576496490391142429),(914,553978492321456153),(915,14497276039),(916,136905573990569),(917,16107135088),(918,1094498968359362743),(919,4612231017211601076286),(920,36876480672772091640733722),(921,136903627784342),(922,544971293200973880),(923,36876591438814822623879230),(924,1121528814340014256),(925,76171219038349435975999696),(926,36876296263881448235851818),(927,16309403835),(928,1139544862452711644),(929,1071971074416271499),(930,1089989317391147143),(931,1130540411842740422),(932,1099011914909311159),(933,9187505488733436240066),(934,127558517186767),(935,132506319249577),(936,1089970077414260850),(937,113809789468811),(938,131955691249870),(939,136905573990601),(940,8929296112644034846889),(941,118761685926023),(942,4722911482202070376473),(943,109413756493959),(944,977398780709626007),(945,136903963369680),(946,102266259095598),(947,15906570445),(948,76473487341699196295766210),(949,824256049930616982),(950,116010826260627),(951,1121527164267331753),(952,1071980968544755881),(953,1121527164267061417),(954,71939646574251814482936002),(955,1090001965600260231),(956,136905574195416),(957,1139547611231781084),(958,6604483882421530288210),(959,118761685827719),(960,3468402267055859392541),(961,133603012305043),(962,8781695138456325701800),(963,1139544312495382732),(964,139104530301141),(965,76473561196237732686921922),(966,136905372827856),(967,5071204105364094877369081720037450),(968,9335178535360469369037),(969,534855082416361340200658010191),(970,576496490122706969),(971,1071971074416672969),(972,4612109407376003186762),(973,38690127728669760617431095),(974,16980533486),(975,9298280541963283046608),(976,1026919683100868776),(977,38689980154724318236598334),(978,36876185524866912287866959),(979,8892402621749313249456),(980,1135041812513890484),(981,7932973744041195815046),(982,1089989321216409735),(983,9224214307853307166858),(984,7969961828125513367686),(985,68723839295536),(986,1121523863249158325),(987,7600608049205424422938),(988,563016478237351991),(989,9297942706013082640430),(990,4722897966455654572094),(991,9335174027911947329752),(992,2048241),(993,1121529912375042229),(994,118211460325580),(995,1071971074416672966),(996,8929061901822569136274),(997,9224471048769685340372),(998,977399330868134008),(999,563012080190840849),(1000,1094478076094660755),(1001,9335178535360200933549),(1002,810743601982406702),(1003,7785075489943191248970),(1004,9224466514930870706330),(1005,9335178535360402260177),(1006,9335178535360402260172),(1007,5276264236777292029994),(1008,124806851911818),(1009,4722929468561355571229),(1010,596759038729620380975490383928),(1011,38690127778218153081290807),(1012,1089989871509602502),(1013,8744779075131332714570),(1014,16779190479),(1015,16913408201),(1016,37782879889577884168896591),(1017,38690238463189493366661149),(1018,4612231017210325770269),(1019,1139547611097399509),(1020,824254399454986286),(1021,133055404237001),(1022,1026938926433222798),(1023,9187505488733838868674),(1024,8929075414271926919334),(1025,71938244396500788295458962),(1026,75264635254966529005436976),(1027,5132068675008003042503825859084482),(1028,38690090857708407898202174),(1029,38689869474259875979255870),(1030,833236304170303536),(1031,4464621024826768957457),(1032,1121527164267323593),(1033,616566986126419268570642448578),(1034,481935193277063238),(1035,7969961829223548510375),(1036,1085498367919333575),(1037,1085498367919333552),(1038,68916741679864187696283842),(1039,873798944500670602),(1040,76471457997163262328856714),(1041,833236304170303548),(1042,136904365957321),(1043,118761685434503),(1044,1089975025887764626),(1045,75566792792319196128297106),(1046,76473782525632620965290139),(1047,76473745672681269380055234),(1048,1094477526137757862),(1049,76471531802160004332847150),(1050,118761685704839),(1051,71939646574253464287297730),(1052,76171514204269013838307544),(1053,76171514204273961640632536),(1054,9298280542513911234761),(1055,9335178535360469106861),(1056,1139547610493149365),(1057,626473226671194738295756398762),(1058,9187564047074739167408),(1059,842273746773524627),(1060,9224218816399394660499),(1061,1135041812513849533),(1062,1121523865061089449),(1063,136903694672041),(1064,117109666349102),(1065,136903627743435),(1066,8966135536155247419546),(1067,14831837208),(1068,1071971074416402571),(1069,819750800968704143),(1070,1094493471136735379),(1071,9298244511517264969931),(1072,8781618567368733720777),(1073,851282596369686674),(1074,1094477525197996179),(1075,623996742166607659126263726214),(1076,133055471313042),(1077,118761685901459),(1078,9150666055327558607046),(1079,1117024664621359281),(1080,100067437764751),(1081,136905573720233),(1082,101167351849095),(1083,517963990832963606),(1084,116009685147786),(1085,589322028064130232671778889750),(1086,1071980967940710535),(1087,12214820918),(1088,113261912383542),(1089,136351656190009),(1090,1135007166018068534),(1091,71939498950755776856178823),(1092,4722875425365827223599),(1093,16309428411),(1094,74960116241692341310070841),(1095,8154384218563153469494),(1096,1071984269831037097),(1097,16980533489),(1098,1085485721656615088),(1099,114363102445743),(1100,72239737765415381732147256),(1101,562985691509022737),(1102,8892402596458196713614),(1103,119311374639250),(1104,1139540462862303419),(1105,131953610055734),(1106,8781582535822331199626),(1107,1117012018962473160),(1108,1139548159443640499),(1109,842273196279382070),(1110,1094477526070378631),(1111,75564800543957036742049947),(1112,96768768688297),(1113,1126003273486385299),(1114,8892402629995650326701),(1115,4612167953619255418909),(1116,481935743771074586),(1117,9298249001915302977622),(1118,1103514961828012178),(1119,7969961822627082592394),(1120,3505174138220317974545),(1121,4722659250934311739417),(1122,3505174140419878133785),(1123,138551150141617),(1124,75564763632450092297044119),(1125,136353804115984),(1126,8855364949134987952145),(1127,873796744135131270),(1128,75566829861463123251609746),(1129,8781582533072008626314),(1130,968387731150725259),(1131,8781487944834846253198),(1132,38688024583653332013522969),(1133,75566792792319196463841419),(1134,508942495712141337),(1135,101167352111254),(1136,6161743979463571816470),(1137,71938244391981243870298246),(1138,13893132463),(1139,98967590600794),(1140,118207634554970),(1141,8781668101465398689926),(1142,118207634554904),(1143,124259244040358),(1144,8338896709048270700678),(1145,9261233907786281304210),(1146,9297735509640206573624),(1147,9298280541963953766569),(1148,15369691343),(1149,8781587041621451587723),(1150,8855486613403056070806),(1151,1121530462130905270),(1152,9187568541327712297144),(1153,130857051480199),(1154,972895729025728659),(1155,100615448510550),(1156,117659959222411),(1157,824243403734728790),(1158,873799495061749898),(1159,9298086806904017190941),(1160,1121528814340161702),(1161,96768768688270),(1162,5276264235128024588326),(1163,37783433413509929845137437),(1164,71939498793112749145948328),(1165,16711868611),(1166,6899906536318566621334),(1167,4949507178813909785590978594660503),(1168,9335079443522001625282),(1169,589315982734204546948254580878),(1170,1139544311757291734),(1171,56826413423925238221193362),(1172,73450656225275166661902530),(1173,101167352135855),(1174,4612194984015260295197),(1175,98967590600768),(1176,6899893027719043416128),(1177,96217066496064),(1178,1103483076057931942),(1179,9298244511517264707756),(1180,594249001736804540446295851025),(1181,58829174300736),(1182,8781668110263102259334),(1183,102814740168768),(1184,91819623317567),(1185,131955691233486),(1186,117655462371392),(1187,833266548525621398),(1188,1126002723596443818),(1189,1071958427885191337),(1190,7158160958847051710598),(1191,963870387493060671),(1192,121510397894802),(1193,75566866831518513528979602),(1194,94018580168843),(1195,73449143448116243762511935),(1196,968374537145409671),(1197,96217603424391),(1198,75566645218362758362513550),(1199,9187496480434535473299),(1200,100617059385479),(1201,1139547611231781052),(1202,118209782366383),(1203,824254949479334035),(1204,6752183951195412414550),(1205,72846562326920965626806448),(1206,121510464979151),(1207,9335178533709792370861),(1208,56826413423925238221193367),(1209,842273747377504403),(1210,16711983319),(1211,614073270333270578028574375990),(1212,932353986262057098),(1213,9335151511560124850348),(1214,137450698924175),(1215,9335178535360401997996),(1216,819754099772031039),(1217,810743601982406719),(1218,73147945028910507017592978),(1219,12214329372),(1220,12214550591),(1221,138550679928895),(1222,9224214307853374275727),(1223,16913244361),(1224,1099011912359174291),(1225,1130531062839468198),(1226,1071953480082710663),(1227,4722875446807511826479),(1228,3948017612972643278877),(1229,1071958978312134825),(1230,76473782525637019884339388),(1231,136905372827824),(1232,38690090857708407696777278),(1233,132506990543024),(1234,8892357585203820658882),(1235,1117024664621359272),(1236,131957033476281),(1237,1121527164266995881),(1238,1085495067505451184),(1239,1116992769119412278),(1240,1117024664621293736),(1241,8929174493463661822102),(1242,1071953480082833547),(1243,9335151511561802580140),(1244,1071984816164249742),(1245,968376736503939206),(1246,4501415429385480650778),(1247,4612194984014522097681),(1248,619028659481759488027248484486),(1249,6457112607209724887118),(1250,117659958689855),(1251,4722897966455855734831),(1252,4501419935184466886730),(1253,4058765635258407272490),(1254,932341339932147846),(1255,16779190447),(1256,38690090857706758429335614),(1257,131957301805227),(1258,481939042305957930),(1259,113812742463626),(1260,14832722075),(1261,4612235521359776063517),(1262,8781717634463827353766),(1263,75869024490434826560004271),(1264,517962341498273856),(1265,76473782579687914745594029),(1266,103916131229846),(1267,132507124932784),(1268,101167352119471),(1269,136903225057464),(1270,4612194984014454849553),(1271,1126033512673271955),(1272,133602945056915),(1273,8965941874773059559488),(1274,133057082097830),(1275,100617260753043),(1276,71938244396500787288752267),(1277,1099011915781652647),(1278,136905574195384),(1279,968376736504209471),(1280,71938244428025984411877514),(1281,4501523517975896342554),(1282,936862533691826311),(1283,39549157744366023161490262293113553030),(1284,1116991675178483832),(1285,124806650757288),(1286,8412557571359201657000),(1287,1026919682631073959),(1288,68915929865476964466614406),(1289,1135041812513841332),(1290,136347831435357),(1291,391858252256108566),(1292,4612194984015260254237),(1293,4612194984015327404061),(1294,1094477526137757831),(1295,68915671629080378624761991),(1296,1139544861982556347),(1297,4612194984014454988817),(1298,4464630029828476837910),(1299,4612231017210057261081),(1300,968376736571383955),(1301,8412557571909225906326),(1302,118209849516207),(1303,76471457974645814887399488),(1304,16309149883),(1305,4612235521359775768600),(1306,98967590600728),(1307,1099011912291958931),(1308,98967590600810),(1309,1026919682631098536),(1310,927840490828922958),(1311,549472143847800858),(1312,4722911454162846187575),(1313,481918149437243418),(1314,8892375602898583011496),(1315,9187564040474582171816),(1316,9187564040474582122543),(1317,1089984367172116495),(1318,12483256435),(1319,837769589873303595),(1320,132506722255014),(1321,1139544311555645621),(1322,7158165463547801428106),(1323,133055269232695),(1324,16711983320),(1325,16106528815),(1326,13825335343),(1327,136355549028417),(1328,1099011913835569335),(1329,873799495061995695),(1330,131403183644810),(1331,3468402267055859392538),(1332,117655999504470),(1333,6863017558368784269427),(1334,1071980970021085319),(1335,74962256325243357290086542),(1336,8781582520977380950155),(1337,8781668110263102259343),(1338,7896048721899419648086),(1339,97315168198715),(1340,576496490391207965),(1341,68723839295544),(1342,76171514199768713013887147),(1343,8892294512816187367510),(1344,4722915986902753198139),(1345,562985691710455864),(1346,117660227911766),(1347,133056477839526),(1348,9187573055923261415618),(1349,1139547611231649980),(1350,4612194984015260246045),(1351,508942496181977136),(1352,8412706208291061620930),(1353,544971292731105297),(1354,4722897968105995878459),(1355,563012080190840879),(1356,101713214709819),(1357,117655193960495),(1358,133054732320879),(1359,2064507),(1360,1085498367650947248),(1361,32342234076958386618327066),(1362,136355683942519),(1363,103916131229862),(1364,1022417731935420554),(1365,9150548929847785488503),(1366,9298285015872874889370),(1367,38689869460741929801596975),(1368,927810247950082109),(1369,9039467613147485446204),(1370,136905372442797),(1371,932341341542989959),(1372,131948845293658),(1373,131955220668523),(1374,1121524412534620214),(1375,1121527162387898534),(1376,62266099753618883853664318),(1377,136905372663992),(1378,11677458456),(1379,76473782584192063122358484),(1380,76472970648196653763477643),(1381,71939646574234220350521511),(1382,8781483445633735123082),(1383,13825433678),(1384,113253993013263),(1385,62263738282114082832506918),(1386,783706608773414975),(1387,1135039055009423421),(1388,1135040161366630486),(1389,133055269232668),(1390,113254932635675),(1391,138554706968699),(1392,76472970801336635897733314),(1393,8892402629997260775591),(1394,136351656632348),(1395,5071065444290491403667022270554126),(1396,1094477526137757865),(1397,15973810371),(1398,75566829807402332852404358),(1399,1135043453592805437),(1400,1117025762320244814),(1401,837731659473756216),(1402,138554572234864),(1403,136355549659231),(1404,9150512902143969075257),(1405,576496490458251311),(1406,7158178965549248299142),(1407,1080962878159519856),(1408,9298244511517264814256),(1409,1121529914052772021),(1410,1007680),(1411,614073270333257064481047445566),(1412,517962341498224662),(1413,1139547611097333965),(1414,1026919682966642856),(1415,133055269265494),(1416,1116994970222714923),(1417,136351656632410),(1418,16644006008),(1419,75566829870472521126871208),(1420,102266796204086),(1421,1080966172666880043),(1422,1135043457754038391),(1423,1117010369157455950),(1424,12483256344),(1425,1117024661198004336),(1426,16980517051),(1427,136353804116058),(1428,136353804115996),(1429,1117024663345487984),(1430,626472924476817994559859818664),(1431,8965959893569615552647),(1432,64987548258127562191036550),(1433,75869061347895278417928342),(1434,62264291878099874927206426),(1435,136347428741136),(1436,9150675063626324959439),(1437,1126034063570518211),(1438,9298239979326978662454),(1439,1117024656970113136),(1440,1103514964110008527),(1441,118761685901462),(1442,8412692696942423695502),(1443,9298244511513506578601),(1444,119310837670039),(1445,1071980968410489001),(1446,8855000164164052926524),(1447,1026938926433222795),(1448,9224214307853374275723),(1449,3772889706483567110538750403133534),(1450,1117005965338992655),(1451,125908444364911),(1452,1134975281925677083),(1453,102262970753082),(1454,117655865213017),(1455,7158178974346951868550),(1456,9150666048727602815144),(1457,2914864813214439653393),(1458,589328374371474593181169139854),(1459,544997681681260569),(1460,102816619479187),(1461,619028659481759492425294889094),(1462,9335178534808968667314),(1463,102814740168732),(1464,837749804301860987),(1465,932356186829086862),(1466,9335079440773289672898),(1467,968376736504135827),(1468,968374536943911051),(1469,1116995522328051832),(1470,7932924195099109867584),(1471,3947959048583220944913),(1472,8854932585427610419214),(1473,13825204240),(1474,7600896327966261690416),(1475,9224466535823470682259),(1476,130855844044995),(1477,14497276099),(1478,8855509105559917305905),(1479,851250702679670831),(1480,7969961827574884679814),(1481,4612231017210124443673),(1482,1130521162335117404),(1483,132507124932816),(1484,113262180687930),(1485,138552290541663),(1486,138555109785695),(1487,927810249090932792)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577738,get4 s2577738 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577738 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c225d0c03d0b6d 0x2e8e4b686bd8d7a 0x69421b88830cf9 0x2e945498452974b) (w 0x97c17e803d0d2e 0x1f0411a83fb0de6 0x220c21b83590fca 0xbbc37481a50252)) (q (w 0x1a5e35e86671746 0x21b404683870db5 0x21b621d8207168a 0x21b2549cba50251) (w 0x1af434b86ed057e 0x139234bcba305de 0x1f9411a86f31182 0x1ba4094843706b2))) (q (q (w 0x12440d284fd0cce 0x15f2436c47105de 0x1a5c238886d0b12 0x2e8c09488830d7a) (w 0xd645cb4697834a 0x15bc252892d0ad2 0x12b2436c55b0ace 0x21b434b8583174a)) (q (w 0x1bb234bc1290d7a 0x1af434b886d87ee 0xbbc15f830a8d2f 0x1a5c35e81a512da) (w 0xc2c0fb87c48617 0x2e942be430b8d7a 0x1bc13846978952 0x2dd45d2855884e3)))) (q (q (q (w 0x10cc2fc84a10a5a 0x128235ec1290616 0x1f1618584331526 0xfe416682970d41) (w 0x1afc0948437150a 0x17e43e285df0bce 0x10940d285f70a5a 0xc2e35e830b0866)) (q (w 0x10343f488191199 0x1c2416181f107ee 0x62c199440d9706 0xcce36283328d43) (w 0xbbc4c7840d0879 0xc2c16186d10252 0x2b74521440d8e12 0x1af60da80d10a0a))) (q (q (w 0x1a86466835b0d41 0x1b44094840d1706 0x98404686e2881b 0x1afe185840d03fe) (w 0x1c720c5c18b0e29 0x2e5421e45898b12 0x10cc35f855705ae 0x84c44b818a8d8b)) (q (w 0x118c09486c505de 0xc2c38b817d081a 0x1afc2ab81a50bee 0x109444c418b8866) (w 0x10341b08241086e 0x6940c581291106 0x84e462850e8317 0x762185c7bb09c1))))) (q (q (q (q (w 0x6ec461440d9106 0xb8c3828b9b0e06 0x4a40d28437084a 0x1b1655983d88d7f) (w 0x69427782e509d9 0x120417284828da3 0x120e0bc867c85cb 0x1afc2cd86670f61)) (q (w 0x1c4409446e385d2 0x125c38d84f68e2b 0x1c540bc84f109ea 0x1c5642b8129034a) (w 0x161a3bfc2090efd 0x1c5427e847102f2 0xd641b0871305fa 0x4a40d284250dc6))) (q (q (w 0x215c4c786bf0482 0x1fb4496871c8dc7 0x2a1425083fb0aa2 0x1b8c2efc54d0bbe) (w 0x10cc35f8129034a 0x1b8c3b185de8dc7 0x62c09481a50866 0x61433845df8d7e)) (q (w 0xd1235fc0a90146 0x105c2f380a5064a 0xf6447f86fb030a 0xba416e86130e52) (w 0xfdc1d081a50d7e 0x1c4e0d988c28dc7 0x1d8c54586d105ca 0x4a421b84250dc6)))) (q (q (q (w 0x177a172c5df0316 0xb8a172c2e510da 0x6943818179121e 0x10f22efc12910ae) (w 0x8541ec840b0d42 0x177c16d85e70fd2 0x2e0c381870902f2 0x4a40d286930df6)) (q (w 0x13da2efc85705d2 0x1a8627684590b22 0x177e17285df0315 0x1c22368c31b106d) (w 0x177e0c585df0ec6 0x1bcc31e88530455 0x1a1c09446e38316 0x114c2c384948e2b))) (q (q (w 0x161c27247b1884a 0x10943d8871508e2 0xe6c3f947158252 0x5e41ee84fd092e) (w 0x1094371871502ee 0x215c16b81290856 0x199c17282c716ea 0x6940c586bf0bbe)) (q (w 0xfe441d42c785d2 0x1afc17482e50fda 0xb1c542818b0bbe 0x5e42c481a50866) (w 0x69416385f708c6 0xb1e21988570252 0x14342878a1b0a29 0x1a1c25042e58932)))))) (q (q (q (q (q (w 0x6942fb81790866 0x62c16387630e2e 0x1fb42d8442b8252 0x5e421b84250bde) (w 0x15641fc81a50bee 0x10cc38b8a850856 0x1d8c2ef8129034a 0x23da0c5c18b058e)) (q (w 0xc6c52882c78182 0x23145cc442b948e 0x16c6175818a8b13 0xd6c21e83f90b11) (w 0x2e7419981a50e06 0x2e0c17187050252 0x2bdc37a81a50e06 0xcce056815a85c7))) (q (q (w 0xf7a2c4c2c50745 0x1dbc18d83af030a 0x2e7a1d7c3570ef2 0x1c0c382812902f2) (w 0x23fc54545df834a 0xdbc20e46878742 0x69437f83ab11fe 0x177c5cd88cd0316)) (q (w 0x1c145c1812902f2 0x1a4c38482e3058a 0x16c40d287030df6 0x9ac47c892885c7) (w 0x1a5a2efc6670316 0xb8c139873f15e6 0x4a40d288830316 0x1ba414082b104a2)))) (q (q (q (w 0x199c0c5826b096e 0x94617188f905c6 0x9cc12882f31671 0x12a2128c18b05c6) (w 0x9cc0d284f70426 0x116a109c18b05c6 0x76408f8453118a 0x1a4e1098437084a)) (q (w 0x1a4c27d880f08b1 0x11ca109c1a50426 0x1854109847b0d62 0xb8c139826b0d16) (w 0x6942d882511106 0x121a109c18b05da 0x15b42b48467101e 0x62c1398213096e))) (q (q (w 0x84e09482e30cce 0x6942fb817b0e21 0x1c742198463023e 0x4a4171818b04e6) (w 0x84e21982130aae 0x94604180850989 0x23c41ee86a511a9 0x177c5c882f31682)) (q (w 0x1dfc0d28437084a 0xb1417186670252 0x1c6c09444258426 0xb8c139871d0942) (w 0x10942a685510316 0xfe440341298866 0x2a1409485590bce 0x84c21285f90a5a))))) (q (q (q (q (w 0xb8c135827304de 0x4a60c581a50866 0x7ea0c5c8290361 0x23420d2c5690a6a) (w 0x84e0f281e30022 0x1baa171c67d0931 0x12404844258086 0x160c3d985128867)) (q (w 0x10de1bb81170d5a 0x764233c43b1719 0x1aa40e3843714be 0x4545c244378876) (w 0xddc5998303022e 0xfec1fb843b0e76 0xea440645b1856e 0x297c59e846702e2))) (q (q (w 0xe2c1fd84370b62 0xad414882df03ee 0x2a8c28c443787ee 0x10dc27f851d0a42) (w 0x10de09483fb05ae 0x119e3698ad703a1 0x126c29085950a51 0x112c52d846709fe)) (q (w 0x5dc0138303049a 0x10dc3bc83dd07b2 0x21c16f80310ece 0xadc14282910706) (w 0x10ec0458089056a 0x4a403e83fb07ee 0x194c31d8514810f 0x116a21bc1d103b2)))) (q (q (q (w 0x118423484651546 0x45c088844b0232 0xef427a45958252 0x15d45aa85b68b63) (w 0x17de09487e68bbf 0x13b427a8b7f08b1 0x11c45bf854a8bf3 0x17e42fb843f0aee)) (q (w 0x10e22efca5d0bbe 0x22e428645f98252 0x13a230ac5070a06 0x22e42b246678d52) (w 0x21a345c5770a96 0x16543d9408785d6 0x124c2f185e10102 0x1d447484b5012a))) (q (q (w 0x1ef2349c08d00de 0x178426383bd0886 0x12fc25985e30986 0x244142801b0976) (w 0x16bc34982b5056e 0x1a5e1fd83f70876 0x1dc42e814d0c41 0x61234bc697029b)) (q (w 0x6c1ee8729013a 0xadc04882850706 0x1a5c2d78693056a 0xfec1fb843b05ae) (w 0x10da0a6c087029a 0x1d9c1bb8437822e 0x10dc4da469385d6 0xb7c14882b10606))))))) (q (q (q (q (q (q (w 0x2e5c39d83fb0d26 0x10de1fb82eb0876 0xddc01a80f101b5 0x112c2ef81170b2a) (w 0x10ec1f082d7086e 0x4a417583fb07ee 0xfec2d782d70c2a 0x3c65ac856481b7)) (q (w 0x752114c2330451 0x10de32980f10c76 0x36c21b82e30a29 0xfec2d783f71106) (w 0x14844cc851881b7 0xb8e27f851d0936 0x10de55d834d0ae1 0x143a2caca5f11e9))) (q (q (w 0x143428a8499125a 0x36c2ca85df8a0e 0x2342d782e31106 0xfec1fb82d700ee) (w 0x165632981d081b7 0x165427386ad0a25 0x45c1bb86ce8b2b 0x165617188830b2a)) (q (w 0x5d439d80ad1701 0x7dc3b385951666 0xbf42d482df14ba 0x1894148838b007a) (w 0xb5c06d82b50122 0xfdc4c783fb0876 0xfdc3cf40db85d6 0x53406d8a5905d6)))) (q (q (q (w 0x3a4095438b810e 0x165601b81110d76 0x3c230acb4d0ab9 0x16540678a3f1506) (w 0x1b3422f45958ca6 0x16bc2ef86530b2a 0x11443e7847a88bf 0x117c0bc84910916)) (q (w 0x10ec1f0838b167a 0x5341fb822907f6 0xfec16b82e3010e 0x148445b852885c7) (w 0x119c27f851d0936 0xf743bc817714b6 0x10415a82fd0706 0xfec2d782e3011a))) (q (q (w 0x53406d83f7131e 0x2ccc1ec42e3810e 0xb8c03b82b50706 0x21e0a6808701b6) (w 0xada06dc0d101f1 0x1b120a6c01b002e 0x3c434542e387c2 0x1484546852881e3)) (q (w 0xe2e291849b0a3a 0x1ef222fc88303a9 0x4a43d24467877a 0x21e17480868b2b) (w 0x18522efc1290f01 0x15d230ac51d036e 0x1d446745b18b62 0x12cc1de8b528d17))))) (q (q (q (q (w 0x1f341a8843f00ee 0x14ec2998b8b0c52 0x3400881eb0a56 0xfec043800703da) (w 0x21e09483e107ee 0x16262c486ff0f3d 0x129a314c0870f81 0x29642c446938802)) (q (w 0x1a5e44d84688b13 0x1482352c0870879 0x14fa354c51906a2 0x2a02358c55d06a2) (w 0x8dc3d346c58252 0x1b8e3eb82b4846f 0x207237ac3271099 0x4a43f846698cd2))) (q (q (w 0x1c0e10f87648df7 0x1c1655d84370a85 0x1f5c33444398872 0x1c4659a85428e13) (w 0x2a5c2b889990951 0x1a6425447118e22 0x6dc3888081094e 0x87c3b282d70716)) (q (w 0x4a4314818f010e 0x171e02c85c68e23 0x1c5622084430a45 0xac41ec82ff071d) (w 0x1c6e148829b0e2f 0x1c4431482d70c29 0x185416b80f08c2b 0x18563de856681e3)))) (q (q (q (w 0x150c0da80d11485 0x1c4628c8add093e 0x4a408287bd0d25 0x157435e84648d27) (w 0x1a4e349851d0946 0x4a40c787110e05 0x2c4c2ca85b08d7b 0x1d9415b80770d26)) (q (w 0x19a410f820304f6 0x16c6094818f0b5a 0x1af2168c12905a1 0xb6c16e82d70b62) (w 0x21c0c785ed0bce 0x111c2a445b181e2 0x111c28e46938a32 0x297c29146bd8ac6))) (q (q (w 0x16c43e086458c8a 0xc432645b1810e 0x1c4641188de8e07 0x179a2c9c1290b25) (w 0xf6452c871d8642 0x3c42d8873b8742 0x1dfe16185e68b63 0x16c40c780870bda)) (q (w 0x18542a040f181e2 0x169e2d385228b63 0x84a1dbc91b076d 0xa7c0c780f1020e) (w 0x111c29440f1810e 0x13fa2f6c63b0b06 0x117c58342e585ca 0x2bba30ac1290bda)))))) (q (q (q (q (q (w 0x18ee56b888f039e 0x296c3c0c9ed08b9 0x146429185210f4f 0x163430a863b0a52) (w 0x186c43346158e0a 0x2a7c30a885d106a 0xb9410f82fd05be 0x263c04382d701e2)) (q (w 0x152a30ac62905d2 0xc14352463b9562 0xa4439082bf0562 0x222230ac0870c2a) (w 0x110c28e46a58392 0xb142c447218aca 0x286c28745898c2a 0x146431d84048f63))) (q (q (w 0x296c5b1845c880b 0x276c5b184528f77 0xdc06784050f76 0x23404483990dde) (w 0xac415a839b060a 0x10f452d87270e2e 0x150c49685448733 0x1482202c519093e)) (q (w 0x1bbe52d87e30df6 0x125c25488dd08e5 0x9ec38a86ef0936 0x12421ccc399080a) (w 0x14a42be84fd11ba 0x186c4b443998732 0xe62202c29f00ee 0x1c9c17284050b1a)))) (q (q (q (w 0xbf410f82c504e2 0x263c07882d7043e 0x8f42c48229153e 0x1854162871b05be) (w 0x286c2af4229810e 0x1594251851d0aba 0x8a62c482d70452 0x8f61ab809f168d)) (q (w 0x1b8a16fc5bb0f5d 0x1e438342fd8252 0x4a41674399817a 0xd7c0588abe859f) (w 0x83405d83168acb 0xd7c4d5458986be 0x5660ac81d88c2b 0x1b8e38a870d0a51))) (q (q (w 0x9fa377c0d90129 0xb5c334850d0b5a 0x1dfc16d82dd0a0e 0x8a404381290a16) (w 0x2b0213fc0f10a06 0x4a427681c7139e 0x180427681c70872 0x21c56785190d26)) (q (w 0x111c2d844398252 0xef42ad856d0a3e 0x23742b845b18ada 0x1212300c5210912) (w 0x1ef428e855f11ba 0x4a410f844b0c02 0x87c2c68645077a 0x15d458a87a48c03))))) (q (q (q (q (w 0x19a413d86010ac6 0xb7416b85b10efe 0x1634314843905b6 0x4a40438229043e) (w 0x8943bf87088b63 0x13c427984f507e2 0xb7404382d70b62 0x4a421c822905b6)) (q (w 0x16c609487a28873 0x180624483f10909 0x2cb2314c2c50e75 0x18a421c46699416) (w 0xfc43d242298452 0xc436546298252 0xe6420247098fb2 0x1c36043822904fe))) (q (q (w 0x245c383050dbd 0x21c39f870d0006 0x14ca114c27f0452 0x145c0e3844708ce) (w 0x34008872d0966 0x14e40f281e3000e 0x14041db838f0742 0x7940f1852f0a56)) (q (w 0x21e04380f10452 0x15fa078c44d0a91 0x13ea114c3bd0782 0x9fe11484f90772) (w 0xc162a483510ae9 0xede2a583510aed 0x5d44ac80710129 0xb4e09482d2889b)))) (q (q (q (w 0xa9a152c1290549 0x4a415142a78252 0xb5609482d48547 0x91a122c1290489) (w 0x4a412142478252 0x92609482488487 0x1cba233c1290f31 0x4a43cd46df8252)) (q (w 0x1c5609488088e1b 0x112a38bc1290f25 0x4a4200444b8252 0x1c6e094880a8803) (w 0x1d92397c1291529 0x4a453347658252 0x17ae09485ea8eff 0x271a198c1290661))) (q (q (w 0x4a455747938252 0x1cde09487368f33 0xcba398c1290e61 0x4a43db432f8252) (w 0x160422185248253 0x15ac29b85e70f37 0x1e3419e879a8f47 0x15ac3d1844f045a)) (q (w 0x113a3d1c2730a6e 0x17a4192883d0f7e 0xd6413987a30596 0xeb406387508f47) (w 0xc9407583d907be 0x15ac16588450bd2 0x15ac29b8b748f4b 0x1edc585822c8f6f)))))))) (q (q (q (q (q (q (q (w 0x1e6c29b856b0f4a 0xfc088844a8f4b 0x1d440718245007a 0x10742b0814b044a) (w 0x1ca41ee836f06e2 0x179c1d5857307b2 0x1e8c2a384270846 0xb24236827704ca)) (q (w 0x1e9429b856b0dfe 0x894124436f8f36 0xdbe1ab836e8f47 0x7ec3d2c1e51675) (w 0x17f43bd83a1067a 0x108415147b787ee 0x1564221851a8f77 0x13f422184e88f7f))) (q (q (w 0x1d1c0ef86d08f8b 0xbd437f47d78876 0x110c28f47e383ca 0x110c28b47e78ade) (w 0xb642ef47ed8a76 0x1fce03582a48fe3 0x492404c1fd0549 0x894159480b8de6)) (q (w 0xd0440585190fae 0x25ac42f80c70672 0x148418d89fd0f1a 0x10ec211841f0886) (w 0x8b437f8721058a 0x1a8a159c7e70fda 0x1ac21d84270842 0xd0426581810f8a)))) (q (q (q (w 0x5dc1eb80c706e6 0xb144fe87bf0876 0x12443f387ed045a 0x1a741a086848887) (w 0x8400089fd0f1a 0x1ce4221871f0036 0x8b437f82c50876 0xfec3f387ed0566)) (q (w 0xace16587b70f82 0x217c06383411015 0xc6c4fe878d12d6 0xacc3f387ed0dfe) (w 0x10ec3f387ed045a 0xace16587b70f82 0x1fb437f866f0459 0x30450844438876))) (q (q (w 0x29441398b890416 0x110c49b87d70e8e 0x1edc162843b0702 0xf441d282fb0596) (w 0x16dc27f42b38566 0xace15987c087a3 0x1fb2221c2250fe1 0x296413b86ff0f6e)) (q (w 0x31c58b466f8566 0x3ac1ec83df074a 0x296442285e9064a 0xacc33782ee8bd3) (w 0x1e7c159c36f0796 0x19be15982eb0fce 0x1f8c2f3822d0bd1 0xb743e582f506ae))))) (q (q (q (q (w 0xfdc1d087a505b6 0xf6419285e68bd3 0x1e942f482c514b2 0x19bc2f4c3f70742) (w 0xbba159c36f0566 0x8944e446a39202 0x5c3a2472184fa 0x1eb400b88a48e8b)) (q (w 0x452b820706ba 0xbcc44b88ea8f4b 0x8a42b582c10b3a 0x55c52b820706ba) (w 0x45c48942c18f4a 0xd4217842106d6 0x1d3418c88eb005e 0x2d043bc857905e6))) (q (q (w 0x2e443e382650452 0x1fa40fa87a50a6e 0xd7452b82070582 0x295c21282c182ae) (w 0x10960a68b9086d7 0x167652b82c50451 0x1bac2ce836b0849 0xb0652b85370582)) (q (w 0x284a1b5c3f91085 0x10963bc8ac3029e 0x20522cec3f9043d 0x53c0c247a583fa) (w 0x10c4210858a8f6f 0x162e246852508da 0xc6c1ab82c71325 0x614063896a858f)))) (q (q (q (w 0xeba3dfc14f0756 0x1efc12e87c585e6 0xc6c16287791586 0x295c2c5857906ae) (w 0x14dc2b581570452 0xc3c40b87748453 0x20f441d844f05e6 0x14dc2b583df084a)) (q (w 0xc6c1ab822909f2 0x97c056891484bb 0x1b44187811709c2 0xbcc4b5885f0b9a) (w 0xb1411682c904ea 0x10c429b856b04ba 0xd5c11484f9085e 0x9d4585425d8636))) (q (q (w 0x1bfc19f878c8b17 0x1de437a83ab0ea2 0x974420858b045a 0x13e429b856b0636) (w 0x894122425d8452 0x45c531844a8f7f 0xfe4376480b82ee 0x6ec32a8581101f)) (q (w 0x202c0ea48178956 0x432405c1d70d4a 0xf72086c0e105e6 0x83a40cc181126a) (w 0x159416588df003e 0xa2a2b2c84f0306 0xc0c0f3481d8526 0x1494236811f0d4e)))))) (q (q (q (q (q (w 0x10841628077056e 0x13e412e85790862 0x108440641e78452 0x3ea353c11f0862) (w 0x237c05684e11496 0x10c408f86a702e6 0x11b411484f9085e 0x1a9e12e85790a4a)) (q (w 0xc4a406c1bb0955 0x1c7e191884f0e3e 0xfe45738ac902d6 0x160417980890caa) (w 0x15ac52586a5101a 0x12e40f3842f0842 0x15e408f807300da 0x13e4353846d04ba))) (q (q (w 0x19e4326480d8452 0x2e42b28041136a 0x10c4406844b06be 0x1b425c81e704ba) (w 0x8a427c86a700e6 0xbcc18b41e78a4a 0xd7405e87768cf3 0x26d4086864c8d4f)) (q (w 0x205c0eb410d8172 0x79c292846d023e 0x10c4210825d0af2 0x51418f891883cf) (w 0x28b40ba89f504b2 0x15e422583570172 0x10c42b5811f0232 0x8a427c80770a4a)))) (q (q (q (w 0x11b408b81e7154a 0x8a42c7848c8453 0x79c292857f0862 0x87c22541e78842) (w 0xd0401c42298da6 0x97603b81708073 0x2ba1a0c35b1139 0xd5c39c40af818e)) (q (w 0x163e19f88b488db 0x1ce63c680eb08d9 0x17e23bbc2f30da1 0x79c2fc480d869e) (w 0x20a61aa85f8902f 0x17e2421c4450bf1 0x210c2bf48458692 0x214e1f585f89087))) (q (q (w 0x27e242bc34b0bf1 0x72439b48678012 0x21b613282ee8e6f 0x2612121c2650485) (w 0x15c0d84889943a 0x9f4153488f826e 0x285c0fe88d29133 0x91e13482469137)) (q (w 0x226a44ec35f062d 0x226e1af851d04fa 0x148a45ac2d90935 0xcd419c833b133e) (w 0x146449e822501fe 0x6a406785211136 0x614517814b0a52 0x10d4216835f0c2a))))) (q (q (q (q (w 0x41427f858d053e 0x1494179851d030e 0xcd61fd821e830f 0x240018069030e) (w 0x2342c680590106 0x61e08284ff00da 0x4aa44dc21f0b19 0x24bc293815313fa)) (q (w 0x14a435d81110d56 0xfe40cf86b90a4a 0x13a444d843b07f6 0x41427f858d08fa) (w 0x230645a832e916f 0x185449781550736 0x149429486ab0a4e 0x34c17983f90cb6))) (q (q (w 0x22dc0d481ad0fa2 0x2340c3851d0a42 0x144274858d08fa 0x109c041806d00b2) (w 0x55608284ff0862 0x27520c3c27d059d 0x33c39e46ab85e2 0x10b4178835f022a)) (q (w 0x22de00e8521086a 0x163400e801f1139 0x146428e85d9116e 0x5542f1801f13ae) (w 0x22de14f89090b1a 0x3644ae86bb0015 0x41439f84fe918b 0x234034887a919b)))) (q (q (q (w 0x41427f843d0cb6 0x2b0c52d89388cb7 0x24f405c816909a2 0x1cc14f865b0a32) (w 0xaec46682f30a42 0x10f41fc852908ba 0x22dc23e82bd0a4e 0x1a4584810509fe)) (q (w 0xb3a32dc8cd0a4a 0x21ee1fc8529116a 0x41427f842d087a 0x149413e865b0446) (w 0x91232dc51d119a 0xd5c29188cd84d2 0x187422e851d044a 0x14840aa8435007a))) (q (q (w 0x289429348d18cb6 0x1a437688d58e3e 0x5ac179852508fa 0xa7c385851d0362) (w 0x13fc45b8073127e 0x23a632d843b020a 0x233622e8ad11199 0x1e9e29187a70a31)) (q (w 0x147413e88b508cd 0x14a407680370446 0x23444748ac9141a 0x1c2c0d881af0a4a) (w 0x1cc2f1893f0a3e 0x41427f88b702aa 0x196a076c65b0876 0x2d446a446786ba))))))) (q (q (q (q (q (q (w 0x1474179847d00d2 0x22dc039837b053e 0x22d437d48d188ce 0x234456485290df7) (w 0x148428f851d04fa 0x1cc49f81550bc6 0x146408284ff116e 0xbc439e48d188ce)) (q (w 0x148421a842d0512 0x119c28c80cf0876 0x3b446885250272 0xa7c0aa88b70cb6) (w 0x3b628e810509fe 0x2d44f280e31305 0x1c1c38587d90172 0x119e21a824482ab))) (q (q (w 0x14a445a839d065d 0x9a42918b250a42 0x13fc218842708ce 0xcbe28e827d020a) (w 0xcbc28e82250a41 0x119e05d86c6865f 0x119c32dc1a70121 0x2b44268846786be)) (q (w 0x90422e832f007a 0xcbe076810509fe 0x1bda39ec20b13ad 0x109c460432f865e) (w 0xe7428e827d0862 0xcbc1fc85290def 0xcbe08284ff0a42 0x119c02686fb0a31)))) (q (q (q (w 0x10f41fc85290a42 0x3b408284ff06be 0x8446944678a3a 0x119a37dc361034e) (w 0x265a233c51d04fa 0x296c18c852304d2 0x1874189835708ba 0xc00c801b1206)) (q (w 0x2d438f48b7884e 0x1fbc10787469183 0x2b2429487a70f82 0x147c120804f1182) (w 0x148445b893f053e 0x41427f84d10b1a 0x230613987388e8f 0xa1e143806700c5))) (q (q (w 0xa1c16486e505dd 0x260c460852314b6 0x1dcc0b885290302 0xd7402181371042) (w 0x24fc3a385190c3a 0x1344076829f116e 0x41427f82f30a42 0x119c2c6832f0a4e)) (q (w 0x1a9c094432f86f6 0xcbc048807d127e 0xdec13e84670b1a 0x3b408284ff085a) (w 0x25040aa432f8a3a 0x13fc2c6870707f6 0xfec10f80ed020a 0x41427f832f0a4a))))) (q (q (q (q (w 0x52c061892e82ab 0x1f64197c17101c6 0xfec09c87070e16 0x6b2233c10509fe) (w 0x41427f81b1065e 0x145c06b890c865f 0x2daa372c10509fe 0x65c3728a1f12aa)) (q (w 0x13fc09b85170a3e 0x3b41978165020a 0x148c34485208dcb 0xbac35189a30a4e) (w 0x6fc073852905d2 0x6bc05a8a0d01de 0x147c19781650dca 0x55416b810509fe))) (q (q (w 0xcbe07684670a4a 0x1a2616b86290a41 0x1474292827d02aa 0x119c048861d0d47) (w 0xcbc08284ff108e 0xb5c314432f81da 0x20e4181825a8dcb 0x55428f82e905d6)) (q (w 0x96c37b852684b7 0x187442382cf0446 0x14a429086a30a32 0xcbc21d83f90122) (w 0xb5c08284ff085a 0x119c292827d02aa 0x146212dc51d01da 0x96c2c6862f0d46)))) (q (q (q (w 0x25f4432432f81da 0xfec12d858d0bb2 0x24408284ff065e 0x3b44ab425b81da) (w 0x3b608284ff04b6 0x55416b88b90a39 0xcbe290825b00fa 0x14642f882eb04bd)) (q (w 0x20c2ec815513b2 0x96c08284ff01da 0x1cc429240ed865e 0xb5c12d807d01da) (w 0x3b6216851d02aa 0x225c2c6888902e5 0x82403a8083004e 0x55412a85f482ab))) (q (q (w 0x13fc49f80750a32 0x556076851b020a 0x10b415c827b0251 0x1d40aa824100fa) (w 0x13fc076851b127e 0x146c49f820d020a 0x55608284ff01da 0xba437482ed0071)) (q (w 0x145c11287a705fa 0x28ac01784d1085a 0x2d45648529116a 0x21d4027807702e6) (w 0x28a45be824113fe 0x55428f85bd004e 0x13fc076851b0a3a 0x178a01cc521020a)))))) (q (q (q (q (q (w 0x3b428d807500de 0x16340aa898c8413 0x21ec01c810509fe 0x10b4048862d044a) (w 0xe40aa85210a3a 0x95613d810509fe 0xa44186837105dd 0x1aec179828b0256)) (q (w 0x10ec1fd81110d72 0xabc06c81b10352 0x1bc04682090556 0x3b428d815504aa) (w 0x41427f80390b1a 0x96e306852684ab 0x4ac45a815313fa 0x1aec29285290386))) (q (q (w 0xfe40d981110d72 0x6c40d4843b07f6 0x9c046820901b2 0x3b428d81550a3a) (w 0x41427f80390b1a 0x18b40fe87a28387 0x70c04882b9007a 0x55421a852104aa)) (q (w 0x147401c80ed0a36 0x199c2ce85a08387 0xaec162813d0a4e 0x109c04882b50bb2) (w 0x3b428d81550862 0xe42c6810509fe 0x199c0af42098386 0x2b4052812b13fa)))) (q (q (q (w 0x45435d88bd0282 0x10c421d83fb0222 0x1a409684e9004e 0x1a2c06c808d00de) (w 0x145c076851b0386 0xe42c6810509fe 0x956463891282bf 0x27040a3835f1189)) (q (w 0x1d4046868b02be 0x55428b851f0412 0x41427f80ed0a36 0x8260e180390b1a) (w 0xd8421c87db05dd 0x9541c288c50c26 0x273c4e088db028e 0x1a2c155815f01b2))) (q (q (w 0x1842ec809100ea 0xe42c681c30412 0x9c28b851f02aa 0x41427f80ed0a36) (w 0x3b61f685f88073 0x1e320aac22505a9 0x1fb41168275046a 0x57e2f686e30fce)) (q (w 0x4941ed80a10f51 0xc6c460846d0d0a 0x19bc1bd815f0de6 0x17b43f6822d04ea) (w 0x1dda0afc6e30fce 0x1b8c337837b0fda 0xd5c0af85ed058a 0x20ec227415f8dc6))))) (q (q (q (q (w 0x1b8c337837b0fce 0xbba0e1c15f0bda 0xdec3f382099076 0x17b4371815f0cde) (w 0x2c0028a0684ab 0x1b8c18d85ec84eb 0x95413b82f30eea 0x1b8c337837b0fda)) (q (w 0x1b8c1ab81c30bda 0xad403b87c48387 0x70c337837b084a 0x1fb437f85ed02be) (w 0x1f9c10486e30fce 0x17b40af866f06f6 0x21842f3415f8dc6 0x9cc2278b9705ba))) (q (q (w 0x70e1ac8b8b02be 0x12dc177873b0fd1 0x57c5c5864514b2 0x296425b82ef15c2) (w 0x2e2c0af81c30c8a 0x23fc05289b68413 0xbcc48f8255830a 0xf7437382810e52)) (q (w 0x19140af8b430756 0xb140e1c2090386 0x40c3ce86788413 0x163c359841c855f) (w 0x16fc09283f7014a 0xdcc18f82af05d3 0x81c5a2833d06ee 0x2e5c5c485e703f6)))) (q (q (q (w 0x9cc15f82c306b2 0x57c0e182090c8a 0x144c22384fe8387 0xabe36085e68413) (w 0xcbe29284470afd 0x113c2f382dd0f2d 0x9cc5cb8b8902be 0x119e322843986b2)) (q (w 0x16862fa84490349 0x28ea2dfc3ab07b1 0xf740a5872901c6 0xeac16d89d3083a) (w 0x9bc13585a103f2 0x119c139824102be 0x15e422485248bb3 0x154c13e855e8bdb))) (q (q (w 0x1f1a2f8c9450892 0x29642facb891242 0x176417782dd06ba 0x2e5a2ecc46702be) (w 0x1bb2316c35904e6 0xbbc1ee866f8816 0x24ba345c15f08ce 0x1d5a351caff0892)) (q (w 0x69423386e3875a 0xbbc22482db05ba 0xa9a37bc43902be 0x1ac0fe85ed0be2) (w 0x122c39dc2210c86 0x60c06580cd09ee 0x154c0d286f715fe 0x119c0e184210892))))))))) (q (q (q (q (q (q (q (q (w 0x10e417782dd05b6 0x11f237bc68b02be 0x108406580cd0e76 0x70c28d868b08ce) (w 0x147c0af85170bce 0x1a8a065c43905de 0x119c27480cb0dc6 0x147c0af85170bce)) (q (w 0x32e21c82ef0dee 0x32c0c08183125d 0x32e34584670dee 0x145c2f3866f0ead) (w 0x57c17780cb014e 0x6fc0d7466f88ce 0x6943ab84668dc7 0xb6c16e866f0892))) (q (q (w 0x1bde21c815f05de 0xa456484010a1d 0x17bc09380f30076 0x104c2f685f1030a) (w 0x1bdc1d0840f0816 0x19bc224855f0952 0x32c052809f014e 0xbbc16b82dd0d16)) (q (w 0x176423381c302be 0x182c36640298872 0x143c0da81d1022e 0xd740bb843d07f2) (w 0xeac2ec842707ba 0x9ac2d0815f08ce 0x12a4120802904de 0xf7201dc4390892)))) (q (q (q (w 0x57c1d5872904aa 0x115c5d080908197 0x1b402980f38896 0x109c47f80650c16) (w 0x13fc29085230bb2 0xfe40a581c101ce 0xf741ae803b100e 0xb6c0f684670756)) (q (w 0x90413585a103f2 0x57c21c802904de 0x26cc05c80f28383 0xa3402f805b084e) (w 0x115c1b340f38386 0x14402983390c5e 0xa740e08065083a 0x13fc065818101e6))) (q (q (w 0x1e1c403852107f2 0x7b416d82650846 0xc641ee852303f2 0x57c1d5803b07b2) (w 0x90413785a108ce 0xa621c802904d6 0x148201dc2cb0c89 0x24ba028c575088e)) (q (w 0xea029ca09088e 0x178a065c0290cba 0x1492079c4c7088e 0xa842bf41c18542) (w 0xa415d81c1088e 0x64c2f981fd0d7a 0x1f041fb83f90386 0x162c0fd41c182be))))) (q (q (q (q (w 0xd6413982c91712 0x956449815e83a3 0x7021b3c3f7071d 0xa40af862d03a2) (w 0x9ac2d041c18196 0x7ea1c7c24103a3 0x694224851f0a2e 0x14841fc83d08803)) (q (w 0x1bcc22584570dda 0x11241ae825f007a 0xb240af838f084e 0x70406586450052) (w 0xfe42db850e87a3 0x112c36686ed0ae2 0xd7412f803d0de6 0xb241c783d10a46))) (q (q (w 0x57c21381c10c8a 0x7420e0c0cb0052 0x111c24d41d184e6 0x62a1c7c081095a) (w 0xcfc0de80530e9e 0x57c1fc84150832 0xe3c4de418b8c8a 0x62c0c9820904fa)) (q (w 0x62e20f837b05e6 0xcc0c58893065d 0x191435e8009006a 0xa5c14a82c90456) (w 0xa40e1815f03ea 0xdda019c1c10446 0xdcc18f815f05d2 0x70c166418b8c8a)))) (q (q (q (w 0xa5601980cb0052 0xba6287844909fd 0xf4625484490935 0x107c13e80811379) (w 0x1474224855e8873 0x119c21c83d088cf 0x8b42c585ed05d2 0x7040f082230052)) (q (w 0xfe40c983f7052a 0x1a8a014c1c302be 0x2a405180a7172e 0x742014c35d0052) (w 0xce01980cb0482 0xa601980290dd9 0xce245844908f9 0x32e28d84490aa5))) (q (q (w 0x1420e0c63f0a35 0x1a4a0e1c533045a 0x746014852b045a 0x3ca14ac36f065d) (w 0x3ce003800d0022 0x2baa1b7cad10489 0x1e3a21cc31b06ae 0x1af41128423083e)) (q (w 0x1e2419c81c303a2 0x57c0fc81f507ee 0x1ac27445a18592 0xe3c16a45b788fa) (w 0x9f43e083f90412 0x1af411285a1052a 0xb240e881c10386 0x107c0fc81f5057e)))))) (q (q (q (q (q (w 0x3d40c541c182be 0x3cc0e086c103f6 0x62e176843b172e 0x2a9c20e814f1269) (w 0x220c33341c38172 0xb560da868283a3 0x168622384ad09f6 0x6cc20e839b0799)) (q (w 0x149c27484210d06 0x74410482bb02be 0xdcc18c82090b42 0x48402981c305da) (w 0xdcc064818b0896 0xfe421d842706ee 0x20da0c5c2ed02be 0x70e0fd86e9043a))) (q (q (w 0xb7419e838f0315 0x3cc0e080290386 0x824176843b172e 0xbcc0af86bd07f2) (w 0x29c029418b852a 0x1aba029c0a90146 0x111c274421d85ba 0xd5c0e143cd89f6)) (q (w 0x62c029821d05e6 0x704014815f01e6 0x62c21c822c8317 0x156c16b87208383) (w 0x15042fe854f0ace 0xa40af841f0382 0x162c0c582c5052a 0x1f5a0e0c18b02be)))) (q (q (q (w 0x62c16281c105e6 0x2b1a0c5c2550052 0x7061fb877b0fd6 0xb741628423083e) (w 0xec32282c90802 0x17320e1c15f0316 0x87627b88df07ae 0x17b413e82bb0f75)) (q (w 0xb1406582250386 0x20da12ac18b0c8a 0x11241af85b711fa 0x954034806b043a) (w 0x32c01481c305e6 0x10040f58033058a 0x62c01d86450592 0x233429141c3844a))) (q (q (w 0x112c11280290846 0x8760c584270386 0x6fc50681831455 0x9561fc81af0362) (w 0x2c6c12a807d1379 0x3e212ac27d019e 0xfc0c58a5b084e 0x112427b846b04aa)) (q (w 0x107c034806b043a 0xb2420081f70066 0x112c112815f0076 0xb1406584270386) (w 0x9f4151818b0c8a 0xb1406582bb0842 0x17b2019c18b0c8a 0x108c20f80330382))))) (q (q (q (q (w 0xb2420082dd058a 0x57c0c5803b0c8a 0xfdc5634033844a 0x62c01984668077) (w 0x146422485448067 0x11242b840f98052 0x7060c580f90066 0x62c07c80330a41)) (q (w 0x108c56940338382 0x112a0c5c029084e 0x205429041c186de 0x7f4132851d0387) (w 0xbbc01489430fd2 0xcc0af86870066 0x9a40e1421d8c8a 0x21c3f4845d03fa))) (q (q (w 0xcc014815f05b6 0x2cc20e1c51d0a46 0x1d9c3bd828b0006 0x250c2e282b50802) (w 0x70c177821d00ee 0x1914019802902be 0x5d41fc882c8387 0x6c01087190122)) (q (w 0x83e108820f00e6 0x106c1e981bf1001 0x206421d892f082a 0xcc4278313062e) (w 0x62a10ec15f05e6 0x2b405c844b08ae 0xbbc1078427043a 0x1914019802902be)))) (q (q (q (w 0x9f429086e50a46 0x62e28e80cb0bda 0x83e28e827d0d11 0x108c21e835f0381) (w 0x11741348029084e 0x147429082250a46 0xfe40ca82e88383 0x17b4274839b0382)) (q (w 0x10720cac51d02be 0x62c107819511fe 0x32c322803302be 0xd12065c5ed0386) (w 0x24fc0d6418b813e 0x36c05e816505d2 0x14841798ad10626 0x614325844b08ae))) (q (q (w 0xeb420484110316 0xc8410889eb07b2 0x57c21382ef04f2 0x1d9c29186450052) (w 0x103c3ab418b8066 0xcc0af818b0bce 0x32c28b851f0c8a 0x201c3b3878a8197)) (q (w 0x190c1d083210bce 0xcc0af80cb07ee 0x32e28b851f0c8a 0x11240c5c2250ae1) (w 0x17b20cac4670196 0xd7c21e83f71406 0x9120e0c15f083e 0x70422581c3807e))))))) (q (q (q (q (q (q (w 0x9942138423032a 0x1124235846705de 0x70a0cac0330196 0xd7c2b8844b044a) (w 0x20417483f9087a 0x108c23583d1032a 0x32c224815f084e 0x119c01982ef04ca)) (q (w 0x99440a8570832b 0x1124233803305de 0x3bc35141c18196 0x2a2c34387c30306) (w 0x7f43f486130ef6 0x6542a989430382 0x1124322802902be 0x65601982ef0196))) (q (q (w 0x17b42f886290ae1 0xb5c32283210c86 0x14d40ca84670bce 0x11240af80330ad2) (w 0x62c16741c18196 0x65423382d7083e 0xba20c5c0cb0892 0x22427b819902ba)) (q (w 0x1bc4034807700de 0x102c0bb818b04f6 0x8541ec83df0826 0x70404385ed0fd2) (w 0x6542f382db05ba 0x32c22485350ad2 0xcc014815f0c8a 0x14b20c5c7c10197)))) (q (q (q (w 0x102c4d241959716 0x57c52c87790756 0x7440ae41998066 0x1dc0cc83cd0412) (w 0x6540c982b500d2 0xcc0af818b07f2 0x66613e827b0196 0x89420f838f05a5)) (q (w 0x1bfc15741c180a2 0x1544548064841f 0xb6c1d3829d0726 0x222c104405587ee) (w 0x1544d282d70382 0x14c0af8033065e 0x9ec0cc82b301e6 0x1fdc4d240538196))) (q (q (w 0x1b02032ca5900ab 0xbac19283d9081e 0x296403280f38bce 0x14c35e815f0066) (w 0x14e029852f0196 0x32c3bc84090f81 0x1bfa032c15f0066 0x2bac0ccc78d05f6)) (q (w 0x57c2df877906ae 0xc6c03280cb0066 0xe3c0aa40658196 0xfe410480510d7a) (w 0x107c02980650316 0x2bac3ba405182be 0x1dba032c31b00a7 0xc9c321835705e6))))) (q (q (q (q (w 0x1de43fb81988197 0x150402a869282ab 0x14407c80290a56 0x3e4079815f0066) (w 0x14429585410d26 0xa60af80290066 0x1184090858709a9 0x146451e833f133e)) (q (w 0x1de41d680cb0052 0x1302019cac302ee 0x2c002833d104a 0x1ce43c68a0b001e) (w 0xbec1d6803304da 0xc6c1ab8aeb0196 0x2b22007c7790fee 0xfe44594033810a))) (q (q (w 0x15601485f880a3 0x17e2079c58d0895 0x84418640f9838e 0x2be428c415f8eea) (w 0x66622085f88317 0xdfa0e0c1bf0685 0x8262968537077e 0x8560b9876107bd)) (q (w 0x1bea10ec3fb0fb1 0xf0c27a42558096 0x52c3da42958aa2 0xace17f83d8853b) (w 0xba621884210d85 0xe8416e822d1009 0xbae2a7852d1516 0xa54175892d0c0d)))) (q (q (q (w 0x10c4210888b0aa6 0x12842778a570b66 0x146c54282e90c56 0x154c08d851a852b) (w 0xfec218844b0f82 0xa5454284ef14ae 0x13bc52b83fb043e 0x1edc1ef4295950a)) (q (w 0xcd454242e987b2 0xc961f2873685ff 0x146a0ccc3e50331 0xbfc26b80290d4a) (w 0xd3c19242ff8366 0xc941758558864b 0xa428d811b0aa2 0xbfc14a894f09ae))) (q (q (w 0xbae54283fb043e 0x253a17fc2950bf1 0xc9654283fb043e 0x111414a85b10a99) (w 0xc942a8834b0aae 0x1b4c26b42eb85d6 0xa544e285f8864b 0xbfe4a782fe864f)) (q (w 0x215a175c2eb0aa9 0xa414a8551161e 0xbae175837b138a 0x662197c0bb156d) (w 0xeb44bf41998696 0x94c1884343814a 0xc7c0588113135a 0xd161ad84bd14fe)))))) (q (q (q (q (q (w 0x2a1417581cb0aa5 0xb6c18e896a8397 0x21453a436f8bce 0x51449b80ff0352) (w 0xa761ad80a5053a 0x11b406982530221 0xd6c1868a7f068a 0xa741a2c5570636)) (q (w 0x14b41ed8779106e 0xd6c187830d0042 0x204a14ec5570636 0xf540a7883d068a) (w 0xd162ab835b0a5a 0x24dc42f887104bd 0x1ea414b80a504da 0xa741a28ac3106e))) (q (q (w 0x72c2a7852d150a 0x155c18d835b061e 0x146a136c2eb0aa6 0x13bc14ec1170d5a) (w 0xa5430283c8868b 0xa562ac843f078a 0xde4186825302bd 0x14b408882950632)) (q (w 0xa74175855306b6 0xc0c4eb429589de 0xd6c14ec04d0226 0x24dc06c82eb0aa6) (w 0x34c175855306b6 0xd441934379950a 0xa541a283790a7a 0x9b421f88bb0aa2)))) (q (q (q (w 0xbcc0e58ad90ab2 0x27f43d48ac28397 0xa560bd873484db 0x135c54d81cb05fd) (w 0x72e2aa8a690396 0x17e217fc87104c1 0xa40e5432786a6 0xbac2a98a851116)) (q (w 0xfec09a89528397 0x22bc0d642eb9322 0xc9e1f28326868b 0xcb6203832d05a5) (w 0x4a21bcc6a109d1 0x1c8a094c3eb0cb2 0xd44122438f823e 0x6cc51f4393844a))) (q (q (w 0xf64205898e874f 0x30c00a80248757 0xf7c110831504c2 0xd7416583210402) (w 0x252c0738afe802b 0x1312012c14b021e 0x5d4313813712c2 0x256c26242018172)) (q (w 0x5d431381370342 0x1932100c0b90402 0x2d42110c35f1206 0x1b403984c504a2) (w 0x10ec33543ad8402 0x1b403983ad098a 0x59c57f80c70402 0x4ac4da43cd8402))))) (q (q (q (q (w 0xf56036820087a3 0x27406c802b0351 0x59c29a801707aa 0x2522015c14b0402) (w 0x28406c83d10876 0xf4621d8114813b 0xac04e881f1292 0x8040b48535079a)) (q (w 0x9404781a88057 0x5a42b4843b16ca 0x34c052820102ce 0x8040b383ad0056) (w 0xae05c8830804b 0x94100853514a9 0x23e020864c804b 0x129a012c02501b2))) (q (q (w 0x13fa04ec57705b2 0x244a100c51302f6 0x1d343758371006a 0x1fca1d6c0410c7a) (w 0x242431743cd857a 0x236425543d58062 0x2a742fc43d7891a 0x102602b88488803)) (q (w 0x1e82207c5850ce5 0x211433244118242 0x241c1df809702d6 0x4dc01481390972) (w 0x10f40d181148827 0x4dc56a84128847 0x14d2209c13907d6 0xd7c21144418872)))) (q (q (q (w 0x104e046841302d6 0xf8e24883e30919 0x17e4211c3bf03cd 0x115e4528262888f) (w 0x142f381c1100d 0x1c54383230642 0xfe40e0446787f2 0x1cc20941c185ba)) (q (w 0x13061ab89108827 0x17e4277c1c90071 0x4c409c826c8a9f 0xbcc3a7426d82ce) (w 0x4e4338826d0066 0x153a136c41302ce 0xd8432b45578052 0x108c2ab45858086))) (q (q (w 0x1284496854c8b43 0x191c2a8851b0ab2 0xf741da88510b42 0x19d409c83eb02ce) (w 0x168a1dac02904da 0x1dc00683b50e96 0x1dcc01985850086 0xbcc1ae830f05ee)) (q (w 0xed6209816b0272 0x118a250c2a109b1 0x164628d853d0b22 0x138210ac215150d) (w 0x168e2bc85250e6e 0x13642728a190929 0x16c6014854f09ba 0x16c4014854f09bd)))))))) (q (q (q (q (q (q (w 0x1e8406b81af0366 0x1c7c21d835f0066 0xfac0008423127a 0x19c4042870505e6) (w 0x104c1368077076a 0x4e4098816702d6 0x4c42c885528263 0x4e41da82150632)) (q (w 0x1dc136816b02ce 0x85621188528263 0xf72136c4230a79 0x1ef21dac869103a) (w 0xee42fc44138846 0x164611187f089bf 0x1ce22d8c18315d1 0x28ea2e2c0a71512))) (q (q (w 0x2c0a2ecc0c30d22 0x240c34e45ed8302 0x2e41af893d0002 0x11b414b86fe8be3) (w 0xd5c4f389fd1586 0x18161038908852f 0x44c33689951385 0x238a303c361009a)) (q (w 0xe2314c08304aa 0x203c267462b838e 0x2262316c4d5020a 0x1cc426b463f83fa) (w 0x139416c842d0f5a 0x12c424a88ad09c2 0x20c26c80850ff2 0x41426784cd00fa)))) (q (q (q (w 0x11dc33f88768c8b 0x16f4034813109ae 0x4dc04b86c90ea6 0x191e2698105099e) (w 0xe4213817f0d01 0x2144143430b8616 0x109c18584e30302 0x12c423b83a909ae)) (q (w 0x1a9c323875302e2 0x133c1fd84e109b2 0x12dc47d4287820a 0x134c26d88510bf6) (w 0x1b2418584e3104a 0x11dc143806d0ff2 0x1a9c32383a909ae 0xfec27082f309b2))) (q (q (w 0x41426784270876 0x18b432284cd0dda 0xa1e277862b09aa 0x18bc31382551155) (w 0x6a435c812a84ab 0x9cc50d84f68617 0x12cc03781ca899b 0x2814111860505c2)) (q (w 0xb6426686f3112e 0x13c412a84e9092e 0xfec1fc84f909fa 0x13b41b0843d09ea) (w 0xa1c315810509ce 0xb863288a0084ab 0x13361b0804d11ca 0x1334317807d05a5))))) (q (q (q (q (w 0x13363798223085a 0x188c05b891d156d 0x133e08285070c5e 0x13447284cd05c2) (w 0x17404a42e186c2 0x239432686a70c12 0x5b2266c62f009a 0x34c0d0812b018e)) (q (w 0x2dc55b81130d3a 0x23941b08a010c5e 0x259c471416d809a 0x2394500862f02da) (w 0x14320b6c361009a 0x1ae40d444d58f62 0x1aec0b5830a8c0b 0x181c04280d90b0a))) (q (q (w 0x2426a816b8c4e 0x414170827302da 0xa1c1b0804d04aa 0x1340b5416d8072) (w 0x143a0b5c00906c2 0x5ac22d850d137e 0xa1c082826504e6 0x954327803904aa)) (q (w 0x5ae1438361009a 0x9540b58a01099d 0xa1c1b0804d11ca 0x19320b5c16d05b2) (w 0x280424c816d81b2 0xd8402688e5020a 0xb86143825502d6 0x20c24980b7034d)))) (q (q (q (w 0xb8431784990c4e 0xd84026810502d6 0x18a20b5c28704aa 0x134317836111ca) (w 0x14543ce84cc834f 0x1c0c1b08105034e 0xca20d3c04d0c5e 0xd8405c8759021a)) (q (w 0xb8611683de821b 0x23941b0810d1401 0x1942086c2f3009a 0x14543ce810d04e6) (w 0xd840d38a01020a 0x28040b6804d11ca 0x239412a816b034e 0x4361438361009a))) (q (q (w 0x20c47180b71245 0x95408285030a56 0x2de048810d050e 0x140c09b8609050d) (w 0x12ec12a8105021a 0xa1c08680b7008e 0xa1c313828706be 0x2de082810d0a06)) (q (w 0x187c082816d0a05 0x2dc039806d0976 0x43414380f504aa 0x98a086c5f9016f) (w 0x9820b5c1df03c2 0x5c20b6c2630462 0x1bb42a241a7811a 0x95609881728463)))))) (q (q (q (q (w 0x81c14280710571 0xa1e00c8b2e84c7 0xc2e44780e30811 0x38c2ec8a0b0c2d) (w 0x30c09c83fb0e16 0x78c39644938296 0x1024266c0950132 0x2992204c3fb0d96)) (q (w 0x241fd888f0616 0x5d4249821c899f 0x27ba249c13902e2 0x133c0ba8493060e) (w 0x1cfa267c13907f6 0x135609c8175060e 0x1cfc26788ad15f9 0x1cb40f181750926))) (q (q (w 0x2bb226ac13909aa 0x2ab4042807300ee 0x4e41fd80a5037e 0x27ec55345d9899e) (w 0x2d9c2a4460782a6 0x146451e84810b62 0xd7c1ae844b0a8a 0x181c44585d9016e)) (q (w 0x16c609c873f09aa 0x16c438480730811 0xdaa26ac3fb09aa 0x9540b7436b814a) (w 0x10b420f8a4084ab 0x2cc0c182548b63 0x2a7c17584188bb3 0x1d244c880990732)))) (w 0xf841f58709029e 0xfac1f083450056 0x2b814a 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1026919682631073927),(5,1026919682631073931),(7,1139547611097399374),(9,80273610948624),(10,136903157997769),(18,1080966727188471920),(19,14429921343),(20,129),(21,6936818045462571794555),(25,9335079424828693086347),(28,524351),(29,9335174031210079502548),(40,1139514072368496787),(41,8781695138458473447624),(42,67078129041470),(50,75264524673635164620439752),(67,133605495595214),(71,100617059385483),(73,873790146729820294),(74,873792345753075846),(75,873796743799586950),(76,124804368777350),(77,873793445264703622),(78,138545579401307),(85,107214464712872),(87,8929061901823307538601),(91,639039),(95,819750800968704134),(101,1139547611097399465),(109,32341680539510592244146190),(110,95669055742090),(111,102266125508746),(118,4722897970854976249918),(120,9298276038911934242894),(121,12215238702),(123,34156212980577554080808998),(124,4722915986902752960567),(130,516155),(131,13087727702),(133,118210855911559),(134,576527830432464974),(142,4612194984014454841361),(147,16107577518),(148,1089984365360316442),(152,1121499123834839191),(159,950361788171845811),(160,1089971177462849682),(161,76473487377727441545355410),(166,118761685377159),(170,9335174030111238979778),(172,38690016845525740794806311),(173,517946396499173414),(174,517946396499173398),(175,71939646574251814684311746),(181,130855776837774),(182,1071970524526592142),(195,4501523518525920698442),(196,968374534997622918),(197,1117005969499996217),(200,3712052378170168827655000110358554),(201,14362820694),(202,14497112150),(204,563014832191529022),(210,1080980472493310064),(211,101167352135823),(224,139101979762861),(225,4058644027621966733329),(226,9150688575523980214422),(229,14362787926),(230,1049453076279591087),(231,544997681681326127),(232,16644489273),(233,4722659249834531618863),(238,282280555275775397087943393298),(243,16241320050),(256,1116994966062047287),(260,73147908171417618089730098),(263,76473450484243694521843906),(265,1126033510593151158),(266,1089941485950525502),(267,1135044011537080521),(270,1094478076094898330),(271,2048175),(272,1017914132845117575),(276,1125962033612177464),(277,13691871370),(278,1121521666105114818),(280,137455060516942),(283,1085498366912733360),(286,138554639777961),(287,8781487945385206186150),(289,941312800562167878),(290,495439944778072078),(291,4169459600052776476686),(292,495439394686681102),(294,75264487780141517025624203),(295,113813011087502),(296,1080966725309087856),(298,1121499123901980838),(299,1085498366039531569),(300,16644513965),(301,9150148073741452050492),(302,118209849516210),(305,1094492920844050579),(310,1089988771393232974),(312,133605160050835),(314,589328374629706489465985630350),(319,136355683680375),(323,1094477526070321287),(324,9224466535823403532434),(325,133055135768722),(326,133055269986450),(330,544971293200973879),(331,1121528811387027632),(334,8781699631610189963402),(336,517963990832963654),(337,531473140380483606),(338,531473140380385302),(339,531472590289027094),(343,76473450484243694521811138),(345,1121530462869323975),(352,1089984917264023607),(355,76171588022775451588452521),(359,549489738181656650),(360,549489738181656602),(361,549489738181591066),(362,4243043903368260198426),(367,619043469044410695569397334150),(368,9187523509178924023992),(369,621521163913794005111881080892),(370,1135039059975700538),(372,1121523865061081256),(377,1982691),(382,65289927034748691030958154),(383,71938761044959085800595623),(384,8892380107049778143374),(386,136353267253359),(389,9224214310602019102867),(402,7895990152011029422136),(403,4722929497701433720879),(404,9150666055327558205606),(406,2596457951153568316700270065582106),(407,113811198918791),(408,316950432936937920507253448730),(409,752164363649351735),(410,16308986031),(416,1085463729074946190),(417,9335178538109181067445),(418,9224218816401005461676),(419,138554371711148),(434,1139544311555596466),(435,1139544862452629714),(436,4722875449006535335984),(437,9335142475223409205418),(439,76473450493250893776437424),(444,1080977172481245238),(447,36876591452328370083913778),(453,138554571751483),(455,4722875425365625643025),(457,481935193277063182),(460,1094492919501873287),(465,1121529914053034197),(467,851247403742085146),(468,118209782366271),(469,9261387048867591815369),(470,8892348575255182565515),(471,9187564040476864192694),(472,626472622208523625060424384684),(473,1117027414004367540),(474,1121529362283692178),(475,138552290541679),(483,316950433490470862504117895225),(485,136905507086549),(486,4464643538427195088921),(488,1130499725147291790),(490,7896138808737857364107),(491,73144734966614030524309559),(497,138554706452504),(501,1982587),(505,12483256384),(512,73147612721771263837487166),(514,75566829811910882765193350),(516,73449180359634182921601158),(518,9150404786065225793584),(519,72846562308902719162171568),(520,72846193157825370428661928),(521,73144734935103128461762622),(529,16241320023),(530,9298280542513911234771),(533,76171514199768712611283118),(537,113809789468807),(539,131955220668495),(540,16712081603),(544,16711704688),(545,4612167953620597694493),(547,8928800659505318387774),(549,11677450286),(550,532372856547274895651708911754),(551,132505916866767),(554,136355885326525),(555,1071970524056371338),(559,9150404786065225793596),(563,42041886285924796722426505102787657863),(566,136905372598448),(570,80273610948632),(577,4611978786491718672409),(585,1094477526070411414),(592,6419984899992422236206),(600,783706608773414958),(601,819735405792378934),(602,837749804301860922),(603,1026937277300465858),(604,1089951383434608754),(605,927821796849270862),(606,963869287847886934),(607,80273610948698),(608,136905372745894),(609,80273610948714),(610,1080944184179867760),(611,1116972981198831736),(612,544971292731129894),(613,1135006073687965820),(614,73449143448125039587704966),(615,1094506113641406611),(618,133603213631566),(623,4722915988552356315198),(631,516143),(642,355820107844632593),(664,130857253388494),(679,576527830432464943),(683,67078129041455),(690,9187442432289594007721),(706,932347938948300939),(707,576496490189807633),(708,124259243778183),(709,139104932995277),(710,12215238719),(711,9335137999663073304749),(712,914299449940336669),(713,576525630872182843),(714,4501487489728901693519),(715,9335174031210079281335),(716,74962256325244460224544966),(717,8781623074816718921863),(718,16980074671),(719,71939498959765728715653262),(720,1089938187415642159),(721,73148867307533858946039918),(722,76171181649373509183799343),(723,131948912025659),(724,12483674175),(725,1071970522580246694),(726,1523835),(727,12483739711),(728,554009278982619191),(729,136353804632183),(730,1080956830509563958),(731,100061397123095),(732,102266258858047),(733,8965991420966902775942),(734,118209782169742),(735,1139547610493419733),(736,76171551124784806201073842),(737,1130536013192077488),(738,1121529914052853933),(739,102266997989527),(740,1139548161054187691),(741,932353986262294667),(742,127558516924591),(743,8338468814848948355118),(744,9335178538109382574258),(745,963850593868234838),(746,819733752497750062),(747,9297816617319285096494),(748,1121499123834757255),(749,576496490458341424),(750,16912957563),(751,414381198463688733),(752,1134987379708313724),(753,80273610948672),(754,118211460325578),(755,1139536064882999490),(756,1139547611231822045),(757,563014832191529019),(758,1121529914052763829),(759,16778911919),(760,8338892204899156025519),(761,132505044336838),(762,76473339767746606082416844),(763,4722915988552020377655),(764,576527830432464958),(765,918844286824349742),(766,139105000005852),(767,1135043459901522039),(768,1007640),(769,117659958960192),(770,589315982549737110060456427662),(772,100617260753046),(773,1071970522580246698),(774,563016481593065532),(775,139105000005820),(776,1117010367815278650),(777,1139547611231617208),(778,136904365695145),(780,137455262802098),(781,75566829811910882765136006),(782,80273946034240),(784,7932924192900087103622),(785,102814740168794),(786,96217603424395),(787,102816082477195),(789,516151),(791,113811198787734),(792,136355683164224),(793,136351656632384),(794,133055269232704),(795,119309226336310),(796,1139547611231699122),(797,1135020361030049853),(798,968388282986913931),(799,7342335629320457478166),(800,1139543211708653646),(801,1139547611231748312),(804,9335137999663073435824),(805,127556637876399),(806,100617059385486),(808,936862534228893835),(809,138542827675707),(810,1089973372055986237),(813,8781492448434473582734),(814,132505715466441),(815,138545579171901),(816,113257147269167),(817,113261375512640),(818,15973507238),(820,76473745663674068514472104),(821,1071959527463968907),(824,16711983288),(826,16107552879),(827,563016481593032760),(828,133056880492710),(829,13960339591),(830,562985691710423069),(834,101716705263788),(838,138554371571884),(839,594267438040160716415503294478),(840,1126002723596443802),(842,136346555850807),(843,563008231900143663),(844,563012083009683516),(845,8781587041617827709063),(846,8781487944834846146698),(847,589312355476981717459817447484),(850,576522879072960559),(851,133054799995015),(852,13825335360),(853,1022375945392742442),(856,13825335386),(857,1117027414004408500),(858,5571448169104933314598),(859,1139548160517701813),(860,1071960626908471438),(861,1071952929991499918),(863,16711983286),(864,132506990543049),(866,576527830432464955),(867,56523739179593322934091839),(869,1094478076094898346),(870,131953072807985),(871,131945757810735),(872,616566986126419270220446810306),(873,62126769504303),(874,13825335320),(875,9224435007325731782720),(876,8412683685344585105555),(877,118211594543254),(878,5071204103247183447985966744797240),(879,563016481593212990),(880,68723772203067),(881,9335178504019824165018),(883,118761685926095),(884,1026940026482163906),(885,118211393175694),(886,2048207),(887,7158178969948368552070),(889,114363102478511),(890,1121528812863414441),(892,8412683686993852907670),(894,131953543487656),(895,1085492868750647490),(896,9298280542513307254996),(898,16107815023),(899,1094477526070509718),(900,9224466514930870706315),(901,1094477526070542490),(902,4722915982503162921015),(903,8744238626131537256495),(904,55314813283405400298209340),(905,6973445756352803037209),(906,4722911481653858361406),(907,65289927052778483911098447),(908,133053390708871),(909,4722884457307113709630),(910,9335174025712655638722),(913,576496490391142429),(914,553978492321456153),(915,14497276039),(916,136905573990569),(917,16107135088),(918,1094498968359362743),(919,576525630872313915),(921,136903627784342),(922,544971293200973880),(924,136905372598445),(926,113811198656647),(927,16309403835),(928,1139544862452711644),(929,1071971074416271499),(930,133055336538247),(932,1099011914909311159),(934,127558517186767),(935,132506319249577),(936,1089970077414260850),(937,113809789468811),(938,131955691249870),(940,8929296112644034846889),(941,118761685926023),(942,4722911482202070376473),(943,109413756493959),(945,136903963369680),(946,12483674158),(947,15906570445),(948,76473487341699196295766210),(949,824256049930616982),(950,116010826260627),(952,1071980968544755881),(956,136905574195416),(957,1139547611231781084),(958,6604483882421530288210),(959,414381198463688730),(960,4612194984014454980656),(961,133603012305043),(962,8781695138456325701800),(963,1139544312495382732),(964,139104530301141),(965,76473561196237732686921922),(968,9335178535360469369037),(969,576525630670594095),(970,576496490122706969),(972,4722884455656503885871),(973,138554706501746),(974,16980533486),(975,9298280541963283046608),(978,896275155826376783),(981,7932973744041195815046),(983,9224214307853307166858),(985,68723839295536),(988,563016478237351991),(990,4722897966455654572094),(991,4058765631409378418702),(992,2048241),(995,1071971074416672966),(996,8929061901822569136274),(997,9224471048769685340372),(998,977399330868134008),(999,563012080190840849),(1000,1094478076094660755),(1001,9335178535360200933549),(1002,810743601982406702),(1006,9335178535360402260172),(1007,5276264236777292029994),(1008,124806851911818),(1009,132506386596049),(1010,596759038729620380975490383928),(1012,1089989871509602502),(1015,16913408201),(1018,4612231017210325770269),(1019,1139547611097399509),(1020,824254399454986286),(1021,133055404237001),(1022,1026938926433222798),(1023,9187505488733838868674),(1025,71938244396500788295458962),(1028,896281202939060246),(1029,58639654336163371742117948),(1030,4722915986902954262575),(1031,16980238523),(1032,1121527164267323593),(1034,481935193277063238),(1035,8928800659505587011646),(1036,1121515066753458342),(1037,1085498367919333552),(1038,134706416476306),(1039,873798944500670602),(1041,833236304170303548),(1043,118761685434503),(1044,4722915986900672561199),(1045,75566792792319196128297106),(1047,76473745672681269380055234),(1048,1094477526137757862),(1049,76471531802160004332847150),(1050,118761685704839),(1052,76171514204269013838307544),(1053,76171514204273961640632536),(1054,9298280542513911234761),(1055,9335178535360469106861),(1056,1139547610493149365),(1057,614091403999172342835942637630),(1058,1076430687873974334),(1059,842273746773524627),(1061,1135041812513849533),(1062,1121523865061089449),(1065,1089941486487584830),(1066,8966135536155247419546),(1067,4722915986902954631230),(1068,1071971074416402571),(1069,819750800968704143),(1070,1094493471136735379),(1071,9298244511517264969931),(1073,851282596369686674),(1074,1094477525197996179),(1075,8781523974182225010827),(1076,133055471313042),(1077,118761685901459),(1078,14765719633),(1079,1117024664621359281),(1080,100067437764751),(1081,136905573720233),(1084,116009685147786),(1086,1071980967940710535),(1087,12214820918),(1088,113261912383542),(1089,136351656190009),(1090,1135007166018068534),(1091,71939498950755776856178823),(1093,16309428411),(1094,74960116241692341310070841),(1095,9224214310601817776275),(1096,1071984269831037097),(1097,16980533489),(1098,1085485721656615088),(1099,114363102445743),(1101,16778707007),(1102,124258102927526),(1103,119311374639250),(1104,1139540462862303419),(1105,131953610055734),(1107,1117012018962473160),(1109,842273196279382070),(1112,96768768688297),(1113,1126003273486385299),(1114,68725718605888),(1116,481935743771074586),(1118,1103514961828012178),(1119,7969961822627082592394),(1120,136905372590253),(1121,4722659250934311739417),(1124,75564763632450092297044119),(1125,136353804115984),(1127,873796744135131270),(1131,8781487944834846253198),(1134,508942495712141337),(1135,101167352111254),(1136,6161743979463571816470),(1137,71938244391981243870298246),(1138,13893132463),(1139,98967590600794),(1141,8781668101465398689926),(1142,118207634554904),(1143,124259244040358),(1144,8338896709048270700678),(1145,9261233907786281304210),(1148,15369691343),(1154,972895729025728659),(1155,100615448510550),(1156,117659959222411),(1157,824243403734728790),(1158,873799495061749898),(1163,37783433413509929845137437),(1170,1139544311757291734),(1171,56826413423925238221193362),(1173,101167352135855),(1174,4612194984015260295197),(1175,98967590600768),(1176,6899893027719043416128),(1177,96217066496064),(1179,9298244511517264707756),(1181,58829174300736),(1182,8781668110263102259334),(1183,102814740168768),(1185,131955691233486),(1187,833266548525621398),(1190,7158160958847051710598),(1192,121510397894802),(1199,9187496480434535473299),(1201,1139547611231781052),(1202,118209782366383),(1204,6752183951195412414550),(1205,72846562326920965626806448),(1206,121510464979151),(1207,9335178533709792370861),(1208,56826413423925238221193367),(1209,842273747377504403),(1210,16711983319),(1211,614073270333270578028574375990),(1212,932353986262057098),(1213,9335151511560124850348),(1216,819754099772031039),(1217,810743601982406719),(1219,12214329372),(1220,12214550591),(1221,138550679928895),(1225,1130531062839468198),(1226,1071953480082710663),(1229,1071958978312134825),(1230,76473782525637019884339388),(1231,136905372827824),(1232,38690090857708407696777278),(1233,132506990543024),(1234,8892357585203820658882),(1235,1117024664621359272),(1236,131957033476281),(1239,1116992769119412278),(1240,1117024664621293736),(1241,8929174493463661822102),(1242,1071953480082833547),(1244,1071984816164249742),(1245,968376736503939206),(1248,619028659481759488027248484486),(1252,4501419935184466886730),(1253,4058765635258407272490),(1254,932341339932147846),(1255,16779190447),(1256,38690090857706758429335614),(1258,481939042305957930),(1259,113812742463626),(1261,4612235521359776063517),(1262,8781717634463827353766),(1263,75869024490434826560004271),(1264,517962341498273856),(1265,76473782579687914745594029),(1266,103916131229846),(1267,132507124932784),(1268,101167352119471),(1269,136903225057464),(1272,133602945056915),(1273,8965941874773059559488),(1275,100617260753043),(1278,136905574195384),(1279,968376736504209471),(1285,124806650757288),(1286,8412557571359201657000),(1287,1026919682631073959),(1289,1135041812513841332),(1290,136347831435357),(1292,4612194984015260254237),(1293,4612194984015327404061),(1294,1094477526137757831),(1295,68915671629080378624761991),(1296,1139544861982556347),(1297,4612194984014454988817),(1299,4612231017210057261081),(1300,968376736571383955),(1301,8412557571909225906326),(1302,118209849516207),(1304,16309149883),(1305,4612235521359775768600),(1306,98967590600728),(1307,1099011912291958931),(1308,98967590600810),(1309,1026919682631098536),(1311,549472143847800858),(1314,8892375602898583011496),(1315,9187564040474582171816),(1316,9187564040474582122543),(1318,12483256435),(1319,837769589873303595),(1320,132506722255014),(1321,1139544311555645621),(1324,16711983320),(1325,16106528815),(1326,13825335343),(1328,1099011913835569335),(1330,131403183644810),(1333,6863017558368784269427),(1334,1071980970021085319),(1335,74962256325243357290086542),(1336,8781582520977380950155),(1337,8781668110263102259343),(1339,97315168198715),(1340,576496490391207965),(1341,68723839295544),(1342,76171514199768713013887147),(1347,133056477839526),(1349,1139547611231649980),(1351,508942496181977136),(1352,8412706208291061620930),(1356,101713214709819),(1358,133054732320879),(1359,2064507),(1360,1085498367650947248),(1362,136355683942519),(1363,103916131229862),(1364,1022417731935420554),(1365,9150548929847785488503),(1366,9298285015872874889370),(1370,136905372442797),(1371,932341341542989959),(1372,131948845293658),(1374,1121524412534620214),(1377,136905372663992),(1378,11677458456),(1380,76472970648196653763477643),(1381,71939646574234220350521511),(1382,8781483445633735123082),(1386,783706608773414975),(1389,133055269232668),(1391,138554706968699),(1392,76472970801336635897733314),(1393,8892402629997260775591),(1394,136351656632348),(1397,15973810371),(1400,1117025762320244814),(1402,138554572234864),(1404,9150512902143969075257),(1405,576496490458251311),(1408,9298244511517264814256),(1410,1007680),(1414,1026919682966642856),(1416,1116994970222714923),(1417,136351656632410),(1418,16644006008),(1420,102266796204086),(1421,1080966172666880043),(1422,1135043457754038391),(1423,1117010369157455950),(1424,12483256344),(1425,1117024661198004336),(1426,16980517051),(1427,136353804116058),(1428,136353804115996),(1429,1117024663345487984),(1435,136347428741136),(1436,9150675063626324959439),(1439,1117024656970113136),(1441,118761685901462),(1442,8412692696942423695502),(1444,119310837670039),(1445,1071980968410489001),(1447,1026938926433222795),(1451,125908444364911),(1453,102262970753082),(1454,117655865213017),(1455,7158178974346951868550),(1456,9150666048727602815144),(1460,102816619479187),(1462,9335178534808968667314),(1463,102814740168732),(1464,837749804301860987),(1465,932356186829086862),(1467,968376736504135827),(1468,968374536943911051),(1469,1116995522328051832),(1471,3947959048583220944913),(1477,14497276099),(1479,851250702679670831),(1480,7969961827574884679814),(1481,4612231017210124443673)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577738 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xae01581bd153d 0x107c05a88231061 0x38c51c81b3085a 0xae015852107d6) (w 0xbae216841f1045 0x5c444780850985 0x1c2c29082eb143a 0x6cc1f583e10056)) (q (w 0xbae40f87068057 0xf843848533103d 0x1332303c3eb0d96 0x181c3838083017a) (w 0x1b2c1f08709043a 0x1022015c3eb0056 0xc2c06e421d8e12 0x1cb404c80b9111e))) (q (q (w 0xc2e1f583e110f2 0x67417a8ac9153d 0xc2c1f083eb043a 0xbec51d430b816a) (w 0x2d4185839110aa 0x874071819d1062 0xf841f58a1d02e2 0xc2c311870a8617)) (q (w 0xac1f883eb143a 0x107c0ea851c8617 0x5dc01583f1085a 0xfac039821d0366) (w 0x632015c30b07c2 0x20c5548a530c72 0x124c0618a9f010a 0xfac185802b0e0e)))) (q (q (q (w 0x90421b402b8b5a 0xb061e082c0843b 0x1c22185c2bf0f99 0xe841b3439187f6) (w 0x10de1b0860a86cf 0x1e1a00ac26f0029 0x20cc3b2426f83ea 0x182e1fb8b6c8c0f)) (q (w 0x219a30bc4490d49 0xd64550461f801a 0x171621c85c48c53 0x1022123c34d048d) (w 0xd7c44844098722 0x19165c588be8c5b 0x186a323c2f51249 0xb242df461b8002))) (q (q (w 0xb1e1fc82c68b7f 0x3da0aac43902a9 0x279c20740f78392 0x193e52c8838881f) (w 0x1012307c60f1339 0x41406d440587f6 0x195e1df80ec81b7 0x9d20afcaeb02bd)) (q (w 0xd5c1b740ab8156 0xdbe1df82a484eb 0x202a16fc3fb05bd 0x7242d244498892) (w 0xa761b0829c8393 0x1c420c8c1050321 0xa40eb45a5820a 0xc4c5a4884c83af))))) (q (q (q (q (w 0xc3c1ae818302e6 0x186a189c323016a 0x10e4163461b87f6 0x3de1a780f6858f) (w 0x10aa32cc3b90799 0x10e4368442b86ae 0x19b6532843c8ccf 0x21fc30088c31609)) (q (w 0x107c1f081ad0366 0x19b2337c02b085a 0x19ce1f0808501a6 0x2c1233fc3f10985) (w 0x1a0e0d586818e26 0x19bc300887f0ce6 0xac216841f07c2 0xa8c13d86dc8cdf))) (q (q (w 0x258c58a82bd02fa 0xf840ce80dd01ca 0x19bc1f58429083e 0x1804015887f00d6) (w 0xf843418a9f010a 0xac43f842d083e 0x1a040d6419d8c02 0xf84300887f033a)) (q (w 0x676015842d083e 0x9ee041867f0c45 0x14ca0cec19d0b59 0x282a151c52f07e2) (w 0x258a0dec1bf037a 0x6f40fd84190476 0x8ee1d083230642 0xc8e015817b10fd)))) (q (q (q (w 0x1cac21683e10451 0x8a61f585ad1116 0x190a191cb050646 0x18e40f2823b058a) (w 0x182c19185ad162a 0x6740e58619153e 0x6761f583e10056 0xbe42b580870e81)) (q (w 0x4e42d6432385f6 0xfc235402b8056 0x1e4038809a8c33 0x1e61b08a7080e3) (w 0x8f2337c0b91139 0xc3a05fc0bf0182 0x22c211ec31f15c6 0x1052316c62d0192))) (q (q (w 0x3043b546738fa6 0x80610084e68cff 0x3be54580ef0ef5 0x2b92340c9d50a19) (w 0x6ec28a467d8cfa 0x1042329c6530932 0x1e4437444118246 0x117a341c5fd134a)) (q (w 0x2c143b381b3058a 0x107c3ee84150832 0x1f5220aca9f085a 0x147c0be83610da6) (w 0x18043e380a3014e 0xaa417386e90616 0xb74395887f03c6 0xfec2f742a9953e)))))) (q (q (q (q (q (w 0x107e05688ee85cf 0x13240bb83dd1629 0x6740968b050da6 0xe141c682a9083e) (w 0x16b40ce8135010e 0x4d6395802b10fe 0xa7c0ca8ae10561 0xe1434184148553)) (q (w 0x2a7c09c82a307c2 0xe161f585ad033a 0x18040be82291609 0xfac0ce813910fe) (w 0x5f61628b150b5a 0x8a62ad83f10acd 0x112c3e383590269 0xb9c25b82a903fe))) (q (q (w 0x21c16e82db0bce 0xfac2d682a3085a 0x4d6114817d153e 0x2c1458a81b30b61) (w 0x21fc1f0877b0836 0x16b40ce81350272 0x9ba0ffca9f07d6 0xac410881fb0f82)) (q (w 0xa041c242a985de 0xbbc0ff82390552 0xa8c1f0817d026a 0x4d611483eb153e) (w 0x5f61ac827310b1 0x1d3428d85b702c5 0x45405683030612 0xe41b0804d16e6)))) (q (q (q (w 0x149427483c1025e 0x58e1a986c4825f 0x7fe27383ef09f1 0x8a62ad83f50a15) (w 0x972154c11b0895 0xfac26f425d82ee 0xc260e887e485cf 0xe1618d80c90255)) (q (w 0x1540f383c106f1 0xfc62d782e90632 0x17341e98a2d0be1 0x228404f812707e2) (w 0x7d41d982f307c2 0x1c1405283f7083a 0x3ac20d82ef04d6 0x20bc4d843f181ce))) (q (q (w 0x866053809f0432 0x2dc206812f09fd 0x152097c0290482 0x16fc13f840d87c2) (w 0xfdc20e83f10432 0xbbc4a18241016e 0x105607380eb0836 0x107e287834b0a19)) (q (w 0x19d42cc824b025d 0x7c44a185bf082a 0x228407080a7022e 0x8641fb82f30876) (w 0x107420d82ef07e2 0xb82097c0e701d6 0x29409783b3030a 0x8641fb80a7013e))))) (q (q (q (q (w 0x107420d82ef07e2 0x49a097c0e701d6 0xfc410c812f0b9a 0xbbc1fb82f3083a) (w 0x49e07380eb0836 0x14c3c280770389 0x48413b82730b7e 0x29409389a506e2)) (q (w 0x10ec20e80a7013e 0x106c17783f705e6 0x21c2093c0e701d6 0x199413c816b034e) (w 0x50c575837107a6 0x7b400881eb0766 0xfdc177812703d2 0x107420d88a10876))) (q (q (w 0x49e07380eb014a 0x10f41ae85950a55 0x14cc29782d70816 0x1404014872e825f) (w 0x4bc07380eb1442 0xfac0ca842304fa 0x39c4b185370a5e 0x29c0fd85330696)) (q (w 0xb740758155034a 0x4be190812705b6 0x20428683f9035d 0x8942b9414380fa) (w 0x149401480f8830b 0x814019809a81f3 0x1440d58165150e 0x29c04f80f909f2)))) (q (q (q (w 0x3ac4b1853701c2 0x204169405181ce 0x614028851101f3 0x15e41ef8547069a) (w 0x179c1d58155002a 0x29c29b85610956 0x4bc09383eb05ae 0x39c07589630846)) (q (w 0xfac422843c802b 0x108c09383d90816 0x41407380eb12c6 0x1362028c12f0052) (w 0x10f4232858706be 0x49c1ec840b0a3a 0x4bc1ef81770052 0xb3c1128142830b))) (q (q (w 0xd242fc80b705a2 0x61413e8029087a 0x102c1f582d701c2 0x258c211812707b2) (w 0x50e09780e701d6 0x128c0d5827d0ef9 0xfac07081430932 0x4bc1ec840b0736)) (q (w 0x3ac4b18423024e 0x5600a805101ce 0x146c028c02903b1 0x2dc45c85508287) (w 0xf7c03e81770286 0x540c9854d035e 0x102c16b80e1022e 0x49c073812f07b2))))))) (q (q (q (q (q (q (w 0x1fa410185e6802b 0x258c00a829f032a 0xb6c07380eb014e 0x2e2c3b44015824e) (w 0x25b2075c127014e 0x2e2c0758087096e 0x3ae09382db014e 0x49e252849d0bcd)) (q (w 0x15aa097c2250efd 0xcfc36041438c8e 0x6961d08728830b 0x14620d3c7250c01) (w 0x17e20f6c49f036a 0xecc3ee42198cc6 0x151a0f7c1ef03e2 0xfac29e853f06fe))) (q (q (w 0x20c4066831483e3 0x9b40f8424b816a 0x59401141f18dda 0x27ac108821b0136) (w 0xbbc045827903d2 0x8b4104852e8047 0xcc0f882410046 0x29c04f881d0e66)) (q (w 0xfac339839b0382 0x6bc09688b3067e 0x106c07281ab0262 0x17ea011c3f9037e) (w 0x17bc4a1408b8a9e 0x2a941f580290116 0x106c19f81ef0382 0x1acc17783b3037e)))) (q (q (q (w 0x2941fc86730046 0x22c04481c48117 0x6bc33980a50046 0x6fc1fc841b01ca) (w 0x8c37687048047 0x6fc1fc841b067e 0x22637487fa8047 0x179c04486570a79)) (q (w 0x2dc29f85470a56 0x1372045c1c1014e 0x9f432b84ef0b2a 0x10f41af83eb05ae) (w 0x203c382808b07f2 0x154a098c0230052 0x5dc098851b064a 0xecc116832107be))) (q (q (w 0xd7c16d81c1014a 0x29c2f383f9087a 0x119c12c41318046 0x243404b8165040a) (w 0x17240d588b30066 0x6fc04f80a50262 0x8c05385e707f2 0x4c40f385a28263)) (q (w 0xfe421e835f07d6 0x1362098c80f0e0a 0xfac098854d0b42 0x1c141fc843d06be) (w 0x2b542094131901e 0x4429785330a5a 0xd7c0988007001a 0x1c1404583f9087a))))) (q (q (q (q (w 0x22e0148023101e 0x179a098c29f020d 0x29c04581310112 0x8e59280230382) (w 0x13344b182591439 0x1b2c1c884cf01ca 0x8e0df80230e7e 0x1794130802f1721)) (q (w 0x10ec33c402f8b36 0x22e1bd883c8113 0x3964cf823908d9 0x69452c814b0cd1) (w 0x1822098ca8b0c26 0x1d4a09dc13b00ae 0xa410c41a58e86 0xbcc47841ab8072))) (q (q (w 0x13a41e083ed0356 0x6ae048837b0e8a 0xa40e0c6a90bf1 0x6ac3178039038b) (w 0x6ae27483c107da 0x3f20f4c95f04b1 0x424225852106a6 0xb404a8b77015a)) (q (w 0xf428b8039019e 0x2441bd81ab0e8a 0x240f4804e81fb 0x6a40a5892f0172) (w 0xbcc51481370186 0x16f400c80770926 0xb144d085268357 0x147411288b505fa)))) (q (q (q (w 0x148429280390052 0x14a20f4c35507d6 0x112c0f480b51592 0x6ac2f189330c3a) (w 0x124c28f80390032 0x149a00cc5bd00ee 0x14a4019818313a2 0x14743a281e90bc6)) (q (w 0x149403b851f0052 0xe4499844b0a42 0x6442381730c3a 0x6603b84930b7a) (w 0x149400c80fd0a39 0x4c200cc0770926 0x9cc52d40fd81de 0x1a9c12084d48263))) (q (q (w 0xae01583ea8357 0x5cc0ba80cd1419 0x12422b41e985ee 0x7be105835d0002) (w 0x124a0f8c0170d35 0x1cb4144805f00b6 0x2e3c0d742058272 0x28605086fc835f)) (q (w 0x82618780cd0651 0x15d2105c34b094d 0x26c2097c513025e 0x23c431e89b9075a) (w 0x84603a835d0e9a 0x2c7429381d10cf9 0x79c21883570f3a 0x8661de81570782)))))) (q (q (q (q (q (w 0xfdc10f88dd0895 0x123c572892d163a 0xf040f384310a4e 0x15ec2ba81571626) (w 0x1d8a10cc3bd0432 0x47c290421b84ca 0x86c122423988d2 0x9040438219085e)) (q (w 0x79c0ab83c30396 0xb1410c421b8782 0x9160ab83c30396 0x2b0c063831b05d1) (w 0x9141d18a5912d6 0x55c10c84390636 0x9b61ab83c103ce 0x9de5078a0b0981))) (q (q (w 0x1d34477837105fd 0x221a13cc357040e 0x23bc478885b003a 0x5b60b681fa8513) (w 0xe52168c96d010d 0x1b6a169c3dd0b8e 0x10c04c828500de 0xb6e17a8b450092)) (q (w 0x7642be811f08e1 0xb86218842114f6 0x5b610388f902d9 0x12fc01e82250435) (w 0xa040b6421b91c6 0xc0c08a42ff8dce 0xe9405582e901aa 0xd7c15a82b105a6)))) (q (q (q (w 0xb4e0208a590c2a 0xc86232844308a5 0x47c11c847108c2 0x10417f838b151e) (w 0xd7c408826d0862 0xe0c1ee8177032a 0x72c10f83c103ce 0x91410c81570786)) (q (w 0x130c10d84ba8473 0xd7c11c8b910437 0x9140ca872704e2 0xf0c0e583c103ce) (w 0xb84291423982ae 0xe0c1ee81770472 0x91410c821f04da 0x86a11cc3c103ce))) (q (q (w 0xd7c11c86e705a6 0x9140ca872704e2 0xf040f3818f0432 0x86e0ab83c30396) (w 0xe1c1c082b30561 0xd7c3ce821b043e 0xf040f382450432 0x86e0ab83c30396)) (q (w 0x7c3e481a302e9 0xbcc044893d0006 0x220c33b40898876 0xc6c27d89af0473) (w 0xc6405b824106f2 0x138a159c039038e 0xb3a169c4771726 0x137424a822505b2))))) (q (q (q (q (w 0x196c38c42e187ce 0x19bc49e801b003e 0xacc17fc35f0172 0xdec13e82f305c2) (w 0x13bc14f80b70482 0x13e419a858c8567 0xc9601c81c70b5e 0x193406780d90d01)) (q (w 0x41403980990082 0xbcc4f882f1016e 0xe2421e43798172 0xbcc1bc860906ff) (w 0x2ab21bcc32506be 0x1fe42048085154e 0x4e4277870700e6 0x272a1c1c5a907f6))) (q (q (w 0x10d4042870b019e 0xb7a1cac0b7044a 0x2f41ca84b10106 0x16a427084dd0706) (w 0xffc0f282f106f2 0x81216fc32509de 0x138409c83fb0752 0x28b21bcc4ef0b52)) (q (w 0x5145864383804e 0x7c3b881130c12 0x24f43af82210036 0x19bc2e682f70706) (w 0xb7c1bc835f0172 0xb7e05b8241064a 0x2dc120838305fd 0x9f417080b6864b)))) (q (q (q (w 0xdec19284ef09ae 0xb1416942e185be 0xf9c11282fd0576 0x125416c8039016e) (w 0xb8403b84dd09de 0xb7c1bd84ef064a 0xb4e16f837b05e6 0x9040e582b300a5)) (q (w 0xb7c1bd82f306be 0xb6450d84f70fde 0xffc2c684f5130e 0xe40e382d3016e) (w 0xb1411c84fa80a7 0xf9c02982fd0576 0x8944c382d905be 0xb4c01c81c709ea))) (q (q (w 0x1eac49e4053816e 0xc5c08a801f01b2 0x2d24174423986be 0xb1415842b3861a) (w 0x25dc1da82b30606 0xd7c213802700de 0x2c44c381bb05b2 0xbcc029808d0472)) (q (w 0x71c27582df06f6 0x2dc12085af0072 0x72a029c2d30b1a 0x13d41128053030e) (w 0xb7c169898705b2 0xe40e380b707ce 0x61e179832480a7 0x8e604c80470d39)))))))) (q (q (q (q (q (q (q (w 0x25e2159c0730121 0xb4e47782070212 0x187c1ea82110ea5 0x13421b829d0602) (w 0x10020e6c1cd06b6 0x14c2fc421183ce 0x2ec0238114853b 0xb8604184b885bf)) (q (w 0xc0602380410971 0x71c270818709f1 0x205c192c52509de 0x15ca1c1c3eb06f3) (w 0xc940f385f906a6 0xe8e3cd8378872b 0xa427083eb0729 0x8461928210872b))) (q (q (w 0x7c418883710af1 0x15cc1798a9d0696 0xe544ca801d003e 0x15e413c8908803b) (w 0xd2c03c80450c9a 0x3642b982f3153a 0xa41bc41f1872a 0xe8a0f8c3eb03e2)) (q (w 0xc0c42f427987f2 0x1344eb86f3022a 0x2a741a5857904e6 0x6c421d83f904f2) (w 0x233c2b983eb072a 0x7c425c80570a6e 0x1a34453844e84f3 0x4042608377068e)))) (q (q (q (w 0xc463f782730212 0x8cc18d82cd1521 0x97c115885f03ea 0x15e413987ef0622) (w 0x15ac54e834b05a6 0x7c42b982f30a6e 0x10ec1ca827901a6 0xfe43cd85f907f2)) (q (w 0x7c60f383eb064a 0x15e2119c0290705 0x7c4119834b139e 0x720f8c573072a) (w 0xfac02a81f10692 0x1a7a00ec32503ce 0x6e41928a3f019e 0x15820f8c39506c2))) (q (q (w 0x2b7c3cd81f10102 0x1342c085110956 0x8420f8c525072a 0x2b7c0f882118f36) (w 0x28fc32a852483e3 0x31411f4233831e 0xfac1194279813e 0x15fc22285928467)) (q (w 0xc4618d8a7c85a7 0x11b418d82530619 0xde60bf848c868f 0xde42bf82c51585) (w 0xa429281d902ee 0x76608b8555064a 0x15e42a3834d0705 0xc521bcc1d90f36))))) (q (q (q (q (w 0x2d0c08182c510de 0x741bc82070ffa 0xe541af856b03e2 0xe120f8c1d90aaa) (w 0x1d3459c82c5002a 0xb14169401585e6 0x2843a842d383ce 0x33c31682d301d6)) (q (w 0x158425580810466 0xbcc2b985110696 0x7642bc81f10b3a 0x2052075c555072a) (w 0xb1442141d990da 0x7f410185e703b2 0x15ac3a6830d0a8e 0xd7c19281e70a6e))) (q (q (w 0x15542b082f307d6 0xe542b985790696 0x80e16289a683e3 0x7f415887550fd1) (w 0x15842b9854703b2 0x15ac29b87fb0bce 0x3ac2ce82790406 0x15540f8839506be)) (q (w 0x2e442e5807883b3 0x9e410181d9040e 0x15542ce853703e2 0xe541af82f310fa) (w 0x204255407981d6 0x4420ecc0cf0466 0xac402d81d90602 0x1674288835f056e)))) (q (q (q (w 0x3ac1ca85550ac2 0xbbc2a382650f4a 0x9d42b08573089e 0x1e42b5853701d6) (w 0x1ba417686488223 0x14dc2b580790222 0x3ac2aa839506be 0x8d42f2840080f3)) (q (w 0x15ac37482ed06ee 0xd7c19281e70a6e 0xf8403c879b01d6 0x4461ca8555043e) (w 0x87c1f080790421 0x446088844f072a 0xa4415a801d07f9 0x8dc20787fb03f6))) (q (q (w 0x14dc2b5821f0222 0x3ac2aa839506be 0xd2c2b940eb80f2 0xe0a075c0eb0af2) (w 0x1e607580790f36 0xc6c236862902bd 0x189c170809081d7 0x144200ec395003a)) (q (w 0xc94084801d07ae 0x4461ca80bb0052 0x79c08884370801 0xa41f58395064a) (w 0x44c02684008223 0xd7c19281e70222 0x44601483eb072a 0x13e405c85ab05fd)))))) (q (q (q (q (q (w 0xa7c1ca835f0222 0x1e629282f300f2 0x19ec00e87230a21 0x2a742bc804d04e6) (w 0x45c2b983950696 0x12ac292802900f2 0xfac19281e70bf2 0x24fc00c401d8052)) (q (w 0x1e602685188033 0x82433782531345 0x7044f4835f0172 0xbcc1f580390052) (w 0x24ec124411189a2 0x19bc0fe85210a32 0x215c2e7415f89a2 0xa40ab8111078a))) (q (q (w 0xbcc1f585210072 0x18d4477815e8223 0x4044ee8111085e 0xd7c17980b9007a) (w 0x2d2440c410189a2 0x146a088c66f0172 0xd2c08888ef0e36 0xa40ab83c50b9e)) (q (w 0xbcc00e85210072 0x702088c4d10172 0x18c40afc3710de6 0xd43e481110652) (w 0x44c34e8b0d0012 0xe401487590202 0xfac1af80b90a3e 0x40626882f30b9a)))) (q (q (q (w 0x7a44e08b4b1329 0x68c0cb81a1141a 0x147c28b810101a6 0xbcc2e6835f0172) (w 0xaf44f0410189a2 0x60428d852708fa 0x145c06c8931089a 0x37e12c80de8223)) (q (w 0x37c4da803502bd 0xe401482090c62 0x1dc408885cd07d6 0x7f4080892b06be) (w 0x2e400e82f30cde 0x26d456640df89a2 0x147c0c08b0d125e 0x24ac3b886090172))) (q (q (w 0x13441af82f30202 0x134404780df81be 0xca4090892f129a 0xd7c05c810f0a2e) (w 0x37c17982210c5a 0x91c22e410189a2 0x1b42f180450a32 0x55c08083c50b9e)) (q (w 0xbcc110866f03fa 0x134406f864d007a 0x117412380788203 0x18240a284110a46) (w 0x43c01e810111be 0x19bc0fe80df0c9a 0xd7c05c851f05e6 0x2e44f9807989a2))))) (q (q (q (q (w 0x4cc20840df89a2 0x91a080c92b13d2 0x17bc28c411183fa 0x192c49583890222) (w 0x4ac5a580c9018e 0x38422e80790a46 0x2e406f81130c9a 0xcda088c4d106be)) (q (w 0x16f449e82f11276 0xc40be86a90a32 0x67406785210002 0x444091892f0266) (w 0x37c089864d01c2 0x134403c835f0172 0x24bc0998609103e 0x44c07081110246))) (q (q (w 0x2e428b80df0c9a 0xc603c84d106be 0xf428b82eb0d39 0x40442b852281bf) (w 0x148428f80390052 0x702088c4d100f2 0x444063812b02fa 0x44c07080390052)) (q (w 0x1e406f80d907e6 0xf432680b906be 0x146c1dd84d10062 0x24bc2f6812a81bf) (w 0x31c1bf892a8223 0x37c29381111696 0x44c32680e100f2 0xd7c05c8031007a)))) (q (q (q (w 0x1dc33f40df89a2 0xd7c05c803d0226 0x24bc09989648223 0x44c07080df0222) (w 0x2e4018803d0c9a 0xc603c84d106be 0x126a01ec3530aad 0x40c22540798102)) (q (w 0xbcc24488ef06a6 0x37e1a4847f02da 0x152070c6df0921 0xbcc59c889501be) (w 0x123c161837b0772 0x12dc09a80b7058a 0x121c23f8481057e 0x40e09a810c81bf))) (q (q (w 0x1204131867b08e9 0x10fc3ce8490821b 0x11f2088c35d091e 0x40c1a5848b0612) (w 0x43423c83bd0222 0x89c11a80df003a 0x1ba4244835d0bca 0x12dc05b82c5091e)) (q (w 0xafc243847f0902 0x1244029848481bf 0x40e082847b07f2 0x436081821f1589) (w 0x1144088c2690385 0x72099c351044a 0x4cc242415f85ce 0xd5c24584770912))))))) (q (q (q (q (q (q (w 0x4ce06f821f087a 0xfec1fc80e10039 0xd44162848f0266 0x38608680df0912) (w 0xb1424783f702bd 0x122406f810d06a2 0x1c8c239410d8052 0x11ec10f84770236)) (q (w 0x43423e802901c2 0x163c18f8a348267 0xcf420d86b706e6 0x4cc24583570dfe) (w 0x1ba416185e7021a 0x43615f848708fe 0x11cc07cc2d901f1 0x8940708b2108f6))) (q (q (w 0x124424480df090a 0x71c23e40df821a 0xbe103802e81c3 0x11f2086c35704e6) (w 0x7441d848f0fea 0xbbc239848505a2 0x4ce06f8491090e 0xb641ce83e31465)) (q (w 0x11cc248848f003a 0x7f440a848882db 0x12040b684250562 0x99423f80df021a) (w 0x12120b6c4850266 0x7f42408489102a 0x1bfc0b682810562 0x121c086813304ca)))) (q (q (q (w 0x224c099c0df08fe 0xa44e8801c82db 0x26943fb8489091e 0x121c09987fb0bce) (w 0x37c086848102da 0x10f2086c48508fe 0x40e1ab810d0206 0x11ec23c89ff1589)) (q (w 0x11d2070c10501c2 0x1dc3138973106a 0x17e2086c0df08f2 0x122400e834b0782) (w 0x122c10f83e107f6 0x43401480e10206 0x20c3938474821b 0x21ac027413381be))) (q (q (w 0xa7c0a6896902db 0x244001816c82fb 0x37c08688ed0266 0x5b40a6847482db) (w 0x23b406f81330122 0xa41f081ae8267 0xd3c38b416d88fa 0x234021848104d2)) (q (w 0x56407d4197810a 0xd3c014816d0bf2 0x3ee23c847d0236 0x3ec01f86eb0901) (w 0x3ee081848b01c2 0x4d402a8a310581 0x1202070c47901c2 0x3ec11180e10222))))) (q (q (q (q (w 0x386081848b069e 0x9a401f87bf0909 0x12241a786eb0902 0x65c4dd80e1006a) (w 0x4cc000808508a2 0x122c06f810d08ee 0xe3c23940e18206 0xa4081848b08a2)) (q (w 0x3ee070847b08fa 0x40e07e871d0c85 0x25ea017c35d005d 0xfe41a283b10292) (w 0x121415e8562821b 0x7f415282a704fa 0x5261fd801c8267 0x97a0acc88b0039))) (q (q (w 0x14aa0b6c35904e6 0x65e0ef81e10be6 0x183a0cec79d0039 0x2b2c18741a39036) (w 0x7062e8801c835f 0x25e20e1c2bb0549 0xcbc5bd41d9803e 0x2dc1b0869e83c3)) (q (w 0xa429381b30482 0x4dc0d441e7809a 0x11402584c70106 0x4520f4c1e70c9a) (w 0x2dc1b0804d11c2 0x4b40f484fb0482 0x25e2096c1e70352 0x79e0258ab70042)))) (q (q (q (w 0x1a4096c1e10259 0x7a6041804d0122 0x189a0f3c1e7098d 0x7a40f3812d00d2) (w 0x79e10c84fa825b 0x11609680450c9a 0x9fc1978865098d 0x131a0f4c045025a)) (q (w 0x2a9402580b916ee 0x1140f4870b0c9a 0x131a022c1e1025a 0x131a025c13b050e) (w 0x12c5528b77008e 0x12e042864d0172 0x12e025833504fd 0x4541c680170571))) (q (q (w 0x131c05d8589041a 0x16cc1fd88650362 0x5e1af804b04fe 0x2ddc26382f30b11) (w 0x5c38580b9154a 0x5e0f3808f0096 0x17e2025c0470565 0xa414e4017802e)) (q (w 0x14c1f38016811f 0x11418280290ac6 0x11609b89f6802f 0x131c29381c709f6) (w 0x131a05dc0470082 0x1160208047008a 0x13ec10c87bd0ac5 0x152405d8575008a)))))) (q (q (q (q (q (w 0x17d2022c029009a 0xa419640bb85ba 0x4ee0148828825b 0x1c320e3c0530a29) (w 0x18642a241e18052 0x7a601485f683cf 0x720f8c3970039 0xdec17941fb8b76)) (q (w 0x8461c3801c8413 0x72110c3890039 0xa40ed42278702 0x5061bd814083b7) (w 0x72119c37b0515 0xe8400e423787ee 0x92601483ce848f 0x72129c0290791))) (q (q (w 0xdec146425f8502 0xa06142801c84f3 0x100a142c029080d 0xdec1fe42878052) (w 0x4e609c801c8517 0x75209ec13d0039 0xa42ed41d58052 0xa461bd8634851b)) (q (w 0x1c0214ec37b0c61 0x1cb400e42a586f6 0xace39f801c854f 0x72160c7070039) (w 0x9bc00e42c38f12 0xb461e5801c84df 0x72169c0290f79 0xa43ae42dd8f06)))) (q (q (q (w 0xb9e01486c485c3 0x1c52175c78b0039 0xdec10b42ed8052 0xbce3e5801c842f) (w 0x72180c85d0039 0xa43ca43098b2e 0xc7e1bd884a862b 0x193a192c0290e45)) (q (w 0x1f4400e432986f6 0xcbe2e0801c865b 0x74a19ac6390039 0xdec4f141d38052) (w 0xcf650e801c866f 0x721a2c7490039 0xd9400e43599062 0xdde1bd89de86cb))) (q (q (w 0x721bcca610039 0xa4198437f946e 0xe0601487928663 0x1e621c1ca8b0039) (w 0xa42c343858052 0xe261bd8aa4870f 0x2b6a1c6c02915f5 0xdec59c438f86f6)) (q (w 0xe5e1bd8af0872b 0x6421d0c60b0039 0xdec4d941918052 0xe961bd87588747) (w 0x16921d4c61b0039 0xdec13f43ab8052 0x21e043801c84ff 0x721ccc3990039))))) (q (q (q (q (w 0x101400e43918722 0x84e109801c8763 0x3c2138c2710039 0xdec21240f186f6) (w 0xf2601486568767 0x721e5c37b150d 0xdec05743cf8e16 0xee01d801c815f)) (q (w 0x721b3c3670039 0xdec45e43d58bd2 0xf7e1bd8a1287af 0xda21f1c02914f1) (w 0xa407643698052 0xc9e014832681db 0xf9e1bd8029088d 0x721f6c4d50039))) (q (q (w 0xdec1f543f18bda 0xed61bd83b487d7 0x721fbc5c50039 0x133400e423b8476) (w 0xff6249801c87f7 0x20aa1ffc4090039 0xdec434440186f6 0x1016267801c8807)) (q (w 0xdaa0e4c0290391 0x3bc00e436b86f6 0x92e125801c81df 0x72094c37b0251) (w 0xdec0ff44078cd2 0x58e014816283ff 0x856014837b0429 0x72131c2630039)))) (q (q (q (w 0xdec0c342db85b6 0x1026014880c830f 0x7217fc37b05fd 0x81400e40fd81fa) (w 0x2261bd8088840b 0x102e014837b10a5 0x52207c9f10039 0x40400e401586f6)) (q (w 0xdec014815e8203 0xa601483c682bf 0x43200ec1030039 0x169c287410386f6) (w 0x157406880f6821b 0x1ff207bc5070abe 0x84479437b809a 0x1d4001843d0cb6))) (q (q (w 0x2624029898a8043 0x8ce3aa8232878f 0x82208c34900a9 0x152010c35f008e) (w 0x14c27e44138c56 0x52410f441589e2 0x108e1e080548843 0xf042f08351011d)) (q (w 0x22ac10f814907f2 0x12ec13d84c30312 0x20c0428623139a 0xd4402a408f8042) (w 0x273425d862b04f7 0x109601084c30042 0x19a213c60d002d 0xad4031829902a2))))))))) (q (q (q (q (q (q (q (q (w 0xb1439a801680c7 0x1484315848902f2 0xc0c1718426802f 0x39c08780170c8a) (w 0x14840a4843b1472 0x2740cf81b30aee 0xf7200bc3f90aba 0x15d44fe83db0406)) (q (w 0x129c00b814b122e 0x15dc290855d013a 0x66c0318283063e 0x18b41fc808f00de) (w 0x10940cf81490412 0x18437c4017843e 0x21c408485c30352 0x1bc04880111326))) (q (q (w 0xe741294061811e 0x15dc290804502f6 0x1c1403083190636 0xfe42b380170826) (w 0x2440ab821f0292 0x23c212806f0c5e 0x15418d8704802f 0x3c412940678c56)) (q (w 0x11413d851915f2 0x18bc315831900ce 0x1bc1fc81490122 0x2c02033c08f02ae) (w 0x1c14528806110e2 0x23c037862f0122 0x52410483f90876 0x18bc315854100aa)))) (q (q (q (w 0x19c047815700de 0x5c10f862b04f6 0xa040314017884a 0x186037813d065a) (w 0x5e00b83c10841 0xbf2031c1890965 0xb6424b4067858a 0x13d4278822500ce)) (q (w 0x175413f859d09fa 0x19e047809101ea 0x24407a827b0ba9 0x13d41e38067011e) (w 0x23c030821f07f2 0x6cc0ea406780de 0x211c0bb81090352 0x28a400c89ff026e))) (q (q (w 0x18c037809100ce 0x4d40478021002e 0xf1c0eb84e8802f 0xc0c1da82b08043) (w 0xb140b082e902ee 0x22d412d83c1015a 0x8418a851d0a52 0x189c034800901c2)) (q (w 0xfe41e381490d76 0x23c5bc866b022e 0x36410f843b022a 0x712010c0170082) (w 0x22142744067862a 0x27f41d6827f00ce 0x82409a80e10142 0x19ac08b83f9078e))))) (q (q (q (q (w 0x87c0a483d70876 0x245bc8927028a 0x36401081b30352 0x28fa00bc08f002e) (w 0x20416c81b90662 0xd421b402187d2 0x19e02686eb139a 0x23e28183510a19)) (q (w 0x45c30f86b50c49 0xf04315835f00a2 0xeb400a409d815a 0x56004800100ce) (w 0x2744da811700a1 0x29ba033c62b06be 0x9fc02a409d86be 0x19c0bc80fa81c3))) (q (q (w 0x1bc2c4817908ea 0x19c0ae84b481e3 0x1bc034858901e2 0x3fc1884067802e) (w 0x112a078c43b0982 0x136207fc43506a6 0x4f6272844b00a6 0x51608281c70a0d)) (q (w 0x148428c84430935 0x54613680548297 0x1d920aecab90ab9 0x2b405c851d01ee) (w 0x8dc0af856281ef 0xfe4283810502ba 0x8dc1f084228337 0xfe4283810502ba)))) (q (q (q (w 0x141c082840c833f 0x1c448241b987f2 0x43c4da844d097e 0x2a3a038c52f0876) (w 0x141c0828071022e 0xefc0c9820d1352 0x604473830f0372 0x14740bb83a50336)) (q (w 0x157c0ae819f09e2 0x8dc104831707f2 0x1b4c3b240718876 0x5dc28e855f00e2) (w 0x13c41fc80f707f2 0xfe407b4071833e 0x64a07bc19f09e2 0x29ac40c82ad07ce))) (q (q (w 0x1c407b831702e6 0x4140cd819f09e2 0x10ec1f0850702ba 0x1c611b820907f2) (w 0x139a07bc3c909e1 0x10542c681050b3a 0x18dc07684f0821f 0x3b6162827f021e)) (q (w 0x139c0ff827f05cd 0x43c31b80f682e7 0x72a076c0ed0396 0xd5c11e40f787ce) (w 0x291418e85e6821f 0x8dc1ab81a30242 0x91c22a810f05f6 0x77c10f88ea821f)))))) (q (q (q (q (q (w 0x43c0cdc237000e 0x6fc431410f86ae 0x78c0f2883f03e2 0x18ac0a8419f8022) (w 0x68e1fc896e82a3 0x291a093c1270839 0x6e604f899f0242 0xf840a841bf8412)) (q (w 0x1aa41f1849e838b 0x4841ba81cd011e 0xcfc0e2835101fe 0x55c0e883f90876) (w 0x14841f1850c838b 0x55c0e881c5094e 0xc6412441c587f2 0x73604082d4838f))) (q (q (w 0x8dc10481b90389 0x5420dcc33f02ae 0x1e428e415187d6 0x6fe19f81be80f3) (w 0x71610081d509fd 0x9d432083510a65 0x39c1ab858f02a2 0x29c0dc81bf066e)) (q (w 0x94c2a441f182ae 0x273c079418b8316 0xc64139818b06aa 0xd5c2c7815106ea) (w 0x9b40df833701ce 0x19cc1cd8157067e 0x3ba0a8c1b903e2 0x84c13a418b87aa)))) (q (q (q (w 0x5440dc80a702ae 0x84c2f341bf831e 0x5440ab80a7030a 0x66a0c2c1b9031e) (w 0x6141b686ff0fc6 0xb0c0538157037e 0x268a0c2c151067e 0x106c07382130dfe)) (q (w 0x29c0ab818f030a 0x54419f82c30372 0x62c0d181c481cf 0x18ac07382af030b) (w 0x29c19f82c30dfe 0x67a0c5c15702a2 0x6140c581e5021e 0x18ac19f815701ce))) (q (q (w 0x65a073c1510372 0x9b4297853305a6 0x105c14d820f0c56 0x6cc05381b90836) (w 0x2aa073c33f01ce 0x1ac1b740ab9372 0x18240d0864c80d7 0x1de40a78276821f)) (q (w 0x48e09181211586 0xba20a7c17700a1 0x7f425040cb8196 0x33427183cb057a) (w 0x3cc26b8183016a 0x2b52066c44b158a 0x1fe40418175017a 0x1f5450680330d22))))) (q (q (q (q (w 0x136c22583f9019a 0x6cc0ed40cd81e6 0x138c0bf86cd0206 0x2b1401980b504aa) (w 0x2c940668a2b0ff2 0x3cc22584d109b6 0x1cf45bd40cd8b3a 0x275c31f856281e7)) (q (w 0x3cc0488069077e 0x40e09989d681e7 0x3ca099c35f14d9 0xc3c064812b0636) (w 0x1341af85850226 0x7440b040c98412 0x13ec5bd809100d2 0xefc12080b7009a))) (q (q (w 0xefc0e182e881e7 0x20c04880690162 0x2c618181fd009a 0x5464e689090c4d) (w 0x82409980f30162 0x282058c0c9015a 0x25e444b866b06e2 0x2c418682f70156)) (q (w 0x2ae026835f0412 0x161440f89730ddd 0x239405c81ab0c9a 0xefc08140b1809a) (w 0x2440048069078a 0x72c055804d0106 0x82409940ab8162 0x2ae05880ab02a2)))) (q (q (q (w 0xf9a058c29509f9 0x1ac2064c3eb078e 0xfac1df837d04fa 0xc141db839d0656) (w 0xedc1ce83eb050e 0x289c24440f3860a 0x3cc27a8695060a 0x72c05580c9076e)) (q (w 0xfac1e380f68193 0x197c1a8863a81e7 0x2ac06480f30d52 0x199c04540c9819a) (w 0x3cc382808b80ca 0x2ac1af80c90412 0x82417f40f3819a 0x33409e80ab01e6))) (q (q (w 0x194c37085288157 0x17f416b89c8819b 0x9f4112856f07f2 0x12f42b3855b00a6) (w 0x260c285834513fe 0x41421680b71302 0x2a405182fb05ea 0xbdc2e640f3814e)) (q (w 0xe14225410385ea 0x29c25e80f30206 0xbec1a280a30152 0xa92099c56705ea) (w 0x7e40fb856d0616 0xb640dd860d05ee 0x24bc2658133094a 0x156c05380a90146))))))) (q (q (q (q (q (q (w 0x4ce17a82fb068a 0xbd41a282ed0ab5 0xbec21e834901e6 0x29620a8c13307f2) (w 0x7dc0a8856d0616 0x5441e484bc82a3 0x4cc1fc843d0692 0x28c17d82f5068a)) (q (w 0x156c07980a70152 0x54607980548267 0x29c07981d5125d 0x19c40bb80a30152) (w 0x6d4093856e82c3 0xbec0f981b3036e 0x142c0b0812785f2 0x2a4053892f0266))) (q (q (w 0x9cc29841618146 0x61617c82f706e6 0x159c0c281990ad1 0x50c17984cb0876) (w 0x3cc0fc82fb05ea 0x50e05380a90146 0x112a0c2c0f30821 0xbd40a8834f0b9a)) (q (w 0x1520a8c0f305ee 0x15a41b9827316ae 0xbe417b818502a2 0x8a40b08aab01e6) (w 0x28c05480a70266 0xd5447c854082a3 0x112a0b0c0f300aa 0x40e07981610206)))) (q (q (q (w 0x17341ab812513cd 0xbdc05380a305ea 0xcec01481d282c3 0xee419184cb0ace) (w 0x142c09389750ada 0x29c05480a3125e 0x15a409982290206 0x112c0a8874d02c2)) (q (w 0x3cc17a82f70b9a 0x15a44ba8b610552 0x24bc17a815102c2 0x3cc05380a90146) (w 0x5dc338888c8053 0x40e05380a30152 0xbdc17a8349061d 0xf8409a82f28267))) (q (q (w 0xbec17a805505da 0x50a09ac55b03f2 0x13cc35f856d077a 0x3cc09a41438052) (w 0x13cc35f856d077a 0x56c28541358052 0x40c27981430192 0x1afc05380a9125e)) (q (w 0x1e1407a8133015a 0x28c01482f505ee 0xa52056c1350692 0x2b400b850b024e) (w 0x15b409a83490f0a 0xbd401484f30d7e 0x2a4051892f05ee 0xfb2014c0f3014e))))) (q (q (q (q (w 0x75a051c24104f2 0x194c27f40a78d9a 0x177402a40a9819a 0x10f400a828a815b) (w 0x1d400b88e30412 0x1341b081e300b6 0x76200ac05b04f2 0x5412f807b1212)) (q (w 0x78c25b805b009a 0x8ac12740158052 0x97c135808d1212 0x7c01481e3096e) (w 0x12dc12f805b00f6 0x1bb2064c02903c6 0x23c403d40cd8292 0x3da079c20900b6))) (q (q (w 0x19d41f580f300ea 0x90405b801504e6 0x16c03d40158192 0x78c155802e80f7) (w 0x19ec03d402f802a 0xbba00ac015005e 0x5403b805b12a2 0x5403b805b113e)) (q (w 0x1ee3d985fe805f 0x9bc33a80550c22 0x2dc13c83ed04f2 0xf72064c02b0482) (w 0xa3c14980c9029e 0x1a62064c241016e 0x9bc0548529116a 0x148c29082790a3a)))) (q (q (q (w 0x112c09880c90146 0x12dc1398241016e 0x842064c02903c6 0x934095809d015e) (w 0x193405c80d50226 0xd8447180a30dda 0x9cc147808d0192 0x1cc03b802f096e)) (q (w 0xa402d81e3002a 0xbe0bb816e802b 0x12da02dc0290bcd 0xa4374408d8052) (w 0x28e01486fe813b 0x8b2064c0290b3d 0xa43cf40f38052 0x2e014800a81ef))) (q (q (w 0xbaa002c0290009 0xa43ff41038052 0x4c601487fc824f 0x2832099c02912d5) (w 0xa450f41358052 0x53e0148a2a8287 0x1b620a8c029169d 0xa4019415b8052)) (q (w 0x5860148b0c8067 0x8ea0b7c029141d 0xa420341858052 0x65e01482888317) (w 0x720ccc02904ed 0xa4080401d8052 0x2ee01480ba8203 0x48a0cdc02906f5)))))) (q (q (q (q (q (w 0x50c12a40298052 0x2d0a091c0a50302 0x15200ac6e7002a 0xb1400a414387ea) (w 0x68611b821e833f 0xbba0d1c2430ec5 0xc1c0ce40bb8176 0xafc06441ab8582)) (q (w 0x3261ae8207002a 0xe9c120814b0dad 0x14a411b807907ea 0x1e612080d10296) (w 0x89403c82d70bbd 0x1203cc70f0936 0x4a428d414b8bb2 0x6e61f580e08253))) (q (q (w 0x3fe07a80ff0aed 0x41427381870339 0xe42dc835f0c56 0xcc09e4039828a) (w 0xd6449580b5020b 0x1db448684ef0272 0x1db413c803903c6 0x4dc082890c828b)) (q (w 0x134c01c80ab013e 0x4143fc41bf89de 0x2ac04f81bf02e2 0x61e0c3803909de) (w 0x54c46480d702dd 0x2d425883ff010a 0x52419e81711256 0xde409c835905ba)))) (q (q (q (w 0xe42778145030e 0x243404f8104828b 0x5c5148107029e 0x13bc0a2829f00ee) (w 0x48c0a5409f8072 0x4f401180aa820b 0xe404f802709de 0x1cc023810e8247)) (q (w 0x26417f410f8072 0x9c05b8241028b 0xe40418085013e 0xb02087c123021e) (w 0x81404c87e1017a 0x27c013810f0292 0x43e01c8083010a 0x211c2e9404b8096))) (q (q (w 0xe431386c70247 0x9c27784d70096 0xf440d8414b813e 0x1b40b481670dde) (w 0x14b408780390296 0x9c27784d70096 0x12c091414b813e 0x135c0a58041120e)) (q (w 0x27c01c802709de 0xfe402985588247 0x2d7c08781b10a9a 0xe4296814b0082) (w 0x9c27784d70096 0x424091414f813e 0x13bc26b814b029e 0xfea084c09f004e))))) (q (q (q (q (w 0xe406c804b081e 0x14e02984be81b3 0x13bc06980ab01b1 0x36604f80270072) (w 0x2dc10286ab09b1 0x13bc26e809f004e 0x1fe406b80ab0072 0xe4277843b0122)) (q (w 0x27c067810f004e 0x2c404824a8247 0x5241fe869100d2 0x43c01384310156) (w 0x35c091809f0212 0xaf406c84ef0072 0x42606c8ac50212 0x138c0c181810015))) (q (q (w 0xe427780d70212 0x242005c0d9013e 0x43c277800b0ff2 0xf4c1e5400b81b2) (w 0x25409e801b0b92 0x2ac044884704b2 0x27c01380b70482 0xb43fc83fd09a6)) (q (w 0xe406c84ef0016 0xfe4371400b821e 0x9c27780ab027a 0x27c087800b079e) (w 0x189c0a2402d8072 0x9040d8813702ce 0xf3c04f8027016e 0x12c08780390016)))) (q (q (q (w 0x14c2eb4027805a 0x4540208b6909de 0x12c013843b07f2 0x2e01c800b005a) (w 0x181c0d640278172 0x43c01c84ef07f2 0x27c00581650186 0x13bc013813d004e)) (q (w 0x10541fc889a8017 0x2e01c862b0016 0xaec0e3402780aa 0xb145918054805b) (w 0x1d441383990e56 0x524118800b043a 0x91413885528073 0x2c1f3404b8786))) (q (q (w 0x22631780a680a7 0x103a04ac705004d 0x120c291409f8172 0x122c0d084a90afa) (w 0x29e005809f09ee 0x19d205bc179070d 0x9433a40a7814e 0x2c0448522804b)) (q (w 0x2241d5804e8113 0x244012850f021a 0x24001806d0a46 0x2260bc83e2804b) (w 0x36627b80d78a46 0x42600580b70895 0x16405580d30c09 0x3d4382862f009a)))))))) (q (q (q (q (q (q (q (w 0x36428785230212 0xd24245802509ee 0x96053846b0952 0x35c27b86090ce9) (w 0x15c02e82510a1e 0x122c00184a9004a 0x1bc0cd8674804b 0x12a012c705004a)) (q (w 0x50c2af404b8782 0xd940c640598016 0x4340c8405d866a 0xfd40c7806d0a46) (w 0x29e2af84a90102 0xf0459182810e65 0x12c02c40d789ee 0x12e01280a709ee))) (q (q (w 0x6b407180090cd9 0x143c04183f90362 0x2bd402a40598096 0x156005802500b2) (w 0xc02a840b03f5 0x143c01280090022 0x13da012c00b0096 0xf0c1df82b3080a)) (q (w 0x156025850f0aa6 0x24459f82c502f9 0x1bc00b806101ae 0x143c041800900aa) (w 0x782012c0250096 0x2c10a404b8016 0x16611b81c080ab 0x75a028c00b00a1)))) (q (q (q (w 0x2c0ea40618016 0x35e00587e4814f 0x112206cc00b0895 0x2c19340e38016) (w 0x43600581e88213 0x102a087c00b0811 0x2c09d41238016 0x4f6005815e8277)) (q (w 0x2c2070c00b01c1 0x2c0dc40b18016 0x2e00580ac8287 0x2b618088350761) (w 0x18f20a2c72b004d 0x14d433a8705011a 0x16d44f2818c811b 0x4e40ba839102e2))) (q (q (w 0x9c2bd8b23077a 0x1cac01c84c5011a 0xe616282bf004a 0x89401381a31645) (w 0x15c42a280870e0a 0x1cac2af8015015a 0xe601c82b703fa 0x1cac1628b230129)) (q (w 0xd540a2408d819a 0x36459180cd0a8a 0x5e40e440ad8842 0x21c07e84f70916) (w 0x108406c808d015a 0xe403b80cd0a46 0x2360a482048073 0x192056c3bb0799))))) (q (q (q (q (w 0xd5c075406586ae 0x3ae1ae8346819b 0x2ea0a2c3bb004d 0x8dc0c240bb86ba) (w 0x11a408c83248297 0x2bc095414f894e 0x54e1a58026815f 0x9a0afc0530395)) (q (w 0x1ee42ba416587ca 0x15dc27a85210a1a 0x5a6526802682cf 0x29a0b7c5ad004d) (w 0xffc0b8417582ee 0x1420bec139067a 0x29740134051822e 0x12ec1a684c4830b))) (q (q (w 0x63e10584a8830f 0x64607281270ef1 0x9a0d1c94711bd 0xf040b441ad8432) (w 0x6c61f5818482d3 0x7ac14f830b0329 0x6fe2d680948373 0x70615b84030571)) (q (w 0x1a7406c41c38006 0x2561f58094838b 0x44c08a80c702c1 0x43608681b8818f) (w 0x2b20a1ca5d0285 0x48406c41c783fa 0x34e06980d88243 0x48a0e9ca991585)))) (q (q (q (w 0xe2401341d58712 0x766582802683af 0x72a0bcc17914f5 0xd0406c405580aa) (w 0x7861d28b6083b7 0x9a002c0051279 0x31c46f41e9883e 0x15f41a5857683d7)) (q (w 0x7ce0d9806083e3 0x12c0e541f78832 0x7ee1d580d883f3 0x7ae05c81a303d5) (w 0x17cc3e3823501ad 0x2b423d40d784e6 0x54016874c815b 0x7fe01e8520805b))) (q (q (w 0x8061c482090729 0x47c101c325092d 0xd7c0f5411f88b2 0x54e0a9852083d7) (w 0x4ea0f0c1e101b1 0x4ec28c42058776 0x82e33780d88277 0xd632680350d39)) (q (w 0xc92107c35f01b1 0xd740ce4117822e 0x14a42f585228423 0x362109c4ff0a42) (w 0x273c06c421586b6 0x8a610485cc843b 0x64409383df0569 0x87c06c40e581ca)))))) (q (q (q (q (q (w 0xc6c07680ca824f 0x3b40e984fc8323 0x150c010849e83a7 0x64c05685128043) (w 0x14fc010854a815b 0x87e10c816e8043 0x652010c0210a05 0xd9a0cac3c3048a)) (q (w 0x127a09fc335027e 0x86c00a80d9023a 0x12642578453048a 0x362115c3c30326) (w 0x3d40274047808e 0x44e08980d8809f 0x49206ec0f501b9 0x45406c412581ea))) (q (q (w 0x2e605c80d8822b 0x362020c04101b1 0xd8406c404d809a 0x35606a80d8845b) (w 0x362118c0f50ce9 0x3d434242358ca2 0x8f635c80d88477 0x23c2121c0f511d5)) (q (w 0x239406c424981ea 0x93640180d88497 0x362127c99b01b1 0x18bc06c4253936a) (w 0x97e44b80d884b7 0x362137c64d01b1 0x173406c427186ee 0x9de51680d884eb)))) (q (q (q (w 0x10aa13cc0f506fd 0x3d43d7427b81ea 0xa062b280d884fb 0x362141c59d01b1) (w 0x108406c42878c12 0xa3e49580d88513 0x65a05fc0f5017d 0x86c06c419781ea)) (q (w 0x8e611c80d88437 0x36207ac0f5035d 0x40406c4045808a 0xa601480d88203) (w 0x3620cdc19b01b1 0x3c406c406780ce 0x6be16f80d881e3 0x36200bc01701b1))) (q (q (w 0x8fc06c429391ae 0x6860d080d8847f 0x36204fc09f01b1 0x31c06c40af815e) (w 0x68e0d180d8818f 0x362114c22901b1 0x7ac06c4035806a 0x16505800481b3)) (q (w 0x7ae134803f0725 0xa5627f83ef0359 0x2262448089094d 0x29341e081530a45) (w 0x1c40e6818e82a7 0x83c0b4841f087a 0xa2c093407182a6 0x8c4013407180e2))))) (q (q (q (q (w 0xf04526807102a7 0x4fc0a3834280e3 0x1c411b8157066a 0x7416281f8827f) (w 0x73603881a0828f 0x7a60e685dd03d1 0x7a41158b5b1435 0x13fc28681cd0a2a)) (q (w 0xb6c00a41e98a1e 0x73c0a385128457 0x140403881570b5a 0x7a428784ff083e) (w 0x51c0548060828f 0x143c27f81e90236 0x8dc0a98126828f 0x73e2d6821900e2))) (q (q (w 0x3f20f4c0710421 0xf0c12281cb010e 0x27542af421182ae 0x43c2b88b1b0a8a) (w 0x1c42d681e90422 0x7340e7813f05e2 0x4fe0a3821b0426 0x2a0bcc1790911)) (q (w 0x4b4044400b839a 0x5740c7808105b2 0x51c00581f1036e 0x86c0e685dd027e) (w 0x8c40b7400b828e 0x1841c5412d8016 0x65400e8a5b0152 0x2c0968219048a)))) (q (q (q (w 0x96a005c14700e2 0x1962030c04d0526 0x9cc12f81cb03fa 0x11f414a86a9005a) (w 0x9b40ab820903a2 0xf40d085270016 0x2c136852107e6 0x1c652681ac805b)) (q (w 0x72a033c0670335 0x19c12f847b038e 0x144c038808f04e6 0x824005802d02ae) (w 0x39c199823e825b 0x5ec096800b042a 0xb40bd8051005a 0x7f415d806a81cf))) (q (q (w 0x97c05d848f0396 0x39c182827300ce 0xb4005815700e2 0x8540ce40678412) (w 0x1432033c0670016 0xb410f83530112 0xf42ba402d80ce 0x3d4061829680cf)) (q (w 0xc6c1ab830f1492 0x162c07980ca80d7 0xd8c0ab84410636 0xeba016c02d0016) (w 0xd5c0668133058a 0x1c618d83630882 0x28c07b876303f1 0x17740ab816905a2))))))) (q (q (q (w 0x87c1b18441005a 0x24240e240898016 0x1ee4182406180c2 0x32e1a981668147) (w 0x98406481fd0159 0xd5c047804d04e6 0x126a056c00b0112 0x1474026816d0b22)) (q (w 0xb400586a90a52 0x2a405840e78112 0x2c601681570b06 0x98442f830300c1) (w 0x13413980c902da 0x2c1ab802d02ae 0x39c05880a300c3 0x55c0658089015a))) (q (q (w 0x1302051c02d0112 0x143204cc0990126 0xd4c07f852102f2 0x186044802d00c2) (w 0x22c162802900e1 0x24da014c3570412 0x23c01483f714ee 0x18452e83b70d52)) (w 0xd5c04480a30636 0x2e0ab800b005a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,71938982401374474412032166),(5,1523767),(7,1139547611097399374),(9,80273610948624),(10,14497276111),(11,14429937710),(12,968376736503873600),(14,1139547609419497586),(16,138552291049550),(17,139100771770541),(18,16107331696),(19,8188248174),(21,1499259),(23,100617260679225),(24,12281446446),(25,1139513522344231051),(26,71938576482934509119062062),(28,1080982120619196528),(29,9335174021863425343602),(30,67078129016879),(32,9597706286),(34,1116995521522630702),(35,9597673518),(37,67077591982135),(38,13892706350),(39,927820147581829167),(40,11878801464),(41,67077927714903),(42,117659958927470),(44,1139547609016713330),(45,139103053611202),(46,9335070416529591173234),(49,968354193495605302),(50,9187564040476729917640),(51,1116959785851207727),(53,9187564040475387543599),(60,34458333872119706418634799),(61,76171477184617943505788976),(67,121510464962674),(69,623997044324505293713779048563),(70,1017931176080760946),(73,873790146729820294),(74,131955220725875),(75,873796743799586950),(76,9187564022879979913350),(77,873793445264703622),(78,119311441690818),(79,100615179878446),(80,16107610289),(83,4362567736),(84,16912957501),(85,963873136138149934),(87,72542412189929220567097390),(91,292764215503167505),(92,12282290222),(93,139102718132431),(95,9298244480726576709679),(99,8781483443983997845550),(100,14430101646),(102,1121528813534757040),(105,102815948431406),(106,95119232557102),(107,72846562214314476160163896),(108,100615381434414),(109,3947959048583220944910),(110,94569476735023),(111,14564384792),(112,1116992771334234222),(113,873798940607651900),(114,5111783787105498671742005539946611),(117,9187564040476259909775),(118,119309226369078),(119,1139547609687761010),(120,76171588022775453735804974),(121,136903761952962),(124,4612235507614672707613),(125,1761304),(126,1139547609688113266),(128,1085468677547900974),(129,9335151509361906958450),(130,1121499123834781831),(131,13087727702),(132,68727396458543),(133,118210855911559),(134,968381130456547383),(135,67078129066031),(136,4169459600053045157905),(137,1071953479478657070),(138,1071950180943773742),(139,97311141617693),(142,4612194984014454841361),(143,819717258950959158),(144,132503030833198),(145,7919788142),(146,97318323159087),(147,2048046),(148,963883577672990746),(151,74960263545384967711875098),(152,118211392749710),(154,842273747646120104),(156,102816619585650),(157,927808601366986799),(158,8121114734),(160,819754100241612915),(161,1117005969500299311),(162,67078330368087),(164,16845856882),(165,626472924107878601790399668338),(166,118761685377159),(167,58278478831663),(168,118211392749707),(169,131949583581231),(170,1139547611097563352),(172,16174768242),(173,968387733029568659),(175,963870384003637358),(176,98967926169768),(177,549504032906371119),(178,68727396483179),(181,130855776837774),(182,132505044336782),(183,12483215470),(185,9150422830153905061942),(186,12415672380),(190,846779546632380530),(194,113257885909039),(195,8855364977177434046575),(196,968374534997622918),(197,9335173996571838972018),(200,9335174030107614273590),(201,14362820694),(203,71939425163779484165668911),(204,1121528810447405224),(206,16980492402),(207,16711868623),(208,16979476526),(209,100617461874734),(210,1071971074416230539),(211,67624327675959),(213,9335074921229065568370),(215,130853293318190),(216,113257617449007),(220,14430003320),(222,1139535512979595432),(223,131955221282934),(224,968382781603332211),(225,968382781603242099),(226,8781487939885433176110),(228,1135039051855233071),(229,14362787926),(232,16644489273),(233,623997044324253031101750534198),(234,136353804083310),(235,1117010363520278638),(236,7919747136),(237,1085462629361762350),(238,282280555275775397087943393298),(240,614090803816393588968843534382),(243,1080977167783157775),(245,4169446095851568357393),(246,113254932652091),(247,1695879),(249,12684107824),(251,9335178535359058812976),(252,963870384003596343),(253,6752183906659956383790),(255,67078128664623),(256,1117024662875725939),(257,819690870269198384),(258,549505680831799343),(260,1859699),(261,124258102992942),(263,1957934),(266,16175194158),(267,1135044009322422387),(270,16779190318),(272,138003944464498),(275,138005152817266),(276,127555630686254),(277,1022435327141863538),(278,16040714286),(280,16107036719),(281,1080979922871271539),(282,936862534228598830),(283,16980598898),(284,71939461926640699986493486),(285,101716705247279),(286,1071960626773999662),(289,8781668101465398362159),(291,139104933027954),(292,8338896709048270372911),(293,13893132334),(294,71938244396498038509682734),(295,1071958978312085550),(296,1080966725309087856),(297,1071953479478632494),(298,1121499123901980838),(299,1085498366039531569),(300,16644513965),(301,113809789468718),(302,118209782366265),(305,968387731620257906),(311,100616723611694),(312,75868987475334095837225006),(314,127558516924462),(315,118209849516078),(316,1098981123281535023),(317,9298280541963148509231),(318,9224214307851964858415),(319,136351656632435),(320,9187442432289593958446),(321,16980074542),(322,563017030879117372),(323,100617260548142),(324,12550291502),(325,138555310948467),(326,35738154917936),(327,101167352135726),(328,117655731068992),(329,8781487939886305624110),(334,136347428741184),(336,517963990832963654),(337,1597563),(338,9298280537014675341427),(339,1017928977057505394),(345,15973441650),(352,842273746773524594),(355,1130540411842420905),(359,549489738181656650),(368,544999332425162777),(370,1135039059975700538),(382,65289927034748691030958154),(388,9335174021861613166706),(393,136904365760681),(400,563008782595481616),(402,35738087718941),(404,9298280537015010918515),(407,76171551124775457600716914),(408,37782879880570133077647386),(428,842274297670320242),(435,1139547610090717298),(436,508966136890122288),(437,9334894774494520754291),(448,64878367170607),(449,1139547609687883890),(451,35737886384145),(452,136353804116083),(454,35738154827823),(455,117655731068956),(457,481935193277063182),(458,9150666048729750560883),(459,1117005965272440910),(464,1139528917520367730),(465,7785363769252576936051),(468,968376736503914610),(473,9298280541962477658227),(475,138552290541679),(490,1139547611097440370),(501,1007731),(502,102816619053134),(504,1121528810648805490),(507,136905372311666),(511,6936818045460558168178),(512,75564763627946491797192819),(537,113809789468807),(540,16712081603),(555,1071970524056371338),(566,136905372598448),(608,136905372745894),(609,80273610948714),(610,1080944184179867760),(642,355820107844632593),(683,67078129041455),(709,139104932995277),(726,1523835),(729,136353804632183),(745,963850593868234838),(752,1134987379708313724),(767,1135043459901522039),(768,1007640),(769,117659958960192),(776,1117010367815278650),(779,62126769537071),(784,7932924192900087103622),(785,102814740168794),(793,136351656632384),(814,132505715466441),(816,113257147269167),(829,13960339591),(839,594267438040160716415503294478),(843,563008231900143663),(871,131945757810735),(873,62126769504303),(874,13825335320),(877,118211594543254),(886,2048207),(890,1121528812863414441),(915,14497276039),(917,16107135088),(921,136903627784342),(924,136905372598445),(934,127558517186767),(935,132506319249577),(937,113809789468811),(941,118761685926023),(945,136903963369680),(950,116010826260627),(960,4612194984014454980656),(968,9335178535360469369037),(985,68723839295536),(992,2048241),(995,1071971074416672966),(999,563012080190840849),(1007,5276264236777292029994),(1008,124806851911818),(1018,4612231017210325770269),(1028,896281202939060246),(1056,1139547610493149365),(1059,842273746773524627),(1081,136905573720233),(1087,12214820918),(1088,113261912383542),(1098,1085485721656615088),(1103,119311374639250),(1105,131953610055734),(1109,842273196279382070),(1120,136905372590253),(1125,136353804115984),(1134,508942495712141337),(1143,124259244040358),(1157,824243403734728790),(1158,873799495061749898),(1174,4612194984015260295197),(1182,8781668110263102259334),(1183,102814740168768),(1185,131955691233486),(1192,121510397894802),(1199,9187496480434535473299),(1208,56826413423925238221193367),(1261,4612235521359776063517),(1266,103916131229846),(1278,136905574195384),(1290,136347831435357),(1292,4612194984015260254237),(1297,4612194984014454988817),(1300,968376736571383955),(1319,837769589873303595),(1325,16106528815),(1326,13825335343),(1337,8781668110263102259343),(1359,2064507),(1363,103916131229862),(1364,1022417731935420554),(1366,9298285015872874889370),(1370,136905372442797),(1374,1121524412534620214),(1377,136905372663992),(1416,1116994970222714923),(1420,102266796204086),(1423,1117010369157455950),(1426,16980517051),(1427,136353804116058),(1428,136353804115996),(1429,1117024663345487984),(1435,136347428741136),(1439,1117024656970113136),(1445,1071980968410489001),(1453,102262970753082),(1454,117655865213017),(1463,102814740168732),(1464,837749804301860987),(1469,1116995522328051832),(1471,3947959048583220944913)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577738 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x3b400a88a300a9 0xb6414240298016 0x13f4278833b005b 0x2c6427a80290342) (w 0x139c27b8497036a 0x782014c00b09d2 0x88414740618412 0x4ac3768b4b049e)) (q (w 0x71408980d5015e 0xa405c804d022a 0x2ec1454029845a 0x8b4076843d04e6) (w 0x3e2038c00b0052 0x13f40b684970446 0x1c4026819d09e2 0x8b400584e71632))) (q (q (w 0xdc411a40718052 0x712044c22d04a6 0x82413a8089009a 0x1c405c8029045a) (w 0x13402881128113 0x5dc11680b90062 0x1c401480890202 0x14608485288053)) (q (w 0x2022038c1530051 0x10c0d2826100d2 0x4c402486208087 0x1a603b826302a2) (w 0x2c273838109e9 0xac03840898052 0xf428640718112 0xac0ff8028807b)))) (q (q (q (w 0x37c0bf80d6811f 0x1572051c35d040e 0x7f401383530542 0x64c16681f50f8e) (w 0x2ec15d865d0146 0x9cc21e808f0516 0xac1ae802900e2 0x58c290408f8112)) (q (w 0xd4c34b85768147 0x67401e80a3004e 0xa4044802b011e 0xac033403d86ba) (w 0xa4005803d09f6 0x8ac0348248807b 0x5406482bf0092 0xa41dc83bb0326))) (q (q (w 0x1a403d4015807a 0x15ec100811b033a 0x45c256406786ba 0x1ee1398389112a) (w 0x285414282570f65 0x67403485ff036e 0x149c033827300f6 0x10a400a851309f6)) (q (w 0xd74014800b007a 0x824007827a802b 0x7cc1c1400f81da 0x227c4a880fc807b) (w 0x1ee054861680cf 0x1db2044c0770db5 0x1a4044820912be 0x22621c809880d3))))) (q (q (q (q (w 0x16b401483bf02a5 0x23e00a819f0326 0x13dc24b811b0649 0xa400584e909ce) (w 0x126c054802c8133 0x14a4290851d0676 0xb92016c5ad0a46 0xd740ce851516b6)) (q (w 0x38c01640a3811e 0x23c04c819d0152 0x1b3c3d9409986ba 0xb401480990afa) (w 0x28c1ae808f033a 0x46c06887de8133 0x26429a853302d6 0x10bc0ce802d0146))) (q (q (w 0xd74014808f00e2 0x3c1898124805b 0x2304014800b0412 0x54139846d0482) (w 0x89c260400f805a 0x4944fe80c10f82 0x2304236800f0476 0x54014802d04e6)) (q (w 0x561078060801f 0x3c28181ed0519 0x2c01884e88053 0x1860c080c6805b) (w 0xa1c0238041012d 0x1e428e407181b2 0x3c27f85190a42 0x23e03b807080f3)))) (q (q (q (w 0x94c08980470989 0x1f3c1904047804a 0x28e00781be8133 0x3c281811108b5) (w 0x13c450c84fc815b 0x125c0d081b509ea 0x2c27484e704fe 0x232c3e785fe815f)) (q (w 0x67403880770c22 0x2bc0188015013e 0x2caa00ac20f0146 0x5427b8025011e) (w 0x1e200ac0a30016 0xc60518015053a 0x141c28682250159 0x23e217800f0a06))) (q (q (w 0x114a056c325094d 0x2b430b81b516fe 0xc4047811b0052 0x1a3a014c0150146) (w 0xa42918a5b03ce 0x28c217800f002a 0x13a408f84e6802b 0xe8c39940298016)) (q (w 0x64c01480770172 0xa600a80a3077e 0x2c274820309cd 0x17c027890a8063) (w 0x1dc39982330012 0x1c9c0148a5b0062 0x3c1df8193058a 0x14a2014c0150146)))))) (q (q (q (q (q (w 0x146422e8521023a 0x293c2824031801e 0x13d404c84fc80bf 0x2c27484e709da) (w 0x104030408f801e 0x24f41108239051e 0x27c038807300ee 0x49c11b808f0172)) (q (w 0x1162030c00f041e 0x2c27484ed00be 0x1ec018405f801e 0xa400a8061003a) (w 0x21cc553818a8063 0x16c0778383060e 0x1ec01d8247033a 0xb1416482cb00f2))) (q (q (w 0xa4030805f0062 0xa4c01b4029802a 0x1040b080e9006a 0x2842628281000a) (w 0x1c4023807300ee 0x54007820f0172 0x2c01484f7004a 0x79c06d8570800b)) (q (w 0x143c2a2800514b6 0x512002c00f0052 0x61c29c810716e2 0x1c008800f001a) (w 0x56005800509d6 0x185c1b381b70a75 0x6e40c98027077e 0x61c00a83c50b5a)))) (q (q (q (w 0x145c28085350416 0x77c006801109d6 0x140f2800703c6 0x642002c00f0016) (w 0x1418d800b0452 0x2c0e984e6802b 0x8a400a802d000a 0x66200ac0050636)) (q (w 0x3cc37a8155067e 0x9618d88410b16 0x632014c00b02e5 0x1dc1c440318346) (w 0x12b40da802703f6 0xfac09e85130a4e 0x2c4428240298052 0x4f4293854908de))) (q (q (w 0x2202014c00f0052 0x9da01ac00f0016 0x9c43a780770062 0x1401a87c10412) (w 0x3c0148a5d0052 0x2b0a00ac0150053 0x3b424b81b502ea 0x1400584e909ce)) (q (w 0x1ccc16283b28063 0x29740b74025804a 0x9200ac015001e 0x541df819300ee) (w 0x5600280290062 0x1e2012c02b004d 0x7440534029802a 0x13a42738497036a))))) (q (q (q (q (w 0x4ec01640318016 0xd5c21e83e1001e 0x5d40804035800a 0x6740548035006f) (w 0xc40028357002a 0xd452e8024806b 0xb2012c031001e 0x2a401b80298052)) (q (w 0x141ab8015033a 0x99c0ee402d8062 0xe4c167807f045e 0xe7c17e8331013a) (w 0x276c112803f0a0a 0x143428a8b5b08b6 0x144c28185070932 0xa421e83e10a12))) (q (q (w 0xa7c016819d0152 0x54018800f00ee 0x82018c00506ae 0xc842384021801e) (w 0x840a780d10a0a 0x540ce80290062 0x86016800506ae 0xeec04082d9025d)) (q (w 0x17fc59386111652 0x940108193163e 0x140078357033a 0x3e427e4021802a) (w 0x139c2d68215033a 0x13c427a8225092e 0x54005800f09da 0x1d3a012c05f000a)))) (q (q (q (w 0xfdc0cc8873044e 0x8401283f10f82 0x14e200ac005002a 0x64c21c820b040a) (w 0x7940028b710312 0x4400681df000e 0x54295800b09d6 0x2e0428005801e)) (q (w 0x12007c0830009 0x6a4002401587f2 0x960a480048043 0x12014c1390009) (w 0x4dc002402d81a6 0xd631180048063 0x1201bc2a70009 0xb04002403b8566))) (q (q (w 0x1064558004807f 0x12023c1590009 0x24fc002405f8612 0x1c64b8800480c3) (w 0x1203cc8470009 0xd64002407b826a 0x20613c800480ff 0x12041ca290009)) (q (w 0x2dbc002408596f6 0x2665568004811f 0x1204ec2510009 0x2c94002409f84fa) (w 0x28e14180048143 0x12053c2c70009 0xfb400240338066 0x2b60de80048153))))))) (q (q (q (q (q (q (w 0x12057c2890009 0x52c00240b184aa 0x3061ff80048177 0x12063c4010009) (w 0x8c00240c986d6 0x23604680048047 0x12065c3a90009 0x11400240198032)) (q (w 0x5e00b8004808b 0x12055c0ab0009 0x41400240d18356 0xe601c800481a7) (w 0x872002c17d0009 0x1e0429440d5804a 0x35e29085230a32 0x39403880570499))) (q (q (w 0x76c10b80eb00ca 0x66439c8ab50242 0x82407880a7041e 0x15e10e80a301aa) (w 0x13412d823d00e1 0xb40d7809a80cb 0x1c6007800b041e 0x1940e583bf0129)) (q (w 0x2ac052802d00e2 0x256057820f002e 0xedc1ce82e10da9 0x3240e5813d1102) (w 0x11410780a500ca 0x5c055802d03b6 0x2ac052807100ae 0x2540238095002e)))) (q (q (q (w 0x1341048a72808b 0x83c055802d04de 0x2bc02280b9002e 0x1d340628196805b) (w 0x13da022c35d11de 0x2d4058404d821e 0xa4401340578306 0x1c610681c080cb)) (q (w 0x31c0a080a501b9 0x10ec22b4095813e 0x1d4c03481888137 0x1bb2034c1ef00ee) (w 0x3c03840a3802a 0x1ae035802c814b 0x702053c3570485 0x2ae00180750216))) (q (q (w 0x22a010c9e50041 0x7c04d408b86ae 0x1d603a80a4803f 0x2c03b807100c5) (w 0x6c2038c157001e 0x11204dc1cb077e 0x242052c02d0412 0x141422c404f809e)) (q (w 0x48c1e084e909da 0x31c067802d14ba 0x250c3b14015802a 0x2be1628329054a) (w 0x13d427e892d1579 0xf04274849709e2 0xfac01680af030a 0x2bc05f84c0815f))))) (q (q (q (q (w 0x38400a802d0412 0x57c0168a5d07d6 0x560168a5d07d6 0x1be004806f009d) (w 0x29741f5801502be 0x7ac2b14015805a 0x2cdc1cb8b3f0aea 0x28402b8027027a)) (q (w 0x188452e83eb0066 0x8ca050c06f00ee 0x1dc16287330766 0x4640dd838c815f) (w 0xee459b8583095a 0x1bc05080af004e 0x1be52e83eb0032 0x29741f580530ba5))) (q (q (w 0x286016801500de 0x75a057ca5d03a9 0x29741f5803300ae 0x288c2314033805a) (w 0x14f42a985510ab2 0x296c06b8027077e 0x8240458a5d07d6 0xcc0eb802d0117)) (q (w 0x1bc52e83eb0142 0x13a019c02d002a 0x54019800900da 0x1540528015805a) (w 0x11a405b84f48067 0xcc1a985210912 0x8ec44a4033805a 0x20c135839504b2)))) (q (q (q (w 0x1a43a9862102b6 0x13e104802d00ee 0x156202ac3eb00c9 0x15442a68553125a) (w 0x15401383bf071e 0x1d3c092405587d6 0x154032c0cd1182 0x15601680a30412)) (q (w 0xb402a80650461 0x13c0ea80558412 0x82032c0150066 0x2d412c818d01ba) (w 0xc4036807902e2 0x2d7402140098012 0x15442ba84c304e6 0x1941a483530462))) (q (q (w 0x13c02a83890012 0x2601680150066 0x2200ac2c50299 0x7c21940218156) (w 0xb404a809b0092 0x8400480030002 0x54011808a8003 0x1cc048843301a6)) (q (w 0x24400d81c2802b 0x10cc00a80af00e6 0xb4004800100e6 0x72c03a80408003) (w 0xfac2ab83bf0782 0xb143ad400994ba 0x2401640158252 0xbc1c340098002)))))) (q (q (q (q (q (w 0x184009c0930026 0x15c011807b01a6 0xb4000800f0016 0x24b404e401b8012) (w 0x23c03084c30bc2 0x3c005801f806a 0x3c005890c8043 0x5dc0e440238002)) (q (w 0x8400a8023005f 0x4007807d0466 0x2c0444015805a 0x2400d8015001e) (w 0x2f426040218002 0x2400d80150042 0x25c00940098412 0x1c41c4401380c2))) (q (q (w 0xb400481430362 0x5605180098002 0x3c00581ef003d 0x6e0008009002a) (w 0x4a00fc20900d6 0x2c016801f03de 0x4e0008009001e 0x21200fc2730cf5)) (q (w 0x23c03085e10fea 0x2c00d801f006a 0x540048001001e 0x1b4c01c40018026) (w 0x4e46e80388013 0xf6200ac1650a51 0x91c06880bb0556 0xa41d0805f00b2)))) (q (q (q (w 0x4023401b8002 0x99452d8368803f 0x21c29487630676 0x14640168523003a) (w 0x11c00082c50a42 0x9a41b440218002 0x40c19c8a5b08ba 0x1464123801d0596)) (q (w 0x8e01680010a46 0xc6290802d00a2 0xf543c880f301f9 0x540008025048e) (w 0x148401086030062 0x76200ac02d0cc2 0x54319802d0cc2 0x1640408066802b))) (q (q (w 0x4014802d048e 0x2aa402e832e8063 0xfc0b880030166 0x9406580770032) (w 0x51428d40038052 0xe293802b0006 0x1cc0c080610131 0x234183803f00fe)) (q (w 0x9421e80290046 0x10f41ab80210002 0x540018001004a 0xe000802d0cc2) (w 0x94123808703ed 0xb400080390236 0x4e00980fa802b 0x6600080090059))))) (q (q (q (q (w 0xe0c0d981a7004d 0x72c16583c300b6 0xb452e8015003a 0x4c01640158002) (w 0x2a7c0fc80030002 0xb452e8003002a 0xb2c02d803c8027 0x13dc08d8001003a)) (q (w 0x24b427e4015805a 0x125c27b84f1002a 0x11c001801309ea 0x237430040138002) (w 0x5652e80270e56 0x16cc00a887f0099 0x744001802d0032 0x2caa009c01f0026))) (q (q (w 0x2200ac0270da6 0x4014802d04ba 0x6600d80308013 0x3c55480c300b9) (w 0x1dc04f803f02e2 0xa4012802d0196 0x52007c0010026 0x2d4056401586aa)) (q (w 0x540bb807f000a 0xac00c800f011a 0x4c0548003005a 0xbc0b840058002) (w 0x140008029005a 0x262007c0030026 0x2c01d8307154e 0x3c03980c10fc2)))) (q (q (q (w 0x940028009011a 0x400980290006 0x1bb2001c001008e 0x60008003004a) (w 0x1c000400383ca 0x1e0f18000800b 0x2004c1df0001 0x44000400b801a)) (q (w 0x3e1518000801b 0x4007810d0a59 0x14c01b40118096 0x4e03184eb0a5a) (w 0x1400781870021 0x61c009800b001a 0x40038003001e 0x46005800d000a))) (q (q (w 0xf0c1df803709d5 0x1e00180070002 0x41c0534013804e 0xc0028011000e) (w 0x3c01380010012 0x4299852b06a2 0x5c009852c8013 0x3c29983510012)) (q (w 0x112004c0010a56 0x4004852d0312 0x2c0068003000a 0x41a985328007) (w 0x3c0018007004e 0x412580088007 0x6 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h79 h80 h95 h109 h111 h112 h115 h117 h123 h128 h136
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u78 := (R u112 (R u80 (R u79 Z807 79) 80) 112)
  have u76 := (R u112 (R u80 (R u79 Z810 79) 80) 112)
  have u72 := (R u112 (R u80 (R u79 Z812 79) 80) 112)
  have u96 := (R u112 (R u80 (R u79 Z813 79) 80) 112)
  have u82 := Z884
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
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2577738 := ⟨⟨⟨⟨⟨(R u65 Z24 65),(R u115 Z1778 115),(R Z3198 u190 190),(R u65 Z24 65)⟩,⟨Z628,Z2093,(R Z3928 u76 76),Z628⟩,⟨Z1158,(R u115 Z2624 115),Z4052,Z1158⟩,⟨Z1424,Z2943,Z4166,Z1424⟩⟩,⟨⟨(R u65 Z130 65),Z1850,(R u63 Z3233 63),(R u65 Z130 65)⟩,⟨(R u82 Z907 82),(R Z2191 u171 171),(R Z3950 u78 78),(R u82 Z907 82)⟩,⟨Z1212,(R u115 Z2681 115),(R (R Z4074 u96 96) u117 117),Z1212⟩,⟨Z1490,Z2992,Z1490,Z1490⟩⟩,⟨⟨(R u79 Z340 79),Z1958,(R u63 Z3266 63),(R u79 Z340 79)⟩,⟨(R u82 Z997 82),Z2252,Z4004,(R u82 Z997 82)⟩,⟨Z1285,Z2795,Z4107,Z1285⟩,⟨(R (R Z1547 u78 78) u96 96),(R u63 Z3031 63),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩⟩,⟨⟨(R u65 Z452 65),(R Z2009 u111 111),(R Z3906 u72 72),(R u65 Z452 65)⟩,⟨(R u82 Z1103 82),(R u63 Z2394 63),Z4031,(R u82 Z1103 82)⟩,⟨(R Z1366 u155 155),(R u127 Z2852 127),(R Z4130 u109 109),(R Z1366 u155 155)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z3124,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1790,Z3208,(R u65 Z28 65)⟩,⟨(R u80 (R u79 Z751 79) 80),(R Z2112 u109 109),(R (R Z3935 u76 76) u117 117),(R u80 (R u79 Z751 79) 80)⟩,⟨Z1167,(R u115 Z2636 115),Z4057,Z1167⟩,⟨(R Z1444 u76 76),Z2956,(R Z1444 u76 76),(R Z1444 u76 76)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1899 u109 109) u117 117),(R u63 Z3237 63),(R u65 Z225 65)⟩,⟨(R u82 Z914 82),Z2198,(R Z3957 u78 78),(R u82 Z914 82)⟩,⟨(R (R Z1233 u72 72) u96 96),Z2699,(R Z4078 u96 96),(R (R Z1233 u72 72) u96 96)⟩,⟨(R Z1494 u95 95),Z2998,(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩,⟨⟨(R u79 Z344 79),(R Z1984 u167 167),(R u63 Z3273 63),(R u79 Z344 79)⟩,⟨(R u82 Z1009 82),(R u112 Z2261 112),Z4014,(R u82 Z1009 82)⟩,⟨(R u82 Z1323 82),Z2806,Z4112,(R u82 Z1323 82)⟩,⟨(R u63 Z1562 63),(R Z3093 u188 188),(R u63 Z1562 63),(R u63 Z1562 63)⟩⟩,⟨⟨Z512,Z2021,(R (R Z3913 u72 72) u117 117),Z512⟩,⟨(R u82 Z1114 82),(R u112 (R u80 Z2474 80) 112),(R Z4035 u96 96),(R u82 Z1114 82)⟩,⟨Z1375,(R Z2883 u184 184),Z4146,Z1375⟩,⟨(R u98 Z1730 98),(R u63 Z3128 63),(R u98 Z1730 98),(R u98 Z1730 98)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u98 Z1826 98),Z3221,(R u65 Z32 65)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z2148 98),(R Z3939 u76 76),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R Z1179 u95 95),(R u115 Z2643 115),Z4062,(R Z1179 u95 95)⟩,⟨(R Z1470 u157 157),(R Z2960 u123 123),(R Z1470 u157 157),(R Z1470 u157 157)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1932 98),(R u63 Z3243 63),(R u65 Z237 65)⟩,⟨(R u115 Z950 115),(R (R Z2217 u111 111) u123 123),Z3982,(R u115 Z950 115)⟩,⟨Z1262,Z2710,Z4090,Z1262⟩,⟨(R Z1499 u95 95),Z3013,(R Z1499 u95 95),(R Z1499 u95 95)⟩⟩,⟨⟨(R u65 Z434 65),Z1990,(R (R Z3895 u72 72) u76 76),(R u65 Z434 65)⟩,⟨Z1038,(R Z2299 u173 173),(R Z4019 u96 96),Z1038⟩,⟨(R u82 Z1331 82),(R u63 Z2820 63),(R Z4119 u117 117),(R u82 Z1331 82)⟩,⟨(R (R Z1627 u16 16) u160 160),Z3111,(R (R Z1627 u16 16) u160 160),(R (R Z1627 u16 16) u160 160)⟩⟩,⟨⟨Z554,Z2043,(R Z3917 u72 72),Z554⟩,⟨(R u82 Z1121 82),Z2488,(R Z4040 u109 109),(R u82 Z1121 82)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2904,(R Z4158 u117 117),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u98 Z1736 98),(R u63 Z3138 63),(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1837 98),(R Z3226 u128 128),(R u65 Z126 65)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z2158 98),(R Z3945 u78 78),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1190,Z2647,(R Z4067 u96 96),Z1190⟩,⟨Z1479,(R Z2964 u123 123),Z1479,Z1479⟩⟩,⟨⟨Z283,(R u98 Z1943 98),(R (R u63 Z3247 63) u191 191),Z283⟩,⟨(R u115 Z961 115),(R (R Z2222 u111 111) u123 123),Z3992,(R u115 Z961 115)⟩,⟨Z1274,Z2753,Z4100,Z1274⟩,⟨Z1510,(R u63 Z3019 63),Z1510,Z1510⟩⟩,⟨⟨(R u65 Z446 65),Z2000,(R Z3901 u72 72),(R u65 Z446 65)⟩,⟨Z1063,Z2339,(R Z4024 u109 109),Z1063⟩,⟨Z1350,(R u127 Z2840 127),Z4123,Z1350⟩,⟨(R (R Z1631 u16 16) u160 160),(R (R Z3118 u123 123) u128 128),(R (R Z1631 u16 16) u160 160),(R (R Z1631 u16 16) u160 160)⟩⟩,⟨⟨Z558,(R Z2060 u72 72),(R Z3923 u76 76),Z558⟩,⟨(R Z1153 u151 151),(R u98 (R u82 Z2586 82) 98),Z4047,(R Z1153 u151 151)⟩,⟨Z1400,(R Z2910 u128 128),Z4162,Z1400⟩,⟨(R u98 Z1742 98),(R u127 Z3154 127),(R u98 Z1742 98),(R u98 Z1742 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u115 Z1780 115),(R Z3199 u190 190),(R u65 Z25 65)⟩,⟨(R u79 Z656 79),Z2094,(R Z3929 u76 76),(R u79 Z656 79)⟩,⟨Z1161,(R u115 Z2630 115),Z4053,Z1161⟩,⟨Z1429,Z2944,Z4167,Z1429⟩⟩,⟨⟨Z139,Z1852,(R u63 Z3234 63),Z139⟩,⟨(R u82 Z909 82),(R Z2193 u171 171),(R (R Z3951 u78 78) u109 109),(R u82 Z909 82)⟩,⟨Z1215,(R u115 Z2682 115),(R Z4075 u96 96),Z1215⟩,⟨Z1491,Z2994,Z1491,Z1491⟩⟩,⟨⟨(R u79 Z341 79),(R Z1979 u167 167),(R u63 Z3268 63),(R u79 Z341 79)⟩,⟨(R u82 Z998 82),(R u112 Z2254 112),(R Z4008 u117 117),(R u82 Z998 82)⟩,⟨Z1286,Z2799,(R Z4109 u117 117),Z1286⟩,⟨(R (R Z1552 u78 78) u96 96),(R u63 Z3037 63),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩⟩,⟨⟨Z455,(R Z2010 u111 111),(R Z3907 u72 72),Z455⟩,⟨(R u82 Z1107 82),(R u63 Z2396 63),Z4032,(R u82 Z1107 82)⟩,⟨(R Z1367 u155 155),Z2859,(R Z4131 u109 109),(R Z1367 u155 155)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R u63 Z3125 63),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u115 Z1791 115),Z3209,(R u65 Z29 65)⟩,⟨(R u80 (R u79 Z752 79) 80),(R Z2115 u109 109),(R Z3936 u76 76),(R u80 (R u79 Z752 79) 80)⟩,⟨Z1171,(R u115 Z2639 115),Z4058,Z1171⟩,⟨(R (R Z1445 u76 76) u96 96),Z2957,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1903 u109 109) u117 117),(R u63 Z3239 63),(R u65 Z231 65)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2200,(R Z3958 u78 78),(R u82 (R Z916 u66 66) 82)⟩,⟨(R (R Z1234 u72 72) u96 96),Z2701,Z4080,(R (R Z1234 u72 72) u96 96)⟩,⟨(R Z1495 u95 95),Z3003,(R Z1495 u95 95),(R Z1495 u95 95)⟩⟩,⟨⟨Z345,Z1985,Z3632,Z345⟩,⟨(R u82 Z1010 82),(R u112 Z2266 112),Z4016,(R u82 Z1010 82)⟩,⟨(R u82 Z1325 82),(R u63 Z2808 63),Z4113,(R u82 Z1325 82)⟩,⟨(R u63 Z1566 63),(R Z3094 u188 188),(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩,⟨⟨Z522,(R u112 Z2039 112),(R Z3914 u72 72),Z522⟩,⟨(R u82 Z1115 82),(R u112 (R u80 Z2476 80) 112),Z4037,(R u82 Z1115 82)⟩,⟨Z1381,(R Z2884 u184 184),Z4148,Z1381⟩,⟨(R u98 Z1731 98),(R u63 Z3135 63),(R u98 Z1731 98),(R u98 Z1731 98)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u98 Z1827 98),Z3222,(R (R u65 Z34 65) u66 66)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z2151 98),(R Z3942 u78 78),(R u82 (R u65 Z859 65) 82)⟩,⟨(R Z1180 u95 95),(R (R u115 Z2644 115) u123 123),Z4063,(R Z1180 u95 95)⟩,⟨(R Z1471 u157 157),(R Z2961 u123 123),(R Z1471 u157 157),(R Z1471 u157 157)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1936 98),(R u63 Z3244 63),(R u65 Z238 65)⟩,⟨Z951,(R Z2218 u111 111),Z3984,Z951⟩,⟨Z1265,(R Z2721 u181 181),(R Z4094 u117 117),Z1265⟩,⟨Z1500,Z3015,Z1500,Z1500⟩⟩,⟨⟨(R u65 Z437 65),Z1991,(R (R Z3896 u72 72) u78 78),(R u65 Z437 65)⟩,⟨Z1051,(R Z2300 u173 173),Z4021,Z1051⟩,⟨(R u82 Z1332 82),(R u63 Z2821 63),Z4120,(R u82 Z1332 82)⟩,⟨(R Z1628 u160 160),Z3112,(R Z1628 u160 160),(R Z1628 u160 160)⟩⟩,⟨⟨(R u79 Z555 79),(R u112 Z2045 112),(R (R Z3918 u76 76) u78 78),(R u79 Z555 79)⟩,⟨Z1126,(R Z2539 u117 117),Z4043,Z1126⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z2906 u128 128),(R Z4159 u117 117),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u98 Z1737 98),(R u63 Z3139 63),(R u98 Z1737 98),(R u98 Z1737 98)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z1838 98),(R Z3227 u128 128),(R u65 Z127 65)⟩,⟨(R u82 Z902 82),(R u98 Z2160 98),(R (R Z3946 u78 78) u96 96),(R u82 Z902 82)⟩,⟨Z1191,(R u115 Z2678 115),(R Z4068 u96 96),Z1191⟩,⟨Z1480,Z2965,Z1480,Z1480⟩⟩,⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),(R u98 Z1948 98),(R u127 Z3254 127),(R (R (R Z295 u66 66) u72 72) u78 78)⟩,⟨(R u115 Z962 115),Z2223,Z3994,(R u115 Z962 115)⟩,⟨Z1277,Z2755,Z4102,Z1277⟩,⟨Z1516,(R u63 Z3024 63),Z1516,Z1516⟩⟩,⟨⟨(R u65 Z447 65),(R Z2005 u111 111),(R Z3902 u72 72),(R u65 Z447 65)⟩,⟨(R Z1071 u117 117),(R u112 Z2367 112),Z4027,(R Z1071 u117 117)⟩,⟨(R Z1363 u155 155),(R u127 Z2841 127),(R Z4126 u109 109),(R Z1363 u155 155)⟩,⟨(R (R Z1632 u16 16) u160 160),(R (R Z3119 u123 123) u128 128),(R (R Z1632 u16 16) u160 160),(R (R Z1632 u16 16) u160 160)⟩⟩,⟨⟨(R Z562 u76 76),Z2064,(R Z3924 u76 76),(R Z562 u76 76)⟩,⟨(R Z1154 u151 151),(R u98 (R u82 Z2587 82) 98),Z4048,(R Z1154 u151 151)⟩,⟨Z1401,Z2912,Z4163,Z1401⟩,⟨(R u98 (R Z1745 u66 66) 98),(R u127 Z3163 127),(R u98 (R Z1745 u66 66) 98),(R u98 (R Z1745 u66 66) 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u115 Z1782 115),(R Z3200 u190 190),(R u65 Z26 65)⟩,⟨(R u79 Z658 79),Z2106,(R (R Z3930 u76 76) u109 109),(R u79 Z658 79)⟩,⟨Z1162,(R u115 Z2632 115),Z4054,Z1162⟩,⟨(R (R Z1441 u76 76) u96 96),Z2948,(R (R Z1441 u76 76) u96 96),(R (R Z1441 u76 76) u96 96)⟩⟩,⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),Z1866,(R u63 Z3235 63),(R (R (R Z188 u66 66) u72 72) u76 76)⟩,⟨(R u82 Z910 82),(R Z2195 u171 171),(R Z3954 u78 78),(R u82 Z910 82)⟩,⟨(R (R Z1229 u72 72) u96 96),Z2690,(R Z4076 u96 96),(R (R Z1229 u72 72) u96 96)⟩,⟨Z1492,Z2995,Z1492,Z1492⟩⟩,⟨⟨Z342,(R Z1982 u167 167),(R u63 Z3269 63),Z342⟩,⟨(R u82 Z1000 82),(R u112 Z2255 112),Z4010,(R u82 Z1000 82)⟩,⟨(R u82 Z1316 82),(R Z2802 u117 117),Z4110,(R u82 Z1316 82)⟩,⟨(R u63 Z1557 63),Z3071,(R u63 Z1557 63),(R u63 Z1557 63)⟩⟩,⟨⟨(R (R (R Z506 u66 66) u76 76) u78 78),Z2011,(R (R Z3908 u72 72) u109 109),(R (R (R Z506 u66 66) u76 76) u78 78)⟩,⟨(R u82 Z1109 82),(R u63 Z2399 63),Z4033,(R u82 Z1109 82)⟩,⟨Z1369,(R Z2880 u184 184),(R Z4132 u109 109),Z1369⟩,⟨(R u98 (R u65 Z1695 65) 98),(R u63 Z3126 63),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u115 Z1792 115),Z3211,(R u65 Z30 65)⟩,⟨(R u80 (R u79 Z755 79) 80),(R Z2116 u109 109),(R Z3937 u76 76),(R u80 (R u79 Z755 79) 80)⟩,⟨(R Z1176 u95 95),(R (R u115 Z2641 115) u123 123),(R Z4060 u117 117),(R Z1176 u95 95)⟩,⟨(R (R Z1446 u76 76) u96 96),Z2958,(R (R Z1446 u76 76) u96 96),(R (R Z1446 u76 76) u96 96)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1904 u109 109) u117 117),(R u63 Z3240 63),(R u65 Z232 65)⟩,⟨Z917,Z2205,(R Z3959 u78 78),Z917⟩,⟨Z1235,Z2703,Z4082,Z1235⟩,⟨(R Z1496 u95 95),Z3004,(R Z1496 u95 95),(R Z1496 u95 95)⟩⟩,⟨⟨(R u79 Z346 79),Z1987,Z3697,(R u79 Z346 79)⟩,⟨(R u82 Z1011 82),(R Z2273 u76 76),Z4017,(R u82 Z1011 82)⟩,⟨(R u82 Z1328 82),(R u63 Z2814 63),(R Z4114 u109 109),(R u82 Z1328 82)⟩,⟨(R u63 Z1568 63),(R Z3095 u188 188),(R u63 Z1568 63),(R u63 Z1568 63)⟩⟩,⟨⟨(R u79 Z550 79),Z2040,(R Z3915 u72 72),(R u79 Z550 79)⟩,⟨(R u82 Z1119 82),(R u112 (R u80 Z2479 80) 112),Z4038,(R u82 Z1119 82)⟩,⟨(R Z1388 u95 95),Z2895,Z4150,(R Z1388 u95 95)⟩,⟨(R u98 Z1732 98),(R u63 Z3136 63),(R u98 Z1732 98),(R u98 Z1732 98)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u98 Z1828 98),(R Z3224 u128 128),(R u65 Z115 65)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z2154 98),(R Z3943 u78 78),(R u82 (R u65 Z862 65) 82)⟩,⟨(R Z1181 u95 95),(R (R u115 Z2645 115) u123 123),Z4064,(R Z1181 u95 95)⟩,⟨(R Z1473 u157 157),(R Z2962 u123 123),(R Z1473 u157 157),(R Z1473 u157 157)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1937 98),(R u63 Z3245 63),(R u65 Z239 65)⟩,⟨(R u115 Z952 115),(R (R Z2219 u111 111) u123 123),Z3986,(R u115 Z952 115)⟩,⟨Z1268,(R Z2724 u181 181),Z4096,Z1268⟩,⟨Z1503,Z3016,Z1503,Z1503⟩⟩,⟨⟨(R u65 Z440 65),Z1996,(R Z3899 u72 72),(R u65 Z440 65)⟩,⟨Z1052,(R Z2302 u173 173),Z4022,Z1052⟩,⟨Z1337,(R u63 Z2826 63),Z4121,Z1337⟩,⟨(R (R Z1629 u16 16) u160 160),Z3113,(R (R Z1629 u16 16) u160 160),(R (R Z1629 u16 16) u160 160)⟩⟩,⟨⟨(R u79 Z556 79),(R u112 Z2051 112),(R Z3921 u76 76),(R u79 Z556 79)⟩,⟨Z1129,(R u98 (R u82 Z2577 82) 98),(R Z4045 u117 117),Z1129⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z2907 u128 128),(R Z4160 u117 117),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u98 Z1739 98),(R u63 Z3140 63),(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z1839 98),(R Z3229 u128 128),(R u65 Z128 65)⟩,⟨(R u82 Z903 82),Z2166,(R Z3948 u78 78),(R u82 Z903 82)⟩,⟨Z1192,(R u115 Z2679 115),(R (R Z4069 u96 96) u109 109),Z1192⟩,⟨Z1481,Z2966,Z1481,Z1481⟩⟩,⟨⟨Z300,(R u98 Z1949 98),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128),Z300⟩,⟨(R u115 Z963 115),Z2233,Z3996,(R u115 Z963 115)⟩,⟨Z1280,Z2793,Z4103,Z1280⟩,⟨Z1533,(R u63 Z3025 63),Z1533,Z1533⟩⟩,⟨⟨(R u65 Z449 65),(R Z2006 u111 111),(R (R Z3903 u72 72) u96 96),(R u65 Z449 65)⟩,⟨(R Z1072 u117 117),(R u112 Z2369 112),(R Z4029 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1364 u155 155),(R u127 (R u115 Z2849 115) 127),(R (R Z4128 u109 109) u117 117),(R Z1364 u155 155)⟩,⟨(R u34 (R u1 Z1668 1) 34),(R (R Z3120 u123 123) u128 128),(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨Z618,Z2076,(R (R Z3925 u76 76) u96 96),Z618⟩,⟨(R Z1155 u151 151),(R u115 Z2621 115),Z4049,(R Z1155 u151 151)⟩,⟨Z1404,(R Z2933 u185 185),Z4164,Z1404⟩,⟨Z1746,(R (R Z3175 u109 109) u117 117),Z1746,Z1746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u115 Z1789 115),(R Z3201 u190 190),(R u65 Z27 65)⟩,⟨(R (R Z669 u78 78) u109 109),(R Z2111 u109 109),(R Z3933 u76 76),(R (R Z669 u78 78) u109 109)⟩,⟨Z1165,(R u115 Z2633 115),(R Z4055 u109 109),Z1165⟩,⟨(R (R Z1443 u76 76) u96 96),Z2955,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩⟩,⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),Z1882,(R u63 Z3236 63),(R (R (R Z193 u66 66) u72 72) u76 76)⟩,⟨(R u82 Z912 82),(R Z2196 u171 171),(R (R Z3956 u78 78) u117 117),(R u82 Z912 82)⟩,⟨(R (R Z1232 u72 72) u96 96),Z2691,(R Z4077 u96 96),(R (R Z1232 u72 72) u96 96)⟩,⟨Z1493,Z2997,Z1493,Z1493⟩⟩,⟨⟨(R u79 Z343 79),(R Z1983 u167 167),(R u63 Z3271 63),(R u79 Z343 79)⟩,⟨(R u82 Z1007 82),Z2257,Z4012,(R u82 Z1007 82)⟩,⟨(R u82 Z1319 82),(R Z2804 u117 117),Z4111,(R u82 Z1319 82)⟩,⟨(R u63 Z1560 63),Z3075,(R u63 Z1560 63),(R u63 Z1560 63)⟩⟩,⟨⟨(R (R (R Z511 u66 66) u76 76) u78 78),Z2018,(R Z3911 u72 72),(R (R (R Z511 u66 66) u76 76) u78 78)⟩,⟨(R u82 Z1113 82),(R u112 Z2472 112),Z4034,(R u82 Z1113 82)⟩,⟨Z1370,(R Z2882 u184 184),(R Z4144 u117 117),Z1370⟩,⟨(R u34 (R Z1729 u2 2) 34),(R u63 Z3127 63),(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1794,Z3220,(R u65 Z31 65)⟩,⟨(R u79 Z761 79),(R u98 Z2145 98),(R Z3938 u76 76),(R u79 Z761 79)⟩,⟨(R Z1177 u95 95),(R (R u115 Z2642 115) u123 123),Z4061,(R Z1177 u95 95)⟩,⟨Z1447,(R Z2959 u123 123),Z1447,Z1447⟩⟩,⟨⟨(R u65 Z233 65),Z1905,(R u63 Z3241 63),(R u65 Z233 65)⟩,⟨Z948,Z2211,(R Z3960 u78 78),Z948⟩,⟨Z1248,Z2706,(R Z4084 u109 109),Z1248⟩,⟨(R Z1497 u95 95),Z3007,(R Z1497 u95 95),(R Z1497 u95 95)⟩⟩,⟨⟨(R Z349 u72 72),Z1988,Z3866,(R Z349 u72 72)⟩,⟨Z1023,(R Z2297 u173 173),Z4018,Z1023⟩,⟨(R u82 Z1329 82),(R u63 Z2815 63),Z4117,(R u82 Z1329 82)⟩,⟨(R u63 Z1571 63),(R Z3096 u188 188),(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩,⟨⟨(R u79 Z551 79),(R u112 Z2042 112),(R Z3916 u72 72),(R u79 Z551 79)⟩,⟨(R u82 Z1120 82),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z4039,(R u82 Z1120 82)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2897,Z4152,(R (R Z1389 u95 95) u123 123)⟩,⟨(R u98 Z1735 98),(R u63 Z3137 63),(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 Z1836 98),(R Z3225 u128 128),(R u65 Z125 65)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z2157 98),(R Z3944 u78 78),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1182,(R (R u115 Z2646 115) u123 123),(R Z4066 u96 96),Z1182⟩,⟨Z1478,Z2963,Z1478,Z1478⟩⟩,⟨⟨Z244,(R u98 Z1942 98),(R u63 Z3246 63),Z244⟩,⟨Z960,(R (R Z2221 u111 111) u123 123),(R Z3988 u96 96),Z960⟩,⟨Z1273,(R Z2726 u181 181),Z4098,Z1273⟩,⟨Z1504,Z3017,Z1504,Z1504⟩⟩,⟨⟨(R u65 Z443 65),Z1997,(R Z3900 u72 72),(R u65 Z443 65)⟩,⟨Z1057,Z2329,Z4023,Z1057⟩,⟨Z1341,(R u127 (R u115 Z2837 115) 127),Z4122,Z1341⟩,⟨(R (R Z1630 u16 16) u160 160),Z3117,(R (R Z1630 u16 16) u160 160),(R (R Z1630 u16 16) u160 160)⟩⟩,⟨⟨(R u79 Z557 79),(R u112 Z2054 112),(R Z3922 u76 76),(R u79 Z557 79)⟩,⟨(R Z1151 u151 151),(R u98 (R u82 Z2583 82) 98),Z4046,(R Z1151 u151 151)⟩,⟨Z1394,(R Z2909 u128 128),(R Z4161 u117 117),Z1394⟩,⟨(R u98 Z1740 98),(R u127 Z3151 127),(R u98 Z1740 98),(R u98 Z1740 98)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u98 Z1840 98),(R u63 Z3232 63),(R u65 Z129 65)⟩,⟨(R u82 Z906 82),Z2170,(R Z3949 u78 78),(R u82 Z906 82)⟩,⟨Z1202,(R u115 Z2680 115),(R Z4072 u96 96),Z1202⟩,⟨Z1482,Z2977,Z1482,Z1482⟩⟩,⟨⟨Z310,Z1955,(R u63 Z3265 63),Z310⟩,⟨Z964,(R u112 Z2250 112),(R Z3998 u109 109),Z964⟩,⟨Z1282,Z2794,(R Z4104 u109 109),Z1282⟩,⟨Z1535,(R u63 Z3030 63),Z1535,Z1535⟩⟩,⟨⟨(R u65 Z450 65),(R Z2008 u111 111),(R Z3905 u72 72),(R u65 Z450 65)⟩,⟨(R Z1074 u117 117),(R (R Z2380 u78 78) u109 109),Z4030,(R Z1074 u117 117)⟩,⟨(R Z1365 u155 155),(R u127 (R u115 Z2850 115) 127),(R Z4129 u109 109),(R Z1365 u155 155)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R Z3122 u123 123) u128 128),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩⟩,⟨⟨Z625,Z2088,(R Z3927 u76 76),Z625⟩,⟨Z1156,(R u115 Z2623 115),(R Z4050 u96 96),Z1156⟩,⟨Z1413,(R Z2935 u185 185),Z4165,Z1413⟩,⟨Z1777,Z3177,Z1777,Z1777⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
