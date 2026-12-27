import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2554648 : Store4 := (node (node (node (node (node (lf 90119) (lf 15906250925) (lf 8855446076609772716176) (lf 1056891)) (node (lf 113811198713999) (lf 12148170901) (lf 4501428942933745877066) (lf 3187075)) (node (lf 7969714099905612644488) (lf 12685107381) (lf 128108608643239) (lf 12483584058)) (node (lf 1384611) (lf 50033081278475) (lf 1990771) (lf 133054732320846))) (node (node (lf 10134610055) (lf 96768768688270) (lf 16443416787) (lf 1056865)) (node (lf 97316510998665) (lf 100617327796375) (lf 14832803997) (lf 136349106503696)) (node (lf 1286173) (lf 8657543225) (lf 136904835670185) (lf 11677491246)) (node (lf 100617059377319) (lf 14832771277) (lf 2007157) (lf 16643981402))) (node (node (lf 1138699) (lf 132503030800529) (lf 53332287348809) (lf 3162411)) (node (lf 10403111059) (lf 101717107875993) (lf 4722803383716721328160) (lf 10940022812)) (node (lf 1318945) (lf 1876181) (lf 1639370194458083372) (lf 123157516910646)) (node (lf 15637749927) (lf 114912858267791) (lf 1990887) (lf 133057014022256))) (node (node (lf 112710479126669) (lf 133603213631667) (lf 123709622509721) (lf 3211609)) (node (lf 47830836387863) (lf 846779546229620890) (lf 827491) (lf 12482723870)) (node (lf 6509830161) (lf 5436416071) (lf 62129856913489) (lf 133053390143546)) (node (lf 12550791339) (lf 123709085573321) (lf 16712016089) (lf 12550791339)))) (node (node (node (lf 1204359) (lf 1433647) (lf 118211795902611) (lf 1007727)) (node (lf 927820697673220230) (lf 16443187381) (lf 4501428942383386017818) (lf 9663922192)) (node (lf 7969822190145161560200) (lf 12685058205) (lf 15503777959) (lf 737315)) (node (lf 1482921) (lf 13893197963) (lf 64329148424243) (lf 14362124374))) (node (node (lf 13355901063) (lf 3288719377) (lf 14832803989) (lf 3293443)) (node (lf 6493974569610265067656) (lf 1515577) (lf 6510338135) (lf 100065759117336)) (node (lf 86322065875085) (lf 576494841190809632) (lf 9150634525732254580904) (lf 123156980039726)) (node (lf 100617059360903) (lf 15906480269) (lf 13724918087123332661300) (lf 133055940280416))) (node (node (lf 13624254603) (lf 1080961229026295952) (lf 66526426882073) (lf 3162419)) (node (lf 14161436819) (lf 1116994424628740264) (lf 123709890896033) (lf 113260167282716)) (node (lf 53328528793629) (lf 98530627489893313900199942) (lf 1941709) (lf 131953610063926)) (node (lf 12416524425) (lf 114363102445710) (lf 1892535) (lf 12416524425))) (node (node (lf 918828892453707914) (lf 8929043885775664726162) (lf 136904298930389) (lf 3162467)) (node (lf 47832447049751) (lf 846779546229620890) (lf 1908965) (lf 737310)) (node (lf 123705863905425) (lf 7047159881) (lf 4722875450107926216752) (lf 737347)) (node (lf 1417261) (lf 123709085573265) (lf 8255332411) (lf 1417261)))) (node (node (node (lf 1335443) (lf 4058562945784431853582) (lf 5973385299) (lf 909375)) (node (lf 1187857) (lf 1499191) (lf 53332555816989) (lf 113259361976336)) (node (lf 50031738724379) (lf 516151) (lf 62129454243913) (lf 16107044899)) (node (lf 1876149) (lf 6241787981) (lf 549502933931802674) (lf 133055269191766))) (node (node (lf 9740205152083657170950) (lf 7583703081) (lf 423386749323591750) (lf 3178773)) (node (lf 7674638256168252850312) (lf 8120639543) (lf 6376087631) (lf 10201284632)) (node (lf 121506840682637) (lf 680003) (lf 15906463915) (lf 131953073193006)) (node (lf 8486322021408760414342) (lf 61028331806791) (lf 16712114389) (lf 16108003440))) (node (node (lf 11476885643) (lf 63225878470707) (lf 103971162662587912732344344) (lf 3178821)) (node (lf 99516071190675) (lf 67624059232307) (lf 123709823778976) (lf 15369207836)) (node (lf 2214846481) (lf 113812943986823) (lf 7584211047) (lf 113262180548666)) (node (lf 1400875) (lf 53331750412305) (lf 66528305946681) (lf 1400875))) (node (node (lf 43433863553039) (lf 3557187605) (lf 123709622395033) (lf 3211631)) (node (lf 118207768879239) (lf 4094124077) (lf 57731273252903) (lf 16107044894)) (node (lf 352291) (lf 13490512009) (lf 132507057856689) (lf 16241279043)) (node (lf 3288702989) (lf 132505178579089) (lf 16443482301) (lf 3288702989)))) (node (node (node (lf 4765048839) (lf 97318524477583) (lf 7852466261) (lf 8658034785)) (node (lf 97316511015053) (lf 279253966913847318) (lf 123709890928797) (lf 15369109520)) (node (lf 85772310036618) (lf 4228309039) (lf 132506789404841) (lf 16643981347)) (node (lf 56628540153895) (lf 14027432139) (lf 16443662515) (lf 1876058))) (node (node (lf 92919001391241) (lf 97318524493969) (lf 14564384967) (lf 3260709)) (node (lf 5570453523) (lf 8120639529) (lf 6375989279) (lf 131951596797976)) (node (lf 8117414157133615939732) (lf 1745097) (lf 129757540335786) (lf 12214362166)) (node (lf 3825606697) (lf 4058707078566841466894) (lf 2040051) (lf 16644874360))) (node (node (lf 42333143965709) (lf 102816485367955) (lf 136903762043093) (lf 3342661)) (node (lf 954862087250813074) (lf 4501284809600976371738) (lf 13060754226330580041762) (lf 136349911810076)) (node (lf 2214830097) (lf 127007486173319) (lf 7449927727) (lf 12483076154)) (node (lf 11745468587) (lf 62128917192721) (lf 576527280542253112) (lf 11745468587))) (node (node (lf 96216999387275) (lf 7852204085) (lf 9150562459341049888920) (lf 3178869)) (node (lf 3246879176145877778440) (lf 4094074909) (lf 495453140528414758) (lf 11678277678)) (node (lf 1400995) (lf 15638143177) (lf 132506990739632) (lf 123159127523406)) (node (lf 11611234445) (lf 132506252353681) (lf 16376365244) (lf 11611234445))))) (node (node (node (node (lf 155655) (lf 15906349229) (lf 1728595) (lf 1056879)) (node (lf 113811198697611) (lf 16443154611) (lf 3468402267056396386330) (lf 3219847)) (node (lf 7969822190145161576596) (lf 103916399599773) (lf 15504007367) (lf 13825761358)) (node (lf 1417379) (lf 12175202411205714526218) (lf 67627817787475) (lf 136353267253326))) (node (node (lf 11208351879) (lf 96768768655502) (lf 14832836821) (lf 3162371)) (node (lf 114910844559501) (lf 12282388647) (lf 14832738461) (lf 85772107743256)) (node (lf 3394471143134332141588) (lf 279256166004293664) (lf 9150666052579048063176) (lf 113261375242286)) (node (lf 96218610196615) (lf 15906513101) (lf 66528306159701) (lf 15369764960))) (node (node (lf 2885787659) (lf 797232803100295312) (lf 66526963769431) (lf 3244331)) (node (lf 12013723795) (lf 136901614297257) (lf 4722803383716452892704) (lf 95667980976156)) (node (lf 18144022470681) (lf 125358554317000) (lf 1974509) (lf 12214640694)) (node (lf 12416589993) (lf 113813078204559) (lf 1990871) (lf 136355548954736))) (node (node (lf 774704907479523466) (lf 133603213598867) (lf 136903762043081) (lf 3277145)) (node (lf 47832447000599) (lf 103366643826858) (lf 860261) (lf 548894)) (node (lf 88521223381137) (lf 5973286983) (lf 62129856913457) (lf 136351925076026)) (node (lf 11745452171) (lf 132505178595529) (lf 136905641238745) (lf 11745452171)))) (node (node (node (lf 1335431) (lf 61026184060971) (lf 117661972979858) (lf 1007711)) (node (lf 927837190414786698) (lf 16443220149) (lf 1810525) (lf 95667175669776)) (node (lf 1269787) (lf 12684992669) (lf 1044962122311188646) (lf 1335386)) (node (lf 1876137) (lf 113263389532298) (lf 67627683438643) (lf 15369683030))) (node (node (lf 13356032135) (lf 7583703087) (lf 16443416725) (lf 3350935)) (node (lf 7674566190327676371080) (lf 3825655861) (lf 6510338127) (lf 102264782405656)) (node (lf 103914386186389) (lf 576494840922374176) (lf 9150666052578913616040) (lf 11677769774)) (node (lf 127005875364007) (lf 8707854109071898132620) (lf 16712114419) (lf 136354475212896))) (node (node (lf 10403045515) (lf 1080961228892078224) (lf 66526963769429) (lf 3277107)) (node (lf 7748434236364146507923) (lf 1116994424494424216) (lf 123709622460577) (lf 117658213859356)) (node (lf 18144022437905) (lf 98531217785703672605851654) (lf 1941677) (lf 133053121708086)) (node (lf 15637881001) (lf 113813011087502) (lf 1761463) (lf 15637881001))) (node (node (lf 1171471) (lf 8929061900174174208146) (lf 123709622493337) (lf 3228003)) (node (lf 100615582834835) (lf 102816283967642) (lf 1941733) (lf 15033171998)) (node (lf 88521156264080) (lf 14027399367) (lf 4722875450107926020144) (lf 15033172035)) (node (lf 3288703019) (lf 132505178595473) (lf 8255135803) (lf 3288703019)))) (node (node (node (lf 89070240874630) (lf 4058562945784431820814) (lf 6241820755) (lf 778303)) (node (lf 1771031555610981269512) (lf 30239992635415) (lf 51133398294557) (lf 117657408552976)) (node (lf 50031738740763) (lf 516143) (lf 66528037642281) (lf 16107462768)) (node (lf 1026919682631073954) (lf 7315529805) (lf 549502383035138098) (lf 136353804124246))) (node (node (lf 84122371432583) (lf 7583703057) (lf 423386749323591702) (lf 3178789)) (node (lf 7674638256168252833928) (lf 66524279136297) (lf 6376087583) (lf 123155503644696)) (node (lf 121506572181645) (lf 811075) (lf 15235375275) (lf 133052584837166)) (node (lf 8486322024707295297670) (lf 61028197556295) (lf 16712114357) (lf 16241279077))) (node (node (lf 13624369291) (lf 63225610002451) (lf 103972048106303450790821912) (lf 3195205)) (node (lf 117108257235091) (lf 4501284810151336230954) (lf 123709555343520) (lf 126454307012636)) (node (lf 53328528793617) (lf 118210990497927) (lf 7584211023) (lf 117660227125306)) (node (lf 10994466657705893576714) (lf 62127843434513) (lf 66527500640313) (lf 10994466657705893576714))) (node (node (lf 25840603750411) (lf 7852171315) (lf 136904298930329) (lf 3244399)) (node (lf 963870385950048390) (lf 4094124061) (lf 61029808365639) (lf 16241279006)) (node (lf 417827) (lf 14564335817) (lf 132507057660081) (lf 16643981379)) (node (lf 7315365933) (lf 132506252353737) (lf 15906611389) (lf 7315365933)))) (node (node (node (lf 9597689991) (lf 792729753094504590) (lf 5973385237) (lf 1056889)) (node (lf 97316511015049) (lf 279253416822489110) (lf 15101305037) (lf 126453501706256)) (node (lf 102265051635858) (lf 4228309023) (lf 136905372803273) (lf 16644333688)) (node (lf 56628540203047) (lf 14832738507) (lf 134706483716275) (lf 15435874394))) (node (node (lf 110511187435657) (lf 132503030849705) (lf 972895731106496662) (lf 3309861)) (node (lf 10134659219) (lf 8120639513) (lf 1843297) (lf 133051108442136)) (node (lf 8117414157133615939724) (lf 1876169) (lf 15839346858) (lf 113261912113206)) (node (lf 11879653543) (lf 4058707078016750108686) (lf 2040039) (lf 131956831289446))) (node (node (lf 86321394720907) (lf 133603213615283) (lf 119311441764505) (lf 3162439)) (node (lf 954862087519248530) (lf 103916399648939) (lf 13060808269526108487714) (lf 1335326)) (node (lf 6509830173) (lf 1035941177416278150) (lf 7449731119) (lf 15369453626)) (node (lf 102815948431499) (lf 123709085573325) (lf 576527279736946744) (lf 102815948431499))) (node (node (lf 113809185431691) (lf 7852236853) (lf 67626206978131) (lf 3309941)) (node (lf 88520954912905) (lf 4094009373) (lf 495453140528185382) (lf 12214255651)) (node (lf 1466531) (lf 8560262142083443769480) (lf 132506990543024) (lf 15369617486)) (node (lf 15906218155) (lf 8855446076609906966728) (lf 15839494332) (lf 15906218155))))) (node (node (node (node (lf 9518817198302440800262) (lf 15906218125) (lf 50033618231379) (lf 1056863)) (node (lf 113811198697607) (lf 12685090997) (lf 4501428942933745877018) (lf 83572547584016)) (node (lf 7969822186296669536392) (lf 12685107373) (lf 15504007335) (lf 14362001443)) (node (lf 1482915) (lf 13893214411) (lf 67627817787443) (lf 14362034262))) (node (node (lf 13355835527) (lf 96218677297294) (lf 16443449557) (lf 3187075)) (node (lf 97317584773257) (lf 12282388631) (lf 1008927826794610844) (lf 10200793112)) (node (lf 3394471143134332141580) (lf 576494841190875184) (lf 9150666052579048063144) (lf 117659421818926)) (node (lf 127005338443943) (lf 14027432077) (lf 66528306159669) (lf 126458870415456))) (node (node (lf 2885804043) (lf 1080961229026328744) (lf 53332287348761) (lf 3309867)) (node (lf 12013756563) (lf 136901614280857) (lf 123709890961617) (lf 100066027552796)) (node (lf 18144022470673) (lf 1630279) (lf 16175177933) (lf 15369420854)) (node (lf 11879653513) (lf 114363102478534) (lf 1990839) (lf 136355683172466))) (node (node (lf 918820095555379338) (lf 6863008549520194945170) (lf 119311441666201) (lf 3342681)) (node (lf 47830836371475) (lf 103366643826842) (lf 958565) (lf 13825064990)) (node (lf 123705863938201) (lf 5973352521) (lf 62129856716849) (lf 13825065027)) (node (lf 12550758539) (lf 114912858284177) (lf 1121530463204868280) (lf 12550758539)))) (node (node (node (lf 1204363) (lf 61026184060967) (lf 133055135768722) (lf 1007679)) (node (lf 927837190414786694) (lf 16443154581) (lf 53332555817045) (lf 100065222246416)) (node (lf 32437673631771) (lf 851282596235411612) (lf 1908841) (lf 15033720928)) (node (lf 1482925) (lf 1679437) (lf 549502933931933778) (lf 126458199326806))) (node (node (lf 7305658333200028598407) (lf 7583703085) (lf 9003002018649834406036) (lf 3211529)) (node (lf 7674638247921714299016) (lf 3825655849) (lf 6510338079) (lf 113259898847256)) (node (lf 121506572230805) (lf 581699) (lf 15906660555) (lf 15369355310)) (node (lf 127005338427527) (lf 1695823) (lf 16443662549) (lf 15436914790))) (node (node (lf 11476787339) (lf 1466419) (lf 66526963769417) (lf 3277117)) (node (lf 10182981059645553156114) (lf 1531963) (lf 123709823844560) (lf 10469720092)) (node (lf 2214846489) (lf 118211393167559) (lf 16175177933) (lf 136351656640566)) (node (lf 15637749897) (lf 1712209) (lf 1117025763931635894) (lf 15637749897))) (node (node (lf 25840603766799) (lf 8929061901273685835922) (lf 136903762026649) (lf 3309923)) (node (lf 118207768879251) (lf 1548349) (lf 2007269) (lf 1875998)) (node (lf 123156108116112) (lf 14564270279) (lf 4722875450107657584688) (lf 15435874371)) (node (lf 4094009387) (lf 132506252353741) (lf 16443613405) (lf 4094009387)))) (node (node (node (lf 4764803079) (lf 4058562945234340462606) (lf 7852433491) (lf 576527829895462974)) (node (lf 2951695242168969052172) (lf 279253966913945638) (lf 51133398229021) (lf 9664413712)) (node (lf 102814874558611) (lf 516127) (lf 136905372803303) (lf 16241279011)) (node (lf 1368103) (lf 5436448781) (lf 16443662563) (lf 15033172058))) (node (node (lf 92919001325703) (lf 97318524526737) (lf 423386749323493398) (lf 3195173)) (node (lf 1204243) (lf 66524279136281) (lf 6376054863) (lf 15369175064)) (node (lf 6936696433977169445004) (lf 11953940565911115726914) (lf 15839543498) (lf 136351119769646)) (node (lf 3288670247) (lf 4058707078566841499718) (lf 16443416757) (lf 16242221170))) (node (node (lf 13624500363) (lf 92487031319405306755432466) (lf 103972048137830297449857048) (lf 3260741)) (node (lf 99516339658901) (lf 4501284810151336230938) (lf 1013430876934635680) (lf 131951865233436)) (node (lf 6509830175) (lf 127008023109831) (lf 7584210991) (lf 12482986042)) (node (lf 10994520700901422022666) (lf 62128917192781) (lf 576527280542384216) (lf 10994520700901422022666))) (node (node (lf 25840603750407) (lf 4094107701) (lf 136903761928345) (lf 3285391)) (node (lf 1253401) (lf 33539064504349) (lf 61029808136231) (lf 16643981342)) (node (lf 811043) (lf 15638077641) (lf 132506789224625) (lf 117661569302606)) (node (lf 11879686315) (lf 123709085524113) (lf 16376496348) (lf 11879686315)))) (node (node (node (lf 11208302727) (lf 96768768688294) (lf 14564368595) (lf 8657969249)) (node (lf 97317584773263) (lf 12416639155) (lf 123709890863261) (lf 131951059927056)) (node (lf 102265051635850) (lf 4228243487) (lf 136905372803241) (lf 100067235512366)) (node (lf 56628003266567) (lf 15906480331) (lf 16309313715) (lf 16107044954))) (node (node (lf 110512261243017) (lf 132503030849681) (lf 1777753) (lf 3326245)) (node (lf 10403094675) (lf 101717107974297) (lf 4722803383716721393744) (lf 136349643374616)) (node (lf 8117414155484147122316) (lf 1745101) (lf 15168258218) (lf 117659958689846)) (node (lf 12416524455) (lf 114912858300615) (lf 2040023) (lf 133056342933606))) (node (node (lf 112709673787531) (lf 133602810945683) (lf 123709622509769) (lf 3293511)) (node (lf 1237015) (lf 103916399648923) (lf 16309346531) (lf 11677319198)) (node (lf 2214797329) (lf 1035945575462789254) (lf 13503521126143398363182) (lf 126456320278586)) (node (lf 12550774955) (lf 132505178595533) (lf 16712114409) (lf 12550774955))) (node (node (lf 96216999387271) (lf 12416622771) (lf 67626206978123) (lf 3342709)) (node (lf 101715631349909) (lf 11658617006051033448476) (lf 495452590436827174) (lf 12215148598)) (node (lf 1859747) (lf 1663051) (lf 132506722107568) (lf 126457662455886)) (node (lf 12685025453) (lf 8265082710607389065360) (lf 134156258083004) (lf 12685025453))))) (node (node (node (node (lf 1138823) (lf 8707709976289488486540) (lf 63228026216531) (lf 1056831)) (node (lf 783705509597364358) (lf 12416622741) (lf 4501428942933745811482) (lf 85771570872336)) (node (lf 7969822190145161576584) (lf 12685107357) (lf 127008828350631) (lf 14362632278)) (node (lf 1417385) (lf 113813212455051) (lf 64329148555315) (lf 123159664394326))) (node (node (lf 11208417415) (lf 1450033) (lf 16443482325) (lf 3285391)) (node (lf 114910844690577) (lf 828762948696850582) (lf 6510338139) (lf 95667712540696)) (node (lf 121506840682651) (lf 576494841190875168) (lf 8855486620552901755048) (lf 11677679662)) (node (lf 100616656707719) (lf 15906611405) (lf 13724904574675183108148) (lf 131956428636256))) (node (node (lf 5033517067) (lf 1080961229026328720) (lf 66526426882121) (lf 3326251)) (node (lf 14161240211) (lf 136901614182553) (lf 123709890961569) (lf 102265050841116)) (node (lf 2214846493) (lf 56630687948871) (lf 16175177901) (lf 126456051843126)) (node (lf 15637815465) (lf 114363102478478) (lf 1892567) (lf 15637815465))) (node (node (lf 918828891648401546) (lf 8929061901273753084066) (lf 136903762043033) (lf 3318163)) (node (lf 47830836371463) (lf 103366643761306) (lf 1876195) (lf 14362001438)) (node (lf 123705863938193) (lf 5436416009) (lf 4722875450107926216784) (lf 14362001475)) (node (lf 6862972516324592599178) (lf 132506252353743) (lf 8255332443) (lf 6862972516324592599178)))) (node (node (node (lf 1335435) (lf 4058562945784431853606) (lf 1744981) (lf 909407)) (node (lf 927837190347636870) (lf 9002857885867424759956) (lf 53332555817037) (lf 102264245534736)) (node (lf 50029859676187) (lf 516155) (lf 66528037642343) (lf 15436374118)) (node (lf 1876141) (lf 5436448843) (lf 549502933931933746) (lf 131955757547606))) (node (node (lf 40133852274697) (lf 3288670225) (lf 1761367) (lf 3293449)) (node (lf 7674638256168252850316) (lf 3825655833) (lf 6376087639) (lf 117657945423896)) (node (lf 121506572230797) (lf 614467) (lf 15906660523) (lf 126455514972206)) (node (lf 6715398561535624495238) (lf 61028331806795) (lf 16443662517) (lf 16107044965))) (node (node (lf 13624270987) (lf 63225878454323) (lf 66526963769369) (lf 3350935)) (node (lf 86321931657363) (lf 33539064487979) (lf 123709823844512) (lf 123155772080156)) (node (lf 53328528793625) (lf 127007486189767) (lf 16175177901) (lf 12482797626)) (node (lf 8560118009301034123400) (lf 62128917192783) (lf 2039929) (lf 8560118009301034123400))) (node (node (lf 43432789811215) (lf 4094074931) (lf 136904298930377) (lf 3244397)) (node (lf 100615582834823) (lf 4094124085) (lf 1892455) (lf 15435874334)) (node (lf 319523) (lf 15638012103) (lf 132507057856721) (lf 16107044931)) (node (lf 3020251149) (lf 123709085556881) (lf 16443613373) (lf 3020251149)))) (node (node (node (lf 4764917767) (lf 97318524510351) (lf 5704933397) (lf 8658034801)) (node (lf 88520417992845) (lf 279253966913945622) (lf 15101305045) (lf 123154966773776)) (node (lf 102814874558603) (lf 4228341815) (lf 132506789404873) (lf 16241680498)) (node (lf 30239724216359) (lf 7315628109) (lf 16443662547) (lf 827482))) (node (node (lf 110511187370119) (lf 132503030849709) (lf 423386199232135190) (lf 3227941)) (node (lf 3422740499) (lf 8120639541) (lf 6376054815) (lf 126454038577176)) (node (lf 8117288054694580748428) (lf 1679561) (lf 15839543466) (lf 102266795671606)) (node (lf 3825541159) (lf 4058707078566841499662) (lf 9150688575524852891828) (lf 16643981413))) (node (node (lf 7453250302387237781643) (lf 102816619602099) (lf 123709622509781) (lf 3293509)) (node (lf 117108525703317) (lf 4501284810151336165402) (lf 1859683) (lf 133051376877596)) (node (lf 2214830105) (lf 118211393151111) (lf 7449927759) (lf 123157785346106)) (node (lf 102816082665643) (lf 62128917192777) (lf 576527280542384184) (lf 102816082665643))) (node (node (lf 43433863667727) (lf 3825639445) (lf 9150593986187843240136) (lf 3309935)) (node (lf 3246879176145877778452) (lf 33539064438813) (lf 495453140528414790) (lf 11677319203)) (node (lf 1368227) (lf 14027399305) (lf 132506990739664) (lf 13825163342)) (node (lf 12684992683) (lf 132505178546321) (lf 16376496316) (lf 12684992683)))) (node (node (node (lf 13355786375) (lf 792729753094504590) (lf 14832804051) (lf 1056881)) (node (lf 114909770817679) (lf 12416639143) (lf 15101304989) (lf 133050571571216)) (node (lf 102264984453258) (lf 4094107697) (lf 132506789159081) (lf 102266258800686)) (node (lf 88859811084653856798556166) (lf 13758980237) (lf 1099011914909499570) (lf 16241279066))) (node (node (lf 900812294115631238) (lf 132503030833297) (lf 53332287348821) (lf 3162407)) (node (lf 12013707411) (lf 136901614297269) (lf 4722803383716721393696) (lf 10469228572)) (node (lf 8117414157133615890572) (lf 1876173) (lf 1941613) (lf 12214550582)) (node (lf 11342766217) (lf 114912858300559) (lf 2039991) (lf 136354877866086))) (node (node (lf 95118293082253) (lf 102816619585683) (lf 136904298930391) (lf 3342667)) (node (lf 30238650343447) (lf 103916399583387) (lf 1089997568963535010) (lf 12214255646)) (node (lf 6509830169) (lf 1646665) (lf 1974385) (lf 131953878499386)) (node (lf 102816082649227) (lf 114912858316945) (lf 16712114393) (lf 102816082649227))) (node (node (lf 113809185431687) (lf 12685058227) (lf 67626072694859) (lf 3252619)) (node (lf 6789122479188201341064) (lf 103916399665309) (lf 15638257891) (lf 12482723875)) (node (lf 10773348927599370633250) (lf 50033081294923) (lf 1085497268139327664) (lf 131955220676686)) (node (lf 11879686285) (lf 8855378520966094717072) (lf 134156258083004) (lf 11879686285))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f1e119822b0d15 0x1f262a885530ef9 0x155439780810d35 0xccc27b47cb8aa2) (w 0x5d427c47cd865a 0xdcc1a147cf82de 0xf2c1b583c68fa3 0x1f563e3856c8fa7)) (q (w 0x1f5e3dd85550e5d 0x1f5c2a885590e61 0x1f6603682108faf 0x13f23edc2290655) (w 0x143c3d547dd8336 0x13404347df8f4a 0x1f8e1ef83c68fc3 0x11941a147e58102))) (q (q (w 0x1fa6287872e8fcf 0x1fae18983110e39 0x1d723f6c4ad0985 0x18523f7c79b0226) (w 0xf6434d47f18bd6 0x154430a47f38f76 0xc4415882948feb 0x1fe61cc87d08fef)) (q (w 0xf941a147fb8792 0x19fc33743df87be 0x8922a0c5410c6e 0x66c107466f83c2) (w 0x1ffe1e6856c8ffb 0xcaa400c26105c5 0x124436a48038456 0xbcc36a48058f3a)))) (q (q (q (w 0x20261a283c8900f 0x202e36e81e10dc1 0x1f523fdc7fb0795 0x12b437447d58a1e) (w 0x12cc375480d894e 0x1a5a406c80d0f2a 0x15b2407c15502a2 0x174e19584c30ba6)) (q (w 0x20460bd82630025 0x83a324c6810c91 0x143c27d48138456 0x205e28785da902b) (w 0x20660fb81fb0bed 0x15da40dc5430aed 0x150c29a481d87ce 0x208618a8328903f))) (q (q (w 0x4a411c3e709a5 0xb0407f48258e0e 0x20a61878328904f 0x1302415c3f309a5) (w 0x12bc374482d895a 0xc5e18b86e0905f 0x1e52418c6210ead 0x1c2c00948338c42)) (q (w 0x1d5408a81170e17 0x1c363868012906b 0xd0a380c7010025 0x20de24d849707c2) (w 0xf1241cc4cf09a6 0xf6c268483b86aa 0x11c423583430936 0x125c1a1483d9072))))) (q (q (q (q (w 0x1f9a420c49b107f 0x20f43bb47e788b6 0x12d43c248438f32 0x3408d48458962) (w 0xf6c1a1411b823a 0x1b9425b8774823b 0x13b42fa4845908a 0xe8c2fa484789d6)) (q (w 0x4a424c3430b6e 0xac43c946fd8dfa 0x110c3a6484b8e7a 0x1eaa426c7410e7a) (w 0x192a427c7410562 0x189e31c82550c4e 0x192e3c587070325 0x17da383c6510669))) (q (q (w 0x1b92428c4eb09da 0x18f2429c6f10aa6 0x1964315c17f0c56 0x1b7a13bc33504ee) (w 0x144171463d8622 0x78410e485585ca 0x21660f0853a90af 0x14da2a0c54102fd)) (q (w 0xfcc420485b89ba 0x217e37686f110bb 0x1212430c61b0de9 0x186c3c94863880e) (w 0x188430d87aa90cb 0x21a61dc872290cf 0x21ae36e84b70e49 0xf241e2804f010d)))) (q (q (q (w 0x1c8c25c86dc90db 0x20be41786e690df 0x20bc25b84b30f09 0x21c60d58224905f) (w 0x21ce37785570dc9 0x1ef443ac4070f35 0x1d7417986d290ef 0x1b5c179876090f3)) (q (w 0xc5418986dc90f7 0x1bd425987a090fb 0x220618a832a90ff 0x36a441c6f90025) (w 0x4b605e8429025a 0x22163ba85570f19 0x36a381c7030025 0xc7410948878502))) (q (q (w 0x15e41ba85289113 0x95c171488b8af6 0xcec1a08476911b 0xdcc1bc857c911f) (w 0x224e029853a9123 0x225639284430e69 0x225e0fb82030a75 0xf2244cc0e30531)) (q (w 0x11242ec489b86b2 0x227e12882d4913b 0x159a450c3570791 0x70c12148a38a1e) (w 0x229e22785d8914b 0x1f02454c1cb06f5 0x1ef2455c78f0b86 0x1e42456c5c70b86)))))) (q (q (q (q (q (w 0x22b6456878d0b82 0x15f2457c6810c45 0x171c3c948b1877e 0x16f43c648b38f7e) (w 0x1e42459c8b30b76 0x1e4a45ac5b90b7a 0x22d43e288b78b86 0x1cf42e287909173)) (q (w 0x172c2e1874a9177 0x188c00248bb9176 0xdac1ae46238c4a 0x22f6126829a8c4b) (w 0x229a45fc3d90ad5 0x18941e348a7856a 0x89c19446258796 0x230e17683269183))) (q (q (w 0x892462c2270655 0x1af2463c17702f2 0x1c72464c2af0562 0x66c14c48cb8562) (w 0x233e1f18342919b 0x137a10ac19b0429 0x14f2468c17d09ce 0x235602888d380a6)) (q (w 0x235e026804f0a79 0x14da46cc2b10655 0x16842c748db8a86 0x237e179832691bb) (w 0xa52470c1e10441 0xbb42fc48e384a2 0x14c42fd48e58b42 0x23a62a185f491cf)))) (q (q (q (w 0x23ae3a085bf0f55 0x164a476c06b0421 0x14fc2b548ef84a2 0x16ec2dc84de91e3) (w 0x17142e484de91e7 0x23de21285b691eb 0xa5a47cc19b0425 0x23f615a88fb81be)) (q (w 0x23fe3f380ed0875 0x17d2480c251052d 0x882481c5fb0516 0x882482c1f703fa) (w 0x9c0d849078376 0x242611082250376 0x17ea485c3e30791 0x15da486c2ed0a7e))) (q (q (w 0xbb4194490f8a2e 0x244e21385fa9223 0x17e248ac3e70999 0xdbc0e749178b62) (w 0x8a434e437186e2 0x82411589198e62 0x24663e389189237 0x175a48ec605102d)) (q (w 0x1f1c2b5491f8b42 0x248e21183429243 0x1332492c18d0495 0x71c29449279082) (w 0xd0a494c5770af6 0xc32495c45708ba 0xf9c2bd492d83fa 0x24c62378342925f))))) (q (q (q (q (w 0xc32499c36d0685 0x61c123493584fe 0x9442c842498492 0x13ee28684fa926f) (w 0x47249cc50f0ad1 0xf9c1e2411d87c2 0x1445786509277 0x6040094651866a)) (q (w 0x22be1f983428303 0x15aa49ec26105d5 0xdcc267493f87a6 0xbb42fd494189a2) (w 0x251621285f49287 0x251e39184b50e49 0x130a4a4c5ab0be9 0xbcc414494b87b2))) (q (q (w 0x253e2dc8734929b 0x1c7439a88cb052d 0x254e036868c92a3 0x1614313c62702fd) (w 0x182c219458584e6 0x255624584be8c17 0x137a283c50711a1 0x218a26fc5c30b8e)) (q (w 0xe0432849578bd6 0x186c193437f86fe 0x133c0b383fe8703 0x194619e8339099a) (w 0x17524acc61f0c29 0x121a4adc50d0b42 0x11ac1a1495d8226 0x14342be495f88e2)))) (q (q (q (w 0xaec19585db044e 0x24c6234893092c3 0xb8a457c3ed115d 0x176a4b1c2830516) (w 0x8924b2c50f089e 0x12c1e34907920e 0x156c30a496780a6 0x25ae15d85da92d3)) (q (w 0x14d24b6c7d70c29 0x159a4b7c3850a92 0x159a288c51107ae 0x38c21a4971879e) (w 0x185c2a1873092e7 0x25de074843492eb 0x24f24b8c50f12e1 0x155c30a497983ca))) (q (q (w 0x1b0a4bec72f12f7 0xcd24bfc491060e 0x143c27b46598cb2 0x1cbc39887d71303) (w 0x23ee18d88fa9307 0x1cbc39887d71145 0x1cd429f8543079a 0x170c2dc835d078a)) (q (w 0x1cc42ab8970930b 0x25c639a85430a7e 0xb6c132800d03cd 0x7ec42085f904fe) (w 0x260a132c59f0a7a 0x1cb437c826509ae 0x12c44bb86dc84cb 0x1c8c2e18725068e))))))) (q (q (q (q (q (q (w 0x1c743978727130a 0x1bc43449878b8a 0x5a41e6868b0dba 0x262639184cf099a) (w 0x10f422486a7092e 0x1cd44b88729130e 0x170c39283470b72 0x261439185570962)) (q (w 0xed24b8c72f0e4e 0xf9c3918557068e 0x143c46585da876b 0x1cbc2a189858e62) (w 0x261e2dc87350b8a 0x73a4c5c3cd0acd 0x3f40b48193048e 0x133c291827f01f6))) (q (q (w 0x150c2a585f9085a 0x112439486a71082 0x167c4c3843d112a 0x25c4296872d0b5a) (w 0x1c9437c85c50366 0x3ee2dc87350b86 0x112439489890d4d 0xf1207ec43d112a)) (q (w 0x12fa123c345079a 0x941e2452382be 0xf3425e4025878e 0xf3c01287228df3) (w 0x1f5c2878567079a 0x1ca4397853f0e62 0x16e407d87350a86 0x19b426d898292e3)))) (q (q (q (w 0x195c1e48667068a 0xf54345833500fe 0x1c841e683d707b2 0x228c398872b0dee) (w 0x1cbc29f87310fae 0x1ca44b8838b0a86 0x1c207833d0b02 0x19b607d85b90e6a)) (q (w 0xd1c391898b0049 0x1cc43eb82650a1e 0x1c942e2872f0a7e 0x3ec2d685b90e6a) (w 0x9207dc66d0b86 0x150c07d426587ce 0x19b64c2872e81f7 0x1b7418d80e912a1))) (q (q (w 0x3ec296859f049a 0x170c39285c50e3a 0x3ee2e085ad0b72 0x3ee07d8975129d) (w 0x228e1e2802506b9 0x13324a7c3cf0ad5 0x38421a495188be 0xd0a4c1c6a712e3)) (q (w 0x3ee39680fb0a92 0x10c24c2c1130909 0xdf42404987868e 0x195c333867a931b) (w 0x9e44c7c3350b4e 0x159c2ea85db07aa 0x1446287861d0a22 0x1852291c4450a45))))) (q (q (q (q (w 0xf3c25e499190fa 0x265608982d69327 0x251c1a380fd130d 0xe9c1d188a30e46) (w 0x1cd4392872f073a 0x225428840fd8fae 0x1f5c29f872b0e42 0x144639787350e62)) (q (w 0x1444394898b0999 0xd0c207841d083e 0x1cc43eb850f01fa 0x100c29f85810e5a) (w 0x170c2e0872f01f6 0x150c2dc873512ea 0x3f60af84c281f7 0x14461e784a90979))) (q (q (w 0x4744a3c3851145 0x195c19a49758686 0xe1437c88a28caf 0x185c2ea46f98e46) (w 0x232c193498b8a1e 0x26660aa86dc932f 0x12f24cdc06f076d 0x1bc1dc499d8c32)) (q (w 0x25762f5895c933f 0x121a4d0c34709ed 0xe2a4d1c5eb0222 0x269629b853500aa) (w 0x16b44d3c4970be9 0x26ae30c87291353 0x26744d6c48b0be9 0x26c607d89a6935f)))) (q (q (q (w 0x26ce268842309a5 0x225439a85c50cd9 0x170c2dc89b10e52 0x26be1e689ae8cdb) (w 0x1cd44d88729112a 0x3ec2dc89290b86 0x17d2336c66d0e5a 0x22bc49449b19082)) (q (w 0x1cb407d89b0936b 0x26b428886f89363 0x24a2288c7310e4a 0x1ca444a8511135e) (w 0x1cb433683431362 0x16e439a85c301f6 0x168446585d68a23 0x171439787310a1e))) (q (q (w 0x21ac28885b90e6a 0xf341da466d8b86 0x1cbc396866d1252 0x14d41be85b90e4a) (w 0x170c43585110b2a 0x232c2ec43b581f6 0x16841da8729112a 0x16e439a85c50a22)) (q (w 0x1ca21dac5c310d6 0x18644d58731136a 0x16e439a83b50c2e 0x15da07dc0fb0e5a) (w 0x170407d43b58a2a 0x1446157832a81f7 0x19b61e683e90fa9 0x9aa37cc0bf110d)))))) (q (q (q (q (q (w 0x5dc0d7426b82f6 0x6ce0bb81b2835f 0x9a22dbc4ed0b6d 0x5e40f3426982f6) (w 0x6c60bb81b083cf 0x99a136c17b04d9 0x1f2c3e4426782f6 0x149627485248f97)) (q (w 0x14aa293c4e90a4d 0x13a4294452b89d2 0x221e27688f68a53 0x23d2479c17d11e5) (w 0x5f426f48f582fa 0x74e0b881d289bf 0xe0a2d3c4e50b4d 0x5c40ea4383865e))) (q (q (w 0x16a627285a883ab 0x67a12ac17304a9 0xcb41a5416f82de 0xd261968348833f) (w 0x136a1a5c17509b1 0x1864453417582ea 0x136e463890889b3 0x1942453c61d1295)) (q (w 0x13942c246518932 0x1f562a887d48b0b 0xa5a463c31b11f9 0xcbc1bf48f78636) (w 0xdfe31084be865f 0x121247ec4ab0985 0x12e44cf4909894e 0x259630c89649297)))) (q (q (q (w 0x174a4b9c44512e5 0x211c42445d38c36 0x21a643788689093 0x12437c4431339) (w 0x18cc0bf40058c52 0x18ce31a817e8c53 0x5fa31ac63702fd 0x18ec0bf46378c72)) (q (w 0x18e6329833482ff 0x157219ac6550669 0x19c42ae463b8ce6 0x157633b855c8ca7) (w 0x196a32ac6810cd1 0x1a0431f465b8d02 0x190634086408c7f 0x18e2319c6830c65))) (q (q (w 0x19fc33546398d06 0x18d633f86348cd3 0xcd231bc6750c6d 0x199c31743358cea) (w 0x1976333865c8c5f 0x195a002c6670009 0x193c32346578cce 0x5de0bb80128c8f)) (q (w 0x4a0c2c1850025 0x5e4009417d82fa 0x5ee0bd801282f3 0x4a0c1c1830025) (w 0x1c3c009464f8db6 0x19ae38b80128ccf 0x4a338c7130025 0x1c6c00946738d82))))) (q (q (q (q (w 0x2e00581928027 0x64a007c00f0325 0xccc1a540118022 0x5d619981748327) (w 0x5d20c9c4e10325 0x5cc2c2417589c2 0xd2e259895c82e7 0x224a270c6170fa9)) (q (w 0x12dc4bb458580a2 0x19de25789568ceb 0x10da33fc4b510dd 0x2c0bd468181c6) (w 0x44c16a4683801e 0x1c7407184328d83 0x1c3e396883e8db7 0x23da389c54d1251))) (q (q (w 0xfa4490471781d2 0xf4c4cd471b879a 0x20fe0b384d08fab 0x15ea437c49d07de) (w 0x2c4414893918a 0x232a47bc00f0022 0x90a490c8930b8a 0x15ec2fd851903fa)) (q (w 0x12124abc54d0aee 0xd741e4495d8222 0x159a4bbc04f000e 0x26764d2899b8a7e) (w 0x267e22480e10865 0x179c39185531321 0x264639880fb0e66 0x17e24d5c8cb0655)))) (q (q (q (w 0x143c4b549af860e 0x26c62e3896c92d7 0x1f1c194890d0e35 0x17244d5471b87d2) (w 0xfa43e3871b0fae 0x21f40a0870f1322 0x1c3c26684cf0e62 0x266c2fa471b8e6a)) (q (w 0x26460118176921b 0x18522b3c7e90acd 0x154c30a47e98bce 0x14fc2e485669337) (w 0xf3439885f50fd6 0x172436d45678c22 0x26cc2b387e90fae 0x109421e87350e1e))) (q (q (w 0x1c94203846b0d4e 0x1cb41a1871b08ae 0x17e22b3c0fb0e66 0x21f415d86db9186) (w 0x25ac39749ab8282 0x1a9c4d5856692d7 0xd0c38d846b084a 0x159e39a870f0e5a)) (q (w 0x1c6e26b85a10b19 0x1cba4d5c70f099d 0xf9c2e48723130e 0x10f438787eb09a2) (w 0xd0c22b8725080e 0x26d607d87330e5a 0x26de38e85c90e5d 0xfe4345815d0db5)))))))) (q (q (q (q (q (q (q (w 0x1a9c4da82bb1366 0xd0c4d5846b084a 0x159c39a870f0e5a 0x39c072832e8db7) (w 0x185424483b3086e 0x59436e86c3021e 0x1cac22484470d4e 0xecc21840e58dee)) (q (w 0x1b0c08786150912 0x39e07281650dba 0xcbe19388e50bb1 0x10c40718347136d) (w 0x39407386a70866 0x1c8c2f3840710fa 0x172c3f540e5922a 0x111e2e3872e81cf))) (q (q (w 0x1c8c30a89ab8aae 0x1c9407385e7122a 0x1cb41a1840f01ca 0x39607d87330e1e) (w 0x23a2073c407130d 0xd0c07284250e1e 0x1cd42b386db0e5a 0x159e4cd873081cb)) (q (w 0x1c9a36dc2a90655 0x19b426640e581ca 0x1c8c48a87310c1e 0x1c9c43584470962) (w 0x111c22b886a888f 0x1c3c396834301ca 0x16fc3f540e58e6a 0x1a04353444781ca)))) (q (q (q (w 0x155c1a38989080e 0x16f4397871d0e4a 0x1c3c39185bb0b7e 0x1cb41a180e508d2) (w 0x19b607d87330e4e 0x19b448a85bb12d9 0x3ec39987270bce 0xd0c07284690e1e)) (q (w 0x15e2223c4470e5a 0x16f4435466d8a8e 0x266a072c0e5088e 0xa2c2fd44478bce) (w 0x1c3e48188488d03 0x1202424c28b0b6d 0xe8c387486b8bce 0xcf407d849b09a2))) (q (q (w 0x21242fd470f81ca 0xe6c29a48498bea 0x23de39688f6930f 0x23da4c4c15b06fd) (w 0x25fc2fd49b583fa 0x264c39849b78916 0x26e607d87329327 0x15e42bb824107f9)) (q (w 0x155c39789bb8a32 0xcf418588f70c2a 0x21242fd86c30b6a 0x16042458491135a) (w 0x1ca439185e70a86 0x12041d784bc935b 0x26ec47b49bd8c2a 0x26ee2da833d0616))))) (q (q (q (q (w 0x1fa42a989ad0e61 0x101c4de49ad8e46 0x155c39785c70e4a 0x26e42f389ad0fd2) (w 0x26b639387230e52 0x26e625084a30685 0x26ac3f449bd8bf6 0x26ae44a87270e46)) (q (w 0x22524dfc4030901 0x26b44d587330b86 0x111c39849ab8e52 0x25162118944935b) (w 0x137c4d249c19092 0x1cb44d58543066e 0x24a24e1c8950976 0xeb44e149c58b8e))) (q (q (w 0x15dc28b89aa9387 0x270c39849ab879a 0x26ac25e49c3888e 0x1cc41d685430976) (w 0x1fa42ab872f088e 0xce44dd49ab9386 0x150c42485f50bf6 0x1b0c3f485570e5e)) (q (w 0x1cc44d5848b0922 0x12ec1d68581088e 0xdbc1b58576888f 0x15ec1ba857886d7) (w 0x1ccc2e0897c9357 0x137429a4447888e 0x270e11388289377 0x17542ed82790b4d)))) (q (q (q (w 0x271e1cf80aa84f3 0x1cba223c4470e4d 0x55419349c98b82 0x160e2c1898a9397) (w 0x130a4e6c2830b6d 0x147c4da49cf879e 0x206c2fd89ab0b5e 0xf3c398854311d2)) (q (w 0x150c4db867f079a 0x11ec25e467f8e4e 0x170439783470862 0x3ec33f8731079e) (w 0x179c39985eb0e3e 0x1c9422387350e4e 0x16542fb44bd912a 0xeb42a189a50cff))) (q (q (w 0xce425283071326 0x225425d80fb066e 0x179c39985eb0e3e 0x12f424584470e4e) (w 0x26ec1cd89a4897b 0x9fc134499389ba 0x26ee17582e7136b 0x206a4e8c5c30e65)) (q (w 0x25924e9c37306f2 0x179c4e84965856a 0x111e25e84470e4e 0x79425ec11705cd) (w 0x3c4076888293a3 0x275e45784d093ab 0x260e21e84711305 0xb9a297c52f0b3d)))))) (q (q (q (q (q (w 0xd1c4e449d983ba 0xfcc1f680e493b7 0x117441549dd899a 0xcf4424470f8e1e) (w 0x250426880e50746 0x27864e9882a93bf 0x101c242810f0db9 0x143c4ce49e38bce)) (q (w 0x1cbc46887d7079a 0x1c3c2e384d30e62 0x1c9c4f1872508ba 0x210424d849f0d86) (w 0xeb439689df0916 0x1cd439984470e52 0x26762a488488e1f 0x153442449df867a))) (q (q (w 0x1ca44ef80e493c7 0x274c4ee49df888e 0x159c223872913bb 0x277c39987270bce) (w 0x277e28b88d08acf 0x27962a1881b134a 0x126c2648727135a 0x1cb438785671082)) (q (w 0x1ccc2238729075a 0x159c4f080fa8acf 0x1cba387c4470e52 0xf341fa85c109c2) (w 0x1cc2270c73101f6 0x11c435385c112d6 0x1cd427084d3087a 0x111c394856701f6)))) (q (q (q (w 0xd1c4c144e18e1e 0x42405d80da8e1f 0x239419340bb820e 0x159c4ee80fa92d7) (w 0x21a24c1c4470e52 0x1cbc1a386dd00de 0x1cc42a983ad0b82 0xfd434583cd1306)) (q (w 0x111c394856701f6 0x21a62238729099a 0x1a2c1e989db1295 0x159c223872902d2) (w 0x1c924c1c55309c2 0x159c43489ad8b86 0x1c9438786dc90d3 0x159c07d886908ba))) (q (q (w 0x159c4e484470e52 0x21a62a189208e1f 0x159c39a89830e62 0x1b7427084c90282) (w 0x111e22387290e1e 0x112407089db0869 0x159c39a84470d4e 0x111e2b389ad0dba)) (q (w 0x138622385bb12f9 0x159e31a864303a5 0x14d231ac3cf0981 0x11641a146438a8a) (w 0x11b41a1445988c6 0xe843e8446388ea 0x15142bb44758846 0x152c18285fa8e1f))))) (q (q (q (q (w 0x16cc18085f88fa3 0xb9c06282689243 0x179c270497d85c6 0x17ea270c7330e4e) (w 0x13024c1c54b0616 0xe408349ad82c2 0x276e0fa82429393 0x39619c833d01c9)) (q (w 0x23da4eec8af1035 0x1b0a4f3c3090616 0x27a624584911306 0xdfa387c8af0e1d) (w 0x8fc2bf49eb82be 0x27b610185f88aff 0x2a24f7c3a10685 0x153c2fb40a980be))) (q (q (w 0x111c2dc84e093e3 0x13862038430888f 0x27ce1e2836d1145 0xd0a4fac47511d1) (w 0x1ec44149f7870a 0x9cc2d4488380fe 0x1fa24fcc58d0b26 0x7c08249fb8fae)) (q (w 0x23da4fec35d0052 0x20642fb81e70602 0x14dc2ee851d0712 0x27ec2a1881b0a6a) (w 0x23cc2dd84470e46 0x26b434548f78e5a 0x23dc1e689fb07d6 0x1c9c2dd84470e46)))) (q (q (q (w 0x67a345c7290e66 0x5e2198431002e 0x11da47bc99d0685 0x26762a189d3128a) (w 0x32a321c3850c85 0x266425f49ad81a6 0x280619c84a493ff 0x18aa501c9ff0e51)) (q (w 0xcac502c22d0462 0x1cac26083d50cb2 0x175c2d286f70e42 0x11342e589991196) (w 0x1cbc398850f0896 0xef44e2444d8b8e 0x26fc21d46f7869a 0xdf41c489d50dee))) (q (q (w 0x10f42a185350e4e 0x280c226844f0d4e 0x1ca4399868b0e6a 0x111c391872d09be) (w 0x11342f38726889b 0x22544ff444d8e66 0x1ca4345844d0def 0x1a2e1cd8922889b)) (q (w 0xf1a491c36f0789 0xe143f149bf8712 0x13e400c83488fc7 0xd261ce85768033) (w 0x233a4eac3850789 0xcdc4a348cf87ba 0x274c4a28342928f 0x98c17549ff8a86))))))) (q (q (q (q (q (q (w 0x16e42e186f69407 0x265e17689968def 0x113639486f70899 0x1c9237bc5b91129) (w 0xe240f34a078b8e 0x27a44db85350a6e 0x23444fd89b78a86 0x1ca43938733140e)) (q (w 0x27a62238723089a 0x1cac383865b002d 0x5e20384470e42 0x123c00b83d70985) (w 0x27a439884ef091a 0x1ca422687330e4e 0x26dc38d88e8802f 0x11342f3848b002e))) (q (q (w 0x1ccc4f484070e52 0x5e22387230e4e 0x234438dc9b712d9 0x179c2238723002e) (w 0x1c9c3998729089a 0x26de19e89e2802f 0x179c223871b0e45 0x16ec468844d0e52)) (q (w 0x27a42178017112a 0x5e39987290e4e 0xd0a0d7c1bb035d 0xf8c40d471b8746) (w 0x17ec4f380fb0a3e 0x1244361848b0a86 0x195c33d82788d87 0x1cd41af850f04f3)))) (q (q (q (w 0x17042dc80fb0e5e 0x1c8439586c30e62 0x5c2c084470e46 0x1134393848d091e) (w 0x6427b444d8e52 0x11342e186f68033 0x10ca00bc0170e52 0x266400b444d880e)) (q (w 0x26341e240178e52 0x1b0e070844c89ef 0x24010840d0875 0x16ec4ba46f790da) (w 0x111c391872d01ca 0x5c237845f002e 0x21b642088f68e57 0x10f447bc6c30db9))) (q (q (w 0x117439284710d4e 0x1cb4072886d002e 0x1c9c399872b002e 0x1c9c2f389b08e57) (w 0xd3c27b49758e66 0x1c9420386150fae 0x122c39385e712ea 0x1cac26687331082)) (q (w 0x1c8c39680e5023a 0x276a27bc017088e 0x23441e48537013a 0x145c28f836f0af6) (w 0x210426989dd0a86 0x39408e872b099a 0x1c8c27b80170e5a 0x171438e44f7888e))))) (q (q (q (q (w 0x1a9c2378735056a 0x143c2ed80fb08e2 0x10f439885c10e5e 0x13dc07d846f0e6a) (w 0x170427b472b802e 0x31c297497592da 0xb942fb81e50232 0x265c12685a105c6)) (q (w 0x1b7407482970bae 0x1704397850f0e3a 0x17142dc87351196 0x1c944ba85eb0e3e) (w 0x1cc427b87270b86 0x133424f84d30282 0x1cb4072811d0e56 0x14be00b84470e46))) (q (q (w 0x21a238fc33713fd 0x47438f84d30282 0x3944ee851b0e6a 0x13dc29780fb0e5a) (w 0x5e00b84470e46 0x1ca2072c0e70e5d 0x44433b44478c42 0x1344237884089ef)) (q (w 0x177c2fa452f89a6 0x1c7e30f87308cef 0x1454072472b802e 0x153439287330aee) (w 0x11bc498845f01f6 0x206a072c72d087a 0x1334420872f8a36 0x1c8c393872d01ca)))) (q (q (q (w 0x16bc2fb40e5888e 0x232e30d873490d3 0x396395801701ca 0x23a24bac56f0be9) (w 0x22bc24b898d8b62 0x1cac07288cb0e5a 0x21aa072c017088e 0x188400b4447880e)) (q (w 0x1a9c47b87328e57 0x117c23980fb0e4a 0x1cac394872708de 0x3ee00b88cb087a) (w 0x210430f872f0e61 0x5c07d84cd0e5a 0x5c465872b0e52 0x3ec1f3871e81f7))) (q (q (w 0x1cac39480e5002e 0x3961ed8930802f 0x15342fa85e30aed 0x1c7e1e7856c81f7) (w 0x1b12395c1e505cd 0xdfa396c491060e 0x77c17347318922 0xe5420d827690d7)) (q (w 0x49409181b903e2 0x6e60e882108247 0x13020f8c2bb0e99 0x78417542778922) (w 0x106e1198328872b 0x882465c0770421 0x8ac19448f79182 0x266604088e0932f)))))) (q (q (q (q (q (w 0x26c624e84990685 0x1f924c4c4911311 0x9fc17547e5870a 0x3c37e49e385ce) (w 0x17ea4f3c7450022 0x206c3a449e9892e 0x27ee1bc83730aa6 0x1a340a9c153114d)) (q (w 0x1d143fd80810dbe 0x1cec19c860f087a 0x1d242aa871d13f6 0x6ba503c36d13a6) (w 0x22020d7c0230432 0x1b7c34681510576 0x1d1c2ac871d0102 0x89c0d7852d0a16))) (q (q (w 0xf14301857d0aee 0x1b0c3a541af8e76 0x1d1c36f8a098b82 0x1cfc0d787490aa2) (w 0x1aa439e87fb0c1e 0x24c4238845d0e9a 0x27ec39d8a070e82 0xce41bc836d06e6)) (q (w 0x6be21e8745066e 0x23a24fdc00b13cd 0x14542f188d1130e 0x1d1440d854313fe) (w 0x21044e2899c8a2b 0x14542a189ff136e 0x1cea28ac1af0e8a 0x70410e49c58aae)))) (q (q (q (w 0x9744f3823b0afa 0x151c29685310b3e 0x109420e85b91252 0xe2404283430dfa) (w 0x1d141e283c9070a 0x155c39d8515035e 0x17043a385590e3a 0xc1c2fd425d8a2a)) (q (w 0x154c4ea873a883b 0x257c0a987408a2b 0x1cf4203899f0d52 0x1a342dd85c70e9a) (w 0x1cfc1e480810dbe 0x1c74307843d0a2a 0x1cec2e0874b0aaa 0x1d242a887470aa6))) (q (q (w 0x88a12ec74504ba 0x16ec4db451580fa 0x1d1c3a284750b82 0x9742a987490aae) (w 0x1d244fa825c8b3f 0x167c1a184250aa6 0xb9a2cfc745035e 0x28243a346fd83c2)) (q (w 0x11ac2a8873d0d52 0xf9c08e874908ae 0x1d1412e860f087a 0x167e36f859f0e76) (w 0x130a4f3c5730441 0x183c301843d02aa 0x1b7c2cf8741079a 0x88212ec73f04ba))))) (q (q (q (q (w 0x20c1e5459f846e 0x241c0d8822493eb 0x9fe13f85f8940f 0x9741a2843d09c1) (w 0x24a2504c73d0c1e 0x190c1ee854511e6 0x1d143a385510e92 0x283628185349417)) (q (w 0x6bc50583850a92 0x282439f4a0b84ba 0x10e612e84390e96 0x1d1c2a889ff0e91) (w 0x282c3a284390b82 0x141e2c085068873 0x1cec2ab85bb0e8d 0x17044e04a098872))) (q (q (w 0x1cec2ab87471412 0x1d14506868b0872 0x155c3a3825d035e 0x1d242a184390e76) (w 0x6be21c873b0aa6 0x14f429b839d0715 0x10e63a289fa84bb 0xb924fdc3e909a1)) (q (w 0xe6c4994a0984c6 0x4e2499c3c70792 0x1852505c307022a 0x283e18a8a0d8c42) (w 0x6c2508c0810445 0x2f409f4a138a12 0x8042fd4a158276 0x28660e081b0942f)))) (q (q (q (w 0xb8a50dc1a50439 0x15ea50ec2e7018a 0x10842db4a1f83fa 0x7fc03144218b2e) (w 0x165e1f183c480c7 0x222a510c28304d1 0xa5a511c187046e 0x30c0bd4a25855e)) (q (w 0x28a60ef89ba944f 0x892512c6131449 0x2532515c17902ee 0x212c195494d82b2) (w 0x17dc1d384a4945b 0x19043144a2f8bf2 0x28ce11585109463 0x1ec251ac50d09f1))) (q (q (w 0x28de27484eb0aee 0x1e9251cc22b0421 0xd444854a3b8336 0x28f61b783c89217) (w 0x133c26984990239 0x29061148328947f 0x290e26989b31265 0x14f2522c51b0aed)) (q (w 0x2112523c537073a 0x15b2524c80d08be 0x28ec3a04a4b87a6 0x293611588209477) (w 0x14da527c0e90865 0x2cc4074a518a8e 0x2c3354a538282 0x1c0252ac7b5001e))))))))) (q (q (q (q (q (q (q (q (w 0x1c063ad800f0016 0x87218bc3170dbd 0x3c005817902ee 0x12c50e864e94af) (w 0xb9c110821d0046 0x12c4c84a5983ae 0x75c4c8c221043a 0x75c17381d7143a)) (q (w 0x1c06008870094b7 0x264252ec48b0bf5 0x4452b4a5f943a 0x297e52f82e694af) (w 0x164231ec3150c79 0x107c2064591880e 0x2c007864e94c3 0x298e37680110dda))) (q (q (w 0x29962fb84270b6d 0xa741714a678bf6 0x1b840fa81fd14d3 0xa7c10e4a6b94c6) (w 0x1b8453181d714d6 0xb0415e887d061e 0x1632535c3150c7a 0xf442604a6d880e)) (q (w 0x29c647a825c94df 0x872539c28505c5 0x1f420dec1c3037a 0x2996182854b14ca) (w 0x102a53ac30512f9 0x244c2db440b883e 0xde01b8100883f 0x892489c9ed0be9)))) (q (q (q (w 0x153c51149ed83b2 0x29e62a5853694ef 0x24141734a7b83b2 0x9f45394a7d83ae) (w 0x29fe0d4822494e7 0x2a060c785471115 0xb9a541c5430af1 0xc643924a8583b6)) (q (w 0x16ac2fb4a878e7a 0x2a2e1a3873a9513 0xbaa546c30105c5 0x78412e4a8f82f6) (w 0x2a4e0f0853c9523 0x24fe3088607127d 0x298c54ac1a30a29 0x2a5e0eb81df02f2))) (q (q (w 0x87403e807902ed 0x193a54bca970442 0x86a54cc07d00f2 0x86e11c81a300fa) (w 0xfbe1f783f50685 0x2a6e01080270445 0x2a7611d823714c5 0x27ba54fc9e9115d)) (q (w 0x80452c49ef884e 0x1bb447a4a598406 0x2a8e0ec8a509543 0x1b82552c5550ad9) (w 0x1fc3274aa79052 0x1bb44204aa980f6 0x156411589389557 0x8fc1208a62955b))))) (q (q (q (q (w 0x2ac601d8100955f 0x2ace37985e70dd1 0x23a255ac6210655 0x17ea340c5430d02) (w 0x13024f7c5f713de 0x257255bc1610c42 0xc042fb495d8bd6 0x18842914ab98b66)) (q (w 0x12ec40682c50d4a 0x12ec40689ea8a47 0x2aee23186a513d7 0x1b9c29185e5087a) (w 0x122c2d986ed0b7a 0x2af62a18ab88a47 0x15f42f681c30bc9 0x11bc55fc51d0aee))) (q (q (w 0x157c376884110be 0x2b0631084c290bf 0x11d42bb854d1575 0x122c28e86ed087a) (w 0x1a2255dc85f0dd6 0x2ade1e68aaf156e 0xb1c352844513d5 0x2adc2bc85ed0bca)) (q (w 0x16f43738abb157e 0x122c42f880d0dd6 0x1474541485f8a3a 0x2ade45784cc93d7) (w 0x2ec1a389730d49 0x233c20e86e502da 0x2034375881b0ae6 0x7142f285b1156e)))) (q (q (q (w 0x1bb44f58aaf0386 0x16fc36f885f0a3a 0x16ec37785bd0dce 0xabc310832682db) (w 0x18f435286eb02b6 0xc1c23189310d7e 0x17d42fc854d05da 0x16fc36f816d0bbe)) (q (w 0x2af4531885f0dda 0x15454e81e682db 0x150c29b85351506 0x14740c486ed11e6) (w 0x70c54149eb82da 0x263455b4abb8bca 0x1a940718900931b 0x1b7c18b86e70de6))) (q (q (w 0x16f42dc82a9058a 0x16cc37085e50b7e 0x2b0e2a185f6957f 0x1ba435f840712b9) (w 0x1bcc376848b1372 0x1332562c4a911d2 0x2b14375884112ea 0x146c2de85b90dce)) (q (w 0x27ac53185b3157e 0x27ae0b686e10dda 0x27aa55fc4070b25 0x17cc2bb4ac58bc2) (w 0x148c49886ea958f 0x2b1c2d985f70a9a 0x298a291c6ed08ea 0x2b144f5852310be)))))) (q (q (q (q (q (w 0x217e31085108a47 0x89c557868902c2 0x16fc2be86df062e 0x118c49886a50dd6) (w 0x177c37685f50a9a 0x1bac0b08ac0862f 0x251446788af1492 0x1a241e6843d0dda)) (q (w 0x292618b8aaf0ae6 0x2034375862101f9 0x153423189310d4a 0x10f43768a490af2) (w 0x27ac0b68317079a 0x23a207ec523158a 0x3f629180fd0b66 0xd0a0b6c3011585))) (q (q (w 0x2041e3431787ee 0x57c42f452387d2 0x1ca644a872890bf 0x225635485cb0d5d) (w 0x27ae3a684490d51 0x292622184490d65 0x292435e84450f55 0x1e1c22786ae9493)) (q (w 0x2572524ca490f26 0x11143d4495d8922 0x13410e4ac18d76 0xea40334ac58446) (w 0xcdc4af882a80cf 0x2b262e086f2958f 0x2b2e0e381c10445 0x1cf2566c2330ad5)))) (q (q (q (w 0x191c32f4acf8622 0x1a240b086ea8c8f 0x7844b1465f901e 0x1d241e7873a901f) (w 0x2b4e0e8853a95a3 0xb5256ac92b09a5 0x3540844ad7821a 0x23ce27388f295b3)) (q (w 0x137a47ac4e711e9 0x10bc41744df89ce 0x31e0638a6095b7 0x284a441c0811105) (w 0x443414a138056 0x29861f18a448d07 0x1132527c4b7149d 0x63c53b444d895e))) (q (q (w 0x167e0ec859e94ef 0x283a073c4b101cd 0x187431a44ad895a 0x283e0c68a648c6b) (w 0x2ab2525c5531495 0x12a44b94a658c2e 0x24ce21189328953 0x28e24b9c3111465)) (q (w 0x61c5404a338626 0x1f5625c87d49503 0x12224cfc4b7133d 0x12cc3614aad895e) (w 0x2b7618982108d87 0x25c2288c3110a21 0x186426144b7896e 0x217e188885e92e3))))) (q (q (q (q (w 0x224a56fc3131005 0x186c4b04ae18c36 0x2b8e25384be92c3 0x22e04580070119) (w 0x18d2046c4af09c1 0x129c4c444ab8956 0x18d623a893289c3 0x28a24c4c18f1445)) (q (w 0x187c4b94a23801a 0x28a62aa8a3292e7 0x27923eac5530fa9 0x12bc22349e5866e) (w 0x12be30f8ade888f 0x28ce282859d11a1 0x1c024e6c5991399 0x15444c047018eb6))) (q (q (w 0x2b7e2a1857a9303 0xe2a572c1950445 0x13ac4d24ae78732 0x15e2574c4e7067e) (w 0x222a575c4e909d6 0x23f2576c1ab0342 0xdf455648fd879e 0x1f02578c3c715df)) (q (w 0x1540f34af38b8a 0x2ab257ac5370a6a 0x20c3274aad880e 0x127c2fc4af7810a) (w 0x1ef428787c495f3 0x2bf618685f895f7 0x4a515c0111455 0x1ee4005800f0022)))) (q (q (q (w 0x2c061c4862495ff 0x1ea43ca844d0f0d 0x2c1606081189607 0x2221d4c3a900d1) (w 0xefc29a4b078096 0x2c2e2a18b098af6 0x17ea586c0c105c9 0x107c4f84b0f8a9e)) (q (w 0x12744954b118a9e 0x3c008817c9627 0xb8a58ac4e70016 0x95c3414b1783a2) (w 0x5de00881769633 0x2c6e34f83d30f01 0x179231bc6370c99 0x14c08c464d8a1a))) (q (q (w 0x1cf258eca1d05ce 0xdd449149eb93d6 0x132c4f943758a4e 0x248e0f08a5e8997) (w 0x89258fc1a7054d 0x292425f4b2180fa 0x296455085369647 0x296618786e103c2)) (q (w 0x16da525ca4b0d11 0x89c49f4aa18b7e 0x14fc43e823b0de2 0x19bc50e8af6927f) (w 0x1b9418786e103c2 0x21f431e81a1127e 0x143c0b686f0927f 0xc3c37086070bb6))))))) (q (q (q (q (q (q (w 0x1bbc14486f50552 0x16fc37a84490b92 0x172c3738a6b0d4a 0xc3c37081d714c6) (w 0x21f20b6c63d10fa 0xc3c37081c310ae 0x21f20b6c16d053e 0x5b453982cb037a)) (q (w 0xc3c370863d0b7e 0xc14531416d94d6 0xb2e54e821c853f 0x18f2535c0c105d5) (w 0xc0414f4a9d8b7e 0x304153829f8342 0x97c0b68a1d05d6 0x21f418786e10c7a))) (q (q (w 0x1b8414f887c964b 0x2c1a14fc63d061e 0x298c11c8af70042 0xc041828991044a) (w 0x2c9418786e110fa 0x18f40b6829f054e 0x5b618786e105d6 0x1b9214fc8d70cdd)) (q (w 0x89c11c850f1496 0x89410e86ef15ee 0x68416586f10b92 0x181c37683051632) (w 0x95c5928a9d0dea 0xc3c370816d0c7a 0x24fc344416d90fa 0x2c6429b89910472)))) (q (q (q (w 0x2c9431e86ed14b2 0x5b418786e105ce 0x172431e42cb90fa 0x24fc46882ca927f) (w 0x18f40b6880105c6 0x21f20b6c30f0dc2 0x5b418786e103c2 0x13402a83c682db)) (q (w 0x1562a886ee809b 0x12fa165c3470dc9 0x131c2f2493f8886 0xad444c44c78be2) (w 0x29cc0de8b149133 0x296618082e49497 0x5e254ec1d71439 0x1c0a57bc0110016))) (q (q (w 0x1dec008800f0016 0x2c1e18782d68e07 0x2222592c10d0d99 0x118c2f24b2780da) (w 0x227e2f4889e9653 0x238a592c1131649 0x872595c3190336 0x1e02596c19503a2)) (q (w 0x37c357407180e2 0x186430a4b2f81d2 0x44005870c9663 0xc3c4714b33801e) (w 0x44408986be91c7 0x12c425986e4966b 0x1aa4070873c8963 0x1e8c5994b37965e))))) (q (q (q (q (w 0x4400586669667 0x295259cc7ad001e 0x11243614a558022 0x1d340cd87be9677) (w 0x2cfe1f5857c967b 0xeea5a0c4b90775 0x2d0e2ac834700ee 0xb525a2c0e90531)) (q (w 0x8ac19242d5861e 0x29e60ee8a78968f 0xc9a5a4c3471681 0x22225a5c2af029a) (w 0x22025a6c55b00ee 0x101c49b4b4f8452 0x2d4618a816c926f 0x206a5a9c31d02d9))) (q (q (w 0x43416a4b55919e 0x70c1224b578dce 0x187c30d87c296b3 0x1adc0a686ee96b7) (w 0x2d7e212847896bb 0xee61a385570771 0x3e25b0c5eb090d 0x2be43654b63802a)) (q (w 0x68c1114af985e6 0x2d9e502867c96cb 0x1140ea4b698b4e 0xc9a5b5c20f0426) (w 0xdf41a54b6d9096 0x2dc62c7879096df 0x226a5b9c0810d25 0x18fc0b7489b80fe)))) (q (q (q (w 0x18fe0ec885a82df 0x8825bac1e30441 0x2dcc3ba4b778106 0x2140d4822296e7) (w 0x2656187899496f3 0x2db25bdc5b916d9 0x89c46c4b6d861e 0x2dfe187832696fb)) (q (w 0x2e0611d82370c95 0x14ea5c1c30f0c29 0x2e1e2a28b85870a 0xfba5c4c3e909a5) (w 0x134c2678b8b8932 0x2e3e437895f171b 0x212a5c8c6930d96 0x2e2c3654b938b72))) (q (q (w 0x11cc26784d30d26 0x1abc0a08151028e 0x2e2e3c58b4b064e 0x5440a38b910f0d) (w 0x1abc3c5814102aa 0x2cb414c4b91829a 0x2b5c3654b9585ae 0x2e662e0878c972f)) (q (w 0x2c8e40685b91645 0x257a5cdc30f16f5 0x15444564b9d87b6 0x160411d8b9f8f1e) (w 0xc24185864a9743 0x2e9628c8a829747 0x2e9e2fd89ab1371 0x152c31f4ba98a9e)))))) (q (q (q (q (q (w 0x2ea43c785510f1a 0x150c5d3463f8f16 0x2e4c1954ba78f16 0x1d4c18782271753) (w 0xbb45cd4bab8c42 0x2ebe3108bad8ea6 0x26aa5d8c5430bf5 0x2ebc5d34bb38a86)) (q (w 0x2ebe0b287871756 0x2ebc3c782331751 0x58c3c386930c42 0x2ea63a9830f02ca) (w 0x16bc06a86db051d 0x180c18782370c96 0x2e7c5d08ba3044e 0x16b4467428f8b02))) (q (q (w 0x14644dc88850bea 0x150c2bd85791356 0x1b6e2c08b9f0f16 0x16bc2fb8543173d) (w 0x1b6c5d1863f0c96 0xa3e2c08753051e 0x8ec3c7861f1735 0x1e1a5cfc2ed1746)) (q (w 0x17e45d0c49f1756 0x8dc11d864b0b5e 0x17e42d58a2c9757 0x1e3c5d0861f044e) (w 0x1d4c1878b9f1756 0x41c54d8088945b 0x22bc1a1847707e2 0x7342d68ac5119e)))) (q (q (q (w 0x25240e581c11596 0x15ec2bc89ab0bea 0x257c26741cd8f16 0x212c30d89cb0f0e) (w 0x7342a685b91172 0x1b9c3a9830f0f16 0x26aa0e6c2ed0b02 0x1e2c0e689b90be6)) (q (w 0x2e6c3a941cd9746 0x1e3c30f8bac9537 0x7365d48a2d039a 0x20bc3c385eb1419) (w 0xc3c5d8849f0f0a 0x187c5c14a0d8ea6 0x1e3c3c2882f0bd6 0x1d4c14781cd141a))) (q (q (w 0xa3e50983c8839b 0xca2506c61b11b1 0x284e18787870c42 0x22e2516c0231431) (w 0x16043a98b9b0c36 0x1d4c0e686cb05e6 0x2b162f58b82839b 0xabc1878ab50f0d)) (q (w 0xbb41914ab5844e 0x89c39e82af061e 0x1e4c30d832a9737 0x127c5cd85f90b56) (w 0x1cf4157830f156a 0xbcc1914ab5844e 0xc3c1138ab50d96 0x230a191c73d055e))))) (q (q (q (q (w 0x1e1c3108753061e 0x1abc1578b7e956b 0x13643c94b9b8e7a 0x1abc39e85a10b56) (w 0x122c59144d98f0e 0x188455a84d90bf2 0x1cf435782af0f0e 0x186c2dc879289b3)) (q (w 0x2ad63a982ed1736 0x18fe36d863f0c95 0xa5a36dc49f1761 0x20bc187861505a2) (w 0x1e4c30d863f1736 0x2ad42fc85ab0b5e 0x1cf415784d9093e 0x1abc3738b370646))) (q (q (w 0x2e5226cc753039a 0xabc1878b4b0c02 0x136436582f3021a 0x7343578b370646) (w 0x436373873d0ea6 0x1e342a88a830f1d 0xcaa0e6c1a50382 0x47426643238c3e)) (q (w 0x18fe1138a1289b3 0x13545d18573153d 0x1e4c3c784730476 0x594414861b0c3e) (w 0x18fe113878b0c7e 0x22ca2d4c4150b51 0x192c11d878f0aa2 0xac42fc85b31306)))) (q (q (q (w 0x1cf4187832b1096 0x1e1c31082ed044e 0x1e442f48787095a 0x8ec340864a895b) (w 0x284e4c185530f1e 0x2a7e3c885e91705 0x192c57c85b5115d 0x11cc11b823b09aa)) (q (w 0x186c30f87930f1e 0x1dd44228a13153e 0xbb42568165107a 0x20f2256c6e70f16) (w 0x20344228a1382ca 0x12b431f4ab58f16 0x154c1198b72895b 0x150c0e6878f0446))) (q (q (w 0x7362fc85f51746 0x2e8c2f7851d0af1 0x1e3257ccba70c7f 0x2dce2a88b238b76) (w 0x7345b98af90f1d 0xc3c19388291096 0x175a0e6c6030ea6 0x1e4c425832b0ac6)) (q (w 0x15443c685bb0c06 0x1d4c18785430f1e 0xbb42fc85fb0b42 0x14742f24563839a) (w 0x1e4c3c78473058e 0x188430d861f0f0e 0x2e8c2fc4af9953e 0x18fc36d4af995f2)))))))) (q (q (q (q (q (q (q (w 0x187c3c387930f1e 0x2be454f86210c36 0x18fe3a984ad156a 0x4343a984ad0ac6) (w 0x9442f48b56895b 0x158e179873d0f22 0x12b436582f315ad 0x9442f486e7061e)) (q (w 0x1d4c39e810d0f22 0x1b6e30189c2895b 0x182436d81cd172d 0x9343738753061e) (w 0x2a6c31f41cd895a 0x80c49a46db839a 0x2db42d589490bf2 0x12b436d86cb0ac6))) (q (q (w 0x16e431f46db8ea6 0x1b6c30d8793039a 0xc3c36d8601172e 0x12b412686e70ea6) (w 0x17fc0b18066839b 0x6341418139027a 0x99c00680c5017e 0x16642fc406784da)) (q (w 0xbb417986cb00ce 0x19e3a984ad039a 0x934128810d0f21 0xa5a086c73d0ea6) (w 0x1b9c59b82af061e 0x43403386af0e7a 0x17ac36040678ea6 0x4f6373830f0f0a)))) (q (q (q (w 0xe3c32b864503a5 0x12fc26080470822 0x188416c834b090a 0xd7c3c385eb0226) (w 0x1b2c4dc849f0f0a 0x1d9c09e82f105e6 0x824187878b0f12 0x19c417848b0dce)) (q (w 0x1352033c753021a 0x43623985b107de 0x19e3738b9100cd 0x4f64eb8469099d) (w 0x238a0e6c5a111d1 0xc3c44f426d832a 0x134423583ee871f 0x15644594411899e))) (q (q (w 0xd0a256c5cf0e4a 0x18fe2bd8891074e 0x22b2322c8e30f21 0xc3c16946c184a2) (w 0x47449884d285a7 0x24c224cc499093a 0x1b6e26884d3093a 0x2e0a44fc6550325)) (q (w 0x24d62ac88e38c42 0x24d44e1c5eb0f09 0x1c943a98787101a 0x17043224a9b80ce) (w 0xc92322c73d0ea6 0x191430a830f041a 0x19c3928753061e 0x1e343c38621101a))))) (q (q (q (q (w 0x2a7e0aa86e68c8b 0x212c54d89c30c89 0xc3c19246458ea6 0x2be62d888ce95af) (w 0x64c2c785a90b25 0x18a431586550cfa 0x2a6c59186448b1f 0x26e428b8b548b53)) (q (w 0x1dd42a185fb0942 0x1e2c2aa855b0f1e 0xc3c49a878d0c2a 0x188440680670e4a) (w 0xbcc36582ed0f0e 0x1d4c4e187530b52 0x1d403980048b53 0x19165c18752800b))) (q (q (w 0x2b7a49ac5ad0bf1 0x8a43c7869307f2 0xc9454dc2270456 0x275a591c61b061e) (w 0x8a43c7869302ce 0x16b4107878b0456 0x94416787910bf2 0xbb40cd8559061e)) (q (w 0x2c8c17986cb093e 0x1b04107c19b0fee 0x1c942d487931096 0xb3e3a9873d00ce) (w 0x16a43c9884b1645 0x1b063a980670e4a 0x19540c985c116e1 0x1e243fb81970c52)))) (q (q (q (w 0x17e42d0878d0e0a 0x20fa0cbc49f041e 0x127c2fd420f87f2 0x1e2659b86e68e0b) (w 0xbbc36582cf032d 0x1b0417682f105e6 0x1c9439e87531096 0x65e3c985a900ce)) (q (w 0x18fa167c19b1731 0x135c46e463f8846 0x7442a188db0bee 0x1b06176830f05b2) (w 0x2e0a41fc3e70af9 0x21163ba88450ab6 0x185246ec30f1715 0x185255ac30f156a))) (q (q (w 0x2ad43578b37144a 0xc3c46e82f30d96 0x237639e82510dce 0xe3c512c1130f09) (w 0x187c3c78a250d82 0x1cf412886e711ba 0x5942b186ca8d83 0x158e3c58845107a)) (q (w 0x28942b18321071d 0x1e4436082af0d5e 0x1d4c37384ad0b72 0x16a403387250e7a) (w 0x21042674197832e 0x2a6c3008ad68643 0x1c94167873c895b 0x65c2f4879100ce)))))) (q (q (q (q (q (w 0xb443fb42cf8ea6 0x1e4c42582cf095a 0x16a43a981970e7a 0x17a445a80670e4a) (w 0x272a033c753032e 0x198422941978c42 0x80429d42cf8c72 0xfc418b42d183ea)) (q (w 0x1a04245834a862f 0x114e3a9823b0c96 0x2b7c57683bf0445 0x14d41be878508a6) (w 0x23d453b88850a86 0x1b9c033878b0b92 0xa2414285f688a7 0x22ec2f48644895b))) (q (q (w 0x2034148875308a6 0x1e3c03387870c42 0x114c2df806688a7 0x17a42a888e288a7) (w 0x1d4c2e488bb0f1a 0x19c3c3880d0522 0x2cc2229c72508a6 0x20343a9830f1386)) (q (w 0x114c3c685590f0e 0xfdc48744538f26 0x114c2e480668ac7 0x16a629f8a6488a7) (w 0x175c2ed84190b4d 0x145c1fb857c8c8b 0x1b064dc89168a2f 0x114e03385bf08a5)))) (q (q (q (w 0x26f2422c50f1549 0x28f449445638ac6 0x150c2a483fe916b 0x20f42688941171e) (w 0x1abc24f81650bf6 0xbb417982bb0d96 0xc3c3c588290656 0x150c49746af8c36)) (q (w 0x1e342a888850f1e 0x172435782271706 0x1e4c30d85eb08a6 0x114e03387530f0a) (w 0x114a357c51f0685 0x1e42229c0670b7e 0x20bc22948858fd2 0x237649884ce88a7))) (q (q (w 0x1b9a208c1690821 0xaf456c48e39722 0x114e4718452922f 0x22f2497c2b1064d) (w 0x8a446c49bd832a 0x272e15888809387 0x113225ec1df0979 0x146459f4a2581ba)) (q (w 0x2541b38030947b 0xcc421b40958126 0x8a44104367865a 0x8be117832a9537) (w 0x170402a4ab5855a 0x2d4430a40558de2 0xbf631b82fc95af 0x11ee25f847b0c15))))) (q (q (q (q (w 0x241a305c43d149d 0xd1c3ee46378106 0x2c860f08b2095db 0x872591c0850449) (w 0x1df24dec2eb137a 0x2d562ad8b3f8ab2 0x2cfe30a8969167d 0xfac28e82410af9)) (q (w 0x75c11a822096af 0x23240f886a896db 0x2cdc07186a483e3 0x7745284b71885e) (w 0x8e40d0822294a3 0x2bde0078af696e7 0x16425c2c5491709 0x3c08c45918bce))) (q (q (w 0x27dc29a4b8b8022 0x2e46074844c93ef 0x26e41a1854d0bf5 0xc141808b32972b) (w 0x23e62ac88f8972f 0x2325ccc5430f85 0xac44014b9b868a 0xfac1208ade973f)) (q (w 0x6e60dc82e29743 0x253a52ac7b514a9 0x15ac3ce494f8456 0x2e9e1828b0e9747) (w 0x2ea62ad85550efd 0x2eae35082b10d19 0x2eb619483270452 0x250a5d7c51f0af9)))) (q (q (q (w 0x10ac06d49438916 0x12c08c4bb1817a 0x1b54087879c976b 0x7b40db82fc976f) (w 0x2e2c175427584ea 0x287408c42fd95ee 0xbe43154b8b85ce 0x2eee31087869773)) (q (w 0x182416b820b1051 0xb5e1858b0e8417 0x138e27284e30ba9 0x17563c280e90e7d) (w 0x2c3e0aa86211101 0x1b5a106c20d0531 0xf340554bbd8922 0x22164428784977f))) (q (q (w 0x4625e0c05f0275 0x29625e1c0070012 0xbf252cc00f1632 0x7e409a42fd8d06) (w 0x1cda0fcc30305ce 0xc2c5e04bc58226 0x2f1e06a80fe9783 0x2f2606a83090271)) (q (w 0x11324e4c2c11391 0x186c5cf4bcb887a 0x28f61208a3c973f 0x2f3608b81150e19) (w 0x82a5e7c05b0155 0x151c103420b8c06 0x1a1a5e8c05f03ba 0x176a0b0c15b02c2))))))) (q (q (q (q (q (q (w 0x2f4e31082b10886 0x2f5618182ff14c5 0x2f5e39d82b10f05 0x2f6621c82b115fd) (w 0x3c00580110ce5 0xc2c18487008ce7 0x2f76189832897b7 0x3c00580110ce1)) (q (w 0x2f860ad86c897bf 0x27da55fc251157d 0xb8a4fbc3430a92 0x15341da48bd917a) (w 0x2f960fa8af697c7 0x17a43794be7838e 0x1b842f586e897d3 0x2fb61be87d497d7))) (q (q (w 0x2fbe2f385eb0ec1 0x2fbc3aa85e90f3d 0x5540af86a497e3 0x1ac42f586aa97e7) (w 0x1ac42f386ba97eb 0x1cfc2f5873697ef 0x1854222847a97f3 0x2c385444581c2)) (q (w 0x2f7a23dc011001e 0x201425f4bdf8f62 0x11ee3cc847a900b 0x1f5a06cc0bf01b1) (w 0x17243cd4bfb8b92 0x2ffe1a384b697fb 0x1a7a57ac54315e9 0x1f021e8c78107a2)))) (q (q (q (w 0x2c0bb4c018956 0xce44244177801e 0x17ac3bb4c039252 0xd543fd4c058ea2) (w 0x1f043f4879c980f 0x19ce36886729813 0xea2038c0710d3d 0xa345d84205840a)) (q (w 0xea61488b70851b 0xb625b8c30717b5 0x12d41dc42d9861e 0x2576253895c8773) (w 0x2c32387c33f0e1d 0x12d45a14b0d8186 0x2d0e1888b4a896b 0x1f6a49cc6171271))) (q (q (w 0xc4455a47db8626 0x2d2e11f8bd0956b 0x222a576c55715d9 0x634588488b95d6) (w 0x24de2f389369623 0x253a5c7c163171d 0xc4c4e1494f8ab6 0x23e618c88f89387)) (q (w 0x2d3a54dc1511535 0xc645cf4b4f82a2 0x2afe2f38abe973f 0x25a246cc31111b1) (w 0x129c13b49698972 0x266e25c899a84ef 0x1fa213cc4e304f1 0xcec56344a7894e))))) (q (q (q (q (w 0x2b1e18d8b4489c7 0x24e2480c30f1201 0xc0c5a549398aa2 0x253e30f894e968b) (w 0x23624e1c61b1385 0xc540cb48d98c36 0x18fe575863e832f 0x82a4b4c31d12d1)) (q (w 0x52413b420b8c22 0x1a5424886869697 0x7ee0fd8af69763 0x129419b83a11251) (w 0x6442fd85f7084e 0xb2e16586ee97a3 0x2f6e34785eb0d29 0x11e2605cafb0bb5))) (q (q (w 0x1ac24d9c4d31366 0x303637486950296 0x303e37881430da9 0x275e267846b13ad) (w 0x1e6a1b3c3670ecd 0x215a088c6d30222 0x97c0bd4c118342 0x1d4c22187569827)) (q (w 0x1eec2ab877e8ea7 0x155c3bc47c98f92 0x303c35c4c158f4a 0x14ec10b83c6981f) (w 0x1d742f5879a982f 0x1d7c2a8875c9833 0x1e9c2a887a49837 0xb4e0e882d2983b)))) (q (q (q (w 0x29525f4cbe90dc1 0x1d7a380c7010bd2 0x110c3d34c1f8bd2 0x1d8a610c7c30f1e) (w 0x1d4c3b14c238bd2 0x309624887a08ea7 0x309e59a8b250dd1 0x30a63e185510f7d)) (q (w 0x12ba5bac07916e9 0x15443334c2b8576 0xc4c39446678ce2 0x3082394c4bb0b96) (w 0x172c2294c2d8b96 0xc1452c4c2f8886 0x76c52c4c3185ce 0x27440bd41db9862))) (q (q (w 0x296618382e504be 0x2996532853f0bf9 0x129e3cd84a70f79 0x30c637987e90dd1) (w 0x3ac0bc8a2705d5 0xb9412f81789867 0x122c5324c3585ce 0x5c4c584bf0b42)) (q (w 0x8ac2e284a71222 0x74451444a7802e 0x2d443eb84a694cb 0x1e042f38776894f) (w 0x17142e58884986f 0x2d443eb84a70886 0x56c52c86be894f 0x1afa442c4a702aa)))))) (q (q (q (q (q (w 0x4543274a59822e 0x5544428a590d7e 0x3022253c4a702b6 0x129c5a887d70b8a) (w 0x221603d89be894f 0x26fe1e683d917b6 0x2966067816301fd 0x1c02604c5c517e1)) (q (w 0x6040c181850b8a 0x30e618480108e03 0x2f064dc8bc10272 0x30ee06780390076) (w 0x25b66048b5112d9 0x25b261ec5e915e5 0xaec3ed44a7894e 0x2c0658087c892db))) (q (q (w 0x14dc0d084eb03b5 0x98446881df053e 0x10020edc1df05d6 0x1f4c02b85490146) (w 0x14ec0418221078e 0x9863e481e30712 0x130c1e789bf1809 0x26fe2e28be88803)) (q (w 0x98430a8c2f0801 0x129c5a884bb03b6 0x12c2e58b008803 0x1714468853c9603) (w 0x1004602c05100a6 0x78412f82ea8803 0x31062e28876987f 0x1f2a577caef0c49)))) (q (q (q (w 0x44c6208aef02a6 0x1bbc2a887c90f36 0x30fc60d855108a6 0x130c2b2832a82a7) (w 0x30bc2e581528acb 0x129c56b8667187e 0x171433541538802 0xbaa3e5c70b0bce)) (q (w 0x1c06380817b02f2 0x54c3808c3f1811 0x18520a9c401094e 0x24fc3c647018cce) (w 0x1e6c36984910b96 0x100438081150fea 0x2bba380c15316a2 0x1fcc3be80811882))) (q (q (w 0x42c3cd8971139e 0x1fd43c68153185e 0x1c065a884a70e02 0x1c022b2c5650c29) (w 0x6f415347018b96 0xc1427580110342 0x78450e85370602 0x30406285c511a2)) (q (w 0x1c043e58c090fe7 0x54e253840102a6 0x10060ad81550d7d 0x12f4380c1550c9d) (w 0x30c23e5c401060e 0x55437247f582aa 0x12ec1308614927f 0x273e0aa86ee84c3))))) (q (q (q (q (w 0x30d2577c2610e01 0x223c5e04c31860e 0x296408180390076 0x114c22188170552) (w 0x197c2e580cf0976 0x2fcc07584010976 0x100461889cf0282 0x129c5a88aef001a)) (q (w 0x45c2004aef82a6 0x2c0658086149783 0x310620081150e01 0x25142fc854b1871) (w 0xec44784771372 0x172c52c81030072 0x205c4c582a90b42 0x12ec32f8bf30282))) (q (q (w 0x2f461789cf0802 0x2c0462087010182 0x3060a98b5115de 0x343e58155137d) (w 0x223e0aa8bea8f97 0x1f2e20087cb1862 0x30224c5cbc1111d 0x3043e5898b1882)) (q (w 0x1e72060c4a702a6 0x1fcc0a9c75f0bd6 0x2aa3e5cc050ce2 0x30cc15347f38076) (w 0xaa415d81a10d72 0xc04182819717be 0x129c61a825f05da 0x65e06086710de2)))) (q (q (q (w 0x91a4c5c40715e5 0x122421884c306fa 0x44c3e4878f1316 0x1d7c378879d0b96) (w 0x65c123c6150182 0x30b45a884a704c2 0x1d7a0cbc0c10976 0x76e0ed8261987a)) (q (w 0x76c1308c3f0ce1 0x65e06084a7032e 0x76e0cb8b511601 0x30b412381151009) (w 0x65c0ed86710976 0x65c3e580c116a2 0x1bc20cbc0c1094e 0x3040cb81db82aa))) (q (q (w 0x65e2e287c48183 0x154430a83150de9 0x91e06087c30f7e 0x65e3d085e7032d) (w 0x1f12060c2470182 0x17ac2f3876312f2 0x55437a42478f42 0x23440f288da84c3)) (q (w 0x12fa253c0c10b8a 0x1ca461a831312fe 0x1f2e25386150e53 0x2b8c61884910da5) (w 0x1f2c2ac878d0886 0x129c39480170b96 0x30fc0f08a8e8e53 0x129e39484a70f97)))))))))) (q (q (q (q (q (w 0x122c1e685431805 0x1e1422184bf12e2 0x129c3cc80c10b96 0xae411744a78b8a) (w 0xf1c4f38538845f 0x14e60f183890106 0x206a389c7130685 0x122c1e688e912b6)) (q (w 0x2c42394c4bf12e2 0x201657a88db03ee 0x8ec0d08b090445 0x211c4db80110716) (w 0x256e2a185350d02 0x129c22984430e51 0x872253c5cb0182 0x1b5a394c23b0342))) (q (q (w 0x7942218c310e62 0x23445f788db1176 0x3042e285e70522 0x3ac5fb4731894e) (w 0x10ac1c080cb0576 0x122c47488490842 0xc043c2844306fe 0x30d42e5825f05da)) (q (w 0x236c2a181e50e16 0x171430688d117e2 0x32e06084a70e62 0x40a210c86b1869) (w 0xa0c13f44a782c6 0x236c46a817884ff 0xb7c5e88a668e63 0x454468854311b6)))) (q (q (q (w 0x30425d88d10e62 0x110c4aa42df8196 0x172c0bc845312b6 0x236c40288d51312) (w 0x30446880cb0a86 0x12c31240cb85be 0x171406542df80a6 0x18961df838a8197)) (q (w 0x1b92398c443153d 0x1ba437786f301ce 0x45c620486b82aa 0x15643fa49558802) (w 0x32c43e8017139e 0x21f61f588848feb 0x2dd23fac5c50fe9 0x25e625d865f047a))) (q (q (w 0x20224bfcc310801 0x21ac046808107d6 0x12ec32f84530e62 0x55437986e90b96) (w 0x32c3fa897912fe 0xd72046c5c50182 0xf24058835d8076 0x114c435808107d6)) (q (w 0x197c11e8bf30282 0x30bc2e585c50976 0x1fd4065808d12aa 0x554376408d8182) (w 0x1cd42ac8ad68197 0x2340cb808d0f7e 0x234429c8012832f 0x14e44bd87828a73))))) (w 0x4c5a887bf048e 0x171404680c1032e 0x48f 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,122406174417886809864421391),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,1116972981198831736),(11,95663820357678),(12,807170154911494033511581073480),(18,114363102478471),(27,65289410570967669760229511),(38,114363102224523),(42,133606769811486),(49,797222905616375946),(51,117660227911766),(56,8929151952371149299727),(69,113261375783055),(70,614087779472288341232139903070),(74,5354674989698251284291211659149318),(84,53199119357155448965939336),(93,534854176828936409132123234440),(96,614090803521052000414520320094),(99,133055739748507),(101,15368724513),(108,954862089062776981),(114,9187505493132019638479),(115,4243215057748501389391),(125,9187564037178396377293),(126,136905372303390),(134,616568194683299501421446242449),(136,1035913683047768091),(141,12483526811),(142,1026944424327389391),(145,9135411188751258165245873797788206449078548275226),(150,121508115734677),(158,9187564041576979857568),(169,131953878589552),(176,85771571437601),(182,516126),(183,14352026281799475060742),(185,37178785752499914044407826),(186,23757471843),(187,1026919682631073959),(188,94018043199622),(189,98416089710726),(190,124804368777350),(191,14905419600110310195234),(192,92918531571846),(193,95117554827398),(194,99515601338502),(201,23757373539),(203,614087779472468488516239368286),(207,12027736546106405347334),(215,119309226336310),(216,1035927981128999046),(217,1035927981531652230),(220,465521978620906287563681423374),(222,101716571013289),(230,16175038581),(233,1342097980676988938),(234,1342104577746755594),(237,131948912320545),(243,837765199746654346),(248,136351656902713),(252,6899861494274374975636),(253,1067478468093370536),(258,130302598029450),(261,4095447432779910086682),(262,33549979142802918573727766),(263,1085491220019650705),(266,33249260347934903093248014),(269,788223404620783751),(279,4722911452512169230353),(291,5030607089437724042208580666663006),(292,131953275027600),(298,11289920815357093109778),(302,124258639757450),(304,136347495702561),(306,1085491219147604103),(307,1089973376620331187),(308,1089971177462849682),(309,1089973376486105234),(310,752164363649351735),(314,247606446115904219445924741148),(315,4722803382066648186909),(316,2596448045215144054438988616368194),(319,14765433011),(326,134700644655253),(327,7674777879852872949902),(335,1017916331868340363),(357,1035941169831927838),(359,2434136767347830231678982132613144),(360,13557440685),(361,770182610516664370),(362,549472143847866394),(363,132505916514461),(364,549471593488007194),(367,8486466158036507517062),(382,8412557569709464420508),(395,1085492868750647441),(400,1026944424595751072),(401,508940846511816736),(407,66495642990271411838713888),(410,14794739153262386675778),(420,1085495067505434827),(421,414381198463688735),(430,69521130730605173451858054),(435,117654052954134),(437,132506990485703),(440,7416487435123968778406),(442,8855486620551492485288),(447,436900847076180000),(448,544969643799281696),(449,1486230763086635018),(455,517946946456313882),(458,102816284008602),(468,83568722632727),(474,1121528814205984976),(476,463918595744325646),(488,8929151952371149709393),(495,1026937277300465809),(503,1026944424327389329),(512,10469777441),(517,121510397894802),(520,1026944424863801489),(525,4722875423716425334801),(526,129757137559709),(527,9150688575525389566132),(528,6936818045462168944774),(540,819754099772031030),(546,21269879237803836386031532947890495513),(547,517964540790104138),(550,517963990832963606),(553,14362820694),(556,1121521666105204940),(561,1121521666105114777),(570,125359158403281),(573,98967590600794),(588,75264044999739703767072925),(595,65288783368158364753363089),(596,436896997308817433),(597,508960090381475872),(598,15839207605),(599,62126165450784),(600,13825204315),(602,3800421135787424604191),(603,396364600662286361),(606,846779546028187787),(611,75264192573692292235722913),(613,69521536640073127620591777),(620,8412728728488490205391),(621,8486322025257252348046),(623,1859799),(624,53332421574685),(625,1085491218744606873),(635,4243165518152532975645),(637,1049399193229639718),(643,124807925784691),(648,576490992094674969),(650,792729752825897095),(651,1085494517279621265),(657,1013423729169260689),(658,1117024664621465768),(659,1080992019110232232),(660,1117020816129196200),(661,1117024664621220008),(663,1121521666642018464),(672,32946918275615548856664098),(686,14905473675745324285998),(689,72846488535441069550313617),(690,2596450520792732942902645035040800),(691,247603725590029681966163705866),(703,8892393620597372199057),(705,37178933583191771301216339),(706,15838961803),(711,20273161109629445595854597023460556834),(712,522480784801194034),(715,1085481323207401670),(719,132502896615566),(723,1675403390463148084),(724,1067419639724433455),(731,1117027414004367540),(745,2454451369739769748374696164196384),(746,963870381855465495),(773,977328953398583327),(785,14351864145614343323654),(786,941364485930737802),(787,2312442300355490579888528234397714),(788,14315123789751604543522),(789,15089887040847405711394),(791,3318025),(793,14499591230488700059682),(794,1026942225639661710),(795,932341341543014539),(796,14499591248083033849922),(797,14610325770565971460142),(798,1491007),(799,1085489020795486384),(800,3186987),(801,132506319446221),(802,112434824135641616947281972),(803,2711851),(804,3186995),(805,963869287847886934),(806,1121530462130864233),(807,80273610948638),(808,8855450584058294812829),(809,14462751817976295047214),(810,3187043),(811,14942313105852063088706),(812,15052993570294320398402),(813,3187015),(814,3318087),(815,15033565217),(819,8855473063568490938479),(820,3252579),(821,1089951383434608754),(822,132506721845421),(823,102816082608270),(824,1080944184179867760),(825,810742502202245148),(826,396364600662482975),(827,136905037152473),(831,133606502326460),(832,16175038645),(833,1026919683100868776),(837,1026942225639629000),(855,8892380107599735521449),(864,9187505486533808849053),(865,4243161012903637934105),(877,9187505493131415257245),(891,40213528405346391552082718382009483407),(892,116560246309013),(894,103366643802266),(896,657601420891791393),(897,927840490828922958),(898,129757473112221),(899,14315123807345938333762),(901,80273610948698),(902,1008886590141939808),(903,1085495068646342861),(905,74962293182703809685225672),(907,391843957598208031),(909,1067478470241165512),(911,38689795687281932074868784),(916,1085468127255675049),(917,103366643630219),(918,57128644878783260614418486),(919,136905372598473),(937,9150593984536695742522),(964,963870386016665623),(995,95667176218673),(996,131956832059503),(997,6899906538516784431238),(998,60480119693379),(999,60480119693347),(1000,14765482157),(1001,113813011112078),(1002,508950193568473105),(1003,131956831797359),(1004,33247747651866065744683025),(1005,576491541783379985),(1006,4058747620858488348719),(1007,9150621011627119288416),(1008,783720353071489158),(1009,113813211979918),(1010,113813212225681),(1011,1026940026482163865),(1012,4722884457306241327166),(1013,12215238719),(1014,4722803380417380745247),(1015,1035930175721955355),(1016,4722861930511809888315),(1017,62871558931738411075223692),(1019,66524144877606),(1020,1026940026280878283),(1021,8412692695292820635790),(1022,33249260347934903160397866),(1023,7711315545692685795376),(1024,1094478076094898346),(1025,4722875423716157022240),(1026,9150675064176080535726),(1027,1080949679992578107),(1029,94012136865822),(1030,1835103),(1031,134702725243055),(1032,1094477525801844870),(1033,4169459590705384341542),(1034,4464621033075656671270),(1035,4722911480553876947000),(1036,16375980203),(1037,16175136976),(1038,1085497268139466959),(1039,16175087818),(1040,576493740873744415),(1041,1085491219751624864),(1042,963850593868234838),(1043,55314591967526261657600136),(1044,576493741612072992),(1045,1085491219751575712),(1046,4722803382616404000799),(1047,1753183),(1048,123157785616442),(1049,15033442394),(1050,707150362641645626),(1051,1026944424931369167),(1052,1026944424595808416),(1053,1040449725382910154),(1054,1026944423991443609),(1055,1085495068646301872),(1056,125359426871496),(1057,1013397887356977230),(1058,38690090848697359412887599),(1059,1876188),(1060,1117025764334338260),(1061,1117010367546572857),(1062,9150593984536427307062),(1063,1117015865104793657),(1064,1876156),(1065,131955220668446),(1066,103366643826827),(1067,102816149790886),(1068,129755929600175),(1069,133606502359210),(1070,1085492869623161041),(1071,53330005327897),(1072,16644055070),(1073,36876480672772091640733722),(1074,136353804197974),(1075,16644833409),(1076,133606502006965),(1078,9150675057029188059336),(1079,123708816728209),(1080,1040432130981970062),(1081,126457662529566),(1082,1035891143059628115),(1083,1089997560506671187),(1084,1035930179346415677),(1085,1089973374874959933),(1086,132505043869835),(1087,16643981407),(1088,576491541850488863),(1089,932325396946477102),(1090,114363102011531),(1091,1117027414004408500),(1092,4058499894839288782862),(1093,9150670557827942449320),(1094,846779546565255338),(1095,102262836568097),(1096,132505715417264),(1097,72846488431803294082859040),(1098,83568655515672),(1099,13557538989),(1100,4464503913093844484121),(1101,1040445877024596103),(1102,4722911482202070384665),(1103,26106183779),(1104,968388282986643591),(1105,8486466158589753508040),(1106,833263249520951440),(1107,4169401061505165950993),(1108,65289669010057027776749704),(1109,131949046661206),(1110,7651246166),(1111,1085492869623087313),(1112,8892375592454631850127),(1113,8053899350),(1114,5030634340139770394386162236645518),(1115,136355750281302),(1116,8053997654),(1117,7651115062),(1118,56826413369817163788238870),(1119,38689795687284131097870353),(1120,797207506949996576),(1121,851250702478409760),(1122,797207506949963808),(1123,544965794837291033),(1124,136349642858551),(1125,33248374904215516744073247),(1126,3800308533151081553942),(1127,1085492868750647503),(1128,16242229475),(1129,124256223715467),(1130,15167873163),(1131,15167774859),(1132,66524144861216),(1133,16175087786),(1134,9187505493132220924064),(1135,4722645738485893562397),(1136,102816149790862),(1137,14362001441),(1138,14764908605),(1139,120959903695019),(1140,16376537308),(1141,123153356161078),(1142,5276264235128024588330),(1143,4501523521823851372599),(1144,8744333213820420489264),(1145,2040035),(1146,1859767),(1147,52896777140706607632973856),(1148,463901001410535438),(1149,252231819058208793),(1150,4722875442959758254112),(1151,68916704763853643288092819),(1152,517946396499173398),(1153,15839494325),(1154,103915594293390),(1155,96218677321870),(1156,4501442453732627988506),(1157,1085481323139809415),(1158,73752592140407693953007696),(1159,1085497268072218825),(1160,851250702478344224),(1161,16376365229),(1162,1085491220020134095),(1163,65288746582760457151651976),(1164,131953073455153),(1165,131951059410991),(1166,4464621029226829250616),(1167,1103452285570973752),(1168,136903963140277),(1169,103366643810479),(1170,1080963428250878096),(1171,1026944424595816648),(1172,74962293209726508034818248),(1173,1026944424662982860),(1174,851282596235452572),(1175,4722911452513444487200),(1176,1121521666642092236),(1177,8412710712440176369806),(1178,133605428469948),(1179,4280162589091381600311),(1180,544997684567400496),(1181,1085491219147604166),(1182,1094477526070542490),(1183,113256207859745),(1184,123709823721632),(1185,15838453821),(1186,15839469781),(1187,1035945575999725773),(1188,136905507045596),(1189,4058644027621698166801),(1190,576493191117905937),(1191,508966138030972975),(1192,1121520017039089872),(1193,6715263390866586460175),(1194,842258351462817825),(1195,72846304018449742578434192),(1196,549501284328915006),(1197,41210976809211887126013780536073543818),(1198,436899197137412125),(1199,1026944424662892697),(1200,72845455022300008533983257),(1201,134702725243050),(1202,4464621029226963197977),(1203,114363102093451),(1204,576527827814703135),(1205,8117143917510097567776),(1206,4722911444265227984913),(1207,15168299213),(1208,4464548966684519170080),(1209,508936997617008665),(1210,1099010815867715793),(1211,69521130771167260804972683),(1214,8929070911221921120426),(1216,544997684231815238),(1217,14765367453),(1218,36875705900513246224801823),(1219,129757540491469),(1222,9187564041576979857624),(1223,289712427268365160154757873716),(1224,792729753094414482),(1225,1094504467327066318),(1226,4501415414540529909791),(1227,4722875423716425457696),(1228,932347939015483537),(1229,4722915984151893491743),(1230,1117025213773193430),(1231,544983389170819097),(1232,4058752127208774099023),(1233,3468402267055859392541),(1234,129757540368588),(1235,134156258123989),(1236,133606502310101),(1237,132506990485680),(1238,64383048328715367900954771),(1239,134155184070813),(1240,1026944424931295389),(1241,74961702814824861019668632),(1242,1089975025887764626),(1243,1117025764669882573),(1244,125359158263965),(1245,8929066404872709161106),(1246,463042773885921388897512120342),(1248,1117025764334338265),(1249,544965794635972625),(1250,927841586246377526),(1251,62871706699349633019265160),(1252,65288746528717261354746001),(1253,4722911448664348295199),(1254,136355885252787),(1255,126450683093025),(1256,103366643654795),(1257,16175014089),(1258,114363102503110),(1259,8892357587952867737753),(1260,103366643785882),(1261,797232803033186448),(1262,1085495068847775956),(1263,1090003616613032137),(1264,132506252288160),(1265,102816485294234),(1266,1090003614935138505),(1268,129757473317052),(1269,9150548930945954291766),(1270,96218878623886),(1271,1062974870412394684),(1272,134156593365165),(1273,8486479672687237652682),(1274,932356186829086859),(1275,1026944974083186888),(1276,112434602770209682158682194),(1277,1013430876330262673),(1278,569517707961641409315949715604),(1279,132506453745868),(1280,1008927826257715356),(1281,1094477525197996179),(1282,15089945614031377539106),(1283,8486322025257252274310),(1284,1094478076094660755),(1285,8117409653533988520083),(1286,544969643463671840),(1287,136355683721389),(1288,932341891634348177),(1289,1026944423991419033),(1290,8117414157133615882380),(1291,120958896971949),(1292,1049465169229701254),(1293,1040428282691272873),(1294,103366643761299),(1295,1085497266528559277),(1296,1103514961828012178),(1297,8929066404873044705419),(1298,680106771759169623),(1299,98416425255046),(1300,62125561430030),(1301,564555066033151200969620537478),(1302,1049465169229701263),(1303,1099001468609331356),(1304,11031603344631304355874),(1305,15235178663),(1306,1049399193229869094),(1307,15369633904),(1308,4169459590705384341518),(1309,8486511180284925698087),(1310,1085494517682217105),(1311,8412728726288862544029),(1312,4722645739035045396497),(1313,68917073748276913007493262),(1314,1121528814205796553),(1315,15168282794),(1316,1117015867252736089),(1317,8375664084311025746090),(1318,4722875422616041291807),(1319,396364601467789343),(1320,132506319282349),(1321,67707520536664406315245599),(1322,1089970077414260850),(1323,8412526042313250930856),(1324,55616380669045303061651592),(1325,846779546095444141),(1326,15839232093),(1327,846779546095444138),(1328,1121528814205788361),(1329,98967590600734),(1330,94015827861518),(1331,1117025764334076084),(1332,846779546699489450),(1333,842270998262898835),(1334,4501528034770401583191),(1335,38689205319407381053177873),(1336,1026933977020448906),(1337,102816753819818),(1338,8929066404873380405418),(1339,1117025214175502509),(1340,15168135341),(1341,15168037037),(1342,842269349196808334),(1343,824254950485901447),(1344,1117025214175510701),(1345,16175136944),(1346,846779545893945483),(1347,963870387493060671),(1348,136905507045564),(1349,7600878270131204579382),(1350,102816485359786),(1352,1017926778034184330),(1353,124258371461295),(1354,792729753027223687),(1355,56523923687580200839815198),(1356,788210208870621214),(1357,576493740806627345),(1358,846779546028318867),(1360,1103514963841310900),(1361,132506319184045),(1362,4722875446807511826479),(1363,6862765289160826945566),(1364,932325396946477086),(1365,123709890822174),(1366,4501523517975896342554),(1367,1085466478122246174),(1368,65289410570967669760229521),(1369,16241352734),(1370,576490991624912913),(1371,8892357587952868196564),(1372,136905036882101),(1373,9187577559523157278889),(1374,136905372426421),(1375,4243192539750297198647),(1376,8929233021562488823895),(1377,16376537276),(1378,576521231751929915),(1379,391843957598109727),(1380,15503081502),(1381,128104850071694),(1382,4722875450107926020113),(1383,117659958689855),(1384,8855364996965891448886),(1385,15839346731),(1386,8412728725739174199456),(1388,65288783476248604570755208),(1389,778327),(1390,495422350444281870),(1391,16174940336),(1392,72846488431799445792161824),(1393,4722803382617142657056),(1394,96768768458791),(1395,114912791191690),(1396,1876174),(1397,16175112368),(1398,3800470679781707800623),(1400,515045623493308057539496787994),(1403,1026919682631098536),(1404,9187582063122516156623),(1405,9150675058121249792105),(1406,9003002002154945085596),(1407,1116991675178483832),(1409,8929233055646141317142),(1410,85772310077578),(1411,549472143847800858),(1413,1085491768903205007),(1414,103366643605651),(1415,53330072436767),(1416,1117025764669620397),(1417,8412728729038313152669),(1418,124806650757288),(1419,103366643826731),(1420,8412557571359201657000),(1421,8929151952371149840465),(1422,914334090999971996),(1423,6789226075724801294471),(1424,842269348726972551),(1425,932341341542989959),(1426,85765866643483),(1427,4058499894839288782865),(1428,75264635327079107953885337),(1429,4243215040154167599151),(1430,96768767647783),(1431,963853886832238615),(1432,4501550550019692281918),(1433,1008905284121591904),(1434,85768014356507),(1435,963870386016215063),(1436,1035926881885814886),(1437,4464630029828476887065),(1438,9150620988537844391975),(1439,69520835262927374702329903),(1440,4058639521273291726862),(1441,576493741343498265),(1442,1085470326144606353),(1443,4722875423716425531439),(1444,33249260460538089728892942),(1445,4722803382066648178717),(1446,355810761995763743),(1447,576491541783371793),(1448,63),(1449,516143),(1450,126457662529583),(1451,1121528812259319953),(1452,1080965627274182828),(1453,16644964481),(1454,126454038577185),(1455,9150688561780017922200),(1456,3468402267055859392538),(1457,26598987721399481596559367),(1458,792729753027199111),(1459,13761780040724289822754),(1460,289712427748052568061948338210),(1461,737845511161783546451987890214),(1462,842269349196734606),(1463,914281307998478367),(1464,103915124400186),(1465,824254950418817166),(1466,96768768483467),(1467,932341891634380939),(1468,932345739992227975),(1469,601703543339235547127562600480),(1470,6530723929370099376160),(1471,576493741612138528),(1472,8892294512816187367510),(1473,576527829895462971),(1474,13893214378),(1475,132505044361386),(1476,1013428677307007121),(1477,846779545692635274),(1478,8412728726285708402833),(1479,1026944420635943057),(1480,4243161012903638130719),(1481,1094492369409720377),(1482,8892357580804700209309),(1483,1008910232930549856),(1484,136355347628144),(1485,896279553872953431),(1486,8412728726838752960665),(1487,544997681010171936),(1488,132505044066449),(1489,72540272038815958806691888),(1490,132506654736553),(1491,132505916629165),(1492,131955220668463),(1493,1116992772810154000),(1494,614073270923579870046956412960),(1495,1085481872895901865),(1496,702640713217318928),(1497,16174882992),(1498,85772310036623),(1499,1080949679992332315),(1500,123616354679154344234074141),(1501,123159664664662),(1502,8928926755895965884507),(1503,5903611203607747166289),(1505,10470252679),(1506,6863008500583537827867),(1507,55617266144289887205113992),(1508,8117382631936224346265),(1509,977344347165614102),(1510,8264983604474263158880),(1511,62870046285209169762017416),(1513,544992736026746935),(1514,851283145185796126),(1515,1117005969499996217),(1516,9150404814659709632569),(1517,102264246067216),(1518,576493740873867296),(1519,1080962878159519856),(1520,927827291655487521),(1521,1121528813870252237),(1522,1026919682966642856),(1523,1049464069583937707),(1524,133053390217246),(1525,12483256350),(1526,914292852065034257),(1528,16241868923),(1529,10201341985),(1530,102264782938136),(1531,133051108515864),(1532,102266796204086),(1533,131953677680751),(1534,12281757786),(1535,3800425643785433899033),(1536,73148867037304135663345696),(1539,69823878775441777262977166),(1541,5030636814202585928514251344511032),(1542,83572548124705),(1543,1080949682677350433),(1544,842273747444818089),(1545,842273747645841542),(1546,1035951073422860384),(1547,8707800065326412341423),(1548,126456320450662),(1549,1080990366889271354),(1550,1080990369439408224),(1551,1080966173405634672),(1552,9150666047630171045977),(1553,1116994970424639603),(1554,1116958684795871261),(1555,10469466139),(1556,1117024664419237999),(1557,544997680473178137),(1562,6936818045460759527558),(1563,133054732394574),(1565,564549020739889268130908872841),(1567,842273747377537171)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2554648,get4 s2554648 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2554648 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x256c29a848b16dd 0x1f2c3b18a771732 0x91c00686f50abe 0x1e8446880c1032e) (w 0x2bf20cbc5c5011a 0x12e43bb42479226 0x1ab2258c4b10dd2 0x12cc37744b9829a)) (q (w 0x12cc3cc45398f36 0x12cc37847318dda 0x12cc36e47358f3a 0x12cc37946dd8e4e) (w 0x172c41747278f3e 0x115c22e87128feb 0x90a404c3e708be 0x13ac2bb486b83c2))) (q (q (w 0x8a45ee491389d2 0x1936154864c92b7 0x1fd436f84b30e7d 0x25e61c2892a8feb) (w 0x20ec49485451255 0x20ee48a845d12f2 0x12ce3aa84b30dc1 0x1fd24bdc5c7105d)) (q (w 0x1174436497f8562 0x20344a884cd08ae 0x183c302890c92a3 0x21fc4bd85390a1e) (w 0xf3440683e70e6a 0x20bc258873112a2 0x25ec29c850f123e 0x1cd4302887f12fe)))) (q (q (q (w 0x1cc4417895107ce 0x20bc2de84b1101a 0xea61d48788921b 0x1e2648685c3105d) (w 0x1e22486cb1d0a79 0x247e40687311082 0x236c10b809d0ded 0xce41a683c915be)) (q (w 0x190c4958823123e 0x1cc4258880d07ce 0x2c7237bc82f09be 0x78429b89518be6) (w 0x143c30285d692f7 0x262e59587f49313 0x28142b483930ad9 0x11443318665066a))) (q (q (w 0x1f3448e816b01ea 0x12ec30786050f9e 0x1e2424f835f15b6 0x26242d285a309ca) (w 0x1b7404087350a1e 0x1174269897f1316 0x247c1a683c9101a 0x1c9c2e385390dee)) (q (w 0x12cc258882f10fe 0x13e42c38294866b 0x1fd430786130336 0x11444bd86dc88a3) (w 0x25fc24f8989066a 0x203448f834d078a 0x137c39384b10f12 0x14e437b87350a1e))))) (q (q (q (q (w 0x20dc43f882f0b8e 0x1cc42588789101a 0x20bc2de882f0b86 0x11462e189e4866b) (w 0x1a2258c3530875 0x1a605580b103fe 0x1f6a0ffc1f10655 0x7d443544b3855e)) (q (w 0x15ec29b8577038e 0x14e62dd88a289cb 0x20e22c3c461099d 0x77c50345a39256) (w 0x18163d883428b4b 0x1852307c5431349 0x51c3434613866a 0xcd44c2461582a2))) (q (q (w 0x199615788808cc7 0x1302343c93f0ef1 0x55437446dd866a 0x1c9e0ab86cc8def) (w 0x1cc637481470d99 0x268a351c14d0d45 0xcd425f4735866a 0x1e2619a8a6e897f)) (q (w 0x2e0a3e6c6f70f29 0x8fc23d47cf866a 0x8cc34d47f58482 0x1a8e0a386a2901b) (w 0x134a242c3350909 0x1a42417c3f502d2 0x1e0a348c6e502a2 0x186c3d048378c36)))) (q (q (q (w 0x1b3c0a386ea90d7 0x8f428b487f8802 0x33c07681008a2f 0x247e19a8ac4923b) (w 0x280249fc2f316fd 0x17ac331497b866e 0x261622e884092ff 0x1a8c35281570d7d)) (q (w 0x1a8e189899682af 0x262634d819b0d19 0x2d9228ac1ad0a29 0xcd4240498b8476) (w 0x265e23084d28903 0x5f2295cacb0a55 0x5e24d1c117022a 0xbb452f41df83be))) (q (q (w 0x21624dfc327044e 0x2cfa1d3c3a70736 0x66c3a449e7866a 0x8cc4404a018f76) (w 0x5ce0b985d6940b 0x2d2a52fc3351661 0x1a22537c57d079a 0xcaa547c6bf02b2)) (q (w 0x2f843bc49bf937e 0x98613087aa953f 0x2b163a081550dbd 0x21442a189ef1251) (w 0x2b5e28e857690a3 0x130230ac615151d 0xcd42438335075e 0x10c619a8430875f)))))) (q (q (q (q (q (w 0x121a260c3350985 0xcd42414487866a 0x10d619a84348907 0x10ca21bc335086d) (w 0xcd42444433866a 0x130e19a85d28913 0xeea1dbc335076d 0xcd41bf43bb866a)) (q (w 0x174e19a88a686ff 0x5a3f4c3350fd1 0xcd44b84017866a 0x25c619a8b60914f) (w 0x11123f8c3350fe1 0xcd44ac4445866a 0x218e19a886292b3 0x2321b3c33506cd))) (q (q (w 0xcd4060408d866a 0x159619a85648183 0x8920cbc335032d 0x97c150817b0042) (w 0x29fe0108a7e866b 0x1ed442083f30e5d 0x3ee07d89308e5f 0x2a3e237872f1229)) (q (w 0xd2256dc10f090d 0xd261f389310bc2 0x228c1a488411229 0x1ed42de85bb151e) (w 0x1cbc266434987ce 0x1ed4493472f88de 0x1ed4397884101f6 0x2a3e2dd87bc8e5f)))) (q (q (q (w 0x16ec3de83b91171 0x1e042e786f300de 0xfe434f83cd0692 0xea436f43498e5e) (w 0x38c21943a9966e 0x1cbe1d484328773 0x10d2577c4e7115d 0xb442bd4af381c6)) (q (w 0x16e41a445478a8e 0x88401181b095eb 0x2c061a38af295fb 0x882584cb25160d) (w 0x10da516c21d145a 0x7844864b2b880e 0x2cc61198820921b 0x2f8a59bc2ed0d45))) (q (q (w 0xe8c2fd4b3f87da 0x2dbe31f84d296c3 0xf5436e83970ad5 0x2dfe1e686dc872f) (w 0x1a7a5c1c9b9027d 0x153c50f4b998466 0x26e418b87f2943f 0x55437947f38942)) (q (w 0x40423a80b29783 0x2f7609780aa97a3 0x13425f0c0a3027d 0x127c268463f8c7e) (w 0x2fbe2ad861297c7 0x2b4e108837d15a5 0x14ea601c49f099d 0x20bc34f4c058746))))) (q (q (q (q (w 0x210436b847102b2 0x2f043d487b5093e 0x2f3e03d8bce9813 0x1042616c2b10e95) (w 0x30245e087a90f6a 0x1a7c0a886f29813 0x5343794c099812 0x2bea604cc090d76)) (q (w 0xf543c082791136 0x1a7c1e683cf07ae 0x30243b885d30982 0x26bc5f84c2f8f8a) (w 0x239c1734c31884a 0x1014246848291cf 0x42c08a866b185e 0x1aec3e0846311ce))) (q (q (w 0x30243cf844513fe 0x18243068601087a 0x1bcc5f8830706fa 0x15242fd44058f6a) (w 0x2fc418384050907 0x1f12202c7a90f22 0x2c6c3e0896101f6 0x1ed43c0806f076e)) (q (w 0x1a7c304860d087a 0x18044b5889c91cf 0x24c43e282bb0c1a 0x59435d88e7070a) (w 0x1e4420284d102ce 0x1fe41be86f31812 0xcba202cc310f6a 0xaec197c60d0c02)))) (q (q (q (w 0x1aec3e2843d1812 0x1ed44e0839d0fce 0xc1c5f8489d880a 0x227422c839d0bf6) (w 0x221a202c4050f6a 0x17e417282830bbe 0xcac13a83288507 0x8ac03b82110426)) (q (w 0x9d6304860d0c02 0xb8c2dd89cd0bf1 0x5c54881e111a2 0x1f04012878104ea) (w 0x1ed41a189ff06e6 0x183460487150f66 0x4543358483059a 0x48437983070506))) (q (q (w 0x9d65f88c31080a 0x2fc408b83070e55 0x256213ac2750507 0x1dc5a044058626) (w 0x10762a1841c8bbf 0x2b4a395cc2b0f89 0xedc2b5853f063a 0x9d45de489d8aa6)) (q (w 0x187c21e861306fe 0x1e7c21183130aaa 0xaec19248e79782 0x17e43e286bb05da) (w 0x239c3d4846908d6 0x108c189861f0456 0x23a43e04325884a 0xc962118425064a))))))) (q (q (q (q (q (q (w 0x22e2473c43f0f21 0xe64312444f889e 0x25664b9874a9173 0x269452a8ba511a1) (w 0x27bc1f58301060a 0x150c56f8bb307e2 0x8a4115869f0f82 0x25ae5f887b5044e)) (q (w 0x12444e0c3070dad 0xf341fb86dd13de 0x16ec3e249cd8f6a 0x171c3c8844315a7) (w 0x4bc09981f89683 0x1f442d884a50262 0x4c62a583050bee 0x7e622185c70f21))) (q (q (w 0xe7c25d8131141d 0x152c5f881dd0a76 0xd3c04b83c88263 0x127c420852f00ca) (w 0x4c43d485fb14ce 0xe7c1c5853711a2 0x152c29d82070092 0x1ed40c681dd060a)) (q (w 0x1554202406597e2 0x12fc30e87c0812f 0x4c63da843d13fe 0xf641e4807f0d3d) (w 0x1ea430e86dd079a 0x13921cfc3511812 0x150c467890b00fe 0x454335839f0f82)))) (q (q (q (w 0x1ed44dc849f0916 0x842202c1e50942 0xf243de806b0ab2 0x233c1b58227121e) (w 0x2d4c3da85431356 0x2d0410a87bc977b 0x2ef43e0855516a6 0x239c3834b538e66)) (q (w 0x1d41e48623069a 0x1d2c5a9806b00e6 0x30d41e683d5016a 0xe7c25f86dd02f2) (w 0x10145de87c10c3a 0x122c38a87710f66 0x127c3d484a103a2 0xc1c3da89b906be))) (q (q (w 0x30240f0873303ca 0xf3430e86dc80e7 0xd3c2cb83c50f82 0x302403988d10a66) (w 0x1ea43da89b90916 0x2c645464073893e 0x19ba03ac7b514aa 0x20c0bd41798352)) (q (w 0x97c535439f9646 0x5ec1518b22880b 0x78450342a384be 0x188e1a284368b2f) (w 0xbaa473c4070901 0xf344534a6b9632 0x2d4e1288716951b 0xfb438785190e25))))) (q (q (q (q (w 0x27725dec337067a 0xa142fc46af8d5e 0x30be07e86f49783 0x276a618c23b002d) (w 0xdf44734c33842e 0x30d61cd838a91cf 0x3e007800b1455 0x124102459f8b3e)) (q (w 0x2cca102c3c7015a 0x187c3d34a2b8c42 0x63c5154c398c42 0x28aa61ec1910316) (w 0x310655c85f7060a 0x1abc5d98c330a6d 0x21041a683c90a86 0x202448a84970936))) (q (q (w 0x219c5ad83e71226 0x30ce26f85c70b7a 0x236c50f867f11a1 0x1cda33fc9db0486) (w 0xd2c621c76311b2 0x23d42ca85f70602 0x218446d88d1162a 0x122c33f8a77042e)) (q (w 0x89c43588230282 0xdf42bb851f1356 0x243c1b5893b0792 0xf9c48989151082) (w 0x1f1233fcb5b10ce 0x150c33f49ab8c36 0x187c302467f96b6 0x70c2568af6988b)))) (q (q (q (w 0x15cc46785b10bca 0x30f40fac1f50aea 0x1474620457587ce 0x187c3e04c418af2) (w 0x2cae0748b2a988f 0x187c3c784070f39 0xb1c1628af69893 0x1bc4331875e9897)) (q (w 0x18040f0861f0f3a 0x1ff43a446638916 0x5c48d861f0f76 0x16e46238c490cc6) (w 0x180c26685bb0b7e 0x74433f8c330c0e 0x24643fe46639872 0x181e3038603002e))) (q (q (w 0x62414283750bc9 0x1eec30381e1061a 0x19fc2df85bb0e92 0xc3630f881903a2) (w 0x181e3af82af16a5 0x59418386f10d72 0x187c3c7830d0e92 0x17d429888391866)) (q (w 0x17e42dc8c470b7e 0x31141a085b1092e 0x198c61c83e107b6 0xed44a3430d8cfe) (w 0xed653088cf0686 0x20c427285751881 0x23cc29a837d0e6a 0x26e442086cf1066)))))) (q (q (q (q (q (w 0xed42d888e90916 0x30cc33f862114c2 0x244a331c30d0a86 0xc343318aeb0aea) (w 0xf9c61e430d8cfe 0x15bc4f745759226 0x2bf410e46638bca 0x19fc47988da8ffb)) (q (w 0x18843d44819861a 0x240c50f8a2a9063 0x23cc29b49198bf6 0x19fc186891b8a96) (w 0x2bf630f8bde95d7 0x25f43a489370ebd 0x17942df84c70b42 0x1e3c3ce86050a42))) (q (q (w 0xc345758afd0c3e 0x311c24d849709a6 0x30e4266867f0b72 0x1e72263cc331032) (w 0xdd41be861f0902 0x6242d985e50b76 0x16e46238c49098e 0x122c33f8c330c02)) (q (w 0xdd640c8c39099a 0xb8c62384f70ebd 0x233400b44818b72 0x9f41428480898f) (w 0xdd4245830d0cfe 0x1b543ce8c330f1e 0x30e4266849f0c3e 0x312421b44819032)))) (q (q (q (w 0x16e40718345188e 0x72c3a486b906f6 0x2f7c16182c70392 0x187c3c786050902) (w 0x126c24b867f1866 0xdd440c8c39099a 0x12062dc8c468587 0x1d7c12887170de1)) (q (w 0x16e453a8749188e 0x1e3c0c682a90b7e 0x30cc1ba82c30c3e 0xb0e40c830d0cfe) (w 0x2ab21bac2510ebd 0x16e429e8c4706fa 0x18043788bb711e6 0x30cc3c7867f061a))) (q (q (w 0xc3640c861f0f3a 0x1d2462383070c0d 0x187c2df85b90bf2 0xc340b286f10d72) (w 0x16c4619861f0f1e 0xd0441c84970cfe 0xb0c1f083db188a 0x1222161c8191872)) (q (w 0x11bc61c430d821e 0x186c57f44f796b6 0xb0c4e984f68c0f 0x19fe2dc883089ef) (w 0x114c25b861b0d79 0x10940b585f9060e 0x255c430834312be 0xb0c21e8c330106))))) (q (q (q (q (w 0x15d427b884109a2 0xee2212c86707ce 0x17243e2874d080e 0x10f423586bd0b82) (w 0x18c2bd48198c36 0x11e42a683ab02ca 0x1e4a031c8410686 0x1094031861b1032)) (q (w 0x30cc451886b0586 0x13441e3893b068a 0xf9c2ba84f71082 0x2cfc1a1406390ce) (w 0xeae1f384691146 0x30cc27b853900c5 0x23ac1dc86b2884b 0x101c161843d0c42))) (q (q (w 0x20cc6198bbb1062 0x10941ee84630b9e 0x13dc2ba80630756 0x18c2dc8c330586) (w 0xeae1ed8c4480c7 0x13dc23489f31872 0x2d6c1618c391866 0x18c5ad85bb00c6)) (q (w 0x2d6c2348c3880c7 0xb0c1c289ff188a 0x1ee4031c06309ee 0x28dc03144258c36) (w 0xf9c1d545398c3e 0x13dc16184690a72 0x30f403142c3884a 0x16ec43340638586)))) (q (q (q (w 0xeae30f86d48587 0x1bc2212c61f0f39 0x187c35c44f78c3e 0x206630f878e8a73) (w 0x10944a486c3188d 0x12dc1a283c5073a 0x2cfc27b85391032 0x133421e845f1262)) (q (w 0x1b0e03184d102d2 0x15ec23c809d180d 0x20c619b833d0a9a 0x27fa3fdc09d0ff5) (w 0x211c3618b5b1062 0x18c2688169099a 0x211c19e89fe8d87 0x2242418c4cd16b6))) (q (q (w 0x20c423c836d0ff6 0x13344238b5b1012 0x1b0c03184d102d2 0x25242038c468ff7) (w 0x10cc265839d084a 0x3842378469188a 0x18c27b81690a72 0x3ec21e845f1032)) (q (w 0x133426886c30ff6 0x150c48c40fb908e 0x219c0318c3916ae 0xfa461c40fb81f6) (w 0x30e21cec06307d6 0x79c46d44cb8a86 0x228c2dc897711a2 0x16ec2658a611572)))))))) (q (q (q (q (q (q (q (w 0x2b7c11f823d1456 0x18c61c8b57073a 0x132e43385bd10ce 0xf2229cc9d30685) (w 0x1b0e2bd836b013a 0x21044e9882b0a86 0x3ec26580630aea 0x31242404063873a)) (q (w 0x122c3008575890a 0x2d6a3fdc42516b6 0x43c3fd80630b7a 0x18c1d5842509ee) (w 0xe7407d84cb093e 0x18c310877880c7 0x219c2f0881a81f7 0x15cc33b439d9872))) (q (q (w 0x219c61c8c3d08ea 0xfc44ff43ab873a 0x132e1ce8c39187a 0xe8c2fa85e31505) (w 0x18c1d584cb07fa 0x30f423a8c3910ce 0x20da1b9c39d06e6 0xe761b980631262)) (q (w 0x1efa1a4c3491355 0xeae1b9861b1262 0x186c3a683b90d79 0x27fa1dcc5c9080e) (w 0xff61b983ed0682 0x211c1fe88af06e5 0x1d321fec373098a 0x10d430d86bd01c6)))) (q (q (q (w 0x17141d58347098b 0xe74235843d0b82 0x115c4328341067a 0xee2265c37308d2) (w 0xe7407383ab08d6 0xd2421e845710ca 0xdcc234886b0996 0xe3a1cec33d0682)) (q (w 0x39c435446985e6 0x10f449583ab10ca 0x132e031883706e6 0x6440c5818f0c0d) (w 0x19de24d89b68bc3 0x21aa3fdc61b0e99 0x24ac4af88650772 0x10f42f086770996))) (q (q (w 0x23a21dcc3730692 0x206c27485e31082 0xdcc1dc846f07fa 0xe7427787128773) (w 0xee42c08af50bc2 0xe761bc837307fa 0x181a265c61b0f7d 0xe742658519143e)) (q (w 0xdcc2c08af507fa 0xe761dc85fb1206 0x15da28ccb3d0425 0xeaa1cec3fd073a) (w 0x20dc21e8b010b82 0x24ac43287fb00c6 0xee42c08af50bc2 0x17844af86bd06e6))))) (q (q (q (q (w 0xdcc1dc858115ea 0xee41ce854d0b8a 0x17041dc439d8c36 0x21942e284c48757) (w 0x21941d584cb068e 0xe74420898508e2 0x160457a88370bc2 0xdcc21e80630772)) (q (w 0xeae30f87ba873b 0xee61ce85bb16b5 0xee41d580e70901 0x2d6c22f8819087a) (w 0xe742128373073a 0x18c30f877e81cf 0x39e1ce80e706e7 0x16fc3a480e3086d))) (q (q (w 0x16ec1d583470c3e 0x311c2de8819080e 0x1a721cecb5b0b72 0x1ae420884f71296) (w 0xeac40c8347073a 0x2d6c30185bb0b7a 0x13341e6861f0f62 0xe762128c3901ce)) (q (w 0x180427b8bb70ae9 0x109430f848b16b6 0x16f461c839d093e 0x16c42f2439d96b6) (w 0xc8641583208757 0x24621dccaf50cfd 0x183c1cc839b15ae 0x234443380630a6a)))) (q (q (q (w 0x219c1dc85810586 0xb0e1ce8543073a 0x2ada1dcc5b1134d 0xee61dc85f509da) (w 0xff642084c913c9 0x13342f6890f1081 0x18c26f860e884b 0xe7407384cd07da)) (q (w 0x1324228448190ce 0xc8403184811082 0x39c1ce88670bc2 0x135c536834888a3) (w 0x23a430789a90b42 0x1324457886b0a86 0xc84031860107da 0x39c1ce88670bc2))) (q (q (w 0x132a1a4c45110ca 0x264c28684d71342 0x150c1fe89dd0c1e 0x126c24b80630c06) (w 0x11444328349099a 0xe7443385e10642 0x150c1dc434981ce 0xfb657789a48773)) (q (w 0xfb44898a450685 0x150c1dc849b092e 0xfb608984888773 0xb0c07380630771) (w 0x1792161c39d0692 0x263441b434992ea 0xdcc07d80630ef6 0x16041fe80e70586)))))) (q (q (q (q (q (w 0x3ec190883715ea 0xb0c1b9877b01ce 0x111c3aa406380c6 0x2fc407e8b090ec2) (w 0x74457b8ab908a6 0x26e41768a1f11b6 0x17d42fb837d0916 0x14742ee85711146)) (q (w 0x23cc2dc89130a36 0x2202073c5bd15be 0x39c40d40fb80c6 0x197c5bf40e78b76) (w 0xb0e03183e707d6 0xc2c592838f11d5 0x2e5c37587570f52 0xbb42dc82c31666))) (q (q (w 0xb0e07383e70b9e 0xf8c0c7854f13dd 0xdcc36e8b3286e7 0xf9c32f83cd00c6) (w 0x1b04467437387d6 0xb0c1b9439d87c6 0x147455d42c381ce 0xdce0c588cf0b62)) (q (w 0x184a1dcc063064d 0xdcc161444780c6 0xd2c3ca42c381ce 0x14d41be86dd0eae) (w 0x16e42f288d10ade 0xf3403182850602 0x16cc1f583e70cbe 0x1d5a1a5c18d01fa)))) (q (q (q (w 0x1acc5a182f3157a 0xafc5bf86cf0e82 0xd2c1ce8663058a 0x6340c885b301fa) (w 0x197c1f180630586 0x39c2dd83eb07ce 0xafe2768af881fb 0x18c3a08b430d65)) (q (w 0xf9c32f83b88587 0xaa41768b5107d6 0x122c15f85f90692 0x1b72073c0e701fa) (w 0x150c4f740fd80c6 0xd263f58016857f 0xd2e29a83991349 0xdce5aa8aa30e45))) (q (q (w 0x184a1cec23714b5 0x16fc39d84518622 0x23a2240c06301ce 0x13162a18535186a) (w 0x1c0c28e823b1505 0x236c0f184c50b66 0x2d5439188f306e6 0xdce2dd80e70902)) (q (w 0xdcc07385b9186d 0xdce0a6851081cf 0x1834195864d0ad1 0x7844df44818c12) (w 0x13260e38524898b 0x74e1c1864703a5 0x1b221c1cba90c25 0x89c10e44cb828e))))) (q (q (q (q (w 0x144629f885889ef 0x2e4a28ec3eb0af5 0x56c36e45698b8a 0x1404336864a82b7) (w 0x7845c0821d1436 0x1f401980b08adf 0x17765ac81088aeb 0x275a2f0cbef0ee9)) (q (w 0xdfa2f1c4e31362 0x3bc41346078916 0x840804035806a 0x2cc05881290c8f) (w 0x2efc41641298066 0xfc4059464d8042 0xa41bd466380c2 0x36e21480da8cdb))) (q (q (w 0x19fe0c4818d0489 0xdca360c3d90db9 0x238c13b47038456 0x16e442584ae84ef) (w 0x238c04b85e70f22 0x9a2391c7850e4a 0x179c3c240c98192 0x20ba3f5c7910eeb)) (q (w 0x104442087fb88e2 0x8c411681729013 0x16e43c9850f0656 0x1e343c888e3016e) (w 0x154430982950532 0x17042b482cd0f1a 0x18c033873d0f22 0x154430940b7959e)))) (q (q (q (w 0x2b3c3f588b302e7 0x1cf405b82b10b02 0x59460140b780c6 0x2dc47184c4845b) (w 0x19c3918063159e 0x15a60d68b22816f 0x24842dc891112f9 0x89c567806311c6)) (q (w 0x65403381e1043a 0x2a423f5c723016e 0x17cc50e8825010a 0x19bc0f08537053e) (w 0x19c39187eb11e6 0x131205bc0b7032a 0x18c56780b71096 0x2de47180670e46))) (q (q (w 0x1c8e18089630bed 0x19c3f5c1e111b5 0x178a40cc0b70f1e 0x150c39145e382ca) (w 0x2064468856f03c2 0x15be05b878f00ce 0x89c40cc0630651 0x192c4be8ba505da)) (q (w 0x2a1c471872314ea 0x150c03388d10ade 0x2eca412c0b70f1e 0x224c4f783170486) (w 0x238c32585b31096 0x109c0318a870f16 0x1e3c2a185f70bf6 0x16ec5334827816e))))))) (q (q (q (q (q (q (w 0x20ae46881890a86 0x89c03188e31222 0x192c1808826905b 0x20b45d2482780ce) (w 0x1e3c2b78a87104e 0x20940ee88d1016e 0xac41c0482580ce 0x20b64e186928703)) (q (w 0x15bc3928a870bc1 0xf8c3c582be8bc3 0x20be05b878f0bc2 0x1e1413b83070d95) (w 0xf9c3c383cd00ce 0x20bc05b878f0bc2 0x209a13bc7910eea 0x2b7c40d81dd038e))) (q (q (w 0x15bc05b878f11b6 0x9de13b8067104a 0x9da2b7c5430959 0x2e04491427780c6) (w 0x19c13b8ac30b5e 0x2dea2f0c0b70f1e 0x2b3c031827711c6 0x230a2f0c5e105da)) (q (w 0xc5c41646cb91c6 0x1dd63c588e31126 0x1a4c11383170af9 0xd0c28f89c30656) (w 0x1e4c42587750a9a 0x1cf447185ab0b5a 0x9dc05b878f0f16 0x17843928acf00c6)))) (q (q (q (w 0x2b3c3658ac28a3f 0x2e4c05b878f00c6 0x147e13b864b0a3e 0x178428f8189104d) (w 0x1e4c42587748a3f 0xe7454485ad0e4a 0x147c182854f13e2 0x9dc05b878f0e7a)) (q (w 0x19e567806300ce 0x1b7a05bc5590c25 0xdac4204277896e 0x18044798bac873b) (w 0x1c8c4be82ed0c1a 0x23d41e285330a5a 0x12de2e0850317e2 0x180428288c110ad))) (q (q (w 0x1c8c4be82ed0c1a 0x23d41e285330a5a 0x147e2e0850317e2 0x12dc40481f1064d) (w 0x1804273851f002e 0xc1c25282ed0c1a 0x275419c88f31092 0x14cc296872312fa)) (q (w 0x140c5f888f5078a 0x1c9c5fb44b78b82 0x504604883d0bce 0x25f418384a5096e) (w 0x139c5f888490e46 0x14cc4ea88f311ea 0x170428183c50a5a 0x110432c44b78672))))) (q (q (q (q (w 0x85c1e4443f887e 0xd345d983e30a3f 0x14ce03187ce8a5b 0x1cd22a6c0630981) (w 0x155c30945ab8922 0x150c42445e180c6 0xec0508b828c97 0x1a4e2a188588cb3)) (q (w 0x122c3ce8bb7090d 0x1c962e5878e8d97 0x1c9e5a8814711bd 0x200433888d111a5) (w 0x6a421081ab143a 0xc145ef442183c2 0x10860d084210602 0x1cf608a81170ce1))) (q (q (w 0x17142e488d1053d 0x7f45ef429f8842 0xa16142821d037a 0x2d223baca69054d) (w 0xdf4378877f0f92 0x78429e806b010a 0x1e1e46887bb0cde 0x1e3a3c5c1510651)) (q (w 0x17142e485cb0f0e 0xa7c12f86710842 0xa9c1428774853f 0x2f7a142c421053e) (w 0xa1214fc2bd0582 0x12c338428583c2 0x1086142822514fe 0x1ec44828301001d)))) (q (q (q (w 0x6840d486710096 0xa1420282eb0842 0x1bc40a88820880b 0x1e4113869d00c6) (w 0xa84112821d066a 0x101614282ed080a 0xa84112804b0669 0x101417182e70543)) (q (w 0x1d8a142c1e1050a 0x51c36c43358562 0x1e74089875e880b 0x1d2c5cf87c48843) (w 0x1e1e38b86ea8eeb 0x2bca412c23b1435 0x27fc07348278892 0x15440fc87bc905b))) (q (q (w 0x1ef457d8018905f 0x1954221817503f2 0x1dc422587070cb6 0x20bc1ea83650f66) (w 0xed200cc7c5079e 0x110c25f41758a8a 0x30240fc84be876b 0x195604b87c08897)) (q (w 0x14f2417c2b115a5 0xc9a418c38903c6 0x20bc1954833905e 0x20de0748436905f) (w 0x1ed442083fd13c1 0x212e18d816c9093 0x218603b83cf1139 0x1f02432c87b0651)))))) (q (q (q (q (q (w 0x1ef4468855111b6 0x21ae1cc89c690cf 0x2ac2038c071076d 0x19441fd488182c6) (w 0x2b7c0e3881a87f7 0x208630088208ca3 0x224652a85e708f5 0x183434a87d90dd1)) (q (w 0x11f41db48a38c12 0xf4430486010dba 0x224a1e8c5e7186e 0x21443e285c9185a) (w 0x8fc52a83011572 0x273432889e515be 0x2fc4306860107a2 0x150c61b80770bce))) (q (q (w 0xf4661b85e71802 0x19040ea80411715 0xbe40f681b70c52 0x84c194832b05da) (w 0xb34304860d0c02 0x7443d9871517e2 0x179c36b814712d6 0x14dc2f98a1c8083)) (q (w 0xd441a7866b11a2 0x30dc1f783c9110a 0x1ac03680770d3e 0x210424b81d117e2) (w 0x179c24f80410f6a 0x27744ef88da8083 0x6de3da8841092e 0x1ed44ee89590f81)))) (q (q (q (w 0x10410847158672 0xd0c17684829167 0x18044b583250652 0x210426687b50c1a) (w 0x30aa192cc090f6a 0x2fdc23787c51812 0x120e4e987c108e2 0xaec24184c50e65)) (q (w 0x11bc23887c517ee 0x30245f8860d0c02 0x1d2c15784c488df 0x2fc4604860d0c02) (w 0xaec60587c08907 0x22ec3e287eb0892 0xa442e485bf11ea 0x120e5f886010906))) (q (q (w 0x14dc0b289510999 0x22ee41e811d0a7a 0x1c658d860900e1 0x1ccc29b88f51445) (w 0xdf41c5805300e2 0x23c461b8bf10a76 0x2c6c19b86090c02 0x1f62038c7fb0f82)) (q (w 0x106304860d0082 0x78445d84b711a1 0x133411980410e66 0x1e7c5f8811d1566) (w 0xcdc3da895f0672 0x12de3e087fb0d3e 0x15ac288c37d0a21 0x18041198b1b0faa))))) (q (q (q (q (w 0x1a7c61b8bf10c12 0x234427f881a8fb3 0x59426844ff8fd6 0x257c49348bb893e) (w 0x20243ec8b85096e 0x13fc3e081e10f6a 0x241c12544b797e2 0xc96237832489ff)) (q (w 0x22ce304860d1165 0x230e304860d0421 0x1d2c466c5bf0f89 0x12bc4b988d38576) (w 0x16fc39548df9812 0x276c56f472b9812 0x1c52475c1b70ca2 0xf245fb836f0e56))) (q (q (w 0x1dc34f8c371012 0x1e7c459804100d6 0x21043e0896b1812 0x1bcc19284cd0f6a) (w 0x180403b889c8083 0x1f044b58c370de6 0x237c5fb4715879a 0x27a41768a9a8e57)) (q (w 0x1a7c559856b0a7e 0xf3438a811d07d2 0x182430087c10082 0xafa020c96b0f6a) (w 0x183430083f31222 0x23aa1f9c96b0f6a 0x134c42088490d86 0x150c1f98325099a)))) (q (q (q (w 0x82460487b50082 0x234428189f48083 0x243408c8b1d0fb2 0x78450e86fd1566) (w 0x120c5fb432597e2 0x1f04192816507e7 0x17ea192c0410e66 0x2342281c543036e)) (q (w 0x274486866f0a0a 0x248c281832502ce 0x2fc4020873303c2 0x30445a1874a864b) (w 0x202411c8bf71566 0x10439987b50c02 0xc041828a5505da 0x1892281cbf1064a))) (q (q (w 0x2344523853d11ae 0x23040f088e11436 0x1804559816b096e 0x1043998c090c1a) (w 0xc1452a830705da 0x140c5f883250602 0x8840dd866e864b 0x11cc43641bb83c2)) (q (w 0x133c1f987b508d6 0xc9402087331282 0xfcc237884087e7 0x2e64038446f8f6a) (w 0x134c41c86bb07ea 0x6dc3e0846f0906 0x78419283f31082 0x1ed45f880410e66))))))))) (q (q (q (q (q (q (q (q (w 0x17e44b1897c8083 0x17bc2f2801880e3 0x14dc3e084bf0262 0x7044688a83148e) (w 0x12445a581bd1436 0xc1c18286d705fa 0x1ed43008923043a 0x78402087a90f3e)) (q (w 0x234412e413197e2 0x25f433585c9010a 0x1b5c1838283143a 0x1f0434f83d91696) (w 0x29540dd823b0472 0x1043d4879f0c02 0x285a0dbcbf103c2 0x2fc409881b7060a))) (q (q (w 0x4c602087a902aa 0x248c3e28b7d0e95 0x634180892100ea 0x183430081310312) (w 0x1ea40aa8bf103c2 0x56a098c6f30082 0x194436b83cd0922 0x1f442fd8a55060e)) (q (w 0x1e7c5f886010a86 0x1f020adc0410f52 0x6de29f85430ad6 0x1bcc3cf86011695) (w 0xca212ec0410f52 0x554192c60d0c02 0x2f0c4b3866a87e7 0xfcc17682e7143a)))) (q (q (q (w 0x12441e8825d079a 0x25ac3cf8bf10242 0x5543068131002e 0x97602087a90de6) (w 0x6de3048601036d 0x4c400b896b0bf6 0x97436b83070c1a 0xd441bd43f397e2)) (q (w 0x295433585210076 0x35406785b70686 0x17721bdc7b501ae 0x4fc33581290142) (w 0x58c1bd8a0b0272 0x1a7c39580a1860e 0xf641418275186e 0x15242a187c110c2))) (q (q (w 0x18043e885fb0bf2 0x1834098801712d6 0xc1c02087a90de6 0xfcc094c3cd17e2) (w 0xdc209fc25d0dae 0xd0c05d81b3013a 0x16c401283c7078a 0x17e42a485310142)) (q (w 0xbb462580390bf6 0x2d0438183290d76 0x24842df8a550e96 0x183400b896b0f6a) (w 0x2fc409f81dd03ca 0x55430081310f82 0x10f402087a90de6 0xf6434f83cd0032))))) (q (q (q (q (w 0x1ea43e083cf186e 0x180425f40198082 0x4a436b402582aa 0x1e7c00c80250922) (w 0x6602087a90de6 0x6600c868102b5 0x6dc24889c10bf5 0x1e7c5f886010dba)) (q (w 0x1834098801712d6 0x1043d486f302aa 0x266439940198032 0xf3c34f8c3712d6) (w 0xf3456f87c107b2 0x89c02087a917e2 0x14dc50d88d0804b 0xc0418285f314aa))) (q (q (w 0x1b72050c1e11246 0x1043d48601004a 0x1b72012c0190916 0x122c02087a90c02) (w 0x23b41e340bb8032 0x30dc05d83cd0253 0x150c29887c1129e 0x1043d486090a7e)) (q (w 0x7443068017004a 0x27bc1cd81288263 0xf44039897b094a 0x1e7c3da8bf10c12) (w 0x9424580410f52 0x109c0e8860d002e 0x1ce37980190bee 0x6405081298262)))) (q (q (q (w 0x94300891117e2 0x180448841318c1a 0x56e012813f8c1a 0x2fc40dbc5bf12f9) (w 0x4bc03f80ac84bb 0xb9c01c866b0232 0x221446f86bb143a 0xf641e7869f186e)) (q (w 0x2b7c03287c114aa 0x5c02087a9079a 0x18345f880190142 0x180436e815b0262) (w 0x6424580410f52 0x6340c4807480cb 0x17b42318480815b 0x1c8c3ba86bb0a7e))) (q (q (w 0x943da860111be 0x284056860d002e 0x30dc5c28bf10032 0x1ea403280bb079e) (w 0xafa050c1310082 0x4c656f80ad9766 0x19418080a10f82 0x1ca032c7b517e2)) (q (w 0x1ce2a18025027e 0x23442dd844b0f89 0x1ea4300807311b6 0x1ce00c848b0082) (w 0x774050c91b141d 0x19fc12e413f97e2 0x56e03280730252 0x17c41bf843d0bc9)))))) (q (q (q (q (q (w 0x122c02087a902b6 0x9140e38b590032 0x56e0328073027e 0x3045e181630069) (w 0x1aec173812d0b92 0x1dd417682bb0252 0x56c3e283290656 0x19fc124813f048a)) (q (w 0x180400b80730f82 0x1043d48bf10c1a 0x1ce03280250032 0x2242012c0250649) (w 0x150c11d82370e46 0x19aa060cbf103c2 0x16144688c350ad2 0x4a60f0853710b2))) (q (q (w 0x220c03a828f0cdd 0xf3c34f8c370472 0x152c05d83cd07b2 0x287406087c10252) (w 0x78401282ed0dfa 0x1ea45f880730412 0x302403280190082 0x960a886e88033)) (q (w 0x1a5437b88090f29 0x179c3cc80250083 0x122c36040258032 0xa8c53840658c02) (w 0x92c51081bb0096 0x194039c7d10bf2 0xb8c37e80250f32 0x3043ce81e1143a)))) (q (q (q (w 0x642f38bf11246 0x1cc49140658122 0x78450e82e30dfa 0x258c5508a2080e7) (w 0x1d60f08a1d05c6 0x7144be82a10209 0x152c1258189037a 0x257c37c80750bee)) (q (w 0x1cc24f849b092e 0x1e6404880650f2a 0x3040f082e30dfa 0x2fc400c85e71246) (w 0x257c01d810880cb 0x2aca039c1691082 0x20d409780ff0c9a 0x18044bd803b02c6))) (q (q (w 0x1e542458bf1059a 0x243203ac0190bce 0x42404e866f1466 0x1d41a184231372) (w 0x1bf4539828100e6 0x9fc1d38799004a 0x1a5411c82351122 0x642f3892300ca)) (q (w 0x2465f881e105c6 0x40c0d885c701e5 0x26c05280330cde 0x1d41a184230122) (w 0x29cc14083a700e6 0x8d44488b1904fe 0x287403286950472 0x1e6449186fd05c6))))) (q (q (q (q (w 0x642f3802503c2 0x2344548406597e2 0x8e404080791436 0x1e72039c1bb03c2) (w 0x8740e08a830836 0x940f0860d0c02 0x2244039869505da 0x2fc40328301060a)) (q (w 0xbb446080190bce 0x94306860100ca 0xc041828890804b 0x8cc3ce406597e2) (w 0x7040398a830d2a 0x89c491821d00ca 0x2fc40f080190bce 0xaec0db87a080eb))) (q (q (w 0x574194832b05da 0x18040c480730d2a 0x78400c85e70c1a 0x1d40128bf717e2) (w 0x23442e4873e80e7 0x2acc6068a910cca 0x12c3858b21010a 0x945fb86010432)) (q (w 0x642f3892300ea 0x1cc0328a1d0dfa 0x29ea03acbf103c2 0x24658c81ab11a2) (w 0x1cfc04dc2af0529 0x1d433781950122 0x1cc03282e3049a 0x642f387990c1a)))) (q (q (q (w 0x945fb8bf103c2 0x1ce0628bb4804b 0x183401288c3002d 0x2764448407580d6) (w 0x1e52048cbf100ca 0x12bc0a086f71086 0x23c47d83ad17ee 0x183401280171566)) (q (w 0x1e7400c85e70e7e 0x2440e181cb1506 0x9a4004800d018a 0xaa412680190bce) (w 0x2a0c3ce409184fa 0x24614e8090813b 0x1e5205dc4af0f39 0x1a543e388bb117e))) (q (q (w 0x1fc1df879d0a7e 0x29c446d853d0a6e 0x12c039870b11ea 0x3063cc86090c02) (w 0x23d446d86a30f39 0xbb418387310c02 0x642f380c105ce 0x97c3068025002e)) (q (w 0x28a43ce40c197e2 0xb6c2df8a670a86 0x4a612b806b03a2 0x236c3d08c2b0f39) (w 0x534097c8f50b7e 0x4a455980c117ee 0x179c3068025002e 0x2932060cbf10032))))))) (q (q (q (q (q (q (w 0x2e843ce41298c02 0xc1c03287310252 0x2874043808f05da 0x179c5f88009001a) (w 0x183401280170032 0x19945fb41299566 0x1bdc11580ff027f 0x1e543ce80210036)) (q (w 0x49c24f85430e16 0x9fc391804b00e6 0x26d413482e70502 0x2fc43008ab30252) (w 0x2443068025002e 0x642f380c10e7e 0x53407f8bf68253 0xabc47d415b8282))) (q (q (w 0x6de51c879c8363 0xe407f809f0ca2 0x30c05f80110fc2 0x1e64304800904b2) (w 0x2443068025002e 0x2fc409481dd03a2 0x1cfc55981b117ee 0x93400c85e70182)) (q (w 0x2b0c0db409180d6 0x74416d80911442 0x2fc430480c10252 0x9400b80190bce) (w 0x1d2048c06b0c1a 0x5c1158091162e 0x2fc4180860d004a 0x84215810080eb)))) (q (q (q (w 0x1c2c01c895f0b6e 0x215423d8549021a 0x127c3e885fb0bf2 0xc1c5fb86950f2a) (w 0x1cc40a681510dee 0x179c3cc8bf10282 0x27e55980910032 0x306304860d0371)) (q (w 0x8ac048806b17e2 0x2cdc3068025002e 0x5c3008075013e 0x22e203ac60d004a) (w 0x89c5d2409f809e 0x7444688add021b 0x194404f853b0a6a 0x9400b860900ca))) (q (q (w 0x4a62a1806b0c1a 0x22e18b88cf0115 0x22c56f82270181 0x4a42fd8ac3084e) (w 0x9400b879917e2 0x150c048806b0c1a 0x642f380750f3a 0x22e08a813480eb)) (q (w 0x89c12080650181 0x5c5f885430a3a 0x21c048806b0c1a 0x1d4004800d011e) (w 0x2cdc0604129804a 0x2fc40dbc22b0c02 0x4a43ce809100d6 0x9400b80190bce))))) (q (q (q (q (w 0x20f43ca40918c1a 0x5040a686f717ee 0x24006808f0122 0x179c3cc8ab300ea) (w 0x21b203ac0250032 0x2e8a048c46b08e2 0xdf429d853f0a86 0x179c3048601076e)) (q (w 0xaf423d41298032 0x180440141b98582 0x71e561867e8383 0xb8c50e897d1442) (w 0x28840e3826884bb 0x5a42118a2e838f 0x2fdc0828a5901fe 0x17e43ce824912e6))) (q (q (w 0x5c00c85e71586 0x2acc0ad860d004a 0x1f8c47e8c3684eb 0x221c0b484630f2a) (w 0x2fdc08280ff087a 0x18043ce824912e6 0x183401280170f32 0x642f3873f00ea)) (q (w 0x7d20adcab302b6 0x20ac533834b08ea 0x56c2a185fb0ca2 0x2fc5f281c504ea) (w 0x1e640e38b0d04b2 0x97400c85e70e7e 0x224a0e3cbf1004a 0xfac55c87a10562)))) (q (q (q (w 0x1dc34a8c370fea 0x2fc430080c100da 0x9400b80190bce 0x150c1138ab30c1a) (w 0x1bdc24f879483eb 0x17ec0fa827d8e62 0x7d600c85e70a86 0x56a140c12717b9)) (q (w 0x30dc1ef8281160a 0x109c09680c100ee 0x5c3cc85f70bf6 0x89c55980750c1a) (w 0x92433f82e503ca 0x71c0fa8245038a 0x77400c85e70e7e 0xa0e5f8802504ba))) (q (q (w 0x79408c8b0504e9 0xf7c140427597e2 0x1dc61b82750942 0x1e642f6812d0182) (w 0x183400b80190bce 0xb941138ab300ea 0x9140e282490cfe 0x2fc40ee802503ea)) (q (w 0x4b60538be08183 0x1e641e383df0856 0x9d44658c3684eb 0x183401280170c12) (w 0x642f38ab300ea 0x56a13ac5f9044e 0x17e413a8b05051a 0x71414185310182)))))) (q (q (q (q (q (w 0x7d433f8249048a 0x179c39f81c705ca 0x7740f281d10032 0x3065f8802504ba) (w 0x2d64452856f0fe9 0x77400c85e70182 0x3065f8802504ba 0xbb418387310651)) (q (w 0x2fc430082270182 0x30600c85e70c1a 0x73c01c8b270d29 0x18d42f2415b858e) (w 0x7a423d85b31242 0xab4129800502fe 0x2b1c444829b0556 0x18342de87850baa))) (q (q (w 0x1da43cb87990c12 0xb142f3873f0e12 0x1653c85e708f6 0x81c29d80491869) (w 0x1260ee854b0fa2 0x2ae42d985491651 0x12444841c7858a 0x234403a8065000a)) (q (w 0x2fdc0e3822b09de 0x304541879d0e06 0x9400b819b1566 0x1e6439f86010c1a) (w 0x165f880190bce 0x1f8c1ef84630755 0x222403686950792 0xa6c2c58aed186e)))) (q (q (q (w 0xb1c2de87850baa 0x8ac3818bf7000a 0x18243008a830f3a 0x30455980750f32) (w 0x183401280170336 0x1600c85e70e7e 0x183414d858b09f1 0x1752024c19b0c12)) (q (w 0x1428680490b7a 0x183401280171566 0x1600c85e70e7e 0xac43068025098d) (w 0x12600c85e70e7e 0x1063cc81510081 0x2720e7c6010fb5 0x269204ec50d0a1e))) (q (q (w 0x150c56f83f10a3a 0xac40e786950176 0x12406f8bf70082 0x13bc46880050f42) (w 0x2acc3068025002e 0x30400c85e70e7e 0xac42dd87a0800b 0x9400b84af0083)) (q (w 0x642f386f70c1a 0x12600c85e70f36 0x12205dc3c9186d 0x642f3873f000a) (w 0x27a417688208093 0x4763cc83c9023a 0x30dc09481d11145 0x1b42b5853f023a))))) (q (q (q (q (w 0x182430088090d2a 0x8ac55980750f32 0x1e543068025002e 0x4fc00c85e70092) (w 0x8ac39f8ab30c02 0x179c3068025002e 0x1d405d411d8032 0x8440e880708177)) (q (w 0xe401d80651082 0x1a545fb81690162 0x2ec03b83d30cca 0x1824300811d079a) (w 0x2acc03a879917e2 0x9400b822b0182 0x1243ca873f0c1a 0x1a5205dc0190bce))) (q (q (w 0x54413e8bf70822 0x1e545598799029a 0x2ec00c85e70092 0x2e9403289ee8093) (w 0x1e742a18adf1766 0x1e64002879b0092 0x1606080190bce 0x23441a583bd0a69)) (q (w 0x2ecc4f78065174a 0x179c3cc854315be 0x12600280c10032 0xbb418387310d45) (w 0x1834012801717e2 0x179c30080490f3a 0x10a44fe40bb8032 0x16c416385f90b7a)))) (q (q (q (w 0x1e842d48a66823b 0x27dc236811c8253 0x23443ce87990252 0x56a08ec1890f36) (w 0xd6c015812909f6 0x3043048189023a 0x2fdc1158005068a 0x9400b819b0e06)) (q (w 0x1243ce8ab30c1a 0x1e6c05d873f0c02 0x29d205dc0190bce 0x205208ec47b03ba) (w 0x66c00283450c12 0x1e743068025002e 0x642f3873f0092 0x6cc0ad811c8253))) (q (q (w 0x18241b78351038e 0x14060879917e2 0x1e84300870317ee 0x66c5a68c370252) (w 0x1e74115873f0f36 0x5c00c85e70092 0x16559860d004a 0x2ec29381c70239)) (q (w 0x1c0c5fb879917e2 0x2acc3068025002e 0x1cfc30080490f3a 0x179c3cd81290f42) (w 0x1e72002c0050032 0x642f380490382 0x2ee3068025002e 0x210c038807714c9)))))))) (q (q (q (q (q (q (w 0x9f41838bf70f2a 0x504398814d0dee 0x1834012801717e2 0x179c024879d1566) (w 0x10405d40498032 0x642f3873f0092 0x1062df8005800a 0x12024c8f50009)) (q (w 0x5a427240718b92 0x19dc307882307ce 0xb6c58f40bb8a86 0x1965f8800500ca) (w 0x21442fd890b1869 0x1e5404680ef00ca 0x6e43d080750c02 0x179c0028041141e))) (q (q (w 0x7942a185350032 0x1c45f8804911b6 0x19dc4af80ba80cb 0x1e645f8804900ca) (w 0x12602080190bce 0x182430087ff0999 0x1963ce850f0456 0x9400b884117fa)) (q (w 0x12400287a10c1a 0x179c3cc80410122 0xa9408240718032 0x6dc37c8b19007a) (w 0x1940a8806d093e 0x1724404879b0d2a 0x1e6404880710672 0x283c0dc87a11566)))) (q (q (q (w 0x1e740028bf10082 0x5c00c85e70092 0x1c7a01ec60d004a 0x19611586090c02) (w 0xf241a285830861 0x1e142218aa5079a 0x143c0328c370b96 0xf43ca85c90f36)) (q (w 0x1043d080750c02 0x1243ce822b000a 0x9400b80190bce 0x30ac3d0403d8c1a) (w 0x5c00c85e70b7e 0x534002860d004a 0x106559803d17ee 0x11242ed82270139))) (q (q (w 0x1e843cd82110576 0x4bc2df85c903a2 0x642f386090c02 0x143068025002e) (w 0x2acc01e8bf7029a 0x2ae42e488b4807b 0x14741f587f51036 0x1b403b8695186e)) (q (w 0x9400b879917e2 0x1455980750c1a 0x179c020879d0a86 0x172c00240258032) (w 0x1401e8784800b 0x1600c85e7004a 0x6630f81511661 0x874012c2370d05))))) (q (q (q (q (w 0x184a01ec2570e52 0x53437540418fae 0x184a024cbf30d66 0x59c46e4065800a) (w 0x3012038c9b110de 0xc4c30940758732 0x32c3d1407780c6 0x3060f085368177)) (q (w 0xb7a065c5eb0f29 0x2102028c05110e2 0x244c41c84d113a6 0x2d7c2fc411d87ce) (w 0x2041e441298b96 0x4fe1f38912825f 0x1b920adc4430981 0x63453a419b8972))) (q (q (w 0x6de1828a548367 0x2b320dcc60112b5 0x7ea0e0c6090c02 0xcf438741c789d6) (w 0x77630f86a2839f 0x20520fac55b0bbd 0x186404641fb8aa2 0x81e30e8396811b)) (q (w 0x20f2122c5eb07d9 0xc4c409424982d2 0x8be30d822e84a7 0x84212ec9131251) (w 0xf9c41d4211863a 0x8562ac821484eb 0x2812140c31b0531 0x62c35742838c3e)))) (q (q (q (w 0xa3e19f8bbc851b 0x2420b8c1710acd 0x12c028409188e6 0x6e60a881b880a3) (w 0x21120a7c14f0889 0xfac36142958c2e 0xa8619c83fa853b 0x15920e0c3d30381)) (q (w 0x180c1d742a38c42 0xaee0b187f2854b 0x2062160c4ed0849 0x173c04642c5862a) (w 0x94e2aa8252811b 0x852163c617102d 0x54414142158632 0x14600380508507))) (q (q (w 0x20da150c33d0541 0x2145b242db868e 0xc141808b1485bf 0xb6e16d8782862b) (w 0x1b7a10dc21b15fd 0x13c40cf43198562 0xc7405c8436863b 0xc961198322863b)) (q (w 0x191412a80030639 0x18a432e867d0c92 0x9bc17d817f0c56 0x1c5c193832b036a) (w 0xe15880e9158e 0x6d63e9871b078d 0x1a0a12ac8d70375 0x954548431d84fe)))))) (q (q (q (q (w 0x15ec5f3857684ab 0xd6e52385450696 0x47a0ecc1d90ff9 0x3404443718096) (w 0xc6437a437b8012 0xcd619a8736872f 0xe663a482b10f85 0x1bc21adc35b0c1d)) (q (w 0x1b7c37a86a512ca 0x29621cdc6eb0dde 0x1f9c48e43ab81da 0x2d441cb8322875f) (w 0xf1e5a883b8877b 0x1bc41dec22b0779 0x9611d802487a3 0xf4e3c185570f7d))) (q (q (w 0x8921f8c5c30009 0x1ac10a439f873e 0x14f40da801703a2 0xe1419e85351526) (w 0x14d40e3853c836b 0x85648985e2838f 0x1bba1f9c5c30819 0x1a5a1fdc74701d2)) (q (w 0x5660b086cf02b2 0xfea0b0c5b90009 0x10cc2188a4f1516 0x1e0a1fdc4310596) (w 0x15ac1e7877d1272 0x1e82206c6090c02 0x106e0b087630bd6 0x48a0f5c1eb02e1)))) (q (q (q (w 0x8e4531412386ca 0xc1c0ab4365846a 0xb9421580d8884b 0x45454b40d98272) (w 0x55c24f89af01b2 0xd940a084250092 0x4e6376880881b3 0xd9443f83071245)) (q (w 0x1c206cc0d90272 0x26a038c6db07ea 0x95c59086df032a 0x454171864f049a) (w 0x248c37e89d106ca 0xb340b682091016 0x26e0ab84250d4a 0x2e2420887fb0d15))) (q (q (w 0x4e443f416d8a46 0x62406c42578136 0x22e067808a81b3 0x193c07f80271641) (w 0x8244058a1d14e6 0x12f43768659059a 0x2f5449180d517aa 0x1f401980a885cb)) (w 0xd945318a9d0c9e 0x95c5ea84bd05ca 0x26e0a0809b01b2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,95792025181528972320666159408514127741221883741462557),(2,1982587),(5,1026919682631073927),(7,8412526041763293757582),(8,1026919682631073939),(9,1116972981198831736),(11,11677450286),(12,62126433755153),(18,8892357563211104788655),(26,6752269527285920596103),(27,65289410570967669760229511),(30,596756014607177867081553363110),(32,8855473078960982540350),(36,15033630753),(38,114363102224523),(40,7896138809287613046923),(42,133606769811486),(49,129),(50,133049497796670),(51,14362787926),(52,515044717463179285298995609736),(56,9187505493128194007185),(57,98416760938639),(58,14027432106),(59,8188182575),(69,56826413324833400894414988),(70,1035928528602734689),(72,1089996469250498713),(74,5354674989698251284291211659149318),(75,8188207151),(77,842269347316768798),(78,792700061917962330),(79,14027415695),(80,133053457735850),(84,53199119357155448965939336),(86,1085492868549148848),(91,576527829425438767),(93,15369764897),(96,129757540212911),(99,133055739748507),(100,1089987120515678387),(101,123153557487675),(109,995394484165582994),(114,9187505493132019638479),(115,136905372663886),(125,30789547065375),(126,53332488618016),(134,132506654679089),(136,1035913683047768091),(141,12483526811),(142,132506252337312),(145,1115162498626862554142646482961081441754259482),(148,74961518360890523954634904),(150,66498631664601462463430801),(151,936862535235526801),(152,132506453508272),(156,123705326968862),(158,9187564041576979857568),(159,132506520920271),(167,316945899096174978375140761625),(169,131953878589552),(171,10470228001),(172,123155772473377),(173,4722911471756710117408),(176,2039931),(182,68917073685208373128274065),(183,14352026281799475060742),(184,30225064158939170161885194),(185,576527830096863294),(186,75264524628592571142758605),(187,1026919682631073959),(188,842273747377438855),(189,98416089710726),(190,124804368777350),(191,14905419600110310195234),(192,92918531571846),(193,95117554827398),(194,99515601338502),(201,23757373539),(203,74961887142624318423302241),(205,113259898847265),(207,12027736546106405347334),(215,119309226336310),(216,30239925461017),(217,1089973926376087722),(218,564568969860817019152986783799),(219,8929075414821414174834),(220,553975742669774865),(221,102816082632846),(222,101716571013289),(224,554004883821944849),(227,124258371403944),(230,16175038581),(231,132506722246861),(233,23576857725379736531984394),(234,1342104577746755594),(236,8486322025807343886504),(237,131948912320545),(238,62126433886240),(239,842269349062525062),(243,837765199746654346),(245,30225064172451068555624458),(248,136351656902713),(250,355825057190502431),(252,8929264529717450252377),(253,544997684231585830),(255,74960116115567355374207008),(258,586846450401634976841080094856),(259,4169459609948851142688),(261,4095447432779910086682),(262,33549979142802918573727766),(263,1085491220019650705),(264,4058499894839557218318),(266,1085491219214344345),(269,614072667604566413065298436216),(278,123709554925721),(279,544969642524016657),(290,409872651033993247),(291,1098999267841179804),(292,1026944423991386257),(297,62125561430054),(298,1017926778034184361),(302,9150670557827942711496),(304,136354475212833),(306,1085491219147604103),(307,1089973376620331187),(308,1089971177462849682),(309,1089973376486105234),(310,752164363649351735),(314,74962293173694961699971279),(315,6715011207430939263001),(316,2596448045215144054438988616368194),(318,14831796257),(319,14765433011),(320,252231818252902422),(321,62126165319697),(322,1080966727188471920),(326,1085491219483164841),(327,1117025213840203945),(330,4464621029225822289967),(334,8892393606853006991505),(335,8855270421928506237040),(336,8855410050012112601245),(337,36876406899304394714972192),(338,302090920856209824533436432410),(349,596756015861439356207826583692),(351,1085492868549247164),(352,9039990090636570853584),(353,8264961083723387207711),(354,32988570320927),(355,544997684231733304),(357,1035941169831927838),(359,2434136767347830231678982132613144),(360,13557440685),(361,770182610516664370),(362,549472143847866394),(363,132505916514461),(364,549471593488007194),(365,614080523592941266038633717791),(367,932341891634372743),(382,8412557569709464420508),(390,4501415426636164358173),(394,124807254859944),(395,1085492868750647441),(396,100063678767134),(398,1026941673333424296),(400,1085492869623120032),(401,508940846511816736),(402,508940846511685649),(407,8117121401712728801312),(410,1116994974383554617),(420,12215238702),(421,129757540393166),(429,1085492869690146996),(430,69521130730605173451858054),(434,810745251450986526),(435,14361845782),(437,132506990485703),(440,102264984453263),(441,576490992094666777),(442,8855274888140710928435),(445,113259563843727),(447,53332488683552),(448,544969643799273504),(449,8855364967280755064879),(455,517946946456313882),(458,102816284008602),(459,136351656124446),(460,1117024661197946937),(461,74962256289213461229142046),(462,8892393618399490187463),(463,7637758287067730985106),(467,121509793718447),(468,117659959230487),(469,64986551913254707258335368),(471,564565645203929936007949082760),(474,4722911471757045719072),(475,495439944778072078),(476,34088887451680),(477,495439394686681102),(478,9150404777817680379934),(483,4026990624),(488,9150666024529219026974),(489,1117019165250486383),(495,1026937277300465809),(502,4501415426636164587551),(503,1026944424327389329),(504,1761403),(505,118211728793746),(509,8486430115491096485970),(510,73148904444273018004947105),(512,10469777441),(514,1116978477548183583),(517,121510397894802),(518,614087780320789020779668578352),(520,1026944424863801489),(525,12483256440),(526,132505916629149),(527,9150688575525389566132),(528,1080966172666748955),(530,103916399427617),(536,48384350765126),(537,48384350765078),(538,48384350666774),(539,47834259308566),(540,819754099772031030),(543,123314123386405015691821122),(547,8188182590),(550,517963990832963606),(551,513463689807577113),(552,70376932360247),(553,14362820694),(556,1121521666105204940),(561,1121521666105114777),(564,517946396431851546),(570,125359158403281),(573,98967590600794),(578,549489738181656602),(579,549489738181591066),(580,549489187821797402),(588,75264044999739703767072925),(595,65288783368158364753363089),(596,436896997308817433),(597,508960090381475872),(598,15839207605),(599,62126165450784),(600,7969961829224621981831),(601,4722614206689821532177),(602,3800421135787424604191),(607,576514084792107040),(608,576514084523606048),(609,299615645720186729164356059168),(610,6899870483875067527200),(612,1117024664621465777),(613,927827290380050463),(620,8412728728488490205391),(621,8486322025257252348046),(623,1859799),(624,53332421574685),(625,1085491218744606873),(635,96218677297201),(639,72542080112504347863154830),(643,124807925784691),(648,102816082141259),(650,1040428282691068039),(651,1085494517279613073),(652,5030607089134238046538736750419982),(654,1085497266461343889),(655,7674777888649570017451),(657,1013423729169260689),(658,1117024664621465768),(660,1117020816129196200),(661,9150666052577034363022),(662,8892299031260832325803),(663,1121521666642018464),(665,8188182587),(668,1085492869086216396),(672,32946918275615548856664098),(675,132505111445677),(678,53332220182560),(686,14905473675745324285998),(689,72846488535441069550313617),(692,1040445325121503367),(698,62870636662092568835793031),(703,8892393620597372199057),(707,1013430876867133593),(711,20273161109629445595854597023460556834),(712,522480784801194034),(715,8486344547104015368326),(719,8892357563210836279438),(721,8412728725739107090592),(722,69520134529876093897367686),(723,1675403390463148084),(725,436899196600541213),(731,1117027414004367540),(745,508960090112655377),(746,963870381855465495),(752,67077122154558),(753,1085492869622636697),(770,1080980472493310064),(771,121502545149984),(773,977328953398583327),(775,132506319438028),(777,70376932360254),(778,10470162465),(785,109407246106646),(787,2312442300355490579888528234397714),(788,14315123789751604543522),(789,15089887040847405711394),(791,3318025),(793,14499591230488700059682),(795,932341341543014539),(796,14499591248083033849922),(797,14610325770565971460142),(798,1491007),(799,8892344072755133939872),(800,3186987),(801,132506319446221),(802,112434824135641616947281972),(803,65287897906425678936473735),(805,1117025764669882580),(807,80273610948638),(808,16174940329),(809,14462751817976295047214),(810,1090003059407208495),(811,14942313105852063088706),(813,3187015),(815,15033565217),(817,72845344589573134576918664),(819,8855473063568490938479),(820,3252579),(821,1089951383434608754),(822,70125667467947568205463687),(823,102816082608270),(824,1080944184179867760),(825,810742502202245148),(826,396364600662482975),(827,1117025764669923533),(832,16175038645),(833,1026919683100868776),(835,123159127375905),(840,113259361976353),(841,132504708669615),(869,72543703340386949700075551),(878,576514084792041504),(891,6510297121),(894,103366643802266),(896,657601420891791393),(898,129757473112221),(899,14315123807345938333762),(902,1008886590141939808),(905,74962293182703809685225672),(907,391843957598208031),(913,129754922918058),(914,131953677172822),(915,576493191654793245),(918,57128644878783260614418486),(919,7896026202248659525714),(920,10469720097),(922,414381198463688733),(926,8855279414832968810608),(937,9150593984536695742522),(963,8264573738418621046834),(964,4722803382616336891921),(965,4722645739035112497169),(996,131956832059503),(997,6899906538516784431238),(998,15033122849),(999,70376932360251),(1002,508950193568473105),(1003,131956831797359),(1005,576491541783379985),(1006,4058747620858488348719),(1007,9150621011627119288416),(1010,113813212225681),(1011,1026940026482163865),(1012,576523981604741182),(1013,132506319282351),(1014,4722803380417380745247),(1015,1035930175721955355),(1016,576521231550365755),(1019,66524144877606),(1020,1026940026280878283),(1021,123708548259985),(1022,8486322025807343861928),(1024,1094478076094898346),(1025,4722875423716157022240),(1026,9150675064176080535726),(1027,1080949679992578107),(1028,125359426314385),(1030,1035907086716551217),(1031,134702725243055),(1032,1094477525801844870),(1036,34088887386144),(1037,16175136976),(1038,1085497268139466959),(1039,16175087818),(1041,1085491219751624864),(1042,1085494515534741673),(1043,544983388365709337),(1044,576493741612072992),(1046,1121528813668892750),(1047,599232799203086725201732698144),(1048,124258706907275),(1049,599232799203086725202068299808),(1051,391858252256043039),(1052,1026944424595808416),(1054,1026944423991443609),(1055,1085495068646301872),(1056,125359426871496),(1059,1876188),(1061,516151),(1062,9150593984536427307062),(1063,1117015865104793657),(1064,1117025214175707324),(1065,131955220668446),(1067,102816149790886),(1068,129755929600175),(1069,133606502359210),(1070,1085492869623161041),(1071,53330005327897),(1073,4501523518525920698394),(1074,599219199820696807733807415328),(1075,1089997565070295151),(1076,133606502006965),(1077,7564079388915934544008),(1078,9150675057029188059336),(1079,123708816728209),(1080,1040432130981970062),(1081,126457662529566),(1082,1035891143059628115),(1083,1089997560506671187),(1084,1035930179346415677),(1085,1089973374874959933),(1086,132505043869835),(1087,15033663521),(1088,65289410557456870878118033),(1089,932325396946477102),(1092,4058499894839288782862),(1093,9150670557827942449320),(1094,846779546565255338),(1095,102262836568097),(1098,83568655515672),(1099,13557538989),(1100,4464503913093844484121),(1101,1040445877024596103),(1103,26106183779),(1104,968388282986643591),(1107,544988887132012576),(1108,65289669010057027776749704),(1109,131949046661206),(1110,7651246166),(1111,1085492869623087313),(1112,8892375592454631850127),(1115,136355750281302),(1117,123709018054809),(1118,56826413369817163788238870),(1120,797207506949996576),(1122,797207506949963808),(1123,544965794837291033),(1124,136349642858551),(1126,133053188866162),(1127,1085492868750647503),(1128,16242229475),(1129,1089933785812090905),(1130,15167873163),(1131,15167774859),(1132,66524144861216),(1133,16175087786),(1136,102816149790862),(1137,14362001441),(1138,14764908605),(1139,7489927596308710514775),(1140,16376537308),(1143,4501523521823851372599),(1147,52896777140706607632973856),(1148,463901001410535438),(1149,252231819058208793),(1151,68916704763853643288092819),(1152,517946396499173398),(1153,15839494325),(1154,103915594293390),(1155,96218677321870),(1156,4501442453732627988506),(1157,1085481323139809415),(1158,1017916882429534364),(1159,1085497268072218825),(1160,851250702478344224),(1161,16175112400),(1162,1085491220020134095),(1163,65288746582760457151651976),(1166,65289927079803932852248712),(1167,70376126898235),(1169,103366643810479),(1170,1080963428250878096),(1173,1026944424662982860),(1174,851282596235452572),(1175,4722911452513444487200),(1176,1121521666642092236),(1177,8412710712440176369806),(1178,133605428469948),(1179,4280162589091381600311),(1180,544997684567400496),(1181,1085491219147604166),(1182,1094477526070542490),(1183,576493191654801437),(1184,123709823721632),(1185,15838453821),(1186,15839469781),(1187,1035945575999725773),(1190,576493191117905937),(1193,6715263390866586460175),(1194,842258351462817825),(1198,436899197137412125),(1199,1026944424662892697),(1200,72845455022300008533983257),(1203,114363102093451),(1204,576527827814703135),(1206,4722911444265227984913),(1207,15168299213),(1208,414381198463688730),(1212,8412728726839155613899),(1213,123160135016604),(1214,8929070911221921120426),(1215,414381199000559647),(1216,544997684231815238),(1217,14765367453),(1219,129757540491469),(1220,8486322008206566809616),(1221,1085463728806281351),(1223,289712427268365160154757873716),(1224,792729753094414482),(1226,4501415414540529909791),(1227,1013428127618302105),(1229,4722915984151893491743),(1230,1117025213773193430),(1231,544983389170819097),(1233,1022419930287661190),(1234,129757540368588),(1236,133606502310101),(1238,64383048328715367900954771),(1239,134155184070813),(1240,1026944424931295389),(1241,74961702814824861019668632),(1242,1089975025887764626),(1244,125359158263965),(1245,8929066404872709161106),(1246,463042773885921388897512120342),(1250,927841586246377526),(1252,65288746528717261354746001),(1253,4722911448664348295199),(1255,126450683093025),(1257,16175014089),(1261,797232803033186448),(1262,1085495068847775956),(1264,132506252288160),(1265,102816485294234),(1266,1090003614935138505),(1267,8486430085806564032559),(1269,9150548930945954291766),(1270,96218878623886),(1272,134156593365165),(1274,932356186829086859),(1276,112434602770209682158682194),(1277,1013430876330262673),(1279,132506453745868),(1280,8855473083357954695207),(1281,1094477525197996179),(1283,8486322025257252274310),(1284,1094478076094660755),(1286,544969643463671840),(1287,136355683721389),(1288,932341891634348177),(1289,1026944423991419033),(1290,8117414157133615882380),(1292,1049465169229701254),(1293,1040428282691272873),(1294,103366643761299),(1295,132505111339181),(1296,1103514961828012178),(1297,8929066404873044705419),(1298,680106771759169623),(1299,98416425255046),(1302,8597218666330316988586),(1304,11031603344631304355874),(1306,1049399193229869094),(1309,8486511180284925698087),(1310,1085494517682217105),(1311,8412728726288862544029),(1312,4722645739035045396497),(1313,68917073748276913007493262),(1315,15168282794),(1316,1117015867252736089),(1317,8375664084311025746090),(1319,396364601467789343),(1320,132506319282349),(1321,67707520536664406315245599),(1322,1089970077414260850),(1323,8412526042313250930856),(1324,55616380669045303061651592),(1326,15839232093),(1327,549505682375450686),(1329,98967590600734),(1331,1117025764334076084),(1333,68915671624570731549229210),(1335,596757223126921369023997534237),(1337,102816753819818),(1339,1117025214175502509),(1340,15168135341),(1341,15168037037),(1342,842269349196808334),(1344,1117025214175510701),(1345,16175136944),(1346,846779545893945483),(1348,136905507045564),(1350,941318849084194848),(1351,136905438937190),(1352,1017926778034184330),(1353,124258371461295),(1354,792729753027223687),(1356,788210208870621214),(1358,846779546028318867),(1359,1008919576698273825),(1361,132506319184045),(1362,4722875446807511826479),(1363,6862765289160826945566),(1364,932325396946477086),(1365,123709890822174),(1366,4501523517975896342554),(1367,1085466478122246174),(1370,576490991624912913),(1371,8892357587952868196564),(1372,136905036882101),(1375,4243192539750297198647),(1376,8929233021562488823895),(1377,16376537276),(1378,123157516566561),(1379,391843957598109727),(1380,15503081502),(1381,128104850071694),(1384,8855364996965891448886),(1386,8412728725739174199456),(1388,65288783476248604570755208),(1389,4501419935183594053661),(1391,16174940336),(1392,72846488431799445792161824),(1393,4722803382617142657056),(1394,96768768458791),(1395,114912791191690),(1396,1876174),(1399,1085492319867273425),(1400,515045623493308057539496787994),(1403,1026919682631098536),(1407,1116991675178483832),(1409,8929233055646141317142),(1410,85772310077578),(1411,549472143847800858),(1413,1085491768903205007),(1415,53330072436767),(1416,1117025764669620397),(1417,8412728729038313152669),(1418,124806650757288),(1422,914334090999971996),(1424,842269348726972551),(1425,932341341542989959),(1426,85765866643483),(1427,4058499894839288782865),(1429,4243161012352741466143),(1430,96768767647783),(1431,963853886832238615),(1433,1008905284121591904),(1434,85768014356507),(1436,1035926881885814886),(1437,4464630029828476887065),(1438,9150620988537844391975),(1440,1089998111067873369),(1441,576493741343498265),(1442,1085470326144606353),(1443,4722875423716425531439),(1445,4722803382066648178717),(1447,576491541783371793),(1448,63),(1449,4243142982560129671199),(1450,126457662529583),(1454,126454038577185),(1456,120960306487484),(1457,26598987721399481596559367),(1459,13761780040724289822754),(1460,289712427748052568061948338210),(1461,737845511161783546451987890214),(1462,842269349196734606),(1463,8892344074954157195424),(1464,103915124400186),(1465,824254950418817166),(1466,96768768483467),(1467,932341891634380939),(1468,932345739992227975),(1474,13893214378),(1475,132505044361386),(1476,1013428677307007121),(1478,8412728726285708402833),(1479,1026944420635943057),(1480,4243161012903638130719),(1482,8892357580804700209309),(1485,896279553872953431),(1486,8412728726838752960665),(1487,544997681010171936),(1490,132506654736553),(1491,132505916629165),(1493,1116992772810154000),(1495,1085481872895901865),(1496,702640713217318928),(1497,16174882992),(1499,1080949679992332315),(1500,123616354679154344234074141),(1504,134155184054453),(1505,10470252679),(1506,6863008500583537827867),(1507,55617266144289887205113992),(1508,8117382631936224346265),(1509,977344347165614102),(1510,8264983604474263158880),(1511,62871780292669494613074056),(1512,37887480728195765903539943364824760456),(1513,544992736026746935),(1515,1117005969499996217),(1516,9150404814659709632569),(1517,102264246067216),(1521,123709018079389),(1522,1026919682966642856),(1524,133053390217246),(1525,12483256350),(1526,914292852065034257),(1527,576527827814826031),(1529,10201341985),(1530,102264782938136),(1532,102266796204086),(1533,131953677680751),(1535,3800425643785433899033),(1537,123709554950301),(1540,16241279009),(1543,1080949682677350433),(1544,842273747444818089),(1545,842273747645841542),(1546,1035951073422860384),(1547,8707800065326412341423),(1548,126456320450662),(1549,1080990366889271354),(1550,1080990369439408224),(1551,1080966173405634672),(1552,9150666047630171045977),(1553,1116994970424639603),(1554,1116958684795871261),(1555,10469466139),(1556,1117024664419237999),(1557,544997680473178137),(1559,132502694854686),(1560,1085464828317253678),(1562,121509860958346),(1565,564549020739889268130908872841),(1567,842273747377537171),(1569,9150422830150079348768)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2554648 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfa41f783f90541 0x3664378ad51256 0x2e2212bc55900ed 0x25c00b42a188e6) (w 0xfd62e3806685cb 0x1b52214c5511019 0x10ae17988790aa2 0x1814222c5510f59)) (q (w 0x112e24d84971082 0x1bbc3cd8adb0da5 0x1b2c378446b8c12 0xdf4236c46b0aa2) (w 0x182424f848b0a46 0x206a237c7c90fae 0xf9c489884106de 0xe6449f800288e7))) (q (q (w 0x16e42e287c30e92 0x2edc24284070f82 0x1c443ce878f0de2 0x127c24586d50f5e) (w 0xeb430486110c06 0x20e40a0834d06be 0x112c19d87c906da 0x1d1c21489ca8007)) (q (w 0x21dc2dc85c50f7e 0x1e34377810f090a 0xc2a8879b0da6 0xd341b688390282) (w 0x1f24225846f0676 0x1824301849f0916 0xe72237c4730007 0xc237854315d2)))) (q (q (q (w 0x180c30a83288007 0x16bc2fb82ed0c22 0x29dc113823d162a 0x2bbc14685b915be) (w 0x5c2a1860f11a2 0x126c24b849f16aa 0xb14553439d8c22 0x165439185f705da)) (q (w 0x8dc46d8b1511a2 0x11ac2ac8017042e 0xdf408e82270282 0xf2456f86510a86) (w 0x122c1ce83e71276 0xc3088603093e 0x127c245846c873b 0xf841e2837d0c12))) (q (q (w 0xe743e480030896 0x41c14381008007 0xb9c03982e2850f 0x43c59a86c680e7) (w 0x127c3688840873b 0x2c941ce87548897 0x11ae17986c8873b 0x24da236c4d7157d)) (q (w 0x10da237c38f11ca 0xa32239c4890766 0x192146c5431352 0x544346448180c6) (w 0x12de0a886948907 0x2e9225ccbc50e7d 0x11fc21b44bd8476 0x11fc41b41f583ea))))) (q (q (q (q (w 0x51c36a43bb8776 0x112435244c78de2 0x196c31844e58dea 0x9c401780cd033e) (w 0x2e407b80f9082e 0x23ec5b18449133e 0xbe15a844901be 0x2f02066c1cf1255)) (q (w 0x48c25f40f78512 0xc3c41483270dba 0xcf40ba412385e6 0x67e250893482eb) (w 0x1f720e7c7870e81 0x194412142718ab2 0x1e22193cadf061f 0x261c307441780c6))) (q (q (w 0x54437844f18a86 0x120c36f44fb8d3a 0x1a1434c85e28907 0x27d2281c14d02a2) (w 0x18c0ad45058712 0x14862218a8c82b7 0x111a1f6c40707d9 0x122c340452396a2)) (q (w 0x5e604281788a4f 0x1f0c3d38c21114d 0xc76423831c8a6b 0x149426482df0081) (w 0x140318b510b7e 0x2dc3c642df8b8a 0x29441f383268993 0x17142e488d105be)))) (q (q (q (w 0x1074369452582f2 0x110c571848b0922 0x10763cd87bf0f4a 0x16fc0028063016e) (w 0x5c2e285c905be 0x149432f8b5102f2 0x171400280630992 0x2d440bc80170b92)) (q (w 0x18c5a88040816f 0x12de25b86e885bf 0x18c5a881790081 0x1062e285c9000a) (w 0x18c2ac841d0f19 0x18c5a88613083b 0x197c2e485c5000a 0x13262df804107ce))) (q (q (w 0x15f42bb8201061d 0x2dc5a880170992 0x1aca020c1790082 0x130429a87ab1856) (w 0xfac1f480491492 0x5c0208063079a 0x53c37a40b796a2 0x8063eb807682f3)) (q (w 0xc3e2e2800505bd 0x132600282570d6d 0x2d440248a4912c1 0x90453545258992) (w 0x2f0c1028a510a62 0x9744d9801f02ce 0x99448583c91226 0x5e200fc04100fe)))))) (q (q (q (q (q (w 0x1efc3d087ab0ab2 0x132400f85250f26 0x5c03180b7061e 0x7e2e288d116a2) (w 0x107205bc00500ed 0x2dc2ac87a5139e 0x2de2e28b51002e 0x99410a886b00d1)) (q (w 0x1c1f580b702d2 0x10400f803300fe 0x273c3ef401f861e 0x18c1158aa5052a) (w 0x5543d3406984c2 0x1a603480b78de2 0x2c8200fc5c9003d 0x7e020801f0352))) (q (q (w 0x28c09a40418b7e 0x3845e540a3814e 0x5a615e8bc6814f 0x35c08084230259) (w 0x17c0fe80ab07be 0x171413540a98152 0x35c1a8847682f3 0x69c01a89c9005a)) (q (w 0x2ec0b480a90016 0x1fc01985cb10fe 0x3bc2df81410cbe 0x1fe0bc82a6806b) (w 0x1d5a054c5c50009 0xd402440cb8196 0xe24026853a806b 0x1c04185a482d3)))) (q (q (q (w 0x1bb40a386d082f3 0x1740268056834f 0x13603d8967070e 0x249202bc55b00ed) (w 0x143c5e9405d8312 0x81622182c680f7 0x8562688b9d099d 0x151c2bd8c1703cd)) (q (w 0xf745c383850a8a 0x996041801283cf 0x184a06cc16701b1 0x1564547426b96a2) (w 0x1f041f58ade852b 0x2d4439982af1006 0x89c42f42bd80c6 0x1ccc5f78781057a))) (q (q (w 0xaf6031815f16a2 0x1aea187cac1089d 0x233215ec005057a 0x57c5a883eb12c2) (w 0xc3c00287330caa 0xaf43a586bb0976 0xaf402b8780857b 0x1d2a15ec0050e66)) (q (w 0x57c4b6430f8b7e 0x18c0af84b286a3 0xd443e2830f0e66 0xaf439980630d3e) (w 0xabc46942bd8d76 0x1ccc03187db061f 0xd4635d869f02ba 0xe1e0318b510655))))) (q (q (q (q (w 0x18fc411441d9812 0x113e5b784d08847 0x107423bc22715bd 0xd4415e87a907f2) (w 0xaf425787c0857b 0x1aec1878c090e66 0x1d2c1588b4e857b 0x1f1403186f30b92)) (q (w 0x1a7c2ac87bd0b76 0x1ccc2ad87810492 0x24a187c7b5057a 0x1429140318062) (w 0x192187c30f0127 0x18c3998b510aaa 0x1e041f5847686a3 0xd443e087330ab6))) (q (q (w 0xa5614a8732883b 0x34408280a50205 0x8fc5708a550552 0x2b7c328899d0a86) (w 0x171c3e28c0916a2 0x21f41f5889b0cd6 0x1d2a052c2bd061e 0x1f1405280eb1396)) (q (w 0x226c335841d052a 0x1ef43c0887d07d6 0x18c39985590ab6 0xd443e082bd1812) (w 0x287c58840a58126 0x1ef42dd80d1864e 0x184c2aa87c10ab2 0x2d4403180a5000a)))) (q (q (q (w 0xbb452040eb8e66 0x1e0407583e3057e 0x184c2aa855b0f82 0x1ed4052869f000a) (w 0x3024031873316a2 0x7e426040a58de6 0x16ec3e286031812 0x3ae3e085510f7a)) (q (w 0x1e44207844304f1 0xf241a783550686 0x158434f80810fca 0xf341ec83d707aa) (w 0x180c3da877101d6 0x16ec3e285530f02 0x2943e085510f7a 0x19e400a816e81d7))) (q (q (w 0x10542d380f90532 0x176c2ec851304f6 0x112415a8a4f086a 0x3024052820916a2) (w 0x56379874b01d2 0x248c0d9807309fd 0x20240b2887b03c2 0x22b400a86bb107a)) (q (w 0x1f1407587a90b92 0x15443c087bd0b76 0x2943da86030aa6 0x9aa00ac7c105da) (w 0x16ec3e280050c2e 0x150200ac0150f82 0x8433740f98726 0x1640e94027804e))))))) (q (q (q (q (q (q (w 0x2c1c24381ef0086 0x15443e74059824a 0x5be18081b6824b 0x2b20dbcb511181) (w 0xbb40e9cadf0f6a 0x26e42da85fe83df 0x1d2a0fcc3e3119e 0x155c3de85c9105e)) (q (w 0x1ed42b981f90f02 0x8dc52a822716a2 0x2e520fcc0a50476 0x2b0c3de890f0b6a) (w 0x1ed43c085570a86 0xdac28f886684d7 0x1ed434089b9121e 0x8ec11b8a5504d6))) (q (q (w 0x7e42a1826b814a 0x2c1c17681ef10f6 0x1403187cf059a 0x1f0409287bc83df) (w 0x496031800503de 0x2820f7cb51125d 0x7ec3de40a183ae 0xf240ca83450a12)) (q (w 0x1e0434f80811422 0xf3405283cf07b2 0x6a40d5808c83f7 0xc240fc826a8357) (w 0x24c0318c090a86 0x29411d823714aa 0x9ae4078ac283f3 0x194a13cc2ed0261)))) (q (q (q (w 0x7ec1c884130c72 0x13041da83610762 0x1ecc3b884350866 0x18c60480a50412) (w 0x1d2c07488ad0126 0x17245a088ad0f8a 0x7ee27786f30b76 0x7443cf81130249)) (q (w 0x1bcc60480a50442 0x2864458412583f6 0x215c4708a930046 0x1d8458581248047) (w 0x1e0446880a50046 0x1ef42a887c10aae 0x1f12011c09303f6 0x8c2df8b79011a))) (q (q (w 0x7ec3de85570f02 0x21ea011c093014a 0x7e42a185f7101e 0x18c60481b705da) (w 0x29411b823b14aa 0x181c34040238046 0x24c01180ea824b 0x3ae0d68b208047)) (q (w 0x17243a58c0903dd 0x1f042dd87c50c2e 0x89c5064015802a 0x2946048b511246) (w 0x20943e2874b02de 0x2940f085bb0b92 0x2d44419416f802a 0x1d2c03182ed1812))))) (q (q (q (q (w 0x74c00a41b78b92 0x18c43241d3836e 0x30245a881d3044e 0x16ec0ff416f82de) (w 0x178c6048b510b92 0x5bc03180150f6a 0x4c20b7c0230f52 0x540db816f044e)) (q (w 0x18c5a140158f6a 0x2adc1e483fc82df 0x206c4e9821706de 0x6de19c8adf11b6) (w 0x29520e9c5711459 0xc53d86810ca2 0x155c3e0878107ce 0x1ea405280930aa2))) (q (q (w 0x5446887bd0046 0x6dc2df825c802b 0xb02011c8d10a86 0x170c00a40a587ce) (w 0x170c35a886c83df 0x7e622f845708ba 0x7ee21783111129 0x22bc4f242178c26)) (q (w 0x7e455b85c31082 0x84435242218d6a 0x1ac0e882270d4e 0x150c29b8bb3036e) (w 0xc110834d0792 0xc844578ab71082 0x170c46881f90d6a 0x1ab42ab8216836f)))) (q (q (q (w 0x18c35b8497122a 0x6dc2e1800503f2 0x170c24041b78b8e 0x6dc35c86b70aa2) (w 0x55a0dbc1fb0b8e 0xcba0fcc1411806 0x251423c41fb83e2 0x5210bc54313a6)) (q (w 0x123c38342218b82 0x2fcc359427b891a 0xaf62dc8014852b 0x1be346806f0e75) (w 0x12fa15fc44d0f41 0x2c0a160c5d31762 0x2882071c6b301c6 0x6da187c0c50b32))) (q (q (w 0xf9c21141b781be 0xcbe2d78014864f 0x299a1a6c5810b99 0x122c4bf434f8b02) (w 0xb521b5c46f06a3 0x2cba127c2f5049e 0x18c1c141b7836e 0x1f0c2a8856a85ab)) (q (w 0x137c060853f0ae6 0x1efc0f08991044e 0x2141e483cd0012 0x47a17ac06306ae) (w 0xbd617a8009000e 0x87411389111439 0x1eaa1abc06316a2 0x171450c883f14de)))))) (q (q (q (q (q (w 0x1bd410c88db11a2 0x23dc03187a10db2 0x1f0a1c1c06316a2 0x2874176838302e6) (w 0xd5c277800916a2 0x1a821abc11500c6 0x51435e87ab02da 0x1ee40a081430292)) (q (w 0x286454141438db2 0x89c119821d0f86 0xbb404086a1058a 0x240548a1d140e) (w 0x45437a814306ae 0x1704002414989de 0x286c1808a5686af 0xca41be8227112e))) (q (q (w 0x287400a82ed155a 0x18c5a887b90b82 0x1efc2e3879306ae 0x1bd43d081430292) (w 0x189a0a4c10b022a 0xaac20380b905f6 0xa6c21b8329055a 0x6541a280e90502)) (q (w 0x1b6411283cb0e9a 0x1443c981430f42 0x1bd408b808300a6 0x1edc2b480130b8e) (w 0x89c5a882cd0e32 0x2a4a028c0631322 0x14c0bc85c511a2 0x4645b888bc8173)))) (q (q (q (w 0x241c5a882cd01d2 0x1e4c0ca801f0e9a 0x4c591808505ea 0x23da00fc0510172) (w 0x14603182ed16a2 0x52416282271379 0x20c04280130dea 0xbb45a8874d00a2)) (q (w 0x4c0a48c3e80a3 0x14447b8083010a 0x1460318b5105da 0x15443e1888d0b3d) (w 0x184c43887bf0f72 0x18c02880a916a2 0x52412f82e08173 0x2e404180850026))) (q (q (w 0x144173408380a2 0x1445a888bc8173 0x1460ca80830e9a 0x14459182650449) (w 0x2872028c0b90292 0x54411382c505da 0x18dc0428013043a 0x241c04086a10dea)) (q (w 0x4140da87e68107 0x3a406f87930d7a 0xa6c05f8b510f72 0x2d44175824d144e) (w 0x6fc0ca86f5037a 0x280c0d288d10f7e 0x241c04280130292 0x20c0d0874d0c6e))))) (q (q (q (q (w 0x14407487928107 0x1bd43fe81430b8e 0x2bfc3a681fd0606 0x287417589e304be) (w 0x60a028c0830292 0x7f44828b77010a 0x20c4f182e715fe 0x14400f408380a2)) (q (w 0x1f0a00fc6f50106 0x1e401286a10032 0xbb41758225043a 0x1ee44f186f505ce) (w 0xa6c07488b68033 0x212c37a82eb049a 0x6449e81950e9a 0x1461828afe8033))) (q (q (w 0x13dc16240798346 0xb9c17689e300f2 0x86c35040798dea 0x1e420281510606) (w 0x204437a82e713c6 0x24a00cc2eb0032 0x6600c801f07a6 0x1464f1805105cd)) (q (w 0x96c00a87e90f41 0xb8c11a823915fe 0x1e0c2a98b511246 0xeea03cc063003e) (w 0x1d342e18793068e 0x1ac3df88d10f42 0x8e40dd8a1b1822 0x154c03c8613062a)))) (q (q (q (w 0x2d440f0801f0f06 0x194203cc0630dea 0x248c349831515ce 0x7c03c87c3047a) (w 0x29f457f407983c2 0x20e0f089e30376 0x26d2028c1e100a1 0xb9c175837b0b92)) (q (w 0x286c11c85c10106 0x78400f80510032 0x248c561805c8033 0x28840f085c112fa) (w 0x92028c5c10b92 0xb7449187b904d6 0x14440e040258032 0x943e1899b0faa))) (q (q (w 0x1bd43c1874d0636 0x18c0f0801f0d42 0x1f0c5f68a92804b 0x94400803d11a2) (w 0x1f437a86a100a2 0x31449180130432 0x6402587b905ba 0x4e0f0801f0f06)) (q (w 0xdec4c882270f15 0xbb400c801f0dea 0x1a840f0801305c6 0x1e4548401380c6) (w 0x78400f804b0026 0x52009cb510032 0x69c40440199406 0x9643f81570c2a)))))))) (q (q (q (q (q (q (q (w 0x104201ec1cb0211 0x2fba028c4e31556 0x5541b2407980c6 0x24e0a8869a8107) (w 0x1a1205cc063168d 0x1a92062c689029a 0x316062815d02a2 0x25a2084c06308a1)) (q (w 0x216c00a414380c6 0x57603189e68293 0x520c1c5c50029 0x137400a41a584b6) (w 0x7062c085b6834f 0x520e5c8110029 0x167400a42198b36 0x96e031832a8437))) (q (q (w 0x5212fc58104d1 0x18c2ec42658b5a 0x9ae03185da84d3 0x99a16ec0630bad) (w 0x98c00a42678b02 0xb86031856c84c7 0x234217ac0631051 0x18c3f6431b8b02)) (q (w 0xcae4d480148653 0x2b8a1abc0630fd1 0x1604511436580c6 0xe46031894c8707) (w 0x31a1c9c581083d 0x282400a40c78b02 0xeee2c08a0e8763 0x521eac5811621)))) (q (q (q (w 0x18c32243d79512 0x1016031891e87c7 0x2ad202ac0550029 0x18c5a7440f80c6) (w 0x53e031814e8823 0x2d2a209c58112f9 0x1604402441580c6 0x107e2c08be8883b)) (q (w 0x7fa0cbc063032d 0x160433b41ff80c6 0x10d649e80148847 0xff21b9c06306e5) (w 0x18c39343fd8b02 0x11de2c0864a88a3 0x1312240c063127d 0x18c1da448780c6))) (q (q (w 0x125e2c089ba876b 0x242002c5810009 0x18c52040918b02 0x6ce2c081b28967) (w 0x1fc2146c28d0029 0x160403244bf80c6 0x18c091406580c6 0x130603188c48247)) (q (w 0x5ca0cfc19f0029 0x1604068417380c6 0x3262c080c881a3 0x8a050c5810141) (w 0x18c16040238b02 0x38e2c080e280c7 0x106a00ac8690029 0x1d7a160cbf90562))))) (q (q (q (q (w 0x11141a144c5900e 0x1f240e383850c0a 0x132661287aa888b 0x77e1d881df05cd) (w 0x1e8226ec7c9088d 0xb6226fc7950886 0x47c09d44e38226 0x6bc1ab411f942a)) (q (w 0x2b1209dcb510e7e 0x1b7a27bc7451012 0x120c27b86a9029a 0x13de0b38b8c8907) (w 0x67c17681f10771 0x2e3c31e848307de 0x13dc09d816700e2 0x13de0b38be30e8a))) (q (q (w 0x120c223849f03f5 0x7ee4f58b510e9a 0x1d2227fc13b03dd 0x120c27f8915064a) (w 0x7c424f8b510d1a 0xea20fdc4f703f6 0x8cc0ff43258b8e 0x1a3424189150e92)) (q (w 0x127c0d78b5109ee 0x7bc23c41fb83f6 0x19a19ec13b067a 0x1cec22e86df17fe) (w 0x9dc033445d887a 0x19c1a3843d04ef 0x1aa422e833d1256 0x4ec11087470e8a)))) (q (q (q (w 0x19219ec1fb0e76 0x1d1c5a887490aa2 0x24542f0873a88bb 0x1d1c09d8b51093e) (w 0x19222ec45d000a 0x16ec0fd406596a2 0x9e41dc447982ca 0x16ec0ff81f1044e)) (q (w 0x2d4413cc4830e8a 0x154c3a485e308ba 0x13fe39d874500ca 0x117427f8479147d) (w 0xaf422ec7450276 0x1d1450981fa88f3 0x11740f741fb88f2 0x6bc25f873e89ff))) (q (q (w 0x127c39b8b51099e 0x1d2413c8746835f 0x27ac13b8283068e 0x6bc0b286a903e2) (w 0x1a3439d8b51085e 0x11e436f81fb09ee 0x6bc27f8066835f 0x7ee0b28586835f)) (q (w 0x9de1838b611175 0x6bc3a284cf12be 0xcf46014279893e 0x1c7213cc47904f2) (w 0x1b7c2418411090e 0x1a340d78b5103e2 0xaf413c816509ee 0x103c5dc41af88ba)))))) (q (q (q (q (q (w 0x1b64350843f1032 0x110c3b987b70e32 0x9e625d815906fe 0x7f419ec2211501) (w 0x15fa21fc5fb085f 0xc2c1ea447987ee 0x634182834e89ef 0x147403c8a9e89ff)) (q (w 0x87c190834902b2 0x1d404f850113fe 0x287c5418a810a6e 0xc2c0fe81f7112e) (w 0x140c7829107aa 0x1d62a781410622 0x1d432f823f0679 0x278424d834280f3))) (q (q (w 0x17ec2fb826500f2 0x1d40a0854f031e 0x14ba03ac075085e 0x1e60a0813d10ba) (w 0x1d40c7830b10fe 0x56411f8130827b 0x11e209ec13d031e 0x26e416b41598a36)) (q (w 0x197c2a7818f02b2 0x1d403c8075027a 0x153c3824079831e 0xc6c278413d8616) (w 0xeb4185854f07ae 0x39e16b85bb01ce 0x118c033837f01c5 0x128c073843d08b2)))) (q (q (q (w 0xf5c09e82d70916 0x1e42a7818f0522 0x39e27b80e38616 0x1e0c4678a350aed) (w 0x1a8459e8559082e 0x135c46c87bf0f56 0x2f941a488db0292 0x4c4113823f046e)) (q (w 0x63c0c3818d0522 0x122c0cf80e300f2 0xc2c07385fb093e 0xc4412d40e38a9e) (w 0x4f6002810881cf 0x5260c381d70ff9 0xd220acca790eb9 0x5640c6c5591546))) (q (q (w 0x56618d8291027a 0x63408884690da5 0x56418d80e30522 0xcd41dc4111827a) (w 0x4f4613838e827b 0xc4427f83d505da 0x4442dd854f00f2 0xb72088c29101c6)) (q (w 0x132407e41598562 0x1e40ac83cd0db2 0x15ec2bc850d01c6 0x5643d5418d8a9e) (w 0x153c2bc850d031a 0x9720c6c111057a 0x25ec1eb83a10442 0x17dc21384a50222))))) (q (q (q (q (w 0x153c0c681fd0bf6 0x9e4033418d81c6 0x10bc4f841d783de 0xaf4088818d0b42) (w 0xc223418d8222 0x2b820fec18d0622 0x8840fe841b0582 0x44418880790522)) (q (w 0x63c457854f059a 0x4440c6854f0656 0x44415e854f087e 0xaf45d3813c83fb) (w 0x9e61888380827b 0x2eac1cb81b9088d 0xc4414888c91012 0x29dc00183490772))) (q (q (w 0x63c42088af121e 0x4f415e854f0656 0xc44088818d03fa 0x2a0209ec29100f2) (w 0x243c18880790982 0x17dc21388af1082 0xbb41eb818f0bf6 0x636088854f027a)) (q (w 0xa44158831f0a31 0x20245d5839700da 0xc1a4818d1192 0x2104457890f14ee) (w 0xf5c188818f0522 0x17ec2fb84270222 0x6362a7813d05da 0x122c18881e903ad)))) (q (q (q (w 0xa444278227071a 0x12941d0857b047e 0x17ec0c685f7084e 0x4f417683d701c6) (w 0x89c07381110a9e 0x63425283a10af6 0xbb42fd85f7084e 0x153c03c80e3027a)) (q (w 0x38e17682f480f3 0x2964471843d1449 0x12b400a83ab15b2 0x150c184803b0282) (w 0x197c05d89b904fa 0x17c05940e78092 0x9045d74111847e 0xec07381110022))) (q (q (w 0x2ec02489b9062e 0x21fc25081410cbe 0x404078870c81cf 0xdc209ec13300b6) (w 0xa1c09a80f1179a 0x904599830901aa 0x44409e8a530576 0x5540a080490076)) (q (w 0x39c1a1865f062e 0x4f643f84a10946 0x12b407985710cd9 0x2ccc48b828715b2) (w 0xec08880e70482 0x1c32079c14110fe 0x4cc02d81010042 0x4f40798a530162))))))) (q (q (q (q (q (q (w 0x554024803b0282 0x39c1a1865f062e 0x274c43f84a10946 0x21fc25184a10686) (w 0x128425185388043 0x191c04740f390fe 0x4cc02d8aa91532 0x2b0a047c0b30162)) (q (w 0x2abc1848ad90512 0xc5c01d80f3011e 0x39c0a0865f0092 0x128425180210686) (w 0x422010c0bb10fe 0x127c024408f8aaa 0x51c22540bb82ae 0x1fec55580bb0ff6))) (q (q (w 0x39e43f86150176 0x1d22079cacb001d 0xc2409a41098aa6 0x5f4548411181aa) (w 0x20743bd40eb81d6 0xcec2738557088a 0x2ce427584e90682 0x4f60c8818b031e)) (q (w 0x1e620bec3110e89 0x16ec09e82bd06ae 0xb9209ec5bf02fa 0x1cd43d8875b0182) (w 0x71c4d2837d027e 0x62c2738191000a 0x13ac19d844b067e 0x2d443cc88470916)))) (q (q (q (w 0x5c5ec80b882fb 0x1cd43d8875b0182 0x71c4d2837d027e 0x112c09e833f09ce) (w 0x13b42fb82ed0676 0x1e64423848b09d6 0x6440c5818f16a2 0x1bb205cc17d0306)) (q (w 0x71c1be89710226 0x122c0c584e70322 0x4f63cc875b108e 0x17dc09e83070949) (w 0x211c05c84eb09da 0xa8a05cc33f0682 0x202209ec2b10886 0x1c04386413f8172))) (q (q (w 0x62e269804882fb 0x1e6a0c6c0a904ad 0x111a0c7c79d0aa2 0x2a429141918fae) (w 0x36605c80d88373 0x1fe20e3c0b90685 0x2e441e41d78172 0x7f605c883883d3)) (q (w 0x1f9a120c0b91081 0x2e447f427d8172 0xaee05c892a8513 0x24c2172c0b9115d) (w 0x2e44af42f58172 0x4605c80108623 0x27fa005c0b90015 0x2e44ee433b8172))))) (q (q (q (q (w 0xcfe05c8474867b 0x3921a0c0b908c5 0x2e44dc40e58172 0xd2605c86828687) (w 0x2ada1b8c0b907dd 0x2e4467438d8172 0xf5e05c85628743 0x2e3a1f7c0b90931)) (q (w 0x2e417e44178172 0x109e05c8af685fb 0x9d2217c0b90e25 0x2e44bc42758172) (w 0x111605c8b12887f 0x26c2225c0b90b45 0x2e418b44598172 0x118e05c8bd0862f))) (q (q (w 0xc82007c0b9001d 0x2e41fe43218172 0x11d605c85e287fb 0x2b5223cc0b91265) (w 0x2e412444998172 0xf7e05c83de8493 0x5da24dc0b91059 0x2e404841778172)) (q (w 0x33605c80cc8123 0x5b2038c0b900e1 0x2e40ba416d8172 0x6d605c81b482eb) (w 0x290a1adc0b906b5 0x2e405644a18172 0x128e05c84d8815b 0x8a10ac0b90429)))) (q (q (q (w 0x2e402840238172 0x4c605c813080a3 0x28fa252c0b91875 0x2e41d744ad8172) (w 0x2e605c80f2875f 0xd9a079c09b0cbd 0x1d9a260c76701d2 0x130437144d98b8e)) (q (w 0xcb441b84d88983 0xbb409844d98662 0x96c1c084e7844e 0x7340ac425b8562) (w 0x15e45d9850d0686 0x17a447741598a86 0x1b8a0e6c3310666 0x7bc260438189b2))) (q (q (w 0x1d3a0e6c1cd0983 0x130418d81cd0fd6 0x9c439041cd8702 0x1db4199832d039a) (w 0x16f41b341cd8702 0x13f42c987730526 0xccc19680051302 0x7343b785510662)) (q (w 0x7361c0876d0982 0x9c60e681830e71 0xa4e198832d0861 0xa4c22185bf0ee5) (w 0x1d9a149c1cd0e72 0x73439c82930b96 0x172439c42938ed6 0x14138432d839a)))))) (q (q (q (q (q (w 0xcb43b68559088e 0x472189c7210626 0x9c40e687390046 0x155c3b283e70626) (w 0xa4c3b685510ede 0x73439c85c90a46 0xffa0e6c271000a 0x7a413b84d108ea)) (q (w 0x9c624f8941027e 0x1d7a13bc3170af5 0x278c0074293850a 0xc4e0f081bb14fa) (w 0xcb60ab80d90189 0x10244d643318092 0x61e0c381d88667 0x7665aa8c310f91))) (q (q (w 0x263a1b3c44300cd 0xe060e6848f091a 0x642100c2090401 0x3a41fa41918412) (w 0x83407d43f58e92 0xe643a4807707ea 0x13c434040778322 0x8365a885e08323)) (q (w 0xd6a1fac1610a45 0x2d4414b41918322 0xd6e176816e852f 0x59448e81c90205) (w 0x1a720e4c0cf08c2 0x13140b743ff827e 0x2d4460f84468863 0x13065a884dc891f)))) (q (q (q (w 0x111c26cc5c70f91 0xb565a882d489bb 0x1f5a274c5bd0f85 0x11c422c44eb8442) (w 0x13b611087c888e3 0x1e72278c5c70fad 0xec227bcb51097e 0xec6378811506b6)) (q (w 0x1e741d884050ebd 0x13dc39e875e8763 0x127426883a5026e 0x33c0048c030622) (w 0x1f5a1d2c3b10d72 0x89c57243b18b2e 0x53415780fb0502 0xe9427586b9036e))) (q (q (w 0xcfc250449d8de2 0x13b424e8215095a 0x11c410a449d874a 0x226427a802e842b) (w 0xbe3e1878f104e 0xeb409083ef088a 0xba238cb510296 0x13441ed80e50576)) (q (w 0x85435c814b08e2 0x1274040869d095a 0xe9427683ad09d6 0xbe5a881210de2) (w 0xbe01781830e91 0x77a072c2150959 0x5c004811506b6 0x1a7435c82af0822))))) (q (q (q (q (w 0x5940c1874902ce 0x4865a886f1005e 0x52e134843d0945 0x17e422385a109da) (w 0xaf424f819f0f86 0x4840a9816f05da 0x1ae40c18749055e 0x2d44378802f02ca)) (q (w 0x3960b280e4805f 0x1ae407287c9097d 0x17242df87c31676 0x1bc42e5878f005e) (w 0x4865a8875f0f3a 0x4841428bfb00c9 0x182c3784121805e 0xbc20381210e92))) (q (q (w 0x77e230878f0f3a 0xd4210ac16504e1 0x1d7c3ce802f080e 0x59426786f1042a) (w 0xddc24c421583be 0x24740e4803f066e 0x77c10a878f01da 0x5960048165082e)) (q (w 0x5c12888590ebd 0xe8c3bf814311f6 0x134415a81d707b6 0xaec22b84450f86) (w 0x13720e4cb5108be 0xbc00281c9095a 0x59435c81210e92 0x133a0e4cb510de2)))) (q (q (q (w 0x7243c7849f014e 0x59435c802f0f3a 0xc1c37e40a78de2 0x24043af41c9822a) (w 0x10440e4801683af 0xabc0eb81670d3a 0x5940db80a70d72 0x1bc401781210e92)) (q (w 0x2d44243402f96a2 0xecc279855c814f 0x1d7c2e884868243 0x48455f89f90b1a) (w 0xfa41e580870412 0x133432b877f0cf6 0x10f41a283630766 0x122c249849506fa))) (q (q (w 0x218c556844d086e 0x1ebc0068009080e 0x1422386d50f3a 0x2d44378802f176e) (w 0x11c0b84121839a 0xe3c15982d905ee 0x1d7c0eb8251049e 0x2edc00286d50f5e)) (q (w 0x171c18d8a9282cb 0xdf42de87c302ca 0x2edc002879d0912 0x4843c786f1005e) (w 0xa240b541658412 0x6d404083c30896 0xbc00483b11526 0x2d443e487bb0522))))))))) (q (q (q (q (q (q (q (q (w 0x6d41cc81d6836b 0x1422382910636 0x59420181210f1e 0x1e3c2e38b510b9e) (w 0x4843c784e90242 0x111c090878f09e2 0xffa090cb51000a 0x1b540908c0f028a)) (q (w 0xd5a090c6f1005e 0x3a43c7879d09b2 0x5965a886f10242 0x165c133811b0665) (w 0x10ec21683c10b6a 0x1334251840901a6 0x46e00484610b8e 0xb7c08d800306ad))) (q (q (w 0x37414880050f3a 0x1e3c0db81650b8e 0xbc378812101d2 0x9342c8411b96a2) (w 0x68412382a70b42 0x34c082803f0312 0x1334251829f07c2 0xc6c3e4809114f6)) (q (w 0x123c25980170b92 0x122c2638009098a 0x1408d874910c6 0x3743ce802f176e) (w 0x38435c813f0d3a 0xb7a01fcb510de2 0x1401f82850b92 0x7aa01fc11b0e92)))) (q (q (q (w 0x93c1c8822f008e 0xa4c22a84c5132a 0x21c07a8209050a 0x19841e5869d02d6) (w 0x133c31c877f07d2 0xd141b183b3099a 0x113421b837d087a 0x125401f8447155a)) (q (w 0x101c431848b0926 0x1e743d7800d0012 0x1bc45db86d50976 0x46c3a484c7000a) (w 0x1c940e68b51005e 0x60c006c11b0e92 0xbec2078626807f 0x114414b83b904de))) (q (q (w 0x1c443a4839901d2 0xfc5a881450f5e 0x1b5405a813f0d3a 0xbc00688ab0de2) (w 0x121a023c00d057a 0x60c3a48431055e 0x5a043cb5109d6 0xabc14084871402)) (q (w 0x111c0a980a90e92 0x1d240db808716a2 0x11c60786b9007e 0x884017800d0de2) (w 0x9cc1c0402f801a 0x1c5c1b0826906fe 0x55401fc6750652 0x1f0c3a487af0732))))) (q (q (q (q (w 0x21e5a88212808f 0xa6205acb511031 0x2d4426140d396a2 0x46e5a8829a81c3) (w 0xd5a090cb5115c1 0x2d4400b414596a2 0x5965a88b6a802f 0x53a0dacb5114bd)) (q (w 0x2d44191414f96a2 0x77e5a882a28393 0xb3a0f5cb5103fd 0x2d4425941ff839a) (w 0x48e0e681228427 0x9ea0b9cb5102e5 0x2d440ae41cd839a 0x4f65a8813c82bb))) (q (q (w 0x76210acb5104b5 0x2d4403b41d996a2 0x8be166845280ef 0x4a2123c3f30815) (w 0x140c30a41298b7e 0x5b40ab424f8cbe 0x5b60a0887f0c2a 0x79a12dc5530a45)) (q (w 0x5a61ee854502d2 0xac41348589052d 0x172404284c083cf 0x21418d8191000a) (w 0x3a133c1830b92 0x1fe111807f0386 0xc74139c0030a45 0x6241538183000a)))) (q (q (q (w 0x172400489ed00fe 0x9ee0d482670cde 0x60c002827301ed 0x27b403f85c904f6) (w 0x240d482670cde 0x3c184812884e7 0x55c0fc8b731282 0x4a60a080c50176)) (q (w 0x1f240ec8681001d 0x306c07185fa83b3 0xf241e583e70a62 0x4a4032800303b2) (w 0x89c11289ed0b92 0x9cc07780290446 0x60c0d482670cde 0x1e9c20b86b88053))) (q (q (w 0x131c27d8155029a 0xcc33840e38de2 0x58c0818107019e 0xabc06f81d681df) (w 0x40e2e3845281bf 0x58e12881298e2e 0x2e141a084db01dd 0xc6c418808103a2)) (q (w 0x10841c7875e81df 0x10c04a869c8353 0x5c40778001008a 0x1ae42ac87d70f92) (w 0x1c443d786330c5a 0xb642c7852309de 0xab41cc82b1063e 0x307c38887af0552)))))) (q (q (q (q (q (w 0x37c21082510522 0x6a426282f105de 0x2afc0d340018ebe 0x12ec32f404589ae) (w 0xfac44d8700812b 0x16ec29540ef90fa 0x3c4471846d0a16 0x120c1f2802d0dee)) (q (w 0x226c1ac8033035a 0x12ec0af8295006a 0x5c04d86e11592 0xb604a81db0aaa) (w 0x238c24180450a79 0xe241aa88710dee 0xb4327850503c6 0x155400b809b0dc2))) (q (q (w 0x55404a80ef03b6 0x3bc0ed85551106 0x2dd4380402d812a 0x2542a981db047a) (w 0xb4343855b002e 0x76c11e85150976 0x1a1c2ad8553002e 0xb625d8095005a)) (q (w 0x4b204ac1550dc1 0x3be20080830612 0x35c19d803d1505 0x197c01c84010cc6) (w 0x8ec0a08bf30976 0xc5c5d781c6807b 0x100401c8663007a 0x50411d865f17e6)))) (q (q (q (w 0xdd43a4403d8976 0x1ddc2a9879c825b 0x5c612888c682bf 0x69e3fb8b2d05b1) (w 0xa1a0d4c2350cbd 0x148a0d6c0f10066 0x1940f741d98bd2 0x34e51d80d283c7)) (q (w 0xda0fcc5510a65 0x22a201bc46501e2 0x17c0e3800b06a6 0x172c164400b80c2) (w 0x41c05985bd0386 0x3c40a08033035a 0x99c269865e84cf 0x99e0a0818b0282))) (q (q (w 0xda0c5c1410315 0xde26a84590266 0x41c08080d70015 0xdc32f8033035a) (w 0x504133818b01e2 0x2c269887e8017 0x273c3d2400b8282 0x25604a8756806f)) (q (w 0x172c01b88f90905 0x1f411380170b8e 0x18405580b300d6 0x9f443f865f0066) (w 0xcc4005814108c2 0x118422c84ce8017 0x504062865f0c2a 0x55a059c00b06ee))))) (q (q (q (q (w 0x62e024813381b2 0x12c2059c0b30066 0x35c2678459048e 0x118407881010012) (w 0x91e0598141065a 0x40412380db099d 0xcb40788461050e 0x36e05980090282)) (q (w 0x70c54a8069002d 0xf342e585bd0592 0xc5c2e38107035a 0x504078810101ae) (w 0x197c43f80490166 0x17d2034c00b01b6 0x1a413e83a3067e 0x2ce00580db0092))) (q (q (w 0x7ba065c88f0195 0x119c059828b0382 0x36c024806908b6 0x3c62e380368167) (w 0x9f419f80b316c1 0x36c02480690016 0x1a612b80168017 0x4ca059c14109a5)) (q (w 0x50460140db827e 0x36c062861508c2 0x4062a9814481b7 0x36c343855701e1) (w 0x5cc0ed40f183c6 0x1e9a083c5c7006e 0x171c01b810703f2 0x3c432f809507d6)))) (q (q (q (w 0x3140728614820f 0x3c6078810707d2 0x50406289970cbd 0x2ce07880b2820f) (w 0x14a2099c081002d 0x8f4040857d1596 0x15442ac80e3002e 0xdc07881070a46)) (q (w 0xebc0be41ad8166 0x6b419b803b179e 0x2c0a080b310fe 0xda01dc0f1020e) (w 0x1a601d846100d2 0x6a408f83090021 0x2ac05784790072 0x1340be80690102))) (q (q (w 0x71c030800b0282 0x3c4083846508b6 0x62c01d846110fe 0xda01dc0f1020e) (w 0x36c01d8687041a 0x20c00b403b8b7a 0x1a612d8686809b 0xea041c23d002d)) (q (w 0x4d201dc3f10b8e 0x2a12055c0d505fe 0xc0c045817d022e 0xec005814100be) (w 0x17e32f887f0092 0x45c18382e70075 0xec0f2803b10fe 0xeac0e184628117))))))) (q (q (q (q (q (q (w 0x2ac09b80110072 0x5f408a80ed019e 0xec00581410116 0x17c32f887f0092) (w 0x4412c83328117 0x33c4408039038e 0x9f41d7811501da 0x22c02d806102fa)) (q (w 0x12443f865f00be 0x36c01d800b0282 0x2eac0a883968017 0xee0dd80168073) (w 0x5a02ac04700a9 0xc4c00b405b814e 0x18616584a880bf 0xd92045c1e70865))) (q (q (w 0x29e221873f0a4e 0x3a4045c08b057d 0x1edc0e684848157 0x110c22084070226) (w 0x1d32057c22f09be 0x2ac11740a7814e 0x2ce3408a628157 0x148a06dc9c50e8d)) (q (w 0x154420240ed883e 0x3c62218c210f7e 0x41e1cb81df0de1 0x1bbc08fc1730de1) (w 0x4de11b8148826b 0x5263a485510e8d 0x1b343d082b108a1 0x1d4c01f418b8e7e)))) (q (q (q (w 0x61e11a8186807f 0x2b0a0d4c5570e8d 0x2eaa0d6c32f0612 0x6ee05a83c70466) (w 0xf5c1c981890485 0x150c1ea81311586 0x2d40868afe8383 0x70417683090616)) (q (w 0xb5c4818b14821b 0x70e23a86b08383 0x8820e3c731029a 0x85439b41cd80ca) (w 0x1b120f1c76303b7 0x1a040e0867300f2 0x1824152848b0922 0x11408141c18a86))) (q (q (w 0x64425e81c10e82 0x44c2ad8017075a 0x1160e685c903c6 0x172424180e908e5) (w 0x238c04a84070226 0x73430480450016 0x1a041fe8320808b 0x1e42118b150676)) (q (w 0x87a0e0c191097a 0x2a0c1c5804f0a02 0x10e449681f7112e 0x6bc1fe86810bf6) (w 0x108c19d81c10642 0xeb42a18191097a 0x17240e6855b002e 0x8f42274045808a))))) (q (q (q (q (w 0x1160228220809f 0x1e842e482150e7d 0x71e0e387cc8383 0x1cea022c0450382) (w 0x82a0e0c783042a 0x1408984851286 0xf120e6c0170a86 0x15341be83cd1736)) (q (w 0x58a0f2c407048a 0x1143a8873b17ae 0x122c4c186c482c7 0x29c1b2895d0872) (w 0x164c1288741109a 0x12f431d86690326 0x142af84ef0412 0x101c2e381cd080e))) (q (q (w 0xcec1208914814f 0x29c1f38423121e 0x150c2e3845303c6 0x1942e48163008a) (w 0x94415881ce814f 0x1d020b1c84d0886 0x64e0b18b9103ca 0x62a053c0a70441)) (q (w 0x114c26f84490386 0x1e843aa85c70156 0x88405385c90e7e 0x1a1c23a84ca814f) (w 0x1a0459940ab8336 0x1d408e8a3d0042 0x114055824f0282 0x29c0aa85c90906)))) (q (q (q (w 0x1d44080875e808b 0x1d4412d875e80eb 0xe640968128814f 0x40402281298e92) (w 0x62e1198386825b 0x1cec081c13d0205 0x1724096877f0f06 0x1012096c045000a)) (q (w 0x4b43bc87a70aa6 0x29e0028045014e 0x29c096c15f0a45 0x4a2053c005008a) (w 0x404094c0450b92 0x114c24f81fa8203 0x5c438b846b0d5a 0x1cec5eb8251071e))) (q (q (w 0x1d408981010f06 0x4b405380450b92 0x1d4a03ac005008a 0x77c3ab40a78b8e) (w 0x163a053c0a7066a 0xab41c3410184a2 0x2d417882ef0202 0x2ba080c4ef0466)) (q (w 0x101c5c88593113e 0x9443d5800508a6 0x29c27785c70e9a 0x2be00285c90252) (w 0xf642e3815b08a5 0x1a5a096c84f1756 0x4b40c5868d0206 0x1b1406b84a6825b)))))) (q (q (q (q (q (w 0x2bc44ae80dd07be 0x114c4268407089a 0x7c4427813b0b8e 0x35e08982a90562) (w 0x58c5c881df0e81 0x20406b85c708a6 0x5c05380af025a 0x1409480650aaa)) (q (w 0x1cfa057c5c900ea 0x1e843ce87950206 0x17240028045015e 0x1c643db8100815f) (w 0xa5a06bc74d0ec6 0x1a8409f81f1036e 0x1d8c3a6825101ae 0xd14595845281af))) (q (q (w 0xfa404083c90b8e 0x2e7c00b82830d1e 0x4a406b8737066a 0x1403a85c9015e) (w 0x8cc1c886c48203 0xac45d5845d0207 0x40c34640d781ae 0x171c2298b5308ba)) (q (w 0x101c57840d781ae 0x5c04085c708a6 0x35c1f485230aaa 0x1409481010226) (w 0x1d605785c900ea 0xac42e385d51201 0x1d43aa87a10e7e 0x1403440758b92)))) (q (q (q (w 0x1a42034c12900ea 0x148c2a9819b027e 0x1d4002812900d2 0x120c4278b5280d3) (w 0x55447180950b92 0x1ae2057c0750016 0x1aaa06bc4fb0492 0x2402080c68f0492)) (q (w 0x2bc201cc4830072 0x5c01c83e90102 0x35c0808113011e 0x101c2e4848301d2) (w 0x5444718005008a 0x1a403a800b029a 0x9243584039815e 0x1a40578039096e))) (q (q (w 0xe61108075029a 0x1cea022c49f13f5 0x6d43ab40698212 0x29c3af40758ec6) (w 0x3944fd80c4811f 0x3dc15340a78282 0xe418d8190815f 0x3de092800e81af)) (q (w 0x172c042898b0ea6 0xc6c20e8aa3011a 0xe40f187570ec6 0x262c07b410181ae) (w 0x1e5426f808d010a 0x172c22983ed0f42 0x141be841d1546 0x2a0a07bc31b103e))))) (q (q (q (q (w 0x97411d809f0172 0x11dc34083390872 0xc6c40f8aa30a86 0x2e429683428173) (w 0x114a05cc31b11b6 0x16ac36280b90326 0x10743a0874d0e7e 0x3dc18d881f06fa)) (q (w 0x236c0e884e28173 0x3de128831b000a 0x2e407b82150f41 0x2e606b80390202) (w 0xac41c38227034d 0x306c03a40d78226 0x1d600280b90072 0x122c03f827f015d))) (q (q (w 0x101c226890901ba 0x2404284530886 0x44c04681ab0b96 0x1412880d68013) (w 0x240a4818f0fae 0x63c3eb8a7b000a 0x30a460e831b0f92 0x2e401c807500ca)) (q (w 0x1d661485228013 0x148c1e980031229 0x308c00484230676 0xe461180750072) (w 0x1b4c23a86b680eb 0x133448a834a80ff 0x108c19d85230006 0x2401c831b0a86)))) (q (q (q (w 0x2e61888104815f 0x24e417081f301f1 0x143c15b82b9063e 0x1b4c048822c81af) (w 0x1ae406f87488123 0x201c33380e50052 0x1f5c4188c1b005e 0x522017c7c90636)) (q (w 0x2cec0b884530b96 0x24435b40df9836 0x306c179802f0aa2 0x4fc21480b4805f) (w 0x199c00685510d6e 0xbc1c781490052 0x20c40c7811301be 0x306c3eb87c90636))) (q (q (w 0x2401c80af0a46 0xa32004c00500ea 0x25044d9400d851e 0x4fc06c816706e2) (w 0x1fc3d2402f893e 0x24600481ee80eb 0x1a3c11980a91885 0xfc22940af81b2)) (q (w 0x1d8c3ac84bb03de 0xf8a01fc7370eaa 0xbec0cc862b0cfa 0x6dc0b7828105f2) (w 0x2d637f87590d56 0x2d409f818b0d1d 0x143c39b80af0d8e 0x76c3af803f0eae)))))))) (q (q (q (q (q (q (q (w 0x1d740c183350ec6 0xfe01c85230012 0x9bc1f18b67070d 0xfc2298717078e) (w 0xcd40ed875f0a1e 0x1d8c3ae81830e6e 0x2401c87590dfe 0x242c1e6825c807f)) (q (w 0x972057c08d02b6 0x2d62a1881b06de 0x10641778b6902a5 0x9ac13c821505ba) (w 0x106c1c38227013a 0xb042f587970e12 0xe460c818317f2 0xfe004803f0a46))) (q (q (w 0x76a03ec07d002d 0x306c3b180090306 0x48a04ec03f0072 0x44c38c87b70992) (w 0x23a206cc7ab0f42 0xe841a180df84ca 0x3de11d86511766 0xe3207cc1ad15fe)) (q (w 0x364080c0030656 0x5a419d80f90db2 0x15642a1801714ee 0x3663df8c2907a6) (w 0x82c1768a5d0769 0x6a45eb40f98226 0x148409041038562 0x7bc2298103020b)))) (q (q (q (w 0x162081cc150a86 0x11ea02cc2f30922 0x12e40d681590476 0x1b12084c113073a) (w 0x147202cc68d00b2 0x3dc5ec4123847a 0x213c39f8059035a 0x48c10483ad0562)) (q (w 0x8543a040598a86 0x150c0848059020a 0x2740c181030c12 0xe453b8009007e) (w 0x22b202cc09108a6 0x150c3cd87a501f2 0x27402c80170ab2 0x16601c8009007e))) (q (q (w 0xb9419e8379085d 0x2462a1832b0202 0xfc004803900b2 0x3c409e805480b3) (w 0x182460e81ef08a6 0xe40a4800901b2 0x52a02ac09d007e 0x10ac2fc819f0b42)) (q (w 0x15400183c705da 0x1f240c781490562 0x27406c818300b2 0x2601c8009007e) (w 0x2c42ba835d025d 0x5c11e83eb0102 0xfe2ac8c1d182a 0x1f24055855700fd))))) (q (q (q (q (w 0x2d7202ac14d028e 0x16602a80930492 0x31435c83e9009d 0x924127404f8282) (w 0x20612484fa80ff 0xfc00480cb0a45 0xe401b80490cbe 0x240aa800b0282)) (q (w 0x2f6c20b8bf4807f 0x13c23a8080813b 0x1642a88559002e 0xfc04e852300aa) (w 0x5340a88039004a 0xfe2dd80098012 0x13e1568231070d 0x1563e185530f05))) (q (q (w 0x245202cc2570e8d 0x3b2040c0030676 0x5cc377409d8aa2 0x32e0d080168163) (w 0x5a06cc1e1002d 0x68c00b4085810a 0x3de10e801681e3 0x5a07cc223002d)) (q (w 0x8243eb4101844a 0x41611c80168207 0x5a084c907002d 0x281c00b412590b2) (w 0x4b61c180168253 0x5a097ca1b002d 0x6f400b413d9322 0x54654880168297)))) (q (q (q (w 0x5a0a9c66f002d 0x292c00b4159953a 0x57e5b6801682b7 0x10720b1cc17002d) (w 0x1f2c00b41698412 0x5c61d3801682df 0x276a0c5c517002d 0x3c00b41938412)) (q (w 0x6664868016801f 0x5a0cdc6fd002d 0x30400b41a1872a 0x68e3f580168183) (w 0x5a0d3c831002d 0x1a4c00b41a99246 0x6d641280168357 0x5a0dbc569002d))) (q (q (w 0x26c00b41bd91c2 0x70e12a80168137 0x5a0e6c39f002d 0x82406841cf952a) (w 0x5e60bc801681a3 0x5a013c027002d 0x8c00b40a18142 0x7460e980168047)) (q (w 0x5a009c013002d 0x4dc00b401f803e 0x3ae0758016826f 0x5a079c0f3002d) (w 0x8245fd41d38b2e 0x5b60b6801683b7 0x5a014c029002d 0x3bc00b403d807a)))))) (q (q (q (q (q (w 0x78625e801681df 0x5a086c2090219 0x48c00b4187830e 0x48e00588e2802f) (w 0x1b9a0f1c0970de1 0x274163844303de 0x1bbc37a86eb0de2 0x2761488009072e)) (q (w 0x150c00b865f0429 0x5c4398532802f 0x1b8420f831b02d2 0x5e04e80090dea) (w 0x197c0d68aaf04ed 0x37c2a186eb0802 0x27400b82150042 0x9e200bc0090dea))) (q (q (w 0x2d41e4409d85da 0x1bbc10a811e816b 0x37e0048beb0012 0xc9c23a80830189) (w 0x1bc4291887302da 0x37c5f581410162 0x95a00bc009002e 0x24377801717d6)) (q (w 0xfd400bc0090dea 0x1e6c43a836a8163 0x5c2de80670fde 0x40eb40df8522) (w 0x306c07480df0aa2 0xa4400b85bd00ce 0x1bbc2a886f08003 0x5c00082bc81bf)))) (q (q (q (w 0x38a000c0b101be 0x584000803702e6 0x44c2374001802e 0x400180df031e) (w 0x16f414880671836 0x5c15e80170162 0x5041f780a68003 0xeb44b7849a8007)) (q (w 0xe140b1857a8163 0x2c206fc54507ba 0xaf400b80010636 0x37c24d40e3802e) (w 0xc6c071819081bf 0x600b82bd0002 0x41a00bc005011d 0x23e37a86eb0886))) (q (q (w 0xe400b85e900ce 0x42e382910002 0x38e2e38000802f 0x19c07284e50e5d) (w 0xa4403386e9080e 0x309c23486be81cb 0x107c291885301ca 0x5c00080390dc2)) (q (w 0xb4c080401781c6 0xa1a071c25104da 0x2f2425280a308f2 0xd0c07740a3819e) (w 0x28c0858af107ca 0x4cc0918141009a 0x9b407c404d819e 0x37407182ed009a))))) (q (q (q (q (w 0x113409184070266 0x148c429802d0dd2 0x12443f86eb0886 0xc6400b81230cbe) (w 0x107c37082910dea 0x29a016c0010072 0x214c0b68853093e 0x401c802d01da)) (q (w 0x85437a4017802e 0x13624086be805b 0x28e03c80210165 0xf6375802d007a) (w 0x1e424f81e10165 0x62c4d9404d809a 0x2c0a080c507f2 0x11d40288614814f))) (q (q (w 0xf40268141014e 0xa4437a83190dc2 0x5e00b80010072 0xf6378841f012d) (w 0x5a026c55500c9 0xf60008039007a 0x401c86f5042a 0x1a1c51e80a280a3)) (q (w 0x5c0ec855b0cbe 0xe401e8051012a 0xcec19040178002 0x1440a080170846) (w 0x16ec0008221007a 0x59c02240018002 0x9841cb8204802f 0x1bc409186eb0dde)))) (q (q (q (w 0xfe4041844e8073 0x11623a8614807b 0x14600085c90dbd 0x58429940958012) (w 0x40a487370012 0x4d2051c0010dbe 0x16fc05180a90012 0xfc36f40a38146)) (q (w 0x28c2e480010146 0x241d680de807f 0x28e000803f0dbe 0x2340428543015d) (w 0xfc2e584530dea 0x472053c0090146 0x29c37583e70046 0x8e051803f0012))) (q (q (w 0x60c01185bf0145 0x172405140238146 0x23437540238046 0xc440624035806a) (w 0xf9c01e8823128e 0x2c0a086f5006a 0x40118483007e 0x8c24185c90012)) (q (w 0x8c24185bf0002 0x63437740238002 0x2401180010dbe 0x55a01ac00900a2) (w 0x5040f480c5002e 0x8c2dd8058807f 0x16fc01a800102c2 0x5d424d4023806a))))))) (w 0x1f240324035875a 0x21cc5f5852280a3 0x2604a80090046 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1523767),(1,1121520016166199329),(2,1007731),(4,2031802),(5,1761313),(6,1117025213839908978),(7,810742502202130478),(8,98967590600851),(9,1116995521522630702),(10,129754990026866),(11,123708950945937),(12,842266599142613106),(15,9150517408498549981230),(16,132506185343009),(17,1695930),(18,1277985),(19,102814471741486),(20,123707340152878),(22,1117025202430279710),(23,1117016416874373265),(24,43865984313248020936388526328663605254),(26,136905372647631),(27,126458870415393),(28,74962256289213461228167198),(29,102815679758382),(30,1085491215993020462),(31,15101190177),(32,963884132261617799),(34,1085491215523250209),(35,41210936098281901279164774912239525919),(36,15033630753),(38,7718445103),(39,62126098292768),(40,131956832059507),(42,1117024662808625263),(43,8187928623),(44,1035927978041065519),(45,102808095670304),(46,131953543487632),(47,102814673125422),(48,69520835123296542182850585),(49,5756032731472638705696),(50,942190),(51,14362787926),(52,1080977172481302582),(55,7600878292668978028559),(56,1121520013012082833),(57,846779545692635279),(58,8892366527523834789912),(59,614090801749889837661069508639),(60,16174653495),(61,4464621029226963460151),(62,79724190687278),(63,8892344067253883641887),(64,8892366595151250423919),(65,132503030603822),(66,113809051148334),(67,495422350444249102),(69,9150103022901435752470),(70,1035928528602734689),(71,614090803299686561330556567582),(72,9150670554529071513711),(73,1035907085977788447),(75,8188207151),(77,842252847998574622),(78,103911969447968),(79,14027415695),(80,102815947972654),(82,9039990090636570853583),(85,1085480765128712223),(86,132505178439856),(88,136905372745935),(90,9150670554527931424910),(91,131956428636193),(92,68009604453651418717520008),(93,14832304161),(96,129757540212782),(98,10201727009),(99,121510196109427),(100,950359589014364275),(101,100616656707630),(102,1085495068646383831),(104,9150670542429007798319),(105,569520124632220564871901995030),(107,299615645720213761757169524770),(108,12550758446),(109,1035941176207597622),(112,36574175502952481587331104),(115,14832336929),(117,69823066983556607573573678),(120,92919940833326),(121,1008909123955466270),(123,96768433111086),(125,30789547065375),(126,53332488618016),(129,131956831281199),(130,97318121644078),(132,93469830922286),(134,614091105789283290931467247648),(136,6678442016945235763340),(141,30239925518358),(142,132506252337312),(144,8892393607397393236000),(145,704545),(146,129755929600046),(148,8486322022506594091054),(150,6899902023371278147630),(151,1040428282355720238),(152,16174776496),(153,113809185431598),(154,131956831371294),(155,8892366574258851520558),(156,123705326968862),(157,119309226369078),(158,792727003308638254),(159,15100747921),(161,67075511279647),(162,7718420571),(164,1080990366620835894),(165,101716235460654),(167,4058720595413574082585),(168,1017926778033881134),(169,102815478431790),(171,10470228001),(172,846779545893888046),(173,8375664084310824402990),(174,126457662619695),(175,842268247806033966),(176,2039931),(178,90069032106221259437998118),(183,6899906526970838564910),(184,121509793718318),(187,98967590600871),(188,8486434621845811585070),(189,98416089710726),(190,1008886590141939745),(191,14905419600110310195234),(192,92918531571846),(193,1499250),(194,99515601338502),(195,1035927981464363054),(199,131956831281242),(200,16175087822),(201,797231153564221487),(203,9150620989089882620001),(204,1017916882429378606),(205,103366643630126),(207,117110606110834),(208,102816283836462),(209,132506319282222),(210,102816485367922),(211,124258706612270),(212,103366643810350),(213,132504708669486),(215,123707273224246),(216,30239925461017),(217,842273197487636595),(218,1085494515199189038),(219,1040445324785672238),(220,1499246),(221,9150404794864540024864),(222,102816149520430),(224,9150670541332046004256),(225,1017926778034135086),(227,132497191215135),(228,62126165458976),(229,842271545871089778),(230,7637758284318683316270),(231,792726452881645614),(232,72846525437937515333238830),(233,8486344547101800710190),(234,1342104577746755594),(237,131953677164591),(238,62126433886240),(239,4501514514075243446304),(241,131949582999582),(245,1116992773346951200),(247,1761394),(248,136351656902713),(250,304560755936689072120994717718),(254,123709555335328),(255,297135835857889432578000748568),(256,131956831371311),(259,4169459609948851142688),(263,1085491220019650705),(264,4058499894839557218318),(265,32988503212049),(266,132499271770144),(267,1117025213303406744),(268,134705409581170),(269,15235178610),(272,1892466),(295,132500815093791),(297,62125561430054),(299,8188125231),(302,9150670557827942711496),(303,819754100241612915),(304,136354475212833),(305,102816350888050),(308,66528238829624),(312,1013412731234263193),(314,9150670551779957727439),(316,66524480462880),(320,252231818252902422),(324,7933045819780329840787),(334,8892393606853006991505),(336,9187491972433707212945),(350,2039922),(353,8264961083723387207711),(354,32988570320927),(360,13557440685),(362,131955220758575),(365,614080523592941266038633717791),(378,136904298930380),(382,842272097908883612),(390,4501415426636164358173),(391,134702389682331),(394,124807254859944),(397,15436898419),(400,132506252411040),(402,127005808066583),(405,129757473316978),(420,98968060395688),(422,1117019165787865203),(423,1117022462577901683),(434,436899747497443360),(435,963870383936381017),(441,30239791243289),(445,113259563843727),(451,3758489632),(454,1085491220020134100),(459,136351656124446),(460,1117024661197946937),(461,74962256289213461229142046),(468,117659959230487),(475,495439944778072078),(477,136351992619123),(478,9150404777817680379934),(483,4026990624),(488,9150666024529219026974),(506,2039918),(509,8486430115491096485970),(518,614087780320789020779668578352),(520,30789479948305),(521,6936818044912748806259),(522,436899197002965021),(530,103916399427617),(531,98967590625448),(532,1035907086716624945),(537,48384350765078),(538,842273747041992818),(540,819754099772031030),(543,1013429227600077003),(570,132506251927705),(577,12214255649),(578,549489738181656602),(587,6899902032168378056819),(588,1013428127618662560),(597,508960090381475872),(599,62126165450784),(602,3800421135787424604191),(608,131956832059514),(612,1117015860944019485),(624,53332421574685),(627,16173735985),(643,124807925784691),(654,1085497266461343889),(657,999534),(678,53332220182560),(771,121502545149984),(778,10470162465),(785,109407246106646),(788,14315123789751604543522),(791,3318025),(800,3186987),(801,132506319446221),(808,16174940329),(815,15033565217),(826,396364600662482975),(835,123159127375905),(913,129754922918058),(918,57128644878783260614418486),(996,131956832059503),(998,15033122849),(1041,1085491219751624864),(1051,391858252256043039),(1062,9150593984536427307062),(1063,1117015865104793657),(1064,1117025214175707324),(1086,132505043869835),(1087,15033663521),(1092,4058499894839288782862),(1093,9150670557827942449320),(1101,1040445877024596103),(1104,968388282986643591),(1130,15167873163),(1131,15167774859),(1132,66524144861216),(1133,16175087786),(1139,7489927596308710514775),(1162,1085491220020134095),(1181,1085491219147604166),(1193,6715263390866586460175),(1194,842258351462817825),(1220,8486322008206566809616),(1233,1022419930287661190),(1239,134155184070813),(1241,74961702814824861019668632),(1255,126450683093025),(1265,102816485294234),(1280,8855473083357954695207),(1294,103366643761299),(1304,11031603344631304355874),(1310,1085494517682217105),(1315,15168282794),(1320,132506319282349),(1337,102816753819818),(1366,4501523517975896342554),(1372,136905036882101),(1377,16376537276),(1379,391843957598109727),(1380,15503081502),(1384,8855364996965891448886),(1391,16174940336),(1410,85772310077578),(1415,53330072436767),(1418,124806650757288),(1422,914334090999971996),(1427,4058499894839288782865),(1433,1008905284121591904),(1438,9150620988537844391975),(1442,1085470326144606353),(1450,126457662529583),(1454,126454038577185),(1474,13893214378),(1480,4243161012903638130719),(1487,544997681010171936),(1490,132506654736553),(1493,1116992772810154000),(1505,10470252679),(1510,8264983604474263158880),(1545,842273747645841542),(1550,1080990369439408224),(1552,9150666047630171045977),(1559,132502694854686),(1562,121509860958346)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2554648 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x16fc011800101b5 0x41fa80088003 0x600485bb0012 0xe6402d4009859a) (w 0x96400040238002 0x28e0d28000812b 0x2053c3010001 0x36400040a985fe)) (q (w 0x2ce0e58000815f 0x2067c1170001 0xb8c00040d9822a 0x376173800081b7) (w 0x206fc2e90001 0xbac00040e3860e 0x3b600481d481cb 0x2077c2630001))) (q (q (w 0xc0c00040f9860a 0x41e09280008203 0x2089c72d0001 0x287400040198032) (w 0x45e0968000822b 0x208fc1510001 0x54c00041258776 0x54655c8000825b)) (q (w 0x20a9ca730001 0x240b24163963a 0x5660ac80008013 0x20adc15b0001) (w 0x2d14000415f82be 0x59e5e6800082cb 0x20b4c16f0001 0x268c000416d92aa)))) (q (q (q (w 0x5c60b8800082df 0x20b9c4350001 0x104c000417585fa 0x6360cc80008317) (w 0x20ccc19b0001 0x1c8c000419b8342 0x30606080008343 0x20d1c1a30001)) (q (w 0x6ac00041a58352 0xee01d80008353 0x202dc05b0001 0x6f400041ab862a) (w 0x6f624b8000835b 0x20e5ca510001 0x26c00041b38366 0x70e0e180008137))) (q (q (w 0x2039c0730001 0x26bc00041d5884a 0x5e60bc800083af 0x2020c0410001) (w 0x2840004027804e 0x7664f180008143 0x2009c0130001 0x4dc000401f803e)) (q (w 0x3ae0758000826f 0x2079c0f30001 0x9c400041e19826 0x74e0e9800083cb) (w 0x3a000c05f0001 0xb6c3df400f8212 0x73e08281ce80bf 0x1bd20f3c5cb0081))))) (q (q (q (q (w 0xfec426844300be 0x213c02d405f80ce 0xb0c0ef86b883d3 0x4ec1cd81f10362) (w 0xd3421d8289087a 0xf0c06480c30cbe 0x6f409982ed049a 0x6640cd853d03b2)) (q (w 0x140578a470002 0x32600284c10636 0x73407c80f102ed 0x76406e80e502f6) (w 0x5e405780198032 0x86c0e140f18192 0x38c0ba80e501e2 0x2bc06e80f903b2))) (q (q (w 0xac402d40c98192 0x7c291814900b7 0x7bc1b340f1815e 0x3e4007813300c6) (w 0x18e06d80e3014e 0x89c1e483cd01c1 0x73409e80850056 0x5e403180ef0166)) (q (w 0x28c007402b803e 0x2bc015802280c7 0x32407880050c12 0x1f345c880388057) (w 0x48c22184830246 0x18c06d4039803e 0x197c0718133030e 0x2bc015803910fe)))) (q (q (q (w 0xe646a811e8057 0x142031c8d90dbd 0xac26040518056 0x14c0b8838a8167) (w 0x103429f81070bfa 0x69406d82270432 0x14e01c80af013a 0x6ac21c80a301b5)) (q (w 0x1ac037803b030e 0x11f4255406f815e 0x1cfc39d806f076e 0xe43e4805315a2) (w 0xbb411381a480a7 0x1b7c1cb82790392 0x7fa029c02300a6 0x15340748369091a))) (q (q (w 0x93408d84f901fa 0x89c1b980db040e 0x6b41e781950356 0x1e0c3d0812d0076) (w 0x1bd400987bf0e9a 0x1f2401180530f6e 0x2cc01c84d7015e 0x4e028802b0192)) (q (w 0x110c1a386750135 0x98401b86870cbe 0xac00984830246 0x3fa015c1e90027) (w 0x354057802702a6 0x57c01981cf1666 0x21fc32f81670266 0x32401581410092)))))) (q (q (q (q (q (w 0x28c599402b8026 0x61c01d80db0636 0x38c03e80af0072 0x7a443f865f02ce) (w 0x4e06480130056 0xb1418684290da9 0x14291818f080e 0xbb40718133026a)) (q (w 0xdf400280dd0002 0xae18d80af0a7a 0x140328aad031d 0xdf4015810b00ce) (w 0x19c18d80af0a7a 0x47a015c2bd0b7a 0x1302019c039022e 0xae00981610056))) (q (q (w 0x9e582802702dd 0xae015815501e5 0xac60e83f50025 0x3c04f86508027) (w 0x150c0d481a1162a 0xae09b80af11b6 0xc6c01940138026 0x79c046801e8067)) (q (w 0xe40038196803f 0x1e057801f023e 0xc6c0d18c1d0289 0x4c18d80070f2a) (w 0x4c2df80130306 0x4407c8158800f 0xb4461a85fc8023 0x28c10c8b150a96)))) (q (q (q (w 0xd32009c1ab01b6 0x7e2f984cd087e 0x66429e80c1013e 0xc6c05780330002) (w 0x18c37a4051800e 0x70c46b801880a7 0x76407c83490436 0x2bc00080dd01ca)) (q (w 0x214450401980a2 0x2f0c00b824a80a3 0x5e0e98109035a 0x7c266849f0319) (w 0xd3421f8017013e 0xc6c060853d0142 0xf0c582843a803f 0x9d409480c7024e))) (q (q (w 0xd3424c8051019a 0x30400f83e703a2 0xc6c003853d148e 0xcc057801902f2) (w 0x7140df80f6803f 0x3c09981ba80a3 0x2bc17680a701f2 0xc3c24f81d680c7)) (q (w 0x1be08a80db0232 0x64003802300c6 0x8e01580af02f2 0x22409f81f1078d) (w 0x6ac5e1803b0096 0x86c06d82ed01c6 0xe4057801f000e 0x4b2011c0230032))))) (q (q (q (q (w 0x1a00dc01b003a 0x31200ec023007e 0x4c0f2802b820a 0x4e01280af0282) (w 0x56c58a80ff0055 0x504054812b0202 0x33c009813c8057 0x7401c802501b2)) (q (w 0x1c057801f0032 0x11406240138046 0x133200cc141007a 0x66400ec3bf0be6) (w 0x74037401f8002 0xbd42a5801f002e 0x291c06080330712 0x1c00980af0a7a))) (q (q (w 0xc6c0d140178636 0x4e00982bd002e 0x5d4065814b054d 0x36c07180a7160a) (w 0x5a406d8203015e 0xc6c06081a703c2 0x4c00380290306 0xc6c46b4017815e)) (q (w 0x40cd817303c2 0x2bc00980070052 0xe418d8182800f 0x1e00380170026) (w 0x23a009c0ff0189 0x4ea00bc067058a 0xea40fe843d0116 0x19c00b80b902d6)))) (q (q (q (w 0xdec00285c7170a 0x52c0288227020a 0x1c0718011025e 0x7640cc82ed0002) (w 0x2bc0de80c3017e 0x7641a440018336 0x2bc0cd80118366 0x2fc0618012803b)) (q (w 0x52c028825f020a 0x50400e8189025e 0x2bc0cd80070002 0x392000c0070442) (w 0x1c00081b50022 0x60038221015e 0x62a008c03f10fd 0x364067818501c6))) (q (q (w 0x4bc11380168027 0x1417680a702ea 0x6dc00081b30026 0xf2a00bc0af000e) (w 0x1cc0b181cd0a0e 0x760c680db022a 0x2f400b80b903d5 0x60458282270b8e)) (q (w 0x12c097814b00a2 0x2e14053800f02ea 0x6dc009801d0366 0x3e0578001000e) (w 0x148c034805b00a9 0x2c52007c00f000a 0x6cc46d85430342 0x1c057800f036a))))))) (q (q (q (q (q (q (w 0x440b68166801f 0x2bc00381b7007e 0x62a008c001001e 0x9c00d805d0056) (w 0x4c01c813d01d6 0x9400380d9019e 0x4400780af0002 0x4e00c865e8023)) (q (w 0x21fc04180d90279 0x3c00880190026 0x1c11080af0002 0x1c2dd80070b92) (w 0x14003c2010003 0x4604b8076801f 0x260f68a310011 0x1b4c3cd84150f49))) (q (q (w 0x2d542ac83e70dde 0x194407183cd0a46 0x236c2a18427069e 0x4007831b0396) (w 0x4058815c8027 0x3e007831b0026 0x2009c2570ddd 0x53403a401784ae)) (q (w 0x3a00cc9cf028e 0x150c0a8400f800a 0x48200dc007001e 0x4c4428819307ee) (w 0xac405388db0a86 0xc6c000801b0f7e 0x95c003800f0312 0x1400080590002)))) (q (q (q (w 0x8424f80e6800f 0x24c09f8b5c801f 0x1c00b86ef006e 0x240ee4007800a) (w 0x26115804f04a6 0x2200bc215185d 0x1e400b40098556 0x1c2dd800107a2)) (q (w 0x40a181c0802f 0x3ec27383c68037 0x5c002801a803b 0x200dc0070b76) (w 0x171c003401f85aa 0x7e002801e8047 0x16ec003401b8036 0xf9c09f80d0804f))) (q (q (w 0x400280108053 0x1322008c017004e 0xd14242837d1276 0x1b6441b810f061a) (w 0x8543d0810d080e 0x8c0338011000a 0x400b801b004e 0x140a14011800e)) (q (w 0x29c21c40178002 0x6e5d28adf015a 0x4436f80170e75 0x8e0268000802f) (w 0xbb442680a51585 0x171c03382c50866 0x122c08985fa8057 0xa43a0884d06ca))))) (q (q (q (q (w 0x101c113802b064a 0x150c092873f0036 0x1b7c00080230e92 0x5c2e38067004e) (w 0x1e008813b000e 0x1a008c1e30001 0x172c00340178b92 0x8e2df80068037)) (q (w 0x5c18d8191003d 0xa62ad8064804f 0x1a015c1b9000d 0xce000802b03b6) (w 0x190c04680810f49 0x8c00b831b0f7e 0xcc000802b0ab2 0x9c003801b0082))) (q (q (w 0x7c01480aa800f 0x2da00bc0070002 0x140038001012e 0x55c15086148037) (w 0x6a001c1410006 0x6e00b8007007e 0x37c04c85310af5 0x2ccc0548111012a)) (q (w 0xf2406c8165147a 0x5040aa83eb078a 0x3a443e817d0c46 0x1241f5889b0906) (w 0x101c00b824f10fe 0x1c091801b038e 0x1564032401f8b92 0x6c003801f0032)))) (q (q (q (w 0x239c49d40198002 0x14245836d038e 0x208c00184d11366 0x93c1f5801900fe) (w 0x1c091800b0282 0x42001c0170036 0x75a005c003000a 0xe5c13485a1001e)) (q (w 0x21fc2dd86f50886 0x1bac00381230016 0xc00985c90006 0x1852002c0050002) (w 0x83a007c1570272 0x3c23a80c50176 0xc00380050016 0x60a002c2bd0007))) (q (q (w 0xc0f740078006 0x3e00182208017 0x1bc43a48a01158d 0x124008c1f1095e) (w 0x400580670442 0x1b7a009c0050006 0x7435286eb00c2 0x4c0058067001e)) (q (w 0x4e00281f10092 0x3140ea819f005d 0x5aa00bc003004a 0x5424f8b15047e) (w 0x6ac4458321071a 0x340c882170656 0x19c00b80110a86 0x4009800f0016)))))) (q (q (q (q (q (w 0xc0c180050006 0x3140388016801b 0x42009c141004a 0x40058067000a) (w 0x4600780030306 0x1d3200ac559029d 0x2b7c090822706e6 0xb436f40178a86)) (q (w 0x1a5c00a86948033 0x5600b83eb0d36 0x1af434283eb0241 0x150c00c8411002a) (w 0x5aa00ac1f100ce 0x245412e829d093e 0x85c00a83e7023a 0x442a1800b006a))) (q (q (w 0x340c18001001e 0x4c024400d8006 0x24587400d801a 0x1edc38c8b3d0f56) (w 0x40c5cf80010456 0x260008005001e 0x8ac07d80d70589 0x1d343a186fb0002)) (q (w 0x408180090e8e 0x141de8005001e 0x11c03340098002 0x7bc610879d0f4e) (w 0x1400480030de2 0xd1c0fa4009800e 0x1e843c180e904ae 0x19c000874d0f7e)))) (q (q (q (w 0x4600780050016 0x19c25a847f00bd 0x1d1c3a080050016 0x1cec02b80010e76) (w 0x400882150e7e 0x14743504011801e 0x2d2009c2270452 0x2224350806b07d6)) (q (w 0x2cf42ac8013164e 0x17ea009c5430f7e 0x150c36280e30c0e 0x213439f874109c2) (w 0x4c10a80050016 0x1400780010022 0x2400280190012 0xac459e4009800e))) (q (q (w 0xa02008c0fb1112 0x40a009c9891756 0x1b411480110122 0x2c03380e90026) (w 0x8840068001027e 0x2e00480050006 0x3b41af80430061 0x18bc3208851033a)) (q (w 0x5fc3148749010e 0xbec17c82b901ae 0x84c1c3821105da 0x4fc34689530452) (w 0x1d0c37d800d01ea 0x43a385590e9a 0x88400581af0d8a 0x2e0048003000a))))) (q (q (w 0x1a24114800500a5 0x2c004800d027e 0x2600181830002 0x2e2a180210bf5) (w 0x554158800f01a5 0x984091848301d2 0x60008009000a 0x2b24375807b0ddd)) (q (w 0x98400580b70002 0xc01280e3000a 0x600481230906 0x4006814103c9) (w 0x48025000e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h32 h79 h95 h96 h97 h109 h117 h123 h125 h126 h128 h143
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u59 := (R u123 Z3018 123)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2554648 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u82 Z1115 82),Z2063,(R u63 Z3232 63)⟩,⟨Z336,(R u82 Z1322 82),(R Z2297 u173 173),Z3866⟩,⟨Z613,(R u126 Z1533 126),Z2624,Z3986⟩,⟨(R u82 Z901 82),Z1867,Z2912,Z4111⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1179 u95 95) u119 119),(R u98 Z2151 98),(R u63 (R u32 Z3274 32) 63)⟩,⟨Z391,Z1381,(R u126 Z2374 126),Z3916⟩,⟨Z671,(R u32 Z1619 32),Z2693,Z4020⟩,⟨Z948,(R u98 Z1942 98),Z2965,(R Z4131 u109 109)⟩⟩,⟨⟨Z194,Z1227,Z2228,Z3517⟩,⟨(R u65 Z443 65),Z1428,(R Z2459 u176 176),Z3942⟩,⟨Z777,(R u98 Z1742 98),(R (R Z2778 u53 53) u62 62),Z4041⟩,⟨(R u82 Z1000 82),Z1991,(R u127 (R u123 Z3055 123) 127),Z4162⟩⟩,⟨⟨Z288,Z1274,Z2256,Z3726⟩,⟨Z519,(R Z1494 u95 95),(R u34 (R u18 Z2551 18) 34),(R Z3965 u79 79)⟩,⟨(R u32 Z797 32),(R u34 Z1800 34),Z2865,Z4062⟩,⟨(R u117 Z1064 117),Z2042,(R u123 Z3105 123),(R u117 Z1064 117)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1129,Z2094,(R u63 Z3238 63)⟩,⟨(R Z348 u79 79),(R u82 Z1329 82),(R Z2302 u173 173),(R Z3897 u79 79)⟩,⟨Z617,(R u126 Z1545 126),(R u123 Z2640 123),(R Z3997 u109 109)⟩,⟨(R u82 Z907 82),(R u117 Z1894 117),Z2922,Z4116⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1190 32),(R u98 Z2161 98),Z3325⟩,⟨Z400,Z1394,(R u63 Z2388 63),Z3923⟩,⟨Z702,(R (R u32 Z1630 32) u160 160),Z2697,Z4025⟩,⟨Z960,(R u98 Z1950 98),(R Z2991 u62 62),Z4138⟩⟩,⟨⟨(R u65 Z227 65),(R Z1233 u96 96),Z2233,Z3553⟩,⟨(R u65 Z452 65),(R Z1442 u96 96),Z2476,Z3949⟩,⟨Z781,Z1768,(R u126 (R u117 Z2787 117) 126),Z4046⟩,⟨(R u82 Z1010 82),(R (R Z2009 u111 111) u119 119),(R u127 (R u123 Z3062 123) 127),(R u82 Z1010 82)⟩⟩,⟨⟨(R Z298 u66 66),Z1285,Z2261,Z3765⟩,⟨Z531,(R Z1498 u125 125),(R u98 (R u82 Z2583 82) 98),(R (R Z3971 u79 79) u109 109)⟩,⟨Z821,(R u34 Z1813 34),(R Z2881 u184 184),(R Z4083 u109 109)⟩,⟨Z1076,Z2046,(R u63 Z3137 63),Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1153 u151 151),(R u34 Z2119 34),(R u63 Z3245 63)⟩,⟨Z353,Z1341,Z2333,Z3906⟩,⟨Z628,(R u63 (R u32 Z1560 32) 63),Z2653,Z4009⟩,⟨(R u82 Z914 82),(R u34 Z1916 34),(R (R Z2935 u59 59) u185 185),Z4121⟩⟩,⟨⟨(R Z165 u2 2),(R u32 Z1200 32),(R (R Z2191 u59 59) u171 171),Z3412⟩,⟨Z404,(R u32 Z1401 32),(R u63 Z2396 63),(R Z3930 u109 109)⟩,⟨Z712,(R u34 (R u1 Z1668 1) 34),(R u117 Z2736 117),Z4030⟩,⟨Z967,Z1964,(R u126 Z3003 126),Z4146⟩⟩,⟨⟨(R u65 Z237 65),Z1248,Z2245,Z3632⟩,⟨Z488,Z1454,(R (R Z2485 u111 111) u128 128),Z3954⟩,⟨(R u32 Z785 32),Z1779,(R u63 Z2811 63),Z4053⟩,⟨Z1023,Z2020,Z3087,Z1023⟩⟩,⟨⟨Z310,(R u18 Z1296 18),Z2267,Z3820⟩,⟨Z547,(R u32 Z1502 32),Z2604,(R Z3977 u79 79)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1829 98),Z2898,Z4097⟩,⟨(R u18 Z1088 18),Z2053,(R u126 Z3222 126),(R u18 Z1088 18)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1161,(R u34 Z2131 34),(R u63 Z3270 63)⟩,⟨Z382,(R (R Z1366 u59 59) u155 155),Z2368,Z3911⟩,⟨(R (R Z666 u79 79) u109 109),(R u63 Z1571 63),Z2680,Z4013⟩,⟨Z926,(R u98 Z1932 98),(R u123 Z2942 123),(R Z4126 u109 109)⟩⟩,⟨⟨Z184,Z1214,(R u123 Z2204 123),Z3493⟩,⟨(R u1 Z426 1),(R u32 Z1412 32),(R u63 Z2402 63),Z3936⟩,⟨Z720,(R u98 Z1736 98),(R (R u117 Z2749 117) u119 119),Z4036⟩,⟨(R u18 Z981 18),(R Z1983 u167 167),(R u127 (R u123 Z3045 123) 127),Z4150⟩⟩,⟨⟨Z262,Z1267,Z2252,Z3641⟩,⟨(R Z509 u66 66),(R Z1473 u157 157),(R Z2511 u53 53),Z3959⟩,⟨(R u32 Z791 32),Z1791,(R u63 Z2824 63),Z4057⟩,⟨(R u117 Z1053 117),Z2031,(R (R Z3094 u59 59) u188 188),(R u117 Z1053 117)⟩⟩,⟨⟨Z329,(R u18 Z1303 18),Z2273,Z3842⟩,⟨(R Z590 u140 140),(R u32 Z1512 32),(R (R Z2616 u59 59) u179 179),Z3982⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1839 98),(R (R Z2907 u119 119) u128 128),Z4105⟩,⟨(R u82 Z1108 82),Z2057,(R (R u126 (R Z3226 u125 125) 126) u128 128),(R u82 Z1108 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u82 Z1120 82),Z2064,(R u63 Z3234 63)⟩,⟨Z342,(R u82 Z1323 82),(R Z2298 u173 173),Z3868⟩,⟨Z614,Z1534,(R u123 Z2634 123),Z3994⟩,⟨(R u82 Z902 82),(R Z1875 u53 53),Z2918,Z4112⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1180 u95 95) u119 119),(R u98 Z2154 98),Z3317⟩,⟨Z395,(R u123 Z1382 123),(R u126 Z2375 126),Z3918⟩,⟨(R Z694 u142 142),(R (R u32 Z1627 32) u160 160),Z2694,Z4022⟩,⟨Z949,(R u98 Z1943 98),Z2968,Z4134⟩⟩,⟨⟨(R u1 Z200 1),(R Z1229 u96 96),Z2229,Z3521⟩,⟨(R u65 Z446 65),Z1429,(R Z2460 u176 176),Z3943⟩,⟨Z778,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u126 (R u117 Z2781 117) 126),Z4042⟩,⟨(R u82 Z1007 82),Z1997,(R u127 (R u123 Z3056 123) 127),Z4163⟩⟩,⟨⟨(R Z294 u66 66),Z1280,Z2257,Z3729⟩,⟨Z522,(R (R Z1495 u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),(R Z3967 u79 79)⟩,⟨Z814,(R u34 Z1801 34),Z2866,Z4063⟩,⟨(R u117 Z1065 117),Z2043,Z3111,(R u117 Z1065 117)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1133,(R (R Z2112 u97 97) u109 109),(R u63 Z3239 63)⟩,⟨(R Z350 u79 79),(R u82 Z1332 82),Z2329,Z3900⟩,⟨Z618,(R u126 Z1546 126),(R Z2643 u119 119),(R Z3998 u109 109)⟩,⟨(R u82 Z909 82),(R (R Z1900 u97 97) u109 109),Z2930,Z4117⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1191 32),(R u98 Z2163 98),Z3328⟩,⟨Z401,(R u32 Z1395 32),(R u63 Z2390 63),Z3924⟩,⟨Z703,(R (R u32 Z1631 32) u160 160),Z2699,Z4026⟩,⟨Z961,Z1955,(R u126 Z2992 126),Z4139⟩⟩,⟨⟨(R u65 Z231 65),(R Z1234 u96 96),Z2235,Z3559⟩,⟨Z455,(R Z1446 u96 96),Z2479,Z3950⟩,⟨Z782,Z1769,(R u126 (R u117 Z2788 117) 126),Z4047⟩,⟨(R u82 Z1011 82),(R (R Z2010 u111 111) u119 119),(R u127 (R u123 Z3063 123) 127),(R u82 Z1011 82)⟩⟩,⟨⟨Z300,Z1286,Z2262,Z3769⟩,⟨Z541,(R (R Z1499 u95 95) u125 125),(R u98 (R u82 Z2586 82) 98),(R Z3972 u79 79)⟩,⟨(R (R Z824 u79 79) u96 96),(R u98 Z1826 98),(R Z2883 u184 184),Z4085⟩,⟨(R u18 Z1077 18),Z2047,(R u63 Z3140 63),(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z1154 u151 151),(R u34 Z2122 34),(R u63 Z3246 63)⟩,⟨(R Z374 u136 136),Z1355,Z2336,Z3907⟩,⟨Z634,(R u63 (R u32 Z1562 32) 63),Z2665,Z4010⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1917 34),(R (R Z2938 u59 59) u185 185),Z4122⟩⟩,⟨⟨Z172,(R u32 Z1202 32),(R (R Z2193 u59 59) u171 171),Z3488⟩,⟨Z405,Z1403,(R u63 Z2398 63),Z3931⟩,⟨Z715,(R u34 (R u1 Z1669 1) 34),(R u117 Z2745 117),Z4031⟩,⟨Z969,Z1970,(R u126 Z3004 126),Z4147⟩⟩,⟨⟨(R u65 Z238 65),Z1251,Z2247,Z3633⟩,⟨Z489,(R Z1469 u157 157),(R (R Z2486 u111 111) u128 128),Z3955⟩,⟨Z786,Z1781,(R u63 Z2814 63),Z4054⟩,⟨(R Z1046 u53 53),Z2021,Z3091,(R Z1046 u53 53)⟩⟩,⟨⟨Z314,(R u18 Z1297 18),Z2268,Z3821⟩,⟨(R Z564 u79 79),(R u32 Z1503 32),Z2606,(R Z3978 u79 79)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1836 98),Z2901,Z4099⟩,⟨(R u18 Z1094 18),Z2054,(R u126 Z3223 126),(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1176 u95 95),(R u34 Z2132 34),(R u63 (R u32 Z3271 32) 63)⟩,⟨Z385,(R (R Z1367 u59 59) u155 155),(R u126 Z2369 126),Z3912⟩,⟨(R (R Z667 u79 79) u109 109),(R u63 Z1572 63),Z2690,Z4014⟩,⟨Z935,(R u98 Z1936 98),Z2947,(R Z4127 u109 109)⟩⟩,⟨⟨Z185,Z1215,(R Z2218 u111 111),Z3495⟩,⟨(R u65 Z434 65),(R u32 Z1413 32),Z2435,Z3937⟩,⟨Z721,(R u98 Z1737 98),(R (R (R u117 Z2750 117) u119 119) u125 125),Z4038⟩,⟨(R u82 Z997 82),(R Z1984 u167 167),(R u127 (R u123 Z3049 123) 127),Z4154⟩⟩,⟨⟨Z275,Z1268,Z2253,Z3642⟩,⟨(R Z510 u66 66),Z1478,(R Z2513 u53 53),(R Z3962 u79 79)⟩,⟨(R u32 Z793 32),(R Z1795 u97 97),(R u63 Z2826 63),Z4058⟩,⟨Z1057,Z2039,(R (R Z3096 u59 59) u188 188),Z1057⟩⟩,⟨⟨Z330,(R u18 Z1306 18),Z2282,Z3848⟩,⟨Z602,(R u32 Z1514 32),(R (R Z2619 u59 59) u179 179),Z3983⟩,⟨(R u82 (R u65 Z864 65) 82),Z1850,(R (R Z2909 u119 119) u128 128),Z4107⟩,⟨(R u82 Z1109 82),Z2058,(R (R u126 (R Z3227 u125 125) 126) u128 128),(R u82 Z1109 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1121 82),Z2065,(R u63 Z3235 63)⟩,⟨Z345,(R u82 Z1325 82),(R Z2299 u173 173),Z3895⟩,⟨Z615,(R u126 Z1535 126),(R u123 Z2635 123),Z3995⟩,⟨(R u82 Z903 82),(R u117 Z1881 117),Z2919,(R Z4114 u109 109)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1181 u95 95) u119 119),(R u98 Z2157 98),Z3318⟩,⟨Z396,(R u123 Z1383 123),(R Z2377 u109 109),(R Z3919 u79 79)⟩,⟨(R Z695 u142 142),(R (R u32 Z1628 32) u160 160),Z2695,Z4023⟩,⟨Z950,(R u98 Z1944 98),Z2969,Z4135⟩⟩,⟨⟨(R u1 Z206 1),(R Z1230 u96 96),Z2230,Z3524⟩,⟨(R u65 Z449 65),Z1436,Z2472,Z3944⟩,⟨Z779,Z1746,(R u117 Z2782 117),Z4043⟩,⟨(R u82 Z1008 82),(R (R Z2005 u111 111) u119 119),(R u127 (R u123 Z3057 123) 127),Z4165⟩⟩,⟨⟨(R Z295 u66 66),Z1282,Z2258,Z3732⟩,⟨Z525,(R (R Z1496 u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),(R Z3969 u79 79)⟩,⟨Z816,(R u34 Z1810 34),Z2869,Z4079⟩,⟨(R u117 Z1069 117),Z2044,(R Z3123 u128 128),(R u117 Z1069 117)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1136,(R (R Z2115 u97 97) u109 109),(R u63 Z3240 63)⟩,⟨(R Z351 u79 79),(R u82 Z1334 82),Z2330,Z3901⟩,⟨Z621,(R Z1547 u96 96),Z2647,Z4000⟩,⟨(R u82 Z910 82),Z1905,(R (R Z2933 u59 59) u185 185),Z4118⟩⟩,⟨⟨Z139,(R u32 Z1197 32),Z2166,Z3352⟩,⟨Z402,(R u32 Z1399 32),(R u63 Z2392 63),Z3928⟩,⟨Z704,(R u34 (R u1 Z1663 1) 34),(R u117 Z2732 117),Z4027⟩,⟨Z962,Z1958,(R u126 Z2997 126),Z4142⟩⟩,⟨⟨(R u65 Z232 65),Z1235,Z2240,Z3602⟩,⟨(R Z484 u2 2),Z1447,(R (R Z2482 u111 111) u128 128),(R Z3951 u109 109)⟩,⟨(R u32 Z783 32),Z1777,(R u126 Z2793 126),Z4048⟩,⟨(R u82 Z1012 82),Z2011,(R u123 Z3068 123),(R u82 Z1012 82)⟩⟩,⟨⟨Z308,Z1287,Z2265,Z3773⟩,⟨Z542,Z1500,(R u98 (R u82 Z2587 82) 98),(R Z3974 u79 79)⟩,⟨(R (R Z827 u79 79) u96 96),(R u98 Z1827 98),(R Z2884 u184 184),Z4091⟩,⟨(R u18 Z1081 18),Z2051,(R u126 Z3220 126),(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z1155 u151 151),(R u34 Z2125 34),(R (R u63 (R Z3247 u59 59) 63) u191 191)⟩,⟨(R Z377 u136 136),(R (R Z1363 u59 59) u155 155),Z2338,(R Z3908 u109 109)⟩,⟨Z650,(R u63 (R u32 Z1563 32) 63),Z2678,Z4011⟩,⟨Z917,(R u34 Z1918 34),(R u123 Z2940 123),(R Z4124 u109 109)⟩⟩,⟨⟨Z175,Z1211,(R (R Z2195 u59 59) u171 171),Z3489⟩,⟨Z406,Z1404,(R u63 Z2399 63),Z3933⟩,⟨Z718,(R u34 (R Z1729 u2 2) 34),(R (R (R u117 Z2747 117) u119 119) u125 125),Z4032⟩,⟨(R u18 Z971 18),(R Z1979 u167 167),(R u126 Z3010 126),Z4148⟩⟩,⟨⟨(R u65 Z239 65),Z1260,Z2249,Z3637⟩,⟨Z497,(R Z1470 u157 157),(R Z2487 u128 128),Z3957⟩,⟨(R u32 Z787 32),Z1789,(R u63 Z2815 63),(R Z4055 u109 109)⟩,⟨(R Z1048 u53 53),Z2025,(R (R Z3092 u59 59) u188 188),(R Z1048 u53 53)⟩⟩,⟨⟨Z317,(R u18 Z1299 18),Z2269,Z3823⟩,⟨Z565,Z1506,Z2613,(R Z3979 u79 79)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1837 98),Z2904,Z4103⟩,⟨(R u82 Z1103 82),Z2055,(R (R u126 (R Z3224 u125 125) 126) u128 128),(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1177 u95 95) u119 119),(R u98 Z2145 98),(R u63 Z3272 63)⟩,⟨Z387,(R u123 Z1371 123),Z2370,Z3914⟩,⟨(R (R Z668 u79 79) u109 109),(R u63 Z1573 63),Z2691,Z4017⟩,⟨Z936,(R u98 Z1937 98),(R u123 Z2953 123),(R Z4129 u109 109)⟩⟩,⟨⟨Z187,Z1218,Z2223,Z3496⟩,⟨(R u65 Z437 65),Z1423,(R Z2456 u176 176),Z3938⟩,⟨Z722,(R u98 Z1739 98),(R (R (R u117 Z2752 117) u119 119) u125 125),Z4039⟩,⟨(R u82 Z998 82),Z1985,(R u127 (R u123 Z3050 123) 127),Z4155⟩⟩,⟨⟨Z277,Z1271,Z2254,Z3649⟩,⟨Z512,Z1479,(R u117 Z2525 117),(R Z3963 u79 79)⟩,⟨(R u32 Z794 32),(R Z1796 u97 97),(R Z2829 u53 53),Z4059⟩,⟨(R u117 Z1058 117),Z2040,(R u123 Z3099 123),(R u117 Z1058 117)⟩⟩,⟨⟨Z332,(R u82 Z1316 82),Z2284,Z3849⟩,⟨Z603,(R Z1525 u62 62),(R (R Z2620 u59 59) u179 179),Z3984⟩,⟨(R u82 (R u65 Z866 65) 82),Z1852,(R (R Z2910 u119 119) u128 128),Z4108⟩,⟨(R u82 Z1113 82),Z2059,(R u126 (R Z3228 u125 125) 126),(R u82 Z1113 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1126,Z2076,(R u63 Z3236 63)⟩,⟨(R Z347 u79 79),(R u82 Z1328 82),(R Z2300 u173 173),Z3896⟩,⟨Z616,(R u126 Z1536 126),Z2636,Z3996⟩,⟨(R u82 Z906 82),Z1882,Z2921,Z4115⟩⟩,⟨⟨(R u65 Z128 65),Z1182,(R u98 Z2160 98),Z3324⟩,⟨Z399,(R Z1388 u95 95),(R u63 Z2385 63),Z3922⟩,⟨Z701,(R (R u32 Z1629 32) u160 160),Z2696,(R Z4024 u109 109)⟩,⟨Z951,(R u98 Z1948 98),(R Z2990 u62 62),Z4137⟩⟩,⟨⟨(R u1 Z213 1),(R Z1232 u96 96),Z2231,Z3525⟩,⟨(R u65 Z450 65),Z1440,Z2474,Z3945⟩,⟨(R u32 Z780 32),Z1763,(R u117 Z2783 117),Z4044⟩,⟨(R u82 Z1009 82),(R (R Z2008 u111 111) u119 119),(R u127 (R u123 Z3061 123) 127),(R u82 Z1009 82)⟩⟩,⟨⟨(R Z296 u66 66),Z1283,Z2259,Z3756⟩,⟨Z530,(R (R Z1497 u95 95) u125 125),(R u98 (R u82 Z2577 82) 98),(R Z3970 u79 79)⟩,⟨Z818,(R u34 Z1812 34),(R Z2880 u184 184),Z4081⟩,⟨Z1070,Z2045,(R u63 Z3136 63),Z1070⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1151 u151 151),Z2117,(R u63 Z3244 63)⟩,⟨(R Z352 u79 79),Z1337,Z2331,Z3902⟩,⟨Z622,(R u63 (R u32 Z1557 32) 63),Z2652,Z4006⟩,⟨(R u82 Z912 82),(R u34 Z1906 34),(R (R Z2934 u59 59) u185 185),Z4120⟩⟩,⟨⟨Z159,(R u32 Z1199 32),Z2170,Z3357⟩,⟨Z403,(R u32 Z1400 32),(R u63 Z2394 63),Z3929⟩,⟨Z706,(R u34 (R u1 Z1666 1) 34),(R u117 Z2733 117),Z4028⟩,⟨Z964,Z1961,(R u126 Z2998 126),Z4145⟩⟩,⟨⟨(R u65 Z233 65),Z1242,Z2242,Z3613⟩,⟨Z486,Z1452,(R (R Z2484 u111 111) u128 128),Z3952⟩,⟨Z784,Z1778,(R u126 Z2794 126),Z4051⟩,⟨Z1021,Z2019,Z3071,Z1021⟩⟩,⟨⟨Z309,(R u18 Z1293 18),Z2266,Z3813⟩,⟨Z546,(R u32 Z1501 32),Z2594,(R Z3975 u79 79)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1828 98),Z2897,Z4095⟩,⟨(R u18 Z1082 18),Z2052,(R u126 Z3221 126),(R u18 Z1082 18)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1158,(R u34 Z2126 34),(R u63 Z3269 63)⟩,⟨Z381,(R (R Z1364 u59 59) u155 155),(R u126 Z2367 126),Z3909⟩,⟨Z652,(R u63 Z1566 63),Z2679,Z4012⟩,⟨Z922,(R u34 Z1922 34),(R u123 Z2941 123),(R Z4125 u109 109)⟩⟩,⟨⟨Z176,Z1212,(R (R Z2196 u59 59) u171 171),Z3491⟩,⟨(R u1 Z420 1),(R u32 Z1407 32),(R u63 Z2401 63),Z3934⟩,⟨Z719,(R u98 Z1735 98),(R (R (R u117 Z2748 117) u119 119) u125 125),Z4034⟩,⟨(R u18 Z972 18),(R Z1982 u167 167),Z3015,Z4149⟩⟩,⟨⟨Z244,Z1262,Z2250,Z3639⟩,⟨Z498,(R Z1471 u157 157),Z2488,Z3958⟩,⟨(R u32 Z789 32),Z1790,(R u63 Z2823 63),Z4056⟩,⟨Z1051,Z2028,(R (R Z3093 u59 59) u188 188),Z1051⟩⟩,⟨⟨Z320,(R u18 Z1302 18),Z2270,Z3824⟩,⟨(R Z588 u140 140),Z1508,(R (R Z2615 u59 59) u179 179),Z3981⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1838 98),(R (R Z2906 u119 119) u128 128),(R Z4104 u109 109)⟩,⟨(R u82 Z1107 82),Z2056,(R (R u126 (R Z3225 u125 125) 126) u128 128),(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1178 u119 119),(R u98 Z2148 98),(R u63 (R u32 Z3273 32) 63)⟩,⟨Z388,(R u123 Z1376 123),(R u126 Z2371 126),Z3915⟩,⟨(R (R Z670 u79 79) u109 109),(R u32 Z1617 32),Z2692,Z4018⟩,⟨Z940,(R u98 Z1938 98),(R Z2963 u125 125),(R Z4130 u109 109)⟩⟩,⟨⟨(R Z190 u66 66),Z1224,Z2224,Z3498⟩,⟨(R u65 Z440 65),Z1424,(R Z2458 u176 176),(R Z3940 u79 79)⟩,⟨Z723,(R u98 Z1740 98),Z2753,(R Z4040 u109 109)⟩,⟨(R u82 Z999 82),Z1988,(R u127 (R u123 Z3051 123) 127),Z4156⟩⟩,⟨⟨Z287,Z1273,Z2255,Z3670⟩,⟨Z518,Z1481,(R Z2538 u97 97),(R Z3964 u79 79)⟩,⟨(R u32 Z796 32),Z1799,Z2859,Z4061⟩,⟨Z1063,Z2041,(R u123 Z3100 123),Z1063⟩⟩,⟨⟨Z333,(R u82 Z1319 82),Z2293,Z3854⟩,⟨Z612,Z1532,(R u123 Z2622 123),Z3985⟩,⟨(R u18 (R Z900 u2 2) 18),Z1854,(R Z2911 u128 128),Z4110⟩,⟨(R u82 Z1114 82),Z2060,(R (R u126 Z3229 126) u128 128),(R u82 Z1114 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
