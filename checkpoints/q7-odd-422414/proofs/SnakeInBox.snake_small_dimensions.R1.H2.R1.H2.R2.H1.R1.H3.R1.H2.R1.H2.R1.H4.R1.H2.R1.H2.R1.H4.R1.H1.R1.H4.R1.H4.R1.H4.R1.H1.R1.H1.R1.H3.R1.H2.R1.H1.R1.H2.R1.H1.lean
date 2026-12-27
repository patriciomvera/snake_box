import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2082397 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 95667980976156) (lf 90119) (lf 90119)) (lf 1417385) (lf 1876181) (lf 1657386792527724592)) (node (node (lf 9887797121270329483274) (lf 12214640694) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 3288703019) (lf 7584096337) (lf 3187075)) (node (node (lf 1237015) (lf 14630715482) (lf 1237015) (lf 1237015)) (lf 32439284424723) (lf 53332287332377) (lf 3424567)) (node (lf 120409073868947) (lf 101717107875993) (lf 1876069) (lf 3244397))) (node (node (node (lf 2617319431) (lf 11677319203) (lf 2617319431) (lf 2617319431)) (lf 11342766215) (lf 14564270279) (lf 134706483716307)) (node (node (lf 96216999387275) (lf 131953878499386) (lf 96216999387275) (lf 96216999387275)) (lf 1433647) (lf 63228026216531) (lf 3293453)) (node (node (lf 118209782145171) (lf 1876088) (lf 118209782145171) (lf 118209782145171)) (lf 4094074931) (lf 14832853203) (lf 3547567)) (node (lf 990879889489084556) (lf 12550815898) (lf 15168225446) (lf 3309943))) (node (node (node (lf 7305658333200028598407) (lf 15704342563) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12416524455) (lf 99740291233316286277107722) (lf 134706483601589)) (node (node (lf 114910844559497) (lf 14362001475) (lf 114910844559497) (lf 114910844559497)) (lf 1450033) (lf 6241820693) (lf 3490077)) (node (lf 101715094462613) (lf 31339772698647) (lf 53332555767837) (lf 3162451)) (node (lf 4362346513) (lf 95509714816837451367415836) (lf 130307900334283) (lf 100065222246416))) (node (node (node (lf 1812062219) (lf 119858445107246) (lf 1812062219) (lf 1812062219)) (lf 102816082665643) (lf 15906480331) (lf 8121032761)) (node (node (lf 12013707411) (lf 16913031292) (lf 12013707411) (lf 12013707411)) (lf 97318524493969) (lf 5973401623) (lf 3309863)) (node (lf 1946378251) (lf 31339772813337) (lf 1794263) (lf 3473761)) (node (lf 352291) (lf 811075) (lf 132507057873069) (lf 95667712540696)))) (node (node (node (node (lf 1138823) (lf 10469531676) (lf 1138823) (lf 1138823)) (lf 1876141) (lf 14430052551) (lf 132506789224625)) (node (node (lf 95118293082253) (lf 133053121708086) (lf 95118293082253) (lf 95118293082253)) (lf 3288702989) (lf 53331750395921) (lf 3293443)) (node (node (lf 5838675991) (lf 15704342624) (lf 5838675991) (lf 5838675991)) (lf 133602945179827) (lf 103972048106303450790821912) (lf 3473723)) (node (lf 981886983818403978) (lf 864792845495992472) (lf 958565) (lf 3375473))) (node (node (node (lf 4764852231) (lf 12482723875) (lf 4764852231) (lf 4764852231)) (lf 12282290311) (lf 15638077641) (lf 134156727894226)) (node (node (lf 95667176464518) (lf 12885450816) (lf 95667176464518) (lf 95667176464518)) (lf 1360113478899417102) (lf 133605361361107) (lf 3522833)) (node (node (lf 1253401) (lf 133056611369066) (lf 1253401) (lf 1253401)) (lf 7852204085) (lf 14698569931) (lf 3260741)) (node (lf 157232310468630) (lf 35738222026805) (lf 13282160193960214593576) (lf 3219847))) (node (node (node (lf 9740205152083120300038) (lf 16241279011) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 15637815465) (lf 1053962173263995074) (lf 1135041811574325428)) (node (node (lf 7674638256168252833928) (lf 786499) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446959) (lf 16443416787) (lf 3440927)) (node (lf 119307817394325) (lf 3691307031) (lf 105181121517887267174711324) (lf 3211609)) (node (lf 53328528744465) (lf 1441187618913452080) (lf 129758144512170) (lf 117657408552976))) (node (node (node (lf 5033385995) (lf 128654538260526) (lf 5033385995) (lf 5033385995)) (lf 129205167038635) (lf 14832738445) (lf 13872496542763149099064)) (node (node (lf 14161207443) (lf 15369683030) (lf 14161207443) (lf 14161207443)) (lf 132503030849681) (lf 14564384919) (lf 3326251)) (node (lf 3959644179) (lf 31339772715033) (lf 53332555735073) (lf 3162467)) (node (lf 1400995) (lf 1859779) (lf 139104396091565) (lf 13087473688)))) (node (node (node (node (lf 1204363) (lf 10469769244) (lf 1204363) (lf 1204363)) (lf 30239724216359) (lf 1646665) (lf 132506990543024)) (node (node (lf 918828892453732493) (lf 12482797626) (lf 918828892453732493) (lf 918828892453732493)) (lf 7315234829) (lf 132505178579089) (lf 3482023)) (node (node (lf 5838659591) (lf 16912449632) (lf 5838659591) (lf 5838659591)) (lf 133603213631667) (lf 119311240331416) (lf 3326269)) (node (lf 51131384569883) (lf 1531963) (lf 2007269) (lf 3506545))) (node (node (node (lf 9597689991) (lf 1597603) (lf 9597689991) (lf 9597689991)) (lf 3825541159) (lf 8560262142083443769480) (lf 2007157)) (node (node (lf 82209907429036952849072136) (lf 12885688384) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 97318524510351) (lf 8043744303020015894674) (lf 3211543)) (node (node (lf 48932092846103) (lf 16107110512) (lf 48932092846103) (lf 48932092846103)) (lf 12148170901) (lf 1810525) (lf 3211591)) (node (lf 1318945) (lf 68723570860085) (lf 15638012073) (lf 3473789))) (node (node (node (lf 92919001325703) (lf 16912449571) (lf 92919001325703) (lf 92919001325703)) (lf 8560118009301034123400) (lf 7315497035) (lf 942167)) (node (node (lf 1812127763) (lf 15705071722) (lf 1812127763) (lf 1812127763)) (lf 62126769446953) (lf 14564368533) (lf 3178789)) (node (lf 6789122479188201341064) (lf 101717107859607) (lf 121510733389981) (lf 3473755)) (node (lf 106113677893785) (lf 106115288670369) (lf 68727060930667) (lf 15369109520))) (node (node (node (lf 13624254603) (lf 138550143057966) (lf 13624254603) (lf 13624254603)) (lf 129204361715851) (lf 183623811153934) (lf 1711436585662906428)) (node (node (lf 1220629) (lf 14362280022) (lf 1220629) (lf 1220629)) (lf 106114751733905) (lf 972895731106496662) (lf 3506479)) (node (lf 6107389979) (lf 35737953443865) (lf 1585320401323098144) (lf 3211625)) (node (lf 434211) (lf 1646787) (lf 9298240007368016167084) (lf 15369175064)))) (node (node (node (node (lf 1597587) (lf 131951865233436) (lf 1597587) (lf 1597587)) (lf 96218610196615) (lf 5973352521) (lf 64329148424243)) (node (node (lf 3154255887) (lf 12483035194) (lf 3154255887) (lf 3154255887)) (lf 11879686285) (lf 131955422757008) (lf 3178761)) (node (node (lf 118207768879251) (lf 16108003440) (lf 118207768879251) (lf 118207768879251)) (lf 8929043885775664726162) (lf 1558296054712647754) (lf 3440961)) (node (lf 121506840682651) (lf 1414163272303001626) (lf 15235342503) (lf 3309941))) (node (node (node (lf 11208351879) (lf 14631067738) (lf 11208351879) (lf 11208351879)) (lf 7046832169) (lf 7181393995) (lf 112434528969722038816768052)) (node (node (lf 97317584773261) (lf 131954281152576) (lf 97317584773261) (lf 97317584773261)) (lf 96768768688294) (lf 7852433491) (lf 3244315)) (node (node (lf 84628054252200188107210760) (lf 16912449656) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 16443154581) (lf 53332555816989) (lf 3408207)) (node (lf 6509830173) (lf 68723839311925) (lf 1630362445917470794) (lf 83572547584016))) (node (node (node (lf 900812294115631238) (lf 105564793733166) (lf 900812294115631238) (lf 900812294115631238)) (lf 58827831894059) (lf 6241755149) (lf 8121131113)) (node (node (lf 5570453523) (lf 16241942642) (lf 5570453523) (lf 5570453523)) (lf 106114751783085) (lf 9003002018649834406036) (lf 3309861)) (node (lf 7969822190145161576584) (lf 101167352037526) (lf 1135028616763703500) (lf 3318163)) (node (lf 105563922071704) (lf 106115221553312) (lf 110016824868412175078228012) (lf 9664659472))) (node (node (node (lf 11476885643) (lf 13087719478) (lf 11476885643) (lf 11476885643)) (lf 8633859947400709554314) (lf 6510223437) (lf 16980541676)) (node (node (lf 99516339658901) (lf 15369715802) (lf 99516339658901) (lf 99516339658901)) (lf 7084346957107568115856) (lf 66526963769431) (lf 3162419)) (node (lf 102814874558611) (lf 106115288719541) (lf 13060772240729089523746) (lf 3391851)) (node (lf 10773348927599370633250) (lf 1745097) (lf 1974385) (lf 10201530392))))) (node (node (node (node (node (lf 155655) (lf 100066027552796) (lf 155655) (lf 155655)) (lf 1482921) (lf 1026937276964864194) (lf 1657386792259289136)) (node (node (lf 9887797121271134789642) (lf 15369420854) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 4094009387) (lf 6510223377) (lf 3195139)) (node (node (lf 1677910035) (lf 138553095848026) (lf 1677910035) (lf 1677910035)) (lf 92487031301390908245950482) (lf 66526963769417) (lf 3211577)) (node (lf 120409073868939) (lf 106115288703129) (lf 827491) (lf 3309933))) (node (node (node (lf 4764803079) (lf 11678277678) (lf 4764803079) (lf 4764803079)) (lf 100617059360903) (lf 15638012103) (lf 134706483716275)) (node (node (lf 96216999387271) (lf 133053390143546) (lf 96216999387271) (lf 96216999387271)) (lf 26941189349415) (lf 63228026183699) (lf 3326221)) (node (node (lf 118209782145159) (lf 16912449637) (lf 118209782145159) (lf 118209782145159)) (lf 7852171315) (lf 14832853195) (lf 3178821)) (node (lf 990878240020267148) (lf 12550750362) (lf 1908841) (lf 3424633))) (node (node (node (lf 13745036271623) (lf 15704809578) (lf 13745036271623) (lf 13745036271623)) (lf 15637749927) (lf 129207314784459) (lf 139104664330421)) (node (node (lf 6493974569610265067656) (lf 14362894422) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35737416622125) (lf 7852433429) (lf 3522845)) (node (lf 101715631349911) (lf 3825655847) (lf 68725987057741) (lf 3277139)) (node (lf 6509830161) (lf 1581121) (lf 130307900334251) (lf 102264245534736))) (node (node (node (lf 2885804043) (lf 11677728814) (lf 2885804043) (lf 2885804043)) (lf 96218878664843) (lf 14832771277) (lf 8120901689)) (node (node (lf 14161191059) (lf 119861129461846) (lf 14161191059) (lf 14161191059)) (lf 132503030849705) (lf 5839052823) (lf 3326247)) (node (lf 3959660571) (lf 35737953558569) (lf 1786070) (lf 3490145)) (node (lf 417827) (lf 1630403) (lf 139104127639757) (lf 100065759117336)))) (node (node (node (node (lf 1204359) (lf 13087506460) (lf 1204359) (lf 1204359)) (lf 1876149) (lf 118210990497927) (lf 132506990739664)) (node (node (lf 112710479126669) (lf 12214796342) (lf 112710479126669) (lf 112710479126669)) (lf 7315267629) (lf 62128917192777) (lf 3326211)) (node (node (lf 3691175955) (lf 16107044960) (lf 3691175955) (lf 3691175955)) (lf 133603213615283) (lf 119311441764505) (lf 3506491)) (node (lf 981886983751221386) (lf 833265998702641304) (lf 1876195) (lf 3408241))) (node (node (node (lf 2617434119) (lf 12483584058) (lf 2617434119) (lf 2617434119)) (lf 6715398561535624495238) (lf 14027399305) (lf 134156727894194)) (node (node (lf 1187857) (lf 13087801408) (lf 1187857) (lf 1187857)) (lf 1360113478899384334) (lf 133605361377491) (lf 3424531)) (node (node (lf 48929945346069) (lf 15704457322) (lf 48929945346069) (lf 48929945346069)) (lf 4094074901) (lf 14698569883) (lf 3293509)) (node (lf 157232310468622) (lf 35738222026797) (lf 13282196222757233557544) (lf 3375485))) (node (node (node (lf 9740205152083657170950) (lf 16241680498) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 12416524425) (lf 981896882577490058) (lf 991347)) (node (node (lf 1543675923) (lf 1597536) (lf 1543675923) (lf 1543675923)) (lf 62125695688721) (lf 14295916693) (lf 3473695)) (node (lf 101715094446217) (lf 11437233557518980268054) (lf 139103053766869) (lf 3277145)) (node (lf 53330676293657) (lf 1441187618913452064) (lf 129758144315562) (lf 119856431841296))) (node (node (node (lf 9597722763) (lf 131953073193006) (lf 9597722763) (lf 9597722763)) (lf 129204227498123) (lf 15906480269) (lf 2072701)) (node (node (lf 12013756563) (lf 128657222615126) (lf 12013756563) (lf 12013756563)) (lf 106114751766673) (lf 14430134471) (lf 3359023)) (node (lf 6107127827) (lf 66524279136281) (lf 53332287299617) (lf 3195235)) (node (lf 1466531) (lf 630857) (lf 132507057627309) (lf 117657945423896)))) (node (node (node (node (lf 1335435) (lf 10469810204) (lf 1335435) (lf 1335435)) (lf 30239724199943) (lf 5973286983) (lf 132506722107568)) (node (node (lf 1171471) (lf 13087752250) (lf 1171471) (lf 1171471)) (lf 11879686315) (lf 132505178546321) (lf 3514795)) (node (node (lf 5838921751) (lf 15704342629) (lf 5838921751) (lf 5838921751)) (lf 133602945163411) (lf 1794139) (lf 3350935)) (node (lf 85837127663781805736280084) (lf 33539064422427) (lf 15638225095) (lf 3539313))) (node (node (node (lf 11208302727) (lf 14362001443) (lf 11208302727) (lf 11208302727)) (lf 2751782921) (lf 1663051) (lf 68727597867123)) (node (node (lf 88520417992841) (lf 12885729344) (lf 88520417992841) (lf 88520417992841)) (lf 97318524477583) (lf 8929188018558074372242) (lf 3277079)) (node (node (lf 48932092846101) (lf 138554572243056) (lf 48932092846101) (lf 48932092846101)) (lf 16443154611) (lf 53332555817045) (lf 3342663)) (node (lf 2214830105) (lf 68723570860077) (lf 1080992018976014504) (lf 3506557))) (node (node (node (lf 110512261111943) (lf 16912769148) (lf 110512261111943) (lf 110512261111943)) (lf 1400875) (lf 7315529805) (lf 942135)) (node (node (lf 5570224147) (lf 16107044931) (lf 5570224147) (lf 5570224147)) (lf 62126769446929) (lf 16443482325) (lf 3195173)) (node (lf 7969714099905612644488) (lf 100617327796375) (lf 139103053766813) (lf 3490139)) (node (lf 106113677893777) (lf 12953518256) (lf 62129722712109) (lf 128652524994576))) (node (node (node (lf 10403045515) (lf 102266795671606) (lf 10403045515) (lf 10403045515)) (lf 129205167022219) (lf 183623811121166) (lf 1711436585126035516)) (node (node (lf 10182981059645284720658) (lf 138552827412566) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 132504104607913) (lf 1777753) (lf 3522863)) (node (lf 50031738707987) (lf 66524816023593) (lf 1585320401323032608) (lf 3309929)) (node (lf 368681) (lf 1679555) (lf 8855504637150434525356) (lf 128653061865496)))) (node (node (node (node (lf 873787397950750854) (lf 133051376877596) (lf 873787397950750854) (lf 873787397950750854)) (lf 11745435815) (lf 7047159881) (lf 7718330451)) (node (node (lf 122891) (lf 12483076154) (lf 122891) (lf 122891)) (lf 15906250925) (lf 131955422724240) (lf 3227913)) (node (node (lf 100615582834823) (lf 16241279077) (lf 100615582834823) (lf 100615582834823)) (lf 8929061900174174208146) (lf 1558296054712647706) (lf 3473729)) (node (lf 121506572230805) (lf 1414163272302936090) (lf 15571108038) (lf 3342709))) (node (node (node (lf 13355835527) (lf 786467) (lf 13355835527) (lf 13355835527)) (lf 3825541129) (lf 6107521035) (lf 112434676557187076642734132)) (node (node (lf 114909770817677) (lf 133053792796736) (lf 114909770817677) (lf 114909770817677)) (lf 96768768688270) (lf 6241853525) (lf 3277083)) (node (lf 84628054252200188107194376) (lf 1098979476296319124) (lf 68725718605909) (lf 3457359)) (node (lf 2214797329) (lf 35738221912093) (lf 1630362445917470762) (lf 85771570872336))) (node (node (node (lf 900812294652502150) (lf 11677491246) (lf 900812294652502150) (lf 900812294652502150)) (lf 58827831861259) (lf 7315496973) (lf 8121131097)) (node (node (lf 82814444134824463330082835) (lf 983107) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 97318524526737) (lf 1761367) (lf 3326245)) (node (lf 7969822190145161560200) (lf 100617260679318) (lf 995415378645057692) (lf 3375457)) (node (lf 105563922071696) (lf 581699) (lf 110016824881924623227781164) (lf 138548129792016))) (node (node (node (lf 13624369291) (lf 117659958689846) (lf 13624369291) (lf 13624369291)) (lf 8633913990596238000266) (lf 7583965261) (lf 16980541660)) (node (node (lf 117108525703317) (lf 128657491050586) (lf 117108525703317) (lf 117108525703317)) (lf 8855234388183685070992) (lf 53332287348761) (lf 3309875)) (node (lf 102814874558603) (lf 101717107974297) (lf 13060808269526108487714) (lf 3457387)) (node (lf 1384611) (lf 1876169) (lf 1657386792527921232) (lf 138548666662936))))) (node (node (node (node (node (lf 286727) (lf 102265050841116) (lf 286727) (lf 286727)) (lf 1876137) (lf 1630279) (lf 132507057856721)) (node (node (lf 86321394720907) (lf 128655075131446) (lf 86321394720907) (lf 86321394720907)) (lf 7315234859) (lf 7583965201) (lf 3227907)) (node (node (lf 1677910023) (lf 827488) (lf 1677910023) (lf 1677910023)) (lf 102816619602099) (lf 53332287234073) (lf 3359035)) (node (lf 981870491076804746) (lf 106115288604825) (lf 860261) (lf 3342701))) (node (node (node (lf 1543626759) (lf 12214255651) (lf 1543626759) (lf 1543626759)) (lf 12282355879) (lf 13490512009) (lf 134706483585203)) (node (node (lf 79174434898054) (lf 12483231802) (lf 79174434898054) (lf 79174434898054)) (lf 11142049619144025096206) (lf 102158438002440724053245970) (lf 3457297)) (node (node (lf 819738705199775878) (lf 16913309820) (lf 819738705199775878) (lf 819738705199775878)) (lf 4094107701) (lf 14832853147) (lf 3195205)) (node (lf 990879889489035404) (lf 102816283967642) (lf 66528037642313) (lf 3449251))) (node (node (node (lf 22541666164743) (lf 16107044899) (lf 22541666164743) (lf 22541666164743)) (lf 12416589993) (lf 129206375243915) (lf 1135041812513980596)) (node (node (lf 7674638247921714299016) (lf 14630469699) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737416622121) (lf 14564368595) (lf 3359007)) (node (lf 101715094462601) (lf 3825655831) (lf 53332555702301) (lf 3293523)) (node (lf 6510092321) (lf 35738222010417) (lf 130307900137643) (lf 105562780467216))) (node (node (node (lf 5033287691) (lf 11677769774) (lf 5033287691) (lf 5033287691)) (lf 129204361732267) (lf 15906513101) (lf 66528306077785)) (node (node (lf 10403111059) (lf 14362083414) (lf 10403111059) (lf 10403111059)) (lf 106114751783057) (lf 14564384979) (lf 3162411)) (node (lf 6107144219) (lf 35737953558553) (lf 53332555800657) (lf 3514795)) (node (lf 811043) (lf 1663171) (lf 139104127639725) (lf 102264782405656)))) (node (node (node (node (lf 1335431) (lf 117658213859356) (lf 1335431) (lf 1335431)) (lf 1026919682631073954) (lf 14430036103) (lf 132506990739632)) (node (node (lf 112711552966797) (lf 138550679928886) (lf 112711552966797) (lf 112711552966797)) (lf 4094009357) (lf 53331750363153) (lf 3350935)) (node (node (lf 5838659603) (lf 16241279072) (lf 5838659603) (lf 5838659603)) (lf 133602810945683) (lf 119311441666201) (lf 3522875)) (node (lf 1286173) (lf 864792845495894168) (lf 1908965) (lf 3457393))) (node (node (node (lf 4764917767) (lf 12885426211) (lf 4764917767) (lf 4764917767)) (lf 1384489) (lf 15638143177) (lf 134156727763122)) (node (node (lf 82209907356971112272592904) (lf 117660629778496) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 1360112928808026126) (lf 133605092909203) (lf 3277077)) (node (node (lf 31337759301641) (lf 138554169589866) (lf 31337759301641) (lf 31337759301641)) (lf 7852236853) (lf 14698504347) (lf 3342661)) (node (lf 157232310435854) (lf 35738222026781) (lf 16175145161) (lf 3391869))) (node (node (node (lf 84122371432583) (lf 983075) (lf 84122371432583) (lf 84122371432583)) (lf 15637881001) (lf 1053962173196812426) (lf 991319)) (node (node (lf 1812111379) (lf 1597541) (lf 1812111379) (lf 1812111379)) (lf 35737416605713) (lf 14832836821) (lf 3490079)) (node (lf 119309428007061) (lf 101717107957927) (lf 121510733455517) (lf 3359067)) (node (lf 53330676293649) (lf 1441187618913386528) (lf 129207784521898) (lf 9664462864))) (node (node (node (lf 10403029131) (lf 133052584837166) (lf 10403029131) (lf 10403029131)) (lf 102816082649227) (lf 8707854109071898132620) (lf 1711436585663037532)) (node (node (lf 14161240211) (lf 131955757547606) (lf 14161240211) (lf 14161240211)) (lf 132504104607917) (lf 14430134423) (lf 3408175)) (node (lf 3959644171) (lf 35737953542169) (lf 1585320401323098192) (lf 3309923)) (node (lf 1859747) (lf 696393) (lf 139104127393965) (lf 119856968712216)))) (node (node (node (node (lf 1597579) (lf 15369207836) (lf 1597579) (lf 1597579)) (lf 10846928731713944436742) (lf 7047028807) (lf 1990771)) (node (node (lf 3154255887) (lf 117660227125306) (lf 3154255887) (lf 3154255887)) (lf 11611234445) (lf 131955422757064) (lf 3547567)) (node (node (lf 84023517546404981246148614) (lf 15705350250) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 133603213598867) (lf 51133398278219) (lf 3375425)) (node (lf 85837127663781805736280076) (lf 11584825526706189451290) (lf 15638225063) (lf 3391859))) (node (node (node (lf 13355786375) (lf 14362632278) (lf 13355786375) (lf 13355786375)) (lf 3825606697) (lf 6107537483) (lf 68727597867093)) (node (node (lf 114909770817679) (lf 15369502784) (lf 114909770817679) (lf 114909770817679)) (lf 96218744414351) (lf 1744981) (lf 3424537)) (node (node (lf 84626873552489231146975240) (lf 16241328242) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 12416622741) (lf 53332555817037) (lf 3162443)) (node (lf 2214830097) (lf 68723570860061) (lf 1925227) (lf 3539325))) (node (node (node (lf 92919001391241) (lf 100067235512366) (lf 92919001391241) (lf 92919001391241)) (lf 32438747504683) (lf 5436448781) (lf 712759)) (node (node (lf 3422773267) (lf 16107724912) (lf 3422773267) (lf 3422773267)) (lf 91882494582086001678942224) (lf 14832803989) (lf 3227941)) (node (lf 7969822190145161576596) (lf 101167352135846) (lf 139103053717661) (lf 3539291)) (node (lf 106113677861009) (lf 12953518240) (lf 68726792478797) (lf 131951059927056))) (node (node (node (lf 11476787339) (lf 105565330604086) (lf 11476787339) (lf 11476787339)) (lf 6862972516324592599178) (lf 183623408467982) (lf 139104664527069)) (node (node (lf 10182981059645553156114) (lf 14630518874) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 132503030800529) (lf 53332287348821) (lf 3244337)) (node (lf 50031738707979) (lf 66524816023577) (lf 1585320401054597152) (lf 3342697)) (node (lf 434217) (lf 1745091) (lf 9298226494919463764140) (lf 131951596797976)))) (node (node (node (node (lf 1105927) (lf 10469965852) (lf 1105927) (lf 1105927)) (lf 100616656707719) (lf 5973286921) (lf 7718199347)) (node (node (lf 122887) (lf 15369453626) (lf 122887) (lf 122887)) (lf 15906218125) (lf 1728595) (lf 3178765)) (node (node (lf 118207768879239) (lf 16242221170) (lf 118207768879239) (lf 118207768879239)) (lf 1482805) (lf 1558296054712582170) (lf 3506497)) (node (lf 720662262378037388) (lf 1414162721943142426) (lf 15571108006) (lf 3252619))) (node (node (node (lf 11208417415) (lf 1335392) (lf 11208417415) (lf 11208417415)) (lf 7046897705) (lf 7181262859) (lf 139104664576213)) (node (node (lf 97317584773257) (lf 12885884992) (lf 97317584773257) (lf 97317584773257)) (lf 96768768655502) (lf 7852466261) (lf 3375389)) (node (lf 88520954929301) (lf 1499191) (lf 68725718605853) (lf 3490127)) (node (lf 4362346521) (lf 68723839311917) (lf 1630362445917274154) (lf 10939924496))) (node (node (node (lf 1138699) (lf 13087653934) (lf 1138699) (lf 1138699)) (lf 90067113590792198824411146) (lf 14027432139) (lf 8121131065)) (node (node (lf 10134659219) (lf 1597560) (lf 10134659219) (lf 10134659219)) (lf 132503030849709) (lf 5973401683) (lf 3162407)) (node (lf 1269787) (lf 1515577) (lf 1135028616763703452) (lf 3408225)) (node (lf 105563922038928) (lf 614467) (lf 139104396091627) (lf 85772107743256))) (node (node (node (lf 13624500363) (lf 119858981978166) (lf 13624500363) (lf 13624500363)) (lf 8633913991695749628042) (lf 6510223433) (lf 16980476124)) (node (node (lf 954862087250813074) (lf 131956025983066) (lf 954862087250813074) (lf 954862087250813074)) (lf 1466419) (lf 66526426882073) (lf 3326259)) (node (lf 120407060603019) (lf 106115288719529) (lf 16309379299) (lf 3506539)) (node (lf 1417379) (lf 1745101) (lf 1657386792527921200) (lf 10469269532))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 105563585773596) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1482925) (lf 12027664485213765386246) (lf 132507057856689)) (node (node (lf 95118293049483) (lf 131953610063926) (lf 95118293049483) (lf 95118293049483)) (lf 4094042157) (lf 62128917192781) (lf 3260675)) (node (node (lf 3691192343) (lf 1876064) (lf 3691192343) (lf 3691192343)) (lf 100617462112403) (lf 66526963769369) (lf 3391803)) (node (lf 981886983818403986) (lf 864792845495992488) (lf 893029) (lf 3285391))) (node (node (node (lf 2617368583) (lf 12215148598) (lf 2617368583) (lf 2617368583)) (lf 11745419399) (lf 14564335817) (lf 133605898215603)) (node (node (lf 95667176464522) (lf 138550948364346) (lf 95667176464522) (lf 95667176464522)) (lf 1360113478899417126) (lf 133605092925651) (lf 3490065)) (node (node (lf 963853893275631750) (lf 131957099724906) (lf 963853893275631750) (lf 963853893275631750)) (lf 3825639445) (lf 121510733439131) (lf 3227973)) (node (lf 1288047087359016974) (lf 102816283967642) (lf 66528037642281) (lf 3187075))) (node (node (node (lf 40133852274697) (lf 16107462768) (lf 40133852274697) (lf 40133852274697)) (lf 11879653513) (lf 129207314768011) (lf 1103514964915290292)) (node (node (lf 7674638256168252850312) (lf 14631329882) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35737416622097) (lf 14832804051) (lf 3408159)) (node (lf 101715631349909) (lf 3691405335) (lf 68725987057693) (lf 3342675)) (node (lf 53330676293661) (lf 35738221944865) (lf 129758144512202) (lf 13087408144))) (node (node (node (lf 2885902347) (lf 15369355310) (lf 2885902347) (lf 2885902347)) (lf 102815948431499) (lf 15906611405) (lf 66527500640313)) (node (node (lf 12013723795) (lf 14362124374) (lf 12013723795) (lf 12013723795)) (lf 132504104607919) (lf 14564384967) (lf 3309867)) (node (lf 50031738724379) (lf 66524816023607) (lf 53332555800609) (lf 3539297)) (node (lf 1368227) (lf 1728707) (lf 139104396091597) (lf 105563317338136)))) (node (node (node (node (lf 1597575) (lf 119857237147676) (lf 1597575) (lf 1597575)) (lf 1368103) (lf 963880284776317062) (lf 1085497268139327664)) (node (node (lf 918828892453707914) (lf 105565599039546) (lf 918828892453707914) (lf 918828892453707914)) (lf 7315365933) (lf 62128917192721) (lf 3449251)) (node (node (lf 3691175943) (lf 983136) (lf 3691175943) (lf 3691175943)) (lf 102816619585683) (lf 119311374647496) (lf 3277117)) (node (lf 33537051025421) (lf 864792845361676440) (lf 1941733) (lf 3482023))) (node (node (node (lf 4765048839) (lf 12886237248) (lf 4765048839) (lf 4765048839)) (lf 3288670247) (lf 15638012041) (lf 133605831098546)) (node (node (lf 82209907429036952849072140) (lf 119859653066816) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 97318524510375) (lf 133605361344659) (lf 3326229)) (node (node (lf 48929945346057) (lf 133057014022256) (lf 48929945346057) (lf 48929945346057)) (lf 12416622771) (lf 990912328639266970) (lf 3162439)) (node (lf 157231907782670) (lf 68723839311931) (lf 16175145129) (lf 3416479))) (node (node (node (lf 92918464454791) (lf 1335416) (lf 92918464454791) (lf 92918464454791)) (lf 15637749897) (lf 6241755211) (lf 991287)) (node (node (lf 5570207763) (lf 1876163) (lf 5570207763) (lf 5570207763)) (lf 62126769446957) (lf 16443449557) (lf 3522847)) (node (lf 119309428072601) (lf 101717107957911) (lf 139103053766861) (lf 3391835)) (node (lf 88521223381137) (lf 1441187618644951072) (lf 1941613) (lf 9664503824))) (node (node (node (lf 11476770955) (lf 11677925422) (lf 11476770955) (lf 11476770955)) (lf 129205167055019) (lf 183623811153990) (lf 1711436585663037500)) (node (node (lf 14161436819) (lf 133055269191766) (lf 14161436819) (lf 14161436819)) (lf 132503030833297) (lf 14430036119) (lf 3457327)) (node (lf 6107127819) (lf 66524816023605) (lf 12986944727638820388896) (lf 3342691)) (node (lf 368675) (lf 11953940565911115726914) (lf 9298240007368016167116) (lf 10201333784)))) (node (node (node (node (lf 1335443) (lf 128653330300956) (lf 1335443) (lf 1335443)) (lf 100617059377319) (lf 4899528713) (lf 7852679251)) (node (node (lf 139279) (lf 119859250413626) (lf 139279) (lf 139279)) (lf 15906218155) (lf 114912656949392) (lf 3383707)) (node (node (lf 100615582834835) (lf 16107044965) (lf 100615582834835) (lf 100615582834835)) (lf 6863008549520194945170) (lf 51133398212635) (lf 3408193)) (node (lf 88521223397525) (lf 1414163272303001642) (lf 15637995687) (lf 3277173))) (node (node (node (lf 10134610055) (lf 14630469667) (lf 10134610055) (lf 10134610055)) (lf 3288670217) (lf 7181279307) (lf 68727597867061)) (node (node (lf 97316510998665) (lf 128655746220096) (lf 97316510998665) (lf 97316510998665)) (lf 792729753094504590) (lf 5973385299) (lf 3522841)) (node (node (lf 84628054252200188107210772) (lf 138554706460786) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 16443187381) (lf 68725987057755) (lf 3359055)) (node (lf 4362346525) (lf 35738221977629) (lf 59930564976683) (lf 3383707))) (node (node (node (lf 110511187435657) (lf 102266258800686) (lf 110511187435657) (lf 110511187435657)) (lf 32438747488267) (lf 7315628109) (lf 1684412238985347126)) (node (node (lf 5570256915) (lf 16241279043) (lf 5570256915) (lf 5570256915)) (lf 91882494649641645356941328) (lf 16443416725) (lf 3260709)) (node (lf 7969822186296669536392) (lf 101167352135830) (lf 139103053652125) (lf 3244381)) (node (lf 88521156264080) (lf 12953452704) (lf 110016382146554406048989228) (lf 133050571571216))) (node (node (node (lf 13624270987) (lf 12214362166) (lf 13624270987) (lf 13624270987)) (lf 8633913991695816810658) (lf 1712209) (lf 139104597410012)) (node (node (lf 86321931657363) (lf 14630559834) (lf 86321931657363) (lf 86321931657363)) (lf 132504104607889) (lf 53332287348809) (lf 3326257)) (node (lf 85232590957988797898440714) (lf 94300641405253634983526424) (lf 1859683) (lf 3359083)) (node (lf 434221) (lf 1679561) (lf 9298240007367613317292) (lf 133051108442136)))) (node (node (node (node (lf 1006706695) (lf 138548935098396) (lf 1006706695) (lf 1006706695)) (lf 12282306727) (lf 14027399367) (lf 13651113095330339110962)) (node (node (lf 385039) (lf 128655343566906) (lf 385039) (lf 385039)) (lf 1062946280693907596) (lf 63228026200147) (lf 3244301)) (node (node (lf 118209782161559) (lf 983141) (lf 118209782161559) (lf 118209782161559)) (lf 3825639475) (lf 1558295504352788506) (lf 3522881)) (node (lf 990879889489084564) (lf 12550815914) (lf 15570878630) (lf 3277175))) (node (node (node (lf 13356032135) (lf 1876131) (lf 13356032135) (lf 13356032135)) (lf 11879653543) (lf 58829979607051) (lf 139104664576181)) (node (node (lf 114909770817673) (lf 138551351017536) (lf 114909770817673) (lf 114909770817673)) (lf 96218677297294) (lf 5973385237) (lf 3391773)) (node (lf 84122774184073) (lf 3825655859) (lf 68725987057749) (lf 3539279)) (node (lf 6509830169) (lf 68723839311901) (lf 1630361895557480490) (lf 95667175669776))) (node (node (node (lf 1006739467) (lf 117659421818926) (lf 1006739467) (lf 1006739467)) (lf 90068884532266470469812234) (lf 14832738507) (lf 8121032793)) (node (node (lf 10403094675) (lf 16912449603) (lf 10403094675) (lf 10403094675)) (lf 106114751783081) (lf 5973401671) (lf 3211559)) (node (lf 1946378259) (lf 35737953558581) (lf 1135028616763637916) (lf 3440993)) (node (lf 319523) (lf 680003) (lf 132507057873101) (lf 10939990040))) (node (node (node (lf 7453250302387237781643) (lf 12214599734) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1417261) (lf 7583965257) (lf 3162371)) (node (node (lf 954862087519248530) (lf 133055537627226) (lf 954862087519248530) (lf 954862087519248530)) (lf 32439284441139) (lf 66526963769429) (lf 3359031)) (node (lf 120409073885339) (lf 106115288719513) (lf 8929278099347788546210) (lf 3539307)) (node (lf 1482915) (lf 1876173) (lf 13577312604388730732592) (lf 10940022812))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24ee3e682cb10c5 0x216249ec5870bb1 0x1f1249fc2cb05a6 0x24fe49f87bf0592) (w 0x100a4a0c48108dd 0x1edc3624943884e 0x1c524a3c715128b 0x141c3fa49498f6e)) (q (w 0x6a24a5c9311216 0x1a5438f494d82e2 0x1c724a7c3cf0e3f 0x254636683cf0d26) (w 0x1e8a4a9c15d0741 0x15f42cd47a38f4a 0x255e286840292ab 0x15d24acc7b70dd5))) (q (q (w 0x25143ad495b838a 0x1c124afc1ad12bb 0x9041ab47058f6e 0x2524375496186b6) (w 0x25961ae835692c7 0x1e224b3c2430b65 0x1d6c2ba49698f6e 0x1b3e34a86ce92d7)) (q (w 0x1764393879d0f01 0x1d9435345d987de 0x25b612983a28d4f 0x25be0d582a902ba) (w 0x1bae34b86c50dd6 0x25c608d822306b1 0x1e224b9c6210b8d 0xb241e7497592b2)))) (q (q (q (w 0x23f429c881892ef 0x1bbc3c786ca92f3 0xf2c1d6880e92f7 0x25fe107835a92fb) (w 0x26061f283e90b8d 0x7144c1c1710355 0x21bc326885e930b 0x193432a888a930f)) (q (w 0x23c4327887a9313 0x964154498b9312 0x7140e087cc931b 0x15d43338602931f) (w 0x1c543ad8789079e 0x7ac18a801a8ccf 0x192c2be88fe9323 0x1b443d386f89327))) (q (q (w 0xf2237cc1f90606 0xcdc3244995875e 0x18dc1d8866e932f 0x23f416e860c9333) (w 0x6aa4cdc5cf0ba2 0x1bbc34886cb12a6 0x6fc08381ac933b 0x26861978316933f)) (q (w 0x1c524d1c2970cf1 0xf2c1cb89a58e0a 0x182a4d3c1c5075e 0x8942ce49a98bba) (w 0xf344a381ac9357 0x26be1c1820c935b 0x26c63d687af0eb9 0x26ce46188350035))))) (q (q (q (q (w 0x1d8a4dac6970f55 0x26e638e89b78eca 0x26f61e689bb8ae6 0xf6239dc78f0e75) (w 0x1d9439e49bf85e6 0x1c024e0c6f10e7b 0x26d4362468f8d1e 0x26d64ae85728e03)) (q (w 0x1ebc38b41a7834e 0x1edc3a649c38f5a 0x1c2a4e3c75b138b 0x1ebc38349c98d26) (w 0x1d4a4e6c6c71397 0x20e400d49c99392 0x27143d54839918e 0x214c470801a939f))) (q (q (w 0x22ac417801a91c3 0x20f4465801a905f 0x224c415801a907b 0x1ab43c386d69057) (w 0x1cb2079c0f303f2 0x1ab636d83ef0d1a 0x274633e829b07ad 0x255a4d7c385135d)) (q (w 0x89415c49578a16 0x27564dc83cc93a7 0xaac377c6910ddd 0x164433c49d78e36) (w 0x440c349d98b1e 0x20fc00d41878312 0x1c543db86fe8313 0x20fe17e83988dff)))) (q (q (q (w 0x276e2c785910ced 0x2776479864d1271 0x1e4a362c9690d89 0x6a4efc6030d2a) (w 0x1bca413c879104e 0x98c15d49e18d2a 0x279616c83d693c7 0x22b443d836711e1)) (q (w 0x27a6112835a93cf 0x1eb22a7c54f0805 0x1a4c36649eb8f5e 0x1c0c3d486d293db) (w 0x193448749ef83f2 0x1d8c2b949f191ca 0x1a4c37849f38d26 0x832366c6cd0556))) (q (q (w 0xfba41ac8e9106a 0x7ac1cf49f58e46 0x27644d749f783d2 0x214c10649f793ee) (w 0xe144fb8853924a 0x193445249258706 0x1a3436d49f9912a 0xc9c396868d83f2)) (q (w 0x1cc15f46db87de 0x3ac1a6801b13f7 0x27f613083a3073e 0x27fe1e98293073d) (w 0x28062c585910c55 0x280e1d08079073d 0xae2502c9590eb5 0x192c45d4a0784de)))))) (q (q (q (q (q (w 0x22f2505c8bd1413 0x283e43a8a0d8c9e 0x21fc508c64f121d 0x1a4c3b185731427) (w 0x285632a887e8d27 0x172250bc2e707a5 0x275c1e64a198afa 0x287611282bc9437)) (q (w 0x1edc39b4a1f85ce 0x11cc511c75b1443 0x1ebc3a74a258ae6 0x28a62be862e944f) (w 0x11cc515c73b0d95 0x28be2f38610945b 0x28c610d85af0b3d 0x6b2519c2ed07ad))) (q (q (w 0x19344744a35945a 0x8942cf4a379242 0x28ee11282be9473 0x28f61d783ad103d) (w 0x28fe40d83ad1145 0x290640b83bf1259 0x290e1f183e90b41 0xdda522c9510359)) (q (w 0x291e48f89ef93de 0x27ee13689fb0745 0x2926411885d0035 0x37c26a819b01fd) (w 0x292e19880fe8337 0x2936408816511e9 0x293e2c585910c51 0x2946155897b0359)))) (q (q (q (w 0xaf2529c2430c25 0xe7a52ac21705be 0xc3c1ab4a57860a 0x10b43094a59822e) (w 0x1a443c64427884e 0x217c27c886e94b7 0x244429e88f494bb 0x1edc3bb4a5f9022)) (q (w 0xed412c839a94c3 0xe34101838894c7 0x804103838a8713 0x299616383ce871b) (w 0x299e1008207070d 0x17d2534c9c30795 0xcbc1d04a6b8b1e 0x29be38a83ca94db))) (q (q (w 0x29c61e589a50731 0x1b44539c7a70cfd 0x1e5253ac1f9000e 0xb0430847958f5e) (w 0x29e626880fe94ef 0x258e15489630799 0x1a53dc2c7075e 0x16ea33fc6810cfe)) (q (w 0x1e2a340c6970eee 0xa4c13d477793d6 0x29f63d786ec8f17 0xd9c3fc47078e0e) (w 0x26941cd4a7f86ca 0x229412c886e934b 0x21541b388589503 0x1a5634a870c9507))))) (q (q (q (q (w 0x1eaa386c3b50ce1 0x151c3364a858e0a 0x1e403d85cc950f 0x184421484969513) (w 0x1dc2e64a8b8c1a 0xd9c1e74a8d80ea 0x1cde4b48736951f 0x156a348c6910e35)) (q (w 0x1a443c6496989a6 0x2a462ee86768d23 0x191a2a7c54b0a9d 0x1e3c3bd4a93899e) (w 0xaea54bc709152b 0x9642de4a99847e 0x2a5e54b839a9537 0xf4a54ec7af0ef1))) (q (q (w 0xb8415e4a9f86fa 0x2a8e2e7867c9543 0xaa2552c5ad0c15 0x29f43bc497592ea) (w 0x29f62e7860a8ef3 0x1d02553c4d30cf9 0x1cd23a0c7230f4e 0x184c45c47358f4e)) (q (w 0x21ac16387d49553 0x2ab615082c91557 0x19ca555c93f1555 0xdac45e4aaf8ba2) (w 0x2ac62e8860086d7 0xe3a53bc5cf14ed 0x131c2014ab38402 0x2ade13882be956b)))) (q (q (q (w 0x1bca55cc9750c01 0x1f7c00d46f393be 0x1eac33947df8fd2 0x29cc39146978d2e) (w 0x29d2391c3ef000e 0x6a180c2ff0602 0x9141c541fb83f6 0xd6a3f4c3d707aa)) (q (w 0xc441d349df8622 0x1ab635681f894e7 0xe6255dc4cf0ced 0x27542b84abd8d2a) (w 0x15741fe855e93ab 0x157e24785748abb 0xe8255fc7650f21 0x134c3144ac18622))) (q (q (w 0x118c23480c49587 0x2b1617282ba88d3 0x130c22d82910d59 0x19c4339836f06e6) (w 0x1eac1e58193032a 0x15c2148c7150d7a 0xc44317445b92ba 0x2b1e3d786c68d7b)) (q (w 0x7041cc89cd0355 0x10ec3914ac9875e 0x5941484acb886a 0x167a148c1b7077e) (w 0x18a2566c429083e 0x27341cd4acf8afa 0x2b4e1df83ca95a3 0x2b5619986250c8d))))))) (q (q (q (q (q (q (w 0x1d322fac4670be9 0x183234bc5190d2e 0x288c2b64ad785e6 0x16e256cc48108e2) (w 0x109402d4adb8ba2 0x7441ea4035806a 0x1d3e563874e884b 0x2b1e0b8851d129a)) (q (w 0x2b7621c81650a39 0x184c305829b0be9 0x2b7e3c787508beb 0x16fc28c877b8ef6) (w 0x17ac2014ae18872 0xe7a571c4270c1a 0x25742ba4ae58666 0x120c574c1ab15cf))) (q (q (w 0x58c0d44aeb812e 0x2bbe29b851c95db 0x15c254cca99057d 0x2bce28d8af1938e) (w 0x17f23b1cabf0ec5 0xc443154abf85a2 0x2bde240860095eb 0x15ca55fc5a7157d)) (q (w 0xe8c18b4af98902 0x17943244afb8666 0x2bec10f8afd841a 0x1674314862f0666) (w 0x103c1fc84230962 0x16ca57dc57d0b92 0x190457fc20d0bc2 0x18ac1848afe9603)))) (q (q (q (w 0x2bfe12184031602 0x5c43c68adf0a3d 0x2b0424088570bf6 0x1e36430849d10c6) (w 0x18a4317833315f9 0xfe42d6886b0f1a 0x168c121822b15fe 0x219c411859b0b42)) (q (w 0x1e362e7857d10ba 0x2bbc0b883a310ad 0x19b43d587b70e9a 0x18c431e88710a6e) (w 0x102431488630806 0x21843c68afb09d6 0x111c222807b0b9e 0x208c2e685c90866))) (q (q (w 0x442be885d10ce 0x9cc32083168f1b 0x15f43c686290c5e 0x11ba3dbc0111046) (w 0x6a256fc5751446 0x12042fd4afb95ce 0x2bfe2d7859c95fb 0x8342fb8b03843e)) (q (w 0x18a413586410c7a 0x219c411857d0f1a 0x11f42ba478d87fa 0x1e363c687b6960b) (w 0x17344c8829704e9 0x21743c6857d0c5e 0x193c42a47b79046 0x21bc411801b0626))))) (q (q (q (q (w 0x1edc42e85c10c5e 0xe041ac45c18f1a 0xfba3dbc21d0f1b 0x5543f0472d8e5a) (w 0x17dc1108afe960f 0xfc2ce4aff841a 0x2bfc1008b010b36 0x15f431486410c7a)) (q (w 0x219c41185c107fa 0x2bfe08f87e08b83 0x1d6c580c4770ae5 0x2c2e13989909613) (w 0x2b4a4d7c9af07b1 0x2c362b887670e3e 0x15b2587c3b50731 0x17ea588c5fb0ec6))) (q (q (w 0xccc3244b138e6e 0x15f458ac6290c5e 0x170420185e3162f 0x15ca2e0c85d10ce) (w 0x44c0d44b19938e 0x2c6e12283588227 0x1efc3f082f7135d 0x7140e181bf10b2)) (q (w 0x26be43388230362 0x167258ec2750b99 0x12042b64b1f843e 0x1c9e39383ee9643) (w 0x1eb43d7875d1641 0x17ec3bb866c8f5b 0x103a3bbc65f0cb6 0x2c862cd859d007e)))) (q (q (q (w 0x259e2cd89670b41 0x261a591c5a30bf5 0x15f44b385c109d6 0x112c58e4b2590ce) (w 0x103c11585a0963b 0xc241858b1d0012 0x15f459085af041a 0x12a425384c90c56)) (q (w 0x2c942f085df0806 0x170442e88671046 0x1d6c2b945c18afa 0x2c760b8839c9047) (w 0x1472590c03f09e1 0x1cac1f74b2582e2 0x11c451185728e57 0x120c0e18b27812e))) (q (q (w 0x1d063a083ee9653 0x70c42c82f70f7d 0x1d943a94b2b838a 0x1d364a4874c8ea7) (w 0x19da4a4c0fb09b1 0x1f4225454b8a96 0x2bfa596c5c90b8e 0x2a0e42c8a8306ea)) (q (w 0xf4a57fc15d0a35 0x19f458a4b2f849a 0x2cce2b089869663 0xff403e885d0896) (w 0x17042be85c71432 0x2a165428670966b 0x2cd4201845f1661 0x15f42e3886710ba)))))) (q (q (q (q (q (w 0x25c0d54b318b82 0x2cde2028472966b 0x2ce61ab803d06a9 0x25c516ca2d0355) (w 0x25fe080897e9677 0xc6a525c0e11495 0x79c115431b83d6 0x12c61f384b08457)) (q (w 0x15fa323c5910c8d 0xf8c207457f83da 0xc660f58318881f 0x9da13ac1e904e9) (w 0x7a413d427783d2 0x9e60f4827884f7 0x12ca225c3e50895 0x164432244b387ce))) (q (q (w 0xc5e0f583168c8b 0x19224cbc591132d 0x7a413e46498b22 0x17ce2c785f284fb) (w 0x1132224c3e50891 0x16342d9444d87ca 0x17de2c785f68b67 0x17c22f7c58f0bdd)) (q (w 0x7ac4d045f18b1e 0x2aae1e18aaa9343 0x1e2a549c5911525 0x164456a478b83d2) (w 0x16a62c285a895ab 0x1102203c3db080d 0x78412f444187ba 0x16ae2c285aa84bf)))) (q (q (q (w 0x18e231dc5890c75 0x78c18146398b12 0x176e2c385da8607 0x12922ebc5870bad) (w 0x78412e44a587be 0x8560ef821484bb 0x15e22bdc1e50af5 0x46c3db457983ca)) (q (w 0x1be60f186f88f6f 0x2b2a523c84d148d 0x7f44fe4acb87ba 0x1a26344800693fb) (w 0x1a345c68b000d 0x1a1400346838d06 0x1e34380068d0b 0x7e206dc6ab01b5))) (q (q (w 0x1b4c0fc46878da2 0x1b4636a81f88d57 0x7e2369c6d703f1 0x1c941f741f98db2) (w 0xfbe39483ee8dab 0x195a36bc79f0cad 0x1ebc35f46578f42 0x1ad63d286b48d7f)) (q (w 0x1a9206dc7a501b5 0x1d9436046a58f1e 0x1aa639086a88d83 0x1b0a35bc7210d6d) (w 0x1e9c3b446c38e42 0x1c863d3872e8db3 0x1b9236ec7a70db9 0x1ea43b546e58f4e))))) (q (q (q (q (w 0x1a0e3d486828e4b 0x1b52355c7a90d55 0x1e7434d46d58f52 0x1a163ce86848d37) (w 0x1c9a368c79d0da1 0x1e1c00347278f3a 0x1b4e3c386d2800f 0x1a821f7c78707dd)) (q (w 0x1d643a246a18eb2 0x1a263ac86888e53 0x1a8a395c7590e55 0x1c4c35746a38e26) (w 0x1b8e38986e28d5f 0x1bda374c7130dd1 0x1c4c37e46f78e26 0x1c4638987108dfb))) (q (q (w 0x6a345c7130d15 0x7fc00d41e783ce 0x7b60f6801a83ff 0x6a0f4c1e90035) (w 0x7f400d41eb83d6 0x1c4e425801a83fb 0x6a397c8470035 0x213c00d47458ffe)) (q (w 0x1d96421801a8eb3 0x83200dc7bd0035 0x4c106400d801a 0x5e00b820c8027) (w 0x15ea106c8310419 0xf842bc457b87c2 0x15e62c1857a87c3 0x6221f0c58307c1)))) (q (q (q (w 0x162c2bf4189919e 0x15fe2648ad48af7 0x8320f6c3e903d9 0x2364389420d919e) (w 0x1cbe46a872e8e27 0x1d623a2c80b0e89 0x23443b2475991ba 0x6e3e3801a8ecb)) (q (w 0x1ce23b4c1c315d5 0x272c1cc476b944e 0x1e3e0b38b0e8f0f 0x7aa3cec34f1341) (w 0x147a3cfc013001a 0x119c30847a18872 0x1e9e21c8ac68f4b 0x16f23d4c07904f1))) (q (q (w 0x1a4430047af8726 0x1d3c0d547bd879a 0x1b1a3ffc0970f8f 0x131c56147878f0e) (w 0x18ac264862e9063 0x210e51581aa8993 0xa6c535484788ea 0x147a425c60b0c26)) (q (w 0x434345484f8e9e 0x1a32467c1ad0222 0x10144b34ac3877a 0x2bae1ba83ca95ab) (w 0x1802587c53d15b9 0x15dc2dc4b3d94b6 0x2d0658a8a61167f 0x12c2074c0e90961)))))))) (q (q (q (q (q (q (q (w 0x19243164b4381de 0x2d1e1148358968b 0x2d262bc868b0edd 0x29225a5c68b0e8d) (w 0x2d360098017001a 0x2b925a7c49d0c59 0x87c1c74b5184a6 0x11c25a9c9df06ae)) (q (w 0x2d5604b88439086 0x2d5e04b84851085 0x19f25acc0930355 0x1ffc28e4b5b8bce) (w 0xbf44b247ff8872 0x2d7654e85b892cb 0x2b2a5afc40d1491 0x192c4374b618946))) (q (q (w 0x2d765ae873896c7 0x1a5e2e884390d2d 0xf2a5b2c4390a31 0x1cdc2374b67928e) (w 0x17843084b698bf6 0x200426b819e96d7 0x2db60ae81650cf6 0x17da5b7c0fb033d)) (q (w 0x2c1a5b8c5cd052e 0x21641ae8a8306ea 0x2dce01c81e6960f 0x2dd62eb872b0f05) (w 0x87c02c4b77851e 0x58c59a4b7982ae 0x2df62e885fa96f7 0x187430b8a850f1d)))) (q (q (q (w 0x5740d4461d8a7a 0x2a160b88b348f1f 0x2dfe1e786910c05 0x2e060b2853d0a35) (w 0x19ea5c1c37f0849 0x219c201863d0a62 0xa45a54b8590ba 0x11c412d80d7094a)) (q (w 0x11bc42b85190a3a 0x15dc18884390b7e 0x2cc4314862d10d2 0x261c3268855094e) (w 0x28844e28a610c9e 0x18f45c2856d0eb6 0x219c42e8403096a 0x21b4437882110b6))) (q (q (w 0xf5212dc86b0902 0x21643f0885786fe 0x16e25a5c1c5037e 0x259c53085771546) (w 0x2b7c2ba84050eb6 0x21ac24088671696 0x14c432788550872 0x12925c3c86110de)) (q (w 0x1ccc3a3840707da 0xa403080d70d16 0x2e264a085190a3a 0x2b643ad8a21138a) (w 0x216c21c8b870ada 0x218443584811042 0x11145af4b8789b6 0x15f425685c712ce))))) (q (q (q (q (w 0x2e1c43485c11662 0x96c4368867130e 0x14c433e425b90c2 0x16e414285da96bf) (w 0x173c59f4b878b7e 0x2d364338b4c967f 0x19ea5c5c53116b5 0x2e2c5c6c4030c7a)) (q (w 0x2e3e433885d0a62 0x19e25c8c1c713a9 0x271456e4b938bce 0x71c241856f0eb6) (w 0xbb417788590f7e 0x184440085af169a 0x19f423185570c16 0x15be2f38b930c7e))) (q (q (w 0x11e43a0c7410949 0x14742b680d708fa 0x1df43a989b70a32 0x15dc33c85cf0b72) (w 0x12d431e84a70c52 0x10e45c7856f0806 0x216c432886710ba 0x19f22b7c4db10da)) (q (w 0x15f45cac5c708be 0x170459884a70806 0x219c42e856f10d2 0x218412d898710da) (w 0xa4203425b90e2 0x120423889410adf 0x2cae5958610972f 0x2e662b6857108ee)))) (q (q (q (w 0x21bc431864b04b5 0x15542ab840284b7 0x20045cec67d1737 0x219c42e81b9173f) (w 0x2db42aa88009743 0xce433c4b6d95ba 0x2d3442c83cf160e 0xb0417a82f705de)) (q (w 0x11dc24186110f7e 0x5945cf4b078ae6 0x2e7e28e886710ba 0x2714278849d0a31) (w 0x2da408f8789080a 0x193c32f88550bf6 0x173c2e088690872 0x2e8e24085070fc2))) (q (q (w 0x12742e384330a31 0x2e7a5d2cb310afa 0x2e9e5d288690872 0x289c3ae8ba10ae5) (w 0x21842408ba3174e 0x1d4c5b6851c9747 0x18a42bb85b90efa 0x100c21c863d094e)) (q (w 0x173c2e085e710d2 0x2c1a5b6c86710ba 0x289c38f875d1742 0x21ac5b68ba70eaa) (w 0x21bc52e88611746 0x2c1e4388b6310da 0x10e432f8b13172d 0x140c2e785c110d2)))))) (q (q (q (q (q (w 0x21ac33e8b1389f2 0x1cc42b2853110da 0x216c43285350daa 0x25225b6c50309fe) (w 0x11ba4a4c63d094e 0x100a5d0c4710ade 0x2db44a48b8b9716 0x2c1c29885391002)) (q (w 0x141c3f08b6310da 0x219c42e825b14ba 0x21c4430886f10c6 0x1ccc06b868a84b7) (w 0x2db60338029160f 0x2e5c4a085190a3a 0x169421c85bd15b2 0x173c2e08b1110d2))) (q (q (w 0x2e8e240882110b6 0x2714510864d174e 0x192c436875b14c2 0x218c27984810ada) (w 0x2ea6438886f10d6 0x1db45cb857916b9 0x2d7636a872b0e62 0x1e444db8b4b0ae9)) (q (w 0x21545ae85a50bf6 0x170443484390c9e 0x21bc42d88650b9e 0x21b426d886b0902) (w 0x2b7e21c8ade972f 0x47c5d5c21f0f19 0x143c5cb867c975b 0x2d8c4368b8507fa)))) (q (q (q (w 0x2ea429885350a66 0x2e16279887110c6 0x19ea55dc4cd1575 0x179c201863d099a) (w 0x2e7a5cbc86710ba 0x2e7e2b6875b138a 0x1efc17a82ef1699 0x2e7c23b84830c22)) (q (w 0x139459888690872 0x100c2798b930c7e 0x21744338b971576 0x21b45cb8abb0a1e) (w 0x2e14438886316c6 0x2e32287c86104b6 0x219c42e8b8d8bce 0x2e2a5c9c87110da))) (q (q (w 0x14c45b18b931576 0x217412d8b850a1e 0x96e438886110ce 0x11c423787310add) (w 0x143e28185650daa 0x259a2b7c1cb0795 0x261c2be8abb89d6 0x21a4325886d1662)) (q (w 0x175a5c2c86f10ce 0x16b42cd45d78f02 0x146a5c9c4091717 0xf5a5cbc15d093a) (w 0x6c45a54b9f85ee 0x1e444db85731697 0x193c32f88550bf6 0x2c625d4c4810b9e))))) (q (q (q (q (w 0x144c12d8ba70362 0x2ebe5b1886d10e2 0x10e4434857d1659 0x15cc3ad89c50a32) (w 0x1024278849d1696 0x215408f8baf07ee 0x144c42e8ba90c9e 0x2d8c4368a5d09e6)) (q (w 0x120443785070fc2 0xfdc5964b4b90d6 0x21a42be8b851753 0x2d2c3bb85cf0ba2) (w 0x21b4289886f10ba 0x2d2e435848116c6 0x12925c2c57d1725 0x107c3054bb181ae))) (q (q (w 0x10a4306441f8846 0x2e142e04bb38c22 0x16643c68b4c976b 0x18a431684f10612) (w 0x17a4201863d094e 0x47c433885d0bce 0x1294394876c8f1b 0x14642dc80d70af2)) (q (w 0x1eac4e28a6115de 0xdec1ab47298cda 0x13c410f8627169a 0x16b45c984090b3e) (w 0x1ca443885e90f1a 0x173c5da88690872 0x16823c6c11f10da 0x12b4524840d0452)))) (q (q (q (w 0x171c5968b31088a 0x111642e857d170a 0xb0417b83cf10b1 0x18443df871f1663) (w 0x11dc2b584830eaa 0x21b44388baf174e 0x193c42a878d0cc6 0x141c3f08b4b0cb6)) (q (w 0x297443784f909fe 0x14625d3cb6309e6 0x1efa5d7caef1762 0x15ac24186111662) (w 0x1c7c39d8ba108ee 0x1d0c5d787550ea2 0x175436a83ef0e62 0x10e442d88650e52))) (q (q (w 0x13c431086788ad7 0x21c45d3841f1726 0x1e3422288690ad6 0x198c32d8855023e) (w 0x140c27985130c9e 0x21b452e84ff09f2 0x21bc28387e116c6 0xb041e7456b9696)) (q (w 0x25045b68ba08bab 0x16f456c85190a3a 0x168c4aa88690872 0x2e8c58884110812) (w 0x1204410885b0b9e 0x15f45d48ba48e53 0x2b623c6c51310ba 0x1e3443484391712))))))) (q (q (q (q (q (q (w 0x28844e28a610e52 0x15b44c3864d0eb6 0x21bc410885b0902 0x1ca62b58b6310da) (w 0x21c23c6c2f70c25 0x12e4201866d0bce 0x173c433885d096a 0x11165da84449663)) (q (w 0x18401480d71691 0x11c428e85190b72 0x28844e28a6108de 0x2d2621c856d0eb6) (w 0x100c3d585e71681 0x12743a084b51662 0x217428e851901ae 0x21b442d886510ce))) (q (q (w 0x18d4336485d8b9e 0x6c43b6825b0e56 0x1eac2dc85710af2 0x289c4e28a950eba) (w 0x216c432885d0ea2 0x21b4222886910de 0x26ba31ac5cf0a26 0x26dc2b8884b0bd2)) (q (w 0x16b42bb85b90efa 0x11e431a83f71726 0x173c5a4847708fa 0x19342b5882110b6) (w 0x215422288690872 0x21ac4c3886f0c9e 0x144c5b1886d0e52 0x12941f68ba08c6b)))) (q (q (q (w 0x1c34187430e62 0x1464030802901ae 0x271423784710a3a 0xfb62b6875b1442) (w 0xd74541830906ad 0xbbc17b8669169a 0x182c30885a30b5e 0x2e643af87a310de)) (q (w 0x146406b87410972 0x10e442d88650a3a 0x21b442a844510d2 0x15c43ad89c50a26) (w 0x11e424187bf1656 0x18d41f6847708fa 0x215422288690872 0x21ac32789870c9a))) (q (q (w 0x208442d856b0e52 0x2d8c436851310de 0xfb62be85c681af 0x73c5a680f902a5) (w 0x25543df85b1085e 0x145c4348b350bca 0x1b3c510850f0872 0x17ec20487930f12)) (q (w 0x14dc43885cf1626 0x13e427985391002 0x141c3f085650ace 0x219428186d50e62) (w 0x19f4299853510b6 0x14dc438853110d6 0x2a745c3456790da 0x21a421c850f0e72))))) (q (q (q (q (w 0x47c2b385f9088a 0x193c32f857910aa 0x1cac3f087810eda 0x140c27c85070e4e) (w 0x21bc42d886514ba 0x14d45b1886d0a26 0x111606b85330a6e 0x2e3a287c4a70c51)) (q (w 0x10e42dc85771726 0x21c42e78bb510d2 0x87c2cf45678a6e 0x143e31e850e8ad7) (w 0x14340e7805702b1 0x216454183750fc2 0xbdc42c83cf06ba 0x2e3c2d686130582))) (q (q (w 0x11dc24185690f7e 0x14dc43885391002 0x261c2b3877f0e3e 0x21bc5b1886d01ae) (w 0x15a44d785748ad3 0x17a42b3877d136e 0x35c29b8871088a 0x19f45b1886d130e)) (q (w 0x35c29b88710a62 0x25543c48b228acf 0x2d745d088691442 0x1b54398848110da) (w 0x18aa2b4c85b10ca 0x1ca618486358c7e 0x25542f285b1169a 0x15a421c88690afa)))) (q (q (q (w 0x173c43684110812 0x15d40d8825a8ad3 0x16942fd8791136e 0x1704434843916ba) (w 0x216c43285cf0ad2 0x14d45b1886d0a26 0x35c29b88710a66 0x21543268987088a)) (q (w 0x21ac240886f0c9e 0x2d7c438425b8ace 0x35e06b825b0a6e 0x11bc03280250d15) (w 0xdcc0fc406588e6 0x1c9c3ab854884b7 0x177c22185c6888b 0x152617b83d88887))) (q (q (w 0x35e06b8b3310c1 0x1dd22b3cb930805 0x26c42b845698d1a 0x26e42b845c18ce2) (w 0x108c2ce47278796 0xeb45c844238b42 0x17744b98a908eaf 0xfb422f8b2c8edb)) (q (w 0x26d40d447758afa 0x1e46185862a8f03 0x9cc3dfc17b0745 0xa4629e82908fc3) (w 0x17342e382690bed 0x208613483a29003 0x216e1fb85ad1095 0x21763638a271701)))))) (q (q (q (q (q (w 0x26a206bc0d710c5 0xc441aa48658b5a 0x21a61ae83ca90cf 0x15362a8854d0805) (w 0x1cde23887370c01 0x1842435c9b10ce5 0xfc115487185ee 0xc6a4b9c59d0b36)) (q (w 0x261e1ad8359065e 0x250e26684631285 0x6b24d7c5e50cf9 0xf2a097c0b1025e) (w 0xebc1e649b1875e 0xe8c075831894bb 0x168c2cd4319873e 0x2a46187835a9507))) (q (q (w 0xc141d04b138242 0x2cae02a81589647 0x19f2596ca6115b5 0x127c5b04b318bda) (w 0x2cce4e3851c893f 0x19c25a0c4770c21 0x9a41cf4a6994d2 0x12bc3174b498622)) (q (w 0x10842168954895f 0x12042e88b109697 0x2d763b185729623 0x6a24a9c31112a5) (w 0x46c5a34b61820e 0x2d8e4db877c968f 0x2df25b6c9b70ae9 0x11dc53e4b7d8902)))) (q (q (q (w 0x2e1e2f4867894fb 0x2d0e3148b430c55 0x19e25c4c29704e9 0xbbc3084b8f8bca) (w 0x1d8c3004b918bc2 0x2e8e0b881ae9733 0x156a5d2c1010359 0xb443464ba787f2)) (q (w 0x5740d54ba9859e 0x2ec618f86f8975f 0x18e25dac1d307a9 0x25323ccc72b0f32) (w 0x12f43cc4bb78d9e 0xcb6339866d065a 0x18424a7c94f0ecd 0x16bc56b4bb985da))) (q (q (w 0x2eee3a781ae95af 0x18b25dec1710a3a 0x1d8c2ba4bbf861a 0x13e42ba45fb8bf6) (w 0x166c21689669783 0x2f161fe85f29787 0x157c3b1c7630c05 0x26441d04bc7891e)) (q (w 0x2f2e4e4839a9793 0x2b1a5e6c2fd06a9 0x18fc33d4ac7820e 0x2f4639e877c979f) (w 0xf4a5e9c29b0cf1 0x21ac2b84bd58582 0x123c5cc855e90d7 0x1d8e3b185748abf))))) (q (q (q (q (w 0x16ca5ebc57d0c55 0x146a5ecc42d0492 0x89c15e4bdb82ce 0xdd44a7857497bb) (w 0xc9c06780f297bf 0x8d41448133097e 0xf340ca81930a36 0x1c7c36189c50796)) (q (w 0x33e1d687670eb6 0xa2422a84bf0db5 0x3ce0ca8193046a 0x2752144c5471619) (w 0x222a193c3bf0a8e 0x1d9c2b944bf86ea 0x28962028a248db7 0x2972586ca2108e5))) (q (q (w 0x17324ddc5371376 0xb9415e4be18afa 0x2f9621c851c97c7 0x2ac25f3c4830ae5) (w 0x16a43344be98d22 0xa2e14586728b53 0x2fae28383750e4d 0x1a2a5f6c4ff0d59)) (q (w 0xf2a5f7c16902da 0x19c25f8c36f0772 0x2fce1dc83cb0652 0x2fd616182c50d0d) (w 0x26961d789a514b9 0x2fde0b5816f0d11 0x1d5a5fcc4530bb5 0xdb41e547578a72)))) (q (q (q (w 0x12445174bfb8752 0xb0c16281f8945f 0x5c009882697fb 0x120c3e04bff9106) (w 0x300e1b9868c9803 0x2bca602c17f0745 0x345ff4c078a72 0x2a0e2bb8a8297ff)) (q (w 0x131626784c50c51 0x1da2604c0a30579 0xba424b4c0b82e2 0x303e17482ba981b) (w 0x15b2608c26f0745 0xaf2609c1711666 0xaea60ac5950c12 0x1e2c15f4c1785ba))) (q (q (w 0xba415e478b857a 0x306e0d883d69833 0x15c260ec21b0b39 0x10e42df4c1f8a62) (w 0x15c44e385189843 0x3096185839e9847 0x17342e484610895 0x288e5118470984f)) (q (w 0xf625ffc88317fd 0xf52614c2f1070a 0xbac1eb4c2b8706 0x30be18a83a0985b) (w 0x37e0d080df0349 0x2dc2618c29b0cf9 0x19b25b8c3ed0afa 0x86c15c46658cca))))))))) (q (q (q (q (q (q (q (q (w 0xe8c075839e9867 0x30de0b38a62986b 0x30e61c1838517fd 0xaaa61dc1650355) (w 0x173c3004c3d841e 0x2a5e54b85be987f 0x25d2379c6f30555 0x125a4bacab104b2)) (q (w 0x39c0f54c4188ba 0x18a419983169887 0xa0c53a4c458c5e 0xb4c5f48a5c988f) (w 0x3126112835897d3 0x312e0f481e7057d 0x8aa626c2970c19 0x313e2cd85a10486))) (q (q (w 0x1c1c1cb4c518812 0x17345c485c698a7 0x31563bc85bc9713 0x19ec33c84670ab5) (w 0x316616587c298af 0xf4a62dc3330cf1 0x314c1564c5d85da 0xe401d85a098a7)) (q (w 0x318630888a098bf 0x2f32631c2c714b9 0x172c47d4bcd841e 0x1a0c36f821498cb) (w 0x172423085cc98cf 0x31a6242860288c3 0x1f322fdc4810bf5 0x288c2ba4c6b890a)))) (q (q (q (w 0x1f12636c4811447 0x2062637c8b10386 0x15c2638c8a102c6 0x41c5224c738a8e) (w 0x31de2f085c898eb 0x1b9a63cc48108e1 0x22ea373c25d0d12 0x1c4a63dc7d705ca)) (q (w 0x31f648e8013001a 0x31fe16f82d90019 0x320616f82d918f9 0x320e16f82d90f3d) (w 0x2274009800d1055 0x7a40f382b8990b 0x321e1068013001a 0xaec15c807316e5))) (q (q (w 0x322600b8c8496e7 0x321a645cc3516e5 0x322c1d14c87802e 0x191a646c2611917) (w 0x20ba647c67909a6 0x22d40068013002e 0x88c08d835a9923 0x18ac26489969927)) (q (w 0x184c2328a6a932f 0xd341c34c958c1a 0x103a64bc241065e 0x15f42ce4c998846) (w 0x91412082b89937 0x179464789ae993b 0x327e20285a0991f 0x191a258c4c70961))))) (q (q (q (q (w 0x9943c54aa7954e 0x17942e44ca1857e 0xe7a652c2651947 0x90415b4ca7865e) (w 0x2a9c32242b7848a 0x14dc29c881e8c8b 0x2d765ae8602954f 0x125a654c4810ae9)) (q (w 0x141c3ee4cab87fa 0x141c3f64cad903a 0x14e44024caf9202 0x28842384cb19132) (w 0x32d62ee860c9967 0x32de346876f0af1 0x11c2237c43908dd 0x88c1ad4cb98872))) (q (q (w 0x32f624185749977 0x2a9c40785471205 0x56453c8150997f 0x330623385f294f3) (w 0x2d3a661c26f184d 0x32fc52f4b4f8c62 0x30bc076862c94bf 0x19e4660867a997f)) (q (w 0x12c629384b09983 0x72628381c90abd 0x3022293cc5f17b9 0x181424a42198432) (w 0xaf2232c4650852 0x310c302c037007a 0x118c2a7855a97bb 0x268c662c4d31736)))) (q (q (q (w 0x31da4d1c2970cfa 0x840254cc784ca 0xfe4655404b883a 0x12641fb849a9957) (w 0x126e4d182b88933 0xccc57280790741 0xa5c14d82b89993 0x33361608c1a9997)) (q (w 0x333e15e807504f5 0x9141208201193a 0x334e2ee867c99a3 0x19f266ac4630ab5) (w 0xaea662c679198a 0x124c2014cd78126 0x336e21685b299b3 0x7d41814cdd849a))) (q (q (w 0x1a2437086fb042a 0xe5c1cd802701aa 0x256438282a70552 0x1b8612c83c90e2a) (w 0x1c1415480610735 0xf24370871512b2 0x9642dd406184b2 0x1bee4cb83568dc3)) (q (w 0x177e2ef85ad0805 0x192266fc9e10ea9 0x62a670c62b0992 0x13f43f74ce380f6) (w 0x13ec48744fd89f2 0x1faa27ec4fd0ff2 0xf62672c8e50a0e 0x33a616f8ce786fa)))))) (q (q (q (q (q (w 0x339627e8ce511e1 0xf4a675c4391259 0x1d415c4ced85b2 0xd54073831a99df) (w 0x4740ac431b86b2 0x33bc15e4cf180a2 0x29ee0e68a7a99df 0x33ce12482430579)) (q (w 0x321a5b0c1b316c1 0x310a67ac58b0436 0x33de1d083a304da 0x2ffa67ccaa30c01) (w 0x56a67dc2f305da 0x27c0d64cfd81f2 0x340604f81aa99ff 0x18c419d4d038d9e))) (q (q (w 0xe6433880f105fa 0x1afc4e589eb0326 0x12045744d05876a 0x342632184029a0f) (w 0x26f61d681c71379 0x30e22bdc3e90af5 0x263c6374c3986fe 0x12e119804a931f)) (q (w 0x1e7a119c63d0a95 0x48c65d454b802e 0x252628589488f3f 0x177a637c207191d) (w 0x293c58a45df8b1e 0x1d061ef8740962b 0x1b9a3ccc5890f31 0x71c19346e783c2)))) (q (q (q (w 0x2b8e1048ae2864f 0x29e05380090151 0x171c2e4807d0895 0x152e106854a8153) (w 0x32fa4a4c5551291 0xed430e4c8f862a 0x2fae0e58bea8c3b 0x17ca067c167019d)) (q (w 0xe341e94cbb852e 0x322644e8c88997f 0x1a1a685c223130d 0x1a1e33f83bb06e2) (w 0x221a686c3bf14d1 0x26dc2b84d0f8bba 0x344e1bc83d29a23 0x1eea68ac4830fb5))) (q (q (w 0xa5c13d4d178906 0x2a268cc2b919de 0x34761ff8d1b8b1e 0xde45a64d1f8b16) (w 0x163c3064b4d86fa 0xdc1ac4d218b1a 0x34962e885ba9a47 0x2b7a693c20d03cd)) (q (w 0x1e45b94adf8902 0x167421185b29a53 0x171c03e82749a57 0xa4c13a4d2d8b92) (w 0x34be50c83ed00fa 0xc6a2b4c5690b55 0x8941aa4d31847e 0x17da69ac3091a67))))) (q (q (q (q (w 0x312a69bc5c908c2 0x31fc0098d39802e 0x31fe16c82df041a 0x3400980170eb1) (w 0x168269ec9211a77 0x19444724c999932 0x3940c24d3f921a 0x350e217805a9a83)) (q (w 0xe82047c46b011d 0x1ea41d04d4581ca 0x35261038a571a8f 0xd5a54fc2f3153d) (w 0xc444cb4d4b823e 0x1dee3bd85be9a9b 0x19f26a7c4391965 0x19145c34d518bd2))) (q (q (w 0xa5c1cf4d538bd2 0xb940528c7e9aab 0x4c00b81ec9aaf 0x152a6acc58b001a) (w 0x5c0f34d5b860a 0x207429e89009abb 0x295c15783d28a7b 0x1c3e369870e94af)) (q (w 0x6126afc2df07a5 0x358661a83a300f6 0xfa41f283f31001 0x12ae25586289003) (w 0x358e0b0815f0d15 0x64a6b2c1050d15 0x356c6a44d678d86 0xbac1788d5a9ad3)))) (q (q (q (w 0x35b6188839e9ad7 0xc44433803d06ad 0x8746ad83569adf 0x191433c4d71807a) (w 0x9a46b68c6e9ae7 0xcdc65d867898df 0x9342d9838b07ee 0x35cc5e286469977)) (q (w 0x10342cf4bc59982 0x35de4db8ca89aeb 0xafa691c0391a45 0xa6c6b94d798446) (w 0xa6c2e44d7b978a 0x9246954d7d9a6e 0x360609083569aff 0xd5c1ac821f1ab5))) (q (q (w 0x36163c48ab09b07 0x19c26c3c21f1931 0x35625a7c51b169e 0x103a6c4cca7193a) (w 0x275c1e44d8b8ac2 0x4c00b87de8793 0x1f7e3f8800d0fe2 0x1ab2271c4e30359)) (q (w 0xa3411d841d09ea 0xf3c4ad857308b2 0x1d6c05780b1079a 0x1b2c4a286a50e2a) (w 0x4c00687648477 0xd62146c915002e 0x7a220ec381042e 0x3382356c017001a))))))) (q (q (q (q (q (q (w 0x275e1be87f19ab2 0x75a6c6c30706a9 0x203a6c7c3590236 0x6ac4c18d9182c6) (w 0x96462a898c9b27 0x16e43bc82aa98ab 0x365621c88f48ef3 0x20aa6c8c1711b21)) (q (w 0x118c24b4d9799de 0x20f429c88389b33 0x4c00b800d0e8a 0x5c006883c9b37) (w 0x194c4454d9d8026 0x22226d0c9351b3f 0x36866d0864b0c9e 0x24346d1c64b121d))) (q (q (w 0x23fc32589009b4b 0x36a60b288049b4f 0x36ae3f281091129 0x1f326d6ccb91109) (w 0x260a6d7c1bb037e 0x6a6d8c2a912f6 0x241c6ce4db38026 0x281650282a89b3b)) (q (w 0x31f26dac64b1219 0x27042384c7d802e 0x2546d849c18552 0x36e668886f09b6f) (w 0x36da40dc64b1035 0x24a43eb82590386 0x2be404f895e9b77 0x36fe04f84749b7b)))) (q (q (q (w 0xaac1538063188d 0x18d6185863480c7 0xa9a651c2691945 0xb241e64dc184a6) (w 0x11ae23585f69b87 0x371608c811d03d1 0xf46648d4503cd 0xccc19b835506ae)) (q (w 0x18fc3208b169b8f 0x2424487864b121a 0x13b404f82ad04b2 0x83c431890713e2) (w 0xcdc199835706aa 0x1bc44658dc71132 0x372e04f8a509b93 0x158447a809f1745))) (q (q (w 0x22646e489ed13e2 0x232c1ab81011b8e 0x284c43183370666 0xb1c04a8a4490c7) (w 0x18e437e879a9747 0x22e2181c3230606 0xc5a191caad127e 0xb941eb46398022)) (q (w 0xe7c1a682b88dfb 0xf9c1fa8b148f37 0xc44316493f87d2 0x2ace1038ab2955b) (w 0x14726e4c5dd10e1 0x8946654bcb9796 0xea41b780609b9b 0x2f7a6e7c64b0c9e))))) (q (q (q (q (w 0x1fac47288f119ca 0x36de12c8db697bf 0x15ba6e8c53f0e55 0xee45614dd386ea) (w 0xb6c17088349587 0x375e2408ab09bab 0xca629f83290f31 0x37662a1853f0e59)) (q (w 0x17326edc4bd0f31 0x140c5824ddd888e 0x37462a18dd0960b 0x32da6efc6150635) (w 0x35fa319c6330c6e 0x85265bc9ab044a 0x9e15382a9004e 0x35fe38d8a5b1bad))) (q (q (w 0x300a49ec2851279 0xf344bb83ab0752 0x33cc6954de18592 0x19942b64de38b3a) (w 0x379627f872a8ccb 0xf326f3c26d073d 0x108c2014d7f9afe 0x37ae129839c9bd3)) (q (w 0x1b8c3c1893d004d 0x13fc22b872d0e56 0x15d42b985a70b4a 0x296c4db86030c02) (w 0x23ba2d2c71b0e3a 0x1b8e478864b0afa 0x26dc301865f0ae9 0x1e0e38d871d14b6)))) (q (q (q (w 0x103a22bc4570bb1 0x176621185a118be 0x24f63458733080d 0x20324ccc9990d19) (w 0x198c6884ded8a8e 0x1ece3388a690f66 0x26dc3378b0516e9 0x37be38b871d13d6)) (q (w 0x1ecc32e865b0e4d 0x1c9e0b6867e8cbb 0x20322ebc6d10bad 0x29dc1e647b382c6) (w 0xb7441a4a778ce6 0x15c2014df185c6 0x94c16082ba9be7 0x2b161298ac49beb))) (q (q (w 0x2d3e4f58a27169d 0x10926fbc0930579 0x7441eb4df98706 0x37f66678c329bf7) (w 0x6ba6ffc0430159 0x19fa700c39b139a 0x10643914e03821e 0x17c26180cb004a)) (q (w 0x15c42b9867108aa 0x6540c981ab0352 0x1b044f689b70f56 0x151c1cc870b0e0a) (w 0x1e02012c3b502c6 0x285a065c1710a6e 0x2ecc5cd44c3865e 0x2d7a360c5e90cfa)))))) (q (q (q (q (q (w 0x26dc30085730b9e 0x2d7e38d871d14b6 0x10ae217842b0c25 0x2b72702c4ff0e59) (w 0x382659a8e078e9e 0x2f6a705cbb30a9d 0x17a441a4bdb8a72 0x2af655e87669c1b)) (q (w 0x26ca4e4c9c91649 0x32d46684e0f80ee 0x2c043084cb5849a 0x383665a8e0c9603) (w 0x15cc3b386cf1669 0x384e24880a89c23 0x184421384670805 0x385e2bc86e09c2b))) (q (q (w 0x1c9a70cc3410359 0x42c701472782d2 0xd2437782ac9c07 0x38061cd8e010e12) (w 0x95c10982110601 0x14dc338421184aa 0xc062f384028427 0x2a92688cd110ef9)) (q (w 0x3bc18b4e1b959a 0x387e2ee86109c3b 0x37a62be863d1bd1 0xf2270ac4cd1c29) (w 0xaa2710c2c7012a 0x5c45a74e2392f6 0x94c4d24e258a6e 0x149c51d87270582)))) (q (q (q (w 0x230464c8c5f003a 0x262c11288951066 0x6b404e8bee9c4f 0x383c2974e298352) (w 0x2fbc51d801d0a62 0x269c1cc825302ba 0xd6c17e83130c4e 0x27d47138e290202)) (q (w 0x14fc4718b051bb2 0x197411285370a86 0x1c744a28705136e 0x23040e283cb0e2a) (w 0xebc472883311ce 0x383e4c588f1112a 0xab423a82590881 0x2fbc39a802b005a))) (q (q (w 0x6b46ec89f502da 0x14fc04f8b050356 0x26dc32e85370a86 0x1c744a289591442) (w 0x23040e283cb0e2a 0xebc472883311ce 0x383c42f88f1112a 0x10e45e5444191e6)) (q (w 0x383e32588ee8e6b 0x3262220c8f10882 0x1dc51d4e278afa 0x5f4313852f00fa) (w 0x34cc08d8c431932 0x238c40682251892 0x197429885370a8e 0xd7444a83af1186))))) (q (q (q (q (w 0x262c47883750fd6 0x2ff20bec8e5038a 0x29745828e299ba2 0x2862715c7150eb6) (w 0xb2447588ed0bc2 0xaac41a825304b2 0xc24107821f072e 0x4041ab835905fa)) (q (w 0x25144ac8705035a 0x217c32e809f1c56 0x239c46081c502fa 0x23cc1d788e51066) (w 0x11041b7835d112a 0x23c20bec98b11e2 0x383a220c8ef0c96 0x38920bec8f102fa))) (q (q (w 0x1c1441fc171107e 0x2c92712c7150e2e 0xfbc36b4e2d8872 0x1b543a485088daf) (w 0xa4c14d85ca8e93 0xebc1648d7e9c5f 0x33662488cd89aff 0x25640d6897f0559)) (q (w 0x269c38a82fd128a 0x25fe0e283af0796 0x4044ac8c3d06b1 0x30f61e689ad0e2a) (w 0xe5a580c5cf1601 0x2c043394e3184b2 0x1c5c38e89eb136e 0xe5c06a8bb09603)))) (q (q (q (w 0x11e46ed40d58736 0x15c45f9867108fa 0x4044a64bb18ae6 0xd546778bdc9bb7) (w 0x38ce1128bdd9892 0x19e20bec17d1159 0xb8c65a4e358c7e 0x38de13289d2996b)) (q (w 0xcdc33c4e3985ba 0x177471c88351c77 0x19ec29085629c7b 0x38fe19b832f0c5a) (w 0x18445d982250935 0x148426380e88937 0xc2431f862d06ae 0x96e12d83ce81d3))) (q (q (w 0x230c69a8df11c65 0x6ac01687268a43 0x14847074e41835a 0xdec2418bde8a43) (w 0xb041748df10f92 0x34625efc98b11ca 0x126a6f8ce35044a 0x23a46f888351c1a)) (q (w 0x262c65a8e3d1186 0x126e4788bdf1c1e 0x126c47885211315 0x126e476817d115a) (w 0xb041e784810f05 0x2f7e472835d0a43 0x37c61bd83811069 0x38364788e3f1c1d)))))))) (q (q (q (q (q (q (q (w 0x20d412686e31355 0x89415c82651c1a 0x2f7e4c588f117be 0xd74478852111c9) (w 0x324c08b89b28a43 0x2acc33c862306b6 0x3464695827b0af6 0x33441128cef0572)) (q (w 0x22b45ef85211316 0x217c24d85f902fa 0x38cc3718cb68a43 0x17e44c5885f1186) (w 0x19843318bc68dc7 0x1f242478783079e 0x32dc2bd8d351baa 0x17e44618e330582))) (q (q (w 0x1484371898b11e2 0x217c24d88e5115a 0xf3c2408b5e8937 0x1b8e6a988348a43) (w 0x177471d82451a5e 0x387c5d98cc48f07 0x23a42ee878310bf 0x307a3c1c2a11186)) (q (w 0xcdc1bd867b19ca 0x2c7e1268b1e978f 0x17941078dc11431 0x15f458f88351a56) (w 0x26dc5e38e0f1316 0x25dc38a871d12b2 0xd743c188ed0592 0x1e0e47888e51316)))) (q (q (q (w 0x2a925e3c57d0e51 0x2f1c7074bdf8926 0x217a65bc17d1316 0x177446188e91a5e) (w 0x262c3c18d309a5f 0x34bc37182a11a5e 0x177465b885f0542 0x126c47888c311d2)) (q (w 0x1692371c8ad02fa 0x230438a89590902 0x16d44c5833d11ce 0x1e0e2f18de88b4b) (w 0x20345cd867d0cf6 0x108c2d283cd075a 0x230c4748835043e 0x15f4164866b112a))) (q (q (w 0x38122d2c98b178e 0x15c46f084870916 0x14c44db87150cce 0xa9c33e86f112b2) (w 0x34ac50c820f04a6 0x15f42d282010bca 0x225441988e71182 0x383c47682c911e2)) (q (w 0x5f445688e50dc6 0x15c2243c8f10936 0x26dc1e7848b8cc6 0x1b843bf877d0e3e) (w 0x19e433d85cf0a62 0x225431f87290aee 0x29f437045a59316 0x198c53089b70aea))))) (q (q (q (q (w 0xf3403087150e3a 0x16fc22885da8dc7 0x9c3768a9d0dc2 0x1a3435587850dbe) (w 0x16742bb86e30756 0x20d411685af043e 0x239c4608dcf0b4a 0x19ac472833d1066)) (q (w 0x262c44a825911e2 0x352228c6150bf2 0x18438a83730e0a 0x270206ac259079a) (w 0x11dc3e480990872 0x1b0455288e305de 0x19f44068b9b0aa6 0x9fc2f480d5075a))) (q (q (w 0x239c460861508a2 0xcf4461883311d2 0x225412c88f11316 0x21a2228c8f11c1e) (w 0x13c3bf82510e3e 0x2b3420785770dc2 0x184c2ce859f0b9e 0x13e2d7821f0c1a)) (q (w 0x103e2d684930c25 0x19e433d85e71569 0x20d4184863f0c5a 0x225446188e9009e) (w 0x19f2027c40f1316 0xeb44068b9b171a 0x18422d2c8c311d2 0x169402785e9198a)))) (q (q (q (w 0x103c44a88c311d2 0xb0416387c91c1e 0x13e47588f108a2 0x1842e986610bf9) (w 0x1c6c3258a5b01aa 0x19f2030c2c9079a 0xf3c2e78663183e 0x2a744db87150dc2)) (q (w 0x9c37686f112b2 0x1aac3b786df0af2 0x9e30a82590d1a 0xb2401383730a41) (w 0x23b403083a90756 0x22544c5833d11e2 0x383c46088e71066 0x23c424388eb009e))) (q (q (w 0x126c0be88e5115a 0x1865ef8b9c809f 0x16fa06acb6f0805 0x7140274451953a) (w 0x260a027c8ad11ca 0x126e3678487813e 0x2c92290c0951319 0x10e454d45a58a62)) (q (w 0x176e10b831a8ba7 0x17f6107810106b1 0x1c1c1cd46e3835a 0x20d242fc259131a) (w 0x13c1bc837d185a 0x21a602783d51316 0x22fc44683670795 0x193432889349383)))))) (q (q (q (q (q (w 0x240254dc31114fb 0x25aa55ac9390a6e 0x136c2b1496b8906 0x25ae4a2896a96df) (w 0x158a5c6c53708b5 0xb1c5474bdf82fe 0x257e4af8574951f 0x6241d182611ab5)) (q (w 0xd5c1ac841d0446 0x6ac0d6815d0202 0x83c152418994b2 0x4041d1835904a6) (w 0x1b3c0d581ad02ba 0x9b41d14cb793c2 0x6264b5817f0312 0x1d9c06b82c7196d))) (q (q (w 0x120c04b85750312 0x136c32688bd0ac6 0x3c1118bdc8313 0x34be13687be92d7) (w 0x14dc698c64d1201 0x373e14983a29b83 0x193445e42f985f2 0x378669787589bab)) (q (w 0x137c239496b92d6 0x32dc39f84831bd3 0x25ac06b82c7012a 0x25c46f0496b89f2) (w 0x128457f4de194b2 0x35bc3db893505f2 0xf3c5f983768943 0xbe44a2822d0e2a)))) (q (q (q (w 0x1d6402e817b119e 0x1b5439687030942 0x24046e085730912 0x236c52c833d0252) (w 0x1d9c3aa884d123e 0x2541608cb70f6a 0x122645e8de101ae 0x11cc250c4050b3d)) (q (w 0x92411f848315ff 0x1cfc244817f05f2 0x378406b8095196e 0x22f449c896b0582) (w 0x62427c84f709ea 0x6c40ed898914b2 0xbe632687d88313 0x79c1ad41898312))) (q (q (w 0x83400b800d0026 0x2f7c1d144899ab6 0xa540d1496b84c2 0x37060ae8bdf8746) (w 0xf3c38a89450356 0x25ac06b82c7012a 0x6c426d864d1a7a 0x22ba6f0c1db06ba)) (q (w 0x5740bf81ab171a 0x25ac06b809517be 0x22fc45e8c9109f2 0x6c426d81db1bc2) (w 0x2e363268d3c92d7 0xdec1c0814712d5 0x2dba4b5c1891312 0x12240ed8bdf02fe))))) (q (q (q (q (w 0xe041bd896b0fa2 0x6240a181471312 0x25ae57c89308313 0x1a1634286b902ed) (w 0xe9c4a281010f1d 0xf346ad871506ae 0xaec10b82c105b6 0xefc13680a1057e)) (q (w 0x248449c881d0eb2 0x1ae652c89710c9a 0x1e3e0d6897b0559 0xe9c107810104a6) (w 0xe8a4bdc35506ae 0x27c4bd4bdf852e 0x35c53e831112f7 0x1ae60d881cf0d72))) (q (q (w 0x6a44808b4f0d8d 0xd5c0f381010306 0x237418888671ade 0xefc35c8a7d02ba) (w 0x193449c881d0a8e 0x375452c81cf0362 0x1c8a35cc1891312 0x444086845500be)) (q (w 0x5740d481ab032a 0x262453e83110742 0x251435f89b70ae6 0x1c5c38e84f709ea) (w 0x151c1df82890e2a 0x22f449c881d15a6 0x193446d891f109a 0x6240e786b906ba)))) (q (q (q (w 0x17e26d89f10362 0x3762086c4b30a5d 0x6262b88575091a 0x1b3c51084e308e5) (w 0x28d222ac7670eb6 0x11542ba84e109be 0x1f046008097091b 0x1c3c1e044b38caa)) (q (w 0x13d662480d689bf 0x1af43288b470e25 0x2544d644f783da 0x1c3e2be84608d73) (w 0x28d610780670559 0x243235cc2c70d71 0x12ca600c3110ca2 0x1f62259c1d50362))) (q (q (w 0x2f9e5f3857109f2 0x378640e8d171781 0x151c49c8d151781 0x1f525f3cbe71bc2) (w 0x2f826f0c4830902 0x90c2d04e0d8866 0x373e6e783d29c6b 0x295452b826d1a4d)) (q (w 0x27c0ae80d7074e 0x1b3c0d681a90126 0x27fc1aa8be70ece 0xd5c08d83570202) (w 0x7540e881b11536 0x17c259837f14b2 0x295627c89308967 0x20f250ac4b31429))))))) (q (q (q (q (q (q (w 0x29641ab811b1406 0x12cc50a8c0106fe 0x6641d0405f80be 0x285629283a08967) (w 0x262252bc4b30aba 0x17c52b8c019536 0x295e16d82ba80bf 0x8ac5214d2784c2)) (q (w 0x12fc3f14e3d801e 0xdac3f344bf94fe 0xdc40fc436b94fe 0x17561ae85d494ff) (w 0xaf271fc10919fd 0x2482721c2e1042e 0x4c3564e458c96 0x4c0c246ad841a))) (q (q (w 0x17a43084e47802e 0x392e1a182aa9c93 0x1a0c3584e4d94ca 0xbd42a546b1822a) (w 0xd745324e4f85de 0x3946163871f196e 0x394e49885dd1255 0x39563ea85dd0fa5)) (q (w 0x122272bcbf717f9 0x19e272cc38106f6 0x39641ab4dc79b8e 0x396e527891c9cb3) (w 0x397600783e3189d 0x19f26a3cd47073d 0x247463e4a15942a 0x356435685c89cbf)))) (q (q (q (w 0x281650285729cc3 0x19f41d1853104a6 0xb1c04c89629cc7 0x1f42e282789ccb) (w 0x19f42bf8bdf0a5e 0x154c0bf867b0742 0x2cf436545c5980a 0x12045af8976967b)) (q (w 0x15fc2974c058592 0xb2457b4e678cf6 0x2bdc65b879295ef 0x172a734c09f0592) (w 0x79c1aa4e6b888e 0x39be00680131cdb 0x152c1888bdf1ae5 0x276a738c9d90742))) (q (q (w 0x39ce1ff84010ab6 0x39d61c0837b1ce1 0x7ac0268d230189 0x191c1fc83f5092a) (w 0xa742f6829b1ada 0x81c14b8d511aaa 0x39de33e867b14b2 0x35c432383f503f5)) (q (w 0xd6418883050a96 0x19343ac41fb86ae 0x19ec73b81fb0236 0x276452c85250306) (w 0x9cc734872e83f7 0x35c66b985cf178a 0x1d42a784930189 0x1f473382f500de))))) (q (q (q (q (w 0x35c42ee8279002a 0x39c45ef80550f6e 0xe8418883051ae6 0x35c4ec81fb0746) (w 0x17c0d8807594b2 0x17c2e281db1baa 0x136c4f8898916de 0xa5c6b68a7c80fb)) (q (w 0x39c424485250cfa 0xe041bd81fb93b2 0x26245b7807d0286 0x9cc5e2407d80be) (w 0x12045ae4bc58746 0x35c621c8aee96bb 0x399e3ed85370f95 0x2812734c4d71495))) (q (q (w 0x281606b8de10646 0x36665d98d990c21 0x1c544ac83490555 0x20641df89329cef) (w 0x31403981849cf3 0x20640b288fc9cf7 0x2be44dc89769cfb 0x299470c82aa9cff)) (q (w 0xb1c38f89e10d9e 0xe8c3678bae9c33 0x28142b982530ece 0x193c3ec4a059bc2) (w 0x3a02741c4831d03 0x3a0c2b987671c32 0x36b41298e0c9d07 0x278451082a908e2)))) (q (q (q (w 0x192c3b3875b1112 0x222c24182c70ae6 0x27c74187c110fa 0x3a16327887c9c1b) (w 0x3a2629b8e879202 0x3a2e49c864f1119 0x283c7068e899d12 0x262a706c1b11426)) (q (w 0x38367068e8d8ac2 0x58408784790e45 0x6ac0d6857302be 0x13fc2818945136e) (w 0xa24281c7150e3a 0x203404f8ad30a8e 0x21ec47988f113ce 0x23044738833115a))) (q (q (w 0xa242818ad28e47 0x20dc462880f06ce 0x2ec2281c90111ee 0x25144f587150eb6) (w 0xefc61d86530d8e 0x193c04f88db103a 0x1972281c09f0a06 0x200c445887b877e)) (q (w 0x11e45f645038a06 0xb0c16289e7876e 0x270458285730ae2 0x251438a875b079e) (w 0x223440f83671876 0x248c42889391206 0x283c04f850311be 0x140e391856114be)))))) (q (q (q (q (q (w 0x6c470681cf1426 0x1b6a391c0d700fa 0x137a4e0c4831c32 0xaac19282830462) (w 0x278453283cd0552 0xb1c2b987670e3e 0x220441287c10906 0x383614184de97db)) (q (w 0x19ac1c88e8317d9 0x27c06b8a0f031a 0x23dc2224bed81ae 0x10e43278e52888b) (w 0x113c25d8413088a 0x11cc2ba8af707ba 0x1cfc3b3879308e2 0x173c33584831c32))) (q (q (w 0x12ee298867d1d02 0x1e4c6d68af71a1d 0x3832687c5cf0e7e 0xf34154837306de) (w 0x383638f89e114ca 0x222c24182c71a1e 0x220441287c110fa 0x14c433e866b0976)) (q (w 0x6342e28bed141e 0xe440d881db013e 0x1c5225dc72301ae 0x243c54786eb8dd6) (w 0x21fc3e68099058e 0x35c0d884bb1162 0xd044f080628977 0x36f43b3810b021e)))) (q (q (q (w 0x2cf2031c4810ae6 0x64433e81ab0b9e 0xd8c1e680630a62 0x27c6028b5f06be) (w 0x381a031c2c90902 0x249c04f81ab0a72 0x42e40c8e7d11fa 0x43e30884910ab5)) (q (w 0xe9a1a0ce071875 0x25da1b1c6ad1c8e 0x3542547c2c91c96 0x2cf62f482ef1c16) (w 0x3812375c6eb079d 0x15c46b18b5f88f2 0x26dc0d58b050ae6 0x2fb638a871d128a))) (q (q (w 0x1cb2687ce0b0cf9 0x15c22a0c5450a82 0x20722a2c57316be 0x236c48f884d00c6) (w 0x199a031cc0506ce 0x200c4458c3b128a 0x1204164806310fa 0x279c2b84063813e)) (q (w 0xb141e58b050ae6 0x1bac38a875b0586 0x6ac29c8367128a 0x23f442289171262) (w 0x206444388d31cfa 0x134c0874667813e 0x43e5c385e91aa2 0x19f433c849112d1))))) (q (q (q (q (w 0x20724f3c5dd1c3e 0xbbc0874b5f8c9e 0xaa45a88d3c821f 0x279c33c82c105ea) (w 0x1bbc56e892b1ca6 0x30ec36386cb144e 0x43c04f89010a72 0x158406b8b5f0c9e)) (q (w 0xbd431f8bfe970f 0x22142ee89e70cf2 0x1b1c4448a2715ba 0x222c29c8c3b0c96) (w 0x43c5c3887d1006 0x158404f80630cce 0x3192031ca0f01ae 0x10cc28b85cf0b6e))) (q (q (w 0x6ac63c8af715f2 0x25145108a5b136e 0x1c5438d871d04a6 0x27c16483cd12c6) (w 0x6ac1b38b668b6f 0x199e4438e7d1262 0x73c4c580631425 0x12ee0d887230976)) (q (w 0x399238dc5310ae5 0xe8c1b982531586 0x376416380990dd6 0x39443b38b050ae6) (w 0x23040d8856302fe 0x2394241883311ce 0x1f2445681db0132 0x76c2e285628e47)))) (q (q (q (w 0x23c425d872311e6 0x1972391c07d01ae 0x23c447983bf0a8e 0x1d9c582854495ef) (w 0xd741b98cb70d1a 0x27c1db83bb0dd6 0x256401582aa8a8b 0xf344d6871517da)) (q (w 0x383a2a2c09f0a8a 0x17746a38b678622 0x230c4748d0f170f 0x35c16488ed0582) (w 0x151416488ed167a 0x23a447388c10362 0x73c40688c31066 0x2c142a04bed81ae))) (q (q (w 0xdcc4a2868d0eb6 0xeec0c886eb0356 0x15020c8c09f076e 0x3440b0802b0d16) (w 0x26dc0d582ab160a 0x1c5438e894512b2 0x27c0c883cd135a 0x23c45c3867c8323)) (q (w 0x64416488ed167a 0x158c57b8bed0a62 0x23c439181cf101a 0x20cc46188e5115a) (w 0x6c446088e711d2 0xeee03e80d70976 0xc44391c57d0df5 0x394429b86da970f)))))))))) (q (q (q (w 0x24e43ec89010906 0x32dc3b3848a8db7 0x122e04f86eb06ba 0x2674129820f0559) (w 0x26761888d6d13be 0xb1c4ce864b0fad 0x35c04f811f0916 0x15d433186ea8917)) (q (w 0x120c1638e510ece 0x27c2b0848b1cce 0x27c2b086db01ae 0x5e40f346db81ae) (w 0x277c1d0822902f6 0x243c325890d0622 0x47c36d8bed9196 0x113c29987488db7))) (q (q (w 0x11c42b985750826 0x394439f876708e6 0x243c3ec89010906 0x2672209c8db123e) (w 0xfc5bc4749823e 0x191c27883f901f6 0xd64182857f1526 0x2aaa01fc11f1a96)) (q (w 0xdec37584890bd2 0x19ec01f835d0702 0x1d2424585310cfa 0x35c4ec809f023e) (w 0x7f 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(18,2535548817783202240660741470552093),(19,12706343588641087853267010393773619658384269064171423155896352),(26,109412682498185),(31,2821336941524092347763313303550962720636936224),(37,1188999232510689289),(39,117660630597718),(47,1135009921240342615),(48,76473450484243692709453969),(49,42041196560188248672775611352651407392),(50,1012735900393173226457181380626),(58,2821342386041983387476391011089803103173091360),(62,7084391993103103500375),(71,1067447680156934282),(83,11678122127),(84,1062978719844090060),(101,37782510941179011878092822),(103,58654213782778251633642296189116481565),(106,4624934144912462795742799815983257),(107,1425454),(109,127242468005662085500534803),(111,990879889489027212),(116,76473524203658295884832949),(121,212523165492200682788326650029407069528578917757329434),(133,594281949060913027016695341088),(134,599229478014840648822615654546),(135,9335137988665607946385),(137,1288077325875019802),(151,5801442612927300169786127634538510),(190,1135024766727962710),(195,119859250954395),(196,8276094665860160089353457924046865),(200,2085284389345520569269705536528630631283032093),(205,121508115734677),(211,29319845686869884164816910),(228,36574175493945280184918033),(243,873790146729820294),(244,873792345753075846),(245,873796743799586950),(246,124804368777350),(252,14905419600110310195234),(253,626463855466932861312775143511),(254,873793445264703622),(255,873797843311214726),(262,107214464712872),(264,2028404386284037923464322595741730),(265,14020088509750865256508),(266,1324087979945549830),(268,792729753027223687),(277,819750800968704134),(281,1139544312226996437),(285,26216800788927012968970154280951686093392832503822),(301,67132504457823135167041255073621753888),(302,10994520702001000833034),(303,10994736881380184383498),(314,837765199746654346),(315,1053944579064430763),(316,1053937981860438154),(317,1053944578930204810),(318,1053944579064422538),(324,37782510927659966457446429),(325,14020088496554242351149),(326,1053941280395296874),(328,68457777383735339923533166142359355421),(347,833262149740863630),(380,9664389136),(384,76473450488747293545136322),(385,36272091640008663909163026),(395,837769598330101906),(396,1089973926376145066),(397,8929061902373466046630),(401,8855301942176215605295),(403,4612122915974116933661),(404,20771621613004175872298087096181604409),(406,517249969341432039186687935647780430217282),(416,3948017612969488916494),(433,564566551271195432012400099484),(437,105563317280823),(452,105565532897432),(454,101717040799896),(477,7896071257492158685337),(484,19647258430254539801411598),(496,23757406307),(502,133606502392010),(503,14794739153262386675778),(515,1468220762355195910),(519,132504641470609),(521,296757298371497333019109382451423600640014),(526,824254950418882710),(527,132506990485703),(529,15168250022),(530,106115221397657),(531,132505715417264),(533,132504641470601),(544,16242098262),(545,1085496717980950733),(546,4421872330836653025046226767724572),(548,128657491853515),(549,119860459298954),(550,128657491845258),(552,1878059875062857770),(554,1589818502586564622),(555,2515288693821595332952751874785324),(557,1292586425544015904),(560,129207784546474),(562,15906709713),(564,8154384215269987958920),(565,1135039063398908045),(567,1504261105521393734),(579,1288079525166833696),(580,68915671624575129729958038),(582,436896997979717646),(588,16107839632),(589,1950108670390296608),(591,284756435538809090376894529542),(592,15570616391),(594,12470512451469814947858),(597,1099011914909573335),(599,1094498968963268755),(600,995413179554291858),(601,995398333932773533),(605,7084391997502022492313),(607,100065759207481),(609,1085473625216540847),(610,133605831155925),(612,133605831123122),(623,2515266397298923014271456770277404),(625,1288077326948761614),(634,101167351906350),(635,4259769061958883420986671373533271),(638,10201276503),(641,623979814954490618453776785440),(647,1139544311555875029),(656,11142315338119512449041),(659,124256626532487),(670,981870489063325789),(672,123314123386407213708361757),(674,17083341069203876315826077236392970365587184418845),(676,1085473625417711761),(677,1026919683100868776),(678,8412710713539151020189),(679,9335079443522806939842),(686,138553297944732),(687,34156139337730741036646417),(691,72846193365010746846052546),(692,297137347420929252496962289698),(693,127556637876393),(695,11806353092076122865689),(700,23757471843),(701,16242262243),(703,16443400371),(722,1558366973212573755),(724,7627077364375599745621268613234728),(725,1621361843598065704),(729,131957033337000),(731,65890626570042850389909536),(736,37783211944482009621430304),(738,1139531114798760093),(745,13355929156955450859567),(746,1441253597462929440),(747,2271899778577775211286597128749090),(748,124259176595599),(749,73146875104243433854066857),(751,8892398125847945052354),(759,1135039063399416012),(760,1135039063399415980),(761,1080994218401956012),(762,76171219020335037466517712),(763,1135039063399170220),(765,4169450606599229603872),(766,101167350997015),(770,96768768532615),(782,4612203982417885093917),(793,309521584144376938896866738210),(794,1139544311555645621),(796,837769598330101899),(797,13724936103172250435636),(802,134706416681140),(804,138554908508340),(811,1819520227806462006),(814,37783396411922745173442592),(818,7708187196958688130282974519984208),(819,4868318101745410008602717576232974),(831,14351864145614343323654),(832,1860046026913366058),(833,14499438098204019736582),(834,1825580289944514897476308764278790),(835,1115127105272613118710286232465629873531076614),(836,14942159955973048975366),(837,15089733908562725388294),(838,15089887040847405711394),(839,3449143),(840,3023169),(841,1932144301874741280),(842,3547451),(843,37783101309053563839332412),(845,3252489),(848,3318029),(849,3350797),(850,3481873),(851,3514641),(852,3547409),(853,14499591230488700059682),(854,1026919682631098536),(855,3350805),(856,1744450650320982378149293051691014),(858,3449113),(859,3547417),(860,2398346971400554856465),(862,1094498968359362743),(863,3416349),(864,76473450448196202784989341),(865,3547421),(866,3023135),(870,1292559484488826894),(871,3547423),(872,14647165183078376472610),(873,14794739135668052885538),(874,14499591248083033849922),(875,2434171432993476226266909538533430),(876,3187043),(877,41875043048334524574764750069597478944),(878,3186983),(880,13355929156955920621615),(881,10552366373101231144974),(882,3186987),(883,163425616307353245215308726278),(884,3350827),(885,56519680395941466725416974),(887,3481903),(889,34155991687194967395319822),(891,3350833),(892,282280554095039643588122443794),(893,9298253512116161364118),(894,106114617442449),(895,2629943),(896,3121439),(898,3383611),(899,2580783),(902,14020088509750529450013),(903,133606435037354),(904,3350845),(905,1089951383434608754),(909,1585388571379499040),(911,3547457),(912,3187015),(913,9298253517063963689110),(914,3219811),(915,14351864159359312551942),(916,1139544311555612853),(917,14942313105852063088706),(918,15052993570294320398402),(919,1080944184179867760),(922,32342160285461448380203034),(923,4169450593403546238990),(925,3481935),(926,3514703),(928,282280555275775397087943393298),(930,702641815480746012),(932,601703845755405626334089838606),(934,2842945),(935,2842911),(937,3514715),(939,29319808829428677921341469),(940,80273610948728),(945,34155991763778153507848224),(946,1053922586415644778),(948,53332219740177),(949,2842959),(950,76473524293741835720483018),(954,8966180598542350631106),(955,37783396483989137116569680),(956,267427390867211961919565250574),(957,1562807901146923050),(960,3579082725447983906838),(961,626471715551038917278355177638),(963,1292566082363998234),(965,8633913992245169733770),(966,1085495067505336465),(967,1734183115005916004366),(968,1099011914909311157),(970,3416435),(972,297140974714950986839901093940),(973,6899915550115562381482),(974,837771247530205330),(975,968374537145409671),(976,1558304301049856026),(977,3449209),(978,1085489020191482032),(979,3948017612971300880406),(980,1053937981860438171),(982,1715933586945441880),(983,109411771653769707727052827),(985,963856087936098331),(987,100616656593031),(990,34156139261156903793066016),(991,102815746990219),(995,190767415115790),(1007,810742502202212376),(1008,129205166907531),(1012,869294795721539736),(1016,9298253486827058331816),(1023,3948017612969488891921),(1024,1135039063264878779),(1037,133051376934940),(1040,129205167038618),(1041,1855536378965262368),(1043,819735405792378934),(1045,837749804301860922),(1047,864771402066083904),(1048,133605831188693),(1050,963869287847886934),(1052,981864992377716826),(1054,80273610948704),(1055,1032536902406527520764768780347),(1057,360328654267564046),(1059,333304857480085518),(1061,9298244509318241714380),(1063,1292583126337929242),(1065,1135006073687965820),(1067,106115154313369),(1069,1135039612953690313),(1070,1292601818639646749),(1071,32340979549718945017839630),(1073,134702322532448),(1074,1139543212648169673),(1075,1094477526137757862),(1076,963872585577275478),(1077,37782916796576830268604448),(1080,1085497266528592017),(1085,37783396411922745173213213),(1127,1012721393541574235948188811274),(1136,1134987379708313724),(1170,7121285487298574753916),(1181,783705507583754289),(1182,212947450041573385342862573574),(1183,16913424579),(1184,1504264404458881094),(1185,1026942225639678146),(1186,3383583),(1187,2629919),(1188,9335146994218279608473),(1189,131951596798041),(1190,1288079525166710806),(1191,1589806406348177440),(1192,1292568830941724704),(1193,133603213631515),(1194,133606435258566),(1195,8412692696941886718105),(1196,3383599),(1197,1585320401054597185),(1198,2892063),(1199,3579064711049474392078),(1200,100617260703894),(1201,19647258394225192691040270),(1202,100615380738099),(1203,1080989270062727366),(1204,1103503419372044444),(1205,12987588757779301236768),(1206,12550619179),(1207,91284451760714186305568782),(1208,828762948495417479),(1209,1044959370579132584),(1210,309519165923712734181814820878),(1211,11806425149669892284448),(1212,8855419025868775497821),(1213,56524071293059637711331360),(1214,792347517355601883927392223264),(1215,3711990471796926500778578989629454),(1216,15839617219),(1217,1288079525166710798),(1218,10551974509357860085774),(1219,8929061901822569136274),(1220,1491031),(1221,1753270),(1222,11142315338119512449038),(1223,12886081569),(1224,8965991420966902775942),(1225,1058470721632542810),(1226,11806479192865622130736),(1227,1135040711928258738),(1228,67964488909674795449303759492183556130),(1229,574470071142725062103885766746),(1231,1288082823433101326),(1232,837771247731761298),(1233,76472970747285193159450795),(1234,37781330205425513064038426),(1235,37782510824073876493189162),(1236,1139543212648366288),(1237,127558516924591),(1238,2398346971950310670350),(1239,139103993299117),(1240,11806479192865622130720),(1241,963850593868234838),(1242,1292586425543950368),(1243,3514721),(1244,2892097),(1245,309514329630138468605683433504),(1246,29319845686888028321480733),(1247,1085473625417785504),(1248,240188175313539363203866304526),(1249,3121473),(1250,3383643),(1251,2892123),(1252,1418684466264096827),(1253,3416379),(1254,2580767),(1255,3121499),(1256,1139531664957218976),(1257,100617126535338),(1258,29319845722916825407553568),(1259,623995229164649726271867469996),(1260,2072805),(1261,16980418780),(1262,16913186940),(1263,1094477526070509718),(1264,3547439),(1265,792729753295634571),(1266,106114617548960),(1267,76473450479734594315976849),(1268,100617260753046),(1269,3416445),(1270,3514655),(1271,2434136757675242939008448914014232),(1272,1753184),(1273,1932097572630560800),(1274,14315123807345938333762),(1275,9334921798841869369497),(1276,14362820666),(1277,102816082608267),(1278,58639802166859630468505734),(1279,869297544769192109),(1280,16309330098),(1281,12550815883),(1282,4868253730375188670266145243398158),(1283,1058448728581857446),(1284,133053792854080),(1285,16241918016),(1286,12885426231),(1287,12886392896),(1288,786487),(1289,1491040),(1290,1139540462795186354),(1291,132504104665263),(1292,133606502391978),(1293,19647258394225192422604814),(1294,100617126535310),(1295,1085473625350725774),(1296,3383631),(1297,3579064711052293046286),(1298,7342241041083160330254),(1299,3416411),(1300,133606435078322),(1301,2744607),(1302,360326455244308494),(1303,1139543210634641553),(1304,132504440135849),(1305,132504104575136),(1306,11142585547498675355659),(1307,1876182),(1308,127556637876399),(1309,100617059385486),(1310,1134992872366907451),(1311,8929061886975671803965),(1312,9298212941231439749181),(1313,1597606),(1314,2398328957551801188366),(1315,36269877760486248263516184),(1316,783706608773414958),(1317,116560246309013),(1318,119857237196827),(1319,16309330130),(1320,1771099121151471960078),(1321,1085481871218122919),(1322,1080925489730363479),(1323,788225053955334286),(1324,842274297670213779),(1325,3481969),(1326,11806479192865622065184),(1327,138553096110173),(1328,3383659),(1329,94905289007684416478355482),(1330,11806208971939372072977),(1331,105565532897453),(1332,37783211921949166198521888),(1333,1135037413930401964),(1334,102816753819802),(1335,1855518784631537696),(1336,19647258443769736931311642),(1337,1094477526070542490),(1338,2028404384168011861222355525255174),(1339,7708108003858232444792497196466208),(1340,455616342022563348727372857480),(1341,309514328670813191283866214414),(1342,1982551),(1343,1000285777286411091199117246489),(1344,837765196256469035),(1345,13288415331),(1346,1288079525166710801),(1347,14020088509751603503133),(1348,129207784136843),(1349,1085497266260017296),(1350,129207784038539),(1351,792372903211281205311991709710),(1352,842273746773524627),(1354,3481963),(1355,32342381569829139229523994),(1356,96218677321870),(1357,102816619585623),(1358,3416427),(1359,132504104657065),(1360,788222854663643278),(1361,16980344941),(1362,132506990543049),(1363,1134992874514653275),(1364,8560226104488653357120),(1365,1080959577744744497),(1366,1099011913835569335),(1367,14020088508102268911676),(1368,13577366650333239574576),(1369,105565532823704),(1370,1135026960918650973),(1371,1058442130840731787),(1372,34156139261147557071765518),(1373,8855464100354869321928),(1374,1589803657770450970),(1375,13577348635934797078569),(1376,133603213631642),(1377,123617277192009961460531234),(1378,869290945081884715),(1379,27808651491856697866321945),(1380,37781330205426611501801486),(1381,247615514018863101733507317766),(1382,14027399334),(1383,134156727967954),(1384,1292566082363932698),(1385,11806479192865420607517),(1386,1080989270062727239),(1387,132506990420137),(1388,4169401060405654667278),(1389,13356005721448725102666),(1390,1558304301117038621),(1391,34156102444244245569650720),(1392,3948044635120968810538),(1393,72846340898429289400500397),(1394,134702725243050),(1395,1292586425275514912),(1396,3579064711049474424846),(1397,11806461178467179560985),(1398,1288061931168702486),(1399,12765709902292852490266),(1400,1562802403186245664),(1401,29319845736440270149648410),(1402,1099011914909311159),(1403,76170222279081632911851549),(1404,1585329197751697440),(1405,3579064711049474424854),(1406,1657386792527921249),(1407,1504329830031294478),(1408,794830349495662835124685733920),(1409,132506319249577),(1410,1585333595798052896),(1411,98832748210268439733944326),(1412,1855597951952060448),(1413,73450914385104509913620614),(1414,227054520418318),(1415,1558314197728321565),(1416,37783101309060161311834200),(1417,968376736504135827),(1418,1135040711928479954),(1419,9298253517066983866578),(1420,1562802403186180128),(1421,824256049930616982),(1422,1414180314733232170),(1423,124257230577833),(1424,7969961829222340280455),(1425,102816619602074),(1426,1558296054712582203),(1427,3579082725450802528273),(1428,53332488568849),(1429,65288783422205408773849233),(1430,15237573616967099367498),(1431,128106058088617),(1432,139102986543277),(1433,1589821252104175642),(1434,157232310468625),(1435,183631797157902),(1436,101167352135815),(1437,360326455244308497),(1438,76473450448209947888296081),(1439,1630433372470599754),(1440,132506990280785),(1441,9003105606939157643476),(1442,9298253504421391925426),(1443,101167351931015),(1444,1094503914618151085),(1445,133606435135689),(1446,7121276478999942758446),(1447,1032515441575152628765896966170),(1448,134702725242923),(1449,601696894431942857068534497430),(1450,360328654267564049),(1451,508947441970790417),(1452,157239759601690),(1453,139104395952333),(1454,4169432588352093552672),(1455,10469433372),(1456,1288059731944095769),(1457,2974049),(1458,1558304301117038674),(1459,7896048737295333793878),(1460,4169450606598088638534),(1461,1085496716772638893),(1462,1932097572362125344),(1463,1785943),(1464,9298253519816232632522),(1465,7158129430352400441490),(1466,2271899778577775247328590166507564),(1467,2271899778577775247328590166507581),(1469,1288061931168702481),(1470,13577366650333239771233),(1471,34155991687204313848217632),(1472,1558314196654506013),(1473,106115154288793),(1474,1094507216374522057),(1475,9298253517064232165526),(1476,8670987639222433071242),(1477,132506319397062),(1478,98967590600791),(1479,139104597401773),(1480,1085496716772614289),(1481,132506319511753),(1482,1139540463869247693),(1483,1558361479949549659),(1484,1589832798117167152),(1485,9335079443521531822237),(1486,9335115476166841483421),(1487,132504104468625),(1488,12323893262000872570952),(1489,2398328957002045374481),(1490,157240296472590),(1491,995415378108162204),(1492,123616834470152191827386402),(1493,100616656593046),(1494,118209782292633),(1495,157240564908046),(1496,4237620758465098507985501671638729094288867360),(1497,132506990485680),(1498,106115221397649),(1499,1950108670390173718),(1500,1085497266528592045),(1501,190767012429838),(1502,3394610777814538043406),(1503,1099011913835520147),(1504,12987052816778589241376),(1505,1080989270062866630),(1506,626470808745768531642520125579),(1507,1139544312159592629),(1508,8965991420965225054342),(1509,27808651491857247890653210),(1510,101167351095335),(1511,139104530170037),(1512,2974031),(1513,139104596926637),(1514,12953518129),(1515,134156727967922),(1516,131957033476273),(1517,12765583798204147130397),(1518,7158165463547868733606),(1519,130304678666394),(1520,133606435012778),(1521,869290946491195534),(1522,1558304301117038618),(1523,106394769987741230205427744),(1524,309519165923712737481087778833),(1525,4464548965583463874585),(1526,842273746169544800),(1527,15089733922307694616582),(1528,11806479223652350337056),(1529,114859759342597481028821024),(1530,117269494144196338226946082),(1531,14942272563556993163270),(1532,13429788193594314203180),(1533,11806208973589042167833),(1534,122105197422654854925770786),(1535,819754099772031030),(1536,12550824023),(1537,1012671525831125987457279295522),(1539,29319808829438021958082586),(1540,792729752825897095),(1541,436899197540065297),(1542,8892272008013733568687),(1543,1085463728873414798),(1544,129205167055002),(1545,29319845736440270015774779),(1546,8892380107049778143374),(1547,1085463729074946190),(1548,1085463728604979342),(1549,12953452577),(1550,127558516859049),(1551,1585388571379564576),(1552,1630361895557619754),(1553,29319845736440270149992480),(1554,133603213615274),(1555,1058470171877130378),(1556,869287647553724561),(1557,106115020095641),(1558,106114483224721),(1559,133603213394067),(1560,139102986313901),(1561,96768768688297),(1562,12550750355),(1563,94905289007702009469853725),(1564,869296444452053046),(1565,1288079523354746894),(1566,455617245211614282398937907214),(1567,1657454962584191024),(1568,114912589840528),(1569,873796744135131270),(1570,8966135548799832473746),(1571,16616688737389691836617105506075492358),(1572,101167352111254),(1573,7158124910807975280774),(1574,1085495065357689003),(1575,1017922379652120710),(1576,8338896705749735817350),(1577,18136064235225958058344462),(1578,32644945066125572801159182),(1579,1139544860774793372),(1580,6862837375892594237487),(1581,139104060088499),(1582,132504104665261),(1583,15167774855),(1584,8707800053779794886714),(1585,96718677547955175890878481),(1587,163424407160150178755680223238),(1588,1657386792259026961),(1589,79172421288017),(1590,4169401058205691543566),(1591,1139539910891856045),(1592,1080966175620202523),(1593,12987070831177165439005),(1594,19647110851798349490888718),(1595,1085496717980573866),(1596,1504264404458881038),(1597,8929021365024385925136),(1598,8929251051358054056050),(1599,8412584591307564245134),(1600,73147133340642768407642226),(1601,564559297937638673671957897362),(1602,6862999537922155364410),(1603,8412526042313250930856),(1604,837768498281513018),(1605,873801143859667114),(1606,873801143859667117),(1607,134156727574675),(1608,864790096045736000),(1609,824256600088977543),(1610,9298244509318241452204),(1611,105565532872871),(1612,124259176595590),(1613,133606435258534),(1614,101716571013289),(1615,15167963207),(1616,6862977020473640075402),(1617,1139539913509134509),(1618,1139539913509036205),(1619,102816753819818),(1620,1585329197751664672),(1621,14295900304),(1622,702645111263797276),(1623,981868288160776281),(1624,837755298839748666),(1625,227054520451086),(1626,9335137971074227364009),(1628,1504261105521393678),(1629,626470204061704963775727493272),(1630,1585320401054203921),(1631,869294795453210776),(1632,1139544862251368620),(1633,8670987648018593210506),(1634,9335115476167445512386),(1635,1085496717980590253),(1636,134702725243019),(1637,130303873360038),(1638,12952412193),(1639,70729023428980979902275750),(1640,1053944579802652841),(1641,139104396075228),(1642,995415378645098652),(1643,96768768688143),(1644,8892357580805304238225),(1645,131957033476264),(1646,131957033476281),(1647,2842927),(1648,1135040711928217778),(1649,981896331680506002),(1650,14362542169),(1651,869295345208991904),(1652,869295345141883040),(1653,1135035757280059467),(1654,106115221545133),(1655,96768768655499),(1656,65289927187896921448718471),(1657,128104850071694),(1658,8375632554165831827623),(1659,7158178969947227742342),(1660,13577943169909817737264),(1661,8892199938323725557814),(1662,65288783476248604570755208),(1663,157233317150742),(1664,157233317150746),(1665,238047421792282),(1666,8458220421365709024671167666167834),(1667,4169401058202872922126),(1668,76473598022154291630325941),(1669,73146875099735434166681735),(1670,37783211921949165929889821),(1672,1634859997224173600),(1673,106115154485424),(1674,1134986279256858705),(1675,702640713217220636),(1676,8744810635517526139046),(1677,1058471821681836236),(1678,129207986045146),(1679,15772459226),(1680,16175112368),(1681,101167351849095),(1682,13356005721448725102634),(1683,842269349196734606),(1684,7158129430351393734795),(1685,131956563312806),(1686,8707921672960638042284),(1687,102816082534539),(1688,14630469719),(1689,101167352135855),(1690,1094475876803190959),(1691,9298240006267967209642),(1692,4624869764775942602002249773301894),(1693,1026919682631073912),(1694,98967590600824),(1695,16242098272),(1696,981870491076845706),(1697,1049431082355728518),(1698,102816283811987),(1699,1053945129088696492),(1700,8633918500243850543278),(1701,968375087236792473),(1702,9298253512116429856951),(1703,1860045476083662862),(1704,139104395952301),(1705,1139543762806407341),(1706,130304678707373),(1707,68915892971991566296105094),(1708,124806650757288),(1709,8412557571359201657000),(1710,564559297457987292910505246854),(1711,106115221545129),(1712,981896331747737756),(1714,123615100178949695544115210),(1715,130869614444426742494085140),(1716,579424854057182544332410159272),(1717,68915893003520062491336849),(1718,133603213631658),(1719,1094477526137757831),(1720,12765709907790813421594),(1721,139104463192244),(1722,127557778587783),(1723,1932106369059192864),(1724,824254950485901447),(1725,9335142504363957059761),(1726,9298240006267967250602),(1727,309519165923789298674753200160),(1728,968375087236792467),(1729,8412557571909225906326),(1730,15200680128819680116784),(1731,1017931175812210822),(1732,8375664084311025746090),(1733,120409946644614),(1734,828762948898177171),(1735,55617339958289979032076423),(1736,119857236893723),(1737,10552519480646496944142),(1738,119853948862539),(1739,56221544654215406439940154),(1740,1085497267400867984),(1741,68916815309192502525001821),(1742,98967590600800),(1743,12214796403),(1744,1982646),(1745,942176),(1746,1982560),(1747,16242131034),(1748,837755298705260571),(1749,963872585039691799),(1750,100953939833753197487767566),(1751,9663946777),(1752,27505239328232134907527182),(1753,564555065922452710034360025104),(1754,16241336416),(1755,32342123247851515010088977),(1756,1364644019581943840),(1757,4908922523547625601238539262361647),(1758,4169401060402902859798),(1759,183623408468015),(1760,8117409660680814100507),(1761,11806425149670160719904),(1762,7932973744041330139274),(1763,9335115457474271305909),(1764,9335137998013805895825),(1765,216198623187435542),(1766,130304410247341),(1767,869297544769151130),(1768,122408351372412926619615298),(1769,11806461196059701379097),(1770,12885614656),(1771,13577366650333239713840),(1772,123315045737123898500644930),(1773,1288112512663248928),(1774,1058470171944239243),(1775,6863017558368784269427),(1776,131951059804241),(1777,1080988167128268942),(1778,1002768005516987078039959044162),(1779,102816284008587),(1780,1504251209648308238),(1781,1414224295198343194),(1782,7895909093815544946774),(1783,240212136429503198232356615448436809435918331506163744),(1784,7896039730095609552982),(1785,68916594056362102688456841),(1786,96216797290539),(1787,96768768655375),(1788,106115020071065),(1789,106114684526745),(1790,70729023428980979902259366),(1791,673463561068343382183501725703),(1792,18136064257743956195098638),(1793,14351864157160289263626),(1796,32342160285446053204017169),(1798,39553270871183151380703763555361585130001186037774),(1800,3579082725447983906833),(1801,72846488553454370561859729),(1802,72846193342493847952310448),(1803,109420847483397865002721327),(1804,130868618297737010579906574),(1805,132506990485670),(1806,950361788171845811),(1807,1139543212648169648),(1808,2398346976349363945489),(1809,1292559484488859662),(1810,97025262704697099954913339),(1811,1094503916429951110),(1812,170157800778040553344717729201773397532706),(1813,37635061122558941214996766540714413829910413197344),(1814,1558304301117038651),(1815,129206173704365),(1816,11585037196439035723823),(1817,873799495061995695),(1818,128108272861353),(1819,1058446529558601901),(1820,1085496715094909101),(1821,139104060121269),(1822,107214598946984),(1823,1288077325338148889),(1824,963203791379863228337547902990),(1825,824254950418817166),(1826,1876083),(1828,1139543210835968173),(1830,6491118808599336832133614406869006),(1831,8892357563211104788625),(1832,1072112598055007392770704941070),(1833,1139541005906608234),(1834,9335119933581074186256),(1835,16617195810013112862227187352484405254),(1836,68915671624574030218207382),(1837,15369650290),(1838,124257901658286),(1839,1089970077414260850),(1840,8707921674059747000488),(1841,42041622478400548190619000529444143118),(1842,2398346971401226027025),(1843,9298140877039728304144),(1844,134702188167317),(1845,1062978719373934731),(1846,58639691477385238230941830),(1847,4624869765985163605556354891448466),(1848,9334894775044746313882),(1849,139103590629532),(1850,9334894776144459153561),(1851,11843057419692470886414),(1852,9298239962829606625341),(1853,4422080329850899015947756206391432),(1854,1080983767806246939),(1855,34155733486830477442932768),(1856,9664126992),(1858,119858982232154),(1859,14631223386),(1860,1135026965079400541),(1861,16912924796),(1862,1794230)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082397,get4 s2082397 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082397 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36d2245c2c71c19 0x1b6c209803f0e92 0x158425d81b10252 0x35c1dd809f03b6) (w 0x51c6e0403f80fa 0x12cc6a58e590356 0x282c3b383110d9e 0x47c0d885370ae6)) (q (w 0x1f62b088af116a 0x192c0d589531175 0x3962323c7670d9e 0xc4450446db9aaa) (w 0x15cc298867d0db6 0x120c03e88bf0c8e 0x22d445888bd0f8a 0x6c40ed809f007e))) (q (q (w 0x12ec1dd811f01ae 0x1f63678c3a807f 0x2e0433886171761 0x289c4f587150eb6) (w 0xefc61d86c7128a 0x243c49c8901103a 0x206a36dca5f11b6 0x24da4cec65d077e)) (q (w 0x36d44ce8a098c96 0x297c04f86db0e92 0xbd469e46db8ac2 0x394c3088dc705de) (w 0x15cc57c84771262 0x2514513875b15ba 0x207429c8c3b0d8e 0x27c46e890f1202)))) (q (q (q (w 0x192c47f499d81ae 0x151416089e69527 0x235c48d892f1252 0x192c56e8af91092) (w 0x1b1c4a28a270eb6 0x2a4c04f881b1876 0x2de61c08d8293cf 0x35445d8ce591ab6)) (q (w 0x203c0c882c911fa 0x14c447b8837118a 0x39cc04f874913ce 0x206a602c561023e) (w 0x1d244f38c050a72 0x1d246da8561013e 0x35c2b0809f133a 0xbd452983589037))) (q (q (w 0x356c72c499d8702 0x6c440d86da93cf 0x73c25d83bb01ae 0xb045b54a53807e) (w 0xaac45b84771172 0x83c56e857315f2 0x289c377875b1cb2 0x1b2c4a2831113be)) (q (w 0x30ec29c88bb0d8e 0x201c04f88af0c96 0x294c45a88b1117a 0x158408f803f039e) (w 0x6c425d80d70776 0xfc4c4804e807f 0x138422a895a8777 0x8ee241823b035a))))) (q (q (q (q (w 0x17f222ac21f0635 0x299415581ad06ba 0x1d9c38f89e10d9e 0x73c3e1848312b6) (w 0x27c0d88327100a 0x256c2458766864f 0x1f0c0ed8483031a 0x27c44d88290362)) (q (w 0x6ac5f781888977 0x1c740888945136e 0xebc63186b90e2a 0x6261d789dc8223) (w 0x236c48f81110fb1 0x78432689dd09c2 0x27c0c48963135a 0x213411d87d88223))) (q (q (w 0x19341d488db123e 0x19344954189813e 0x83c1ad854b135e 0xe041bd82590792) (w 0x30f44b1835d0286 0x4442a989db0312 0xbe2088c09f0362 0x13c0ed8111058e)) (q (w 0x35c1dd89f90ac6 0x193440e4111807e 0x62211dc3ad0313 0x1c544a281ab02c6) (w 0x62611d809f079a 0xf2c523831f0731 0x25144e5871505f3 0x20740b181ab0d8e)))) (q (q (q (w 0x8ec04f864d0bfb 0x73c0c482c3058a 0x6c409489f90222 0xcf401f804f01ae) (w 0x1832088c9f10776 0x375402743bb847e 0x3102088c03f0222 0x17742e58e1f1766)) (q (w 0x15cc331894e94a7 0xc9e0d88537064e 0x197c3b686031141 0x10e429884f1113e) (w 0x15cc45184050866 0x1e4c325847308e2 0x122c279873f0ece 0x47c19388a70976))) (q (q (w 0x120c452864f10e6 0x226c44b87c3058e 0x27c2b081b11052 0x16da193c1db031a) (w 0x122e48188fd075e 0x1ae41a283491c41 0x12ee43e8903075e 0x223437787151c99)) (q (w 0x121c4dd86cb128a 0x12ee24182c70976 0x113c222c4ff0889 0x1d9c2388b0512b6) (w 0x23144e08e190e7e 0x1ae6241890110fa 0x20c025869b0d3d 0x2bc155857308b2)))))) (q (q (q (q (q (w 0x1a94377875b0162 0x1b2c4a2825704aa 0x5c42438db10ed2 0x120c25d866b0d72) (w 0x3a043e0404b858e 0x27c2b0804b0977 0x83c1ae83588097 0x1c541558a650d37)) (q (w 0x1a7e36589450dde 0x26dc6f7865b12b5 0x95412c853f0a86 0x29ec2fc865d0e3a) (w 0x240c24583af18c6 0x95646288f70906 0x15cc4ad84590889 0x1d6c222c0af160a))) (q (q (w 0x120c36589450d4a 0x26dc2224459918a 0x111646284830d4e 0x1bc41e683930551) (w 0x11640d584450e3a 0xb1c48082550cd6 0x95434f848684ab 0x1a6c1e74445858e)) (q (w 0xebc41f44598556 0x174c72a448b9396 0x10e43e9469f8b9e 0x11dc620847107da) (w 0x1f6c34f8bb30c22 0xb041648aab0916 0x1c5432587d708b2 0x251454e86ef0e76)))) (q (q (q (w 0x1f6424386c70d96 0x12c08f84450f96 0x15840d88129064e 0x63401f80d7013e) (w 0x1162193c11103b6 0x243c327887f023e 0x1b2c4a286ef0e2a 0x23d43e68487058e)) (q (w 0x6c404f83271132 0x4442b0803f01ae 0xa0c1928c02864f 0xb0415483cf079a) (w 0xa4439688a71c3e 0x11f445088a509fe 0x2be444f847708f2 0x1d6c56e85730ae2))) (q (q (w 0x251451386ef0e2a 0x32c461d86c70d96 0x226c44b8805013e 0x202148c8291122) (w 0x15cc0ca825708f2 0xbf43508541072a 0xdbc6a58bfd0d1a 0x21f416182c506ba)) (q (w 0x58c32783cd0796 0x23144078b05075a 0x1afc48088f7106e 0x1d6c38a86c71396) (w 0x158404f8d93128a 0x6565af88028103 0xcfc23b8e1f1109 0x15cc56e86670582))))) (q (q (q (q (w 0x16dc1e683cb0732 0x140c0ca83ad0a72 0x1c543638a271396 0x364c0b889450eb6) (w 0x15c421a8de484af 0x13fe5828b25072b 0x14d4281c5330e55 0xf2a27fcb0509fe)) (q (w 0x13fc5fe836f0752 0x202440987fd103a 0xd7417e8d4a8ccf 0xeb434fc3cb0732) (w 0x95c08f84590cce 0x1c543ad808102e2 0x25144e58a270dde 0x27c6c986c70d96))) (q (q (w 0xfc06b81b10522 0x2ac088856109b6 0x21fa350c327039e 0xf2c1ae833f1a96) (w 0x272c38a839905fa 0x121c1d686c7128a 0x226447a8811149a 0x6c419381cf0d42)) (q (w 0x4442b0803f01ae 0x1bbc38a8458864f 0x3242350c6cb128a 0x2f1c2be89551c6a) (w 0x22fc4d78a0f1416 0x10142b985310a6e 0x10e445b84831676 0x6c43e2848308e2)))) (q (q (q (w 0x1ae62b088af1162 0x1d0406c8deb17c1 0x1d2c284864b1416 0x15c423e84b707de) (w 0x5c445488b30ae6 0x22dc21984350a72 0x14e45ed8add164a 0x1d6c35c81cf100e)) (q (w 0x25144e58a270e76 0x260c0b886c70d96 0x22c4447809f115e 0x44426d8561064e) (w 0x4a40d8803f01ae 0x44644089ee807f 0xb1c193c1c51879 0x114c5bb4509812a))) (q (q (w 0x1ab2229c66d0ce2 0x398235cc39f1aaa 0x1d2e2ee8e1f05de 0x2a3a3b6c30b1a8d) (w 0x251438a86cb0dde 0x18417a8e3c9013 0xe8a4a7c5dd1c3e 0x2240d049c184ce)) (q (w 0x3ec1f9855893df 0x6840ce826703d6 0x299604483a30742 0x61212dcbfd04b5) (w 0x292a53dc0090016 0x2a3e0ac815109a2 0x30a1b1c54b06c5 0x341d180890526))))))) (q (q (q (q (q (q (w 0x2c8c02687b71a46 0xe8c14a819c8187 0x15345d98a049557 0xa5414981a10a62) (w 0x5fc1048bdf0746 0x12442a680d4940b 0xb2447686130926 0x230c0bf81c50dd6)) (q (w 0x6b40808d8281ab 0xc9e04f832696bf 0x5fc5b5ca9b0741 0x300e32587d896ef) (w 0x15cc2848ac31bb1 0x1d9c1168381160a 0x28142418e51106a 0x230c3e488f111e6))) (q (q (w 0x2ddc46088e71066 0x2c8c06b809f038a 0xfc4c585c502fe 0x27040fe422d8ac6) (w 0x248446e8d3d0186 0x25ea061ca591646 0x1532284c1c516ce 0x52c06480d50852)) (q (w 0x22455582930342 0xd741c088350746 0x23a446188f10a12 0x262c591822d16ee) (w 0x35c04f803f02fe 0x5c6d940d58ac6 0xccc2a5422d801a 0xd640198a8e8853)))) (q (q (q (w 0x13da4bdc11b1672 0x25ec52c852b0306 0x2074569893889ef 0x1c5427b835d0c9a) (w 0x7140ae81ab128a 0x13e43b4801a89ef 0x7144bd875900ea 0x6e0c0818302ba)) (q (w 0x19f40fd834f0d71 0x276c00d838106f6 0x27c01f852509ee 0x3544c58b6b01ae) (w 0x3544476401b8ac6 0x1a844f382c900eb 0x6ac4d9811b0f6e 0x57429281830302))) (q (q (w 0x151208dc8e9038a 0x14220c8c1c50322 0x46e478809f0236 0x1f2408d8b3d1be1) (w 0x64416482c711da 0x230c40688f115ee 0x230447388e91066 0x158c06a898b0036)) (q (w 0x62a00dc1c501ae 0x397206ac0090016 0x37c671411b87d2 0x155c598419188da) (w 0x13de2a58e6e83f7 0x19ea284c1eb1cd9 0x2a0449545458852 0xcee184833a91d3))))) (q (q (q (q (w 0x25ee1ac8a350d11 0x8c41d583a9148d 0x7146e589ad148a 0x18fc69e49b3813e) (w 0x154c4f7867b13cf 0x34f2502c3af1272 0x27541bd853113de 0x6ac0ae8a05064e)) (q (w 0x40427086a1133a 0x12043ec89311366 0x29f424684770906 0xcf40e281290312) (w 0x279a0c4c0d7013e 0x153449c867b0bd2 0x2374490823b075e 0xcb211dc2c91262))) (q (q (w 0x13842b281ad0e02 0xca41e547018ca2 0x27ac38a86730cde 0x21aa194c6c7128a) (w 0x6ac0b688cf1bb2 0x19440e287010652 0x3e431f833a8653 0x24e42f48d3d06f6)) (q (w 0x16bc11d85fd0652 0x11f430886130b9e 0x1234207847708f2 0xb1449887d914fa) (w 0xb0416482c3058e 0x247c426809f0312 0xcf40e2812911b6 0x158c32680d713f2)))) (q (q (q (w 0xfc00d804f1316 0xd0c1a28dca8037 0x8ee73b8a448313 0x27c0e28189079e) (w 0x12dc5b285d68653 0x11e423e872d065a 0x27ac3ad85710ae6 0x14dc3638945144e)) (q (w 0x6ac0b78e028677 0x2fd4329833b035a 0x236c0e283b91586 0xb2404f884d123e) (w 0x6b21a1c2c50586 0x1a3432983450676 0xd0c58083cb06be 0x247c46d81c50a6e))) (q (q (w 0xb0c160809f109a 0xcee1648931058a 0x24d42f389490805 0x2484329840f00c2) (w 0x18c1a1c88b11ba 0xcec16389390fb2 0xca416082c91262 0x6c2b08901038a)) (q (w 0x30a2ebc88b01ae 0x1bac1ae8359043e 0x30ec40e81ab02ba 0x240404f811f0d42) (w 0x356a061c1c50ac2 0x19b22fec61117be 0x184439685cf097a 0x15c423b847908fa)))))) (q (q (q (q (q (w 0x25144f5875b0ae6 0x2de400944bd8d8e 0x74187875914ca 0x5745fb83a11646) (w 0x1b6c5fe84bd0356 0x19ac29b83b91586 0x213448f892111b6 0x1584209811f1202)) (q (w 0x4a40e284db013e 0xb2449882c50582 0x206c3608bb08cdf 0x2374490866f1272) (w 0xb2449882c1023e 0x27c2b084130186 0x175c09481c509b6 0x19be06b803f0036))) (q (q (w 0x354c13387bf0db5 0x2d1c6c1831d0eb2 0x4a41ae8a4714b2 0x1b6e08f833d1242) (w 0xab4358c02b0d61 0x5bc0b583a304a6 0x25640d681ab02ba 0x1b6c1e58715128a)) (q (w 0x236c26d81290e92 0x27c2b08901109a 0xb14161866f067a 0x104c06182c91262) (w 0x71426d809f0ac2 0xfc00d85d70252 0xe0459540c381ae 0x103c18080608827)))) (q (q (q (w 0x175e2b08e8480c3 0x25ba337c01b0186 0x71436dc9e10d9e 0x15e42dd88848e03) (w 0x1b644a7828f0506 0x200c4fa888d09be 0x14cc29b87c1110e 0x120c24084790a72)) (q (w 0x198c4ad857108ee 0xdcc1b783910c96 0x21dc41288811106 0x2c143bf86eb06ce) (w 0x35c04f87010ece 0x193c0614367838a 0x11d458283948e03 0x1bc41cac73d136e))) (q (q (w 0xe8c0168253055a 0x6b40ae8bf70056 0x2b0c25e8bfd0356 0x27c0e285370772) (w 0x1823dfc2c50582 0x192c44489490236 0x1efc031c88d00c6 0x220444182c1038a)) (q (w 0xb244438877104a 0xd9c16387010f82 0x35c061801b0cde 0x5bc0b586b08237) (w 0x25144ac81ab0556 0xd9e1e689ad0e2a 0x140a380c5370cb9 0x198c4ad857108f2))))) (q (q (q (q (w 0x7144a2875b160a 0x198c28b85708a07 0x1bc439e89b708ea 0xb40158253055a) (w 0x6b40ae8bf70746 0xdbc5fe85030356 0x18a281c09f038a 0x16dc44388830e02)) (q (w 0xd9c16387c10582 0x71404f882510ee 0x19bc08d864f0252 0x6c26d85610186) (w 0x2704389406381ae 0x57452c8d83168e 0x192c0d5835d123a 0x46e0e286a10dd6))) (q (q (w 0x235c48d87bf125d 0x2a4c08d82c90c96 0x47c0e287490ac2 0x2ec2337c0d7013e) (w 0x63426f831d1aa6 0x24bc3eb89371036 0x19bc325891d1236 0xb1c16182c90722)) (q (w 0x7143a4811b058a 0x19be06b809f023e 0x1d24337864b1091 0x19be06b81c5013e) (w 0x15840e287491525 0x30c06b8063013e 0xc4472c46eb8036 0x7840ef82ac8f7f)))) (q (q (q (w 0x2c8c6a98d829037 0x25140d5815d1cea 0x24bc28183cb0e2a 0x192c42488d71236) (w 0x1d2408d8a0913b2 0x15842db811f013e 0x714337870101ae 0x1bac00d80c300c6)) (q (w 0x30e2b0890080c7 0x24e416083431261 0xebc19488090096 0x222c12b8487075a) (w 0x136c0e28129114a 0x18c061809f0ac2 0x442025c0d70036 0x1c541cc83cb063e))) (q (q (w 0xb1436389451396 0xd9c0b884870586 0x27c412887710e6 0x100c387892a8223) (w 0x24e44a482531502 0x95c0b88e01081e 0x24c419d89350fb2 0xb1c452892111ba)) (q (w 0x44419486530582 0x714094804b0b6e 0x30c04f856109b6 0x12e06b801b00c6) (w 0x4461bd83091a95 0x34ec1bd80f902a9 0x18208dc9210826 0x24e4360811b0a16)))))))) (q (q (q (q (q (q (q (w 0x47c1d683af103a 0x1f6417c88dd1242 0xb0c16382c51262 0x272c38a82c10592) (w 0x27c36389450d42 0x47c4528171090e 0x4a4061804b067a 0x6c0e280d7007e)) (q (w 0x193c439404b80c6 0x21dc27f825a8187 0x1d6c3278881104a 0x1b1c4a28a270e2a) (w 0x30c24383ab0752 0x2ff208dc5d7038a 0xe641e584ff063e 0x272c51387150eb6))) (q (q (w 0x5c424386c7128a 0x209443b887306ce 0x46c04f864f1102 0x46e26d81c50bae) (w 0x46a12bc94900c1 0x23f208dc0d70252 0x23ec23b84810e96 0xd64013895b043e)) (q (w 0xf3c1ae83730cc6 0x1bc44ac89b70e2a 0x1a840d583930552 0x20dc47b88f9067a) (w 0xebc48183a90756 0x27c1d682550f96 0x9e32588ff038a 0xb04164806111f9)))) (q (q (q (w 0x23fc0888949004e 0x203c48187cb0c96 0x7141d683af04aa 0x158446388f9023e) (w 0x152c1ad4027813e 0xf244c9820f18ee 0x9641ae838111f6 0x23e44b1832704a6)) (q (w 0x7142db88fd013e 0x2884720847284ab 0x3764715847d128a 0x96e04f81c50cba) (w 0x13dc12d86c11205 0x2fd43468313043e 0xd741b78d4b06b2 0x16dc47e88c711f2))) (q (q (w 0x20416282c30582 0x23fc0888255058e 0x23dc41b88c50c96 0x7142b0811f004e) (w 0x37645ba899884b7 0x197412c85430a7e 0xf2c38b89eb12fe 0x28bc20142f9838a)) (q (w 0x2c1417c89031292 0x96c1e5871d136e 0xb143e58081081e 0x95416082c3058e) (w 0x23f432588ff0222 0x231c04f80270b6e 0x23e447b8837118a 0x47c2b081c5112e))))) (q (q (q (q (w 0x6844db8c1e804f 0x321415580870de2 0xc4c107821f1056 0x198c6a58359168e) (w 0x228c088811f06ba 0x1ac415540818c96 0x2041e7871512b2 0x6b40ae816f02d6)) (q (w 0x71409486a10356 0x9c08f833d09b6 0x20604f88911052 0x173c5108b090c21) (w 0x97c21c85b908ea 0xe54378877d055a 0x15e40b7802d0056 0x6ac0d686e517ee))) (q (q (w 0x12f45fa8bfd0ede 0x71429b83b91586 0xb1416182c1013e 0x2524449806084ab) (w 0x228c12a88a700c3 0xb1c45087c30c96 0xa4404082c10592 0x227441488911136)) (q (w 0x46c0138561038a 0x13fc5fe408181ae 0x214449188df04ab 0x25143ad86c7144e) (w 0x95212dc1c5090e 0x25143ad86c7144e 0x246a12ac1c5090e 0x23343e7891704ae)))) (q (q (q (w 0xf7442342578b02 0x206c12a42f987b6 0x199c12d825705f2 0x1d6c32582c10592) (w 0x1a8451386ef0e2a 0x111436386cb128a 0xea41d7809f090e 0xfc0408171075a)) (q (w 0x9c08f8561038a 0x6c031804b0236 0x184451408181ae 0xb0416387c30c96) (w 0x1c041b388a1114e 0x2244148809f0b6e 0x714094889d1052 0x9c19e856109b6))) (q (q (w 0x1a7a030c0d70236 0x1b1c4a289cb0e2a 0x2040308171090e 0x46c0e280d7004e) (w 0x6e00d80630096 0x2ce40f44027921e 0x2ff2025c39f1406 0x19340134061863a)) (q (w 0x1912013c01b11ca 0x10cc1f6406390c6 0xe5c5e682ac8103 0xa7c2f089088237) (w 0x361a12ac25304b2 0x103427842578afa 0xa4600d8a1284b7 0x327a17cc49112ad)))))) (q (q (q (q (q (w 0x36542df84750aee 0x27c3a48da4863f 0x2fb4408432781ae 0x47c00d8327036e) (w 0x6c1488899004e 0x104c17c899c8523 0x112c2e542f9823e 0x15840fd82690bca)) (q (w 0x934120859c864f 0xcee2738bc28653 0x1c54155869b1329 0xd0e38487050dde) (w 0xe6448682fd0e45 0x47c48783430c96 0x24441d7885f1212 0x158447a8171013e))) (q (q (w 0x6c0138a1301ae 0x15f470943438522 0xc7c48485e11722 0x1cec54a82ad041e) (w 0xc7e1cd87090dde 0x954484829d1431 0x367418f825304b2 0x243412ac5610222)) (q (w 0x21fc17c890f0c96 0xb1c48587cd1422 0xebc1a182c10592 0x232c483803f1222) (w 0xa440b880d7013e 0x6c013856111ea 0x289c2d2867c863f 0x263462a86ed0b9e)))) (q (q (q (w 0xd0e04f88f51b2a 0x3674201821f0845 0x232c48385e50bc6 0xe563ba867c86cf) (w 0x4442be850f06ce 0x24246da85611196 0x284c48785610686 0x6c013829101ae)) (q (w 0x1b044084343863e 0x44412a8d9d075a 0xbe46da89071196 0x27c4878a1110fe) (w 0x242c2b088f502e2 0xb1c3e682c10592 0x242212ac9071196 0x9541a142f99b2a))) (q (q (w 0x6c0138291063e 0x35ca00dc03f01ae 0x29f4220402798b6 0x9565a487be807f) (w 0xa4628e849f0a35 0xa9c2bb84510dd9 0x5c3a242a7841e 0x23a18fc013001a)) (q (w 0x184406480c700d6 0x3400b872e811f 0x14dc47d40c98026 0x3bc4d04343925a) (w 0x18aa1b3c6290c56 0x156a1e4c6291c3a 0x19f45d984d31736 0xf945c444138cf2))))) (q (q (q (q (w 0x19e2220c3e9002a 0x188c33c406380c6 0x94c2e78445873e 0x15dc2bd85bf0b72) (w 0x232c1ca806288a3 0xe565ca80a880c7 0x120c30882ef0f89 0x2c2c230449188ee)) (q (w 0x127e00d8a0e88c3 0x12f64568561115d 0x13fe2e385230cf9 0x2c72281c1b9100d) (w 0x14e4403458184b2 0x16de32688ac8b4b 0xab22ebc01b117a 0x223c12c85810e0e))) (q (q (w 0x83c32588bb0622 0x22f46a5835905fa 0x216404f849f023e 0x178e00d8561115e) (w 0x120445c85e90921 0x19be29c8adc8ccf 0x5740b88e75111d 0x1024278849d0a3e)) (q (w 0x25240fd89570806 0x1ce4513866f100e 0x199c32584711176 0x178c1c0837b1922) (w 0x47c04f88af0872 0x22c445a85d70ac2 0x22dc45e849f1156 0x16022f1c01b10b2)))) (q (q (q (w 0xc44447869b9392 0x22bc6a582fd1416 0xbf434d469f8ac2 0x1a6e6a68997111e) (w 0x1a8612c877b1649 0x1ac61568253073d 0x16e423885cf0921 0x1bb43788a9d0e7a)) (q (w 0x2f4456d46b18d62 0x83c35888b918f2 0x1a84447831113be 0x3244505869b0aee) (w 0x14dc34f838106f6 0x47c04f88af0872 0x127c45885d70ac2 0x22dc2f188bf10b2))) (q (q (w 0x10fc28f45e38036 0x6c505443f82de 0xe5627f83948d37 0x15f45e38c910bca) (w 0x2bbc3b58c7889ff 0x2f8463b84331172 0x1d4c577469f8afa 0xe741f6870b0866)) (q (w 0x5c434f8253052e 0x2e1c37d888f05fa 0x2eac27f8c91117e 0x47c088809f115e) (w 0x1a6c2be85d70ac2 0x178c24f88591162 0x5ec417401b8036 0x13fe14986ac893f))))))) (q (q (q (q (q (q (w 0x6aa2ebc64b1b3d 0x1a6e0dc85e382c6 0x19bc0dc807d0ea9 0x2d5a34fc09f00fb) (w 0x1a6a358c43902ca 0x1a6e44f8817013e 0x203c04f81b91b25 0x181c5ce46eb912e)) (q (w 0xbb44b9820d0b5a 0xf241eb83850b22 0x1bee6fc81d1084a 0x33ec380c64f1a79) (w 0xe143808c388e0f 0x18fc38347018706 0xbb44b986070cf2 0x3354308470785e6))) (q (q (w 0xf4c38085e90cfa 0x262c2b0850f0e0e 0x1bee00d8da10df6 0xe141c18a331ab1) (w 0x12b4278470787aa 0x7b408e825a8e13 0x1fc253862d061a 0x2442ad844912ae)) (q (w 0x18fc33d867908ce 0xbcc1768d5904ee 0x7540e8858b07d2 0x104a12dc5610e0e) (w 0x17a433e861108c6 0x61c12d83d30e02 0x754053898b0ac2 0xfa42c5870703a2)))) (q (q (q (w 0x96e6d0801b0df6 0x15cc30181c30fa9 0x1bc44ac89b70f12 0x14c404f8de10556) (w 0x8ac00689d105d6 0x34ac2c885a3041e 0xe0c1b382c112e6 0x6c1ea83d7070a)) (q (w 0x104e12d8da101ae 0x1bee695800d0455 0x1c3e29c89b51875 0x654391c5611d0e) (w 0x1d1604f898b0e73 0x7440ea87499bc2 0x180c3ea477b8362 0x69c36581c314b6))) (q (q (w 0x6742d1815d035e 0x4040a281410862 0x2e6c4ab840909e2 0x1d120a0c53103f6) (w 0x18840a081950372 0x27c6f084990cf2 0x274417582990536 0xf541eb87010582)) (q (w 0x104c1f4858b1316 0x35c00d825b0ef6 0x8fc2ce41419b42 0x70c3dd41458492) (w 0x81c66041a78372 0x10bc01e815284b7 0x34ac66e85b30456 0x19e40cd862312e6))))) (q (q (q (q (w 0xa4c14d83a3073e 0xe0c4928a3313a2 0x19ac1ea83d7070a 0xbb42a58d468337) (w 0xbb43b6841385e6 0x17a46cc8d508f77 0x19ac3dd83d3124a 0x188c0a247bf93b2)) (q (w 0x5166a38cc105f6 0x188c53d822b1a55 0xa6c33e86790a4a 0x51410089ff1b9e) (w 0x7543df81d107a6 0x6c6d081410336 0x276435c8a14828b 0x101431084f08a4b))) (q (q (w 0x28842d9847312e6 0x15cc2ad875b07ee 0x19f433c85310c7a 0x13c42988a248f9f) (w 0x34ac31186270cf6 0x1ae45ef8a7b0456 0x3a342b189d90f9e 0xe0c0a78143124a)) (q (w 0x1efc6f08145070a 0x6c40e881d5013e 0x19ac6d080d70336 0xf5a0a0c01b0282) (w 0x30dc480414583aa 0x22944958939103a 0x13b427281548337 0x1f3e1ea801a8f7f)))) (q (q (q (w 0x265c1b385910a95 0x2b7434d48099ab2 0x1d6c36789c50dd6 0x58c531469b8ece) (w 0x206e4528939103a 0xe141c18a331011 0x5046d0801b0f9e 0x217e61d86ea90b3)) (q (w 0x193c32d870d10e5 0x27ac3ad819b0ae2 0x217c36389451396 0x345c4c585470ac2) (w 0x75404f87451a2a 0x6c42c81b103a2 0x11b20cdc14101ae 0x1f0205bc0c1016e))) (q (q (w 0x6ac0d781c30692 0x3064f086cf0556 0x24cc4938d7111f9 0x3043aa87930c06) (w 0xfe42ac81a102ba 0x37842d185b307ee 0x192418b862c835f 0x167c07d80f709d6)) (q (w 0xaac0ae820f033a 0x26821a4c9e10182 0x1640a9862d01ee 0x13bc27584e7081a) (w 0x25d43ea446d8812 0x1c363e187d30fb6 0x1924201846d0861 0x6840a580fb0322)))))) (q (q (q (q (q (w 0x15cc2798531034a 0x1d9c38681c30aea 0x126404f81af0692 0xbac14c829b1bc2) (w 0xf541c288090412 0x24fc6fc83d70582 0x1a6c0ca40fb8ac2 0x64638083d48297)) (q (w 0x15cc6f083d705d6 0x297c0ca81b90296 0x6c4c5856101f6 0x5040cd8da101ae) (w 0x52e4c188a681f7 0x6c0cd877b01f5 0x125c42540fb81ae 0x66e1fd83ff0b1a))) (q (q (w 0xf5c1a4c20b0f75 0x125e2a587f088db 0x1a6e69083d9070a 0x3564670819b0a95) (w 0x11b434d82f305ee 0xf4a34dc01b1466 0x20d21a4c3830692 0x125a3a2c3630ac2)) (q (w 0x1eee6908c950b5e 0x18c426c885b0805 0x17ac5c08a87093a 0x184451389eb0b9e) (w 0x1c3c61d84770d8e 0x15740ca8e8b1d0e 0x53c0a3898b0ac2 0x348449f87bb07a6)))) (q (q (q (w 0x104a0a3c1d10362 0x27c1a481470336 0x35c00d869b03aa 0x51e07d81411b42) (w 0x13c20c8c1910035 0x1d9c2b6862709e6 0x3040d785370b36 0x4747458e87081a)) (q (w 0x5fc0bd85631322 0x57404f8de1127e 0x6540d38722823b 0xe8c1cf811d1316) (w 0xa4c14c8de1013e 0xb040c8820105d6 0x368406b801b07ae 0x1dec0a0814701f6))) (q (q (w 0x284c06b801b028e 0x476739854a81f7 0x205c27c81630ed1 0x227c49587d311d6) (w 0x5042b088fa8283 0x1f4c40b84830e1e 0x83400b84f68283 0x6461bf83d2828f)) (q (w 0x19ea0d7c0fb0036 0x3a601f863f01d2 0x13342638b2103fd 0x11242ad807f07ea) (w 0x19ec33c84670122 0x61c1ac83070666 0x1fe2b0811f1a96 0x2460748a37028d))))) (q (q (q (q (w 0x15846a5807f0239 0xbb417982770122 0x29c1bf8425035e 0x6c07d885703aa) (w 0x47604f814080ff 0x506101820705f5 0x15d40b184e11019 0x27b44db81ab035a)) (q (w 0x35c4fc898d0de2 0xb04212811d04ef 0x27c03f8de107a6 0xdfc42b81b103aa) (w 0xd2606b80fb0036 0x26dc224c71b0cf9 0xaac17d86f10536 0x47c1ac820f047e))) (q (q (w 0x378404f81b10692 0x35c42b81d500fe 0x3ec1bf83d30582 0x7542a4407f8036) (w 0xd5c4f68ba48693 0xfc4c683090de2 0x36ec45144d993f2 0x1bb44e5881b0c96)) (q (w 0xd646d3820f0556 0x13642b0811f0222 0x35c04f81b1023a 0x66c0a38df907aa) (w 0x6bc16082ed05e6 0x6c07d837f0692 0x375c63841af80fe 0xdfc0ea83d489b3)))) (q (q (q (w 0x13de00d80fb09c3 0x1b1c4e582590235 0x225208dc6cb0dde 0x47c0d6811b091a) (w 0x964629411b8202 0x13e462c88a089f3 0xd5c1ac82fd041e 0x152604f8de10236)) (q (w 0x25644538d851141 0xbf410782ab09f2 0x152408d835706b2 0x9da08dc09f1bc2) (w 0x27c1e982c1023e 0xdfc5c181a7023a 0x13dc6f0801b01f6 0x207a13bc0d7035e))) (q (q (w 0x2bc0d584d9031e 0x256435389ed0f12 0xd6410782ab0de2 0xf4c160870d04ee) (w 0x27c0d3811d0236 0x6bc27b8de11706 0x3ec1bf80d700fe 0xc146a3407f8036)) (q (w 0xf4c4ec82ed0826 0x356c6a48146815f 0x66c0c882ed05e6 0x3ec1bf8349015e) (w 0x35ea057c07f0036 0xf4c52c804b0622 0x1234461411b86fe 0x37840d8811f0236))))))))) (q (q (q (q (q (q (q (q (w 0xdfc1ea81d5013e 0x373c4f68bae823b 0xaac6ad818f8de2 0xd5c1ac820f047e) (w 0x7540a0809f023a 0x27641ea82c10362 0x3ec1bf80d707a6 0x476057807f0036)) (q (w 0x23cc40685471b79 0x66e080811f11da 0x8fc155818f05f5 0x17c0cd8359041e) (w 0x69c0c882c107aa 0x2bc08e84e1013e 0xdfc06b807f084a 0x263203fc01b01f6))) (q (q (w 0x2be36586ef17aa 0x6c40e88b7b1021 0x26405783d5023b 0xdfc1a4818f8f9a) (w 0xbcc6b48d9c835f 0x6bc44c819105da 0x2424483801b01ae 0x2264270818e835f)) (q (w 0x3ec484801b06fe 0x6a0c7c07f01ae 0x30ac6ce427787a6 0xd260ea8c2905d6) (w 0x17a209c8570035 0x158447284130236 0x5040da86b111ea 0x204413b83490f9a)))) (q (q (q (w 0x6bc485818f084a 0xdfc03f88cb1212 0xe5203fc01b01f6 0x25ca07dc5dd0e0e) (w 0x8ac566411b8c0e 0x172c13a8aa50012 0xbb433e85230a9e 0x162c22083d305e6)) (q (w 0x345a0c7c5dd072a 0x1bac04f85731876 0x6be37889ed136e 0x117c2e582530552) (w 0x356429886430ab6 0xbcc176867d0cf2 0xe540c783d30582 0x35c04f81b10bba))) (q (q (w 0xd2624184ba84ef 0x364c4a2875b0ae6 0x225c241870e8827 0x297c20987c3100a) (w 0x27c0d8898b0ac2 0x7440ea827701ae 0x9de00d807f0f9e 0x364c209c85f1009)) (q (w 0x7440d8873889b3 0x7546f080d7013e 0x9dc4c5801b0f9e 0x14c467c897884ef) (w 0x251452d875b0ae6 0x63c03144e18d96 0x2f5415540638bba 0xed41cd83990422))))) (q (q (q (q (w 0x20ec48280631222 0x204444c887f1192 0x63e2d185fe80c7 0x10142e585cf0b3e) (w 0x2cec2198253041e 0x31ac5ab82a90556 0x1bbc031890b1276 0x1b1c36589cb14b6)) (q (w 0x20443e6811d02c6 0x75404f82771132 0x1fc3e781b103a2 0x268a031c01b01ae) (w 0x35645298e1f1766 0xe540ea83d10b16 0xe0c1c285dd01f6 0x7545cf40fb8882))) (q (q (w 0x297c4da8d928423 0x229213bc98b0ac2 0x13e643984f78c9e 0x1784308847704ee) (w 0x7440d8809f0e02 0x18c07d80d707ae 0x34b207dc01b00fe 0x3ec1768d590236)) (q (w 0x1fc0318383070a 0x6a07dca130036 0x15f4322411b828a 0x158474341458cf2) (w 0x7443a48a1284ef 0x35c08d83d70362 0x25a208dc01b01f6 0x1bea22fc67908be)))) (q (q (q (w 0xbac6ac8d2d0b1e 0xa4c0a285c88a93 0x46c2a482fb0536 0x1fc03183850706) (w 0x1d520a2c0fb0036 0x13e459281710182 0x3a2c2b08e870a6e 0x35c04f82c11316)) (q (w 0x38bc21981451426 0x3ec1c1854905f6 0x46c00d8063070a 0x35845f0406380fe) (w 0xd8c13480c18632 0xe141c18e8d1a42 0xd8a07dcdfb07a6 0x1c3a08dcd591a3a))) (q (q (w 0x27c0ca8e870692 0xf540d88e8d1426 0x6c06b8211084a 0x309c68e86ac828b) (w 0x195441a42119ab2 0x8442a4c5610693 0x152408d45eb8fc2 0x5141c18c390bd6)) (q (w 0x1fc07d82f305da 0x358207dc0630036 0x20841348e2f0a5a 0xf541e981d505f6) (w 0x18c00d807f084a 0x286418c414581f6 0x37ec38082690536 0x1fc03181450706)))))) (q (q (q (q (q (w 0xe0c06045498036 0x14b45f040c184d2 0x208413483190182 0x5141c185490e02) (w 0x306031801b00fe 0x2ae20a2c1d51851 0xe8c73182530b9e 0x13840d5815d1cfa)) (q (w 0x152636d87668633 0x378418c8a5f0ae6 0x128459d4319813e 0x242c3e68a4d18d6) (w 0xf540d884250632 0x8fc74683d30582 0xe140a283d30492 0x35c03180fb0182))) (q (q (w 0x6d440840638036 0x2ce408b81e68183 0x310a07dc35706aa 0x19e218cc3591b1e) (w 0x12862ee8e730852 0x6be04f81af0555 0x20441da87871b25 0x6bc44c8a4d1222)) (q (w 0x12820d7c09f14be 0x117c33e44a185da 0x128417d829b1c5e 0xd6417e820f035e) (w 0x35c2b1811f1a96 0x7540d8842500fe 0xdfc1e982c107aa 0x1bc20d7c01b00c6)))) (q (q (q (w 0x83c152847713e6 0x172c1aa8253154a 0x148c2a788630666 0x19e42c58d590a62) (w 0x35c2ee83950cfa 0x110416083d50362 0x2942152c3d305da 0xd5c1aa8101041e)) (q (w 0x27c1e982c10362 0x18c1bf80d707aa 0xc2401f43958036 0x94c2e68d5908bf) (w 0xbb42b082c10552 0x6b436586ef088e 0xc64080809f0362 0x111e0ea837f06b2))) (q (q (w 0x2f9c250c7b31129 0x17ae4f689b70356 0x27c2f586f10555 0xe54223820f13e2) (w 0x6c42128441054a 0x75404f83d30582 0x1fc031837f07aa 0x6bc2b080d70036)) (q (w 0x27c6f08470854b 0x1f321cac73d03aa 0x27b41ca8899023a 0xc6410782ab0de2) (w 0x39ac21983e501f6 0xbec149829b1c5e 0xb0404f81af054a 0xf5421283d303aa))))) (q (q (q (q (w 0x18c1bf807f01ae 0x358471740fb8036 0x352c182811b04d2 0x372c524411b8ac6) (w 0x2ce45018101041e 0x17a08ec35706aa 0xc146ad883513b2 0x20842968e2e835f)) (q (w 0x46c2b0811d035e 0xf541e981b10582 0x1fc07d8a59084a 0x3ee00d806306fe) (w 0x18c07d8bad0ac5 0x80c12b831a8237 0xdfc2b0821f0f6e 0x6c03f80630236))) (q (q (w 0x2954476407f81f6 0x296c3ad86010aea 0x27c0d686cb128a 0x2f1208dc0d71bc2) (w 0x173c08d883d0306 0x2392013c563004e 0x9c02f80d70336 0x47443383590202)) (q (w 0x6c416082f3047e 0x10945d683d507a6 0x1edc0a2807f14b2 0xdfc07d82030402) (w 0x330200dc01b00c6 0x612013c2070c7e 0x1f9a02fc3a11406 0x1512031c1c5037e)))) (q (q (q (w 0x1f9203fc9d91aa2 0x159a07dc7ed090e 0x46e31f86430af6 0x46c14685d31911) (w 0x173c2ee85e90bce 0x46e4ed867d0cf6 0x66e443864f1261 0xbac17883791a79)) (q (w 0x6be0e983d707aa 0x5c009800d1071 0x1ee417587de802f 0xd5a152c1c3037e) (w 0x35ac1d08a031a82 0xc661e983d503ae 0xc6e0df81b90fb9 0xf541e982f703ad))) (q (q (w 0x11064ec8146872b 0x2b9a064c9190191 0x1fe2223ce3f0902 0x193449845678c9a) (w 0x2ba22ffc4470bd7 0x1f9404f848102c6 0x17fc321c7dd0fea 0x1a6e2508d008bff)) (q (w 0x35ac1ab8d450239 0x24208ec3d30582 0xf4c0eb82eb05e2 0x246150801b07aa) (w 0x17fe150801b0bfd 0x34f423b82ed1c91 0x17fc04f864d091a 0x123454d8524891b))))))) (q (q (q (q (q (q (w 0xa8400d8ce50ac6 0x1236048837906fa 0x17fe2928311007d 0x15d4298848100e9) (w 0x6ac4a2875b0ae2 0x20d404f85ff0942 0xde41be8ce5091a 0xa8400d85630122)) (q (w 0x27c683810a80eb 0x43c0eb40918ac2 0x1c3c657410b9466 0x32b44a5809f0902) (w 0x5740858091021f 0x6c738836318de 0x1d42b08e730542 0x25e2048c37d06f2))) (q (q (w 0x1d6c2b885750902 0x158404f84d9128a 0x14c46a88d9a8217 0x13644a2875b0ae2) (w 0x1584739810b013e 0x34f47298bb88217 0x1fcc6e487b8891b 0x120c4a5848d0a0e)) (q (w 0x19bc3878af908ee 0x289c3ad8caf0a72 0x27c26c86c7128a 0x6c048810b195a) (w 0xde403a85610542 0x25e42b8409186fa 0x2514270875b0902 0x43c2b0809f09b2)))) (q (q (q (w 0xe541e983190582 0x158473982a10036 0x6c18d809100ea 0xb2c30040758542) (w 0x193452d88ed0f92 0x2466f085750ec2 0x2440e9864d10d1 0x24c2048c67d0b9e)) (q (w 0x33943fc88f1088e 0xa8400d8ce50122 0x34f432688348123 0x19f404885e90217) (w 0xa842b185530b8a 0x27440e98de08123 0x1ae46ad807f021f 0x15c42ba85310cfa))) (q (q (w 0x27c0d589450eb6 0x1fe738815d13b2 0x1ae41a7857f09e1 0x14c4202867d0cf6) (w 0x27642408af908e6 0x35440cc8a32891b 0x1386356839e89b3 0x12344a584d90a96)) (q (w 0x1b2c4a2873b0eb6 0x1fc279809f0356 0x6c4ec8e7102ba 0x1fe1be83790542) (w 0x15c42ba8531021d 0x12360e98c2c821f 0x13663e184870f95 0xaac2d381df18cd))))) (q (q (q (q (w 0x23f20efc2cb0c06 0x22922bfc8a1090e 0x15fc0ef890102e2 0x41403483dd09b2) (w 0x6b40d584710206 0x1b3c5108a5b01f6 0x1d9c3ad876113c2 0x6c246810f1bc2)) (q (w 0x5a087c09f0542 0x1b3c243801791f2 0x32424085750ece 0x2442b0810f1912) (w 0x17a41768a8a821f 0x46a0efc1fb091a 0x2a743ad85710a62 0x5c4c186c7128a))) (q (q (w 0x43c0ef820d1912 0x43e0488561013e 0x121c08dc5071149 0x24aa0fdccaf01f6) (w 0x26bc1eec7f30a0e 0x11c457c84390a62 0x12340ef8de11296 0x1f7c2838d3c8aff)) (q (w 0x251439d875b0afe 0x32bc04f81fb0d96 0x2442b0807f021e 0x6c19e837906fa) (w 0xaaa03fc0750542 0x2464f086cf0dc6 0x77c14d8de10891 0x15ec277859a821f)))) (q (q (q (w 0x181c199863f06ae 0x77e33e867b19a6 0x120c3ec85070f71 0x3a2224c5710ae6) (w 0x1104224853103be 0x43c150801b05f6 0xf4c1ea81d30ece 0x19f461f894a81d3)) (q (w 0x37842ba85730a62 0x1d9c3c980e905e6 0x74c160809f0122 0x6c03f83d507a6) (w 0xa9203ac0750542 0xf541eb837906fa 0x6c03a807f8362 0x13bc2cf40758542))) (q (q (w 0x2a8c2af40e986b2 0x1b3c354812e821f 0x223c41088b6825f 0x158445789830872) (w 0x6ac23888ad02ba 0x1d6c3678a211c7e 0x6c1c741df8ece 0x223a220c2a105f7)) (q (w 0x260c45d810113be 0x1d9c367864b035a 0x11dc2408aa88abf 0x169e2b088ac8aff) (w 0x157c36788af1c7e 0x141c2bf85750ece 0x914120824d117a 0xa8400d80630fce)))))) (q (q (q (q (q (w 0x17164c1888e8abf 0x22bc3b386470d9e 0x14c42a985070ae2 0x110419b867b117a) (w 0x18c04f87e70abe 0x1106150801b00ea 0x15d42ffc5071179 0x27c3f3866703be)) (q (w 0xa8400d807500c6 0x2c8c2e288ae8c0f 0x6ac456815d0ac2 0x18fc50545c59c7e) (w 0x17fc2b885310cf6 0x1f9c2e289450eb6 0x6c03a8063013e 0x25b444746478542))) (q (q (w 0x22bc1078983055a 0x4040ae856106b2 0x38fc0d681ab115a 0x15fa353c9e10d9e) (w 0x22e43e282f50b5e 0x18c2ba84810906 0x1a9c3b385ff0036 0x110430386471922)) (q (w 0x1d4031809f0fce 0x169a220c2a10036 0x169e2ba88af09f6 0x1f9c333870f03be) (w 0x77e150801b00c6 0x12f671f8c3b0979 0xbd42bf824f011d 0x120424188b90f8a)))) (q (q (q (w 0x1c3c2d3408f88ee 0x1d6c3238c91011e 0x7640ef84bd128a 0x27c0318441100e) (w 0xa8400d80750fce 0x1f6432687c880eb 0x77e69888e2811f 0x1382220cde10ae9)) (q (w 0x8b225ec9d91ab6 0xa5c1f6422d8fa2 0x11c05643ed97c2 0x1a743998083080e) (w 0x10d433f868b0f86 0x4140b7827f091a 0x224423884730206 0x6b40d58c891052))) (q (q (w 0x1b3c0c68487013e 0x1d6c51087670d52 0x13642468c888aff 0x1b3c2bf8483090e) (w 0x214a2bfc5130ece 0x120c7338537091a 0x169e28985750ae2 0x1d9c2bf86cf01f5)) (q (w 0xa8400d85a701f7 0x12343dc457f8a26 0x2dbc2bf46078fbe 0x6c07d457f8a26) (w 0x24e207dc5130542 0x1f7a323c7fb0a0e 0xde424681af0a0e 0x199c07d84488ccf))))) (q (q (q (q (w 0x15fc27e86470a6e 0x3ee1bc82a10036 0x104a27ec49b0ecd 0x1b3c28984fd013e) (w 0x297c2b884138ece 0x1b3c0fd44fd8a26 0x144c1da86730f6a 0x46c3f241fb995a)) (q (w 0x11dc438894a8237 0x11242b98af90b9e 0x6c08d841303f6 0xa8400d86470542) (w 0x7ee27e851314be 0x20c05640fb81f6 0x1a7420383eb008e 0x2fbc33f84730e66))) (q (q (w 0x5a40b681050906 0x6ac0d684d907d7 0x5c04f827f091a 0x6c41b87ed118a) (w 0x1aa4367818d0542 0x104e3ad8a210ece 0x6ac0d683eb0f91 0x20d404f827f091a)) (q (w 0x15843f588331182 0x634150801b0826 0x28843b386a90d9e 0x12343e543eb8eb6) (w 0x12343e44413802e 0x104e2098561106a 0xfac4fc8561112d 0xfae20984830aea)))) (q (q (q (w 0x1b3c3268e3f0ff1 0x6bc3ec44d98ece 0x15d40d7c4830c9a 0xde407d83eb09b2) (w 0x32ba1f5c2a10036 0x1a6a27ecce50ac2 0x23ca2bfc6eb0ac2 0x1a6e52f85611bda)) (q (w 0x15c43b386cf0afd 0x13f426c869d8d36 0x207226cc2a10036 0x19344ee86a78a8e) (w 0x13642b886b989b6 0x3ec27e83eb0d3a 0xf5a07dc2a10036 0xde407d81b1054a))) (q (q (w 0x24207dc2a10036 0xa963b38091813e 0x15d42b885371a29 0x112226cc2a507d7) (w 0x136432382a50a6e 0xb0426cc2a10036 0x1b6e16082a48d3b 0x120c3e585610f91)) (q (w 0xf540e981af0dc7 0xa8400d84fd0aea 0x1a7436d83d50362 0xf4c1ea81b103a6) (w 0x151c40c41af81f6 0x15c432184471266 0xa8400d84db19ca 0x32468288188c87)))))))) (q (q (q (q (w 0x1b1c4998c711142 0x190c34d857f15f2 0x24616080908aff 0xbac0fd86db0afd) (w 0x6c40d7839503ae 0x6c07d83d507a6 0x136427e40fb8542 0x11020d7c2a10036)) (q (w 0xbc417981af054a 0xf541e981b10582 0x1f4207dc0fb06fa 0x5fc59181470906) (w 0x6be37184db0ac6 0xbb40d784fd0ae9 0x6bc27e8440835f 0x6be150801b03ae))) (q (q (w 0x15d408e84811231 0x6bc27e83d305ee 0xf5407d82a10036 0x14dc323411d87a6) (w 0x6c0d7c3eb0892 0x2be448c41fb8542 0x74c17b8aa70632 0x6c08e851303f6)) (q (w 0xf4c1ea80fb0542 0x7ee69085fc823b 0xe840fd82ed1719 0x136c5f3856302fe) (w 0x11dc1bc84410dc6 0xbdc06441fb8aea 0x104c1eb8447054b 0x6c0e9848d0c0e)))) (q (q (w 0xa9218cc0ab0542 0x1a9c49c42a585d6 0xc6435c869a85d7 0x6c27e857103f6) (w 0x4741bc80fb0542 0x15c42d38aa683f7 0x30d46a18e7a8633 0x2f7c14b829d14f6)) (q (w 0x1e34690861106c6 0x15cc4a582a508ee 0xc643338aa715f2 0x6c0fd8513035e) (w 0x4741bc80fb0542 0x23b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1026919682631073927),(9,1026919682631073931),(11,981883686357368922),(13,1425561),(18,2535548817783202240660741470552093),(19,1139544312495554741),(26,109412682498185),(31,1982678),(37,7158178974896976445586),(39,117660630597718),(47,981887535050621074),(48,122108185952827929656680482),(49,105563317608481),(50,1012735900393173226457181380626),(58,1139511317548761135),(62,481938492549734414),(63,869295343597789217),(64,133606502391883),(71,14362476560),(72,15975709130781100466208),(83,11678122127),(84,1062978719844090060),(87,86747548829283254440157198),(91,71334740848004539675189385),(96,85768349687825),(97,102266796187706),(100,1080962878159519856),(101,37782510941179011878092822),(103,58654213782778251633642296189116481565),(106,119859250946183),(107,1425454),(109,127242468005662085500534803),(111,990879889489027212),(116,1044953323399471270),(121,212523165492200682788326650029407069528578917757329434),(125,9298028310144559620143),(133,117659825176744),(134,599229478014840648822615654546),(135,626464154967882281907512410129),(136,1094492919233421465),(137,1288077325875019802),(141,837753100084912186),(142,871585957104810898716172345376),(151,1072082975572320985731284738062),(160,1080963428250927248),(162,106114214731921),(163,8412544060560386654376),(165,86447494099196842124509198),(190,1135024766727962710),(195,119859250954395),(196,256735418551492640),(199,13577853039093062697008),(200,106115154444441),(202,12215091228),(205,16107618416),(211,85771571437601),(215,106394769969726831695978528),(228,36574175493945280184918033),(239,14631485530),(243,873790146729820294),(244,873792345753075846),(245,873796743799586950),(246,124804368777350),(252,14905419600110310195234),(254,873793445264703622),(255,873797843311214726),(262,107214464712872),(264,8670951598329846628490),(265,14020088509750865256508),(266,1324087979945549830),(268,792729753027223687),(277,819750800968704134),(278,810742502202146832),(281,1139544312226996437),(285,794777152332065934835735330830),(298,73450914538226897512505494),(299,8966176083395300630662),(301,1139544862251368629),(302,10994520702001000833034),(303,10994736881380184383498),(314,837765199746654346),(315,14429896794),(316,1053937981860438154),(317,1053944578930204810),(318,1053944579064422538),(324,37782510927659966457446429),(325,14020088496554242351149),(326,1053941280395296874),(328,7017998479299053705291418459914246),(339,68612701957576669935296554),(347,833262149740863630),(373,1134992876058189917),(380,128657490968651),(381,864792845361725608),(384,76473450488747293545136322),(385,36272091640008663909163026),(395,837769598330101906),(397,85772108308513),(399,8412526040113757782044),(401,8855301942176215605295),(403,76473229028716674622398602),(404,15168118953),(406,517249969341432039186687935647780430217282),(413,1080989270062866647),(416,3948017612969488916494),(417,9298212975316300472413),(420,963869287847886903),(435,9003105606937009922230),(437,105563317280823),(452,105565532897432),(454,101717040799896),(458,1085473625417679000),(477,1085497268139008167),(484,9003105606937009897652),(494,1053925882802741337),(496,23757406307),(502,133606435012781),(503,14794739153262386675778),(515,1468220762355195910),(519,132504641470609),(526,824254950418882710),(527,132506990485703),(529,15168250022),(530,106115221397657),(531,132505715417264),(532,1103507265045233832),(533,132504641470601),(543,1558304301049856011),(545,1085496717980950733),(546,9335147005764091469994),(548,12987192454206232166432),(549,119860459298954),(550,128657491845258),(552,109417121781592357268709450),(553,517249969260297448407461202620828797698114),(554,8929061902373466046633),(555,2515288693821595332952751874785324),(556,6491118844266153468700924303376398),(557,1292586425544015904),(559,117660026577075),(560,601709891823448838970495361158),(562,15906709713),(564,8154384215269987958920),(565,1135039063398908045),(566,601711705507272119049388408992),(567,1504261105521393734),(579,1288079525166833696),(580,68915671624575129729958038),(581,126039482375448200147902523),(582,106114483200145),(584,72846488359770441405571136),(587,9298253513215471616168),(588,16107839632),(589,1950108670390296608),(591,58035339130936131205513280),(592,963872585308356635),(594,12470512451469814947858),(597,1099011914909573335),(599,1094498968963268755),(600,995413179554291858),(601,995398333932773533),(605,12214992912),(606,9334894775044746346664),(607,100065759207481),(609,1085473625216540847),(610,133605831155925),(612,133605831123122),(623,2515266397298923014271456770277404),(624,8412557569709867106472),(625,1288077326948761614),(634,101167351906350),(635,12482723895),(636,12483739706),(638,83569394008153),(639,1026919682966642856),(641,864776896872185889),(644,7158165463545855164550),(647,1139544311555875029),(656,11142315338119512449041),(658,9335038892431845507240),(659,124256626532487),(670,981870489063325789),(672,123314123386407213708361757),(674,9335079442970366541992),(676,13024243515560695169038),(677,1026919683100868776),(678,8412710713539151020189),(679,9335079443522806939842),(686,138553297944732),(687,475424894657012694805924667406),(691,10201260056),(692,297137347420929252496962289698),(693,127556637876393),(695,11806353092076122865689),(700,23757471843),(701,16242262243),(704,11585037213481465954351),(722,7084252339178893434944),(724,7627077364375599745621268613234728),(725,1621361843598065704),(729,131957033337000),(731,117660630065216),(736,37783211944482009621430304),(738,5801244570934497584254659554648078),(745,13355929156955450859567),(746,1441253597462929440),(747,1491059),(748,124259176595599),(749,73146875104243433854066857),(751,8892398125847945052354),(753,1288061931168702478),(757,16107044951),(759,1135039063399416012),(760,1135039063399415980),(761,1080994218401956012),(762,76171219020335037466517712),(763,1135039063399170220),(765,4169450606599229603872),(767,864744460742295577),(770,96768768532615),(782,4612203982417885093917),(793,309521584144376938896866738210),(794,1139544311555645621),(796,837769598330101899),(797,13724936103172250435636),(802,134706416681140),(803,1134990677303369817),(804,138554908508340),(811,1819520227806462006),(814,37783396411922745173442592),(818,7708187196958688130282974519984208),(823,1558304301452582941),(831,14351864145614343323654),(832,1860046026913366058),(833,14499438098204019736582),(834,1825580289944514897476308764278790),(835,1115127105272613118710286232465629873531076614),(836,14942159955973048975366),(837,15089733908562725388294),(838,15089887040847405711394),(839,3449143),(840,3023169),(841,1932144301874741280),(842,3547451),(843,37783101309053563839332412),(845,1134992874514653270),(847,481938492549881885),(848,32342381650910975959195695),(849,3350797),(850,3481873),(852,3547409),(853,14499591230488700059682),(854,1026919682631098536),(855,3350805),(856,4169446095848414093329),(858,3449113),(859,3547417),(862,1094498968359362743),(863,3416349),(864,76473450448196202784989341),(865,3547421),(866,3023135),(870,1292559484488826894),(871,3547423),(872,14647165183078376472610),(873,14794739135668052885538),(874,14499591248083033849922),(875,2434171432993476226266909538533430),(876,3187043),(878,3186983),(880,13355929156955920621615),(882,3186987),(883,163425616307353245215308726278),(884,3350827),(887,3481903),(889,34155991687194967395319822),(891,3350833),(892,282280554095039643588122443794),(894,106114617442449),(895,2629943),(896,106115288629401),(898,3383611),(900,8966090515553142882451),(903,3579078221848356560910),(904,3350845),(905,1089951383434608754),(911,3547457),(912,3187015),(914,3219811),(915,14351864159359312551942),(916,1139544311555612853),(917,14942313105852063088706),(918,15052993570294320398402),(919,1080944184179867760),(922,32342160285461448380203034),(923,4169450593403546238990),(925,3481935),(928,282280555275775397087943393298),(930,68915671611059932532801622),(933,626470506330030850226552897681),(934,2842945),(935,2842911),(937,3514715),(939,29319808829428677921341469),(940,80273610948728),(945,34155991763778153507848224),(946,1053922586415644778),(948,53332219740177),(949,2842959),(950,8966171564952132108460),(954,8966180598542350631106),(955,37783396483989137116569680),(956,267427390867211961919565250574),(960,3579082725447983906838),(961,626471715551038917278355177638),(965,8633913992245169733770),(966,1085495067505336465),(967,1734183115005916004366),(968,1099011914909311157),(970,3416435),(972,297140974714950986839901093940),(973,6899915550115562381482),(974,837771247530205330),(975,968374537145409671),(976,1558304301049856026),(977,3449209),(978,1085489020191482032),(979,3948017612971300880406),(980,1053937981860438171),(982,1715933586945441880),(983,109411771653769707727052827),(987,100616656593031),(990,34156139261156903793066016),(991,7933050312382290796692),(995,190767415115790),(1007,810742502202212376),(1008,129205166907531),(1012,869294795721539736),(1023,3948017612969488891921),(1024,1135039063264878779),(1040,129205167038618),(1041,1855536378965262368),(1043,819735405792378934),(1045,837749804301860922),(1047,864771402066083904),(1048,133605831188693),(1052,981864992377716826),(1054,80273610948704),(1055,1032536902406527520764768780347),(1057,360328654267564046),(1059,333304857480085518),(1063,1292583126337929242),(1065,1135006073687965820),(1067,106115154313369),(1070,1292601818639646749),(1073,134702322532448),(1074,1139543212648169673),(1075,1094477526137757862),(1085,37783396411922745173213213),(1136,1134987379708313724),(1140,1053944579064004651),(1181,783705507583754289),(1182,212947450041573385342862573574),(1183,16913424579),(1184,1504264404458881094),(1185,1026942225639678146),(1186,3383583),(1187,2629919),(1189,131951596798041),(1190,1288079525166710806),(1192,1292568830941724704),(1193,133603213631515),(1194,133606435258566),(1195,8412692696941886718105),(1196,3383599),(1197,1585320401054597185),(1198,2892063),(1199,3579064711049474392078),(1200,100617260703894),(1202,100615380738099),(1203,1080989270062727366),(1205,12987588757779301236768),(1206,12550619179),(1208,828762948495417479),(1209,1044959370579132584),(1210,309519165923712734181814820878),(1211,11806425149669892284448),(1212,8855419025868775497821),(1213,4516311994377647635237340834997019526157156358),(1214,792347517355601883927392223264),(1216,15839617219),(1217,1288079525166710798),(1218,10551974509357860085774),(1219,8929061901822569136274),(1220,1491031),(1221,1753270),(1222,11142315338119512449038),(1223,12886081569),(1224,8965991420966902775942),(1225,1058470721632542810),(1227,1135040711928258738),(1229,574470071142725062103885766746),(1231,1288082823433101326),(1233,76472970747285193159450795),(1234,37781330205425513064038426),(1235,37782510824073876493189162),(1236,1139543212648366288),(1237,127558516924591),(1238,2398346971950310670350),(1239,139103993299117),(1240,11806479192865622130720),(1242,1292586425543950368),(1243,3514721),(1244,2892097),(1245,309514329630138468605683433504),(1246,29319845686888028321480733),(1247,1085473625417785504),(1248,102815948292235),(1249,3121473),(1250,3383643),(1251,2892123),(1253,3416379),(1254,2580767),(1255,3121499),(1256,1139531664957218976),(1257,100617126535338),(1258,29319845722916825407553568),(1259,623995229164649726271867469996),(1260,2072805),(1262,16913186940),(1263,1094477526070509718),(1264,3547439),(1265,792729753295634571),(1266,106114617548960),(1268,100617260753046),(1269,3416445),(1270,3514655),(1271,8117346603139205382289),(1272,1753184),(1274,14315123807345938333762),(1275,9334921798841869369497),(1276,14362820666),(1277,102816082608267),(1278,58639802166859630468505734),(1279,869297544769192109),(1280,16309330098),(1281,12550815883),(1283,1058448728581857446),(1285,16241918016),(1286,12885426231),(1287,12886392896),(1288,786487),(1289,1491040),(1291,132504104665263),(1292,133606502391978),(1293,19647258394225192422604814),(1294,100617126535310),(1295,1085473625350725774),(1296,3383631),(1297,3579064711052293046286),(1299,3416411),(1300,133606435078322),(1301,2744607),(1302,360326455244308494),(1303,1139543210634641553),(1304,132504440135849),(1305,132504104575136),(1308,127556637876399),(1309,100617059385486),(1310,1134992872366907451),(1311,8929061886975671803965),(1312,9298212941231439749181),(1313,1597606),(1314,2398328957551801188366),(1315,36269877760486248263516184),(1316,783706608773414958),(1317,116560246309013),(1319,16309330130),(1323,788225053955334286),(1325,3481969),(1326,11806479192865622065184),(1327,138553096110173),(1328,3383659),(1329,94905289007684416478355482),(1331,105565532897453),(1332,37783211921949166198521888),(1333,1135037413930401964),(1334,102816753819802),(1335,1855518784631537696),(1336,19647258443769736931311642),(1337,1094477526070542490),(1338,2028404384168011861222355525255174),(1339,7708108003858232444792497196466208),(1340,455616342022563348727372857480),(1341,119857237680263),(1342,1982551),(1343,1000285777286411091199117246489),(1345,13288415331),(1346,1288079525166710801),(1348,129207784136843),(1349,1085497266260017296),(1350,129207784038539),(1352,842273746773524627),(1354,3481963),(1355,32342381569829139229523994),(1356,96218677321870),(1358,3416427),(1359,132504104657065),(1360,788222854663643278),(1362,132506990543049),(1366,1099011913835569335),(1367,14020088508102268911676),(1368,13577366650333239574576),(1369,105565532823704),(1370,1135026960918650973),(1371,1058442130840731787),(1373,8855464100354869321928),(1374,1589803657770450970),(1375,13577348635934797078569),(1376,133603213631642),(1377,123617277192009961460531234),(1378,869290945081884715),(1379,27808651491856697866321945),(1380,37781330205426611501801486),(1381,247615514018863101733507317766),(1383,134156727967954),(1384,1292566082363932698),(1385,11806479192865420607517),(1386,1080989270062727239),(1387,132506990420137),(1388,4169401060405654667278),(1389,13356005721448725102666),(1390,1558304301117038621),(1391,34156102444244245569650720),(1392,3948044635120968810538),(1393,72846340898429289400500397),(1394,134702725243050),(1395,1292586425275514912),(1396,3579064711049474424846),(1397,11806461178467179560985),(1398,1288061931168702486),(1399,12765709902292852490266),(1400,1562802403186245664),(1401,29319845736440270149648410),(1402,1099011914909311159),(1404,1585329197751697440),(1405,3579064711049474424854),(1406,1657386792527921249),(1407,1504329830031294478),(1409,132506319249577),(1411,98832748210268439733944326),(1412,1855597951952060448),(1414,227054520418318),(1415,1558314197728321565),(1416,37783101309060161311834200),(1417,968376736504135827),(1418,1135040711928479954),(1419,9298253517066983866578),(1420,1562802403186180128),(1421,824256049930616982),(1423,124257230577833),(1425,102816619602074),(1426,1558296054712582203),(1427,3579082725450802528273),(1428,53332488568849),(1430,15237573616967099367498),(1431,128106058088617),(1432,139102986543277),(1433,1589821252104175642),(1434,157232310468625),(1435,183631797157902),(1436,101167352135815),(1439,1630433372470599754),(1440,132506990280785),(1441,9003105606939157643476),(1442,9298253504421391925426),(1445,133606435135689),(1446,7121276478999942758446),(1447,1032515441575152628765896966170),(1448,134702725242923),(1449,601696894431942857068534497430),(1450,360328654267564049),(1451,508947441970790417),(1452,157239759601690),(1453,139104395952333),(1454,4169432588352093552672),(1455,708170618142866597620922712078),(1456,1288059731944095769),(1457,2974049),(1460,4169450606598088638534),(1462,1932097572362125344),(1464,9298253519816232632522),(1465,7158129430352400441490),(1466,2271899778577775247328590166507564),(1470,13577366650333239771233),(1471,34155991687204313848217632),(1472,1558314196654506013),(1473,106115154288793),(1474,1094507216374522057),(1476,8670987639222433071242),(1477,132506319397062),(1479,139104597401773),(1480,1085496716772614289),(1481,132506319511753),(1483,1558361479949549659),(1484,1589832798117167152),(1485,9335079443521531822237),(1486,9335115476166841483421),(1487,132504104468625),(1488,12323893262000872570952),(1489,2398328957002045374481),(1490,157240296472590),(1491,995415378108162204),(1492,123616834470152191827386402),(1493,100616656593046),(1494,118209782292633),(1495,157240564908046),(1497,132506990485680),(1498,106115221397649),(1499,1950108670390173718),(1501,190767012429838),(1502,3394610777814538043406),(1503,1099011913835520147),(1504,12987052816778589241376),(1505,1080989270062866630),(1507,1139544312159592629),(1508,8965991420965225054342),(1509,27808651491857247890653210),(1511,139104530170037),(1512,2974031),(1513,139104596926637),(1515,134156727967922),(1516,131957033476273),(1517,12765583798204147130397),(1518,7158165463547868733606),(1519,130304678666394),(1520,133606435012778),(1521,869290946491195534),(1522,1558304301117038618),(1524,309519165923712737481087778833),(1525,4464548965583463874585),(1528,11806479223652350337056),(1529,114859759342597481028821024),(1530,117269494144196338226946082),(1531,14942272563556993163270),(1532,13429788193594314203180),(1533,11806208973589042167833),(1534,122105197422654854925770786),(1535,819754099772031030),(1536,12550824023),(1537,9664618512),(1539,29319808829438021958082586),(1540,792729752825897095),(1541,436899197540065297),(1542,8892272008013733568687),(1543,1085463728873414798),(1544,129205167055002),(1545,29319845736440270015774779),(1546,8892380107049778143374),(1547,1085463729074946190),(1548,1085463728604979342),(1549,12953452577),(1550,127558516859049),(1552,1630361895557619754),(1553,29319845736440270149992480),(1554,133603213615274),(1555,1058470171877130378),(1558,106114483224721),(1559,133603213394067),(1560,139102986313901),(1561,96768768688297),(1565,1288079523354746894),(1568,114912589840528),(1569,873796744135131270),(1570,8966135548799832473746),(1571,16616688737389691836617105506075492358),(1572,101167352111254),(1573,7158124910807975280774),(1574,1085495065357689003),(1575,1017922379652120710),(1576,8338896705749735817350),(1579,1139544860774793372),(1582,132504104665261),(1583,15167774855),(1584,8707800053779794886714),(1588,1657386792259026961),(1589,79172421288017),(1590,4169401058205691543566),(1593,12987070831177165439005),(1594,19647110851798349490888718),(1595,1085496717980573866),(1596,1504264404458881038),(1597,8929021365024385925136),(1598,8929251051358054056050),(1599,8412584591307564245134),(1600,73147133340642768407642226),(1601,564559297937638673671957897362),(1603,8412526042313250930856),(1604,837768498281513018),(1605,873801143859667114),(1606,873801143859667117),(1607,134156727574675),(1608,864790096045736000),(1609,824256600088977543),(1610,9298244509318241452204),(1611,105565532872871),(1612,124259176595590),(1613,133606435258534),(1614,101716571013289),(1616,6862977020473640075402),(1617,1139539913509134509),(1618,1139539913509036205),(1619,102816753819818),(1620,1585329197751664672),(1621,14295900304),(1622,702645111263797276),(1623,981868288160776281),(1624,837755298839748666),(1625,227054520451086),(1626,9335137971074227364009),(1628,1504261105521393678),(1629,626470204061704963775727493272),(1630,1585320401054203921),(1631,869294795453210776),(1632,1139544862251368620),(1633,8670987648018593210506),(1634,9335115476167445512386),(1635,1085496717980590253),(1636,134702725243019),(1637,130303873360038),(1638,12952412193),(1639,70729023428980979902275750),(1640,1053944579802652841),(1641,139104396075228),(1643,96768768688143),(1644,8892357580805304238225),(1645,131957033476264),(1647,2842927),(1648,1135040711928217778),(1650,14362542169),(1651,869295345208991904),(1652,869295345141883040),(1653,1135035757280059467),(1654,106115221545133),(1655,96768768655499),(1656,65289927187896921448718471),(1657,128104850071694),(1658,8375632554165831827623),(1659,7158178969947227742342),(1662,65288783476248604570755208),(1663,157233317150742),(1665,238047421792282),(1666,8458220421365709024671167666167834),(1668,76473598022154291630325941),(1669,73146875099735434166681735),(1670,37783211921949165929889821),(1672,1634859997224173600),(1673,106115154485424),(1674,1134986279256858705),(1676,8744810635517526139046),(1677,1058471821681836236),(1679,15772459226),(1680,16175112368),(1681,101167351849095),(1682,13356005721448725102634),(1683,842269349196734606),(1684,7158129430351393734795),(1685,131956563312806),(1686,8707921672960638042284),(1687,102816082534539),(1689,101167352135855),(1690,1094475876803190959),(1691,9298240006267967209642),(1692,4624869764775942602002249773301894),(1694,98967590600824),(1695,16242098272),(1696,981870491076845706),(1697,1049431082355728518),(1698,102816283811987),(1699,1053945129088696492),(1702,9298253512116429856951),(1703,1860045476083662862),(1704,139104395952301),(1705,1139543762806407341),(1706,130304678707373),(1707,68915892971991566296105094),(1708,124806650757288),(1709,8412557571359201657000),(1710,564559297457987292910505246854),(1711,106115221545129),(1714,123615100178949695544115210),(1715,130869614444426742494085140),(1718,133603213631658),(1719,1094477526137757831),(1721,139104463192244),(1722,127557778587783),(1723,1932106369059192864),(1724,824254950485901447),(1725,9335142504363957059761),(1726,9298240006267967250602),(1727,309519165923789298674753200160),(1728,968375087236792467),(1729,8412557571909225906326),(1731,1017931175812210822),(1732,8375664084311025746090),(1733,120409946644614),(1734,828762948898177171),(1736,119857236893723),(1737,10552519480646496944142),(1738,119853948862539),(1739,56221544654215406439940154),(1742,98967590600800),(1744,1982646),(1745,942176),(1746,1982560),(1748,837755298705260571),(1749,963872585039691799),(1750,100953939833753197487767566),(1751,9663946777),(1754,16241336416),(1755,32342123247851515010088977),(1756,1364644019581943840),(1758,4169401060402902859798),(1759,183623408468015),(1760,8117409660680814100507),(1761,11806425149670160719904),(1762,7932973744041330139274),(1763,9335115457474271305909),(1765,216198623187435542),(1766,130304410247341),(1767,869297544769151130),(1768,122408351372412926619615298),(1769,11806461196059701379097),(1770,12885614656),(1772,123315045737123898500644930),(1773,1288112512663248928),(1774,1058470171944239243),(1775,6863017558368784269427),(1776,131951059804241),(1777,1080988167128268942),(1779,102816284008587),(1780,1504251209648308238),(1785,68916594056362102688456841),(1786,96216797290539),(1787,96768768655375),(1788,106115020071065),(1790,70729023428980979902259366),(1791,673463561068343382183501725703),(1796,32342160285446053204017169),(1800,3579082725447983906833),(1802,72846193342493847952310448),(1803,109420847483397865002721327),(1805,132506990485670),(1806,950361788171845811),(1807,1139543212648169648),(1809,1292559484488859662),(1810,97025262704697099954913339),(1811,1094503916429951110),(1812,170157800778040553344717729201773397532706),(1814,1558304301117038651),(1816,11585037196439035723823),(1817,873799495061995695),(1819,1058446529558601901),(1820,1085496715094909101),(1821,139104060121269),(1823,1288077325338148889),(1825,824254950418817166),(1826,1876083),(1831,8892357563211104788625),(1835,16617195810013112862227187352484405254),(1837,15369650290),(1839,1089970077414260850),(1842,2398346971401226027025),(1843,9298140877039728304144),(1844,134702188167317),(1849,139103590629532),(1852,9298239962829606625341),(1855,34155733486830477442932768),(1856,9664126992),(1859,14631223386),(1860,1135026965079400541),(1861,16912924796)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2082397 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1222048c09107a5 0x3534080864b123a 0x7ee6ac8d3d035a 0x184423b8b370b41) (w 0xc44149857b1a56 0xe8c5ef8821069a 0x7ec5d78a210742 0x2441bc875b0d9e)) (q (w 0x27c07d811d0ece 0x4765d783a28123 0x6c27e85490ae9 0x3a42b141fb8542) (w 0x27c6f081fb0a26 0xbc4179823f0492 0x2441be83d30582 0xa8400d807f01f6))) (q (q (w 0x14dc22d848680ff 0x3a63258e5e8123 0x3ee17881d307b1 0x15cc0fdc4811295) (w 0x6fc3dc42a58ae2 0xdf44df43198386 0xfae24b8c7c86c7 0x227a209c5eb11d9)) (q (w 0x37540be44418afa 0x14dc457817d8ac2 0x17144a2875b0ae2 0x18c45f87e7013e) (w 0xa8400d807500fe 0x1d403f87e70bfe 0x22ba223c2a10036 0x223c45f817d0122)))) (q (q (q (w 0x246150801b00c6 0x120c45c8b910f89 0x15cc57c88b708ee 0x2514513875b17ca) (w 0x5c429b84870d8e 0x13ec4568561115e 0x22fc44787e70122 0x246150801b00c6)) (q (w 0x1fc04884471921 0xfb445b409180ea 0x2c8a0bec4330872 0x151c457880702fe) (w 0x116c71f44478a6e 0x1f9c2b088ad09f6 0x116e150801b00c6 0x25143ad85ff0ae1))) (q (q (w 0x111c04f85c509b3 0x1fc03187e7117e 0x111e150801b00ea 0x22b42a4cc010741) (w 0x22bc403856102fe 0x15fe45f85370a8e 0xaa4156822f0429 0x1a0c1d186df04a6)) (q (w 0x344082815d02de 0x278436781ad0356 0x20b419e85710ece 0x18c2bf88af1152) (w 0x1fc150801b0fce 0x1d3c5f245a780ea 0x5742f5c1ab0b8b 0x12445c88bdf116e))))) (q (q (q (q (w 0x11dc24188b90f8a 0x11c2248c57315f2 0x1a2c565872d08f2 0x6ac068810502de) (w 0x1d6c3678a21035a 0x140428284910ece 0x116c457809f0b4e 0x18c2238c910afe)) (q (w 0x20b4150801b0fce 0x1d403f88b31152 0x135407e40918122 0x37520cec19d0342) (w 0x121a223c07500fe 0x1584457853709b2 0x22fc0318447115a 0x223c150801b0fce))) (q (q (w 0x2d7a22dc07500fe 0x22d42b887670d9e 0x17fc45f88af0a6e 0x22b42b0809f0abe) (w 0x1fc3f38063088e 0x804150801b00ea 0x2e7a03ac45b0122 0xf0c03a407f83a6)) (q (w 0x111e1038d528123 0x115222dc03713bd 0xa640d144558406 0x32bc65e429987a6) (w 0x6be22481af1cce 0x275a0a5c14b1205 0x240a248c3790a96 0x156226ac8a702e2)))) (q (q (q (w 0x5c43e144d988c6 0x48409181ec8abf 0x169e0748d3c8aff 0x20722fec4830fad) (w 0x213448f8939004a 0x24ba2ffc8a511b6 0x27c63646078c96 0x229c12c892c8c87)) (q (w 0x11561be84548ccf 0x1a7604f848112bd 0x24c2353c58d0b35 0x192c49846078c0e) (w 0x1d6c2418cb28d73 0x8340068d5c8db7 0x10e432146e38026 0x1bae5e98cc08c87))) (q (q (w 0x3252376ccb1112d 0x80417986fb8b5e 0x20140b288968e0f 0x1c6e32587f88e1b) (w 0x17fa391c09f0551 0x1cd2399c81d0372 0x2534407473582e2 0x205418f473995da)) (q (w 0x1cf61398508863f 0x205a3a4caaf11f9 0x6ba3bdc80f0ba6 0x93c6a147878eb6) (w 0x11ae14e846a8f67 0x2702191c2a10645 0x8244d147bb82f6 0x1f460738d448f9f)))))) (q (q (q (q (q (w 0x15a2193c7bb064d 0x161c5ba45698b0a 0x7960f286328b0b 0x1e0a22bc58708ad) (w 0x7045d146338b22 0x6d60da86b08f07 0x1b02012c1b90049 0x6ec09746b18412)) (q (w 0x11462da8450825f 0x38520f2c58903c9 0x71c14445b59a42 0x1b060dc870e8513) (w 0x1ab2387c48308e1 0x59c60347d5852e 0x20261788ce68fe3 0x242240ac37907a9))) (q (q (w 0x2444f8481b8ba2 0x20d60848aec905b 0x2cb2425c3e70c51 0xa4c25e48598872) (w 0x12f640a8d6d07ae 0x34aa42dc217140d 0x2004645485f844a 0x290c719480184de)) (q (w 0x21ae06b8869844a 0x169a215c42b00b1 0x20546ac45a786fa 0x21c616c82df10be) (w 0x3060d380c10f99 0xf5a0d3c82d01ad 0x15c2416c0d705ce 0x21c41eb48778a6e)))) (q (q (q (w 0x22560d9881090e3 0x243a466ccad1021 0x59c5f245ff8bfe 0x176e10185da919f) (w 0x38ca46fc0911b49 0x15fa471c37d05be 0x244487492599de 0x253e40a8d9c9293)) (q (w 0x1b3c6ed49639466 0x25be1bf83d892d3 0x20143e180951875 0x20c458a497f912e) (w 0x1b7c0018214932b 0xe0f186ab0df2 0xc2c185870dc1 0xab41438321045e))) (q (q (w 0x9644c685810736 0x272c54e86ef0007 0x78e0b886c70d96 0x18aa117c2fd0b01) (w 0x19e46ac858f0a96 0x333c15c4321971e 0x161e16f83d88b07 0x2f9236fcced0a95)) (q (w 0x59c29c8af9138e 0x4841a88d968dc3 0x237c06b46f98246 0x26760f184869333) (w 0xdf425e49a1813e 0x20541eb83d51af6 0x26ce2468d9c9347 0x27c0d981e31b25))))) (q (q (q (q (w 0x26fe1878d8083c7 0x49c00c80e519ed 0xd54157839e824f 0x270613086ac855f) (w 0x320a157cd5b055d 0xd54719830f060a 0x85c67749c9844a 0x276e1898d8093af)) (q (w 0x18b24f3cd770e39 0x353428449f389a6 0x261a502c93f03da 0x11ba077c35b01de) (w 0x5e424f4a078902 0x25da24fc1b9100e 0x1d8c3b386610e3e 0x1204330c2c90aea))) (q (q (w 0x180c34889768ec7 0x1a46164865f0cc6 0x282607b81cf02a1 0x18b250ac2711bb9) (w 0x16944574a25894e 0x140e0e285028b4b 0x20ba24fc1c5093d 0xeb45f54a35838a)) (q (w 0x29362a9881c946f 0x11ba257c313095d 0xebc32e476b8ed6 0x275e17189d694a3) (w 0x294e17182170571 0x19ea52acbf11c51 0x3b43174a598666 0x20c42ac4a6581d6)))) (q (q (q (w 0x22d60e288b49503 0x1c2c1e589650731 0x9144e049658e3a 0x20124e0c2bd057e) (w 0x9b41d34a87877e 0x2a4e31e8a24951f 0x278e63f89e30025 0x2a6e18984ad0c5d)) (q (w 0x2a8e2c6858f0c15 0x259a353c6a71785 0x1ef2553c3f107c6 0x6462247bd8b9e) (w 0x3a2a554c3e907ce 0x2f92555c195076a 0xdac43a476b8ed6 0x24b45f2890286d7))) (q (q (w 0x1d263a488fa9573 0x1b4a566cd190c21 0xa042c48743046a 0x12e42528a5d17e6) (w 0x23ea140c3cb0ce2 0x1c5412c8945090e 0x35a2c4c3cd134a 0x1e9c41c46d3813e)) (q (w 0x1d0e08081230eca 0x24c04f8be301ad 0x269632789208ecb 0x146a576c64f1255) (w 0x25343a78af782e2 0x1f4c24189ba9603 0x1362582c909116e 0x2bb444244d99956))))))) (q (q (q (q (q (q (w 0x2c2e655855895db 0x24243f78d95158d 0x2a143e94ac790fe 0x1d6c36789c51c5a) (w 0x3a1c56384490ece 0xc646d787ee950b 0x2c7608387a68633 0x22da590c1c5141d)) (q (w 0x22ba595c909038a 0x5c43b54b2d838a 0x2cde0de87ee8ed7 0xebc59289cf155d) (w 0x242c47a89091b2a 0x1d4c4b24b3b9162 0x2b1406b47538202 0x260c24385bd0126))) (q (q (w 0x2d5c3678a950f9a 0x2c940b887550ea2 0x23d44848d950ba2 0x27145f249659216) (w 0x1eac557819a958b 0x6dc4074b3d938a 0x201c0d987e6968f 0x2d7e0de87dc9693)) (q (w 0x10e40b383b51795 0x22bc1d7874896cb 0x1eb647e87ad0e93 0x1d6c5b3c9c51c59) (w 0x34c1404b6b8ae2 0x253457b83af0736 0x2dac42088b702e2 0x1b3c34a89c513d6)))) (q (q (q (w 0x1d9c3ad875d0e3e 0x120460942818ae2 0x2cac21c81c51172 0x23f2140c7ad0502) (w 0x1ebc5f24b6b9c5a 0x1ebe53089c50872 0x209a5b7c097133d 0x9645b24b758c9e)) (q (w 0x9641d78e6496cb 0x2dde47d88af0f96 0x27c53189cd1b25 0x1d3c59249cd9b22) (w 0x16223a7c4391306 0x1f4c0b883af058e 0x2ddc04f874f116e 0x298e2c58d1a8b13))) (q (q (w 0x2dde1fb83f90ab1 0x120c04c86db0ae5 0x16264c785888133 0x19743638b350fb1) (w 0x5c41d78a130916 0x1b6e4c78a0f1d0e 0x122c17cc2f91649 0x297438a8717138a)) (q (w 0x1b6e29886da8e2f 0x1c525bcc9c51649 0xb0452e8b0516ce 0xe442988225159a) (w 0x162406b84d9131e 0x1ffa2c4c6db0a62 0x162445b87c502e2 0x29da2c4c98f0a62))))) (q (q (q (q (w 0x1d9c3ae871f13d6 0x1f2c1d784830ae6 0x263c2c488f5115e 0x24aa2c4c53109b2) (w 0x284c32e87ab158a 0x18440b885cf0ce6 0xebc29887170582 0xe64349870a8e2f)) (q (w 0x134c31682fd02e2 0x11dc2318559098e 0x1a4e1d785310e2e 0x121c484848b0d8d) (w 0x2b32385c6151342 0x1c2c06b82e9044a 0x7a238bc33d0722 0xae467784f10076))) (q (q (w 0x38cc112834f057a 0x1c2c18980d705d2 0x156426384d30c5a 0x1a4c19e871708c6) (w 0x197448046938b12 0x14c41d7869311ea 0x19b432d832c8d27 0x11f417486110b9e)) (q (w 0x15c406b847708f2 0x1d6c3d584870ae6 0x2f943aa89c50d9e 0x22a445888b702e2) (w 0x14c434988b3115e 0x7a2196c5890c2a 0x1a4e1ad80a30626 0x89415e82b919de)))) (q (q (q (w 0x131c2ac470b823e 0x173c308862d08c6 0x19cc17482fd0c62 0x1eac06b83990ce2) (w 0x1d544e282590d2a 0x5c421c8be51796 0xcb42c485311656 0x1c2c5074717875e)) (q (w 0xd1c001470b85d2 0x27c2c08bbd1153 0x22dc30a870b01ae 0x10e4458817100c6) (w 0x2a543aa869513c2 0x22dc0b88be50ea2 0xcb42c487170a62 0x162459688f48b13))) (q (q (w 0x119c540432d865a 0x38422c4c7750afa 0xbbc00b470b8906 0x118c3d242ef85ea) (w 0xcb62c4832c8e2f 0x284c3d3875317c9 0x2c2a3a9c1711212 0xf5c38b8acd03a6)) (q (w 0x35c173855d044a 0x15dc4ca47a58122 0x35c0498a1e932b 0x1b3c24389831426) (w 0x5c44848be50eaa 0x32ac05a8a32943f 0x2b3415e85590922 0x1f02248c7171c66)))))) (q (q (q (q (q (w 0x1fc3ec4a7780fe 0x894690849080ff 0x29dc04880d705ce 0x287c385807f0c9e) (w 0x5c42ae83910a62 0x258c50944918e0e 0x29dc048882c92c7 0x258c0e1807f0c9e)) (q (w 0x157438384910362 0x148406b407f865a 0xb0417b82e70f9a 0x1fe2c4807e8923) (w 0x23d41c887a51d0d 0x1fe196807f0b12 0x35c1748a1d1d15 0x1b3c0a584870126))) (q (q (w 0x1f6c1c88ab90eaa 0x5c445f81c50e16 0x162429889111206 0x1e94745432d80fe) (w 0x1fc2c489110722 0x2cf4716407f865a 0x1d744b5432d95da 0x2cec24581c50cba)) (q (w 0xa02290c531075e 0x22dc24085d10eee 0x148445888b9117a 0x148630a853109b6) (w 0x1ec452d865f16f9 0x1d2448088fb0f5a 0x14c429088f511fa 0x3334558452180fe)))) (q (q (q (w 0x1ebc3ad87890ae6 0x2bb419684810ba2 0xa92196ca130336 0x1d6c43881b103a2) (w 0x2dac04889c501ae 0x2a542e947779216 0x2c94438875101ae 0x174e21c89650362)) (q (w 0x2c423d2cb790f55 0x1e9433686590cb6 0xcb43bb85d10ba6 0x10542b445d38872) (w 0xecc5be8ab10472 0x1d445578a5b0762 0x1204592876b0f4a 0x174c487884d1262))) (q (q (w 0x1c2c3e942398872 0x35c43881b103a6 0x8e4484809102e2 0x1fc298855d065a) (w 0x25c58642398a42 0x2be43e584050eb6 0x16cc0d881d31472 0x24406b88e310e2)) (q (w 0x2ddc47a84811d0e 0x148411c88fd0aba 0x8e62c4807f0a62 0x16e45be84051505) (w 0x28845308a5b08de 0x174424087ab0f62 0x1e72196c439155e 0x273c5f243b181ce))))) (q (q (q (q (w 0x272c41f4415955e 0x18aa2e9c6c70a43 0x1d542bb8695045e 0x5c421c8be50d42) (w 0x6fc0838dbc845f 0x71458c8b248cb3 0x24b43b5c4390cb7 0x14c448885890902)) (q (w 0x8e449988bf1206 0x37e4429477780fe 0x1f6c3fd89e5028a 0x25c0d881bf01ae) (w 0x1d6c2388af9013e 0x10e43a889c50e76 0x1204481892d1572 0x157448881710b12))) (q (q (w 0x8e448189330eee 0x2d7a03fc53100fe 0xa0459d4145836e 0xa0640d890a8473) (w 0x1b6a3bbc48111f9 0xba416e8d590222 0x136c11c85b51462 0x139c27986150a62)) (q (w 0x144400d8a4f1286 0x13342728b1516ee 0xe142c3423980fe 0x37e44f28d590b0f) (w 0x162411c46db83a2 0x144458a801b0db6 0x13345bb84e50aba 0x10e456d423980fe)))) (q (q (q (w 0x1e9624388f48f3b 0x1eb60e28af11649 0x2444481892d0872 0x13cc2988589117e) (w 0x2c5211cc23900fe 0x1444272801b0db6 0x1fc2668b770aba 0x233c576407f8472)) (q (w 0x8e64e28e87032a 0x162c102858d12e5 0x2bb43708a128f5f 0x19823d8c19b032a) (w 0x1b8445c46918d22 0x1fe2370c8b7100e 0xeb4537481b8c9e 0x6545078239097e))) (q (q (w 0x20441d68752907f 0x28dc3f947539162 0x27145f288171256 0x2042438c2a50eb6) (w 0x140e28188b1036e 0x1cd40498df50799 0xeb403e87150036 0x283c5768239107e)) (q (w 0x103c3e74239832a 0x1cd656682b9190e 0x47c11282e9083a 0x2fac3f9801b0222) (w 0x205c49587d3075a 0x175456647cf8722 0x11dc624871f044a 0x196c080875501ae)))))))) (q (q (q (q (q (q (q (w 0x10e43d38be51342 0x1c2c1c886150f9e 0x30622eac33d02e2 0x1f406b8093044a) (w 0x22dc40387c500ea 0x1d4c38582390baa 0x5c403f8e730a62 0x188c6e686788473)) (q (w 0x89442f8d5906b6 0x6c088811f083a 0x175443886e08bab 0x14c411c87530f62) (w 0x103a11cc17100fe 0x25a427846e185d2 0x2bcc2b8849d0ece 0x189c2d0475382e2))) (q (q (w 0x1024278822506b6 0x1e9c4d0810101ae 0x284c4848b9b0c9e 0x18542988907121e) (w 0x2e4c59f8aa48f9f 0x11dc54a8aa31736 0x10e45f2865b0ea2 0x5c42988a0f15da)) (q (w 0x6c4d083dc8cb7 0x16b43a98a3901ae 0xf7619e86150812 0x163452784eb0b35) (w 0xf7432d483f8b16 0x1daa1eec7cf0a62 0x66c5078aed0902 0x21044898aca8cb7)))) (q (q (q (w 0x2c9404e84b701a6 0x1e044c18af717ca 0x1d6c24086cf138a 0x1754152894b0ece) (w 0xf740b887530cb6 0x20fc5cd84110812 0x1fc11c87cf0a62 0x1dae1748bb287bb)) (q (w 0x3de07b811902a5 0x1fbc2ea86e10035 0x284c4588b9b037a 0x21c6281898f120e) (w 0x6c37085d50cb5 0x21c445a80631736 0x14c41ee898f0a06 0xbbc39a43dd80fe))) (q (q (w 0x44447c85d5044a 0x3a1c00d811f083a 0x1c2c5f587cb0fda 0xe444078d91075a) (w 0xab2177c8f51202 0x96404f84fd1b72 0x167c06b801b041e 0x9c1c7465b9472)) (q (w 0x198416080d71c66 0x23f427e848116ba 0x168c2d685b10baa 0x2e6c74384090cb6) (w 0x23d447d8b2d05de 0xf7447c8901115e 0x2eca1eec07f0a62 0x143c2ad46618bba))))) (q (q (q (q (w 0x1b863ba857d08ce 0x1ca4509473580fe 0x108c4aa82431b3a 0x1dd42be84090bca) (w 0x1cd45cd872980fe 0x21c61ee807f120e 0x23f2467c3f7174d 0x271452d8af715fa)) (q (w 0x55c152875b0ec2 0x1274276854b0662 0x90c64b85a3085e 0x108c4aa8acf0c56) (w 0x10242e785e50cea 0x14c43ba857d170a 0x155c53185550806 0x1fc1ee88710e6a))) (q (q (w 0x1e040fd8752885f 0x5c408084ef023e 0x1d4e31f8d5883f7 0xf223b5c5dd0ed5) (w 0x175433a836719fa 0x15c3b587750afa 0x100c43880630036 0x140c2ab855514c6)) (q (w 0xf7421781b1131e 0x23d202bc07f0722 0x3672117c909045e 0xc7c00b828d00fa) (w 0x2b5c38b82ed013e 0xc7e3d88e86851b 0xf7657b81711775 0x82c10285910641)))) (q (q (q (w 0x166468c860c8643 0xc5c07384f10b26 0x156c4188a930986 0x652217c2e70e2e) (w 0x15565098aed0d3e 0x19d431f828d0ab5 0x1554743428d8c7a 0xe44217876b81ae)) (q (w 0x30400d8a84885f 0x156c38b82f705ce 0x15c298842f098e 0x10be03f86e100fe) (w 0x284c0ca81b90f61 0x10bc39a88719d0e 0x12744e28af6885f 0x2b1c224862d0eb6))) (q (q (w 0x74c0e8863f0986 0xf5c65a8c870362 0xb9c50b8d210d62 0x1fc02b842f0a62) (w 0x19d431644498722 0x49411580e715ae 0x1024278859f007a 0x2e6c489c01b0b5a)) (q (w 0x22a41ee4965949e 0x2bb42c08171013e 0x1d444f08695152a 0x259424e8af70eaa) (w 0x1854298844901ae 0x3a1c217805700fe 0x6c437e831887bb 0x1c022c0c2a50893)))))) (q (q (q (q (q (w 0x16040e8842513ca 0x10e459289c50eb6 0x1d6a454ca1315da 0x2bb46f0809f1a9e) (w 0x6c40e98ac7054a 0x22a406b801b0fd2 0x14c41ee8e87004e 0xf7603f8057085e)) (q (w 0x19e417982ed0ea5 0x19862ee86610152 0x166c52d85a315f9 0x15f420487610b9e) (w 0x284c0cd85810eea 0x19d41b347538a62 0x1d4c36d84250152 0x298c5cd86610722))) (q (q (w 0x50236dc07f0aae 0xd9c1e483d3176a 0x1b6c3ba857d0cea 0x298c5cd86610722) (w 0x10bc1ee807f0aae 0x3314566414180ae 0x238c112854b1996 0x344c38b855b1526)) (q (w 0xf764678e7305ce 0x35c1468091045d 0x1fc1c8853107ba 0xa3604888f4845f) (w 0x8be03f86e1045d 0x1b3c11287651b25 0x6d43aa87cd07bb 0x2424408890b05f2)))) (q (q (q (w 0x1b6e63f8a1c885f 0x1d9c3678d930126 0x9c224842f054a 0xd5a217c5311ce6) (w 0xdfc088841d0dbe 0xf743e546df823e 0xa946c887690ece 0x10bc47a84fd0636)) (q (w 0xf7673985310dbe 0x23d440881e30fdd 0x35c00d80751212 0xcf41e1861507ba) (w 0x15c03f822f0dc2 0x1ac464341e38282 0x2a7c1738d131a42 0x1f3c0d88962845f))) (q (q (w 0x35c54f83c300ea 0x15c0f18141045e 0x19845cd43dd80fe 0xa32217c55714c6) (w 0x8bc06b842f07ba 0x78c0a0805700fe 0x7ec20484f0845f 0x2bdc24e8a4f1736)) (q (w 0x1f3c2c0875b138a 0x5045c185310892 0x1fc117805703c6 0x1a5454a800283f7) (w 0x27c3aa875113c2 0x1d448482f902e2 0x185429881fb01ae 0x50419e80570786))))) (q (q (q (q (w 0x7ee0e986fc8007 0xa362be88e310bd 0xa3406b80750e51 0xf0c0018a631736) (w 0x1fc0a081e30aae 0x24f2001c22f00ae 0x11cc0b68169020a 0x1f2c04b8b35035a)) (q (w 0x1d6c0fd86cf1442 0x6fc20880d70ece 0x2e6c04884810ada 0x23d447e84fd0fda) (w 0xc462883711f2 0x5040f18b83045e 0x1fc02b853109b6 0xb04153859e8007))) (q (q (w 0x16d421684211726 0x10e43d789431736 0x15e06b8aed04b2 0x1a0c2bc81e10b7d) (w 0x1cc40ba81730e4a 0x2e845f283db0052 0x28844e28a611282 0x120456c856d0eb6)) (q (w 0xa6576819b0872 0x39fc06b8a391d0d 0x1fc37082388283 0x1cd417741738a06) (w 0x14c42818173115e 0x28e406b417380fe 0x284c19e89a102eb 0x6f45a581e39212)))) (q (q (q (w 0x10b430a88b10fde 0x8e625f83ce845f 0x8fc6ac8309141e 0xa6c314862d0b3e) (w 0x16d430582c10cea 0x5d2153ca4f1286 0x136c1538029090e 0x1c7c21684110c2a)) (q (w 0x18c2b887670d9e 0x155c4ab822f09e6 0x139452781731736 0x14c403f800309ce) (w 0x1fc0b98b9b1696 0x8be00184e5149e 0xb042da814111f9 0xdd43b3871f079e))) (q (q (w 0x23d459687ed0ae2 0x10b41178901115e 0x5cc2ab8b9b12ae 0x13942738a4f1286) (w 0xc279807f0a62 0x1c5c173801a8283 0x1334467855b0a22 0x12420b9c1410006)) (q (w 0x100c21382f919be 0x5cc2ab89071212 0x50400184cd0a62 0x1b7c00d422f80fe) (w 0x133446785111426 0xa9e0018141120e 0x6c418c88091365 0x10840138a1303c6))))))) (q (q (q (q (q (q (w 0xa9c5cd850d085a 0xc30a822f120e 0x1b840f1c07f0282 0x2d2c5cd422f80fe) (w 0x78c483822f054f 0x21c20f1c07f0006 0xffc0b9801b0dbe 0x1334467855b0a22)) (q (w 0x15a0b9c1410006 0x109c17380d700ea 0x27645cd81e30786 0xc0b9807f0282) (w 0xa630a802880af 0x15c014807502e9 0x2e6c208842d0842 0x14c426d817313b2))) (q (q (w 0x5041e1800309e6 0x1cd4014c1e300fe 0x15c19082a680af 0xa6001807f0052) (w 0x144400d86df1d0d 0x23e40a084cd119e 0x3a1a02bc0290006 0x10843f681bf0cb6)) (q (w 0x155c5cd8957085a 0x23d429888fb00ae 0xa403f800311f2 0x15c15386e080af) (w 0xc03f802911f2 0xa671980d68007 0x15e1f983f50ab5 0x1d0c27884f30f59)))) (q (q (q (w 0xf9c00788ab146a 0x232c00c801507c6 0x1fe46388d10872 0x94c2c082e713a5) (w 0x2445c1839d01ae 0x271403f86950eb6 0x171c4688be50eaa 0x15c49f86751196)) (q (w 0x18bc31482fd02e2 0xf9c1f288c71552 0x14c41c8800307d2 0x15e0b28e088007) (w 0x1fe44f88050f86 0x1fb20a0c1451691 0x2b74496417386ea 0x21744bf4175903e))) (q (q (w 0x78e44b88a7100a 0x146421c8b81102d 0x226421c8098845f 0xa9e44f80d70f86) (w 0xbbe18582610a95 0xbe60cc84b30746 0x10e4190c483164d 0xbe444f87c31132)) (q (w 0x136455185f50b5e 0x1bea1c8c1b10a62 0xc241c743dd8402 0xf7417c84f91c66) (w 0x100c26384d30c5a 0x73c1748d210e2e 0x2f221f9cb770722 0xc1f944219a5e))))) (q (q (q (q (w 0x28c400643f38aba 0x1084130830b081a 0x23e444b83a30742 0x15740cc800307e6) (w 0x10b600d81dc87e7 0x6ac5fe810517ed 0x1c7c36783cf19fe 0xdd41dc85710ece)) (q (w 0x1f94452865d0236 0x2244447809f1132 0x1c8a248c8291136 0x8e4266c71512b2) (w 0x27ca26cc1b10582 0x136438b8403098e 0x284a1d2c3a504a6 0x33fc4a284d99046))) (q (q (w 0x2d42ca80410202 0x18342068477017e 0x1eec5ef89910c22 0xf74201854b1062) (w 0xe941858e4f0e2e 0x6c429887af141e 0x2b040e780d70332 0x14c421681cf0922)) (q (w 0x2ddc0cc81b10006 0x2fe1f980d70aba 0x2fc44b8ac11d0d 0x2fe2ae81990006) (w 0x2fc4538ac11d15 0x2fe2ae80030332 0xaf467786f90d25 0xba41128e330572)))) (q (q (q (w 0xc843e184f9074b 0x227c21c88990a62 0xc4478899038a 0xc8421c8aec87e7) (w 0xe82190ca130976 0xc82177c3a305de 0x9b46c4442d8a62 0x47c6a68a051566)) (q (w 0x1e7c1ad88670242 0x10b42b6c311044a 0x89c604442d87e6 0x5e40f48b728b03) (w 0xba42c0842102f6 0x15741f9842d0b6b 0x10b42da898e885b 0x3a1a1f9c55d07e6))) (q (q (w 0xfcc00188970ada 0xa9e29882a687e7 0xc441d0815d0ffd 0x10b648487cd0642) (w 0x1c2c0d585c50fa5 0x10b4190809f12a6 0xc29882a701ae 0x6c24842a787e6)) (q (w 0x229c1f980d70a62 0x22413c442d8006 0x6c0ce4491810a 0xe841d1830b0922) (w 0x2bb42f5815d185e 0xa9c29880d7013e 0x15741f9842d017e 0x8a409189de817f)))))) (q (q (q (q (q (w 0x1e40bc81e8854f 0xa9c1f9cd6d1582 0x10b42ae80bf0923 0x225c2488e86817f) (w 0x157400180bf085b 0x223c0e28898817f 0x2fc5908a128b6b 0x157405f85b50922)) (q (w 0xe444f240bf8006 0x130c3838497091a 0x156426384d30c5a 0xc1738d210e2e) (w 0x226404880c28723 0x157405f839101ae 0x30e00188a50006 0x130e6a3830b092d))) (q (q (w 0xf4c0cc8ac10719 0x20fc26182ed1466 0x30c2acc7070036 0x30e2ae80bf0722) (w 0xf5a1c8ca2b133d 0x1c1c2ac82e705f2 0xc061889711f2 0x79205fc55d017e)) (q (w 0x1eac3ce866d157e 0x1d444e28a5b152a 0x10e434b8519077a 0x19945be40c38ba2) (w 0x29844db87890f56 0x79624085d10efa 0x22640f289950f39 0x228445280c3093a)))) (q (q (q (w 0x14c444f88a7111e 0x313c01e84228187 0xdc67985b285f3 0x103411384f11aea) (w 0x15660bc81ec877b 0x2bb22dacd2f0842 0x189c1cf825315c2 0x15dc2da83bd093a)) (q (w 0xc864c78320877b 0x30c2b685310779 0x35d45ec8580877b 0xc841de85b5044e) (w 0xc8629880c30ada 0xc844188abb1629 0x10e46364321907e 0x66a1decaed0336))) (q (q (w 0x283c03184bf1cfe 0x124406b801b1426 0x30c5bb83210a62 0x30e001855d017e) (w 0x2ac2190c481124d 0x26dc3c48af9078e 0xf1e240877d14c2 0x15b620682270b41)) (q (w 0x26440bc81e9073d 0x171669784210b6b 0xc822acc17b0ab1 0xc8623a84730872) (w 0x16d2140c2811221 0x1eec00945b582f6 0x1fd40838cfe8beb 0x30c216465b910e))))) (q (q (q (q (w 0x1fa2061c55d0006 0xe8c53682670e02 0x10b61ea85b51792 0x9722dac9a51105) (w 0x12b4374882b00ba 0x20c458a856d0ede 0x16f42bb85790506 0x174419681e515b6)) (q (w 0x228445288990872 0x1854298889f114e 0xb7c597425d8542 0x1034113859f0b66) (w 0x13e212ec25d0b8a 0x15e644c80d70122 0x36f43e081070f71 0x10e4509819b0132))) (q (q (w 0x10b40d881d315da 0x15e41f9801b01ae 0xc05f8b7704ba 0x2662ae80c30a62) (w 0xf54122838d0985 0xe346e7442d87ae 0x10b40cc83a304f2 0x24153801b107e)) (q (w 0x2ddc12e85790132 0x30c05f855d0006 0xb7c1298c8a8133 0x35d42bb85b30b76) (w 0x9762e282270ada 0x97443080911d0d 0x17445bb88f503ca 0x225c47d88fd1202)))) (q (q (q (w 0xc29880991206 0x162406180bf0aba 0x131c2698aac8133 0x30e00184f8817f) (w 0x22da0f2c09f0bd5 0x156a12ec8070682 0x9b438b89911526 0x10b660782e90b02)) (q (w 0x1f459480930fb2 0x654327843910de 0x14c45098aed0aaa 0x2642261c0c30132) (w 0x130c74344c799de 0x134e32789008987 0x155657c89c70cdd 0x284c576819b032a))) (q (q (w 0x14c4261850309a6 0x1f0421688548987 0x1f45948093013e 0x10e443f88030a62) (w 0x1554443442d90fa 0x221443a81c7085a 0x130c43e880310fe 0x10b606180990a62)) (q (w 0x10b4261c6e10131 0x134e0e2890e885b 0x341308ccb0889 0x35d42d685b1004e) (w 0x27642e282270ada 0x267c367877e888b 0x10e43fc809f08a2 0x284c7438aed0c9e))))))))) (q (q (q (q (q (q (q (q (w 0x1b3c32d45559726 0x28441528e7f0ece 0x11422aac4bf0aaa 0x15c45c9875b14c2) (w 0x39fc21c8507110e 0x222c43f88850fc6 0x6c25f855510fa 0x27645cd844501ae)) (q (w 0x14c404c80c3085a 0x6c0e28b3688a3 0x27645cd8451088a 0x114604c842d0186) (w 0x255431a85b10421 0x1f8419384090afa 0x30c4ec8b9b08a2 0x10b65078099085a))) (q (q (w 0x114666086eb197d 0x1556256862500bd 0x13622aec09f08e5 0xaf406b855d1442) (w 0x167c23b80b5080a 0x152c2d782410f1a 0x1c5c2ad8a930616 0x14c40d881d707a2)) (q (w 0x13661ca838d13b2 0xf5c3f482e70ed9 0xe361ca838d09b2 0x27041d08093175d) (w 0xe2c13682411322 0xb941e98c8b0b02 0x1dac3f481b113b2 0x75c15287670d9e)))) (q (q (q (w 0x9c3f48a130362 0x30c2168531071a 0x32344fb42418132 0xe5650b82e7071b) (w 0x136616c82df0e89 0x9c26c838d07a5 0x136c120801b072a 0x264061842d13b2)) (q (w 0x9042228b9a8483 0xe3604c80c313b2 0x244c3ea82f3084d 0xc2c31186270cf2) (w 0x27640cc84b30746 0x11b43f443959726 0x9045cd838d072a 0x264061842d13b2))) (q (q (w 0xcec17c84f0871b 0x189431184450812 0x9c22887e90966 0x27641208b9b071a) (w 0x9e04c80c3085a 0x109400d89e513ed 0x30c120802703a2 0x19e2013c099085a)) (q (w 0x9a120c6230b86 0xb7c2a542f98986 0x9bc1cf8c8b0616 0x170c71d433b93b2) (w 0xf543f4838d8c6a 0x1021cac39f0966 0x139427684310486 0x90405486750c52))))) (q (q (q (q (w 0x74c1d18499014e 0x1fa420580530332 0xe5418589910a96 0x10bc4ec8b9b0aae) (w 0xbe4193833b0fc2 0x264061842d004e 0xbe4193833b0036 0x10b40618099004e)) (q (w 0x242c0da87cc804f 0x10647a88111212 0x1d6c57c83a51141 0x1a7c56e80d7138a) (w 0x20140e3889f00fe 0x9c2988899111e 0x1de2029c003112e 0x173c10782c1013e))) (q (q (w 0x167c207857701ae 0x2e4c2d683a5154a 0x2ca43e184930812 0x2c1a03fc899113e) (w 0x2f9428c809b013a 0x28844e28c791742 0x22842408af90eb6 0x20a426d81c500fe)) (q (w 0x227c21c888f1122 0x14c5cd84111132 0xc298889d112e 0x35b2029c0270132) (w 0x1d1203fcac100f2 0x29e16e8d331c76 0x280c1c789db03f9 0x29c00d8dc70e8a)))) (q (q (q (w 0x1c5c30582a70b5e 0x119c231831109b6 0x30e1888b52814f 0x2f2406181210309) (w 0xa9c2ea8dc700fe 0x29c05f855b08ce 0x2fc04c8e730ab6 0x2aca053c02700a6)) (q (w 0x1e7c6b782790036 0x29c1f98d6d00fe 0x14e01380530622 0x168c2fd40a78986) (w 0x25542e788a10236 0x10243ba8b850baa 0xc44c80270132 0x22640e280a71736))) (q (q (w 0x264001889d111e 0xe341c740a780a6 0x35bc4ef8255043a 0x298c1f98d6d0246) (w 0x14c05384c30aae 0x2012029c0270132 0x1d6c4e2866f03f6 0x1f9408d81bf0ae2)) (q (w 0x2ca406b87c30dbe 0x14c421c889900ea 0x227a053c89d0786 0x26444b80a70dc2) (w 0x30e001802700a6 0x35c061842f0519 0x29c44f889900ea 0x2641e18003112e)))))) (q (q (q (q (q (w 0x13c2053c02700a6 0xdfc2cc80c38a22 0x26fc0908a9b1522 0x315c467805f0aaa) (w 0x12f205fc0bf0622 0x2fc25989a306c6 0x29c188809900a6 0x12442614053804e)) (q (w 0x9e01380a700a6 0x5400c86bd16e9 0x23741f483e7001e 0xe00180271126) (w 0x3e32786531269 0xd6c3cf812103d1 0xd7417e8a70804f 0x14e1128c4906b6))) (q (q (w 0x397a01bc0371af1 0xfa44254099848a 0x227c1a08804814f 0x25346d440bf912e) (w 0x25c0d641858352 0x180414785688333 0x8ec4bb41b58c06 0x27c16481890592)) (q (w 0x25c16989ac8313 0x1404282872c838f 0x8ee4a389b0843b 0xb0401442419306) (w 0xb2c014425586ba 0x9541e540298582 0x66212ac3cd1b86 0x83c36783590202)))) (q (q (q (w 0x27c63486f30f26 0x2c7c42d857a851b 0xd6c5598d5b048a 0x3602165c2251892) (w 0x2240ec42f9860e 0x13743a041d9818a 0x6c3fb4307896e 0xa8449a8507064f)) (q (w 0x14d42b9433b921a 0xb6c3eb434188f2 0x2dfc132848f0572 0xcbc45d8e5f038a) (w 0x47c1ac835b06fe 0x198c32f857b0fee 0x24d442f82250a0e 0x222453e88ef121a))) (q (q (w 0x228c605892f001e 0x38cc4e482c118f6 0x35c47185f9123a 0x23fc46c890d0122) (w 0x3c44488bb0ac2 0x99415c4363807e 0xd8c1bc8e5f05b2 0x8944718d2b0af6)) (q (w 0x24406b88d90bf2 0x243400788891176 0x228c29b874e86c7 0x99413089371252) (w 0x1fdc72f81bf088e 0xdfc1bc88ff0126 0x38cc2b082b9057a 0x236401f822511c6))))) (q (q (q (q (w 0x35c1b1892f05ce 0x243400788890122 0x48438943639176 0xe565158c78871b) (w 0x68a1c6c1230719 0x40c34543a5853a 0x102e12285da87e7 0x18c3fb83751489)) (q (w 0x24346248101023e 0x24d401f83630786 0xae41608a3b0126 0x10460078889044a) (w 0x40408f80631489 0xf0c486800f1112 0x197c5b6442586c6 0x123c1e78b7f0e3a))) (q (q (w 0xb6c49787d7039a 0x9141978e5f05ba 0x10441ae842506b6 0x28ec15c80930582) (w 0x24d401f8363121a 0x7360078889044a 0x24da04cc2930131 0xebc208c1a31736)) (q (w 0x3840758423147e 0x228c4c3857b072e 0x24741308265052a 0x734129836311b2) (w 0x2224112835b05fa 0x183c4974397801e 0x170c2ba84770902 0x9343fb857b0a0e)))) (q (q (q (w 0xe5c72f8381163e 0x1c5438e8705136e 0xcbc04c8935121a 0x2224112835906b6) (w 0x24da04cc1cd001e 0x170c20489b1173a 0x15ec51c88a3147e 0xe0458f824d0596)) (q (w 0xfc1e188d9123a 0xd7404c83cb039a 0x3c444822506b2 0x108c20842cb86c6) (w 0x15ec4d880e101d6 0xa544518987147e 0xb2c72f826104ca 0x236448e80990796))) (q (q (w 0xcbc1ae81cd06c6 0x2224112835906b6 0xd8c48681c5001e 0x25c17487d68133) (w 0xb041ba8a4510be 0x1fdc031840b0af6 0x47c136827119de 0x73404c8101071a)) (q (w 0x222401f8935044a 0xd8c1e1890d001e 0x73671181ac8133 0x7144864095812a) (w 0x29f447742cb86c6 0x26419d886c871b 0x26404f886c8677 0x104628086d6872f))))))) (q (q (q (q (q (q (w 0x15cc22785070a0a 0x1042213c4710aea 0xcac5fe44118a0e 0xdd46e98425026e) (w 0x21b41b188490cae 0x1c5436486b50132 0x109c23e84790822 0x1b2c39d89450eb6)) (q (w 0xb2c1cb8101035a 0x136c444811f0fee 0x235c007890d071a 0xdd449a44259236) (w 0x109439584c1026e 0x11f423c84110ae2 0x243446b891b084e 0x47c3fb84db06c6))) (q (q (w 0x1ad40078889071a 0x1d6c365873b0d92 0x4041cb81ad128a 0x8c462342cb8596) (w 0xaa406880670056 0x27840d681ab0556 0x27c118c3250d9e 0x235c48d83cf079a)) (q (w 0x26443683631092 0x24342ba87670e3e 0x4ec20b8048871b 0x4541b683cb0656) (w 0x1c34c8bf50d66 0x138c01680690cfe 0x157423881ab01a2 0xb1c162809f19fe)))) (q (q (q (w 0x1b3c35b8a21071a 0x15d43b3875b0e3e 0x3c42488d71236 0x2644368363121a) (w 0x14cc68885bc805b 0x1e14396843917f2 0x11e423e868b0d0a 0x17422382788093)) (q (w 0x94c156802b0092 0x24dc70f83a31252 0xea41dc83b71146 0x243442488d71236) (w 0x27c01684770bf2 0x5741b182c30582 0x1b3c67f80d113c2 0xab2024c09910da))) (q (q (w 0x27c3448067042a 0x1b3c67f80d113c2 0xe8c451405d8dba 0xac15682530726) (w 0x1245fe8bf500ba 0x212446b891b0796 0xd8c162809f001e 0x1b3c67f89e102ba)) (q (w 0x1972024c09910da 0x103c180405d9bb2 0x247402e89370c22 0x243446b891b11b2) (w 0x4144bd405d86c6 0x1c0c25a805d06ee 0x2ff434686ab0e56 0x222442488d71236))))) (q (q (q (q (w 0xb1416082cb001e 0x34404c886d0586 0x1761b183c506ba 0x12402e836f1269) (w 0xd8c4f086cf19fe 0x21b404f85fd08ee 0xb423c847d0132 0x1cac0304049921a)) (q (w 0x100c2d784b51cbe 0x103c30985e90bce 0x295449b805d8c22 0x1243b38571126a) (w 0x235c48d88d9123a 0x26443683631092 0x11e423e85fd08ee 0x126160890d005a))) (q (q (w 0x246c46c891d00b9 0x21b41b1884911ae 0x16a202ec2c10132 0x1a343b9836f0c6e) (w 0x17449b8dd91ba2 0x212446b891b126a 0xb0c16285f9121a 0x15c41b1809910da)) (q (w 0x1c743d189b700bb 0x17f423b80490e32 0x2434016847908fa 0x1e8c3ad805c8093) (w 0x1240d586c9128a 0x21b404f85fd08ee 0xb423c847d0132 0x385c26f4049921a)))) (q (q (q (w 0x2434346876f0a82 0x8c43bf83250cd6 0x21b41b183cf079a 0x246c46b88490132) (w 0xd8c1b9893480bb 0xeac6c188a280c3 0xf341ae806100ba 0x3c444891d079e)) (q (w 0x21b404f82cb06c6 0x14cc0bb400f8132 0x1a2c35d872d0a82 0x3440158067000e) (w 0x6ac15582a9131a 0x1c544a2895919fe 0x17742f48929001e 0x243442488d71236))) (q (q (w 0x173c04c886d013e 0xac033868a800f 0x6ac15582a901a2 0x27c4a2895919fe) (w 0x2b0c1b88326801f 0x1c541e783cd0057 0x1c49b8dd9001e 0xd8c42488d71236)) (q (w 0x11e423e809910da 0x1e024890d005a 0x264424891b0055 0x37641b183cf079a) (w 0x235c48d867d126e 0x24da015c531121a 0x1c540078dd90cfa 0x246c29880070056)))))) (q (q (q (q (q (w 0x264436884911ae 0x124486802d08fa 0x1c7c11883ce800f 0x1c2b889d50ece) (w 0x235c48d809f0092 0x21b41b1890d1092 0x76406340078132 0x1e19d8006801f)) (q (w 0x24d2015c23d0ad1 0x24bc1b1890d0ec6 0xcec04c886d000e 0xf3c11883cc800f) (w 0x3340d4402d8e3e 0x1162024c103026e 0x1a02ec71f13c2 0x1e4868363038a))) (q (q (w 0x2a62030c0111a51 0x284693406784de 0x31e2bb8ae080d3 0x22c2066c2250b41) (w 0x2d8c3ce407580ea 0x6042b140d195f2 0x4c0068d38822b 0xb746268c1682ef)) (q (w 0x1f346db8908838b 0xa3c142839a83b3 0x8c625f836a842b 0x8f60b8884f1305) (w 0x225a142c0930f15 0x2a2165c739030a 0x3232180c5c708ba 0x33cc2ce432785ba)))) (q (q (q (w 0x295a19dcd2b0bb2 0x31fc15e436b84ca 0xdce38f825486df 0xf4a1bbc37d1abd) (w 0xabe6768377055e 0x5945b0438d8416 0x18242ca82b88727 0xea621c8b28872f)) (q (w 0x16bc30943c58a6e 0x105e37680be8823 0xd140d4815d05dd 0x109638f86cf079e) (w 0x109e13082d91915 0x10b616484cd12ed 0x10be651829b1001 0x1ea2222c48f0ae5))) (q (q (w 0x38ec6538a6d0bba 0xbbc258862c888f 0x113e64782030616 0x22ba1c1c383142d) (w 0x91427f445192fa 0x15d222cc3d707aa 0xcac53a445d89f6 0x4dc11b801f050e)) (q (w 0x6b409c83cf0092 0x1262be8c26803f 0x4de11289df0c0d 0x4e61bd83810191) (w 0xe9a00fc01f0795 0x8de13682b700e6 0x32743028027024d 0xd3c11b824511aa))))) (q (q (q (q (w 0x4e4064813706a2 0x4e61368ca6824f 0x4e465380270825 0xd3c1a888d5024e) (w 0x9841cf4127826e 0x4dc1a781270273 0x181a093c22506aa 0x1cba093c1270622)) (q (w 0x23b2090c1210246 0x22ba090c1210ca2 0x2c944024137968e 0x4dc2284237901e) (w 0x6dc40e4137912e 0x18c45841b7917a 0xd3e5d9854c856f 0xe321a8c85d0725))) (q (q (w 0x9843cd438d86f2 0x26c2228cced05b2 0x9244d444638dfe 0x46c654446d9c3e) (w 0x124e1b28c74891f 0x2ce0ab80b302a9 0x71a258cb990ae5 0xb742a541c78382)) (q (w 0xc1452982b9097b 0xade0de82b6897f 0x84a260c0630fde 0x12fa261c3cd1386) (w 0x134407e44cd84da 0x137627785a089b3 0x39e41e644df9932 0x28ac6df44e39172)))) (q (q (q (w 0x22d4483454199fe 0x3784635890a8a9b 0x9cc54483a28aab 0x1144188899884e7) (w 0x15a618888de8aaf 0x35c1578e451901 0xc1418783110ad2 0x42447242af87a6)) (q (w 0x15a62b08d3e861f 0xaba2bcc26f0b91 0x155c18283110b4e 0xe3410b8146855f) (w 0x20f40488a48871b 0x2ce41ab8a030fa2 0xd544ff838d055e 0x2bd4074438d855e))) (q (q (w 0x82c2c8858b01d3 0xe344ff8921040a 0x3a4490438d855e 0xde42c585910412) (w 0x1382074c38d06fa 0x11461be837908a2 0xde46ce80911699 0x340c3bf44e186fa)) (q (w 0x243467085770b76 0x94c0ae82810c96 0x116404889090362 0xe7c13483790742) (w 0xabc074845109c2 0xc3c3c74557871a 0x83c2cc809309e2 0x3b453289df08d2)))))))) (q (q (q (q (q (q (w 0x75c53d851100b6 0x233c2ad805f1a82 0x35cc33e863d0966 0x94c50185250cf2) (w 0x1fbc0d88293052e 0xde41d0845906fe 0x1144270839f06fa 0x16e1c682af01d2)) (q (w 0x16544ef857f13e1 0x155c3068db519c2 0xa5c501809100b6 0x1144270839f0526) (w 0xe34157837901d2 0x3a422880d71292 0x34ca02dc2af071a 0x3a633c8e3b0666))) (q (q (w 0xa076cced028d 0x2e944f440038ac2 0x24c2d1859d0c46 0x1b3c3d1836f0cd2) (w 0x15c43b3875f044a 0x1124076835d0c62 0x3b41bf800319ca 0x19f429880e90c8a)) (q (w 0x3a64ec83770cf2 0xae45ee898104f5 0xb7c10b837d19de 0x8b40e487de81db) (w 0xb9c172837f0192 0x32664381470582 0x6c42e78de10961 0x205468982e50582)))) (q (q (q (w 0x296429880e9142e 0x6b20e4c37906aa 0x2adc0498de1136a 0x6c40e4892f0242) (w 0xd640808d1305ca 0xccc12d8309102a 0xd5452c8531142e 0x163c064822506f2)) (q (w 0x373407483770b9e 0x20d452640c981d2 0x1d9c36788f10ac6 0x6c402d88a50ae2) (w 0x32429887f913ca 0x19e4322800319ca 0xdfc6e6867d040e 0x4040d440e999da))) (q (q (w 0x1d9c3678c490362 0xb9449887d9088a 0xde468981b1142e 0x3241bb8d3d102a) (w 0x2964699412181d2 0x34f41bc81210a62 0x48606480e906ee 0x32402d88a502e2)) (q (w 0x154c27e810e8393 0x58c090410f9bf2 0x724480810f103a 0xb0417289310fb2) (w 0xde468981b1142e 0x3a41bb8d3d102a 0x32602d80c9114a 0x13f441a895d18e5))))) (q (q (q (q (w 0x6e42b088f10ff2 0x7544b740e99202 0x1c2c3ec82e501d2 0x3a62a381630372) (w 0x205467489e51a79 0x25c084895e821f 0x1f643fc84fd0906 0x43c0d881d303a2)) (q (w 0x158447880e9103a 0x5c438540e99202 0x6c40e987d90243 0x22940748537021e) (w 0x43e064893900b6 0x20740b385370e15 0x32449c80e9021e 0x1f640d8805b114a))) (q (q (w 0x12e430c83028393 0x14dc3f885c101b2 0x1d741a0425b876a 0x187449a8307169e) (w 0xed429b891f01b2 0x359a06cc2fd02ce 0x2f6c58087550256 0x1fe412d850501b2)) (q (w 0x6c40e481d50bfe 0x59c1da8537067a 0x24e4074810f103a 0x72602d88a50192) (w 0x64c1bf812b0ff1 0x1d5408086c306ae 0x4ae0b38bdb1602 0x215c3fc850501b1)))) (q (q (q (w 0x14dc2ff82fd0256 0x229440e8939076a 0x96c55e40d980b6 0xed419e80d918e6) (w 0x229440e81671272 0x20740e481b900b6 0x229449c80e9021e 0x217a06cc0c900b6)) (q (w 0x20544f2882d1ab2 0x3a606b81b119d2 0x2f72087c1210459 0x85c1be85db127e) (w 0x24c50e412185be 0x1b3c087898305ca 0x1f7c28385710ece 0x51c2c689aa821f))) (q (q (w 0x356429b810f06fe 0x43e0908c8910a6 0xf0c3258d3506c5 0x38ca095c37901b2) (w 0x4ac087414785ca 0x35c06480d901d2 0x64408d410f80b6 0x172a095c05b05b2)) (q (w 0x227c21982651b9a 0x59e0b2866f0a3a 0x1f0c1d48e37113d 0xb640b38805091a) (w 0x82410386da82cf 0x1d6c4e281668323 0x229c29b812b0ae2 0x35c08780c901d2)))))) (q (q (q (w 0x3734308412b80b6 0x25143ad857308ee 0x34920b3c2d91306 0x252c32387f304a6) (w 0xfb41bf82b90aee 0x141c719822510be 0x1d6c59285710866 0x1b1c4a28a27153a)) (q (w 0x24fc16c81211306 0x24c0b3864b0132 0x32406c805b0322 0x7444a2878682cf) (w 0x14dc52f814b091a 0x144c064805b02ce 0x4ac1eb81910126 0x35c074810f05b2))) (q (w 0x104c1a7852e81d3 0x189c2df8d250866 0xd6c2bb815d0942 0x23ac5d285d90356) (w 0x43e49f856111e6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,16309264599),(3,1982578),(6,1026919682631073927),(7,515041091276092816812334497928),(9,1026919682631073931),(11,981883686357368922),(13,1425561),(15,29233222134314316329596799643072931738253458063370),(18,309515236545801054768156917789),(19,532372856547274895651708911754),(20,7158165463543639842833),(21,36271648728984866989113378),(22,8782530966338704686193726175051790),(26,109412682498185),(27,824254950485975175),(31,1982678),(32,8855491117550627061856),(36,1094503916698419338),(37,7158178974896976445586),(39,117660630597718),(41,453138950417373309717425946650),(43,3948017612969488916497),(45,12953542839),(46,1072111387911702669827462397966),(47,981887535050621074),(48,873795096478441611),(49,105563317608481),(50,1012735900393173226457181380626),(51,1058448728514699406),(52,842269349196734603),(58,105565397712943),(62,481938492549734414),(63,133603213631627),(64,133606502391883),(71,14362476560),(72,106115153797167),(74,1771099123350495215633),(76,16241778802),(83,16376553667),(84,1062978719844090060),(87,86747548829283254440157198),(89,65288783350142316842197135),(91,71334740848004539675189385),(95,579421831705618373486062075918),(96,10470162465),(97,64987585169639457189724310),(99,8375303745207907532842),(100,1139516820879171681),(101,37782510941179011878092822),(102,124258102993071),(103,58654213782778251633642296189116481565),(104,309519165923793819868781568032),(106,119859250946183),(107,1425454),(108,869295345141481569),(109,127242468005662085500534803),(111,990879889489027212),(116,869295339906752558),(118,71333744638245720944902313),(119,8929174493463661822102),(121,212523165492200682788326650029407069528578917757329434),(123,65289927079803932852248712),(125,869295894494945425),(133,117659825176744),(134,599229478014840648822615654546),(135,148932525991277072480897146343281700535083768856590726262950199310),(136,1094492919233421465),(137,1288077325875019802),(138,117660294799507),(141,837753100084912186),(142,1288132309173927950),(144,9298028310144560259241),(147,1080966727188471920),(151,130869503854043088608698382),(155,96722109214379864847237176),(156,102816284008621),(160,105563586494497),(162,85772108046369),(163,7158205996494740643985),(165,86447494243346117275418638),(185,8043465029807218630713),(186,104581381609606656260014171),(187,68915929865478614002499726),(190,8965982406065160544320),(194,10552375365460568571926),(195,119859250954395),(196,508942495712141344),(199,13577853039093062697008),(200,869295345141915790),(202,12215091228),(204,157232310435857),(205,16107618416),(206,54407565547911714012545164),(211,117660697682094),(215,106394770266968808303108128),(218,61146921975057198405520127935715278882),(219,105563586232353),(226,1085495065290580110),(227,508942496047480849),(230,1771099123350495215630),(236,579399463257248817460218814496),(239,14631485530),(241,5111707018198156017429247556968480),(242,3948017612970495574042),(243,873790146729820294),(244,873792345753075846),(245,873796743799586950),(246,124804368777350),(252,14905419600110310195234),(253,106114617417873),(254,873793445264703622),(255,873797843311214726),(262,107214464712872),(264,8670951598329846628490),(265,14020088509750865256508),(266,1414190210337841178),(268,792729753027223687),(270,123314123386405014953541657),(277,819750800968704134),(278,810742502202146832),(279,104580717175522187203534930),(280,105565331324985),(281,1139544312226996437),(283,104580127014836859749089308),(284,11806735945873540644896),(285,10588994084000791724064),(286,3357676757270472687630),(288,37782289463144991978422286),(298,96721223730091791860858912),(299,8966176083395300630662),(302,579413972580698003048348516366),(303,10994736881380184383498),(313,129207784398987),(314,837765199746654346),(315,14429896794),(316,1053937981860438154),(317,1053944578930204810),(318,1053944579064422538),(320,1135039063197065312),(322,8633913992245169700879),(324,4612122915974116999197),(325,14020088496554242351149),(326,3732416487282277494381874711363601),(328,7017998479299053705291418459914246),(332,66498041350774506225090708),(338,12987588775371487281184),(339,1094492919501873287),(347,105563317084185),(357,10552519497145680920598),(373,1134992876058189917),(375,8966144543353965183130),(380,968375087236817043),(381,864792845361725608),(384,1062978719844090065),(395,837769598330101906),(396,10201727009),(397,85772108308513),(399,72544183234989031346888736),(400,100954161428872561898864654),(401,1080969473349263407),(403,1085474175374975149),(404,15168118953),(406,37783101309056312685584444),(413,1080988169745588390),(416,1585320401255899168),(417,9298212975316300472413),(420,963869287847886903),(424,4612095891077146583065),(435,9003105606937009922230),(437,1058442131310518414),(439,8412584591307429953678),(441,130873378134205066046308384),(449,1085473625216508057),(452,105565532897432),(456,1508759205174255630),(457,1288079524898250777),(458,1292595221972467726),(459,8892380107049778143402),(466,8744747577974642131092),(468,481938492617351185),(472,102266997989527),(477,1085497268139008167),(478,594281947732481729786116571150),(482,563008783803703313),(483,898782251622495135889449558077),(484,9003105606937009897652),(494,1135039612953428137),(496,23757406307),(501,9298185932832245088370),(502,133606435012781),(503,14794739153262386675778),(505,123615100178949695544049670),(515,1468220762355195910),(517,8929061901823307538601),(519,132504641470609),(520,132505111232681),(521,16107880560),(522,37783101309053563839152154),(523,70730204065627240575270926),(526,824254950418882710),(527,132506990485703),(528,73449401720558669792493702),(529,15168250022),(530,71949394461949440630149031861214904352),(531,873804443132747949),(532,1103507265045233832),(533,8892123369431062618246),(534,4169256925423617785888),(535,72544293992038858606633133),(543,1558304301049856011),(544,1094499516503900218),(545,1085496717980950733),(547,76473450263543670596026540),(548,106114617376801),(549,119860459298954),(550,128657491845258),(551,604188189827517873662635450543),(553,517249969260297448407461202620828797698114),(554,1089977225179488425),(555,307042076882487431396084695084),(556,1026926829993549984),(557,8965959893569615552647),(558,12986944724889504055321),(559,117660026577075),(560,601709891823448838970495361158),(561,11474437799538850201632),(562,15906709713),(565,138554573168781),(566,1139543212648169641),(567,1504261105521393734),(579,1288079525166833696),(580,68915671624575129729958038),(581,126039482375448200147902523),(582,106114483200145),(583,106392334999492059604664352),(584,8966086000407905493149),(585,2398324453952173842446),(587,9298253513215471616168),(588,16107839632),(589,1950108670390296608),(591,7084391982655930638369),(594,12470512451469814947858),(597,1099011914909573335),(599,1094498968963309715),(605,12214992912),(606,72846193157825370428661928),(607,596756014607177867081553363110),(608,12886147105),(609,309520072249192106574746091552),(610,133605831155925),(611,601697498894834647785387901062),(612,133605831123122),(614,596756014607177867081553330315),(617,8053596193),(618,1135026965348057115),(620,977380085387665554),(622,124259243704471),(623,124255955247238),(624,869296445190422700),(625,792357796324581029851909455904),(634,101167351906350),(635,12482723895),(636,12483739706),(638,83569394008153),(639,1026919682966642856),(641,12886179873),(644,7158165463545855164550),(647,1139544311555875029),(656,126039482375448200147861563),(659,124256626532487),(670,981870489063325789),(672,333304858486767638),(674,9335079442970366541992),(676,12550619223),(677,1026919683100868776),(678,15369502753),(679,9335079443522806939842),(682,16107307089),(684,1022419930287661190),(686,183623811121199),(687,837748701635239952),(691,10201260056),(692,16242139232),(693,127556637876393),(694,124259243778183),(695,11806353092076122865689),(700,1062978719843836079),(701,16242262243),(703,1022435325195247754),(704,96768768483463),(705,8633913992795529773222),(706,277331515939597768003812868140),(707,869290946692645017),(722,8043645193034236928064),(725,1621361843598065704),(729,131957033337000),(730,1876150),(731,117660630065216),(736,37783211944482009621430304),(738,8965991420966634496134),(745,86749393237972751969910843),(747,1491059),(751,8892398125847945052354),(753,1288061931168702478),(757,3948017612969488891918),(759,1135039063399416012),(760,1135039063399415980),(761,1080994218401956012),(762,8412557569709195894923),(763,1135039063399170220),(767,9297996768450265366560),(770,96768768532615),(793,76473598089726430331551910),(796,837769598330101899),(797,13724936103172250435636),(801,34156102444244245569462304),(802,134706416681140),(803,1134990677303369817),(804,138554908508340),(812,4169401060403439853593),(813,86447051359340069157986336),(814,37783396411922745173442592),(819,9298212957725321977899),(823,1558304301452582941),(831,14351864145614343323654),(832,1860046026913366058),(835,1115127105272613118710286232465629873531076614),(836,14942159955973048975366),(837,15089733908562725388294),(838,15089887040847405711394),(839,3449143),(840,36574175444396339576037408),(842,3547451),(845,1134992874514653270),(846,4169401058203879604246),(848,32342381650910975959195695),(849,3350797),(850,3481873),(851,131956563714246),(852,3547409),(854,1026919682631098536),(855,3350805),(856,9335137975471669878941),(858,3449113),(859,3547417),(860,16107069552),(862,1094498968359362743),(863,3416349),(864,436899197002948622),(866,3023135),(870,1292559484488826894),(871,3547423),(872,14647165183078376472610),(873,1425423),(874,14499591248083033849922),(876,3187043),(881,1026919682631073959),(882,3186987),(883,163425616307353245215308726278),(884,3350827),(887,3481903),(891,3350833),(894,106114617442449),(898,3383611),(899,1135039612953567401),(900,8966090515553142882451),(901,436899743537512465),(902,981886983817609243),(903,1504255606821888014),(904,3350845),(909,10201489432),(911,3547457),(912,3187015),(915,14351864159359312551942),(917,14942313105852063088706),(918,15052993570294320398402),(921,9297996768450265751602),(923,4169450593403546238990),(925,3481935),(926,581890458266291085233160863878),(932,7707909931336695836263705259753531),(933,626470506330030850226552897681),(934,2842945),(939,29319808829428677921341469),(940,80273610948728),(948,53332219740177),(955,1080983763846643793),(957,896339318646545811890508259356),(960,3579082725447983906838),(961,292764765258956817),(965,8633913992245169733770),(967,1734183115005916004366),(968,1099011914909311157),(970,3416435),(972,297140974714950986839901093940),(975,968374537145409671),(976,1558304301049856026),(978,10552519447661148233760),(979,3948017612971300880406),(982,29319845736440269613047867),(984,72544183072845146748313632),(985,128103306305670),(987,100616656593031),(990,71633024136651145304473632),(991,7933050312382290796692),(995,190767415115790),(1002,1067478468093370536),(1012,869294795721539736),(1028,869295344739156113),(1034,106115154485408),(1037,10200997912),(1040,129205167038618),(1043,819735405792378934),(1045,837749804301860922),(1047,864771402066083904),(1050,10551929455767185498137),(1052,981864992377716826),(1054,80273610948704),(1055,16309330135),(1057,360328654267564046),(1059,333304857480085518),(1065,1135006073687965820),(1068,15237573616967099367515),(1071,1080988167665213608),(1073,134702322532448),(1074,1139543212648169673),(1075,1094477526137757862),(1076,101167352119471),(1077,101167352119342),(1083,12987070831177367224352),(1085,37783396411922745173213213),(1098,85768349687833),(1126,85772108242972),(1136,1134987379708313724),(1137,873804442864312489),(1140,1053944579064004651),(1170,68614473187337401349226647),(1181,783705507583754289),(1183,16913424579),(1186,3383583),(1190,1288079525166710806),(1191,7121267465752971313248),(1192,1292568830941724704),(1194,133606435258566),(1195,8412692696941886718105),(1196,3383599),(1197,1585320401054597185),(1200,100617260703894),(1203,1080989270062727366),(1206,12550619179),(1208,828762948495417479),(1209,1044959370579132584),(1210,309519165923712734181814820878),(1211,11806425149669892284448),(1212,8855419025868775497821),(1217,1288079525166710798),(1218,10551974509357860085774),(1219,8929061901822569136274),(1220,1491031),(1221,1753270),(1223,12886081569),(1224,8965991420966902775942),(1225,1058470721632542810),(1227,1135040711928258738),(1229,574470071142725062103885766746),(1230,282282671080314557490545295374),(1231,1288082823433101326),(1232,34458333872108710631170080),(1235,37782510824073876493189162),(1237,127558516924591),(1238,2398346971950310670350),(1239,139103993299117),(1240,11806479192865622130720),(1242,1292586425543950368),(1244,2892097),(1245,309514329630138468605683433504),(1246,29319845686888028321480733),(1248,68915671633582329186009230),(1250,3383643),(1253,3416379),(1254,539789009847558706420095647773),(1255,3121499),(1256,1139531664957218976),(1257,100617126535338),(1259,1085468127255666827),(1260,2072805),(1261,1094492919300546707),(1262,16913186940),(1263,1094477526070509718),(1264,3547439),(1265,68915892971990466314748043),(1266,106114617548960),(1267,1445717609303179296),(1268,100617260753046),(1269,3416445),(1270,3514655),(1271,8117346603139205382289),(1272,1753184),(1274,14315123807345938333762),(1276,14362820666),(1277,102816082608267),(1278,58639802166859630468505734),(1280,16309330098),(1281,12550815883),(1283,12322934006826255736902),(1284,55616380669045303061651592),(1285,16241918016),(1286,12885426231),(1287,12886392896),(1289,1491040),(1290,1058470171944280203),(1291,132504104665263),(1292,133606502391978),(1293,19647258394225192422604814),(1294,100617126535310),(1296,3383631),(1297,3579064711052293046286),(1298,1099011914171326642),(1299,3416411),(1300,133606435078322),(1301,2744607),(1302,360326455244308494),(1303,1139543210634641553),(1304,132504440135849),(1308,127556637876399),(1309,100617059385486),(1310,1134992872366907451),(1312,9298212941231439749181),(1313,1597606),(1314,2398328957551801188366),(1315,36269877760486248263516184),(1317,116560246309013),(1320,37783396411922745173434400),(1321,1085468127255675049),(1325,3481969),(1326,11806479192865622065184),(1327,138553096110173),(1328,3383659),(1330,133605830647955),(1331,105565532897453),(1332,37783211921949166198521888),(1333,1135037413930401964),(1334,102816753819802),(1337,1094477526070542490),(1340,455616342022563348727372857480),(1343,1000285777286411091199117246489),(1347,6862891425685662310458),(1348,129207784136843),(1349,1085497266260017296),(1350,129207784038539),(1351,842270998598467723),(1353,1139544310817661106),(1354,3481963),(1355,32342381569829139229523994),(1357,1094498968694874259),(1358,3416427),(1360,788222854663643278),(1363,131956698005699),(1364,133603750527158),(1365,1135007172124975163),(1369,105565532823704),(1370,1135026960918650973),(1371,1058442130840731787),(1372,104581381609640741120475162),(1376,133603213631642),(1377,123617277192009961460531234),(1379,4746623644123352340063695841746976),(1380,37781330205426611501801486),(1383,134156727967954),(1384,1292566082363932698),(1385,11806479192865420607517),(1386,1080989270062727239),(1387,132506990420137),(1389,13356005721448725102666),(1391,34156102444244245569650720),(1393,72846340898429289400500397),(1394,134702725243050),(1395,1292586425275514912),(1396,3579064711049474424846),(1397,11806461178467179560985),(1398,15704965226),(1399,12765709902292852490266),(1402,1099011914909311159),(1403,1558296054712647739),(1404,1585329197751697440),(1405,3579064711049474424854),(1406,1657386792527921249),(1407,1504329830031294478),(1409,132506319249577),(1412,1855597951952060448),(1415,1558314197728321565),(1417,968376736504135827),(1418,1135040711928479954),(1419,9298253517066983866578),(1421,824256049930616982),(1422,32342160285460898355871769),(1425,102816619602074),(1426,1558296054712582203),(1428,53332488568849),(1432,139102986543277),(1433,1589821252104175642),(1434,157232310468625),(1440,132506990280785),(1441,9003105606939157643476),(1442,9298253504421391925426),(1447,1032515441575152628765896966170),(1448,134702725242923),(1450,360328654267564049),(1451,508947441970790417),(1452,157239759601690),(1453,139104395952333),(1457,2974049),(1458,37782879880570133010571293),(1460,4169450606598088638534),(1463,1288082823433101329),(1464,9298253519816232632522),(1465,7158129430352400441490),(1467,138553297944777),(1471,34155991687204313848217632),(1472,1558314196654506013),(1476,8670987639222433071242),(1477,132506319397062),(1480,1085496716772614289),(1481,132506319511753),(1483,1558361479949549659),(1485,9335079443521531822237),(1487,132504104468625),(1490,157240296472590),(1492,123616834470152191827386402),(1493,100616656593046),(1494,118209782292633),(1499,1950108670390173718),(1503,1099011913835520147),(1504,12987052816778589241376),(1507,1139544312159592629),(1511,139104530170037),(1512,2974031),(1515,134156727967922),(1518,7158165463547868733606),(1520,133606435012778),(1522,1558304301117038618),(1524,309519165923712737481087778833),(1525,4464548965583463874585),(1529,114859759342597481028821024),(1533,11806208973589042167833),(1534,122105197422654854925770786),(1535,819754099772031030),(1537,9664618512),(1542,8892272008013733568687),(1544,129205167055002),(1546,8892380107049778143374),(1548,1085463728604979342),(1549,12953452577),(1550,127558516859049),(1552,1630361895557619754),(1553,29319845736440270149992480),(1554,133603213615274),(1558,106114483224721),(1559,133603213394067),(1560,139102986313901),(1561,96768768688297),(1565,1288079523354746894),(1568,114912589840528),(1569,873796744135131270),(1570,8966135548799832473746),(1572,101167352111254),(1573,7158124910807975280774),(1575,1017922379652120710),(1576,8338896705749735817350),(1582,132504104665261),(1583,15167774855),(1584,8707800053779794886714),(1588,1657386792259026961),(1589,79172421288017),(1590,4169401058205691543566),(1595,1085496717980573866),(1596,1504264404458881038),(1601,564559297937638673671957897362),(1603,8412526042313250930856),(1605,873801143859667114),(1606,873801143859667117),(1607,134156727574675),(1608,864790096045736000),(1609,824256600088977543),(1610,9298244509318241452204),(1611,105565532872871),(1612,124259176595590),(1613,133606435258534),(1616,6862977020473640075402),(1617,1139539913509134509),(1618,1139539913509036205),(1620,1585329197751664672),(1621,14295900304),(1622,702645111263797276),(1628,1504261105521393678),(1629,626470204061704963775727493272),(1633,8670987648018593210506),(1635,1085496717980590253),(1636,134702725243019),(1637,130303873360038),(1640,1053944579802652841),(1641,139104396075228),(1643,96768768688143),(1644,8892357580805304238225),(1645,131957033476264),(1648,1135040711928217778),(1650,14362542169),(1653,1135035757280059467),(1654,106115221545133),(1655,96768768655499),(1656,65289927187896921448718471),(1657,128104850071694),(1658,8375632554165831827623),(1663,157233317150742),(1666,8458220421365709024671167666167834),(1668,76473598022154291630325941),(1669,73146875099735434166681735),(1670,37783211921949165929889821),(1673,106115154485424),(1674,1134986279256858705),(1676,8744810635517526139046),(1679,15772459226),(1680,16175112368),(1681,101167351849095),(1683,842269349196734606),(1685,131956563312806),(1686,8707921672960638042284),(1689,101167352135855),(1690,1094475876803190959),(1691,9298240006267967209642),(1694,98967590600824),(1696,981870491076845706),(1699,1053945129088696492),(1704,139104395952301),(1706,130304678707373),(1707,68915892971991566296105094),(1708,124806650757288),(1714,123615100178949695544115210),(1718,133603213631658),(1722,127557778587783),(1726,9298240006267967250602),(1727,309519165923789298674753200160),(1729,8412557571909225906326),(1731,1017931175812210822),(1733,120409946644614),(1734,828762948898177171),(1736,119857236893723),(1737,10552519480646496944142),(1738,119853948862539),(1742,98967590600800),(1744,1982646),(1745,942176),(1746,1982560),(1749,963872585039691799),(1750,100953939833753197487767566),(1760,8117409660680814100507),(1762,7932973744041330139274),(1765,216198623187435542),(1766,130304410247341),(1769,11806461196059701379097),(1772,123315045737123898500644930),(1775,6863017558368784269427),(1776,131951059804241),(1777,1080988167128268942),(1779,102816284008587),(1780,1504251209648308238),(1785,68916594056362102688456841),(1787,96768768655375),(1788,106115020071065),(1790,70729023428980979902259366),(1791,673463561068343382183501725703),(1805,132506990485670),(1806,950361788171845811),(1810,97025262704697099954913339),(1811,1094503916429951110),(1816,11585037196439035723823),(1817,873799495061995695),(1820,1085496715094909101),(1821,139104060121269),(1823,1288077325338148889),(1825,824254950418817166),(1826,1876083),(1831,8892357563211104788625),(1835,16617195810013112862227187352484405254),(1837,15369650290),(1843,9298140877039728304144),(1844,134702188167317),(1852,9298239962829606625341),(1855,34155733486830477442932768),(1856,9664126992),(1859,14631223386),(1860,1135026965079400541),(1861,16912924796)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2082397 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3f426584d109e1 0x5740fe81a3081a 0x364c0d583b10626 0x43c0ef8003004e) (w 0x24fc7198209040e 0xa541298cef1b9a 0x4ae11282b904ca 0x2984095810f112d)) (q (w 0x15c43b3875b0d9e 0x9941eb80930362 0x64415c84fd04a6 0x38cc6e6822506fe) (w 0x192c3268099127e 0x2792087c2d90412 0x43c06c412b8362 0x3782087c05b0192))) (q (q (w 0x68a0b3c4770c22 0x77c06a84f109b2 0x1adc09d41938016 0x27d43b380f1008e) (w 0x57439385750346 0x150c29f87690906 0x20cc46087eb011e 0x15844fc89dd11ce)) (q (w 0xec1ad86270326 0x29400e860518be 0x193404c869b091a 0xd741bf84fd0c96) (w 0x33bc15c8bdd052a 0x81c1128a4306de 0x14c409582d90412 0x3a402d80c9021e)))) (q (q (q (w 0x24ca023c0d90542 0x2a74610408f8902 0x3664c180998d8e 0x23d4078c56113e1) (w 0x94c132890901b2 0xdbc15c85770126 0xf5c0d8822510be 0xb641048201040e)) (q (w 0x36602d80471132 0x210a087c04701e1 0x4ee484812b8872 0x11dc132837f0892) (w 0x89430882b917ba 0x64404988cb05b2 0x11c44c817101b2 0x43c47a8dcd00b6))) (q (q (w 0x172c2bd4047808e 0xdc621807709be 0x5c41ce8253057e 0x1b1c4e5856911ea) (w 0x312417e81010332 0x1f3469a82251a66 0x344c1ea82e50362 0x11c0768d9d06f2)) (q (w 0xde02d88991196 0x2adc184857b10bd 0x3661bc82251a66 0xde446582e71c65) (w 0xa40c78a3881db 0x242c6358473080a 0x296c39d809701da 0x173c3e681990d96))))) (q (q (q (q (w 0x238c6ce8379006e 0x6c408080471196 0x238c6ce8379028e 0x253a014c0471196) (w 0xde02388cb11c6 0xde401b80291891 0x11c46588e31b3a 0xde1bc8c488053)) (q (w 0x17dc1fe84670219 0x1dc2bd85630b96 0x1cc064885f0562 0x25c408f81ff01b2) (w 0xdc1018029008e 0x290c71982e71b1a 0xde46998309044a 0xde422f8d3280ef))) (q (q (w 0x2ddc03581a281db 0x3242d980d900e6 0x13bc0918a3903fe 0x1dc0eb80ed0ac2) (w 0x363417382e50662 0x8945218e331a66 0xde41018029006e 0x5a01bc37907aa)) (q (w 0x158406480e90242 0xa402382a100b6 0x4840854017806e 0xa4023805b0192) (w 0x297a00bc017006e 0xfb42198b25135e 0x243400189a11212 0x27c42b088f50c96)))) (q (q (q (w 0x6cc2f186c7144e 0x243c3f788991022 0xfb44864029813e 0x5c45ab864b0866) (w 0x3c43e688f503b2 0xa4246893b0632 0x35c487801b1132 0x6c440483188053)) (q (w 0x138417883d2806f 0xcf448580291b3a 0x5c02d80d70122 0x7642d18c9a808f) (w 0x31ac47a821f051a 0x27c43258561121a 0x11c49d87cd121e 0xa42708d9d006e))) (q (q (w 0xcf404888991216 0x16c00b80d70036 0x11542be8b028053 0x6c45cf8318806f) (w 0x11e00b801b0052 0xbb42f083010c21 0x242401b857d1b3a 0x158448688f51342)) (q (w 0x243c02389f10c96 0x5c06b833d1132 0x35c048802900b6 0x24406b4029802e) (w 0x6c440a4037802e 0x242404f80af090e 0x35c01b889911ea 0xa41bc801700b6)))))) (q (q (q (q (q (w 0x24445b28810808f 0x297c44c88f51212 0x1de01b8da480b7 0x218c03b830917ad) (w 0x11c0148017006e 0xa42b081a68053 0x27c12e4017802e 0x27a46f38d408053)) (q (w 0x35c69387c0806f 0x11e049809f012e 0x32640048c5f1941 0x85c2c14077844a) (w 0xed44814091990e 0x289c1cc851d046e 0x36446c986c71396 0x32614b8610815f))) (q (q (w 0x1af201cc03908b5 0x3660f481ed07ce 0x1f62074c58f0fa9 0x12a431640ed812e) (w 0x34cc00d410d8c7a 0x48609482b6821f 0x20d2091c26918ed 0x5403041478366)) (q (w 0x63e0de849280c3 0x1d2a0c8c42f0af1 0x70c385419388da 0x5de1068176834f) (w 0x27320d9c207088d 0x2b1c47a41bd831a 0x48e09181908393 0x2520c8c5370659)))) (q (q (q (w 0x279c4bb4095858e 0x7660c18a8e83af 0x37da0efc3950359 0x255c0a9420d8582) (w 0x2c3c49542178116 0x96e49c881d1202 0x240429e80571255 0x15e49c881d0fb2)) (q (w 0x4e1088d1f0025 0x23d46ca817116a9 0xa3621c88968423 0x23a2108c2110f99) (w 0x289c1cd8ab90cba 0x36446c986c71396 0x297c02d80bf147a 0x35c03a85610a06))) (q (q (w 0xdd43f9405b802e 0xe6c1e582591256 0x1dea149c01700ea 0xa4c1d6867d0b9e) (w 0x25144e58a9d0e2a 0x105c6c88d930d8e 0x1d428180030ac2 0x16e06b805b002e)) (q (w 0x22bc45885a504b9 0x2d3c0b9890084bb 0xe6455c83cb05fa 0x25144e58a270e2a) (w 0x28f46c88d930d8e 0x19c20a2c145017e 0x941da82ff0f32 0x21f423c85070a02))))) (q (q (q (q (w 0x231447b87ed101e 0x205a0b9c419106e 0x5cc29083b50bd6 0x1d6c55c85730ae2) (w 0x25140e48a2713d6 0x9746c980170d8e 0x5ce6c88a5f0c2a 0x72618d88950fdd)) (q (w 0x2fe0e48173017d 0x19a0a2ca5f028a 0x15146be4067951a 0x286415d85df0536) (w 0x7ac10d8271151a 0x18ac2b689550b42 0x15f425684eb094e 0x158468f8003159e))) (q (q (w 0x19c6614293814e 0x28642ef8d3680cf 0x13ac0ff895504e2 0x18fc58b893f095a) (w 0x158468f82070c82 0x3072157c57d0ada 0xade66380130b5e 0x3294024863919c1)) (q (w 0x4c42f82650246 0x100a091c57d056e 0x33bc2f389911526 0xf74204840d1a32) (w 0xb8c518821b0c1a 0x1f1c28d42e78b5e 0xebc7128a5c85db 0x11dc06482ba85e3)))) (q (q (q (w 0x1d744c185730126 0x2612064c2dd0d8e 0x311217fc3af0ba6 0x1240088a890746) (w 0x1cfc4f082ad04a6 0x104423b809f08e6 0x2554107823f080a 0x4c2d78b031936)) (q (w 0x129c15b85e101ae 0xade1fe85610152 0x39e444c8767091d 0x27c50d80af00ba) (w 0x1d401a800f0646 0x35c52f81c9002e 0x68c18b820f0036 0x2a241398d2b0246))) (q (q (w 0x80414d8011151a 0x11ac27784330896 0x259c5b885f7092a 0x10041fc8003056e) (w 0x135c28784c905fa 0x158405484a70c52 0x67c0a0400f87fa 0x41c43e40358362)) (q (w 0xb7424b405d8fda 0x7ac5d58cef1a56 0x100454d811f044a 0x15b4264850f07ea) (w 0x9341c340a98036 0x16743c580a50166 0x197451e8a868247 0x17fc50781419d16))))))) (q (q (q (q (q (q (w 0x6c40e78a5f0393 0x325c0ab815500b2 0x4407381230436 0x6c2b680a9188a) (w 0x132417e84c507f2 0x3c253862909ae 0x66a091c50f0ac2 0x1d6c5108aed140e)) (q (w 0x68a139ce87054a 0x3a2c68681950112 0x393c1ee8497141e 0xade744823100c6) (w 0x283c7458d0d0329 0x9cc15b81dd033e 0x39c27884051d12 0xc622823114ca))) (q (q (w 0x18c426484c50802 0x3c253862909ae 0x48c031850f0ac2 0x51416e86d2856f) (w 0x19b42e7819f0c22 0xc0e26a8ab88603 0xc065818301092d 0x3784237884100c9)) (q (w 0x13c43a384050602 0x4041ef80d3094a 0x67c09b8185045e 0x1004001861509b6) (w 0xadc26b84c5096a 0x1b3c38f81dd1956 0x27141818a210ece 0x1d744f5800f0eb6)))) (q (q (q (w 0x18c2b0850f035e 0x129c31486310246 0x61c03681a480cb 0x157427a406d8316) (w 0x37841ae8101080a 0xc0403282cb12ce 0x27ac181806d033e 0x1d743678a21138a)) (q (w 0x7740d787670eb6 0x10041fc80031956 0x129c31484d70c62 0x18c2878561001e) (w 0x19615b8a9b0246 0x16e06b809f00b5 0x31240508cf3071d 0x8940f584df1356))) (q (q (w 0x268445340d38ada 0x318209bc92d1206 0x22405d8e7f14d6 0x29a41d781a30172) (w 0x1f941ba88a4830b 0x24044d0892a830f 0x67a180c3af0cba 0x61c2f5815d030a)) (q (w 0xc0444b889f013e 0x4dc03a800300b6 0x1584031833d01ae 0xfd403280d30c2a) (w 0x135c31884c907fa 0x143c00784a70c52 0x19615b8a9b0246 0x225c1ba8259134d))))) (q (q (q (q (w 0x1d409b85370fda 0x34e1a1833d00c6 0x33bc6248249071d 0x26ac11281eb09be) (w 0x2ad406980d70ada 0x48c15b8a9b00ca 0x143c1fa85610c2a 0x19600784c905fa)) (q (w 0x9cc309859706dd 0x5c18c8cab014a 0x48e2008d57080a 0xdbc10d838b07a5) (w 0x158405f4185802e 0x33441ec40bf8786 0x2fc24681d3092e 0x355c09181850126))) (q (q (w 0xc62091c5610802 0xca4139831b01f6 0x51207dc0170e0e 0x125c1c58299013e) (w 0x3a2409180d701f6 0x18a426b84010006 0x2c2878561001e 0x13c42028a650022)) (q (w 0x19400b8c4501ce 0x48e26284a70992 0x21ca0c2c1d50df9 0x1834743864f0f62) (w 0xdbc15d859701d2 0x61406080a50bfe 0x80400d8d57002e 0xade0e889e4830f)))) (q (q (q (w 0x30ca0c3c01b030e 0x355c0c3849704f6 0x39c27881230036 0x5c622800b0022) (w 0x1314200856100ca 0x129c26482fd0a1e 0x5c5094065801e 0x1fbc0908aea8247)) (q (w 0x284c38280a90e2a 0x48c45883af0732 0x23d444c890f02e2 0x132417e80651222) (w 0x284a032c50f0ac2 0x2a626480650622 0xb9c58785f50329 0x6443d5819b138a))) (q (q (w 0x283a0c3caed0426 0x320c0ca8301877e 0x3a2c0c38c8b0b8a 0x264413683150622) (w 0xfd4200856d1d0e 0x3c25386290c62 0x132403283110ac2 0x18a0c3c0a90a1e)) (q (w 0x1f9a183c1b10fd2 0xc3e3fd87f90cba 0x22f2191cbeb141d 0xc3c191893914d2) (w 0x2b5407d430f8462 0x31742d940fb8e0e 0x3ec24b838b12e6 0x17ac52040fb8036)))))) (q (q (q (q (q (w 0xa41d1815d013e 0x13c2014c5f504ce 0xf620685a1007a 0x99e115823f07b9) (w 0x3a247438029061d 0x16bc24b8311060e 0x101413982670b3a 0x3ec01e8991189e)) (q (w 0x6c06b8e89060e 0x19418880a9030e 0x13243148631001e 0xfd425384c50a1e) (w 0x3e2b083f90802 0x1d6c4e2822f02e9 0x297c7438327054a 0x86c14984970bea))) (q (q (w 0x127427585a1189e 0x24fc58a86491322 0xc1c41f800f0ac2 0x2d6415d40298622) (w 0x1d9c14d815d0d9e 0x3544152867d05de 0xc44183854b04c2 0x92452184c6807b)) (q (w 0xf4032c21b183a 0x16bc1dd859c807b 0x2a66a885e70a96 0x1024201846104e6) (w 0xf4627840507c6 0x20fc00780030ac2 0xf60148311060e 0x4c201806718a1)))) (q (q (q (w 0x3c2b08ca308c2 0x13c2009c311107e 0x100c31284090d4e 0x19e41f80030cf6) (w 0x221443e8643110d 0x150207dc5070c9e 0x240449581070872 0x1f8a07dc0fb1116)) (q (w 0x221a0c3c7f90c9e 0x193c442887d15be 0x171440e422f8a0e 0x35c11789010a72) (w 0x259c202818701f6 0x20fc2b0806707ee 0x8be18a8311024a 0x8bc5c980a90805))) (q (q (w 0x20fc00780030026 0xf40148311060e 0xf9c1f180c28027 0x494007801307e2) (w 0x3232009c3150622 0x1efc58a867d0536 0x109c52581db192e 0x542fa89fb00d2)) (q (w 0x152c00d800f0006 0x24fc6a88966802b 0x544c883f107c6 0x4c41f80030a96) (w 0x4e009801b00ca 0x5660e82491865 0x4e18880131425 0x204418c848d0241))))) (q (q (q (q (w 0x1fbc083839319fe 0xb041e988b08053 0xd2c155835d06ca 0x1b24365868f0dde) (w 0x1fbc04f81070052 0xb5a014c8f510fe 0x5f437a8c790e1e 0xf4c45788b30da2)) (q (w 0xd741b2836106d2 0x784347873b0696 0x1e3c36486cb0582 0xbf404f8cff1b96) (w 0x158408381bf04fe 0x31201ec5a1041e 0x1f0440180658112 0x221423b84830cde))) (q (q (w 0xb0412980491b5a 0x1bbc39d82ab055a 0x21f436386cb144e 0x6ac6e0880280d3) (w 0x21f402380691876 0xc2b081bf007a 0xf62d0820f0622 0x22414a83190239)) (q (w 0x5740d881aa808f 0x11e02381a3034a 0x11c18d8c3b0fb9 0x11dc03287b8808f) (w 0x19bc238870f0fba 0x94c02487f30872 0x1cec15582ad0582 0x1b1c3658a270dde)))) (q (q (q (w 0xf43f6809f008e 0x3f462f80090006 0xa40198315001e 0x83c41f82210a96) (w 0x6c06b840d0b42 0xbf418880130ada 0x355433e40138ac2 0x90c37186490053)) (q (w 0x18ac275859b0b42 0x3c00180130c5e 0x26ec3e54013907e 0xf63e187c50fb6) (w 0x5c4f482fb06ad 0x1960b887a0808f 0x27404f816b0dcd 0x10fc032851f0b7a))) (q (q (w 0x28844e28a6118f2 0x2bf45b4878907b6 0x66c240867d0b9e 0x3a1c57684391aa2) (w 0x168c24e85611426 0x90c02386e304fe 0x13b4275859b0b42 0x90c3718ce1135e)) (q (w 0x18bc275859b0b42 0x2ba032c83f0006 0x31452f81e3013e 0xa6c23280350346) (w 0x10cc0388a190bca 0xfb45448a8d04d6 0x1cc06281dc806b 0x119402d81a3034a)))))))) (q (q (q (q (q (q (q (w 0x6c001829b053a 0x6c02d4069802e 0x27c36681aa80b7 0x1e40d8829f0582) (w 0x1a40d181a502ba 0x16c04380d70006 0x249c4d088a080d3 0x83c034407191fa)) (q (w 0x3c07e87b3006a 0xf9c114834d0a12 0x35c41f821f0a96 0x5c2d082250036) (w 0x13ac2cd84ad062e 0x4c03282fd093a 0x19a01ac5610006 0x17b46958353154e))) (q (q (w 0x19f4100883f0bd2 0x13741ac40698006 0x1a42a58329043e 0x19441f800f0c92) (w 0x18a034c0350c52 0x61c07d81b107b2 0x9ec00a80d71426 0x36445688d92802b)) (q (w 0x228408d8c6c80f3 0x54319867c810f 0x16bc124824f02ae 0x10142ce8aa90a96) (w 0x108c2018b310b42 0x2cc42a540a99552 0x100c27380a9049a 0x1584211859d0b42)))) (q (q (q (w 0x2aa441f800f0006 0x311407380e10022 0x18a4032801300d2 0x2d6c20140a9806a) (w 0x12400a40af9726 0x166c00d8275080a 0xca4121823f0436 0x2cc403340158402)) (q (w 0x2a405780150a96 0x20fc00780030ac2 0x311407380111552 0x194009803500d2) (w 0x3e0078035162a 0x23f445082ff1171 0x1c340d540139266 0xc5431740159b26))) (q (q (w 0x28f403c4035895a 0x19e11f8b1a80cb 0x68c415808503b9 0x52c0ae8a5d033e) (w 0x25644f687150356 0x242a034c2ab0de2 0x1cc0c540a98026 0x1e2c13182be815f)) (q (w 0x24b421c823c818b 0x22da07dc903114e 0x47647d889f05fe 0x20e441782ff1055) (w 0x24c050883d11c2 0x242410888988243 0x2c00880a4824b 0xefc32e80568297))))) (q (q (q (q (w 0x5f6675890280af 0xc620f0c1970841 0x68428141e38036 0x134c45e42118362) (w 0x8be24088428443 0x2d5209dc13b11e9 0x8f648587cd18d6 0x3a2c576853703c9)) (q (w 0x284c18382439d0e 0x574188801b01ae 0xf1c56d424f8746 0x2bb429b84390322) (w 0x283c0cd8e871d16 0x99e2be857704c7 0x23d448484390479 0xb6c4c78267047b))) (q (q (w 0x93c6468427064e 0x35641f485610afa 0x3c311867b0622 0x93e1d1815d0006) (w 0x15ca133cb551ccd 0x99e21c82671666 0x15ca14fc57d001d 0x2bb429b8c2116c6)) (q (w 0x11dc1838e8b1d0e 0x98a16bc6111426 0xb5c1c58a1307a6 0x98414b84ff0036) (w 0x1584127825304d2 0xc446ac858b0aee 0xc00786230cf6 0x9a622c839e849f)))) (q (q (q (w 0x263c00d80a31a4d 0x6c4134849f00c6 0x133c32440638742 0x4e412180d684d3) (w 0xe840ae858b00c6 0x356412780290ac2 0x284c007829f0006 0x23d40f2890880c7)) (q (w 0x96c43d88cc8273 0x289c3ad8ab90ae2 0x27c0d586c7128a 0x35c03a8a5f0272) (w 0x156428180370036 0x5740318017054e 0x93c01485610742 0x3c14f80031ab2))) (q (q (w 0x5c1c58cec806f 0x105a031c00f1ab2 0x50c3844139863e 0xfa44f289e31896) (w 0x7960078d590b16 0x4e44a28b090c25 0x33b40f28093002a 0x5c2ca8599044e)) (q (w 0x158452f82d9006e 0x1e20f2c00f1ab2 0x24c12984171556 0x2d1203cc2bd0572) (w 0x1e2121c4e50a16 0xb6401b801703ca 0x90c0078d590ac2 0x2c743e1406380c6)))))) (q (q (q (q (q (w 0x1e63e087b90fa6 0x69c1d48171113d 0x13545aa407980f2 0x14dc73384391a2a) (w 0x101a0d3c0790686 0x1a8c39080831bfe 0x14fc282821d13ea 0x15cc2ba843d086e)) (q (w 0x1cec3ad870f08e6 0x25c36589450d4a 0x1f2c3f68b6f0906 0x23dc47d890310fa) (w 0x79613f81a7118a 0x18c0c681fb056e 0x5c01b856109b6 0x15f4509800f1ab2))) (q (q (w 0x262031c017001e 0x226448487a504b2 0x964610409991ea 0x63424d877e831b) (w 0x105c24681a6831b 0x5ca121c017013e 0xd0c04f8079091a 0x5c1e18243031a)) (q (w 0x12340f240798132 0x225c04f81bd02e6 0x26403c88fb1206 0x1e600b83c30aee) (w 0x5ce00d80d70afa 0x35642b084db00c6 0x78a031c037001e 0x6360d8848d13ca)))) (q (q (q (w 0x6c40c68c2d0181 0x3c6ac8063031b 0x3c0c68d5880c7 0x52c0c280be831b) (w 0x2fe2b08a5f0126 0x1664278814f0715 0x2fc4f2836f19da 0x189c6ac858b0afa)) (q (w 0xdc18b80e7001e 0x136c0b98063002e 0xdc0078d590ac2 0x172c03c40bf831a) (w 0x23415d844b01ae 0x7441e88295053a 0x67c0d182990296 0x3840c680bf091a))) (q (q (w 0x18c18b801101d6 0x3564001856109b6 0x18e00b8037001e 0x53c204814309e1) (w 0x18f41e984030716 0x19ec2f6829b0c42 0x5c03189d10cfa 0x35642c583e90006)) (q (w 0x68c09c4063801e 0x84424c8431027e 0x4640f68b730142 0x166411384f10126) (w 0x255c20182bb0b2a 0xa7466586210c7a 0x19ec2f485ed01d2 0x18c2c583e90cfa))))) (q (q (q (q (w 0x356401b85610036 0xc6188003001e 0xa3203cc00f1ab2 0x4742e8873717d2) (w 0x378401e80970152 0x5c411e403d931e 0x99a046c8f51132 0x223c45788b702e2)) (q (w 0x99c49640bf931e 0xf4070c90309aa 0x263c0468de1017e 0xf616082dd05b6) (w 0x4fe1d4855f04cd 0x2fc09f848b113d 0x3a1c29b85730eba 0x3860b380bf81c2))) (q (q (w 0x3840928b410119 0x26c41af8ba8811b 0x14ec38f872d14ba 0x11fc23d84150efe) (w 0x1844140890b0b72 0x20ec464890508ee 0x24441d789090872 0xaec1298a9681c3)) (q (w 0x5c4070813b0126 0x24244588439075e 0x23d4488887f1132 0x5740e789ee81c3) (w 0x2c3c5f28439046e 0x227c24588b6824b 0x1d6c3ae89c5024a 0x7b2092c5370ae6)))) (q (q (q (w 0x22406f81a100c2 0x494743413b839e 0x15cc3ad89c50606 0x1e9c1a38024824b) (w 0x245c42289271032 0x1204450888711a6 0x18443bb808f004b 0x234070812508ee)) (q (w 0x160409d8a5f007a 0x23e01e8577011a 0x263c28185810275 0x142c5718138824b) (w 0x4ec256811909e2 0x16642ca83e90242 0x4940478ccb044e 0x6c2b08003007a))) (q (q (w 0x19cc18141398126 0x28f43638a2713d6 0x297c12e8015082e 0x2bb421c85b88277) (w 0xbfc3e1413f9d0e 0x3a1c5078aed078a 0x13c424e80fb1426 0x68c0d0813d0292)) (q (w 0x4e40a58b730276 0x332c15d85990126 0x23c2e780e9053a 0xf41f48003024a) (w 0xdc031801b00f2 0x1e62b0800f1ab2 0x1e2047c2631425 0xf203cc00f0afa))))))) (q (q (q (q (q (q (w 0x67207dcd590afa 0x24c0a5813b16e6 0x173c074829d0576 0x3ec092c57d011a) (w 0x77418c8d5907d2 0x1fb40c788ae81f7 0x15dc04c81a710fa 0x35c2be809f0632)) (q (w 0xdc007856101f6 0x289207dc06300f2 0x37c07e84d7062e 0x514046829d034a) (w 0x3c6ac80030ac2 0x1e40ee8319006e 0x18c07d809f0582 0x35a046c00f0afa))) (q (q (w 0x3ec160808d024a 0xfa42b0831903ba 0x18c01b800f1ab2 0x374061408d80f2) (w 0x3ac5a240c3895a 0xfdc1fe80c30346 0x37c05a86130bde 0x173c03c80030276)) (q (w 0x332c2cc8595053a 0x3a415d8121095a 0x15f42c0803700c6 0x2340078d5905b6) (w 0x63c3f740c38ac2 0x3ae43f88b101bb 0x33bc0f480b501bd 0x2242ca8397182a)))) (q (q (q (w 0xfa40a2860d0c22 0x8ba044c2db0b02 0x11c205ac4d502fa 0x8ea06fc5b917a2) (w 0x1fb445781ad06ca 0x3ee43e889700ba 0x3ec068c53701a1 0x2a407080b5023a)) (q (w 0x15dc00180c30112 0x15f403c8063006e 0x3c0468d5905b6 0x266c34040898ac2) (w 0x15bc065871511f6 0x2d61d78365020e 0x30e3f981910fd9 0x2d443e81911109))) (q (q (w 0x2d624083af0186 0x30e44b80d1113d 0x22bc3f381070195 0x120406180b510ea) (w 0x41c5db877e816b 0x229c49687fb1842 0x1e9a065c903111a 0x23f449381070a6e)) (q (w 0x2d445088870fea 0xa5c0e280e10196 0xaf415d859504a6 0x18c2bb80890126) (w 0xb6c2be803700f2 0x3c2b0808d1ab2 0x15dc2be80988113 0x2d633380ca811b))))) (q (q (q (q (w 0x14dc21c86a109f1 0x2d404f80fb023a 0x130404685770afa 0x3c2b0808901ae) (w 0x18c03c84c1006e 0x193c4748c208113 0x1b1c54e8e8715da 0x206c06b809f133e)) (q (w 0x21cc4ce8884816b 0x35c04f80b510fa 0x35c046857d0197 0x158426085770c2a) (w 0x2a742e7813e811b 0x41c4a686c70cfa 0x34674388a51116 0x19f463680e919ad))) (q (q (w 0x1f0416d8d510336 0x193c43981710ed2 0x2bb421c80d10a0e 0x15dc2be81871d0e) (w 0x3c6ac808d0982 0xdc03180790112 0x1e650985610006 0x35c044cdcd0cf9)) (q (w 0x13042bb857d0132 0x12043488074811b 0x35c4d08d51124e 0x130419e86150112) (w 0x15f42b08003011a 0x2244d080d681c3 0x3842be833d1256 0x3f600184c10c2a)))) (q (q (q (w 0x10e404f8d51010d 0x15f4044889f01ae 0xc04684c101fa 0x10b403840878ac2) (w 0x23ec06b82591aa2 0x24041ba89930112 0x18540438897115e 0xc260833d0ac2)) (q (w 0x1f9407087f880e3 0x1c62b080710fda 0x4140d58e570059 0x21e3678cff013e) (w 0x14844d080c901ad 0xebc30a89011256 0x27c50e80d6811b 0xbc417f82c10126))) (q (q (w 0x23f41b987b48193 0xebc04680c90e92 0x37dc2f5408d867a 0x35c0b88225007a) (w 0x23403a88af116e 0xfa44528561156a 0x21a2046c9390afa 0x25d406140c9807a)) (q (w 0x47405482c90902 0x25145d240a9813e 0x374c17e871506ae 0x267432e87ed01a6) (w 0xcf409b8075075e 0xee404340c38982 0x14dc43b865d0ece 0x224444d87e50236)))))) (q (q (q (q (q (w 0x30a043c8971052 0xebc32e8343013e 0x35c03a8137010e 0x18540468ab30192) (w 0x15842be84c1067a 0x89401e8924811b 0x5c41d780d700a6 0x244444c88b10132)) (q (w 0x1c42be808d11ea 0x1c62bb85610982 0x68c12e8065082d 0x103410884f1029a) (w 0xae40f58253052a 0x2bc33b803d19de 0x188c31383130126 0x8944f48c49018a))) (q (q (w 0xc2b0857d1b9a 0x1c408f801b07d2 0x356401b806300f2 0xb8410c4037801e) (w 0x18e08c8a08807b 0x21fa032c1cf01ed 0x22c448582c901ba 0x1854054813680e3)) (q (w 0x23633d80798132 0x1d4046867b07b9 0x277c311809101ae 0xc2b0806706b6) (w 0xcf4100858b0aee 0x1304007829f043e 0x1d2054c037175a 0x219c06b8623011a)))) (q (q (q (w 0x9241268cef06aa 0x13bc2bf859f0b5e 0x2eb410f84c10152 0x15dc0018561067a) (w 0x236007829f006e 0x21f444289a110e5 0x23430a80ca8153 0x130414f80990542)) (q (w 0x3262b0800f0aee 0x1f9c083843903bd 0x34413140d39172 0x34640d8a130c9e) (w 0x1da40498aa10f81 0x141c21c817118da 0x22143f1888710e6 0x344445887f10fa))) (q (q (w 0x32406b821b0982 0xdc2bb80030ac2 0x326046800f053e 0x25c15e82e10975) (w 0x120409540d18126 0x5c4509819b15da 0x34606884f91d0e 0x33bc619806303d1)) (q (w 0x18e170858100aa 0x86c068898f0a06 0x1584064801b19a2 0x3c14f803707d2) (w 0x18c26040c9811a 0x18e10d898f0a06 0x34650983bd1d0d 0x12b42c984f109e6))))) (q (q (q (q (w 0x160402a81e904a2 0x3714031808d0ac2 0x24c1f48cef1866 0xa7c01b821b057a) (w 0x76c53c4055801e 0x65c31383a081bb 0x13cc67884f102ae 0x103402880dd01a2)) (q (w 0x24c02a80a50296 0x33bc61982bd1b8a 0x86c064808d0ac2 0xfa401b829f00c6) (w 0x7840ed4051801e 0x13bc273815902ae 0x91c170859f1aea 0x3241f480510492))) (q (q (w 0x14600780370436 0x2bb47438a2108dd 0x9cc2d282390e2a 0x35d420285c50082) (w 0x158416082490b3e 0x18c10d80c9011a 0x3c1f48037053e 0x23a020c55500a2)) (q (w 0x181427886210cf6 0x33bc15e80a5081a 0x15dc00185610082 0xdc14f821b011a) (w 0xfa42e24051801e 0x65403e8e8680ab 0x15406eca1315da 0xb842c082bd0126)))) (q (q (q (w 0xa7c10d80c90ac2 0x156046800f006e 0xaf4279809301a1 0x18c02a804100a2) (w 0x86c04683e90ac2 0x106007829f006e 0x7b4052806501b9 0x167c6ba809309ce)) (q (w 0x92c1c489c119de 0x15840208245049a 0x86c064808d0b16 0x106007829f006e) (w 0x11cc39f871f0471 0xc82028c2c90902 0x15647e865b1456 0x11cc43a83910fcd))) (q (q (w 0x14602a848100a2 0x21d445780d3116d 0x36b4016873e80ab 0x62443e88251102) (w 0x1c402a84810592 0x351a016c5610982 0x3084151834b05fa 0x1b1c3648a9d0d1e)) (q (w 0x196c083818f06ca 0x23f449387f5110e 0x1441ed8055005a 0xdc10085770ac2) (w 0x1304064800f053e 0x10400d80d700e2 0x10406b809f011a 0xb417386d2805b))))))))) (q (q (q (q (q (q (q (q (w 0xa7c00783e90b16 0x188c6a34041806e 0xf3c50740518cf6 0x3aa031c7670e3e) (w 0xbd41188063035e 0x13042b083dd0582 0x804046801b00a2 0x162c01682e70006)) (q (w 0xdc14f800f07d2 0x2d404c40418082 0x130402080a90aee 0xb417380d70036) (w 0x23401b83e90b16 0x18542b0829f001e 0x5c60d80ca805b 0x24246ca80de8083))) (q (q (w 0x35c2e7809f0082 0x104400d847700a2 0x18541ee8ad705ce 0x162c2bb80030ac2) (w 0xfa401b82f30402 0x3c2be802d001e 0xb7c1c283d28083 0x18e01b802d0036)) (q (w 0x1961008cf51bf9 0x25e439d848108e5 0x284c0d582730d96 0x35d42cf85c5080a) (w 0xaf465d815d0126 0x33d461983a107a6 0x144311844905be 0xfa400185610cf6)))) (q (q (q (w 0xb400b80370402 0x3c14f80630082 0x19616f806480a3 0x1fa40d880cb0131) (w 0x19406b80170c2a 0x15dc2b0829f00a2 0x18c0168037001e 0x66c2e88aec806f)) (q (w 0x27145308175027e 0x297c1528e870eb6 0x3a2c42c8e8680a3 0x6bc3ad819b15da) (w 0xc1c02887e903a6 0x18c02085770246 0x1584007802d002e 0x3e007857d006e))) (q (q (w 0x17140d2804d042d 0x3e400d820b0006 0x18b2016c1cf001e 0x34cc4f4833709da) (w 0x226201bc00f0612 0x18ac120857d1a8e 0xdc06b8863013e 0x22c426087ef06ea)) (q (w 0x284c00b83090222 0x23d400782071222 0xc5e7890f0ac2 0x19ec7454041801e) (w 0x18fc745404d8006 0x52026c00f009a 0x278436782a916a2 0x297c04f82a50ece))))) (q (q (q (q (w 0xb940e982f701ae 0xf4c16083d50362 0x2044424015866e 0x19b41d48b290b9e) (w 0x193c4f585370f82 0x540d7875d1d0e 0xf540d886310cd6 0x19bc4424051866e)) (q (w 0x3a1c3278195055e 0x15542b9875b138a 0x37e40ea8a1714be 0x1042b080510036) (w 0xf540d8804d0cd6 0x1b02028c00f066e 0x20743ec8555012e 0x6c6fc81d5142e))) (q (q (w 0x1b3c5b7406387aa 0x1960d787d90ece 0x222c03187f9002a 0xf540d880511202) (w 0x1040078561066e 0x19200ac04d0cd6 0x24c2028c7f9037e 0xb9417b80d70cb2)) (q (w 0x18b424e835080c7 0xf4c0e9832f103a 0x1fe4028806307ae 0x19ac480888b156a) (w 0x35a031c64f00a3 0x14842438aab03f6 0x2e5c31640658cd6 0x194439830b0742)))) (q (q (q (w 0x1d6c3ae86cf138a 0x6fc28388770ece 0x18c43e87e30a6e 0x1e44439406380a2) (w 0x25c44289830afa 0x19632787c1078a 0x21f43f68b6f0f95 0x6bc3b386cf00ca)) (q (w 0x14433580630632 0x1584020804d002a 0x323c02f4051801e 0x2be41c1819a80c7) (w 0x2bb458789c50eb6 0x10474381950526 0x37e4026866b14be 0x3c00a80510036))) (q (q (w 0x1bf406040158ac2 0x6c6fc80150362 0x9200ac00f00a2 0x19ac52f85030526) (w 0x962b08041002a 0x544026c0b712ad 0x18b4198832f02aa 0x2e04577849d0866)) (q (w 0xc0b287810202 0x1d6c4e2800f0416 0x173c0ca80410ae6 0x1c7c52d84e30c02) (w 0x942b987670ec2 0x2aa400d82e90082 0x54281866b14be 0x26f2012c5610582)))))) (q (q (q (q (q (w 0x22bc40788970eee 0x15843358a5f004a 0xba416080150082 0xeb43de40258036) (w 0x225c47e87770cfa 0x1464578903101e 0x2be2032c0030cf5 0x24cc4538757019e)) (q (w 0x248c45f8a5f103e 0x94028806510a2 0x140c02080030ac2 0x6c17482c1002a) (w 0x15dc2be808e804b 0x1efc038cb1500a3 0x190419b83390c7e 0x540078561004a))) (q (q (w 0x132012c01b05d2 0x5540a885f1089a 0x2b9449f8dc504de 0xcdc19c863f1992) (w 0x82c10380030ac2 0x13600d82e9001e 0x18b4040c4ad00bd 0x94185804d011b)) (q (w 0x232012c00f0ac2 0x13600785610616 0x23627284ed02ad 0x18a4047c67b00a1) (w 0x26600a80030ac2 0xcc433d80510c55 0xc2b08099011a 0xd9a04cc015001e)))) (q (q (q (w 0x15840268099011e 0x1c2026c0150006 0xcdc19c863f011a 0x9405e804d0c82) (w 0x54007856105d2 0x13a40ad40258036 0x13b40ac404d82a2 0xce4198862d09ca)) (q (w 0x15a026c00f009a 0x3a2c50781950526 0x297c00a85030082 0x9400d80650ac2) (w 0x5542868058804b 0x2b9402f8dc50016 0xccc10185611992 0xefc26140578672))) (q (q (w 0x3a2c7438a0f032a 0x158401286310c7e 0xb042818041001e 0xcdc0314025802a) (w 0xc2c04040598616 0x15a031c561001e 0x134031862d127e 0x3c2b0830b00b2)) (q (w 0x6541df85c080af 0x98a02cce8b141e 0x554302842b0afa 0x18bc2bb805909e6) (w 0x18c419983390f7e 0x140c020800f0406 0x158452f80250036 0x18e00a81db009a))))) (q (q (q (q (w 0x1584215829304c5 0x54020800f0406 0xcc01882bc80e3 0xa4c2aa80be8063) (w 0x13403180310856 0x10400782030ac2 0x15c012801b0a06 0x1c2019c01503b6)) (q (w 0x139427681530062 0xcd44cb862d0aee 0x3c0198337065e 0x540ed80250036) (w 0xc431f80648063 0x32540284031801e 0x16040ff8cef0b2a 0xa4c00d4033840e))) (q (q (w 0x3c2568bbe80a3 0x1584028803280af 0x9400d8015001e 0x15c03280a70062) (w 0xbf418581c88067 0x10400780330c56 0x19452f80150a06 0xcfc68640338ac2)) (q (w 0x504445881d0e66 0xaf2028ca0f1d16 0x46427880b30b32 0x14402f84ad006a) (w 0xcdc1998031004a 0x297c02c84f30672 0x18fc31885610036 0x54281800f0066)))) (q (q (q (w 0xc0465640258082 0xc618780590c8e 0x35c24e809f05d9 0x6541498acf02ca) (w 0x10474380310c62 0x297c01280150a06 0x1d3458740318ac2 0x283c0ca8aed15a6)) (q (w 0x15840188e871d16 0x9400a82310a06 0x960078003179e 0x2b3c018c4eb0b41) (w 0xc431440338afa 0xc42bb80b48063 0xccc30a80330152 0xc2c02082a10036))) (q (q (w 0x4a018c561001e 0x29ac30880550312 0x2e404580bb0152 0x67c0d1804903ba) (w 0x8ac00480d504ea 0xa8404f801b0062 0x81c10185610c2a 0x945e780150082)) (q (w 0x3c198830b0006 0x283c17f88a48027 0x240a018c64f1d16 0xbfc439403381f6) (w 0xcc0188e8b141e 0x21d417888728063 0xd617884f68067 0x1f9c4478b1d116d))))))) (q (q (q (q (q (q (w 0x3a2c29b8033006a 0x2140d180610582 0x2f3c0208561034e 0xcc41858003004a) (w 0x5400980d7001e 0xd94231834a806b 0x1fb402e8903112e 0x1e2a024c87d115e)) (q (w 0x12401a81ff044e 0x1042b080310126 0xc2c17e8003179e 0x35c14980a7061a) (w 0x3c19980150026 0xcc1e28e808093 0xb04019ce8b023a 0x1e2c15c809300a3))) (q (q (w 0x7fc0cf8227039e 0xc2c103827b0316 0xccc053830d0662 0x1ac05781a280ab) (w 0x1bc02882ba80af 0x1460cf81a3039e 0x1b416081cf0065 0xce02b805100c2)) (q (w 0x14603681cf0975 0x1f643ed8e6714a1 0x67c0e787c50f86 0x154019809700a2) (w 0xce18683310616 0x158414980491d0e 0xc0128bcf0082 0x4c06b800f0666)))) (q (q (q (w 0xd41424049802a 0x2f3c02085610062 0x124107830b0006 0x5400980d70526) (w 0xa4c019800f0666 0x945e780410ac2 0x35c00783330006 0x158474380150026)) (q (w 0xc6036819e8027 0xc3401881b10025 0x94007830b0662 0x2bb2009c5610006) (w 0x146c5f2849d1452 0x12740638aec8067 0x35c278826f0ada 0x21dc080809f09e6))) (q (q (w 0x1b3c3ad81a90356 0x14dc0198755138a 0x7fc7438e8b081a 0x1040018bcf127e) (w 0x5e40ae8a030ac2 0x3c1cf82530742 0x110201ac013004a 0x12657b85190872)) (q (w 0x8d41a28131148d 0xebc4d882f10cba 0x4fc7458a0f042a 0x15dc18e857d02e2) (w 0x1d6c2b884f9129a 0x27143678695152a 0x1d3402487550ea2 0x18ac316849d0092))))) (q (q (q (q (w 0x540018bcf0026 0xd42b0800f0082 0xcc4e782128093 0x283c27c8171075e) (w 0x4c02486311d16 0x10400a8003179e 0x15847438035001e 0x9dc29b8e8a8067)) (q (w 0x3c5e780410066 0x37cc02640338006 0x69432083370116 0x6c4009820b0c5a) (w 0x130449f80f9131e 0x945e780150066 0xc2009c003001e 0x4c27684ad005a))) (q (q (w 0x263c26080f9127e 0x945e780330362 0x3c0018561002a 0x4c1f384908027) (w 0xb0404f8068802b 0x1d403c8cd90c26 0x15f4114859501ae 0xcf41058561006e)) (q (w 0xf9c00b81110982 0x83c19a84a7095a 0x15dc001867b06b6 0x13b41ab83370c56) (w 0x5400780130612 0x158400a803103ba 0xcd42568111002e 0x4c18484ed06ae)))) (q (q (q (w 0x16a00ac003001e 0xcdc31580370afa 0x13b41ab801500be 0x12b400780130612) (w 0x1b3c16540158ac2 0x7740d780310ece 0x59468240258982 0x32b427e811b0c8e)) (q (w 0x1b1c4a2875b0ae2 0x1612016ca5f0596 0x19b41ef84b70766 0x146c10983410f4e) (w 0x13f408d86470bf2 0x1e042b882a50832 0x1d6c36389eb144e 0x21a018c1a9128a))) (q (q (w 0x1d409b809f0186 0xdc2be80d70686 0x68c0ae8031156a 0x15fc012802d010a) (w 0x276c1ab804b0202 0xcdc19c863f127e 0x54316862f0c62 0x5c18481110982)) (q (w 0x3c0208013067a 0xe30a85610006 0x1732007c2e30979 0x262a009c5c701d2) (w 0x376200ac04f002e 0x962b8857508fa 0x35b2016c41901e5 0x19ea018c07f04f2)))))) (q (q (q (q (q (w 0xb42b84033866e 0x1d6c1e683cb0ae6 0x1b1c4a286bf0e2a 0x58c029402d875a) (w 0x229400b88bd075a 0x58c0d48101103a 0x368201ac81d114a 0x222c08980150006)) (q (w 0x20744528163006a 0x207445285e30da6 0xc4c07289e8806b 0x1064dc8254806f) (w 0xae2005c00b1a15 0x126111826105ba 0x378a025c64b000d 0x262a026cc5f044e))) (q (q (w 0xc003404f8006 0x24c1598afe80a3 0x15e19789e880ab 0xe9202cc3f30439) (w 0x168c02a405b89ae 0x6ec0cc405598d2 0x7f408b8ab280bb 0x282a02fc01704f6)) (q (w 0xc2db4063802e 0x18e00b88bd00c6 0x34cc4348309001d 0x14cc29a89f4801f) (w 0x1a62c8842880cb 0x278a035c62f000d 0x19bc509406d984a 0x1be495881d1202)))) (q (q (q (w 0x1bc0db84250ea9 0x86c5f0806d117a 0xafc4458da10582 0x1cc4908a3b00c2) (w 0x18603d817b0306 0xde01b80390eb1 0x24c42aa81c116fd 0xd7425f87d90b46)) (q (w 0x348c3cf80a30b3e 0xfc58987590076 0x18c15c82c1006e 0x1844908a3b044a) (w 0xee0278da0806f 0x30442bd4037806e 0xfc58987590ada 0xdc01d8a73044a))) (q (q (w 0x31244fe8d3c809f 0x152030c8dd00ce 0x6b43658a5b0e76 0x24c424280610202) (w 0x2449084cd060a 0x7041608093044a 0xe9c03180a10fb2 0xdc51d82250572)) (q (w 0x9bc01bc03b009e 0x15842a488f0809f 0x2843ac40558302 0xac429340618146) (w 0x237401b826d03d2 0xfa033c04f0af6 0xe40f4406d8ac2 0x237401b898904da))))) (q (q (q (q (w 0x1584478806d0073 0xc478405580aa 0x2ac0a580670072 0xfc5898da08007) (w 0x5e401b82b5185e 0x154480807d103a 0x184027892b0126 0xe48780030fb2)) (q (w 0xde17082db02ed 0xe624189b50331 0x1a027ca19000d 0x18b400340558612) (w 0x19e2be800680c3 0x1a036c6150af5 0x189c003406f8c46 0x1ce188800680e3))) (q (q (w 0x1a03ac313000d 0x8cc00340798d7a 0x1f65a1800680f7 0x191203fc615130d) (w 0x265c00340818c2a 0x21e2558006810b 0x1a045caf5000d 0x185401f408d978e)) (q (w 0x23e1e48006807f 0x1a04cc257000d 0x12bc00340a187da 0x2a630a80ee814f) (w 0x1a057caa9000d 0x185420540b594e6 0x2e62278006816f 0x1a05dcac1000d)))) (q (q (q (w 0x43400340bd81b2 0x30e5008006817f 0x1a063cbcf000d 0x185400540318062) (w 0x3e00780068017 0x12a003ce27000d 0x1a41aa404b8c2a 0x1a61038203066e)) (q (w 0x19f433d85e71a11 0x13ec57340c98416 0x6e443f40cb9c7e 0x161c5ff40cf9006) (w 0x33c0d88df913ca 0x346124859e819f 0x2e2a069c96d0b7d 0x38c03540d5883e))) (q (q (w 0x135c19c8e6901fe 0x1ec06a840281b3 0x1ee03384430bba 0x22c04383491105) (w 0x1644102858b0416 0x220a043ce450412 0x16342c586531356 0x3914028807c81ab)) (q (w 0x10042c8858b010e 0x30c70e8e5a80fb 0x303469040878416 0x16341ff83fb0c16) (w 0x153452e40dd8b1e 0xbf471887050e2a 0x81464883af0186 0x391406b82090416)))))))) (q (q (q (q (w 0x34841608d2d122a 0x1f444e858f0b16 0x82c104820510a6 0x34b203ec9d901ba) (w 0x30e104858f0b16 0x30c06a89ab010d 0x16d2043c58d0b16 0x30e2c6858b1356)) (q (w 0x30c06b854d1afd 0x27644298087122a 0x82c1028c91113a 0x1f448c89070412) (w 0x162c722808a80fb 0x1f62da807d0b22 0x1f603e80170b69 0x100a043c0170bad))) (q (q (w 0x1f42a7408b80fa 0x3603e800c8187 0x152a06ac07d1735 0x1f464340dd80fa) (w 0x38603e8d8281bf 0x64a071c07d0911 0x1f435640e580fa 0x3ae03e83ea81d3)) (q (w 0x13fa077c07d1381 0x1f405c40f380fa 0x24603e80908173 0xda07bc07d0dc5) (w 0x1f4007403780fa 0x1ee03e807a801f 0x230203ec64b11b5 0x1f446d80510c9a)))) (q (q (q (w 0xf3c10681ac80fb 0x21d207cc71f0d9e 0x6aa07dca0d00c6 0x359207ec09b02de) (w 0x158a07fc07d0206 0x25440d5410380a2 0x43609388a0820f 0x1b3c3ad8bc10069)) (q (w 0x1da46f4873f1442 0x1f6407681630906 0x158400a88a5103a 0x5432680f10182) (w 0x1a2453f40358ac2 0x2fec00f83ab013a 0x9540d6816902da 0x200c0848afb00c6))) (q (q (w 0x204c40287fd1016 0x1b3c38f8561002a 0x1f42ba87670d6e 0x7c1db86868183) (w 0x9540af8161013a 0x21cc57d81ad00c6 0x226c41488931b56 0x1adc38f80c1028e)) (w 0x1b3c2b080150caa 0x30603e85750ece 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,102816082419832),(3,1058463571317407858),(5,6863013050369096867955),(6,98967590600839),(7,1085468677548400754),(9,1058470170803470504),(10,14362820694),(11,1581239),(13,1425561),(15,29233222134314316329596799643072931738253458063370),(18,1010265462141132823407404531744),(19,532372856547274895651708911754),(20,1139531664554606765),(21,36271648728984866989113378),(22,390660774542806199975480254115423709274138),(24,8633918500243380732018),(25,139102986379445),(26,120409006768272),(27,810745251450986638),(28,436899743537479697),(29,182),(30,96218610016391),(31,1753203),(32,106694861741912482552184864),(35,824257699802054806),(36,8892172917275381571719),(37,991347),(38,131956563370119),(39,129758144053362),(40,1761394),(41,453138950417373309717425946650),(42,100617462112370),(43,833266548525621398),(44,16617317561419301641822431885672923142),(45,74055451198996002899206298),(46,157231840673809),(47,4746564224211610338390597006606470),(48,134154512908402),(49,1499200),(50,117269494288334069109948482),(51,15772442738),(52,134702456807590),(53,124258908258418),(54,15705333875),(55,134705409581170),(56,124808731189362),(57,102816619585650),(58,100617327632498),(59,8338892193903838355629),(60,1017928977057505394),(61,9335137998014544101490),(62,67),(63,6863013045421294633075),(64,134706013569139),(66,1135031363327901810),(67,1581171),(68,1139531664286146733),(69,116561924391106),(70,1139539910623404146),(71,9003029023752843591794),(72,70729023460508926341406892),(74,2398288421856619970577),(76,8670933585580402983026),(80,129206173671538),(83,1017933924591100018),(84,7785363769252576936051),(87,107214867447922),(89,65288783350142316842197135),(90,842273747041992818),(91,6863013051470286495859),(92,73752629421246096021512306),(93,102816619380850),(94,56524034345510701504708722),(95,1139531116543623282),(96,36391389299081586839025632347173421081),(97,1139532216458084546),(98,8633913992245639692430),(99,139102986346610),(100,9335137989766931824821),(101,3579060207450853736473),(102,124258102993071),(103,7121262963801603883041),(104,108863530803366),(105,13356284967165610442826),(106,1139532215182966941),(107,1425454),(108,1103506163989913714),(109,127242468005662085500534803),(110,98968060395688),(111,810744701695393960),(112,842274297670369430),(113,6899906541266771706006),(114,9335137998013805789329),(116,98967590625448),(117,1135006073687965810),(119,6899915548466227757198),(121,98967926169768),(123,98967590600871),(124,130872677081342682534772758),(125,1572928),(126,157236269940747),(127,1841990940970115082),(129,1785970),(131,2398328957551801221134),(133,117659825176744),(134,1080964527627829306),(135,101167352135833),(138,117660294799507),(141,837753100084912186),(151,130869503854043088608698382),(190,1135035763588563019),(204,157232310435857),(217,9335137971623983227054),(218,61146921975057198405520127935715278882),(227,508942496047480849),(230,1771099123350495215630),(235,34155733468816078933450784),(236,986391134678147211),(243,873790146729820294),(244,873792345753075846),(246,124804368777350),(252,14905419600110310195234),(254,873793445264703622),(270,123314123386405014953541657),(272,12885884961),(278,810742502202146832),(303,10994736881380184383498),(308,138554908549300),(314,837765199746654346),(318,1053944579064422538),(324,4612122915974116999197),(325,14020088496554242351149),(328,7017998479299053705291418459914246),(373,1134992876058189917),(380,968375087236817043),(413,1080988169745588390),(416,1585320401255899168),(437,1058442131310518414),(496,23757406307),(503,14794739153262386675778),(515,1468220762355195910),(519,132504641470609),(520,132505111232681),(521,16107880560),(526,824254950418882710),(553,517249969260297448407461202620828797698114),(555,307042076882487431396084695084),(558,12986944724889504055321),(567,1504261105521393734),(608,12886147105),(618,1135026965348057115),(682,16107307089),(691,10201260056),(693,127556637876393),(694,124259243778183),(704,96768768483463),(705,8633913992795529773222),(725,1621361843598065704),(747,1491059),(761,1080994218401956012),(797,13724936103172250435636),(803,1134990677303369817),(804,138554908508340),(831,14351864145614343323654),(837,15089733908562725388294),(838,15089887040847405711394),(846,4169401058203879604246),(849,3350797),(850,3481873),(852,3547409),(855,3350805),(856,9335137975471669878941),(858,3449113),(859,3547417),(860,16107069552),(864,436899197002948622),(866,3023135),(871,3547423),(874,14499591248083033849922),(876,3187043),(882,3186987),(884,3350827),(887,3481903),(891,3350833),(903,1504255606821888014),(904,3350845),(909,10201489432),(911,3547457),(912,3187015),(917,14942313105852063088706),(925,3481935),(926,581890458266291085233160863878),(940,80273610948728),(948,53332219740177),(961,292764765258956817),(970,3416435),(975,968374537145409671),(982,29319845736440269613047867),(987,100616656593031),(1040,129205167038618),(1043,819735405792378934),(1059,333304857480085518),(1071,1080988167665213608),(1074,1139543212648169673),(1076,101167352119471),(1077,101167352119342),(1083,12987070831177367224352),(1140,1053944579064004651),(1186,3383583),(1190,1288079525166710806),(1197,1585320401054597185),(1200,100617260703894),(1217,1288079525166710798),(1220,1491031),(1221,1753270),(1223,12886081569),(1238,2398346971950310670350),(1250,3383643),(1257,100617126535338),(1259,1085468127255666827),(1262,16913186940),(1268,100617260753046),(1269,3416445),(1272,1753184),(1274,14315123807345938333762),(1290,1058470171944280203),(1294,100617126535310),(1296,3383631),(1297,3579064711052293046286),(1299,3416411),(1302,360326455244308494),(1303,1139543210634641553),(1304,132504440135849),(1308,127556637876399),(1309,100617059385486),(1313,1597606),(1314,2398328957551801188366),(1321,1085468127255675049),(1325,3481969),(1328,3383659),(1331,105565532897453),(1334,102816753819802),(1349,1085497266260017296),(1369,105565532823704),(1377,123617277192009961460531234),(1380,37781330205426611501801486),(1396,3579064711049474424846),(1405,3579064711049474424854),(1406,1657386792527921249),(1409,132506319249577),(1425,102816619602074),(1434,157232310468625),(1476,8670987639222433071242),(1480,1085496716772614289),(1481,132506319511753),(1493,100616656593046),(1494,118209782292633),(1518,7158165463547868733606),(1522,1558304301117038618),(1524,309519165923712737481087778833),(1529,114859759342597481028821024),(1533,11806208973589042167833),(1534,122105197422654854925770786),(1537,9664618512),(1548,1085463728604979342),(1553,29319845736440270149992480),(1568,114912589840528),(1572,101167352111254),(1609,824256600088977543),(1612,124259176595590),(1616,6862977020473640075402),(1618,1139539913509036205),(1620,1585329197751664672),(1628,1504261105521393678),(1635,1085496717980590253),(1641,139104396075228),(1645,131957033476264),(1650,14362542169),(1655,96768768655499),(1683,842269349196734606),(1689,101167352135855),(1694,98967590600824),(1704,139104395952301),(1708,124806650757288),(1731,1017931175812210822),(1733,120409946644614),(1745,942176),(1766,130304410247341),(1775,6863017558368784269427),(1805,132506990485670),(1820,1085496715094909101),(1821,139104060121269),(1823,1288077325338148889),(1825,824254950418817166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2082397 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xe8c6938e4301d1 0x3a6049809f01ae 0x3b60d480fd01fd 0xfba078c07d0d15) (w 0x1f4395411180fa 0x46603e89f48227 0x19fa08ec07d0da9 0x1f422b412180fa)) (q (w 0x49603e84528247 0x7a093c07d0439 0x1f4012401f80fa 0xb603e802c804b) (w 0x162032c07d00c9 0x70c01c405980fa 0x1f60df80ca8073 0x49a028c0510131))) (q (q (w 0x2664ad85730a6a 0x211a065c56113b9 0x3062095c17d09aa 0x19c04240a38146) (w 0x4de3258220810b 0x7a209ccd590025 0x2e2413e40af815e 0x7b43298879019a)) (q (w 0x4ee0f483e507c6 0x33413e80a104e9 0xf8c0f6813b015e 0x2372050c1e907ca) (w 0x7a405080bd0096 0x7a432788dc8097 0x64025c04b104e 0x3ea00cc0270f3e)))) (q (q (q (w 0x106c0154027948a 0xf341e78ca9064a 0x62015c7150eb6 0x8944348271065e) (w 0x15c624401993a6 0x28ec049810680af 0xb046ef80f306ba 0x322050c225016e)) (q (w 0x5ac09040af81aa 0x3ce0368b92816f 0x15840818cd3015e 0x34f417a8410815f) (w 0x20746a880af0277 0x1584081864b11ba 0x1584081864b1272 0x158435c8102815f))) (q (q (w 0x4f40578c02827b 0x15c443b85310a72 0x2ba09fc5610206 0x50629885370a72) (w 0x3ca0a1c09d0521 0x24e405780d510ca 0x40c325881d11ba 0x186c06940af8ac2)) (q (w 0x1eb4611815d114a 0x192c495843917ca 0x5c459188a481a7 0x50c0d540d582ba) (w 0x3cc06a813a81e7 0x1f640a080d31722 0x1584081864b109a 0x298409e801701f6))))) (q (q (q (q (w 0x1d9c3ad86cf138a 0x34e23b847d027e 0x89402b80370579 0x24c04f810101ae) (w 0x1d9c3678ae90352 0x16bc2b5413b8aea 0x10cc49588210272 0x11cc2388cb9080a)) (q (w 0x57406a88a501d2 0x40c3258c0302e2 0x4ec60140e98ac2 0x28842b0810301d2) (w 0x34c09e85750eb6 0x87c126859e81a7 0x2c8c41080e301c2 0x404202892b114a))) (q (q (w 0x192c0d684731972 0x288424085610206 0x32a43b386cf0eb6 0xda070c17102ba) (w 0x35c11282bd01aa 0x4ec0708093013e 0x12042b081030c96 0x34c2b081031806)) (q (w 0xf3c09680b081a7 0x312402b838e81ab 0xb4c06b810d1462 0x40420280d5058e) (w 0x1aa4510803908e6 0x1d9c3ad85170e3e 0x1da42ba8a2302e2 0x4a40698483012e)))) (q (q (q (w 0x356201cc01701f6 0x15b400580491462 0xaf467780a5081a 0x35c086822500ae) (w 0x260c16082c70202 0x40c367812f00ba 0x2ac00b80fb0ac2 0xb34041400b812e)) (q (w 0x10c35280b1015a 0x1c8459a84070d96 0x10ec08c85170d46 0x11cc1a085730132) (w 0x1b0439f87670e1e 0x2a021c483012e 0x25c021812f05a6 0x5c07d84db0906))) (q (q (w 0x2e01c85050a02 0x16438881f10781 0x41429b8535024e 0x10d439081188087) (w 0x28842398471080e 0xb3c02185730eb6 0x41409883cf0796 0x1b3c07e8983035a)) (q (w 0x1b0428285010e3e 0x48c57e40438902 0x12616882cf0b56 0x180c300828f0055) (w 0x1438a8049079a 0x1dc40d58407128a 0x47429b85170e42 0x32e41a085730232)))))) (q (q (q (q (q (w 0x1d9c3c9847308e2 0x141428080430e7e 0x48c30040058902 0xae39f879308de) (w 0xdb4098894d0781 0x1c7c36783cd079e 0x1b140d4402b8056 0x3c42d5816b0c06)) (q (w 0xac0f781f301fe 0x1c843888771080e 0x14d40328127023a 0x141428085370a72) (w 0x1404e809b0902 0xdc442681b48057 0x296c1e683cf06da 0x15cc3b387610e3e))) (q (q (w 0xae24085050056 0x35c01582c11439 0x192c0028093013e 0x34cc17e80da800b) (w 0xb041e7835d0266 0x251438a8225057a 0x4840d484a30d92 0x27c04d80d700b2)) (q (w 0x141403285350126 0x5bc05b402b945a 0x19439084070056 0xbf430f402b8a0a) (w 0xd741b68d330c76 0x10e155810701ae 0x1b413280190271 0x33443489d3049a)))) (q (q (q (w 0x662b081031472 0xab45fe8bfb04bd 0xb0400c80d70586 0x145428b83e10086) (w 0x32e4202802f0866 0x1cec38a847308e2 0x1b2c4a287950dde 0x27408281ad0d8e)) (q (w 0x3ec325802b0002 0x136c2b08103002e 0x1b9436c81130a6e 0x14d4088879700ca) (w 0x213401c85010a0a 0x62b081030c96 0x141407980e90279 0x3ec01c80050016))) (q (q (w 0x136c2b08103002e 0x271451087670d9e 0x213400085730eb6 0x62b081030c96) (w 0x38ec17c873d0235 0x1774072802d0b96 0x1f644958647015e 0x40c325812911ba)) (q (w 0x24c400b80fb0ac2 0x7430b8433024a 0xa4428d8be50a3a 0x3b43638a2713d6) (w 0x49c23b800b0c96 0x14000856508f2 0x141426d801701f6 0x158408180390a02))))) (q (q (q (q (w 0xf3c15682d48033 0x7dc0fa836d04be 0xae17487d8803b 0x26b2016c869021a) (w 0x2fcc56181f90516 0x1b1c4f589450e2a 0x11409a402f835a 0x2fcc07a802f06e2)) (q (w 0x1ad436389eb0d5e 0x6b44a287150d92 0x11d421c801c805f 0xcac09a80230042) (w 0xf3c1e582870782 0xb045fe886a803b 0xaa401680d68043 0x7e401083cd0506))) (q (q (w 0x741ae836d06e2 0x1bbc39d8715005e 0x1b2436589450d6a 0x3fc078809d035a) (w 0x5c40b7816b02ca 0x14005864b0032 0x1584081801701f6 0x1404089856509b6)) (q (w 0x1c4437b86e90a0a 0xe40008479024e 0x1584081864b109a 0x24042b081030bae) (w 0x247c2b081030c96 0x62b081030c96 0x99404086790255 0x14c04989d3075e)))) (q (q (q (w 0x5c42028ca10142 0x1fc45284f10022 0x373411280630152 0x15c5d689e901ba) (w 0x192c480801b023e 0x3ba002c5610206 0x15c32580050006 0x158408182251892)) (q (w 0x1b2002c11f0036 0x33406e8cdb1c72 0x139c4f480571472 0x6c08f8bad000a) (w 0x40c38d85610206 0x40c2eb80010ac2 0x104406f40018ac2 0xba4171822c800b))) (q (q (w 0x368c0814005800a 0x33a000c0010ac2 0x4dc00d80170ca6 0x2e00085610206) (w 0x13042b080870205 0x182000c00b0002 0x342005c337065e 0x42b14011847e)) (q (w 0x760008ce48033 0x1faa010c001007d 0x1adc00f40238ace 0x1d9c0b6871f0d9e) (w 0x13a00fc45d15f6 0x14407b85e504d6 0x24000808d000e 0x1a7402680d68013))))))) (q (q (q (q (q (q (w 0x1ec05389310eb2 0x42446e80670012 0xaa004c00111e2 0x2acc00f85830906) (w 0x247c112800f06ba 0x229400b88bd109a 0x4478801d0212 0x42c06180c88057)) (q (w 0x1844208840f0bd2 0x73423b87d90582 0x23a404f807d012a 0x22f446e802b01ae) (w 0x740848009002e 0xda016c00111e2 0x31c43487d90126 0x154c1ae8199035a))) (q (q (w 0x35c060801f0d9e 0x32a434e84810ece 0x8400e802d1262 0x5c45e884d123e) (w 0x447880190212 0x154042401f914a 0x2c0c71c800f01d6 0x1a34012402d80ce)) (q (w 0xb1438a875b17f6 0x38fc4d689450586 0x961d78109013e 0x4033802d0675) (w 0x104654402d844a 0x35c016802b1262 0x7c06583af004a 0x2374010801d114a)))) (q (q (q (w 0x5c45e884d123e 0x7e00088f10032 0x3bc01980690171 0x400182251a66) (w 0xa4018402580e6 0x25143ad85710a62 0x2401280d71c7e 0x26039800111e2)) (q (w 0x3bc536852b0015 0x1cc00182251a66 0x2e0bf80ba8007 0x25143ad857105d6) (w 0x2400180d71c7e 0x7400088f1003e 0x12001c0190042 0x120c29884130066))) (q (q (w 0x15d42b88ca908ee 0x40455980f90ece 0x411289e91a66 0x22a002c017003a) (w 0x1f241608a2f081e 0x22b44618783004e 0x6cc02340098002 0x24080835712c2)) (q (w 0x35c04f81d70826 0x22b400e80bf000a 0x400a8073002e 0xa24005880c800b) (w 0x6400e80050196 0xc00b88ad06ea 0x19340108001002a 0x44f840038006))))) (q (q (q (q (w 0x12001c003000b 0x262c00180630396 0xe00080230002 0x3262002c0170075) (w 0x26000800d01ee 0x8941bd805506a9 0x12a005c0210006 0x1edc4eb8a53022e)) (q (w 0x52006c003083a 0x262200bc0011312 0x54001801b0016 0x39c059400b8002) (w 0x36413481e700d6 0x14a41b58a67194a 0x285419d804d07ca 0x2403b8cc7011e))) (q (q (w 0x8400080670026 0x6400180350036 0x17c03a89e8803b 0x33bc4e9801f83fa) (w 0x3c17480a30122 0x3e1128a430042 0x2f744e98581003d 0x217c6ac82db19de)) (q (w 0x841128a43001e 0x266ac8008801f 0x6c00e800f002d 0x2c00c8003006a) (w 0xf40038582802f 0x4100821b05c2 0x76001801b0042 0x5e00c8035002e)))) (q (q (q (w 0x14b4291805b0c91 0x1dc0478ca50b92 0x4033801304ca 0x24001801b0042) (w 0x2b243ec40138032 0x14bc0ae864d114a 0x29464982fd00e2 0x33bc2a88c410196)) (q (w 0x2a2c3088e1b0d62 0x18c00a802105ba 0x373400c800100ee 0x89406280931486) (w 0x22200fc0030036 0x64001801b0aa6 0x24ac5f487d88047 0x32c32688a51262))) (q (q (w 0x263c00f85550046 0xc00d8063001e 0x640048001002a 0x262400b800b0026) (w 0x19da004c001002a 0xebc0e3400b8aa6 0x193445287d91262 0xfdc2f9800b0196)) (q (w 0x1c03780111b16 0x361c080810f10d2 0x2eac1c087b7001a 0x5400c802100c6) (w 0x6c10d82010002 0x544c4801d0006 0x1e00480170002 0x2f403c852b0169)))))) (q (w 0x2ea004c02103da 0x7646498009022a 0x6c010800100e6 0x1c4c580190006) (w 0x50002 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h15 h39 h59 h79 h94 h95 h112 h115 h119 h124 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2082397 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3943,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z906 82),(R u98 Z1742 98),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R Z270 u2 2),Z4042,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u18 Z1077 18),(R u39 Z2019 39),Z3318⟩,⟨⟨Z512,(R Z4131 u124 124),Z512,Z512⟩,Z1247,Z2236,Z3575⟩,⟨Z663,Z1428,Z2541,Z3813⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3981,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u115 Z953 115),(R u98 Z1827 98),Z2946⟩,⟨⟨Z329,Z4061,Z329,Z329⟩,Z1129,Z2076,Z3378⟩,⟨⟨Z554,(R Z4150 u124 124),Z554,Z554⟩,(R u18 Z1293 18),(R u111 Z2303 111),Z3620⟩,⟨(R Z721 u94 94),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R u115 Z2646 115) u119 119) u123 123),Z3856⟩⟩,⟨⟨⟨Z139,Z4007,Z139,Z139⟩,(R u82 Z998 82),Z1877,Z3001⟩,⟨⟨Z398,Z4081,Z398,Z398⟩,Z1182,(R u34 Z2135 34),Z3456⟩,⟨Z594,Z1349,Z2342,Z3697⟩,⟨(R u15 Z785 15),Z1525,Z2732,Z3901⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4024,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1051,(R u98 Z1937 98),(R u59 Z3080 59)⟩,⟨⟨(R u65 Z440 65),Z4102,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1214,(R u59 Z2180 59),Z3505⟩,⟨(R u15 Z620 15),Z1397,(R u127 (R u111 Z2420 111) 127),Z3761⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R u1 Z1669 1) 34),Z2783,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3947,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z912 82),(R u115 Z1780 115),Z2904⟩,⟨⟨Z287,Z4047,Z287,Z287⟩,(R u18 Z1088 18),Z2026,Z3325⟩,⟨⟨(R u15 Z519 15),(R Z4136 u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,Z1265,Z2247,Z3594⟩,⟨(R Z668 u79 79),(R Z1443 u124 124),(R u34 (R u18 Z2561 18) 34),Z3826⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3985,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u115 Z963 115),(R u98 Z1837 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4065,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,(R (R Z1153 u31 31) u55 55),Z2096,Z3399⟩,⟨⟨Z565,Z4159,Z565,Z565⟩,(R u18 Z1303 18),(R u111 Z2313 111),Z3637⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z1501,(R Z2670 u51 51),Z3868⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4011,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z1009 82),(R Z1899 u103 103),(R Z3017 u124 124)⟩,⟨⟨Z405,(R Z4085 u112 112),Z405,Z405⟩,Z1191,(R u98 Z2151 98),Z3463⟩,⟨Z604,(R u59 Z1361 59),Z2354,Z3726⟩,⟨Z795,(R (R Z1628 u31 31) u64 64),(R (R Z2748 u119 119) u125 125),Z3907⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4029,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1058,(R u98 Z1949 98),(R Z3097 u64 64)⟩,⟨⟨(R u65 Z447 65),Z4117,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1218,(R u111 Z2203 111),Z3525⟩,⟨(R u15 Z630 15),Z1402,Z2450,Z3765⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 (R u65 Z1695 65) 98),Z2794,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3952 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,Z922,Z1799,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R Z299 u66 66),Z4051,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u18 Z1095 18),Z2053,Z3335⟩,⟨⟨(R u15 Z530 15),(R Z4140 u112 112),(R u15 Z530 15),(R u15 Z530 15)⟩,Z1274,(R (R Z2275 u112 112) u124 124),Z3604⟩,⟨Z681,Z1447,(R u98 (R u82 Z2587 82) 98),Z3831⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3992,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z972 18),Z1850,Z2965⟩,⟨⟨Z378,(R Z4070 u112 112),Z378,Z378⟩,Z1158,Z2112,Z3424⟩,⟨⟨Z575,(R Z4163 u124 124),Z575,Z575⟩,(R u82 Z1322 82),Z2329,Z3644⟩,⟨Z777,Z1507,(R u115 Z2683 115),Z3877⟩⟩,⟨⟨⟨Z175,Z4015,Z175,Z175⟩,Z1021,(R u34 Z1911 34),(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨(R u1 Z417 1),Z4094,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1200,(R u98 Z2158 98),Z3488⟩,⟨Z612,Z1375,Z2364,Z3738⟩,⟨Z815,Z1649,Z2755,Z3911⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4033,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1065,(R (R (R u39 Z1982 39) u47 47) u55 55),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z459,(R Z4122 u124 124),Z459,Z459⟩,Z1225,(R Z2220 u123 123),Z3542⟩,⟨(R u15 Z634 15),Z1411,(R (R Z2458 u47 47) u64 64),Z3794⟩,⟨(R u18 Z887 18),(R u98 Z1730 98),Z2801,Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3957,(R u65 Z32 65),(R u65 Z32 65)⟩,Z949,(R u34 Z1810 34),Z2922⟩,⟨⟨(R u39 Z310 39),(R Z4056 u112 112),(R u39 Z310 39),(R u39 Z310 39)⟩,(R u82 Z1114 82),(R (R Z2061 u103 103) u112 112),Z3351⟩,⟨⟨Z542,Z4146,Z542,Z542⟩,Z1285,(R (R Z2297 u47 47) u61 61),Z3616⟩,⟨Z701,(R (R Z1470 u31 31) u61 61),(R u115 Z2636 115),Z3848⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3998,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z983 18),(R u39 Z1866 39),Z2989⟩,⟨⟨Z393,Z4075,Z393,Z393⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z2125 34),Z3445⟩,⟨⟨Z590,(R Z4167 u124 124),Z590,Z590⟩,(R u82 Z1334 82),Z2333,Z3682⟩,⟨(R u15 Z781 15),Z1513,(R (R Z2721 u55 55) u61 61),Z3895⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4019,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1038,(R u34 Z1923 34),(R u59 Z3073 59)⟩,⟨⟨(R u1 Z426 1),Z4098,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1210,Z2166,Z3495⟩,⟨Z616,(R (R Z1392 u95 95) u123 123),(R Z2376 u112 112),Z3756⟩,⟨(R (R Z826 u79 79) u112 112),(R (R Z1657 u95 95) u128 128),Z2778,(R Z3916 u124 124)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4037,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1072,(R u39 Z2013 39),(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨⟨Z497,Z4126,Z497,Z497⟩,Z1229,Z2229,Z3553⟩,⟨Z650,Z1421,(R Z2511 u51 51),Z3803⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1736 98),Z2859,(R Z3938 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3944,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z907 82),(R u98 (R Z1745 u66 66) 98),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R Z272 u2 2),Z4043,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u18 Z1081 18),(R u39 Z2020 39),Z3319⟩,⟨⟨(R u15 Z513 15),Z4132,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1259,Z2240,Z3582⟩,⟨Z664,Z1432,(R u34 (R u18 Z2551 18) 34),Z3816⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3982,(R u1 Z92 1),(R u1 Z92 1)⟩,Z960,(R u98 Z1828 98),Z2947⟩,⟨⟨Z332,Z4062,Z332,Z332⟩,Z1130,Z2083,Z3380⟩,⟨⟨Z558,Z4151,Z558,Z558⟩,(R u18 Z1297 18),(R u111 Z2304 111),Z3632⟩,⟨(R Z722 u94 94),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2647,Z3860⟩⟩,⟨⟨⟨Z146,Z4008,Z146,Z146⟩,(R u82 Z1000 82),Z1886,Z3010⟩,⟨⟨Z400,Z4082,Z400,Z400⟩,Z1184,(R u34 Z2137 34),Z3458⟩,⟨Z597,(R u59 Z1350 59),Z2343,Z3703⟩,⟨(R u15 Z786 15),Z1606,Z2733,Z3902⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4025 u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1052,(R u98 Z1942 98),(R u59 Z3081 59)⟩,⟨⟨(R u65 Z441 65),Z4114,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1215,(R u59 Z2190 59),Z3506⟩,⟨(R u15 Z621 15),Z1399,(R (R u111 (R (R Z2430 u79 79) u103 103) 111) u112 112),Z3762⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 (R u65 Z1689 65) 98),Z2787,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3948,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z914 82),Z1781,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z288,(R Z4048 u124 124),Z288,Z288⟩,(R u18 Z1089 18),Z2028,Z3327⟩,⟨⟨(R u15 Z524 15),(R Z4137 u112 112),(R u15 Z524 15),(R u15 Z524 15)⟩,Z1268,Z2253,Z3595⟩,⟨(R Z670 u79 79),(R Z1444 u124 124),(R u98 (R u82 Z2577 82) 98),Z3827⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3986,(R u1 Z102 1),(R u1 Z102 1)⟩,Z964,(R u98 Z1838 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z353,Z4066,Z353,Z353⟩,(R (R Z1154 u31 31) u55 55),Z2102,Z3405⟩,⟨⟨Z569,(R Z4160 u124 124),Z569,Z569⟩,(R u18 Z1305 18),(R u111 Z2315 111),Z3639⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z1502,(R Z2671 u51 51),Z3873⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4012,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1010 82),(R Z1900 u103 103),(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨(R u1 Z408 1),(R Z4086 u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1192,(R u98 Z2152 98),Z3464⟩,⟨Z605,(R Z1362 u31 31),Z2361,Z3729⟩,⟨Z796,(R (R Z1629 u31 31) u64 64),(R (R Z2750 u119 119) u125 125),Z3908⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4030,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1059,(R u98 Z1950 98),Z3177⟩,⟨⟨(R u65 Z449 65),Z4119,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1222,(R u111 Z2207 111),Z3536⟩,⟨(R u15 Z631 15),Z1404,Z2453,Z3767⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1719 34),Z2795,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3953,(R u65 Z29 65),(R u65 Z29 65)⟩,Z934,(R u34 Z1801 34),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z300,Z4052,Z300,Z300⟩,(R u82 Z1103 82),Z2056,Z3337⟩,⟨⟨(R u15 Z531 15),Z4143,(R u15 Z531 15),(R u15 Z531 15)⟩,Z1277,Z2276,Z3613⟩,⟨Z694,Z1455,(R u115 Z2623 115),Z3832⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3995,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z973 18),Z1852,Z2966⟩,⟨⟨Z384,Z4071,Z384,Z384⟩,Z1161,Z2114,Z3427⟩,⟨⟨Z581,Z4164,Z581,Z581⟩,(R u82 Z1323 82),Z2330,Z3651⟩,⟨(R u15 Z778 15),Z1509,(R Z2699 u124 124),Z3878⟩⟩,⟨⟨⟨Z177,Z4016,Z177,Z177⟩,Z1023,(R u34 Z1917 34),(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨(R u1 Z421 1),Z4095,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1202,(R u98 Z2160 98),Z3489⟩,⟨Z613,Z1381,Z2365,Z3739⟩,⟨Z817,(R (R (R Z1654 u94 94) u95 95) u128 128),Z2757,Z3913⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4034,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1069,(R (R (R u39 Z1983 39) u47 47) u55 55),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R Z483 u2 2),Z4123,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1226,Z2223,Z3543⟩,⟨Z637,Z1412,(R (R Z2459 u47 47) u64 64),Z3799⟩,⟨(R u18 Z890 18),(R u98 Z1731 98),Z2802,Z3935⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3958,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u115 Z950 115),(R u34 Z1813 34),(R u59 Z2926 59)⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z4057,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,(R u82 Z1115 82),(R (R Z2062 u103 103) u112 112),Z3353⟩,⟨⟨Z546,Z4147,Z546,Z546⟩,Z1286,(R (R Z2299 u47 47) u61 61),Z3617⟩,⟨Z704,(R (R Z1471 u31 31) u61 61),(R (R (R u115 Z2641 115) u119 119) u123 123),Z3849⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3999 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z984 18),(R u39 Z1867 39),Z2991⟩,⟨⟨Z394,Z4076,Z394,Z394⟩,(R (R Z1179 u95 95) u119 119),(R u34 Z2128 34),Z3446⟩,⟨Z591,(R Z1337 u94 94),Z2335,Z3684⟩,⟨(R u15 Z782 15),Z1514,(R (R Z2722 u55 55) u61 61),Z3896⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4020,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1043,(R u34 Z1924 34),(R u59 Z3074 59)⟩,⟨⟨Z429,(R Z4099 u124 124),Z429,Z429⟩,Z1211,Z2170,Z3496⟩,⟨Z617,(R (R Z1393 u95 95) u123 123),(R Z2377 u112 112),Z3758⟩,⟨(R (R Z827 u79 79) u112 112),(R u34 (R u1 Z1663 1) 34),Z2779,Z3917⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4039,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1074,(R u39 Z2014 39),(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨⟨Z498,Z4128,Z498,Z498⟩,Z1231,Z2230,Z3560⟩,⟨Z652,Z1423,(R Z2512 u51 51),Z3806⟩,⟨(R u82 Z901 82),(R u98 Z1737 98),(R (R Z2880 u55 55) u64 64),Z3939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3945,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u82 Z909 82),Z1746,Z2897⟩,⟨⟨Z275,Z4045,Z275,Z275⟩,(R u18 Z1083 18),(R u39 Z2021 39),Z3321⟩,⟨⟨(R u15 Z517 15),(R Z4133 u112 112),(R u15 Z517 15),(R u15 Z517 15)⟩,Z1262,Z2241,Z3589⟩,⟨(R Z666 u79 79),Z1437,(R u34 (R u18 Z2557 18) 34),Z3817⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3983,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u115 Z961 115),(R u98 Z1829 98),Z2948⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R Z4063 u124 124),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,(R Z1150 u31 31),Z2088,Z3395⟩,⟨⟨(R Z559 u79 79),Z4152,(R Z559 u79 79),(R Z559 u79 79)⟩,(R u18 Z1299 18),(R u111 Z2306 111),Z3633⟩,⟨(R Z723 u94 94),(R (R Z1498 u94 94) u125 125),Z2664,Z3861⟩⟩,⟨⟨⟨Z149,Z4009,Z149,Z149⟩,(R u82 Z1007 82),Z1888,(R Z3013 u124 124)⟩,⟨⟨Z402,Z4083,Z402,Z402⟩,Z1187,(R u98 Z2145 98),Z3460⟩,⟨Z599,(R u59 Z1351 59),Z2344,Z3704⟩,⟨(R u15 Z787 15),Z1617,Z2736,Z3903⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4026,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1053,(R u98 Z1943 98),Z3085⟩,⟨⟨(R u65 Z443 65),(R Z4115 u112 112),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1216,(R u111 Z2197 111),Z3517⟩,⟨(R u15 Z622 15),Z1400,Z2446,Z3763⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 (R u65 Z1692 65) 98),Z2788,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3950,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 (R Z916 u66 66) 82),(R u115 Z1792 115),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z293,Z4049,Z293,Z293⟩,(R u18 Z1093 18),Z2029,Z3328⟩,⟨⟨(R u15 Z525 15),(R Z4138 u112 112),(R u15 Z525 15),(R u15 Z525 15)⟩,Z1271,Z2258,Z3596⟩,⟨Z671,(R Z1445 u124 124),(R u98 (R u82 Z2583 82) 98),Z3829⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3987,(R u1 Z103 1),(R u1 Z103 1)⟩,Z970,(R u98 Z1839 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z375,Z4068,Z375,Z375⟩,(R (R Z1155 u31 31) u55 55),Z2106,Z3417⟩,⟨⟨Z573,Z4161,Z573,Z573⟩,(R u18 Z1306 18),(R u111 Z2317 111),Z3641⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),Z1503,(R u115 Z2679 115),Z3874⟩⟩,⟨⟨⟨Z172,(R Z4013 u124 124),Z172,Z172⟩,(R u82 Z1011 82),(R Z1904 u103 103),(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨(R u1 Z411 1),Z4089,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1196,(R u98 Z2154 98),Z3465⟩,⟨Z607,Z1369,Z2362,Z3733⟩,⟨Z797,(R (R Z1630 u31 31) u64 64),(R (R Z2752 u119 119) u125 125),(R Z3909 u112 112)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4031,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1063,Z1955,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u65 Z450 65),Z4120,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1223,(R u111 Z2209 111),Z3538⟩,⟨(R u15 Z632 15),Z1406,(R (R Z2456 u47 47) u64 64),Z3773⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1720 34),Z2799,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3954,(R u65 Z30 65),(R u65 Z30 65)⟩,(R Z941 u51 51),(R u34 Z1802 34),Z2912⟩,⟨⟨(R u15 Z308 15),Z4054,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u82 Z1108 82),(R (R Z2058 u103 103) u112 112),Z3339⟩,⟨⟨Z536,Z4144,Z536,Z536⟩,Z1280,Z2281,Z3614⟩,⟨Z695,(R Z1468 u31 31),(R u115 Z2624 115),Z3835⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3996,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z981 18),(R u39 Z1854 39),Z2977⟩,⟨⟨Z388,Z4072,Z388,Z388⟩,Z1167,Z2117,Z3434⟩,⟨⟨Z586,(R Z4165 u124 124),Z586,Z586⟩,(R u82 Z1328 82),Z2331,Z3661⟩,⟨(R u15 Z779 15),Z1510,Z2700,Z3879⟩⟩,⟨⟨⟨Z184,Z4017,Z184,Z184⟩,Z1025,(R u34 Z1918 34),(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨(R u1 Z423 1),Z4096,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1205,(R u98 Z2161 98),Z3491⟩,⟨Z614,(R (R Z1389 u95 95) u123 123),Z2374,Z3741⟩,⟨Z820,(R (R (R Z1655 u94 94) u95 95) u128 128),Z2761,Z3914⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4035,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1070,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3220⟩,⟨⟨(R Z484 u2 2),(R Z4124 u112 112),(R Z484 u2 2),(R Z484 u2 2)⟩,Z1227,Z2224,Z3547⟩,⟨Z638,Z1413,(R (R Z2460 u47 47) u64 64),Z3800⟩,⟨(R u18 Z891 18),(R u98 Z1732 98),Z2804,Z3936⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3959 u124 124),Z88,Z88⟩,Z951,(R u34 Z1814 34),(R u59 Z2928 59)⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z4058,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,(R u82 Z1121 82),Z2064,Z3372⟩,⟨⟨Z547,Z4148,Z547,Z547⟩,Z1288,(R (R Z2300 u47 47) u61 61),Z3618⟩,⟨(R Z718 u94 94),(R (R Z1473 u31 31) u61 61),(R (R (R u115 Z2642 115) u119 119) u123 123),Z3854⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4000 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z985 18),(R u39 Z1868 39),Z2997⟩,⟨⟨Z396,(R Z4077 u124 124),Z396,Z396⟩,(R (R Z1180 u95 95) u119 119),(R u34 Z2131 34),Z3451⟩,⟨Z592,Z1341,Z2339,Z3686⟩,⟨(R u15 Z783 15),Z1515,(R (R Z2724 u55 55) u61 61),Z3899⟩⟩,⟨⟨⟨Z194,Z4021,Z194,Z194⟩,Z1044,(R u98 Z1932 98),(R u59 Z3075 59)⟩,⟨⟨(R u65 Z434 65),(R Z4100 u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1212,(R u59 Z2173 59),Z3498⟩,⟨Z618,Z1394,(R Z2378 u112 112),Z3759⟩,⟨(R (R Z828 u79 79) u112 112),(R u34 (R u1 Z1666 1) 34),Z2781,Z3918⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4040,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1075,(R u39 Z2016 39),(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨⟨(R Z509 u66 66),Z4129,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1235,Z2233,Z3561⟩,⟨Z653,Z1425,(R u115 Z2525 115),Z3808⟩,⟨(R u82 Z902 82),(R u98 Z1739 98),(R (R Z2881 u55 55) u64 64),Z3941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3946,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z910 82),(R Z1770 u51 51),Z2898⟩,⟨⟨Z281,Z4046,Z281,Z281⟩,(R u18 Z1087 18),Z2025,Z3323⟩,⟨⟨(R u15 Z518 15),(R Z4134 u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,Z1264,Z2242,Z3591⟩,⟨(R Z667 u79 79),(R Z1442 u124 124),(R u34 (R u18 Z2560 18) 34),Z3823⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3984,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u115 Z962 115),(R u98 Z1836 98),Z2958⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4064,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,(R (R Z1151 u31 31) u55 55),Z2093,Z3397⟩,⟨⟨(R Z560 u79 79),Z4158,(R Z560 u79 79),(R Z560 u79 79)⟩,(R u18 Z1302 18),Z2309,Z3635⟩,⟨(R (R u15 Z746 15) u47 47),(R (R Z1499 u95 95) u125 125),Z2665,Z3866⟩⟩,⟨⟨⟨Z159,Z4010,Z159,Z159⟩,(R u82 Z1008 82),Z1898,(R Z3015 u124 124)⟩,⟨⟨Z404,Z4084,Z404,Z404⟩,Z1190,(R u98 Z2148 98),Z3462⟩,⟨Z603,(R u59 Z1357 59),Z2345,Z3706⟩,⟨Z793,Z1620,(R (R Z2747 u119 119) u125 125),Z3905⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4027,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1057,(R u98 Z1948 98),Z3091⟩,⟨⟨(R u65 Z446 65),Z4116,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1217,(R u111 Z2201 111),Z3524⟩,⟨Z628,Z1401,Z2448,Z3764⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 (R u65 Z1694 65) 98),Z2793,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3951,(R u65 Z27 65),(R u65 Z27 65)⟩,Z917,(R Z1794 u103 103),(R Z2908 u119 119)⟩,⟨⟨(R Z298 u66 66),Z4050,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1094 18),Z2031,Z3333⟩,⟨⟨(R u15 Z529 15),(R (R Z4139 u112 112) u124 124),(R u15 Z529 15),(R u15 Z529 15)⟩,Z1273,(R (R Z2270 u112 112) u124 124),Z3602⟩,⟨Z679,(R Z1446 u124 124),(R u98 (R u82 Z2586 82) 98),Z3830⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3988,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z971 18),(R u98 Z1841 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z377,Z4069,Z377,Z377⟩,Z1156,Z2109,Z3420⟩,⟨⟨Z574,Z4162,Z574,Z574⟩,(R u82 Z1316 82),(R Z2327 u125 125),Z3642⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z1504,(R u115 Z2680 115),Z3875⟩⟩,⟨⟨⟨Z173,(R Z4014 u124 124),Z173,Z173⟩,(R u82 Z1012 82),(R u34 Z1910 34),(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨(R u1 Z415 1),Z4090,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1197,(R u98 Z2157 98),Z3467⟩,⟨Z610,Z1370,Z2363,Z3735⟩,⟨Z814,(R (R Z1631 u31 31) u64 64),Z2753,Z3910⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4032 u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1064,(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u65 Z452 65),Z4121,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1224,(R u111 Z2214 111),Z3540⟩,⟨(R u15 Z633 15),Z1407,(R Z2457 u47 47),Z3774⟩,⟨(R u18 Z886 18),(R u34 (R Z1729 u2 2) 34),Z2800,(R Z3931 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3956,(R u65 Z31 65),(R u65 Z31 65)⟩,Z948,(R u34 Z1803 34),(R u59 Z2915 59)⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z4055,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,(R u82 Z1109 82),(R (R Z2059 u103 103) u112 112),Z3341⟩,⟨⟨Z541,Z4145,Z541,Z541⟩,Z1282,Z2285,Z3615⟩,⟨Z698,(R (R Z1469 u31 31) u61 61),(R u115 Z2630 115),Z3847⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3997,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z982 18),(R u39 Z1855 39),Z2978⟩,⟨⟨Z391,Z4074,Z391,Z391⟩,(R Z1176 u95 95),(R u34 Z2119 34),Z3439⟩,⟨⟨Z588,Z4166,Z588,Z588⟩,(R u82 Z1329 82),Z2332,Z3680⟩,⟨(R u15 Z780 15),Z1512,Z2710,Z3881⟩⟩,⟨⟨⟨Z185,Z4018,Z185,Z185⟩,Z1037,(R u34 Z1922 34),(R u59 (R Z3042 u51 51) 59)⟩,⟨⟨(R u1 Z424 1),Z4097,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1208,(R u98 Z2163 98),Z3493⟩,⟨Z615,(R (R Z1390 u95 95) u123 123),Z2375,Z3745⟩,⟨(R (R Z825 u79 79) u112 112),(R (R (R Z1656 u94 94) u95 95) u128 128),Z2776,Z3915⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4036,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1071,Z2011,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z486,Z4125,Z486,Z486⟩,Z1228,Z2228,Z3551⟩,⟨Z643,Z1418,Z2488,Z3801⟩,⟨(R u18 Z894 18),(R u98 Z1735 98),Z2805,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3960,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u115 Z952 115),(R u98 Z1826 98),(R Z2937 u61 61)⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4060,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,(R Z1126 u94 94),Z2070,Z3375⟩,⟨⟨Z548,(R Z4149 u124 124),Z548,Z548⟩,(R u18 Z1290 18),(R (R Z2302 u47 47) u61 61),Z3619⟩,⟨(R Z720 u94 94),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R u115 Z2645 115) u119 119) u123 123),Z3855⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4004,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z997 82),Z1872,Z2998⟩,⟨⟨Z397,Z4078,Z397,Z397⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2132 34),Z3452⟩,⟨Z593,(R u59 Z1345 59),Z2341,Z3688⟩,⟨(R u15 Z784 15),Z1516,(R (R Z2726 u55 55) u61 61),Z3900⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4023,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1048,(R u98 Z1936 98),(R u59 Z3079 59)⟩,⟨⟨(R u65 Z437 65),Z4101,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1213,(R u59 Z2178 59),Z3500⟩,⟨(R u15 Z619 15),Z1395,(R Z2379 u112 112),Z3760⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 (R u1 Z1668 1) 34),Z2782,Z3921⟩⟩,⟨⟨⟨Z244,(R Z4041 u112 112),Z244,Z244⟩,Z1076,(R u39 Z2017 39),Z3317⟩,⟨⟨(R Z510 u66 66),Z4130,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1236,Z2235,Z3572⟩,⟨Z654,Z1426,Z2539,Z3809⟩,⟨(R u82 Z903 82),(R u98 Z1740 98),(R Z2882 u55 55),Z3942⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
