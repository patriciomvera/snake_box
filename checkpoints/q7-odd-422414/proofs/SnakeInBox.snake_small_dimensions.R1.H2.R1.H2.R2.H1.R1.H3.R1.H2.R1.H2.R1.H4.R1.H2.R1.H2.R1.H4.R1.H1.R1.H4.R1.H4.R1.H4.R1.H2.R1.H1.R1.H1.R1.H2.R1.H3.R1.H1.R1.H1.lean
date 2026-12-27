import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2577496 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3211601) (lf 155655) (lf 155655)) (node (lf 999887088878043278) (lf 15369715802) (lf 999887088878043278) (lf 999887088878043278)) (lf 139100906021045) (lf 14967038111)) (node (node (lf 112709673787531) (lf 9664053264) (lf 112709673787531) (lf 112709673787531)) (lf 1482925) (lf 15638012103) (lf 68726792233005)) (node (node (lf 117108525670547) (lf 15369224222) (lf 117108525670547) (lf 117108525670547)) (lf 35737416622125) (lf 6241820755) (lf 136905641074869)) (node (node (lf 50029859659795) (lf 12214681654) (lf 50029859659795) (lf 50029859659795)) (lf 12282380454) (lf 9150593986187843141784) (lf 3277077))) (node (node (node (lf 1543626759) (lf 3244381) (lf 1543626759) (lf 1543626759)) (node (lf 53328528777241) (lf 15436914790) (lf 53328528777241) (lf 53328528777241)) (lf 1441187618913452064) (lf 1089996469384528034)) (node (node (lf 9731956875) (lf 138548129792016) (lf 9731956875) (lf 9731956875)) (lf 3825541159) (lf 893005) (lf 1974385)) (node (node (lf 47832447049751) (lf 1335363) (lf 47832447049751) (lf 47832447049751)) (lf 1080961228892078224) (lf 16443416725) (lf 16712106200)) (node (node (lf 102815008776339) (lf 133053390143546) (lf 102815008776339) (lf 102815008776339)) (lf 66524279021593) (lf 9224371956933029675210) (lf 3490079))) (node (node (node (lf 13745036271623) (lf 3309933) (lf 13745036271623) (lf 13745036271623)) (node (lf 123705863954577) (lf 16107044970) (lf 123705863954577) (lf 123705863954577)) (lf 1859779) (lf 6913024039)) (node (node (lf 720655664502898824) (lf 133051108442136) (lf 720655664502898824) (lf 720655664502898824)) (lf 32438747488267) (lf 14899789966) (lf 1666395641519685682)) (node (node (lf 118209782145159) (lf 16241279011) (lf 118209782145159) (lf 118209782145159)) (lf 102816619585683) (lf 999917328870719638) (lf 139105067245789)) (node (node (lf 51131384569883) (lf 14362001475) (lf 51131384569883) (lf 51131384569883)) (lf 138001394393243) (lf 53332555702301) (lf 3408183))) (node (node (node (lf 5033385995) (lf 3506553) (lf 5033385995) (lf 5033385995)) (lf 319523) (lf 15503794375) (lf 136904835915977)) (node (node (lf 10403094675) (lf 15369207836) (lf 10403094675) (lf 10403094675)) (lf 11611234445) (lf 120410953392339) (lf 2007157)) (node (node (lf 119307280490633) (lf 15435874350) (lf 119307280490633) (lf 119307280490633)) (lf 7852171285) (lf 123709622509769) (lf 3187075)) (node (node (lf 8117288054694580748428) (lf 16643981379) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 33539064438813) (lf 139103322218653) (lf 3440961)))) (node (node (node (node (lf 1335431) (lf 3277139) (lf 1335431) (lf 1335431)) (node (lf 18144022470681) (lf 133055537627226) (lf 18144022470681) (lf 18144022470681)) (lf 106115557138589) (lf 6510321697)) (node (node (lf 112710479126669) (lf 9664225296) (lf 112710479126669) (lf 112710479126669)) (lf 1368103) (lf 15638012041) (lf 132507057627309)) (node (node (lf 954862087519248530) (lf 133051511095326) (lf 954862087519248530) (lf 954862087519248530)) (lf 62125695688721) (lf 7852499029) (lf 9150688575524852891828)) (node (node (lf 50031738707987) (lf 138550679928886) (lf 50031738707987) (lf 50031738707987)) (lf 35737953558581) (lf 51133398212635) (lf 3490073))) (node (node (node (lf 4765048839) (lf 3440993) (lf 4765048839) (lf 4765048839)) (node (lf 35736342700049) (lf 16108003440) (lf 35736342700049) (lf 35736342700049)) (lf 12953551024) (lf 893029)) (node (node (lf 10671480971) (lf 10200924184) (lf 10671480971) (lf 10671480971)) (lf 7046897705) (lf 15906480331) (lf 925745)) (node (node (lf 87421443301511) (lf 14630469667) (lf 87421443301511) (lf 87421443301511)) (lf 32439284424723) (lf 1540279456911474758) (lf 16980599003)) (node (node (lf 120409073901723) (lf 13087801408) (lf 120409073901723) (lf 120409073901723)) (lf 33539064487979) (lf 9224362949183415074970) (lf 3227941))) (node (node (node (lf 84122371432583) (lf 3359091) (lf 84122371432583) (lf 84122371432583)) (node (lf 123705863938201) (lf 133057014022256) (lf 123705863938201) (lf 123705863938201)) (lf 1679555) (lf 128108608413863)) (node (node (lf 792721505079361672) (lf 10469269532) (lf 792721505079361672) (lf 792721505079361672)) (lf 102266125508770) (lf 7584096329) (lf 138005152948403)) (node (node (lf 7896026205551422750854) (lf 16912449571) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 8929043885775664726162) (lf 66526963769431) (lf 139105067049149)) (node (node (lf 88521223397525) (lf 15033172035) (lf 88521223397525) (lf 88521223397525)) (lf 1126003273486450858) (lf 123709890977997) (lf 3211577))) (node (node (node (lf 13624254603) (lf 3375485) (lf 13624254603) (lf 13624254603)) (lf 1368227) (lf 14430036103) (lf 136904835670185)) (node (node (lf 12013723795) (lf 133051376877596) (lf 12013723795) (lf 12013723795)) (lf 15906250925) (lf 120410819158163) (lf 68727597867093)) (node (node (lf 972865490711134356) (lf 16643981358) (lf 972865490711134356) (lf 972865490711134356)) (lf 12685058197) (lf 119311441666201) (lf 3326211)) (node (node (lf 8117414157133615890572) (lf 119861129461846) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 35738221912093) (lf 8265136760400524181660) (lf 3178821)))) (node (node (node (node (lf 1597579) (lf 3424599) (lf 1597579) (lf 1597579)) (node (lf 18144022437905) (lf 15369764960) (lf 18144022437905) (lf 18144022437905)) (lf 139101174472861) (lf 123709958095064)) (node (node (lf 1171471) (lf 123154966773776) (lf 1171471) (lf 1171471)) (lf 88859811084653856798556166) (lf 14698520779) (lf 1135037413527748780)) (node (node (lf 30238650343447) (lf 1335342) (lf 30238650343447) (lf 30238650343447)) (lf 132504104607917) (lf 14832804051) (lf 66528305946681)) (node (node (lf 87421711769739) (lf 117660227125306) (lf 87421711769739) (lf 87421711769739)) (lf 66524816023607) (lf 1558295504352788506) (lf 3375389))) (node (node (node (lf 13355786375) (lf 3162467) (lf 13355786375) (lf 13355786375)) (node (lf 88521357631641) (lf 16644874360) (lf 88521357631641) (lf 88521357631641)) (lf 1597507) (lf 1941733)) (node (node (lf 3288473615) (lf 13087473688) (lf 3288473615) (lf 3288473615)) (lf 15637749927) (lf 15906480269) (lf 132506990739632)) (node (node (lf 118207768879239) (lf 1335397) (lf 118207768879239) (lf 118207768879239)) (lf 92487031301390908245950482) (lf 1540278906820018198) (lf 16846119099)) (node (node (lf 8043492070650799079562) (lf 12885729344) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 1414163272303001626) (lf 53332555817037) (lf 3359023))) (node (node (node (lf 110511187435657) (lf 3539315) (lf 110511187435657) (lf 110511187435657)) (node (lf 106113677861009) (lf 138554706460786) (lf 106113677861009) (lf 106113677861009)) (lf 1876169) (lf 1044962122311188646)) (node (node (lf 3422724115) (lf 102265050841116) (lf 3422724115) (lf 3422724115)) (lf 7315234859) (lf 1728595) (lf 138005018599603)) (node (node (lf 84628054252200188107210772) (lf 12885426222) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 3825639475) (lf 66526963769429) (lf 1139548161054703836)) (node (node (lf 103914386186389) (lf 15435874371) (lf 103914386186389) (lf 103914386186389)) (lf 1126002723126591642) (lf 121510733455517) (lf 3440955))) (node (node (node (lf 11476885643) (lf 3506557) (lf 11476885643) (lf 11476885643)) (lf 434221) (lf 1646665) (lf 7315742819)) (node (node (lf 14161436819) (lf 10603577374) (lf 14161436819) (lf 14161436819)) (lf 26941189316623) (lf 133605361344659) (lf 112434676557187076642734132)) (node (node (lf 1269787) (lf 12214362166) (lf 1269787) (lf 1269787)) (lf 1499191) (lf 136903762026649) (lf 3514795)) (node (node (lf 1288047087694594062) (lf 126458199326806) (lf 1288047087694594062) (lf 1288047087694594062)) (lf 68723570745373) (lf 15101321435) (lf 3293509)))) (node (node (node (node (lf 1105927) (lf 3391835) (lf 1105927) (lf 1105927)) (node (lf 53328528793617) (lf 133055940280416) (lf 53328528793617) (lf 53328528793617)) (lf 9298010295745849426076) (lf 123709823844512)) (node (node (lf 25840603750411) (lf 9664544784) (lf 25840603750411) (lf 25840603750411)) (lf 819747502366670982) (lf 1679437) (lf 876647)) (node (node (lf 30238650327059) (lf 12483584058) (lf 30238650327059) (lf 30238650327059)) (lf 132503030800529) (lf 16443449557) (lf 1693419987324829752)) (node (node (lf 120407060603027) (lf 15369453626) (lf 120407060603027) (lf 120407060603027)) (lf 66524816023605) (lf 121510733373595) (lf 3359007))) (node (node (node (lf 11208417415) (lf 3211625) (lf 11208417415) (lf 11208417415)) (node (lf 88521357598865) (lf 131956831289446) (lf 88521357598865) (lf 88521357598865)) (lf 811075) (lf 7047274567)) (node (node (lf 97317584773263) (lf 15369175064) (lf 97317584773263) (lf 97317584773263)) (lf 1044931881915957384) (lf 14899822790) (lf 1990771)) (node (node (lf 118209782145171) (lf 868387) (lf 118209782145171) (lf 118209782145171)) (lf 133602945179827) (lf 999917878962176198) (lf 1711436585663037532)) (node (node (lf 8043618172539877081226) (lf 131954281152576) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 103916399648923) (lf 68725718605853) (lf 3277107))) (node (node (node (lf 1138699) (lf 3375481) (lf 1138699) (lf 1138699)) (lf 8264866511433774596240) (lf 1026937276964864194) (lf 108807456308923179341512744)) (node (node (lf 3422773267) (lf 117658213859356) (lf 3422773267) (lf 3422773267)) (lf 7315365933) (lf 50033618214931) (lf 1126034063570387122)) (node (node (lf 88520954929289) (lf 14630469678) (lf 88520954929289) (lf 88520954929289)) (lf 3825639445) (lf 66526963769369) (lf 1139544861982818492)) (node (node (lf 103914386137229) (lf 16107044931) (lf 103914386137229) (lf 103914386137229)) (lf 35738222026781) (lf 139103322218709) (lf 3309885))) (node (node (node (lf 15944059559947) (lf 85771570872336) (lf 15944059559947) (lf 15944059559947)) (lf 1482915) (lf 860233) (lf 7181459531)) (node (node (lf 10182981059645553156114) (lf 13087522846) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 3154468879) (lf 8929206032956583854226) (lf 139104664576213)) (node (node (lf 50029859676187) (lf 123157516910646) (lf 50029859676187) (lf 50029859676187)) (lf 1396146674501730326) (lf 136903761928345) (lf 3244301)) (node (node (lf 88521357582479) (lf 136353804124246) (lf 88521357582479) (lf 88521357582479)) (lf 106115557187757) (lf 14967070935) (lf 3342663))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3244369) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 999887088878010510) (lf 126458467762266) (lf 999887088878010510) (lf 999887088878010510)) (lf 103916399599773) (lf 1826975)) (node (node (lf 95118293049483) (lf 100065222246416) (lf 95118293049483) (lf 95118293049483)) (lf 1876141) (lf 13490512009) (lf 110016382146554406048989228)) (node (node (lf 99516339658901) (lf 126454441230366) (lf 99516339658901) (lf 99516339658901)) (lf 35737416622121) (lf 7852433491) (lf 139104664330421)) (node (node (lf 32437673615371) (lf 131953610063926) (lf 32437673615371) (lf 32437673615371)) (lf 12282380438) (lf 9150593986187708924056) (lf 3326229))) (node (node (node (lf 2617368583) (lf 3318163) (lf 2617368583) (lf 2617368583)) (node (lf 35736342732817) (lf 868453) (lf 35736342732817) (lf 35736342732817)) (lf 1441187618913386528) (lf 1876069)) (node (node (lf 87420906365063) (lf 85772107743256) (lf 87420906365063) (lf 87420906365063)) (lf 7046766631) (lf 630797) (lf 925805)) (node (node (lf 87421443301523) (lf 1597603) (lf 87421443301523) (lf 87421443301523)) (lf 1466419) (lf 9003002018649834406036) (lf 16712007896)) (node (node (lf 120407194820755) (lf 136351925076026) (lf 120407194820755) (lf 120407194820755)) (lf 94300641405253634983526424) (lf 8191345281055680184474) (lf 3522847))) (node (node (node (lf 22541666230281) (lf 3211631) (lf 22541666230281) (lf 22541666230281)) (node (lf 123708011454623) (lf 16241279082) (lf 123708011454623) (lf 123708011454623)) (lf 630857) (lf 6912794663)) (node (node (lf 792713258540826760) (lf 136349643374616) (lf 792713258540826760) (lf 792713258540826760)) (lf 58827831894059) (lf 122059348295822) (lf 1666395090623021106)) (node (node (lf 6715326495144419672198) (lf 16241680498) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 133603213631667) (lf 1777753) (lf 139105067245757)) (node (node (lf 51131384569877) (lf 14362894422) (lf 51131384569877) (lf 51131384569877)) (lf 102816351084699) (lf 68725987057693) (lf 3424567))) (node (node (node (lf 9597722763) (lf 3539321) (lf 9597722763) (lf 9597722763)) (lf 352291) (lf 13490512007) (lf 136904835915945)) (node (node (lf 12013707411) (lf 126454307012636) (lf 12013707411) (lf 12013707411)) (lf 15906218155) (lf 133605092925651) (lf 68727597867123)) (node (node (lf 119307817394313) (lf 868398) (lf 119307817394313) (lf 119307817394313)) (lf 12685058227) (lf 136904298930391) (lf 3227907)) (node (node (lf 8117414157133615939732) (lf 16644595832) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570860077) (lf 139103053717661) (lf 3506497)))) (node (node (node (node (lf 1597575) (lf 3342675) (lf 1597575) (lf 1597575)) (node (lf 18144022470673) (lf 136354072559706) (lf 18144022470673) (lf 18144022470673)) (lf 139101174472885) (lf 1585320401323098144)) (node (node (lf 112711552966797) (lf 13087408144) (lf 112711552966797) (lf 112711552966797)) (lf 30239724216359) (lf 1663051) (lf 139104127393965)) (node (node (lf 1237015) (lf 136350046027806) (lf 1237015) (lf 1237015)) (lf 35737416572945) (lf 6241820693) (lf 9298262528114529304756)) (node (node (lf 50031738707979) (lf 105565599039546) (lf 50031738707979) (lf 50031738707979)) (lf 66524279136309) (lf 1558296054712647754) (lf 3522841))) (node (node (node (lf 9597689991) (lf 3490145) (lf 9597689991) (lf 9597689991)) (node (lf 53328528744465) (lf 16241279077) (lf 53328528744465) (lf 53328528744465)) (lf 12953551008) (lf 958565)) (node (node (lf 10671480967) (lf 100065759117336) (lf 10671480967) (lf 10671480967)) (lf 7046766601) (lf 13758980237) (lf 7584161841)) (node (node (lf 100615985504407) (lf 14631067738) (lf 100615985504407) (lf 100615985504407)) (lf 63225878470707) (lf 12617969311018801217558) (lf 16980598971)) (node (node (lf 120409073868947) (lf 117660629778496) (lf 120409073868947) (lf 120409073868947)) (lf 33539064487963) (lf 9224371956382669815962) (lf 3309861))) (node (node (node (lf 92919001325703) (lf 3391859) (lf 92919001325703) (lf 92919001325703)) (node (lf 106113677893777) (lf 136355548954736) (lf 106113677893777) (lf 106113677893777)) (lf 1745091) (lf 127008828350631)) (node (node (lf 1204243) (lf 10940022812) (lf 1204243) (lf 1204243)) (lf 94569476931722) (lf 6510157841) (lf 134706483716307)) (node (node (lf 1253401) (lf 16912769148) (lf 1253401) (lf 1253401)) (lf 8929061900174174208146) (lf 53332287348761) (lf 139104664527069)) (node (node (lf 103914654638235) (lf 15033983072) (lf 103914654638235) (lf 103914654638235)) (lf 1126003273486450842) (lf 139103322218715) (lf 3277113))) (node (node (node (lf 10403045515) (lf 3391869) (lf 10403045515) (lf 10403045515)) (lf 1400995) (lf 15503777927) (lf 8855486620552901755048)) (node (node (lf 14161207443) (lf 136349911810076) (lf 14161207443) (lf 14161207443)) (lf 15906349229) (lf 133605361377491) (lf 68727597867061)) (node (node (lf 972861642219094152) (lf 16912449582) (lf 972861642219094152) (lf 972861642219094152)) (lf 16443220149) (lf 136903762043033) (lf 3350935)) (node (node (lf 1302559) (lf 123159664394326) (lf 1302559) (lf 1302559)) (lf 68723839311917) (lf 9298167940976811344028) (lf 3195205)))) (node (node (node (node (lf 1335443) (lf 3490135) (lf 1335443) (lf 1335443)) (node (lf 35736342749209) (lf 126458870415456) (lf 35736342749209) (lf 35736342749209)) (lf 139100905971869) (lf 1013431976714764448)) (node (node (lf 17043571204107) (lf 9664503824) (lf 17043571204107) (lf 17043571204107)) (lf 100616656707719) (lf 13758980235) (lf 925803)) (node (node (lf 47830836387863) (lf 12214255651) (lf 47830836387863) (lf 47830836387863)) (lf 132503030833297) (lf 16443416787) (lf 1693419988130267224)) (node (node (lf 102815008792731) (lf 119859250413626) (lf 102815008792731) (lf 102815008792731)) (lf 66524279136297) (lf 122610379350227) (lf 3391773))) (node (node (node (lf 10134610055) (lf 3195235) (lf 10134610055) (lf 10134610055)) (node (lf 88521357631633) (lf 16912449637) (lf 88521357631633) (lf 88521357631633)) (lf 581699) (lf 2007269)) (node (node (lf 82208726765350394861289480) (lf 117657945423896) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 11879653513) (lf 1062970472097464460) (lf 16175169712)) (node (node (lf 118209782161559) (lf 1876131) (lf 118209782161559) (lf 118209782161559)) (lf 92487031319405306755432466) (lf 119311441748119) (lf 1135045111048782010)) (node (node (lf 8043618172539944263826) (lf 15369502784) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 1414163272302936090) (lf 68725987057755) (lf 3457327))) (node (node (node (lf 110512261243017) (lf 3309941) (lf 110512261243017) (lf 110512261243017)) (node (lf 123705863905425) (lf 138555109113976) (lf 123705863905425) (lf 123705863905425)) (lf 1745101) (lf 127558852591782)) (node (node (lf 1812127763) (lf 105563585773596) (lf 1812127763) (lf 1812127763)) (lf 4094042157) (lf 50033618231379) (lf 138005018468531)) (node (node (lf 84628054252200188107210760) (lf 548910) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 3557187605) (lf 53332287332377) (lf 1139548161054703804)) (node (node (lf 103914386186381) (lf 15436636262) (lf 103914386186381) (lf 103914386186381)) (lf 1548349) (lf 139103053766861) (lf 3506491))) (node (node (node (lf 13624369291) (lf 3539325) (lf 13624369291) (lf 13624369291)) (lf 10773348927599370633250) (lf 598087) (lf 7315742795)) (node (node (lf 7748434236364146507923) (lf 100066161770526) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3288719399) (lf 8929206034056162730178) (lf 139104933028083)) (node (node (lf 17044376608787) (lf 13087719478) (lf 17044376608787) (lf 17044376608787)) (lf 31339772796951) (lf 136904298930377) (lf 3547567)) (node (node (lf 1288047087694561294) (lf 14362165334) (lf 1288047087694561294) (lf 1288047087694561294)) (lf 95509714816837451367415836) (lf 15101321431) (lf 3342661)))) (node (node (node (node (lf 1006706695) (lf 3440987) (lf 1006706695) (lf 1006706695)) (node (lf 53330676293663) (lf 136354475212896) (lf 53330676293663) (lf 53330676293663)) (lf 9298023808193998979228) (lf 1859683)) (node (node (lf 25840603750407) (lf 131951059927056) (lf 25840603750407) (lf 25840603750407)) (lf 1035920284480454790) (lf 630859) (lf 876591)) (node (node (lf 47830836371475) (lf 12885426211) (lf 47830836371475) (lf 47830836371475)) (lf 132504104607889) (lf 14564368533) (lf 136905641238745)) (node (node (lf 102814874558603) (lf 126456320278586) (lf 102814874558603) (lf 102814874558603)) (lf 35737953443865) (lf 138003407855819) (lf 3408159))) (node (node (node (lf 13355901063) (lf 3309929) (lf 13355901063) (lf 13355901063)) (node (lf 106113677910169) (lf 133056342933606) (lf 106113677910169) (lf 106113677910169)) (lf 1630403) (lf 7047274535)) (node (node (lf 97316510998665) (lf 126454038577176) (lf 97316510998665) (lf 97316510998665)) (lf 1400875) (lf 122059348295822) (lf 64329148424243)) (node (node (lf 100615985488007) (lf 1335402) (lf 100615985488007) (lf 100615985488007)) (lf 102816485367955) (lf 8191327264458147414166) (lf 1711436585663037500)) (node (node (lf 1286173) (lf 133053792796736) (lf 1286173) (lf 1286173)) (lf 138001394393267) (lf 68725987057749) (lf 3309875))) (node (node (node (lf 1006739467) (lf 3408249) (lf 1006739467) (lf 1006739467)) (lf 8265006124671624773776) (lf 1630279) (lf 136905372803303)) (node (node (lf 5570256915) (lf 119857237147676) (lf 5570256915) (lf 5570256915)) (lf 7315234829) (lf 63227757748243) (lf 1099011914909499570)) (node (node (lf 119307817394327) (lf 15033172014) (lf 119307817394327) (lf 119307817394327)) (lf 7852204085) (lf 123709622509781) (lf 2056415)) (node (node (lf 121506572181645) (lf 16107724912) (lf 121506572181645) (lf 121506572181645)) (lf 68723839311931) (lf 123709890928797) (lf 3350935))) (node (node (node (lf 9887797121270329483274) (lf 86871082516496) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 1417385) (lf 598025) (lf 7181262891)) (node (node (lf 86321931657363) (lf 117658348077086) (lf 86321931657363) (lf 86321931657363)) (lf 3154436111) (lf 8929206034056095482002) (lf 139104664576181)) (node (node (lf 50029725442067) (lf 12214640694) (lf 50029725442067) (lf 50029725442067)) (lf 1396146124410372118) (lf 9150593986187843240136) (lf 3244303)) (node (node (lf 720663361889681550) (lf 138552827412566) (lf 720663361889681550) (lf 720663361889681550)) (lf 106115557187741) (lf 1827035) (lf 3162443))))) (node (node (node (node (node (lf 1138823) (lf 3293521) (lf 1138823) (lf 1138823)) (node (lf 999886538786652302) (lf 14630600794) (lf 999886538786652302) (lf 999886538786652302)) (lf 139100906021037) (lf 1843297)) (node (node (lf 112710479093899) (lf 102264245534736) (lf 112710479093899) (lf 112710479093899)) (lf 1876149) (lf 15638143177) (lf 139104396091597)) (node (node (lf 117108525703317) (lf 10604068894) (lf 117108525703317) (lf 117108525703317)) (lf 35737416622097) (lf 5704933397) (lf 9298276040563618513108)) (node (node (lf 50029859659787) (lf 133053121708086) (lf 50029859659787) (lf 50029859659787)) (lf 12282282134) (lf 1794139) (lf 3375385))) (node (node (node (lf 4764852231) (lf 3375457) (lf 4764852231) (lf 4764852231)) (node (lf 53328528777233) (lf 1876074) (lf 53328528777233) (lf 53328528777233)) (lf 1441187618644951072) (lf 827491)) (node (node (lf 9731956871) (lf 86871619387416) (lf 9731956871) (lf 9731956871)) (lf 3825606697) (lf 7315496973) (lf 7584194609)) (node (node (lf 100615582834835) (lf 14362001443) (lf 100615582834835) (lf 100615582834835)) (lf 32439284441139) (lf 1761367) (lf 136905574121688)) (node (node (lf 102815008776331) (lf 138550948364346) (lf 102815008776331) (lf 102815008776331)) (lf 94300641436780481642561560) (lf 9224371956933029675162) (lf 3178789))) (node (node (node (lf 40133852274697) (lf 3285391) (lf 40133852274697) (lf 40133852274697)) (node (lf 88521223381137) (lf 16643981418) (lf 88521223381137) (lf 88521223381137)) (lf 11953940565911115726914) (lf 128108608643271)) (node (node (lf 792721505079378060) (lf 138548666662936) (lf 792721505079378060) (lf 792721505079378060)) (lf 58827831861259) (lf 7584096333) (lf 138005152948451)) (node (node (lf 7895918115861830975622) (lf 16643981347) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 133602945163411) (lf 53332287348821) (lf 139105067180253)) (node (node (lf 85837127663781805736280084) (lf 14630469699) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 138001260109979) (lf 105181121517887267174711324) (lf 3506487))) (node (node (node (lf 10403029131) (lf 3187075) (lf 10403029131) (lf 10403029131)) (lf 417827) (lf 127008023060679) (lf 136905372803273)) (node (node (lf 14161191059) (lf 10469851164) (lf 14161191059) (lf 14161191059)) (lf 12685025453) (lf 118211795902611) (lf 66528306159701)) (node (node (lf 720660063086346376) (lf 16107044910) (lf 720660063086346376) (lf 720660063086346376)) (lf 12148170901) (lf 123709622509721) (lf 3260675)) (node (node (lf 8117414157133615939724) (lf 16912449603) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 68723570860061) (lf 139103053652125) (lf 3522881)))) (node (node (node (node (lf 1204363) (lf 3359063) (lf 1204363) (lf 1204363)) (node (lf 35736342749213) (lf 138553095848026) (lf 35736342749213) (lf 35736342749213)) (lf 106115557073053) (lf 123710025179297)) (node (node (lf 918828891648401546) (lf 117657408552976) (lf 918828891648401546) (lf 918828891648401546)) (lf 30239724199943) (lf 58829979607051) (lf 1135039063399366828)) (node (node (lf 17044108140563) (lf 138549069316126) (lf 17044108140563) (lf 17044108140563)) (lf 62126769446929) (lf 7852433429) (lf 9298276040562678857908)) (node (node (lf 85232590957988797898440714) (lf 12482797626) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 35737953558569) (lf 1558296054712647706) (lf 3244315))) (node (node (node (lf 10134560903) (lf 3514795) (lf 10134560903) (lf 10134560903)) (node (lf 53330676293657) (lf 16242221170) (lf 53330676293657) (lf 53330676293657)) (lf 106115489988768) (lf 1876195)) (node (node (lf 711647915559436422) (lf 102264782405656) (lf 711647915559436422) (lf 711647915559436422)) (lf 11879653543) (lf 15906611405) (lf 132507057856689)) (node (node (lf 118208171548823) (lf 15033172003) (lf 118208171548823) (lf 118208171548823)) (lf 63225610002451) (lf 1540279456911474710) (lf 16846315739)) (node (node (lf 120409073868939) (lf 119859653066816) (lf 120409073868939) (lf 120409073868939)) (lf 32439015923739) (lf 1810525) (lf 3326245))) (node (node (node (lf 110511187370119) (lf 3424627) (lf 110511187370119) (lf 110511187370119)) (node (lf 123705863938193) (lf 138554572243056) (lf 123705863938193) (lf 123705863938193)) (lf 1679561) (lf 127558852821190)) (node (node (lf 1543675923) (lf 10469359644) (lf 1543675923) (lf 1543675923)) (lf 1417261) (lf 7584096273) (lf 134706483716275)) (node (node (lf 48932092911641) (lf 12214255662) (lf 48932092911641) (lf 48932092911641)) (lf 8929061901273685835922) (lf 66526426882121) (lf 139104664527037)) (node (node (lf 121506840682651) (lf 1597541) (lf 121506840682651) (lf 121506840682651)) (lf 1126003273486385306) (lf 123709890977949) (lf 3359035))) (node (node (node (lf 11476787339) (lf 3416479) (lf 11476787339) (lf 11476787339)) (lf 1466531) (lf 127008023044231) (lf 9150634525732254580904)) (node (node (lf 12013756563) (lf 138548935098396) (lf 12013756563) (lf 12013756563)) (lf 15906218125) (lf 120410953375891) (lf 112434528969722038816768052)) (node (node (lf 972865490711134344) (lf 102266795671606) (lf 972865490711134344) (lf 972865490711134344)) (lf 16443154581) (lf 136904298930389) (lf 3449251)) (node (node (lf 17044242358287) (lf 14362124374) (lf 17044242358287) (lf 17044242358287)) (lf 68723839311901) (lf 9298167940976811278492) (lf 3227973)))) (node (node (node (node (lf 1597587) (lf 3539287) (lf 1597587) (lf 1597587)) (node (lf 53328528793625) (lf 15033253984) (lf 53328528793625) (lf 53328528793625)) (lf 139100905906333) (lf 123709958095008)) (node (node (lf 17043571204103) (lf 15369109520) (lf 17043571204103) (lf 17043571204103)) (lf 127005875314855) (lf 14698504331) (lf 925799)) (node (node (lf 47830433718279) (lf 12215148598) (lf 47830433718279) (lf 47830433718279)) (lf 106114751733905) (lf 14295916693) (lf 1693419988130267192)) (node (node (lf 120407194837147) (lf 123157785346106) (lf 120407194837147) (lf 120407194837147)) (lf 66524279136281) (lf 122610379350171) (lf 3490077))) (node (node (node (lf 11208351879) (lf 3342691) (lf 11208351879) (lf 11208351879)) (node (lf 106113677910173) (lf 16913309820) (lf 106113677910173) (lf 106113677910173)) (lf 614467) (lf 1892455)) (node (node (lf 97316511015053) (lf 119856968712216) (lf 97316511015053) (lf 97316511015053)) (lf 15637815465) (lf 13624729743) (lf 16175136944)) (node (node (lf 100615985488019) (lf 15435874339) (lf 100615985488019) (lf 100615985488019)) (lf 102816619602099) (lf 119311441649815) (lf 2072701)) (node (node (lf 8043618172539944263818) (lf 126456722931776) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 1414162721943142426) (lf 53332555816989) (lf 3522863))) (node (node (node (lf 900812294115631238) (lf 3342709) (lf 900812294115631238) (lf 900812294115631238)) (lf 123708011454617) (lf 1876173) (lf 127008761233574)) (node (node (lf 3422740499) (lf 10469531676) (lf 3422740499) (lf 3422740499)) (lf 7315267629) (lf 63227757764691) (lf 1126034063570518226)) (node (node (lf 84122774184073) (lf 1597486) (lf 84122774184073) (lf 84122774184073)) (lf 7852171315) (lf 66526963769417) (lf 1139548161054572732)) (node (node (lf 103914654638221) (lf 868419) (lf 103914654638221) (lf 103914654638221)) (lf 35738222026805) (lf 121510733389981) (lf 3522875))) (node (node (node (lf 13624500363) (lf 3383707) (lf 13624500363) (lf 13624500363)) (lf 1384611) (lf 7047028807) (lf 7315742763)) (node (node (lf 1220629) (lf 102265185058846) (lf 1220629) (lf 1220629)) (lf 3288719375) (lf 8043744303020015894674) (lf 136905641320661)) (node (node (lf 17044376608779) (lf 117659958689846) (lf 17044376608779) (lf 17044376608779)) (lf 1396146674501828646) (lf 123709622395033) (lf 3383707)) (node (node (lf 1288046537603203086) (lf 131955757547606) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 95509714830349899516968988) (lf 1843423) (lf 3162439)))) (node (node (node (node (lf 2617319431) (lf 3490139) (lf 2617319431) (lf 2617319431)) (node (lf 18143888220177) (lf 138553498501216) (lf 18143888220177) (lf 18143888220177)) (lf 1581121) (lf 106993846205060452603936802)) (node (node (lf 9961448974183116652550) (lf 133050571571216) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 1384489) (lf 7315497035) (lf 843823)) (node (node (lf 30238650327047) (lf 12886237248) (lf 30238650327047) (lf 30238650327047)) (lf 864788446778294416) (lf 16443482325) (lf 136905574121688)) (node (node (lf 120407060603019) (lf 12483117114) (lf 120407060603019) (lf 120407060603019)) (lf 66524816023593) (lf 120410684874907) (lf 3440927))) (node (node (node (lf 13356032135) (lf 3244397) (lf 13356032135) (lf 13356032135)) (node (lf 123705863954585) (lf 136354877866086) (lf 123705863954585) (lf 123705863954585)) (lf 1663171) (lf 57731273252903)) (node (node (lf 97317584773257) (lf 10201415704) (lf 97317584773257) (lf 97317584773257)) (lf 32438747504683) (lf 13557612686) (lf 1666395641519816786)) (node (node (lf 118208171532423) (lf 16107044899) (lf 118208171532423) (lf 118208171532423)) (lf 133603213615283) (lf 999917878962176150) (lf 1711436585662906428)) (node (node (lf 33537319477275) (lf 136352327729216) (lf 33537319477275) (lf 33537319477275)) (lf 103916399583387) (lf 53332555767837) (lf 3326259))) (node (node (node (lf 2885787659) (lf 3424633) (lf 2885787659) (lf 2885787659)) (lf 8265006124671490523280) (lf 12027736542807803314182) (lf 132506789404873)) (node (node (lf 5570453523) (lf 123155772080156) (lf 5570453523) (lf 5570453523)) (lf 11879686315) (lf 102158438002440724053245970) (lf 9224471048769685307570)) (node (node (lf 119307280507017) (lf 827438) (lf 119307280507017) (lf 119307280507017)) (lf 4094074901) (lf 136903762043093) (lf 2048222)) (node (node (lf 121508719730837) (lf 16241279043) (lf 121508719730837) (lf 121508719730837)) (lf 33539064504349) (lf 139103322218701) (lf 3375425))) (node (node (node (lf 86321394720907) (lf 9663963152) (lf 86321394720907) (lf 86321394720907)) (lf 1482921) (lf 7047028745) (lf 1941613)) (node (node (lf 99516071190675) (lf 119857371365406) (lf 99516071190675) (lf 99516071190675)) (lf 11142049619144025096206) (lf 1744981) (lf 139104933028053)) (node (node (lf 50031738724379) (lf 15369420854) (lf 50031738724379) (lf 50031738724379)) (lf 100617327796375) (lf 8265118743802991411352) (lf 3457297)) (node (node (lf 8191075032088930599054) (lf 123159932829786) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 139101174472891) (lf 14967070879) (lf 3293515))))) (node (node (node (node (node (lf 1204359) (lf 3162451) (lf 1204359) (lf 1204359)) (node (lf 1318945) (lf 131956025983066) (lf 1318945) (lf 1318945)) (lf 139100906021021) (lf 6510321753)) (node (node (lf 95118293082253) (lf 105562780467216) (lf 95118293082253) (lf 95118293082253)) (lf 1026919682631073954) (lf 14564270217) (lf 139104396091565)) (node (node (lf 954862087250813074) (lf 131951999451166) (lf 954862087250813074) (lf 954862087250813074)) (lf 62126769446959) (lf 7852466261) (lf 9298276040563618513076)) (node (node (lf 50031738740763) (lf 136351656640566) (lf 50031738740763) (lf 50031738740763)) (lf 100617260679318) (lf 51133398278171) (lf 3424537))) (node (node (node (lf 4764917767) (lf 3408225) (lf 4764917767) (lf 4764917767)) (node (lf 53330676293661) (lf 16107044965) (lf 53330676293661) (lf 53330676293661)) (lf 106115489988768) (lf 860261)) (node (node (lf 10671497359) (lf 10939990040) (lf 10671497359) (lf 10671497359)) (lf 3288670217) (lf 14832738507) (lf 925801)) (node (node (lf 118207768879251) (lf 14362632278) (lf 118207768879251) (lf 118207768879251)) (lf 63225878454323) (lf 48934106587159) (lf 16980599027)) (node (node (lf 120407194820747) (lf 12885450816) (lf 120407194820747) (lf 120407194820747)) (lf 1531963) (lf 9224371956933029609626) (lf 3195173))) (node (node (node (lf 9740205152083657170950) (lf 3482023) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 106113677893785) (lf 16912449642) (lf 106113677893785) (lf 106113677893785)) (lf 1646787) (lf 128108608643239)) (node (node (lf 792721505079378056) (lf 86871887822876) (lf 792721505079378056) (lf 792721505079378056)) (lf 102815948431499) (lf 6510190609) (lf 138005152948435)) (node (node (lf 7896026202252887867526) (lf 16644333688) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 6863008549520194945170) (lf 53332287348809) (lf 139105067180221)) (node (node (lf 85837127663781805736280076) (lf 14631329882) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 846779546229620890) (lf 123709890978005) (lf 3522871))) (node (node (node (lf 11476770955) (lf 3219847) (lf 11476770955) (lf 11476770955)) (lf 811043) (lf 15503909063) (lf 136905372803241)) (node (node (lf 10403111059) (lf 131951865233436) (lf 10403111059) (lf 10403111059)) (lf 11879686285) (lf 133605361361107) (lf 68727329415253)) (node (node (lf 7969714099905612644488) (lf 16241279022) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 16443154611) (lf 136903762043081) (lf 3293443)) (node (node (lf 8117414155484147122316) (lf 16913031292) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 68723839311925) (lf 9298167940976811344076) (lf 3547567)))) (node (node (node (node (lf 1335435) (lf 3408215) (lf 1335435) (lf 1335435)) (node (lf 53328528793629) (lf 15033213024) (lf 53328528793629) (lf 53328528793629)) (lf 139101174472877) (lf 123709890961569)) (node (node (lf 918828892453707914) (lf 119856431841296) (lf 918828892453707914) (lf 918828892453707914)) (lf 56628540203047) (lf 12175328511995280900106) (lf 1080994217999302828)) (node (node (lf 17044108140551) (lf 376867) (lf 17044108140551) (lf 17044108140551)) (lf 106114751766673) (lf 14564368595) (lf 2039929)) (node (node (lf 87421711769747) (lf 13087752250) (lf 87421711769747) (lf 87421711769747)) (lf 35737953558553) (lf 1558296054712582170) (lf 3326235))) (node (node (node (lf 11208302727) (lf 3539297) (lf 11208302727) (lf 11208302727)) (node (lf 53330676293649) (lf 16643981413) (lf 53330676293649) (lf 53330676293649)) (lf 12953452704) (lf 1908965)) (node (node (lf 1187857) (lf 105563317338136) (lf 1187857) (lf 1187857)) (lf 11342766217) (lf 14832738445) (lf 16175169768)) (node (node (lf 100615582834823) (lf 15033720928) (lf 100615582834823) (lf 100615582834823)) (lf 92484965266054652776169490) (lf 1540279456911376406) (lf 16846315707)) (node (node (lf 6862900449933387776138) (lf 123158187999296) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 1414163272303001642) (lf 53332555817045) (lf 3309863))) (node (node (node (lf 92919001391241) (lf 3506547) (lf 92919001391241) (lf 92919001391241)) (node (lf 123708011454621) (lf 136355683172466) (lf 123708011454621) (lf 123708011454621)) (lf 1745097) (lf 127558852821158)) (node (node (lf 1812111379) (lf 100066027552796) (lf 1812111379) (lf 1812111379)) (lf 3020251149) (lf 1513271052548505616) (lf 134706483585203)) (node (node (lf 84628054144109948558278664) (lf 12482723886) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 1482805) (lf 66526426882073) (lf 139104664395965)) (node (node (lf 86322065875085) (lf 1876163) (lf 86322065875085) (lf 86322065875085)) (lf 9224218816401005428890) (lf 139103053766869) (lf 3391803))) (node (node (node (lf 13624270987) (lf 3441021) (lf 13624270987) (lf 13624270987)) (lf 1859747) (lf 8486466154191170060422) (lf 9150666052578913616040)) (node (node (lf 14161240211) (lf 10940039198) (lf 14161240211) (lf 14161240211)) (lf 3288719403) (lf 133605092909203) (lf 112434676543674628493180980)) (node (node (lf 972865490711117960) (lf 105565330604086) (lf 972865490711117960) (lf 972865490711117960)) (lf 1098981675319574676) (lf 123709622493337) (lf 3482023)) (node (node (lf 1288047087694594070) (lf 15369683030) (lf 1288047087694594070) (lf 1288047087694594070)) (lf 68723570810909) (lf 9298154428528259072156) (lf 3260741)))) (node (node (node (node (lf 873787397950750854) (lf 3359067) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 35736342749201) (lf 131956428636256) (lf 35736342749201) (lf 35736342749201)) (lf 9298023808194401697964) (lf 123709958062240)) (node (node (lf 25840603766799) (lf 126453501706256) (lf 25840603766799) (lf 25840603766799)) (lf 127005875298439) (lf 981896882577490058) (lf 925743)) (node (node (lf 47832447000599) (lf 12482723875) (lf 47832447000599) (lf 47832447000599)) (lf 132504104607913) (lf 14832836821) (lf 1693419988130136120)) (node (node (lf 102814874558611) (lf 12483076154) (lf 102814874558611) (lf 102814874558611)) (lf 35737953542169) (lf 121510733439131) (lf 3522845))) (node (node (node (lf 13355835527) (lf 3178857) (lf 13355835527) (lf 13355835527)) (node (lf 123705863954589) (lf 15435907174) (lf 123705863954589) (lf 123705863954589)) (lf 680003) (lf 7047274595)) (node (node (lf 97316511015049) (lf 123155503644696) (lf 97316511015049) (lf 97316511015049)) (lf 15637749897) (lf 14966907023) (lf 132506990739632)) (node (node (lf 118208171532435) (lf 15436374118) (lf 118208171532435) (lf 118208171532435)) (lf 100617462112403) (lf 118211661586583) (lf 68727329235005)) (node (node (lf 8043618171440365453450) (lf 12885770304) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 103916399648939) (lf 68725718605909) (lf 3162419))) (node (node (node (lf 900812294652502150) (lf 3252619) (lf 900812294652502150) (lf 900812294652502150)) (lf 123708011454609) (lf 1876181) (lf 1908841)) (node (node (lf 5570224147) (lf 13087506460) (lf 5570224147) (lf 5570224147)) (lf 4094009357) (lf 63228026216531) (lf 1126034063570518194)) (node (node (lf 119307280507029) (lf 14362001454) (lf 119307280507029) (lf 119307280507029)) (lf 4094107701) (lf 53332287234073) (lf 1139548160517701820)) (node (node (lf 121508719763613) (lf 1597546) (lf 121508719763613) (lf 121508719763613)) (lf 35738222026797) (lf 139103053766813) (lf 3244349))) (node (node (node (lf 7453250302387237781643) (lf 83572547584016) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1417379) (lf 729161) (lf 59930565173323)) (node (node (lf 15944596496403) (lf 105563719991326) (lf 15944596496403) (lf 15944596496403)) (lf 3154468903) (lf 8929188018558074372242) (lf 136905641320629)) (node (node (lf 32437673631771) (lf 119858981978166) (lf 32437673631771) (lf 32437673631771)) (lf 1396146674501828630) (lf 136904298930329) (lf 3178761)) (node (node (lf 122606352326811) (lf 133055269191766) (lf 122606352326811) (lf 122606352326811)) (lf 106115557187765) (lf 15101321375) (lf 3211591)))) (node (node (node (node (lf 4764803079) (lf 3539291) (lf 4764803079) (lf 4764803079)) (node (lf 35736342732825) (lf 15435874405) (lf 35736342732825) (lf 35736342732825)) (lf 35738222010417) (lf 1035953273856082082)) (node (node (lf 87420906365067) (lf 136349106503696) (lf 87420906365067) (lf 87420906365067)) (lf 3288670247) (lf 761933) (lf 1648379043383132206)) (node (node (lf 47830836371463) (lf 1597475) (lf 47830836371463) (lf 47830836371463)) (lf 1080969475564863656) (lf 14832803989) (lf 16712106216)) (node (node (lf 120409073885339) (lf 131953878499386) (lf 120409073885339) (lf 120409073885339)) (lf 66524816023577) (lf 138003407790235) (lf 3473695))) (node (node (node (lf 7305658333200028598407) (lf 3260781) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 106113677910161) (lf 138553901154406) (lf 106113677910161) (lf 106113677910161)) (lf 1728707) (lf 6913024071)) (node (node (lf 6493974569610265067656) (lf 131951596797976) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 58827831877675) (lf 14899822734) (lf 1666395641519816754)) (node (node (lf 118209782210711) (lf 16107462768) (lf 118209782210711) (lf 118209782210711)) (lf 133602810945683) (lf 999917878962077846) (lf 1711436585126035516)) (node (node (lf 51129237069845) (lf 138551351017536) (lf 51129237069845) (lf 51129237069845)) (lf 138001394393259) (lf 68725987057741) (lf 3359031))) (node (node (node (lf 1812062219) (lf 3449251) (lf 1812062219) (lf 1812062219)) (lf 1335331) (lf 14430052551) (lf 132506789404841)) (node (node (lf 10134659219) (lf 10469810204) (lf 10134659219) (lf 10134659219)) (lf 12684992683) (lf 102158438020455122562727954) (lf 1126033512673722546)) (node (node (lf 119307817394325) (lf 1876014) (lf 119307817394325) (lf 119307817394325)) (lf 7852236853) (lf 119311441764505) (lf 3162371)) (node (node (lf 6936696433977169445004) (lf 16241942642) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 68723570860085) (lf 123709890863261) (lf 3408193))) (node (node (node (lf 95117487743115) (lf 10939924496) (lf 95117487743115) (lf 95117487743115)) (lf 1876137) (lf 14564270279) (lf 68727060930667)) (node (node (lf 99516339626131) (lf 123155906297886) (lf 99516339626131) (lf 99516339626131)) (lf 1450033) (lf 5973385299) (lf 139104933028021)) (node (node (lf 32437673615379) (lf 126456051843126) (lf 32437673615379) (lf 32437673615379)) (lf 100617260679318) (lf 9150562459341049888920) (lf 3178773)) (node (node (lf 999887088878043286) (lf 14630559834) (lf 999887088878043286) (lf 999887088878043286)) (lf 103916399665309) (lf 1827031) (lf 3342667))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc26184830d12a1 0xc244408307110d 0x28e434b89608613 0x1a5434e89649473) (w 0x21d43cc4a399472 0x108c52bc7dd14ab 0x22fa52dc1ef14b3 0x29765258a170ab2)) (q (w 0x86c52fc18703dd 0x2986505890b1346 0x1f8a3f2c7730fc9 0x298e3d084250ee2) (w 0x2172532c1710795 0x29a63f08a6790be 0x130238ac4250e2a 0x15a422c4a6b8066))) (q (q (w 0x1ec643a87b094db 0x2174537c85f1051 0x29ce52a882494e3 0x21d442c4a7583e6) (w 0x29e643a882494ef 0x21ea3e6c8750f99 0x1eaa53dc907099a 0x111413987f11046)) (q (w 0x29fe04b889694fb 0x12e253bca770f7d 0x119c25c4a8188b6 0x2a16158866e9507) (w 0x1162543c06f0981 0x124c22c4a898966 0x2a3603584be9517 0x13023d1c7730f45)))) (q (q (q (w 0x133444f4a8f814a 0x2a4e2668a069523 0x109254ac0350981 0x16d44734a97860e) (w 0x211c3cf4a99940e 0x48452f4a9b8f66 0x130254fc21b153b 0x29c2604aa188b6)) (q (w 0x2a960488aa09547 0xe0a553c1250705 0x4c429f4aa98216 0x2ab60c381f09557) (w 0x85c4484aaf8436 0x119c44b4ab18436 0x21943db4ab3911a 0x9cc19887a50f6f))) (q (q (w 0x2ade09f8204956b 0x2ae624086490cd9 0x2aee3ad84930971 0x2af637583df0e75) (w 0x7ca532c3d314c9 0x1d4a55fc2150222 0x1f72560c2df05c6 0x90c1014ac38f9a)) (q (w 0x1e740f94ac58bee 0x2b262f88614958f 0x7ca565c6f30db1 0x185a566c42314ae) (w 0x21b44134acf8aea 0x15dc30b4ad190d6 0x101c39583ca95a7 0x2b5e096820295ab))))) (q (q (q (q (w 0x23c44ab812d03fd 0x270c493801695b3 0x1dd63ba88689387 0x1f8c415c82d1055) (w 0x28c42bb872495b7 0x10ba392c62f0c66 0x1db43e14add862e 0x1e62570c37915bf)) (q (w 0x21b43ef47998eea 0x2b962118ae390d6 0x2b9e0cc819d002d 0x209440bc875102d) (w 0x2bae3b887d295d3 0x1e6c3e7c86d0f9d 0x2bae575881c95db 0x263c48c8ae71325))) (q (q (w 0x271c495801695cf 0x67c0cb819b1257 0x205c4344ae795ce 0x252c4f3801695df) (w 0x26a448e801695e3 0x24bc4e58016923b 0x263c48c8016925f 0x2bce17284189233)) (q (w 0x185257ac42b085e 0x15d42b784590bba 0x2be62fa8af78c2e 0x2bee2ee85d908b1) (w 0x1ca42e984910b4d 0x29b62af8a6c95fb 0x2b2257fc4eb0a71 0x1dbc3d94b018b96)))) (q (q (q (w 0x6d400681b28edf 0x4400a81ae8367 0x11644998016835f 0x10f421f85a0836b) (w 0x24ce43a87be8f67 0x1f72581ca690e2d 0xc8c1d84b059266 0x2c263b887c4960f)) (q (w 0x1d42585c7a106f2 0x1852586c6310c66 0x217c4084b0f8b96 0x14bc589c79d1623) (w 0x203643a880c962b 0x2b7c3ce4b1790b2 0x2c6e07381489633 0x24564b98915002d))) (q (q (w 0x1ed24b9c12b02c9 0x174c22c47b58ee6 0x25d42a48986963b 0x21b44354b1f92f2) (w 0x1dc63b887a09643 0xa1a3d0c56b0e41 0xe4450d4b238562 0x1e9a592c979135e)) (q (w 0x2c9e13987c910ce 0x694594c0a90401 0x27bc49382869657 0x2cb63f48444924f) (w 0x252e51a894b050d 0x1962597c5f70eb9 0x1eb2598c6970d3a 0x7fa3b5c2730ed6)))))) (q (q (q (q (q (w 0x2cce0d087ad8246 0x1d7259ac6f30e41 0xb741e44b378e56 0x2c8a59cc3f90852) (w 0x1c8439186330dee 0x1c41e44b2384d2 0x2b6c2114b3b8796 0x9a41368386967b)) (q (w 0x2d0634286ae967f 0x2d0e21d843f0a81 0x1b5a5a2c6030409 0x1ca43ae4b478de6) (w 0x2d2e2fa875c9693 0x20625a6c1a303fd 0x2d464078b4f90da 0x196c5264b538b1a))) (q (q (w 0x119c2604b55947e 0x2d6626b858c96af 0x2d6e4fa865b13e1 0x2b1a5aec6850d65) (w 0xa1a3e1c7c310be 0x1c84391836b056a 0xc442164ac785ca 0xe025b0c40f16bf)) (q (w 0x1c94563826904da 0x10ac217870f0aee 0x774084472584aa 0x2b20eec3690a3e) (w 0x130425c8ac780de 0x2d9621d846e96c7 0x12e421e84a708b1 0x2c540f94b678c2a)))) (q (q (q (w 0x2dae478895716d3 0x5b430980df03b9 0x74408441dd82de 0x7fc28d836901c2) (w 0x17dc095897303ba 0x24120eec2550856 0x23b24b9c9070d26 0x26725b6c3db07b2)) (q (w 0x2dc64a78b6f8d36 0x2dce46683ed12d5 0x2dd647283ed148d 0x5a531ca6303e5) (w 0x5a5bbc91112aa 0x42259fcb43167e 0x5e44fe4b7986ca 0x18cc36a4b7b91ba))) (q (q (w 0x10540f34b7d8c5a 0x139429e4b7f8bca 0x9a414d44e58abe 0x2e0615886b48537) (w 0x2e0e1b386c90695 0x2e1631786330e3d 0x2e1e09283410705 0x25925c4c4850d69)) (q (w 0x258a5c5ca410d36 0x2e2c5c6c6970d26 0x255c2a489689717 0x2e4634d8a14971f) (w 0x16e44fe4b9392b6 0x13025cac8dd143a 0x195c35a4b9788d6 0x2e6e16183b29733))))) (q (q (q (q (w 0xc142124b9d87ca 0x213642f884c973f 0x21d442447d18fa2 0x2e8633e86b290eb) (w 0x7fa5d1c4690981 0x13344474ba58462 0x10f425c4ba7940e 0x2b8c2104ba98876)) (q (w 0x1f025d6c73d1757 0x1dd44244baf90da 0x212626689f48eeb 0x217439e876d10dd) (w 0x4f409b80168edb 0x2ec6318869090bb 0x1d7a5d9c03b0981 0xc3d28bb590ca))) (q (q (w 0x1b9438b4bb784e6 0x2eee2ac87169773 0xf2a5dec6e31215 0x21b44254bbf87a6) (w 0x2f0633e86ae9097 0x26da5e1c48700a9 0x24325e2ca450722 0x199c35a4bbd977a)) (q (w 0x1d843af8002978f 0x1d8624a84be8ebf 0x1b025e4c03d0981 0x29dc38c4bcb8dc6) (w 0x230a5e6c37914ef 0xeca5e7c38f0722 0xe444a84ac39586 0x1dcc3ea4bd1929a)))) (q (q (q (w 0x1f5633e873e8ee7 0x2eea5e9c6e30e79 0x1f344344bbb872a 0x2f5e055820297ab) (w 0x22da5ecc5c30e71 0xdc459283950476 0xe442124bdb9436 0x1b841e9875497bb)) (q (w 0x2f8626688be97bf 0x22325f1c4cd120d 0xe444f148499092 0x13344464be59352) (w 0x2c762e78b1c97cf 0x12e25f4c0eb03fd 0x14643844beb88be 0x1084582837697db))) (q (q (w 0x16b4370875497df 0x2fce0d585a497e3 0x2fa5fac32b0761 0x19743574bf7862a) (w 0x2fee17f86b497f3 0x16aa5fec51d0ead 0x201a5ffc43d087e 0x1fea403c7e910ca)) (q (w 0x90c0ff47fb90ca 0x300e0558b769803 0x241a602c3fd0ea9 0xc1444d4c078d6a) (w 0x302e1838c0992ca 0x1cfa604c3091811 0xc8c1c14c0d8cfe 0x30461ca89bc981f))))))) (q (q (q (q (q (q (w 0x304e39684eb0b55 0x234a60ac5c908b1 0x145c22c4c1787ca 0x1acc15a866c9833) (w 0x158422c4c1b8d5e 0x11a42a04c1d8ab6 0x308611b8614983f 0x2062611c57308b1)) (q (w 0x144422c4baf975e 0x309e2e38c14984b 0x203a614c7310eb9 0x153c38b4c2b90da) (w 0x1c8a617c6e3185b 0x29c25d4c31856a 0x7fc07683829867 0x229c00b4c35826a))) (q (q (w 0x15c06048a79162 0x30de04f80c5062a 0x11140018bb50fd1 0xc941948bb68fd3) (w 0x9d613a80168653 0x185a5dac09f0401 0x30e622684530afe 0x30ee10080e71589)) (q (w 0xf3261ec34307a1 0xb942154c3f87f2 0xe3c4544c41885e 0x9041004c43929a) (w 0x18b430f4c45813e 0x2cf659e860a8c3f 0x17ae2f584530bd9 0x1b522f6ca6d1555)))) (q (q (q (w 0x8f45994aab8a3a 0x11fc29e4c478bee 0x119c0a44c498a82 0x25c4414c4b8076) (w 0xb6c53e4c4d929a 0xe641ce850d094a 0x7140e3873d0e7e 0x1f743c888690842)) (q (w 0x313e539860a8f23 0x129c2d24c5183de 0x44c0f74c538b56 0x1cbc1a186de98ab) (w 0x316619b838298af 0x7c262dc86d0f35 0x85c1d88c5d95da 0x95c30a4c5f87b6))) (q (q (w 0x10c1d0815298c3 0x16345d783768087 0x1e425d7c4d70656 0x1e4610683ed02f2) (w 0x3154631caed0765 0x1f0c1bb4c6582ee 0x319e1f684208f87 0x31a61b386cf0e11)) (q (w 0x1a42581cb030841 0xc5c3584691895a 0x31b62fa84b898d7 0xc6018848300ad) (w 0x10aa637c65b0d69 0x316c40c4c71848e 0x61c2c78a5f1033 0x136426987e898b7))))) (q (q (q (q (w 0x15d42b7845898e7 0x2e6617f8b9898eb 0xe7c2128c778e32 0x308e2b68c2298f3) (w 0x1ad435782e90d21 0xd9c1b583c898f7 0x31fe0bb81ee98fb 0x3154089854b1629)) (q (w 0x320e397875c9903 0x321643b820b1145 0x15a643c7270ea1 0x322606480c50056) (w 0x322e2ff84670a81 0x2d8a646c5b30b1d 0x2a32647c4c1006a 0x2ba43054c9180e6))) (q (q (w 0x1f6c3ff4c938b1a 0x1ffe001848f0ed2 0x1b5a64ac491097d 0x6541004c978686) (w 0x27c11c81fa9933 0x2c26584881283f7 0xdda64dc3cb129d 0x2c641bb4c9d8646)) (q (w 0x182a64fc1ef1633 0xdea408c81114de 0x2c4c0f94a6f8c86 0x12f2651c52d1943) (w 0x7ba652c5ff08de 0x233258ac121162a 0x85411088f10322 0xa5432f864e994f)))) (q (q (q (w 0x32ae2ac860a9953 0xa6a656c315085d 0x10442154caf855a 0x32ce10a88a89963) (w 0xe1265ac4071199 0xfec6384cb78526 0x1fce3f984449973 0x21ae4358c2b0a5d)) (q (w 0x31c2615c04902c9 0x2a425f4cbb8822 0x182c53c87be997b 0x2a410247bf86ee) (w 0x2b8e571873e94f3 0x25445e8821b0f7d 0x28425f4cbf929a 0x330e04881f29983))) (q (q (w 0x204a662c25515f1 0x94c30b4813905a 0x332611e8616998f 0x332e41787e518cd) (w 0x2b23e3c7e70f8d 0xdc25c4ccd84a6 0xf941d84ccf897e 0x334e12a842a99a3)) (q (w 0x10a266ac5430c21 0x1f1c1bd4cd7862e 0x220405388f099b3 0x12e4667846e99b7) (w 0x33762a1860a88df 0x23c266fc5630c21 0xa6a670c8cd046e 0x338e1c083830072)))))) (q (q (q (q (q (w 0x5c40de81e31199 0x7ba0dec20707a6 0x12b43084ce58242 0x1fc4411885299cf) (w 0x10ba674c4450dde 0x25444408ceb8636 0x81c10d821919db 0x33c6588852c99df)) (q (w 0x3ac1c14cf39052 0x33de331872299eb 0x33e633182950c9d 0x19523f6c7ed0889) (w 0x2a1432a4cfb88d6 0xdac1e54a858c9a 0x33fe32d871c99fb 0x23c2680c6f3190d))) (q (q (w 0x21740938cb39966 0x21764aa8911002e 0x19aa488c1870769 0x1b8439e4d038562) (w 0x1bdc19c86d89a0b 0x150409985829a0f 0x1fc42224d098a72 0x1b7c1b3870c8fe3)) (q (w 0xe144a64d0b8daa 0x86c1178cda9a1b 0x5e465a894e99b7 0x17ec3ae4cb5830e) (w 0x201e40384449a1f 0x2202688c42312a1 0x86c10c89510636 0x345632b86ae9a27)))) (q (q (q (w 0x16aa40ec82d1039 0x297c4a74d17835a 0x346e09083769a33 0x182a68ecc1b1471) (w 0x6f439e4ccb9996 0x206c437860b191a 0x10820dec5b31052 0x25aa68fc71914d2)) (q (w 0x34862d685b30ea2 0x185a691c1710b19 0xf2a692c6150a2e 0x17d43084d2787f6) (w 0x34ae32b87129a53 0x1aba696c4670a71 0xe41c04d2f8cb6 0x180c3ae4d318706))) (q (q (w 0x2de60718b789a67 0xd2a30fc26f0c3d 0x9a414c434b84da 0x1c1631987048533) (w 0x1c2227ac43f09e9 0x18cc38547098c66 0x188613786208e17 0x13e21a4c26d0691)) (q (w 0x9ac16444f9887e 0xb2e13582ca8593 0x13da279c43f09e5 0x10fc27d44f7887e) (w 0xd36136834c89f7 0x1c1a55cc62f1571 0x9b41a347078c66 0x1c36319870c868f))))) (q (q (q (q (w 0x1a3a24bc43d092d 0x18bc335468f8c62 0x19be317866e8cd7 0x19b2346c6310d19) (w 0x17ec57e466d8c5e 0x2e0e1368b8295fb 0x2a0a609c5f91825 0x10746044a838bfe)) (q (w 0x300e0548c029813 0x31a25f6c63317d9 0x17cc66f4c698c66 0x1966313865899bf) (w 0x123a377c62b0ddd 0x18ac378448f886a 0x1bb631586ec8de3 0xcc2199c2650665))) (q (q (w 0x994197433184ca 0x1a0e3148682865f 0x137226fc43709bd 0x98414844dd886e) (w 0x1176219845c8523 0x2cc2133c2670c39 0x49c272461d8c4e 0x2cc60458b7e89cb)) (q (w 0x30ca5bfc5ff183d 0x17dc6224c1f8bea 0x31160978cb69867 0x2ad265bc5f50c2d) (w 0x10d43ff4ab584ca 0x31ce21b8c728fff 0x2d9a69ac5f516cd 0x1d9c0014b67889a)))) (q (q (q (w 0x1da63b480028ecf 0xa3b1c7630005 0x1e9413940038eca 0x1e963d382728ecb) (w 0x9ca3d3c7a904e5 0x1fac22242738f56 0x11163f784448f53 0x1e4a34fc8430d3d)) (q (w 0x217c3c3479390da 0x1df6423877c8f0f 0x1e523c4c82d0f11 0x1f9c3c54795905a) (w 0x1e5e3f387968f17 0x1fd23d5c8651061 0x219c41947e790ca 0x1e9643387a48fd7))) (q (q (w 0x1d8a3d4c8670f51 0x215c3d3476390ae 0x1fb642b87ec8f4f 0xa3f7c845107d) (w 0x21142224003908a 0x1fd641187fc888b 0x1d9a3fec8231009 0x208c3f847679046)) (q (w 0x1e0e3ed87828fe3 0x1ef23c7c7db0f1d 0x1f6c3b447bd8fb6 0x9a613480168ed3) (w 0x5a13cc279002d 0x97c00b426f84de 0x9ae135801684bf 0x5a136c26d002d)))))))) (q (q (q (q (q (q (q (w 0x248400b427784ee 0x201649880168fb7 0x5a411c8ef002d 0x250c00b482d926e) (w 0x20ce49f80169063 0x5a41fc8cb002d 0x24ec00b4843928e 0x5e43f8016908b)) (q (w 0xa1a004c009050d 0x4c143400f801e 0xa1e49182868027 0x99e312843904cd) (w 0x188221cc4410c3d 0xac455c461f8c5a 0x18962898c688c43 0x97a137c44104dd))) (q (q (w 0x10c43ed425f923e 0x1f6e4e688048863 0x208a143c9cf050d 0x274c416480591f2) (w 0x20b64ef88309047 0x20fa418c9db1065 0x278c421483391ae 0x210e4eb8844907f)) (q (w 0x319200bc88b002d 0x85464048458412 0x215e22a8b66908f 0xba413d866d0d69) (w 0x5f4668485f9762 0x219e34c896090cb 0x1c9c3ae486d92c6 0x3c004826c90ff)))) (q (q (q (w 0x23c40c38c549197 0x81c12482371152 0x247e1ec842091df 0xb2a490c39f0849) (w 0x248e1e883cb05be 0x10aa498c7e50845 0x1d9c3dd49378832 0x24ee2498b768f77)) (q (w 0x24fe38b8b170a59 0x1c624a1c49108dd 0x5e4672494794ce 0x273e46688f1139b) (w 0x1b7a4e9c5111555 0x23c2555c6d70a26 0x1bc24b4ab983e2 0x319626084b916cf))) (q (q (w 0x1abc35a82e91761 0x1d54175868e98d3 0x334608d87689903 0x1daa69bc1f3023e) (w 0x2bbc2c74d3987d6 0xf942dc817d0e7e 0x16e40898c5a9a77 0x95446688f11152)) (q (w 0x34f6103824f0486 0x78269fc6f519fd 0x35060c8820100c6 0x1f3443486730e7d) (w 0x191436d83230762 0x122c5c58c6d18d2 0x144428e85ad12c6 0x23340be896b07ca))))) (q (q (q (q (w 0xbfc6884d438bb6 0x185c35982071a7a 0x19fc40f89650fca 0x350c69d858f0cfa) (w 0x34b41f2817d12ae 0x16b42ed8511119a 0x1cfa6a1c96b12c6 0x16e40be8c550f32)) (q (w 0x233447888a907ca 0x81c127824304aa 0x350e6a186108f33 0x1e6669e86730f31) (w 0x25441ed839f1a3d 0x31a410386570f32 0x22a44b48b8b0c2a 0x145c2b78c2312ae))) (q (q (w 0x258c6a185430ab6 0x25544af845910da 0x1cbc4a7872712d6 0x17d43ae872d12b2) (w 0x347e57184228f33 0x13d26a1c0eb09e9 0xda40834d4581e2 0x7fc0f081e501be)) (q (w 0x177c12686149a8f 0x352e2458a829a93 0x61c1ed8c5d0765 0x24433d8c83129e) (w 0x3176478848b097e 0x35362128a690e31 0x1acc35782ff0cae 0x4c0048b769a9f)))) (q (q (q (w 0x1b626a9c00f1aa3 0xa243294d5589a2 0x2eda6abc45b0cae 0x1a145c54d59873a) (w 0x357600381b69ab7 0x31526afc1710b21 0x22a44668d6182f2 0x358e1038255049e)) (q (w 0x207c3b986750765 0xeca6b2cd3b0b1e 0x19cc33d873f17aa 0x23341f2817d0b5a) (w 0x5f42d68d650bbe 0x1e642ef88cd07ca 0x253c393896b12c6 0x25426b2cb4b0e5e))) (q (q (w 0x15fc11e825518ba 0x114c43689631a96 0x1844393896b0f32 0x2d2c3ad8615040e) (w 0xbfc4984c5d9aca 0x163c33e86b3103e 0x16e469d8b8b1263 0x23c44668b73030e)) (q (w 0x34f411e824912a2 0x81c4b589570afe 0x253460783b09acf 0x207c08581110ee6) (w 0x16e41f2858f18b6 0x93c47888cd030e 0x7c2607c2070486 0x22044788003012a)))))) (q (q (q (q (q (w 0x13746a482371012 0x16dc2dc80dd119a 0xec42c78591058a 0x81c48789530766) (w 0x61c0be8ce0858b 0x29543e68817058a 0xf6c1cf84210fba 0x15944548c0f12a2)) (q (w 0x81c62e8d670a4a 0x25a46b286110c2a 0x1e6422989630d72 0x253c393896b0eb6) (w 0xe0a162cb4b0e5e 0x303e1a285b7826a 0x2e2c62ec65b18f5 0x35964af861519c3))) (q (q (w 0x2daa6b3c95f19c1 0x255c10388f10226 0x347a6b4c8a90122 0x1abc35a867d05fe) (w 0x16e45c58d1f8cb6 0x8dc4a888cd07b6 0x150c2bb8d690486 0x12e422d8d670c22)) (q (w 0x25ac2458d4b097e 0x34ea6a5cd65040e 0x317446689650cfe 0x25ac4b1895f0bbe) (w 0x347c33f89649acf 0x35a61ed85b91a76 0xe3c1cb839b1569 0x164421082bf09b2)))) (q (q (q (w 0x2d3c3ee83b30762 0x1e6c52a81870f9e 0x233411b88ef11e2 0x34f44a883db1ad2) (w 0x337c2bb89571152 0x81c6a58d670c22 0x25ac4a782c51aca 0x2d2c3ad87270e5e)) (q (w 0x21b44b186b912ba 0x153c67842bf8f32 0xff43ab42c58f3a 0x337e0908a628f33) (w 0x17c4678c72d0eb9 0x4e40a08b769a7b 0xafc69e89589a97 0x34f61568380857f))) (q (q (w 0x14b26b2c67d0e71 0x153c089858d16a2 0x45c49f4d6789ae 0x35a640c858c927f) (w 0x23c4454817918aa 0x35ae103824304aa 0x19b25d0cba10e7d 0x306c634869104f6)) (q (w 0x25544af84590bb2 0x19dc39c46919716 0x21d4590858b0d7a 0x1b8c42c885b102e) (w 0x5e440b858c8cef 0x8f44a888f10f22 0x153c2a688a904aa 0x31a432b86770e26))))) (q (q (q (q (w 0x255c26b89630c2e 0x16b4487895312ba 0x25642ed88cd0a2e 0x1b8c5a5875b0b8e) (w 0x25ac15f896712d2 0x25544af84590bb2 0x145c3488d2d1716 0x11645a5875b0a22)) (q (w 0x13022a6c95512be 0x19de037800516ca 0x21b2348c46f092e 0x14742a68b8b19fe) (w 0x25544af84590a2e 0x219435d858c8a9b 0x1aec39e47918e7a 0x17d42a686109adb))) (q (q (w 0x35c660182009adf 0x1cf26b9c5130ea9 0x1b8c2dc83ed15ca 0x35d6203875495cb) (w 0x358c162c1130589 0x22a412188f109ae 0x45c2964d6384aa 0x35e61918aa89aef)) (q (w 0x15362fa854d0c29 0x1c5a49fc395127d 0x1b8c2dc83ed0eda 0x44c1088ca28edb) (w 0x17d430a4d7b8a9e 0x35fe089852c9afb 0x1c5a6c0c80d11e2 0x1f9442c842117be)))) (q (q (q (w 0x21025efc815101a 0x1af26c1c6830fe2 0x361e2948d858c7e 0x15346b7860d0eb9) (w 0x362e0378b769b13 0x2dda6c6c0a30405 0x16762ce8c91199e 0x363e1bb86bb0e2d)) (q (w 0x295453387dd18f1 0x2ecc1014d918f3a 0xc5c2048d509b27 0x257c217842b0622) (w 0x10ac17283209aa3 0x68c5bb4d95885e 0x8dc6c04d97834e 0x1db438b88cd10b2))) (q (q (w 0x1db61cf84d70dc6 0x205c1d9867b0b21 0x5f421087dd0f9a 0x364447788cd07b2) (w 0x1cac4b1894f1716 0x25441cf876d12d6 0x1db610384d71ac6 0x19d43cd8b210e75)) (q (w 0x44c0bb884503de 0x90c46688f107ca 0x2c0a422c207049e 0x21144a8839f07b6) (w 0x258c4a7896b0dc6 0x1db44ac87310e52 0x255c454854d040e 0x35bc2a1855b0ade))))))) (q (q (q (q (q (q (w 0x25a44aa895f08b2 0x15366c482bf12ce 0x1db618883f90859 0x1d42422c17103dd) (w 0x15b46b748ef9902 0x25544af84590a9a 0x15b637e87508a9b 0x1c82640c17119c9)) (q (w 0x5f43c84d6f8dc2 0x16e42c647918b72 0x3c467a4d8182f2 0xc2449088a899eb) (w 0x81c127824912a2 0x36261b587089243 0x206a490c24d1241 0x34543894d99909a))) (q (q (w 0x162c40d8a671b37 0x1d446c487569b3b 0x36762458d9c9b13 0x1aba6a9c95f1aa5) (w 0x1bec20a8d530cbe 0x16b43428d210eae 0x2cf2690c5b5119a 0xb946a94d9f844e)) (q (w 0x137640384dc9b43 0x14f2403c2a90cb1 0x11626d1c601025a 0x1d5a6d2c5e30bca) (w 0x13e26d3c6b305ca 0x36a629f853901d6 0x1a0a6d5c42b12a1 0x36b639c873d05b2)))) (q (q (q (w 0x193241ec83d0d05 0x36c62328daf8cba 0x1c4c39c86571781 0x36d6268858c9b67) (w 0x10446dbc31b0859 0x8844a88881119a 0x36e6103822d0456 0x1aba6ddc41112a1)) (q (w 0xfac1394dbd8902 0x370618d86b49b7f 0x1c4c38c835b0ddd 0x370e14a83848ddf) (w 0x8d4454811311e1 0x137a6e2c42b18e2 0x371e294852f01ae 0x201e38988070e2d))) (q (q (w 0x201a197c373065d 0x17121b9c7a91072 0x3a2e2c7ed1042 0xb5421148218812) (w 0x33aa6e4c3eb0e76 0x12ac0604dcb8496 0x4f40988cb29b9b 0x2b44305485d90ba)) (q (w 0x182a6e7c73d1967 0x374e2108dd195b6 0x36b26eac5f90eb9 0x5aa6d6c7f11082) (w 0x1ebc1484dd796f2 0x1954240864e9bb3 0xf4420282ca9bb7 0x37663b38dd89bbb))))) (q (q (q (q (w 0x367a679ccf30c15 0x11b429f4d9f87b2 0x25341ca837688db 0x2dda6efc3230686) (w 0x13da6f0c131024e 0x18526f1c5a701de 0x12146344de5849e 0x37a622d864c9bcf)) (q (w 0x169436c8171160d 0x35943574deb8e5a 0x37b62f986149acb 0x37be22784651b51) (w 0x37c6226865d18d1 0x36ce5908a671b65 0xe026f9c2670d79 0x37c0844df58686))) (q (q (w 0x1d7206fc16d02de 0x174422c4df78bfa 0x89467645d58baa 0x1c7a676c207044e) (w 0x8ac4404df98dc2 0x80442e88a9013e 0x255c47881ff15b2 0xf414c4ad9840e)) (q (w 0xe1201ec64f0c9a 0x1c826fdc13b052e 0x4dc5bb4dfd8a86 0x380633284589bff) (w 0x380e2b3855d08b1 0x11b2702c6610c99 0x15c422c4e078282 0xd9c3854e098af2)))) (q (q (q (w 0x253438f83831c17 0x1c8a706c10b0242 0x378c2d04e0f8cb6 0x38461ed84209bc7) (w 0x108a709c1990b49 0x1bfc38f4e1587b6 0x386620087549c2f 0x3b41a44e1b8dfe)) (q (w 0x387e1e48e1d879a 0x38861ff83350795 0x5b2711c36b0e15 0x114c2a64e25809e) (w 0x10546a94e27889e 0x3e40a74e298826 0x38b61ed8b3c9c57 0xe0a717c6f70e41))) (q (q (w 0xc4c35b4e318a66 0x38d61ed8d1e9c67 0x16d43aa8e291199 0xbac3aa4e378b5a) (w 0x12b425485a09c73 0x38f61a183ca9c77 0x38fe37b833d0db1 0x35962d988691ac9)) (q (w 0x1b5a720c6870ea5 0x10a26a2c6d51a8a 0xd0c6714e4387f2 0x2a062458a809c8b) (w 0x8023c8c3e50f21 0x2334723c0a70466 0x5c40c3817d11e2 0x14a4540858a9c93)))))) (q (q (q (q (q (w 0x2582540c80d102e 0x258c34c8b8b0cb6 0x39360c78c029c97 0x80a727c4670c99) (w 0x220465380a710ba 0x85411588f115b2 0x29c100485d840e 0x2334440819515b3)) (q (w 0x854110822b11e2 0x388c2154ca7840e 0x12fc66d89510e3e 0x15e42b884590922) (w 0x257c4aa8ca71152 0x37e46b24ca7840e 0x25ac26b8529101a 0x365c70688f09c47))) (q (q (w 0x31a425485a308a6 0x13444af86af18f6 0x209440685290a5e 0x11ac22d85430c16) (w 0x116c7118959194e 0x393c4ab89670a86 0x25844aa861f0c9a 0x392c5c589630d32)) (q (w 0x11fc2374ca792b6 0x149442e4d978972 0x392c5a08b8a90bb 0x329c4af89551c06) (w 0x22a43428e089683 0x182c5c58db90d5e 0x257c4aa8a81104a 0x255c26b8e4b0a86)))) (q (q (q (w 0x329c4b3895b1682 0x36e62488a829683 0x2ae60488c031571 0x25626f1c4911bc5) (w 0x2d066538b411692 0x1ffc3fc844308b9 0x9c03080d30ed2 0x14b4294858b0b1a)) (q (w 0x110e1e98d0481a7 0x14fa653cdff11e1 0x28e26ffc46914d6 0x2842614e2398d2) (w 0x2940508b769ca3 0x2cb43fd848e9ca7 0x199c32d829a8ff7 0x395e37e84589cab))) (q (q (w 0x12e272cc3130d65 0x152c6bb4e5b892a 0x397672587229aef 0x15b422c4b419682) (w 0x13022b6c729163a 0x119c5418dff1b16 0x397e1b38cfc9b17 0x10ac638823b139d)) (q (w 0x39862ea85a6939f 0x329a731c1231805 0x329e085803303e6 0x14b4294802708b9) (w 0x362c075853e9ccb 0x34a6c5cd2d08ce 0x34ac6b240d389ae 0x209c6d988289a57))))) (q (q (q (q (w 0x1ce42508dac9acb 0x34ae42c8d2a9b5b 0x34ac40688751b0d 0x37ca6c3c4d70dc6) (w 0x34ac34f88750fd6 0x135c35086e31b0e 0x1fae23084b88d3f 0xe0a2cec0ef0b39)) (q (w 0x114c6a58d0901e2 0xd424b8b770532 0x2a0c260848500de 0x19541588b411b16) (w 0x255430f8e4f08ce 0x138409c8c8a9a97 0xd422c8b770532 0x13042428491092a))) (q (q (w 0x257c4aa8d8b1506 0x352c6c3c2b108ce 0x187c2338e4f0caa 0x10444664d4b92aa) (w 0x1cac4a7842b02fa 0x19e435e86e312d6 0x2d3c425858b0b1a 0x336c2948951101e)) (q (w 0x135c25c84bf08b6 0x12643d44db3840e 0x1fdc38984970dca 0x130422e865700de) (w 0x116c23980270c9a 0x206c58885290a5a 0x216431a848b0b16 0x1d72372c4d71502)))) (q (q (q (w 0x209430586e51b66 0x258c4a9895d1502 0xdca372c95909ae 0x195c23c8c690932) (w 0x299c294871309aa 0x1cf4434886f101a 0x336c4a8842b07a6 0x1b8c6b2860b040e)) (q (w 0x254c4ae872912d6 0x2e2c3ae86a10c6a 0x1b9425c84bf08b6 0x259c4aa861f12ae) (w 0xf4c1ed8daa9b67 0x216c1038b210e7a 0x195c6b287130c16 0x253c4b58c690dc6))) (q (q (w 0x2e2c3ae87310e52 0x255c3728db30922 0x2e3c4b389550c3e 0x2d044b4895b1a96) (w 0x29c6538860a8dcb 0x21b25a0c7a90fed 0x113c2f446e58dca 0x36ae35d83769a97)) (q (w 0x2a026d9c12103e5 0x48c6b84df389ae 0x36ee6dd88cc9ae3 0x10aa55ac3511569) (w 0x214c3764e678496 0x2442604e698fe2 0x14bc55281f29cd7 0x39be2538c189cdb))))))))) (q (q (q (q (q (q (q (q (w 0x1ce41af85071cd1 0x12a4357435f8e7e 0x39ce32d8a831ce3 0x2a473acaad11e1) (w 0x39de24984bf0122 0xf4c73cc15b0855 0x1b2439e857d0706 0x254438f86e10dea)) (q (w 0x182c4138b211c6a 0x21b273dc65b12b6 0x257c4aa8e031ce6 0x15f437a871e9cfb) (w 0x1c7c22189ce9cff 0x25343d18b211cfe 0x39ec417882712a2 0x255c4ad860b1c6a))) (q (q (w 0x2564397894f0cb6 0x114c6344e7b8e5a 0x35444a84e7f8afa 0x23c425f80a919b6) (w 0x1ad43578d130952 0x233473f857108b2 0x37c473d820719da 0x25ac73e895f12aa)) (q (w 0x2e2c32d895b0dca 0x48c4544ced8eba 0x21b273dc22b1806 0x19946344ced99da) (w 0x383c4334e7d88b2 0x33b4740c9631cff 0x150c7404ced9716 0x25a467689691d03)))) (q (q (q (w 0x33b6372887f1716 0x119c5418b670981 0x209c10c860a96cf 0x394c5a788f11102) (w 0x1344277858b1806 0x12446f089591916 0x2a0c260848b0926 0x258c433854308ce)) (q (w 0x256c22684530b06 0x124e676870f0dca 0x2d9c2758ca71915 0x2a0c260809100de) (w 0x20bc3d1886d08ce 0x29b4454885d0c16 0x256c4af89550926 0x15ea249c5430dca))) (q (q (w 0x1302277c44d08a6 0x297c22d88f11cc6 0x354242ec10b0a5e 0x233447882311a82) (w 0x25345e888650242 0x1c6442e852f070a 0x1e8c3b9880d14ce 0x182c41788251052)) (q (w 0x324404181e090bb 0xd1419c8b771aa6 0x80c72681fe994f 0x329c4a6812111e2) (w 0x219429788cd0216 0x378619187cd101a 0x23346538d411895 0x2ddc40a877310ca))))) (q (q (q (q (w 0x116c08580e90a5e 0x152625c32308d6 0xe140b28bd119d6 0x378442c87191896) (w 0x1b6c191885d040e 0x116c23586450c42 0x31a432b865f18ca 0x1cbc4a7896b0e1e)) (q (w 0x80242ec72d12b2 0xcc2261c4c300e6 0x19cc3dc83b5157a 0x24c2c780030cf6) (w 0x2af65568187023e 0x145c287851b10b9 0x37c42bd85810a32 0x2e2c372895b10da))) (q (q (w 0x124c27789570a86 0x124e3ae8ced0e1e 0xf6c39f8675075d 0x113422f8c648ceb) (w 0x2f466c5886c90bb 0x354242fc4a910bd 0x233470a8951046a 0x1acc478817d05fe)) (q (w 0x122c2548aad0b1e 0x39dc26084b90122 0x22a411d842a9897 0x12fc08b83d3015a) (w 0x19f4254894d0e7e 0x192c3578dc1070e 0x42c23586db0c8a 0x22a45d288f08c97)))) (q (q (q (w 0x25344668117153a 0xc8c1a280ed10ca 0x1cb44ac872f129e 0xbfc70a4ca78216) (w 0x192c32289510d6a 0x14bc5bb8ca70db6 0x39dc625845b08d6 0x1cb44ac872f129e)) (q (w 0xd1c2048dc48c97 0x19d41c288cd12a2 0xc8c653810b10ca 0x188422d86db0a5e) (w 0x192c6348c650c8a 0x203440b8b210dc2 0x35943f287a30ee6 0x182c4178825104e))) (q (q (w 0x253c4b589630e1e 0x192e39689590e5e 0x233233ac363068d 0xc6c44082251aa2) (w 0x336c25489510d66 0x81c26084b91576 0x1c341b5842a9577 0x7fc0c788cc9897)) (q (w 0x23c425f82251806 0x370468984a91102 0x329e10386b50d5e 0x12a44408e7b097d) (w 0x329e3578dc1194e 0x10ac21783631b41 0x197c32286db1a27 0x114c1038c4b194e)))))) (q (q (q (q (q (w 0x80c091893a9897 0x8b466d88a9097e 0x33bc4788c4b12a2 0x81c3878abb08d6) (w 0x6f433987389277 0x1c4c42d8a671642 0x6f6370851d0a42 0xc4435982eb0859)) (q (w 0x312e648820090b7 0x86c25f88f1092e 0x1b6c689895119b6 0x195c32f8645037a) (w 0x24ec22c8c6918ca 0x257c4aa864b040e 0x258c3878b8f12ae 0x6f6396895912d6))) (q (q (w 0x300a325cabb18c9 0x61c25f88f117d2 0x162c2c6848b02e2 0x116c294880f169e) (w 0x209430582070c96 0x25640de84d11502 0x255c397872d129e 0x31a20dec70f171e)) (q (w 0x6f43ae464b9ce2 0x217e42f8c1a837b 0x257c4aa81bd08de 0x35c64941bd8e1e) (w 0x2a740c38a5f157a 0x31942408c6881af 0x7d249dc44d0e5a 0x2aee0c3858f1032)))) (q (q (q (w 0x2f440de893b0eb9 0x2e2c372895b0926 0x6f6372887f19da 0x14ba249c4a71849) (w 0x205c06946e588b6 0x34e3058825101a 0x20344b08de90a51 0x182c41286991c96)) (q (w 0x39fa55ec96309ae 0x258c30f8abd0a86 0x25644b3895b12aa 0x6f42ff89570bf6) (w 0x19e435e4abd9716 0x1a7c40b88750b16 0x25a45c786e31a56 0x135c4b5895b157a))) (q (q (w 0x255c2fd895912ce 0x33bc5c581bd0bfe 0x180c478895b1716 0x37e439c469f837a) (w 0x2c844b586af0cfa 0x2e2c725860b104e 0x2af65c58e8112b6 0x48465f83fb139d)) (q (w 0x253c4668343129a 0x273e191818702f2 0x110e1e584430db1 0x273c45481131bbd) (w 0x5c40c3894f0886 0xd0c06b894e8887 0x1b843bd86d9013a 0x253408f87390ec6))))) (q (q (q (q (w 0x7c40f7848d0ce6 0x1364221858f19ca 0x1ae4487895309a2 0x20bc3b987c70f46) (w 0x209c5908825102e 0xd0c5df40d78c16 0x19cc4a7894d0e7e 0x162c0b881870242)) (q (w 0x258c06b8c930a5a 0x209c40688171642 0x25a45c7860b104a 0x255c3ad895b157a) (w 0x25ac30188f10bfe 0x1a7c0de85fb12b2 0x110e103842a81af 0x2e2a246c21b12a2))) (q (q (w 0x23c44ad80d719de 0x1c7206bc1bd0c06 0xc8c361469f8cc2 0x253c2c583cb0cf2) (w 0x32d40c3881710ea 0x182c649882502e2 0x2af63f888528cf3 0x19e42a18e7f171d)) (q (w 0x259c26b8b8b12c6 0x23c42ff89570eb6 0x19e62fd89590c06 0x2f463798e4b0e3d) (w 0x2fa60898ddf1a31 0x19ec1a183b5129d 0x273c672858f129a 0x273e1918be91152)))) (q (q (q (w 0x5c465a81871935 0x7bc554894c97d3 0x205c4e78be919ca 0x20943d187c70ee6) (w 0x25a45c7860b105e 0x256c33c896317a2 0x23c42ff89570eb6 0x6f42fd89590c06)) (q (w 0x36ec246467981ae 0x35c33c821b041e 0x256c0de860311e2 0x393c6c3865481af) (w 0x196c72741bd88ce 0x150425a85a2891b 0x6f44b046798bf6 0x187c4b185fb0d32))) (q (q (w 0x35c4b585b312b2 0x6f64ab895512b6 0x2dac0488c9518d1 0x1c8a4e7c5250bf6) (w 0x44c70688a90ae2 0x2584326845b139e 0x258c0f586991c96 0x39b25c7c9550c3e)) (q (w 0x218c42c87a3101a 0x195c23a89ce97a3 0x25745e883730e26 0x1a840f585fb12a6) (w 0xcdc0438416939f 0x3cc0f081e31a26 0x167c729824501f6 0x130425c8c8f0b36))))))) (q (q (q (q (q (q (w 0x167e39885fb0caa 0x197c2cf86210709 0x25642e188cd0b5a 0x256c06b896b0b66) (w 0x2f4605b80548b3f 0x12fc6a9810302d6 0x1ad427784910d12 0x11ac14a8c690d5e)) (q (w 0x167c326864f08c2 0x484089894d1152 0x1a644b089cf0216 0x16ec5c789690dc6) (w 0x17ec2e188cd0b7e 0x187c5c5896303d6 0x256c06b85b312b2 0x6f4292896b12aa))) (q (q (w 0x256c06b860712ce 0x1c4c23c8372837b 0x343c4ac437390b2 0x25ac4ad80d70b66) (w 0x13b433c41bd837a 0x2fba2cfcc03026e 0x310c33cc3db0656 0x42c09f8951129a)) (q (w 0x80410282350462 0x253c0ca85fb0b3e 0x13344b2459f8e62 0x8ec0548d50939f) (w 0xab42be84bf063a 0x1ad422984910d12 0x118472e8c690d5e 0x187c32d864d0c9e)))) (q (q (q (w 0x391c44089cf12aa 0x23c42cf85fb032a 0x16b42e188cd037a 0x35c2d9896712b2) (w 0x8125c7c95b12d6 0x134408585a3096a 0x1604383852297d3 0x7fc0798231066e)) (q (w 0xa6422c81350202 0xd42cd84911806 0x195425c84c10cbe 0x6542fd895f0c9a) (w 0x148e6f889550c3e 0x116c2978be90a51 0x1b8c1b9880d0a46 0x257431a8b8f12d2))) (q (q (w 0x22044e786a112a6 0x255c2fd81951c8e 0x23340de88f10b3e 0x259c4ac85ad0b86) (w 0x35c2d985bb0b7e 0x258c433895b12d6 0x8c46b881fe8a47 0x255c291854b1152)) (q (w 0x259c2fd85ad0b3e 0x25640de88f1032a 0x25ac2e188cd0b66 0x25646fb895b01ae) (w 0x35c2d981bd11e2 0x33ea0dec95b12d6 0x13c47094523852e 0x11ac32945818e5a))))) (q (q (q (q (w 0x2a54329459b852e 0x2ddc22c846b0cba 0x169424a849109ce 0x17ec4af89550b4e) (w 0x1cdc6f5459f8e5a 0x196c4b483730dc2 0x1e6c52a86530f9e 0x13042ce8ab9006a)) (q (w 0x1a8431a895312ba 0x11ac0cf894f02e2 0x2e2c2cf819d16ee 0x6f42c085bb0b7e) (w 0x25642e188cd0bf6 0x16b44ad896b0b66 0x256c303886d01ae 0x24473a41bd81ae))) (q (q (w 0x143c27c459f814e 0x2ddc0198c8b139f 0x2a0c6c584c100de 0x34b254ac4670bfe) (w 0x119c2ff853f01d6 0x2e3e15686529573 0x79c14c80e51a11 0x2a54255803508a6)) (q (w 0x17fc54184c116ce 0x187c32686550562 0xac4714846712aa 0x1954326848d1b62) (w 0x16b44aa8b8b0c3e 0x25642da88cd037a 0x255c233895b01ae 0x3bc0738c8a891b)))) (q (q (q (w 0x255c2468a9517d3 0x181c4ad448d90da 0x12145424a9581ae 0x10446884c258c9a) (w 0x204c4274c4387a6 0x325637086c0909f 0xab41748e171aa5 0x196c32786b50d5e)) (q (w 0x205c6af81e69937 0x1b84384837306da 0x122c2558e290eb2 0x12e432f84530d0a) (w 0x254c4ae864d18ca 0x18d44aa861f12b2 0x12fa653c9690d42 0x39242c8848b0b3e))) (q (q (w 0x1d6432f8e288b3f 0x4040f34cbf8d5e 0x300c054818f011a 0x4060488aad11e2) (w 0x22a408a8041029d 0x6243b480f5020a 0x1a42c8805903ce 0x12fc245849700e6)) (q (w 0x1a143a384590202 0x132c3f98cbf0d0e 0xdcc370859f1102 0x20343d1878b169e) (w 0x11842948815101e 0x1cac4a78ca708b6 0x243c4a9895d12be 0x1a842da88cd0b5a)))))) (q (q (q (q (q (w 0x18d45c58c9b12d2 0x187c06b85b10b5e 0x259c4ac84d712aa 0x3d64ad81bd091a) (w 0x40622986851b11 0x38dc621865f17f5 0x1f941b986e10eaa 0x116c2948815101a)) (q (w 0x257407a810118ca 0x16d446685ad12a6 0x2e2c64d89690d42 0x35c2d885af0c6a) (w 0x256426b89550c3e 0x256c0de848d12ce 0x1c0c3438d5281eb 0x38a471b84590eae))) (q (q (w 0x257c4aa865f0cba 0x4562da88cd0b5a 0x116471b87031aa5 0x193c23082ad05d2) (w 0x45432686b50d5e 0x326c07a875b0202 0x6f42d6895f1716 0x187c4ac895b01ae)) (q (w 0x181c4b1886712aa 0x381207ac0d712b6 0x1ca4687414f88c2 0x3d607a81bd091b) (w 0x3d22cfc2ad0531 0x1c7a487c1bd10fe 0x42c6864c9b8cc6 0x32d415681ef19ca)))) (q (q (q (w 0x329e2d687551c6e 0x11646a98461171d 0x1a1c65386f90df6 0x257c4aa86af0d6a) (w 0x17fc4ab8727022a 0x25a2653c60311e2 0x1d5437086f306e6 0x1f7435a82ff1886)) (q (w 0x348408a8ca714aa 0x257431a8b8b0d42 0x3d439385ad12a6 0x23342d785b1037a) (w 0x219c4ad80d70b6a 0x2a544ac8963121e 0xdce229868e822b 0x1682487c4a91505))) (q (q (w 0x17ec2488afd0b3a 0x254e3938d0e8b3b 0x4542fd887f0379 0x118c26040f581ea) (w 0x35c30480f4822b 0x135c29640d792b6 0x6f626b852881eb 0x17344aec47f18c9)) (q (w 0x185c6a486150a9a 0x2a5606b824d0bea 0x28e2621c6e31605 0x15fc1cf84671a9e) (w 0x12a4454854312d2 0x12fc260847f0a9a 0x329e06b8e270bea 0x2e2c65ace4b0d5d))))) (q (q (q (q (w 0x11fc2a684a9194e 0x35c2fa84bf0982 0x44c26b8ca2994f 0x353c4878960997f) (w 0xe7c4b18b8b0d32 0x255c2b18c1d12d2 0x25544af80d7197e 0x11344ae490f8a86)) (q (w 0x243c4b382bf12c3 0x17d44ac8ca70122 0x2daa487c8a901ae 0x255c25c811308b6) (w 0x255461185630922 0x23c42a185f512be 0x12445c4854c96d7 0x10942d3896505fe))) (q (q (w 0x1f94398819f1242 0x1c5c1ed8863129e 0x25a41cf86e31886 0x81c308854316d6) (w 0x22a41278951046e 0x24862fa86150492 0x11342428c691715 0x24844b2c967057e)) (q (w 0x23c44878ca70122 0x93c11b824912a2 0x17d43088615040e 0x7fa487c96b01ae) (w 0x10240ef4921826a 0x17d44ae8616994f 0x243c2e685df0a9a 0x2d442984cdb81ae)))) (q (q (q (w 0x12047114ced8b16 0x17d42608cef88c2 0x14ea67dc0d70a9a 0x2d8c003803309f2) (w 0x116c636453b88be 0x162c2988d098916 0x1e6c3ce8b4f1622 0x255c08984d703e6)) (q (w 0x389c2fa86b90a76 0x244478895901ae 0x117c6ff8b628a77 0x316c641894e9a1b) (w 0x35c2fa84b90916 0x23c4454811312ce 0x14ec686895719de 0x8dc12488a919f6))) (q (q (w 0x256466d82070c1e 0x16b42ef85cd0a9a 0x2a5406b85f5121e 0x113430f8a848a77) (w 0x158c2338d1c921f 0x30e254ac95f01ae 0x23c46018c4719c2 0x2d3c3c88d81129e)) (q (w 0x21a440a880f0ee6 0x11bc26b8a81037a 0x116c25f8a9512ae 0x113442b84a7095a) (w 0x185c30a85430bde 0x257c06b8e270bea 0x25ac4ac85b912aa 0x243a4a7c53b119a)))))))) (q (q (q (q (q (q (q (w 0x25544af8a3908ce 0x323c0fc8c8a921f 0x1acc32a84d10172 0x12a442f861f1b3a) (w 0x21b254ac4c10972 0x1b8c4878a9508ce 0x158c2b08c1d12d2 0x25544af80d70bea)) (q (w 0x25ac4ac85b90d72 0x150c4a7853b119a 0x2a563598b8a921f 0x108c39f82ff0cfa) (w 0x25443ee886916e6 0x255c26b8d6b1502 0x35c2fa8543121e 0x23344b589590b72))) (q (q (w 0x243e4a782070a76 0x17bc2538a831471 0x389c48786110a76 0x306a540c0d70bea) (w 0x2a0c54086af1c96 0x17bc2538ce7089a 0x389c48786110a76 0x2a0606b85f512be)) (q (w 0x2b92575caeb0765 0x383c359896905fe 0x135c6b589511716 0x129c540895708de) (w 0x18442f7844d19ce 0x16e44a78207121e 0x35c71385f512b2 0x25ac29d88cd12aa)))) (q (q (q (w 0x1244541886c921f 0x25544af80d7183a 0x253e6f3854c90db 0x2e415682430639) (w 0x1ad43278b6b0d12 0x15dc32d88a90d5e 0x2442e48615040e 0x2a062fa8491097e)) (q (w 0x3464884f70b45 0x15fc11e8253015a 0x333c25f861f1502 0x172424889430c2a) (w 0x21b45c5894f089a 0x255406b8e270bea 0x219a436c90f0d72 0x15344a1c9631be2))) (q (q (w 0x2e2a4a7c0d70b92 0x18442e4854d1286 0x35c2fa890f10da 0x17bc4ae861090db) (w 0x113429d8e270bea 0x35c4368967057e 0x243e08981f28a77 0x21b606b886d12c9)) (q (w 0x184429d894f1715 0x14ee06b85f510da 0x257c61186851969 0x21b606b853b12aa) (w 0x90c4a8839f1a9d 0x130432a80b9191e 0x17d42b284671152 0x250e10386b30a86))))) (q (q (q (q (w 0xa0417287090eb1 0x15fc6b18253063a 0x306c15a894312ae 0x185430f86b30d5e) (w 0x17d42a68afb0d0a 0x14ec4aa895f1c4e 0x259c436896901ae 0x35c2fa8b8b12c2)) (q (w 0x1184433494392b2 0x17744a7c96318ca 0x17d44a1861115f6 0x35c29d895512be) (w 0xafc226894e9287 0xafe06b85f51286 0x323c433c65110cd 0x2e424289630c3e))) (q (q (w 0x15345c4847f0982 0x18445c587290b3a 0x14ec15f85cb0c2a 0x250e06b85f512aa) (w 0x90c18e82ad10cd 0x2e2426080b91286 0x1534343848508fe 0x2e2c436859d1b12)) (q (w 0x258c30a86110c3e 0x14ec15f87290b96 0x35c2fa89551c4e 0x35e29d82bf12a6) (w 0x2bea15fc6ff0e41 0x14ee30b86150ae6 0x1d522a6c1110f85 0x12b4357459d8df6)))) (q (q (q (w 0x45c5d7486788b2 0x250e647865490db 0x13da4a7c65b0c99 0x172c694495381e2) (w 0x258e38d86ae92ab 0x33924b2c6850ea2 0x1c2a540c4d71ad2 0x2dce38f8b6b8a32)) (q (w 0x2ebe2e182251b9d 0x232601c0a70405 0x5f42c64cb58956 0xe4075826899b7) (w 0x339e234853e99c3 0x16d44c48407119d 0x16cc7164cef8b66 0x34362b2853e99f7))) (q (q (w 0x2cf2688c5c31995 0x261a689c3ed0b86 0x1c41354d19873e 0x34861f2873e9a3b) (w 0x374a571cae31c29 0x1da2695c559073e 0x10826a0c17f0306 0x1cf26a8c39907ce)) (q (w 0xf9c210835b86b6 0xc0418187649abf 0xf6c5618e149ac7 0x6040c287669acb) (w 0x177c2ed84589ad7 0x35c62da8d9e8bb7 0xe5e1ea83970841 0x361e180830304e5)))))) (q (q (q (q (q (w 0x24526c4c1a90b55 0x24564be8013001e 0x25326c5c19f0799 0x26026cec9810d36) (w 0x167a6cfc9830d26 0x2448a459f806a 0x36862fd8976922b 0x13026ddcdf310d1)) (q (w 0x143c36a459f8b3e 0x1b8c3894dc58a32 0x37862fd84be9bbf 0x1d526f3c50f09e9) (w 0x1a6c4c04de986c6 0x6f426b8b529be7 0x37de2ff875c96a7 0x2fca60ac5171829))) (q (q (w 0x44c5b44bf38e62 0x37e62878d4296d3 0x2ba63058ae90b15 0x14a62c88b510a51) (w 0x2452377cabd0ddd 0x1024215491592fa 0x2af66a48c7492fb 0x30406282b30061)) (q (w 0x79407081e88063 0xadc2448c889c0b 0x8fc2174c898192 0xf3407683c89c1b) (w 0x388e17286b29c27 0x2e72713c8250c15 0x5e40f84e2982fa 0x2bf423084589c5b)))) (q (q (q (w 0x392611288c69c6f 0xf945ce8bd51819 0x11a405284ba981b 0x1ca458e85a48977) (w 0x39361b383489c97 0x397629c8ce10a7d 0x195432b82891799 0xcc1364bcd8c9a)) (q (w 0x1cc468b4e6381d2 0x39b624884b89a2f 0x14fa561cac30845 0x4f44974e71939e) (w 0x39de074826c9ceb 0x1b7c36a8367068d 0x2d3609b8b4c9cf7 0x1b7a73fc4eb0dbd))) (q (q (w 0x3a0627586d506ce 0x13ac74083470dbd 0x130e05484c2868f 0x193432a82b10531) (w 0x3a0e11688b49d03 0x3a161ec82230845 0x7fa6c9c0ab1b25 0x4dc4534e87826e)) (q (w 0x119c32a4e899166 0x3a360d382009d17 0x3a02232c46508b1 0x1cb41a34e8f88ce) (w 0x9f41a58382868f 0x1502748c3850536 0x12b42f44e719ce2 0xee43aa87531d27))))) (q (q (q (q (w 0x170c6064e958dae 0x3a5e19586c0981b 0x1b0274ccb851461 0xcac1ba4e9b9096) (w 0x18bc7278a209d3b 0xc447214e9f8c5a 0x3a8e23386529d43 0x1ea752c6af1451)) (q (w 0xe1203dc7630ef2 0x19523bcce91006a 0xf32753c035006e 0x160c29e4ea98e62) (w 0x3ab61828e149d57 0x169a6eecddd0795 0x345e68b84f70a22 0x3abe002800d028d))) (q (q (w 0xe141c0813b1ced 0x3ace28884f69d63 0x3ad663484810981 0x113c2e78d731c95) (w 0x196c32745cf97fe 0x3ade0558b969ae7 0x34a275cc3eb14f9 0x1a2c3ab4ebb8a86)) (q (w 0x3af62308afa8d17 0x307a75fc48116c9 0x11fc5b240318062 0x5ec07b81c4983f) (w 0x5ee33286ae81ef 0x221a760c1210a59 0x3b0e4d788f70432 0x1e623e1c1210f85)))) (q (q (q (w 0x2441647998e56 0x2462762ca2d001e 0x3b1e4cc800f0012 0x324a764c1a30f59) (w 0x4c7634ecb89ae 0x3b363018bd69d8f 0x13e2767c28704d5 0x2012768c5970a22)) (q (w 0x4c4808009001e 0x4c48e4ed39202 0x3b564d98009001e 0x247276bca710e2d) (w 0xfa76cc1a1034a 0x13344dc4edb88d6 0x3b7e11c8d8c9dbb 0x1c22770c51109e9))) (q (q (w 0x1340b34bfd97fa 0x1c1e5fe8706809b 0x2ff62d985b511d9 0x26540d281a1125d) (w 0x17dc11e82029dc7 0x3b9e26688849dcb 0x22a646682211151 0x3a1a466c50f0b05)) (q (w 0x6847434ee9831e 0x13345204e878c02 0x3bb63718ed69dd7 0x972777c13f167d) (w 0x6a47544ef183ce 0x114c27c8eaa9d53 0x170c5064eab889a 0x17a2779cbfd11b6))))))) (q (q (q (q (q (q (w 0x1b41e64ef58a2e 0x39c277bc1a50402 0x398c1e54e718e5e 0x1bcc3a94e638402) (w 0x204640880f49df3 0x10aa731cef71cc5 0x12b43474ef787ee 0x3bf63aa87531df7)) (q (w 0x59277fc04f018d 0x12bc0464f018566 0x221a781c1df03c6 0x1b846aa4edd9dba) (w 0x3c1636c89ba9aab 0x17be226844f0bdd 0x18525cacef31729 0x3bec3aa45ef8bde))) (q (q (w 0x240c34e88f09df7 0x35a784c2971e0f 0x12146814f0b8d36 0x1c8a786c71f0e42) (w 0x1c2c28c844f1a06 0x81c30b4f0f9e1a 0x31f403883ca9e23 0x3c4e3ad836706d6)) (q (w 0x185a0b3c05102cd 0x101c6c54f1584ae 0xd4406a832e9b17 0xcbe1fe842881ab) (w 0x1ada1a8c5f31a19 0x196c3584d0d8cca 0x1bfc20087529e2f 0x1a6c4784f198e56)))) (q (q (q (w 0x196c48148f1920a 0x3c763ad86169e37 0x3c7e0cf87310b49 0x182c790c5b311f9) (w 0x24fe2a7893e9e47 0x1d62792c0730371 0x2d1a793cda5082a 0x135c6764b478e4e)) (q (w 0x261c2a788aa9e53 0x3cb617586b29e57 0x3cbe50885491d31 0x3cc62a4854f116d) (w 0x3cc4461854b1435 0x27ac2ac88b29e63 0x1b3c078834a9e67 0x69c13446cf86ce))) (q (q (w 0x3ccc4fc4f358346 0x2cfc4e14f339e62 0x28542a588bc9e6f 0xe04074834a9e73) (w 0x10247694f3b870a 0x12c40464f3d881a 0x78c0f4875700ca 0x3d0663a86169e7f)) (q (w 0x3d0e18b83111da5 0x3d1635982e50eb1 0x3d1e79d83bb0701 0x135c07a884f0d85) (w 0x3ad62268eb49e93 0x12e277cc7271df1 0x3bac44c4f4b8bfe 0x150c3918f329e9b))))) (q (q (q (q (w 0x2f865f088769e9f 0x2ac443d822f11fd 0x3d461c987189563 0x3d4e18b83111229) (w 0x2b227aac70108b1 0x177c7a04f578b9a 0x3d6e081816e9eb3 0x3d6a381c70308b1)) (q (w 0x158460a4f5d9c12 0x3d7e1208614982b 0x3d8622684530af9 0x338230fc4410c3d) (w 0x14cc6fc4ce1887e 0x3b460778ed09bf3 0x340a65ac0691969 0x17e457f4d038c5e))) (q (q (w 0x386e3958e1a95ff 0x3b0a55bc601156d 0x91c4be4ab19562 0x3d8e1288cac9d87) (w 0x39ba75bc6031d6d 0x10fc2494e6f887a 0x39fe3968e7e8927 0x391a696c5ff1a59)) (q (w 0x17f464c4e478c06 0x2fae2ff8bea9933 0x12ea5a6c6011699 0x4c46544bb8bfe) (w 0x3b7e0948ede9197 0x362a764c5fd1d91 0x17fc6ff4d8b8e56 0x35861048d609bff)))) (q (q (q (w 0x130a49dc75b1275 0x1d6c73844c38c06 0x215e22988569ce3 0x342a2f6c00b0bd9) (w 0x10dc26e4b7d96fa 0x2d9e2ff8b6689bb 0x1fea685c62b1cd1 0x17fc42e47fb886a)) (q (w 0x39a62ff8b5690bb 0x173a71bc43b1c6d 0x2e1478645cf88ae 0x344e1138d129e1b) (w 0x3d72793c2831e4d 0x1461b4f5d850a 0x3d9630184c0986f 0x232a74ac72b1d29))) (q (q (w 0x1cc473848cb850e 0x215e2fa88569ce3 0x30da2e7c7290b9d 0x8b46954c37847e) (w 0x3d9e2fd8e5a9a57 0x2725d1c5ff1745 0x125a04ec7630ef6 0x3b1a2ccc0730b32)) (q (w 0x1c3436b477b9332 0x17dc61d46d79556 0x3fc0c78f028e1b 0x357261dc00d0812) (w 0x4d462c4d5d800a 0xd2c003829a98b3 0x18bc31886b09d8f 0x3da601983849e07)))))) (q (q (q (q (q (w 0xe1a7b5c18f1241 0x9a27b6c135068a 0x234a7b7c00f050e 0x2c440de4f718442) (w 0x193c6ed866e9ee7 0x30062fb8c008cdf 0x4a6edce6f0c29 0x1b8c5d74c5998b2)) (q (w 0x17f46784baf87ca 0x3dde2fd84c09eeb 0x32c27bcc12b03fd 0xab47a34f7b846a) (w 0x3dfe11a897c9efb 0x1c7a08ac0ab0229 0xd9c1c14f8186d6 0xf945e94f838e3e))) (q (q (w 0x3c009883e9f0b 0x3e265188f878012 0x8127c5c4951bc1 0x3d44f54f8d826a) (w 0x3e4650c8f8f93fa 0x27de4fb86e313f5 0x31a27c9c67d17f1 0x26fa634c6af0962)) (q (w 0x29c438c4f958b66 0x3e5e34386b294e3 0x6c27ccc5130a79 0x2bbc39e4f9b81ce) (w 0x12c40474aef9b02 0x39c16583c69f3b 0x4cc1c143c7801a 0x3e8639783c89f3f)))) (q (q (q (w 0x10e27d1c6870ead 0xd0c6fa86d7052a 0x1a1c3838e409f4b 0x3ea617183c89f4f) (w 0x5127d5c5df1839 0x1b8c51a4fad8076 0x3b12518ca31145a 0x4c41f8af10dc6)) (q (w 0x28c65188009001e 0x24007801304dd 0xcd44654faf8c5a 0x3ece00982689f63) (w 0x1b027dac287001e 0x1cc0d847758eea 0x3d2709ce13079a 0x10ec25c4fb78226))) (q (q (w 0x5cc3b44d979b2e 0x1e40e34fb982ea 0x3414390407980c2 0x100c7d84fbb9642) (w 0x3ec27dec3d1079a 0x3e827dfc30f062a 0xe41c14fa18686 0xe0a7e0c3431bea)) (q (w 0xe41498fc39f62 0x3f1e39587529f8b 0x11fc60c47078e0e 0x3f2629e85411686) (w 0x3d27e5c3d30791 0x3bec7e34fcd8a9e 0xdcc3844efb8e56 0xdce77d872b0e0e))))) (q (q (q (q (w 0x3da27e7c12f02d5 0x213c3604035806a 0x158c2bb8144909f 0xd0c19a870a9ed3) (w 0x3f4e2f888fc9fa3 0x3ec27eac1390705 0x3f5e1c18385052a 0x170c2dc8fd311fd)) (q (w 0x16346aa873c9fa7 0x3f6618b86b49aab 0x2b463058ad117a5 0x199c5b9cb730e45) (w 0x3f7632f86b49fb7 0x197c7834fdf862e 0x3b4c4b983170d6a 0x1c8a7f0c3f907ee))) (q (q (w 0x198c5b94fe396d6 0x3f9e19583769fcb 0x3fa639584010795 0x3fae3978cfd192d) (w 0x22e40078013114d 0x210a453c8b90012 0x2894009800f0012 0x4c004826a9fdb)) (q (w 0x3fc634d89d69fdf 0x2ddc7f9c69b1085 0x1a7434d8a369feb 0x236a7fcc0d71fef) (w 0x7c45568ffb82ee 0x267434c899a9ffb 0x1c7c32d8ff89fff 0x400e34d8feca003)))) (q (q (q (w 0xf2802c72b0791 0x400c6a950078cb6 0x335c80086ff2013 0x4022800c4290622) (w 0x4006800840b081e 0x402631786310d5d 0x4004805c317178d 0x4036379871ea003)) (q (w 0x208a7fdc1871ff5 0x544eb900f8d32 0x4012808c00b0022 0x1a74411500587fa) (w 0x48408888b2a027 0x405e34e8a3ca02b 0x20cc49785b51255 0x406e34d8a04a033))) (q (q (w 0x3c0098009125d 0x8941108876a03b 0x5f40c388c6a03f 0x408e0bc88d0a043) (w 0x22b447a81131321 0x22ac0898974a04b 0x1d1c3584975a02a 0x84410a8890a02b)) (q (w 0x40a60078016a04f 0x10a280eca112039 0x1d1c3575015a02a 0x10aa3a3c2430856) (w 0x4c762502b8816 0x8442a78cbea05b 0x241445e89f3012e 0x19343a38cc508ce)))))))))) (q (q (q (q (w 0x290c5128899148a 0x400434d8ff713ae 0x35c18d87270c3e 0x1ca406b901b202a) (w 0x393c4f947479726 0x156464984d71fee 0x5f4215823b117a 0x239420582250b6a)) (q (w 0x3fb45218899148a 0x1c9c30f90010d36 0x35c188831b062e 0x2dbc7bd90150e8e) (w 0x1ca480d872b01ae 0x3dcc3ce502f81ae 0x116c4f981f10a92 0x393c0c380970432))) (q (q (w 0x3fdc44c89050c9a 0x290a7b9c31b0d36 0x1a6c52250318d36 0x187c8188f732067) (w 0x35c817901b16de 0x1ca439390150e8e 0x16923a3d0010e56 0x17e42758c531f92)) (q (w 0x12042428afe98a7 0x4400a81b89ee7 0x40be0908378a02b 0x7fa81ac23f0859) (w 0xc1c21150378066 0x295450b90398fba 0x40f60858fc8a077 0x40fe1c782130841)))) (q (q (w 0x285a820cfc50709 0xde2821ca150d26 0x1f3c56f83b305ee 0x179a822c79b0f3a) (w 0x411e0f181df0112 0x298a824c69d1425 0x27aa825c305012e 0x135c74b504d8bfe)) (q (w 0x1bb43de88549d2f 0x37f23dec3550662 0x1cf4305904f8dc2 0x18cc317871ca0a3) (w 0x302c18489b8a0a7 0x304159831e8613 0x31f818a 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(24,557134074335985921978352648332),(26,12282093703),(30,1044962122311057576),(33,693282995252667918627511648273),(38,65289410570967669760229511),(60,703177750375228977241928114187),(61,1541626551262151097847801211600902),(78,163421989087055435124835434502),(105,156547503123621811077211596800598703620128),(106,1378133375638200343),(107,46),(111,65289816489413132611166344),(122,12618090910408166268950),(123,703177750965524787600633831443),(128,76473782579687914745856205),(138,122059280867463),(167,136904701657289),(179,65289410570967669760229521),(189,136905372827849),(215,878304192523108507),(217,981886983952629915),(218,64080595611984007657504902),(222,12618090910408166268998),(238,8301904128513366237320),(253,5866758253904959512715),(303,80273610948643),(307,194620672491619),(308,873790146729820294),(309,873792345753075846),(310,873796743799586950),(311,124804368777350),(313,14905419600110310195234),(314,873791246241448070),(315,873793445264703622),(316,873797843311214726),(323,107214464712872),(328,10847144907794660253702),(332,100066833784966),(333,126455112851590),(351,139104932790453),(354,10588976081698453446681),(356,12483657899),(357,11544125578),(388,1080969473349263407),(399,72542633501309161520087180),(404,16616688732438838669006218255830958086),(407,139101174456496),(408,11289920813158069854226),(409,11289920815357093109778),(419,73450582456316567458594962),(420,1089971177462849682),(421,1089973376486105234),(422,1089973376620322962),(424,1013428126947156118),(429,14020088496554242416693),(431,517249969341432039186687935647780430217282),(441,626472622208523625060424384684),(459,11806208973589042167833),(483,6936818042713188524179),(536,80273610948675),(540,1884387),(545,12953550881),(546,14794739153262386675778),(558,1468229558448218118),(562,69823878766432928203858114),(566,8523395679932774531207),(567,8486502190684971794626),(582,2072795),(583,1486246156249423882),(585,1026942225236975816),(587,119860459298954),(605,118211057164423),(609,108862389870731),(622,282280555275775397087943393298),(623,12470512453668838203410),(626,999917329071677587),(631,1117015867454570701),(633,1089990970954121427),(634,981902380739747986),(635,1089988771796639890),(636,1089990970819895442),(637,1089990970954113170),(657,127008761110663),(660,27506309415048039130251290),(669,76473745596118427655225504),(678,16926990841650492131713038),(694,626472924218563573681246240962),(704,8966117539901095518355),(716,121509726740635),(717,127558852468871),(718,9335178534809304006837),(719,999907981142663335),(731,100617260621971),(738,2515266406971510306941989988876316),(743,9335052420825128337562),(746,8412710713539151020189),(749,8412728729037172129949),(757,1135030266232520860),(758,68916963040788673358667911),(759,76170628670473784838586524),(782,1621353595046060072),(783,1982691),(784,136355079839911),(786,136355885244595),(805,138554640236747),(812,13282160193960348811304),(821,1080992019110232232),(822,1117020816129196200),(823,9150666051479267508390),(826,851282596369686674),(827,8486502190685038903435),(828,309519768837001462063827255318),(833,13429734148749316948012),(837,9335178522163913654445),(838,138554573168812),(839,131957301805228),(840,69521425964112284789309634),(847,1121530463137759433),(871,134704335896755),(875,76171551124784806201032882),(882,1540340479873966102),(886,13724918087124272185396),(887,511805285337479959051515661745160391819330),(888,13724936103172250435636),(897,76473598022154291630325941),(898,1135043461982863572),(899,626473226892803394847127330996),(900,1117027414004367540),(901,1135041812513849524),(902,8301904115868982468750),(906,36574286156377732283760672),(914,1121520015226888345),(931,1139548710609158337),(943,14351864145614343323654),(944,122060488687755),(945,14647012050793696149510),(946,14315123789751604543522),(947,14942159955973048975366),(948,15089733908562725388294),(949,15089887040847405711394),(950,1085473625619144864),(951,3481903),(952,3514655),(953,3547451),(954,1715935237420761138),(956,73148498426729117535846543),(957,837768498281513018),(958,3481873),(961,3350805),(963,3449113),(964,3514649),(965,3547417),(967,3350811),(968,940939013525403965817992208413),(969,3416349),(970,3514653),(971,3547421),(972,1139540462862344379),(976,136905573982361),(977,3547423),(978,14499591230488700059682),(979,14647165183078376472610),(980,14499591248083033849922),(981,3187043),(982,8191075032088930623635),(984,3383599),(985,1126021967399051459),(986,3547439),(987,3186995),(989,11326598117525976858630),(990,36272091640008663909163026),(991,240188176162094098593387642902),(993,26296202859679909463449614),(995,3547447),(998,3383611),(999,3416379),(1000,3039547),(1002,1711498158918041660),(1005,80273610948709),(1010,3547457),(1011,3187015),(1012,2028448957264014187361744988487686),(1013,127008492830921),(1014,14647165200672710262850),(1015,3285357),(1016,14942313105852063088706),(1017,15052993570294320398402),(1018,3318091),(1021,32040223946946570214768650),(1022,3318097),(1023,32039338462675541940060166),(1026,711649014735487006),(1027,931039717331005828323848421448),(1030,3383639),(1032,284755528881373903497283764246),(1033,3514711),(1035,3383643),(1036,2842911),(1038,3514715),(1040,68915893012521213693763723),(1041,1035908187906162790),(1045,3514721),(1046,1089951383434608754),(1048,1080944184179867760),(1049,702641815480746012),(1054,14610325769466728251436),(1055,1116972981198831736),(1057,80273610948714),(1058,1288114707726852118),(1059,3579060201952221806617),(1060,1080981567977562198),(1061,3416435),(1062,3449203),(1063,1544798451580682290),(1067,123708817064096),(1069,132504104575136),(1070,14631493833),(1071,76171477306276167280058568),(1074,11585118278274758623261),(1075,72846340947973834312057026),(1077,1715919842378825750),(1078,2332704912893443004169322554933273),(1082,3383667),(1087,16980533470),(1107,810742502202212376),(1108,702645111263445025),(1125,1026919683100868776),(1126,9150593986187641815192),(1143,9335178535360402260172),(1144,1294366),(1159,10551929440923711381518),(1160,11584965138294637936671),(1162,819754099772031030),(1164,837749804301860922),(1166,864771402066083904),(1167,11806208973589243494429),(1168,8191178615430451511443),(1169,1126002723126460554),(1171,963869287847886934),(1173,981864992377716826),(1175,1008886590141939808),(1176,4888330613217268276931212305760282),(1177,3383607),(1179,76169447916702588174860444),(1181,1135045111116079305),(1183,4464634531228745654297),(1185,8523413697628678111376),(1187,1896081970556502072),(1189,1135006073687965820),(1191,1121528813870399686),(1193,1089988771796639923),(1194,139103322202328),(1198,999918978607972553),(1200,122060422193353),(1201,1121531013564825817),(1202,76473782584190963208102093),(1209,16107421726),(1210,963870386016215063),(1214,106115020095645),(1249,963850593868234838),(1254,86441553801710807428620317),(1255,1089990971155439762),(1257,1126033512673812693),(1275,9298249001915302977622),(1304,76171477310752275358351477),(1308,1966310),(1322,3383583),(1323,2629919),(1324,1292568831210160160),(1325,19647258394216945615585302),(1326,9150666047626010296409),(1327,10551947470165694996502),(1328,5801383230797183359292692140400662),(1329,19647110820264355939139598),(1330,1126002723125698587),(1331,3449209),(1332,3088705),(1333,122059079475335),(1334,8412692696941886718105),(1335,11437445235497895346198),(1336,36573843403009611417452576),(1337,2892063),(1338,1589788262728384526),(1339,1400686011545747512),(1340,999886538786652299),(1341,1080950781651984414),(1342,2028448957264014187371642338213922),(1343,8486150848330982481935),(1344,284754017687187864519253942298),(1345,15503909066),(1346,74962256293719262832951494),(1347,122059415404683),(1348,584376615431939790232647909516),(1349,8412670172346411663499),(1350,122059347943563),(1351,122059079426183),(1352,1116971880479072353),(1353,1080983763846643729),(1354,1933488),(1355,11806425149669892284448),(1356,8855419025868775497821),(1357,2482463),(1358,86441553801713007995387935),(1359,708131022280062442320593084447),(1360,14899331143),(1361,122059079540881),(1362,14898749455),(1363,100617260572819),(1364,12282380311),(1365,1126033512673747122),(1366,10551947470165694996494),(1367,86441775180659589822799886),(1368,1008911880251637793),(1369,896295497529737232),(1370,282280554205729115229634494482),(1371,968374535870169230),(1372,127008090284179),(1373,27808651491856696255627278),(1374,564568668182818484754423423121),(1375,10551974489564368805902),(1376,1139548161054187691),(1377,19647258443765338347929626),(1378,1013416029701980302),(1379,914317595439652998),(1380,123709823869088),(1381,9335178538109382574258),(1382,19647258394216945615552526),(1383,1013431975439237273),(1384,309521584070576447957808676896),(1385,1121520017172856985),(1386,1139513522008596634),(1387,8191322730618527359118),(1388,999887088878043281),(1389,2892097),(1390,132504104542368),(1391,3449143),(1392,1896046233139855382),(1393,309517654212968340240143351840),(1394,309521584070549411513952895005),(1395,707150362641645626),(1396,29319845736440270149992480),(1397,1562782060006162458),(1398,2580767),(1399,309520072064724675183499272221),(1400,1134987379708313724),(1401,9298010295745849467036),(1402,9298028310144358809756),(1403,76472970819354881825177753),(1404,9335079445720152146073),(1405,9335079445721964413122),(1406,139102919434394),(1407,1094495120471548102),(1408,139103322202272),(1409,36574286084320138514333728),(1410,2629943),(1411,1414228693312036890),(1412,2810167),(1413,1292563883072208918),(1414,139105000005852),(1415,1139534415682822304),(1416,3449175),(1417,2810143),(1418,26599578080272879938953242),(1419,3088727),(1420,1292563883072307222),(1421,7896026205551691227270),(1422,9335079443522806939842),(1423,9150593984536427307062),(1424,3416445),(1425,1121529912374952103),(1426,9150593972441799458873),(1427,11548112178695171801122),(1428,999887088878043275),(1429,999901932352168075),(1430,14315123807345938333762),(1431,16779059359),(1432,9334975834338937225364),(1433,8191196629828960985235),(1434,139104933011672),(1435,16980361403),(1436,1126006022265520301),(1437,1126003273486450827),(1438,29319845722916825407553568),(1439,67103315912804819283296390),(1440,12064621030353373036610),(1441,122060220686486),(1442,87421510402190),(1443,1139547611231699122),(1444,16980361435),(1445,2048225),(1446,986406526632845459),(1447,3416411),(1448,2842967),(1449,34760011924706101771681818),(1450,9298280537558256320614),(1451,127008492937358),(1452,12765664863547799822362),(1453,9187528005075795230806),(1454,139104395829424),(1455,1085473625686253728),(1456,1139543209829310624),(1457,999907979531780230),(1458,1035945575462789254),(1459,127008224501964),(1460,26599578080260235488075790),(1461,1135041812513890484),(1462,1134992872366907451),(1463,12482723887),(1464,1523770),(1465,1135044011537268916),(1466,1134992875118403645),(1467,80273610948654),(1468,116560246309013),(1469,8265123215508995563547),(1470,76171551124784806201295058),(1471,118211594076295),(1472,132502963691687),(1473,1130538209128112274),(1474,2040037),(1475,102816619372691),(1476,132505715417264),(1477,240),(1478,113),(1479,1044962120431968425),(1480,15033172015),(1481,1835104),(1482,1135030266030686301),(1483,127008492339335),(1484,16174096433),(1485,11585037196439035699226),(1486,94905289007684416478355482),(1487,11806208971939372072977),(1488,14020610960294868123708),(1489,14429569159),(1490,8191070527389791625366),(1491,1080983767000817754),(1492,1818819),(1493,1715907196183052320),(1494,37783211921949166198521888),(1495,309521584070576445756839010321),(1496,138554371571884),(1497,122055925284999),(1498,8191075032088930558091),(1499,2028404384168011861222355525255174),(1500,13872496542212319518776),(1501,13872496542762679066649),(1502,9298275992726473170974),(1503,1126002723126460477),(1504,16175136877),(1505,977373487780929670),(1506,1116998267818156087),(1507,136905372336297),(1508,122056999026823),(1509,13651153631026661179442),(1510,571996609764109550677930729494),(1511,1116976274834137143),(1512,7379494858986439647366),(1513,14020088512500852293692),(1514,3121467),(1515,999887088878010503),(1516,14020088509751603503133),(1517,74961665682618988334882871),(1518,11806461178466844147744),(1519,6957492967278382196123699555794976),(1520,1080947483117101080),(1521,1080950778497318929),(1522,1116999922856960055),(1523,963849492678582358),(1524,127008022683795),(1525,14430060745),(1526,1117027414004408500),(1527,19647258430258388293386262),(1528,1139548157295632477),(1529,8191345281055680061587),(1530,11585073225236054728730),(1531,58336906516558436010918024),(1532,132506990731465),(1533,16175136817),(1534,1134992874514653275),(1535,1126021967331745946),(1536,1013416029702013078),(1537,999887088878010513),(1538,9335178535359059861691),(1539,1044931881177317406),(1540,131951059542065),(1542,309519165923789295375412863002),(1543,133602944999571),(1544,9150449786876590481433),(1545,1094495120404332698),(1546,68917073748282960992985282),(1547,7084252354570109820987),(1548,8412710712439907877058),(1549,9150670557827942875336),(1550,8412728726839155589314),(1551,1035947225669755014),(1552,1013431976714297501),(1553,9187505493132019597506),(1554,74962256293719262833090758),(1555,8412728729038447247554),(1556,14899962043),(1557,5903647236803349586055),(1558,13872496542762007986201),(1559,113643639274792352479641625),(1560,136903694622889),(1561,1013397337668722827),(1562,999899733328912531),(1563,60453412140099823989784715),(1564,74961702850856956909060248),(1565,477899565403894972799394144400),(1566,9224466514380846350490),(1567,9224241334398806737050),(1568,12953428128),(1569,309521584070535900715876286496),(1570,100616656593031),(1571,1013412731167121555),(1572,999917328870744214),(1573,999887088877944971),(1574,819734300642762767),(1575,1292586425544015904),(1576,29319845722898681519357974),(1577,75566829870475272254603414),(1578,10551929440923711389721),(1579,1094498968359362743),(1580,8412539550912639918227),(1581,27808651491856696322809878),(1582,9298280541963484430557),(1583,309504657042854804172140847118),(1584,1013431976714576017),(1585,1292566082363932698),(1586,122060422086854),(1587,11806479192865420607517),(1588,138554640236685),(1589,1085497268139204777),(1590,15101149382),(1591,136905372786864),(1592,106115489833113),(1593,2028466291749516060052333485178886),(1594,8412728726838417309849),(1595,13873036977466138624049),(1596,931027632500050764523907579929),(1597,1135039612819636445),(1598,1126034609567867050),(1599,10551803340134145040406),(1600,10552235715936553009183),(1601,16309272763),(1602,5756068777307792465944),(1603,1139544862452711644),(1604,8596975459854200217740),(1605,127008023134358),(1606,12765709902292852490266),(1607,999907980135874704),(1608,14899437707),(1609,29319845736440270149648410),(1610,1666466560019677234),(1611,9224471048769685119159),(1612,986376289995956366),(1613,136905574113449),(1614,1396214294534086678),(1615,16926990841650492131721238),(1616,1544752266454679566),(1617,26599578134303431016497166),(1618,69521462785535140917526662),(1619,58337349238422802915295372),(1620,1085494518957400233),(1621,12987052816778924392473),(1622,106114214789265),(1623,126455716831366),(1624,139101174235293),(1625,1715924790516842528),(1626,111611974123661),(1627,15101264032),(1628,106115422724249),(1629,139101174210713),(1630,122059347976331),(1631,284753715345052483775252078606),(1632,122059347861643),(1633,1288108110657085462),(1634,9335079445720152416409),(1635,1013431976445812881),(1636,1013431976445862041),(1637,309514329667067985549920043037),(1638,68008017916567488914604166),(1639,14899822727),(1640,1012661248707141040212998701062),(1641,123708011675801),(1642,123709958094937),(1643,132504104698025),(1644,1950088878576943126),(1645,12765561280206010277917),(1646,1585386372356341792),(1647,215421213946507966181938552846),(1648,116009685147786),(1649,126456119574696),(1650,10551929453568162258970),(1651,999917878961684615),(1652,2515308503280075497729613917339700),(1653,132504104468625),(1654,27808651550416138681237526),(1655,57128644878783260614418486),(1656,16309272795),(1657,29319845722928921511723030),(1658,14161469587),(1659,136904701575337),(1660,1121523315976364201),(1661,309514329630174497402702397472),(1662,9224475521579966939290),(1663,1121530463808970968),(1664,1139547611231781084),(1665,1080992019110232231),(1666,1711502556964552764),(1667,9224493566766748197045),(1668,15100108871),(1669,297140974714950986839901093940),(1670,1121528814205739184),(1671,2048219),(1672,37782510927659966457446429),(1673,4612122915974116933661),(1674,16175169641),(1675,41543283761114278759935602358188392587),(1676,9150404751430072582169),(1677,11437373169657520209951),(1678,873792346357121158),(1679,616566985867709920896671514656),(1680,14020088505352482938909),(1681,1558330689396105298),(1682,123709958037664),(1683,9224241334399142174874),(1684,15101296856),(1685,4464548965583463874585),(1686,127008090284242),(1687,136905372827879),(1688,12282380423),(1689,2048159),(1690,8412728724089369837728),(1691,8296213655892576140887563882840074),(1692,1012672734756945604285477224482),(1693,4612172457219889520669),(1694,100617260769449),(1695,9187573055923462799573),(1696,123615100291544634567647238),(1697,981902380739747991),(1698,75566866831521262576779476),(1699,4503239689706928515274841466798220),(1700,1013431975707648145),(1701,8265136760399987286172),(1702,36573843362462369216593952),(1703,72846488039968136470396960),(1704,11806479223652350337056),(1705,98967590600750),(1706,63145348132549835894733138061850804250),(1707,127000640020519),(1708,164713282278481511039913544070692832624646),(1709,16980484301),(1710,981886983818403975),(1711,114859759342597481028821024),(1712,10551947485558790660121),(1713,117269494144196338226946082),(1714,37781330205425513064038426),(1715,299616249518986732073845473305),(1716,1292583676697788442),(1717,122407096840658888262115334),(1718,114852565067372739238002739),(1719,16711876725),(1720,29319808829428677921341469),(1721,1121528813870399654),(1722,9335178535359059812509),(1723,12618009843415447429145),(1724,12281339927),(1725,36573216146123571549315086),(1726,15101296800),(1727,12617969311018800898073),(1728,12765709898993713274909),(1729,2271899778577775247328590166507564),(1730,13651113095330674655303),(1731,122105197422654854925770786),(1732,75566055066686831132631199),(1733,1139531114798727325),(1734,8191075032088662122631),(1735,7626953570371634206016490371997718),(1736,86749319432977109074837529),(1737,122056529404039),(1738,1080970024716599440),(1739,1035949974650273994),(1740,3039579),(1741,13873037040690272305240),(1742,1490998),(1743,16107618358),(1744,122607761047606),(1745,972895731106177177),(1746,9335079443521531822237),(1747,9335178533710866383021),(1748,73148203422957272563351750),(1749,93696068076206599713513494),(1750,63140865388219903370051416335550316610),(1751,1085494518957547718),(1752,1085494518957662409),(1753,10551929453568162258958),(1754,1558361475721682970),(1755,1085473625686147217),(1756,127008291610829),(1757,115158375190626696721793111),(1758,132506990485703),(1759,1000293334364091801536485982242),(1760,132506721984657),(1761,127005875314838),(1762,1126033512673779925),(1763,846853145309220565352855535686),(1764,114859759342610675168288800),(1765,132504104444049),(1766,7564079388915934544008),(1767,37783211944482009621430304),(1768,1445708812874612768),(1769,29319845722916825407619104),(1770,16779010263),(1771,65289816484907333759189128),(1772,2068969201561778894192116961984518),(1773,68917073752785460169080992),(1774,9335178504020159578250),(1775,13872514559911175979096),(1776,14698496142),(1777,619043167846122103570580537549),(1778,1013431976714576029),(1779,981904030141407378),(1780,9335178535359059763379),(1781,6369280803736230665563365718851643),(1782,123709823836320),(1783,73148535482366097423524041),(1784,138554640228553),(1785,12214255663),(1786,133603213631654),(1787,2048215),(1788,119861331779735),(1789,127005875232903),(1790,16712106073),(1791,14497276039),(1792,75264524651118265860980930),(1793,9187505488733838868674),(1794,8117414157133615882380),(1795,8523395679932774801543),(1796,9187505488733100589209),(1797,1135041812513849523),(1798,106114684543121),(1799,136905372786904),(1800,11806479192865622130720),(1801,619035913590084008211354206364),(1802,11806479192865622065184),(1803,139104932921525),(1804,9335178535359059812533),(1805,1139547609687875765),(1806,619043166591594867427380715690),(1807,75566792796825545340256426),(1808,9224214310602556022938),(1809,132506990387373),(1810,7969754636150751019153),(1811,1855536378965327904),(1812,94905289007702009469853725),(1813,381162111102365693441758055586132855504904),(1814,10551947455322220896270),(1815,136905506881717),(1816,977399330800853170),(1817,1085497268139040913),(1818,616566985867709920896671506464),(1819,76473081513328474905436314),(1820,9335178535360200933549),(1821,9224439512026951860429),(1822,9224466514930870706330),(1823,9224493566766748229813),(1824,9335178535360469106861),(1825,106115422879917),(1826,1094501165839081640),(1827,87421711761553),(1828,5829873742162616893457),(1829,626466576841461225469494444186),(1830,1103514961828012178),(1831,127558852821207),(1832,999910181239398539),(1833,80274080784430),(1834,1121528814004134022),(1835,76473745672681269380055234),(1836,132506990256273),(1837,122060489146507),(1838,67103352950434546278785162),(1839,1126034609567867034),(1840,5071166968674295311745459713974426),(1841,5071152104930199384171199717392535),(1842,103375185313602399407587400),(1843,106115489833105),(1844,15503909006),(1845,14899789839),(1846,122060489203910),(1847,1026942225639629000),(1848,9261233907786281304210),(1849,1121528813870309581),(1850,67707778714526292569571424),(1851,873796744135131270),(1852,977387234629197975),(1853,75566829861463123251609746),(1854,76171514199763214113800386),(1855,1094498968963571890),(1856,1040455772025569414),(1857,8043465016613079097377),(1858,11806208973588706598929),(1859,968376734960574611),(1860,48060409819999336426815512),(1861,127008761372838),(1862,8191340745017036750987),(1863,1040455773166420102),(1864,73148498426729117535846534),(1865,8744765618765524795548),(1866,42041784876348427154792627861454028955),(1867,111829918476942290041921591),(1868,1876088),(1869,1878064824006098994),(1870,11437499272096421175334),(1871,15369691238),(1872,132504104689837),(1873,127558852731046),(1874,129757943210096),(1875,127008760782983),(1876,986391685037899935),(1877,41210976767120716790848391944898527378),(1878,96718677547955175890878481),(1879,963870386017198219),(1880,873798944165191818),(1881,1089992620221554834),(1882,1135039612148326542),(1883,15503450247),(1884,170157800514327138535910310766060564185122),(1885,15101296729),(1886,76473081513331774044299458),(1887,1049465171377447046),(1888,12617969311018801094687),(1889,106115020071065),(1890,8929034874177625145458),(1891,73148498426727470214742183),(1892,986376289995923603),(1893,284755528881373903497283764250),(1894,87971601760391),(1895,54408008332827574003646598),(1896,133055739748507),(1897,810742502202261534),(1898,864790096045736000),(1899,36574286124867380446691360),(1900,7084391984856363483200),(1901,8523143442064859005063),(1902,1080969473349656640),(1903,999886538719502471),(1904,995415378779332754),(1905,8264857502583775559738),(1906,1013397337601654926),(1907,837748703112208442),(1908,8191322730618527391891),(1909,131948509667345),(1910,309521584070576447957808644128),(1911,67103315912809767085621382),(1912,37222846487516248348453008865515143308),(1913,1135026963334570077),(1914,8265136760400859725980),(1915,106115422920864),(1916,1139547611231781052),(1917,9335151511560124850348),(1918,9335178535360401997996),(1919,6494015110253986848910),(1920,6530908598401405993108),(1921,16175112368),(1922,75566866682883780490707008),(1923,15436333086),(1924,824250551634026526),(1925,107),(1926,1121530463741853863),(1927,623997044361407791260415459495),(1928,123709958062113),(1929,1103504516803109003),(1930,1013431976446140561),(1931,1121528814205984944),(1932,1139547610761617589),(1933,9187564044321261666334),(1934,138003810549920),(1935,8191345281055680061597),(1936,8043492053604476100638),(1937,871575679943810841396864352286),(1938,8043694749126906568850),(1939,76473561164692741804105885),(1940,34760011924705551143452694),(1941,9150404799260976144438),(1942,132503836164269),(1943,125909114495063),(1944,1117015863091470423),(1945,1117015867252736089),(1946,8080547694432385982598),(1947,67102135172563114608607318),(1948,1008889886528970839),(1949,1089973376687440038),(1950,7121294485151041167390),(1951,5132068666241372136679530912972944),(1952,68917073752778312739192985),(1953,8892199937224012447774),(1954,9335151512113102160045),(1955,9261355500028149792934),(1956,34760233285634986286137366),(1957,14430060742),(1958,131951059877985),(1959,1044958273214808153),(1960,13872496536165005320233),(1961,8892199938323725557814),(1962,75264672202539662455619765),(1963,123709756276893),(1964,564568668182836499153134264473),(1965,7969808679346547925128),(1966,616555801939071663091001532552),(1967,1013431976714297489),(1968,1008925627905581208),(1969,106114214731921),(1970,13288857742),(1971,14698463371),(1972,75263934283211826116313222),(1973,8191178615430451536019),(1974,1094475325906346131),(1975,68915413320611904489668742),(1976,7084252339176946802713),(1977,1094502817254269129),(1978,16309248159),(1979,14698463374),(1980,8191178615430451511449),(1981,139101174227101),(1982,75869024256230603103805609),(1983,106115020087453),(1984,136904768463029),(1985,1121523862846480534),(1986,114852565094406981989916701),(1987,9150611980242568675448),(1988,1116991675178483832),(1989,14698004619),(1990,8191178614880360095886),(1991,846818694760842776950768074774),(1992,846824135148410040490903928854),(1993,132506654941293),(1994,9298023757610624966720),(1995,139104395591853),(1996,9039904513996642492566),(1997,8043492070650799120522),(1998,1067447680156934282),(1999,118209782366361),(2000,1094478076094898346),(2001,9335178533709792379053),(2002,623997346814237110958585970857),(2003,626473226892803397595906343085),(2004,9224439493333106442413),(2005,68917073748281861346967709),(2006,7896102766745155199122),(2007,124806650757288),(2008,8412557571359201657000),(2009,564559297457987292910505246854),(2010,8412526040113757872262),(2011,103367400738063698075312153),(2012,123615100178952994481725446),(2013,15385706072536626462780),(2014,619038935314314707081465405594),(2015,68915893003520062491336849),(2016,133603213631623),(2017,8412557571358731862166),(2018,8412557571358731853959),(2019,1139544861982556347),(2020,68916963067816319242567830),(2021,1126002723126591549),(2022,103367622207080622914215958),(2023,7969817682696907849863),(2024,9298262511619103187123),(2025,8227959494341302665245),(2026,118209782366355),(2027,8523422685585472848022),(2028,132506721984681),(2029,9298280542513910939817),(2030,132506654736553),(2031,132506654875817),(2032,869298644481982494),(2033,9298280544163245916340),(2034,9298280542513239851177),(2035,11437499272096421175318),(2036,1139513522210095258),(2037,73450582312183786861117594),(2038,98967590600810),(2039,68915929865476964667949194),(2040,1597487),(2041,80273610948655),(2042,9799024774),(2043,1884207),(2044,230),(2045,981870484633411611),(2046,86446239585456102966550542),(2047,15436562490),(2048,139104932995265),(2049,98967590600751),(2050,1139516821147631786),(2051,9187564043226314096808),(2052,1974501),(2053,136905372475561),(2054,139104933011688),(2055,1035908187906162795),(2056,1884355),(2057,1035908187906162735),(2058,981891933634019483),(2059,136354877866031),(2060,67707889381477186628796509),(2061,14630469679),(2062,1008905284121591904),(2063,684626314707345437),(2064,711654509138894875),(2065,6862891406993494630427),(2066,7896044219949998620695),(2067,1008885483583037465),(2068,564555065922452710034360025104),(2069,139101174407328),(2070,8929251051358054056050),(2071,11437373169657520111647),(2072,16241279023),(2073,16643981359),(2074,869298093987979409),(2075,8191075032088930541703),(2076,15200626059232718217248),(2077,710650126363558881866841186336),(2078,68916963067816319242567703),(2079,11806208974138932191257),(2080,8412557571358731714695),(2081,16107962464),(2082,710595718614070529746301829142),(2083,41875225666782005104206695762565955729),(2084,126458870366255),(2085,19647110815760756311769105),(2086,123160268374102),(2087,16711065689),(2088,940940824516056648283975024672),(2089,16711983320)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577496,get4 s2577496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x110421f844b16f9 0xfb42dc8aee96fb 0x302e1a186d895df 0x45282ac23d159d) (w 0x2bac2c750578bee 0xbb417480c495d7 0x416e04b81f0a0b3 0x90c100505d830e)) (q (w 0x25c47d505f8bee 0x418e2dd87f0a0c3 0x7fa69cc3e71a71 0x16ec3f94e639cc6) (w 0x16fc83150658b7e 0x419e2508738a0c7 0x41a614b812f0709 0x1eb24e1c1971385))) (q (q (w 0x125466047ad831e 0x41ae0528b969983 0x360a836c12f02d1 0x6445da506f8996) (w 0x41c624a8ce0976b 0xfec0c982351cc5 0x11dc16a8d82a0e7 0x182c39f84ff0936)) (q (w 0x207441588690b1a 0xecc57587d30f9a 0xf6c2d981871aca 0x60c3af50758436) (w 0x41e632d871ea0ef 0x20f283dc5770e41 0x5dc46c483d8f4e 0x41fe3548422a0fb)))) (q (q (q (w 0x17d455ecabd196d 0x2b4e1038ad2a103 0x13d2664c6031991 0x1ad2555c6df1556) (w 0x2d3c6aa50838c8e 0x10344934d559642 0x114c2e48de2a10b 0x10248424de38be2)) (q (w 0x421e2e68614a10b 0x7d61d98aed03e9 0x1fa2844c38f06ed 0x1434066802108ee) (w 0x182c39e84a300b6 0x71c0e281f103de 0x1e543b8882b10d2 0x170c1d887d30f9a))) (q (q (w 0x2f0a02dc3e502ee 0xda40b48165005e 0x33666a8b02805f 0x1c8a281c5030de1) (w 0x1bc634286671c12 0x16923cac2530c31 0x4a47664bc38be2 0x1c9c3798754a117)) (q (w 0x1f743e68bf4a11b 0x195c53b8e9ca11f 0x8ec2174a778512 0x424e34d89f2a123) (w 0x12b422c495792ae 0x1ada84ac6b31712 0x322625684af1912 0xdd284bc1870761))))) (q (q (q (q (w 0x11621bac3930516 0x5fc83b50999be2 0xa341458328a0ef 0x1cf2145c2bd0582) (w 0x1a5c4fa43298b66 0x42766118616a137 0x427284fcac90b92 0x428630a909d8bbe)) (q (w 0x428e0b8810b1801 0x42963b287ab04cd 0x99c35f85030d85 0x1d943b587ab10aa) (w 0x1d9a281c38d0712 0x1d523d5c09b0132 0x25d447d50a78df2 0x425628b9094a153))) (q (q (w 0x42ae2d981871aa9 0x3802583c187160e 0x380635986b50d12 0x360c856c2c3075d) (w 0x141c685827106aa 0x2c8439f873d0942 0x1f743ef84770f9a 0x16cc1ed842319f6)) (q (w 0x2e865908ba08a0f 0x42be18c8313124d 0xecc1d780d91569 0x2ad604380c4875f) (w 0x3c3a858c0971119 0xec2787cf0d06ce 0x29543e68a5f1af2 0x35e60c384230fba)))) (q (q (q (w 0xe0c2c985111a85 0x350e19c86fb0db2 0x36925fdcbfb0849 0x2cd4806908d090a) (w 0x42d63438d2ea167 0x42de33085790e45 0x185285cc3630701 0x57406050bb84a6)) (q (w 0x42fe0818416a17b 0x304172816103d1 0x17dc82a50c1863e 0x9f4017837ea0ab) (w 0x313c82e402f86c6 0xb6c03d437f8b66 0x43408784a500ba 0x31fc0e383b30e7e))) (q (q (w 0x1e8c3cb87731642 0x5dc1f2882f104e 0x1ee32d8ce280bb 0x43e47486e311d9) (w 0x233a16dc3910841 0x180c12d50c38722 0x1eee3dd8332a18b 0x3d402f8181012a)) (q (w 0x33946d9838b06f6 0x26b44b7902f0242 0x1e8c48d89a711ee 0x2094406882f0f8e) (w 0x294c2d98a0aa18f 0x301e32b8c06a193 0x16cc865c5fb1415 0x36cc52a88250c16)))))) (q (q (q (q (q (w 0x433652989871216 0x433e6d985b3189d 0x29544158db31e45 0x2f72791c7dd0fc6) (w 0x433c4d650d1860a 0x433e79190d111ee 0x17ec47980971be6 0x16cc6e890d0a1a7)) (q (w 0x433c04b88fd11ee 0x433e8698dd18bf6 0xc141c8809719bd 0x26fc4c4890d19bf) (w 0x25c86650cfa19e 0x3ae2866d0cf1216 0x2b342638389071a 0x25c75cc12114c6))) (q (q (w 0x26f4529890b060a 0x2c7c4f08a2f128a 0x43342a485470a8a 0x8c4103852501ae) (w 0x135c36050cfa18a 0x1e3c06d818ca1a7 0x1fcc0498ce51d82 0x16cc26589c511fa)) (q (w 0x182c31385090b7e 0x299c41587190e2e 0x1f8c7918a55101a 0xe4421287dd0fc2) (w 0xa4432b8f509e47 0x1d9c4da87af0ca6 0x2540c0845b0c86 0x36cc672852f0126)))) (q (q (q (w 0x1e8c4068a670512 0x20bc4128829218e 0x26b409085b30c16 0x3c8c48d89a711ee) (w 0xe346b582728523 0xa2417e47af99ca 0x42c1e683850576 0x7c40f983d302e2)) (q (w 0x1f943da87a30846 0x1a7422e42bb8eb6 0x1cdc6e38acd004e 0x20243fb87130dc6) (w 0x1ad422287a90cae 0x281c26589ff138a 0x13342df85bb0b66 0x205441788630c16))) (q (q (w 0x9e06b83050576 0x210a3dac69b1209 0x35a404c8230d32 0x23c40138f23812e) (w 0xd0c4dd40278bf6 0x1a6c34e838301a6 0x246c0f980d70216 0x182c41787a3134e)) (q (w 0x25427a8c9ad0b66 0x17ec47b8f51012e 0xc1415d4027804e 0x25a286ac0d71ea3) (w 0x182c41790d5012e 0x17ec4858a0b0b66 0x1b0a013c027137a 0x6f406a8e650c7e))))) (q (q (q (q (w 0x1f9c3db84d701ea 0x1c642d78b2d0dde 0x1ad42fd8657141a 0x133452684cb093e) (w 0x20bc42888630c16 0x25c18282bb102a 0x26fc529890d01ae 0xe9c01389e51466)) (q (w 0x35614b8ff6804f 0x25a606b812f070a 0x35446dfc39d1b7d 0x29543ee84250846) (w 0x25a449580591a6e 0x24a4505906520c6 0xbfc5c389ff138a 0xb747de50d58b66))) (q (q (w 0x435286bc75b063a 0x20bc30584cb0bf6 0x35c17f80970576 0x436601380d70f6a) (w 0xe14528810b01e9 0x66c86b82ad1bea 0x17ec506896915e2 0x243404b82bb102a)) (q (w 0xbfc5c390d9146a 0x2aa2013c02701ae 0x1e8c4dd81f30686 0x1a6c34e882f01a6) (w 0x246c4d685b30c16 0x25c2fd88f7134e 0x35c01388f7137e 0x1a6c03087fa804f)))) (q (q (q (w 0xd7c26b858b0b1a 0x292c26386b30cfa 0x151c50585b3099a 0x152451789e10a8a) (w 0x17ec030c873103e 0x35c18280970576 0x348a2c5c5491216 0x311452790d709ae)) (q (w 0x357c1d147fb9f82 0x295414e87dd084a 0x1640cd8d3721ae 0x1fcc3e487fb107e) (w 0x282c86a84c70f52 0x27845c383710296 0x21cc40f8945145e 0x35c04b82ff0576))) (q (q (w 0xe8e2c585fb137a 0x3cbc4de8a531216 0x9c2a485470a8a 0x81c8628231219e) (w 0x108439b860a8b17 0x1f7441287c98e2e 0x1fee3ce8a5514ce 0x20ac3ee88590f91)) (q (w 0x332a3e4c7c51266 0x8c42fe8879172a 0xcca4b4c8a1040e 0x1ee46218b030dd6) (w 0x3641e5800307a6 0x5c402f80230646 0x36cc672902f06ee 0x1f244b4887b0242))))))) (q (q (q (q (q (q (w 0xe9c44183910ff6 0x21f4444875b040e 0xe2a488871142 0x22044b4c69b1131) (w 0x35a2c5c58b1103 0xc44f4ccba19a 0x3c13483868007 0x3ec414380130012)) (q (w 0x3ef417081e69a47 0x1082866c4030eb6 0x1f74672860b0382 0x1f1449987711056) (w 0x239434988e68383 0xf4416f841aa19f 0x293216fc75b0796 0x195c35582ff0d6a))) (q (q (w 0x299c3ee8719084a 0x1aae0f7879d14aa 0x5e486ac5fb1419 0x24341c881210d56) (w 0x432a86cc98911da 0x128c53e50db939a 0x43762fd89ac8947 0x182c41787a3139a)) (q (w 0x234c4b785490b86 0x437e47b89bf137a 0x2943598f9d0185 0x209c5d089829f3b) (w 0x344c30582ff060e 0x152446785c307da 0x1d8c3c6818c9743 0x40bc17d81f2a1c3)))) (q (q (q (w 0xe4409087fb0f92 0x34423e4c5491742 0x1f2447988c70722 0x1f262a490d90a92) (w 0x36cc67281730f55 0xe244178d870f46 0x170c6898d110c16 0x1fc4250873e8ff7)) (q (w 0x108c63383891b0e 0x1e6c52a8b210fba 0x1fec2a3854521b6 0x261c48585c307da) (w 0x28bc4a28a5311d6 0x437c06b87c913c2 0x162c11c8245040e 0x211608588448f93))) (q (q (w 0xf34033806d0185 0x13c622841b1066 0x1b63ad827d04f6 0x391416f90831fd5) (w 0x23a447383431bea 0x35c59e8bd3060e 0x1ce433888e48187 0xd0c474810f0d7e)) (q (w 0x30c1e983cb0646 0x209441388751642 0x2e52061c75b0c16 0x1b4061810f8bf6) (w 0x3b2c474406d970e 0xe0c2fd834311b6 0x20bc3d181ef0216 0x5c408780c38c16))))) (q (q (q (q (w 0x36c5db4ba18a92 0x26c0f6852d073a 0xaec40684250132 0x20941f583e70fca) (w 0x182c0618b3d105e 0x232446f88d50a92 0x2e8403682ff021e 0x1b62a480d7118e)) (q (w 0x1b644a08a2b176d 0x26c0b984d1086e 0x7cc0f7852d0132 0xb7c1e5810b06d6) (w 0x290a061c75b0706 0x30c4824ba18686 0x1d9c6c340c39742 0xd0c4a08a2b13ba))) (q (q (w 0x26c085811b0706 0x1ed40f881ef0132 0x2f4c34d80c302e2 0x209c3d1880d1642) (w 0xc041cc882f104a 0x344c688860b0606 0x35c03685c307da 0xb8c1e6406d8a92)) (q (w 0x291a4a0c2eb0187 0x2e8606b89dd8d36 0x3b2c528406d80da 0xe0c2fd8343141a) (w 0x20bc3d181ef0216 0x40cc06b4e458c16 0x91411c806d1fd7 0xbd40f85083840e)))) (q (q (q (w 0x2f4c2688f04a1b3 0x42c1b583d30a5a 0x1d6c1c182df0796 0x18dc8524f05937e) (w 0xfc41f786710552 0x2f6438b86bf0e26 0xd0c4dd86e317a6 0x21d448d89b10646)) (q (w 0x299c4138b21104a 0xaa62e1860b1052 0xaa41c188451e09 0x2094406882f0f46) (w 0x152430588271642 0xaa64df88d30b86 0x26f21f7c0730979 0x420c47b82a98552))) (q (q (w 0x8e412282070f92 0x17ec4fe43f18b16 0x1b0415d88508b17 0x1f2652b81f08c6f) (w 0x2f4a1f8c3f11725 0x1dd637184d70eea 0x36cc422c2f501ad 0x150c6ce8b3d14af)) (q (w 0x199c4c14bd98e42 0x1c8c52b8915922a 0x108c30585430d52 0x21cc43887e51056) (w 0x21c65ec86e10e7a 0x137c0c6878f1015 0x36453744df81b6 0x1e3c3f3818d08ba)))))) (q (q (q (q (q (w 0x1cec31487f3165a 0x211421187df1642 0x151c21980251a16 0x17c26f8ec10a62) (w 0x4841c48db319ca 0x16fc2dd85b31b42 0x1c3c499880d10e2 0x1e3e2fd888e89bf)) (q (w 0x2c66d08db30162 0x295c441830d1229 0x21c42d980b0861b 0x137e26f87dd0846) (w 0x20943cd8b2120a1 0x24f4139491594aa 0x18a416a86b320c6 0x342c52bc73b0cfa))) (q (q (w 0x14bc354843708e6 0x16ec2df82ff1d82 0x10dc2984a6f8242 0x196c49e4bd98866) (w 0x418c34c8273126a 0xb543528bd91b06 0x1c8c370873b0c52 0x29bc2a185470e42)) (q (w 0x16cc6d081210712 0xa9448a85bf0b76 0x2c8458887dd0846 0x137c3cd879d14aa) (w 0x9841bd44df8e1e 0x6343c6876304ca 0x14bc02f802509b6 0x36cc6728ec117b2)))) (q (q (q (w 0x24cc4068da10242 0x1f7405884228ec7 0x36436040b18ec6 0x1fb43c6818d09b6) (w 0x1f7c590873b0c52 0x2f6402f88450846 0x36840908db319ca 0x108a0c6c80d10ea)) (q (w 0x1b840c687dd061a 0x150c2a387210e46 0x16fc2dd85b30162 0x1172058c4df10e2) (w 0xdec3f380290c86 0x295c31586bb165a 0x3b0429786a908e6 0x2f6417f85bb0b7e))) (q (q (w 0x99435f418d8242 0x41946c1876b0ce2 0x1cec31482d50d4a 0x150c2a387210dc2) (w 0x4841c48bd9031a 0x16cc2118da1054a 0x2c443ee85bf0b76 0x24544258b2115be)) (q (w 0x2c43cd879d14aa 0x36487040b189be 0x2f6402f82610046 0x36cc672902f06ee) (w 0x21c42d98da10242 0x1f7452a8933101a 0x35a058c0b10842 0x3643dd418d85e2))))) (q (q (q (q (w 0x25c3c740d984ca 0xc3618280d685e3 0xf4c1ff84030161 0x6ec3ad83a70796) (w 0x15c427b85a889bf 0x79c5048721196a 0x40c19e83670676 0x19c63ad828107fe)) (q (w 0x3fda352c5fb1409 0x1b343b1cb8b200e 0x414390870b0f1b 0xb8406b81e702be) (w 0x2c413d8403079a 0x137c0dd875b074e 0x12f2058c207048a 0x2443ddc80d0dca))) (q (q (w 0x21162118acd0fba 0x295e17f86b31811 0x2114537c1211b39 0x2342a184b114ae) (w 0x79c3908cb500ce 0xffc0818367079a 0x137c3ad80b10502 0x2c610383f1048a)) (q (w 0x1c8c67b86671471 0x1fdc4ff87a4908b 0x134465a845d0b52 0x79c23980290c86) (w 0x150c0af852f0a5a 0x2c441bd8261108a 0x81c6d9879d15be 0xa74090875b048a)))) (q (q (q (w 0xa417880d68053 0x2e144658323048a 0x29542a18e268053 0x1eea3fbcdb3108a) (w 0x182c0f38825196a 0x244422854302be 0x232c01485b30fee 0xfc45c28245040e)) (q (w 0x27fc75c40298242 0x11cc2dd85b3111e 0x2f64297860b04c2 0x2b7c588882506f6) (w 0x4846d9879d14aa 0x438426d86c08f77 0x16cc39b8671138a 0xdec305805f04c2))) (q (q (w 0x1f1c425882519ca 0x2054407880d0f46 0x24425e845b0a5e 0x16a400c8a570f76) (w 0x112425884f704f2 0x19c04685430ae2 0xcec0f38721196a 0xa4081833d06ce)) (q (w 0xfc410383a70a4a 0xfac19182450376 0x1d6c1e983cd07ce 0x1e341a440298242) (w 0x79c0af80fb0e42 0xa0413d82e101ae 0xfc412284df0052 0x2c41e983cd040e)))))))) (q (q (q (q (q (q (q (w 0x1fca014cd9d0eb6 0x2c62a38545098e 0x108c2d9830d111d 0xb8652a87dd122a) (w 0xc3630584cb20c9 0xa74422876b0a86 0x223c4ff89290012 0x67c5c283a715ce)) (q (w 0x3b147d78aaa8677 0x16342a184d7108a 0x149419d85b30c16 0x67c0cb81710eb6) (w 0x2e2c78b8ff68677 0xcec17182dd01ae 0xf2417083eb07ce 0x1e6c5a7819f0eb6))) (q (q (w 0x2c445ec8a55104a 0x4840b88ce50f3a 0xcee17980d685c3 0x1fca26dc6671715) (w 0x151c2a2906520ce 0xc342a286ed09bf 0x223c4ff876b10aa 0x1ce43148a7c8ce3)) (q (w 0x126c2a385451a16 0x19c42d98c8d0c16 0xe2419d842307d6 0xddc35c82610542) (w 0xb84191834906f6 0x2d3c0cf81970e1e 0x1f7456f879b1642 0x2c445ec8a55104a)))) (q (q (q (w 0x4840b88ce50f3a 0x24401f8ae685c3 0x14bc3dd85b308b6 0x150c0ad81630c16) (w 0xdec39082890676 0x9141d3832306ce 0x2c4456f8121033e 0x339452a88250f3a)) (q (w 0x10920b1c20702e2 0xc32185c38d0616 0x24a4185876b09be 0x360a338c88f13fe) (w 0x151431486730d46 0x182c39c849b0a8e 0x372433885b3191a 0x58c1b786e10ce3))) (q (q (w 0x72c0e4819f048a 0x1f743cd8b21169e 0x2c445ec8a55104a 0x81c0b88ce50f3a) (w 0x81c170834f0242 0x360a0b1c1cb048a 0x1ce426981c98ce6 0x2d3c5908c8d0b1a)) (q (w 0x1e6c26384cb099a 0x35a170c5b303de 0x1eee4bf878d8d3a 0x7bc17083eb1229) (w 0x58c6ce42e18b66 0x8c447883f10052 0x48458c8ce48053 0x135c685867082c7))))) (q (q (q (q (w 0x20942c68bd91abe 0x2d3c5908b110fba 0x1e6c3ce8a55098e 0x15142a3812119ca) (w 0x150c59e46718b66 0x295e5a0845c90ab 0x280a014c0291741 0xe1406b82970d3a)) (q (w 0x2c665c3892b025e 0x131c5158d0b05c1 0x134c26b85270a8e 0x32342c6860b086a) (w 0x24545a7882507ce 0x16cc387879b14aa 0x5c479181f09457 0x5c45158b189683))) (q (q (w 0x81c4408b410686 0x1f6c37082e09633 0x1c8400b8ae70862 0xe0c085815b025e) (w 0x5c40cd819f1632 0x2e1c1228207074e 0xac48668fb085c3 0x1c7c0ad815f070a)) (q (w 0x220afcb850e42 0x79a58ccc45219a 0x32d63ad83cd00ce 0x1f7c1788b210651) (w 0x35c6048423159a 0xac433383850216 0x32d41e984031f62 0x4143918b1904da)))) (q (q (q (w 0x1b847e88b6b0896 0x81c1a1833502be 0xca65c38b85048a 0x1c8c158800f1d9d) (w 0xffc201815b025e 0xf441e583830702 0x2e143ad82e10652 0xb8601483f1170e)) (q (w 0x20140978f090709 0x3b4a194cb870336 0x201465a840309b6 0x2dac08287231632) (w 0xd0c19a815f1fa2 0x342e5c38b850462 0x3b4c6afc2b10e45 0xe041ff840302b6))) (q (q (w 0xca468583cb0706 0xa4118875b05c2 0x1a7451f42e187e2 0x4bc1c280d7052e) (w 0xca65c3819b15e2 0x35c685c0971599 0x199c1c28c090216 0xf4c2018fb10562)) (q (w 0x1c8c58c8af1196a 0x57c7e88b6b020a 0x2e141038343066a 0x243412288a1170e) (w 0x357c4a5415f8462 0xe041ff840302b6 0xca40af83cb0706 0xfc43ad802905c2)))))) (q (q (q (q (q (w 0x5ac37a8b788053 0xfb448a415f8e42 0x3b42fd81b085c3 0x30267008b8a9633) (w 0x1bd402780bd1196 0x445c2872102be 0x36743d18ce4817b 0x32d62a1860b105e)) (q (w 0x2f61a48207017a 0x329425990790d19 0xd9c39085791c12 0x5245ca80bd0502) (w 0x1ac0d6807300ca 0x3b458c80050022 0xa412d81710a4a 0x2f61f88b8503ee))) (q (q (w 0x33943f2907f1305 0x380439e891510e6 0x1d6c36c86e10dea 0x413c649468d970a) (w 0x26144bb84d715de 0x2c6648a8ce5119e 0x1a346f386cb0e41 0x14940d88aab0022)) (q (w 0x1b2e0b88b190eb6 0x1b2c00a80ef0d19 0x17ec0b88b951632 0xf241e9841b05ca) (w 0xb74604468d8eb6 0x32d40b546cb970a 0x2e143658013009e 0x1d6c36c86f5002a)))) (q (q (q (w 0x23a454088da8d97 0x2a0658c83ed119e 0x3bc07380e10d96 0x1c40b88b950362) (w 0x21c648a88708d97 0x1b2a65ac319178d 0x379a346c68d0bf6 0x1c8458c8e3f01de)) (q (w 0x14941e48c7d07a6 0x2a02365c1710eb6 0x1c40d880ef1c7e 0x5c43ad8b950d96) (w 0x81c05e868d0bf6 0x7dc014825b07e2 0x133c3498a46817b 0x163c24d87a91002))) (q (q (w 0x128a346ca3313ca 0x71c1668359054a 0x106c0e284230842 0x5c4346435987a6) (w 0x151c2a28a0d015e 0x1e6c5a78b950c16 0x26246728a55104a 0x2d5439144a382e2)) (q (w 0x35c1838a4c8d1b 0x106c21182e51c02 0x106e3ad83c907a6 0x81c05e85fb0945) (w 0x2f60fb802904b6 0x205c0f785271b01 0x344463387dd14aa 0x20f2251c8cf12ee))))) (q (q (q (q (w 0xd7c14f86a90ce6 0x126c8178bd91192 0xfac1f38547191a 0x108430588df11b6) (w 0x1f744128c67084a 0x2d3c5908adf1622 0x33943cd879d14aa 0xa7e5ca84a30242)) (q (w 0x1f746338b5911b5 0x33943cd8a55169e 0xa7e5ca84a3053e 0x128e4b98d1f1e0d) (w 0x24344638fd307da 0xfc410381f7017a 0x1dac26f40bd8052 0x245439c83eb0c52))) (q (q (w 0x1c84370879b1642 0x2954412860b0a86 0xc8c1bd82610d97 0x150c39086f705be) (w 0x2c444128bd90c16 0x29541c6838915be 0x3394540829f0f3a 0xa7e5ca81210e1e)) (q (w 0x35c400c69b11c9 0x13442a18cf29503 0x1d6c37b8e3f0e42 0xe341c487649633) (w 0x1d7c39086e1175a 0x35c3fd809b0a86 0x27143fdcdb3059a 0x245443889ff1252)))) (q (q (q (w 0xfb40ba817302f2 0x2e540908b191502 0x347c4734b59853e 0x2eb634e869711c6) (w 0x1cf426f838d1a71 0x21d43e3886906ee 0xb7a26fc6c110a2 0x1b8426f832319fa)) (q (w 0x135c40885430e42 0x237c46488e911b6 0x1fea46fc75b11aa 0x33623fdc3ed122a) (w 0x182c59e882f031a 0xc8c1b387210a86 0xdec6b68ec098cf 0x6343e3880d1642))) (q (q (w 0x2cf44178825104e 0xdac39085430c16 0x1fec4388c670796 0x24a44e28a091b66) (w 0x5cc0bc891513fe 0x1d6c46f83ed02ea 0x2e5414f8b590242 0x2f410385fb02e7)) (q (w 0x2f66ce83f10052 0x128a0bac603118d 0x5d41f690c50472 0x17f446d4175840e) (w 0x5d41f8429f918e 0xa7a0bac0bd0052 0x2f40ba8bfd0b86 0xb9478b40bd8052))))))) (q (q (q (q (q (q (w 0x313c6d9417585d6 0x2f605e8ba0853f 0x206c390884d1929 0x135c649858d0a86) (w 0x236c19188e90947 0xf4c1f683c91f42 0x2eb404e47fb8eb6 0x1f7a464c8d51192)) (q (w 0x344c21185431f76 0x35c464c8c905ea 0x7bc0f8811f0236 0x16403887fb122a) (w 0x5c42fd8b950362 0x2a023fdcb87015e 0x56c71748df87da 0x2a061a182df0706))) (q (q (w 0x148413680491f9d 0x2e1c3908fd10896 0x290468f8a3696b3 0x35c34e869b0d2e) (w 0x319e10385fb172a 0xe0c1b5815b0e41 0x32563ad82df0796 0x2c6246fc8df18cd)) (q (w 0x1a5c5aa4c678216 0x35c2a187230d3a 0x5c450684d71926 0x3912679c34314a2) (w 0x33cc0d68b590a86 0x2bc2679c90d02e2 0xe0c1e4812f00e2 0x380267ecb870eb6)))) (q (q (q (w 0x1c7c14b8d030626 0x15e42b88b6b070a 0x2c0978c450012 0x2e540d68af116b2) (w 0x2e141a1833519e6 0x151c1ac4b59970e 0x106c5ca860b09fa 0x6b43c987dd104a)) (q (w 0x1e6c52a8c7d0022 0xef40f7872115e2 0x33f4085815b025e 0x2e143ad82070706) (w 0x252451989e5170e 0x7dc486817111da 0x7dc12d8b5911be 0x128a1acc8df040e))) (q (q (w 0x23b486a83bd82f2 0x2434087841b8646 0x325410390c50472 0x237c1ac8a8114a2) (w 0xa61f88029017a 0x35c05ec69b136d 0x4372014c029021f 0xc8c1a189bb077a)) (q (w 0x170c11c88f7040e 0xd664df824511a6 0x7bc0388fcb1229 0x42c0978171123a) (w 0x81c1ac8383192a 0x8e447b8b870eb6 0x26fc12288d30b86 0x1b04370907886b3))))) (q (q (q (q (w 0x1a5c4258a13142e 0x25c6d9879b0d3a 0x128e1828d0a87e3 0x285a014c0291725) (w 0x1a5c3708a1320f2 0x286426b86c10d3a 0x162c42883230686 0xaee18280970576)) (q (w 0x57c15a848100a9 0x12f430585430e46 0x57e0f78a55104a 0x57c0908f531305) (w 0x41e47fb415f867a 0xa041b383210b17 0x5240af834904fa 0x10a4709800500d6))) (q (q (w 0xf0c07683b90362 0x1a5c3ad852502e2 0x5e443c415f81ae 0x36cc0f7809705e2) (w 0xf341e989151b3a 0x25c3fb46c18eb6 0x232c18b8d9d1136 0x2e141db842905ba)) (q (w 0x29bc3604a818d2e 0x29fa360c33d1502 0x245446581f31fca 0x30fc1e683d307ee) (w 0x28ea537cb850eb6 0x41e42a18a031022 0xa041b383210e42 0xedc540842904fa)))) (q (q (q (w 0xede06b869d14de 0x233c4bb83bd1309 0x57c36083b70242 0x2e544ee80d70646) (w 0x281a0afc5fb01ae 0x8ec0af43b78d26 0x57e103824704a2 0x23c2360cf4317c5)) (q (w 0xa7a0afc23b02be 0x29be50582f10a92 0x239c2a48c4f1399 0x135c5274a7f9496) (w 0x23ac7c38d81067a 0x209430585491e5e 0x2a063cd8a55169e 0x27346d9809710f1))) (q (q (w 0xc4418b8a8096b3 0x209430587a300c2 0x29fc44f8a5314aa 0x209430586970a92) (w 0x2e545378b5914aa 0x182c5398e2c80c3 0x2c7c4678c4d12ee 0x149406b806114ff)) (q (w 0x15243054061972a 0x91c10380609503 0x23c42fd815f04a2 0x150c39140618476) (w 0x182c63ec65b02bf 0x1a5c4128a03140e 0xbc46d98a550d3a 0x540568ca499e7)))))) (q (q (q (q (q (w 0x196c332848b000e 0x21141908c8d0362 0xf24214817100e2 0x2ce448a83d30796) (w 0x1c8c3cd8b4f0eb6 0x2954412860b0a86 0x150c3918b5519fb 0x2094305869d0d2e)) (q (w 0x35c6798b5914aa 0x25dc67e8e2c99e7 0x33cc4678989189a 0x8ec03085fb172a) (w 0x186103824704a2 0x25fe4bf865b1305 0x18611d806111e1 0x1a6c679c5491489))) (q (q (w 0x2954412860b19fb 0x2e5453f8a6f16b2 0x29be2fd80d70a4a 0xd7c6aa82d90391) (w 0x131c64684d7149e 0x227c0bc8d81099a 0x151c2a28a2f11d6 0x20945ec860b0a92)) (q (w 0x29545a78b211622 0x7263ad879b0f3a 0x184478820714dd 0x18611d8251048e) (w 0x2d6675086671f61 0x3c2c5024d038e46 0x239c1de8a489a17 0x21e41de889c9a27)))) (q (q (q (w 0x150c6818d12877b 0xc8c5c2860b099a 0x13346894d038686 0xc8c5c2872316b2) (w 0xb7461f4b598686 0xac47d88d1f9c86 0x56c5b583850e3e 0x20bc3d18b4116b2)) (q (w 0xcd468583bd1a06 0x1d6c10383230686 0xef65c28251048e 0xa1a5a0cf13001d) (w 0x6c413483cb07ee 0x1c8c39082b11682 0xe0459c815b025e 0x8ec123875b0706))) (q (q (w 0xef45a0cb85170e 0xef60308247172a 0xef25acc75b1a3d 0x33421dec0290bf6) (w 0x7c40f780210126 0x135c6c0881f0f46 0x293c50587f302f2 0x2784517894511d6)) (q (w 0x131c26585490a8a 0x1f5463540218c16 0xac42148a3907a6 0x2d647d88fd7055a) (w 0x7c40858171070a 0x1e8c5908f2303e6 0xd0c010882f104e 0x31ae0bc8eca8fab))))) (q (q (q (q (w 0x21e4447889d0a92 0x135c6c04cd1913e 0x238451688171a07 0x843ea88251402) (w 0x17ec1a18b9519a2 0x2e546358a0c8043 0x17ec3eaca5111da 0xd0c0108a530a92)) (q (w 0x5e40e481ee8043 0x7262a488eb1416 0x1d6c5558fa51f5d 0x31ac7918cd098d7) (w 0x7bc0b883cb07ee 0x182c41787a303e6 0x1d6c59c85250392 0x2e540e4c3830216))) (q (q (w 0x5e46284cd18042 0x294c506854918a3 0x17ec5ca8cd111da 0xef401083830216) (w 0x2e1c1288247040e 0x1b021dec02900c2 0x4bc68e46c1866a 0x1b041c183cb0792)) (q (w 0x3f8447c887b0852 0x8ec128875b077a 0xa60148061170e 0x182c26685491495) (w 0xef6331901c80c3 0x1e6a014c0291725 0x334671684d71d36 0x41e259dc75b1675)))) (q (q (q (w 0x1d8c5c58ff70d9a 0x35c68ec7630c3e 0x367269cc27b1a3f 0x35c6afc0970fee) (w 0x34e45c2833d1196 0x150c14f8d9c9adb 0x232c1b38721053f 0x357e5c280971abe)) (q (w 0x36c13086431bb1 0x2f6429780950126 0x36cc672837b1d82 0x1e8c3e3880d0616) (w 0x48441788250fca 0x24e2a18d9d0c16 0x24c390851d1c15 0x34e41918d6d1abe))) (q (q (w 0x26c6b540938b5a 0x1b2c67280d705e2 0x1fdc1f583e704e6 0xcf44658871053a) (w 0x224c43e8889170a 0x137a321c8831a72 0x204426b85431ade 0xc8c321889d0f1e)) (q (w 0x484449887d1112 0x2e8404985ad1106 0x24e0148207021e 0x1f0c26fc3912065) (w 0x24c19180d7012e 0x6346d94643840e 0xa4441790c70f46 0x15242fd860b1ba2))))))))) (q (q (q (q (q (q (q (q (w 0x81c1d38643137a 0x96c0dd80290b5a 0x2c7c665418d8126 0x24c1038525031a) (w 0xa4626387e8831b 0x4842a483910f7d 0x190e4df898914a6 0x1e3e30585492195)) (q (w 0xc8c049818d0c85 0xc10380290b5a 0x17ec2f540038126 0xa400182450127) (w 0x17f42f5400391e2 0x7341e5418d8462 0x24c0ebc75b03ae 0xe014818d0006))) (q (q (w 0x26da321c51d1fa1 0x220434d80971ea2 0x150c06b860b105e 0x190c2d682070e42) (w 0x190e01482450006 0x227a3dfc549004d 0x151c2a28f2f0746 0x9c44043a38a92)) (q (w 0xc014818d040e 0xe8c4de4027848a 0xc12280270a92 0x9e1038029031a) (w 0x9c45087bf14a5 0xa4001818d040e 0xd62013c643048a 0x63412d800311be)))) (q (q (q (w 0x106c52843598052 0xd0c2d6820706b2 0xd6601480270006 0x81c154d0830551) (w 0x634013825b0006 0xaa2013c3590052 0x17ac12d8595192a 0x634103802703ae)) (q (w 0x23c2001c0030052 0xe0018029031a 0xa400182470125 0x12142be40039726) (w 0x9e390871f0a2e 0x2042014c69b1179 0x1ad451c40938b66 0xaa634b88be831b))) (q (q (w 0xd665e78d191155 0xe8e5e78c11115d 0x229220dc5b314e1 0x16562928975022e) (w 0x17ae06b869b1e71 0x1e8c21282f503e5 0x190e305882f0fca 0x2e2c501831318dd)) (q (w 0x3f423dfc5fb0d3a 0x196c83c87230a32 0x21c617a84248fef 0x21f6143800f1fdd) (w 0x73470d908d0691 0x1d8a46fc407032e 0x2b0437987638c3e 0x35c3ad827b14e3))))) (q (q (q (q (w 0x2e8442288ca9743 0x2b043798a429823 0x18c47e34ac18eb6 0x2cd41a44c958c66) (w 0x332e00182bf01da 0xb2a608c2bf1821 0xd241718d19801a 0x34e63ad908d0eae)) (q (w 0x101c64a8c110799 0x357e2a18c118eb6 0x5aa6b6c7bf01ad 0x1bf41a48b7901d2) (w 0xafc0278721166a 0xf3453888ca9adf 0x368606b875b192a 0x36826afc8df1abd))) (q (q (w 0x35bc46584051996 0xafc3018d5f04b6 0x357e2a190530006 0x1bcc80686451d29) (w 0x23f42da8b531212 0x116c6ce8b15118e 0x440508ca5097a 0x384c2bc8571000a)) (q (w 0x237c66581b104b6 0x5c41e183b901da 0x180c2fd82070eb6 0x1bcc6a243b98006) (w 0x369422080150692 0x17ec2ff875b1a72 0x369400882ca8787 0x15c41e182811c36)))) (q (q (q (w 0x32541e68c110af2 0x232a1e1c75b080e 0x3be246fc2bf1ade 0xd225a9d08d1d26) (w 0x3a4c78c4c119a32 0x2d4c608cc111c36 0xf346b688df0ae2 0x332e2fd8a010eb6)) (q (w 0x13246728fb90fe5 0x170404d87dd14aa 0x2cf456684230b7a 0x132665a8a07060e) (w 0xf4c20284011196 0x280446d81211996 0x25dc4ff8929138a 0x237a2e0c0d70bf6))) (q (q (w 0x35c3ad8d6f14e2 0x9ec3b14ccb992a 0x1a5c689476381ae 0x2d4c3b18c109a27) (w 0x1d6c1e68ccb0ae2 0x237a3b1c0030bf6 0x198c21c48dfa0a6 0x1bcc8068d451823)) (q (w 0x15c42fd85ff0eb6 0x34e61838a489997 0x16d46b6c69711cd 0x232c65a8ccb1a26) (w 0x101420088df170a 0xf0c12d85c10ec6 0xee41918003040e 0x23c430180d71abe)))))) (q (q (q (q (q (w 0x16b484643b98c06 0x209407a860b1376 0x36cc3ce8a551622 0x101c1228887012e) (w 0x313a1e1c121040e 0x234c2e0c9cd0b6a 0x23dc4b789ad0786 0x357c1dc83c3840e)) (q (w 0xc30180d70bf6 0x286426b83f08773 0x101c12288912166 0x28441918003040e) (w 0x33421f8c9791396 0x286406582730f56 0x2cd41a482cd0dc2 0xc8c15f88df0e42))) (q (q (w 0x23744e4892d141e 0x403420283bc8197 0x15c47c88b53067a 0xa3c50980cb0a86) (w 0xe3456f8b1106f6 0x27340b1879d0712 0xfc412d88dd16f6 0x26bc4fe89790242)) (q (w 0x81c19183b911fe 0x180c06b85fb0bfe 0xb8c16540cb8006 0x75c1e48b3b0eae) (w 0x5aa1dcc75b080e 0x29c443e43bd809e 0x6c407380e1077a 0x1d6c1e583c91676)))) (q (q (q (w 0xafc06b86030bf6 0x6c21dec54320a6 0x28e21f8c013001e 0x17ec1f88cb519ee) (w 0x101482982bf0c06 0x524084816a8ec7 0x1bf41658005001a 0xf4443e804f0e42)) (q (w 0x1d6c1de84050ec6 0x414c15f86030bfe 0x2e84165416b8a86 0xef63ad8b3b0792) (w 0x4403a80671511 0x1d3c3a686690596 0x21f439087230dfa 0x414c3ad876307a2))) (q (q (w 0x2cf2033c401080a 0x19c1de474d860e 0x180c06583b904b6 0x40e450340678006) (w 0xfc46728cb514aa 0x1d8e30185fb02e2 0x1d8c1e884c910f9 0x24a44e288db0242)) (q (w 0x17ec3ad897713fe 0x34e421144c981ae 0x295458887dd01ea 0x1d8e0908ce50f3a) (w 0x1d8c4c18cef0e99 0x5c41f88cb51996 0x180c2fd875b07a2 0x2e14200840507a6))))) (q (q (q (q (w 0x2d1c608900c8e9b 0x1d8c183898291bf 0x35b42da8179167a 0x1d3443e8cb511be) (w 0x10141e980d70992 0xf0c4788b850802 0x180c06b85fb040e 0x273465a903a860f)) (q (w 0x27f44bc88dd203a 0x19c18388ff135e 0xef41e984050802 0x96c0b580d70bf6) (w 0xc06583b90c06 0x1a1c5c54067840e 0x281a065c75b0eae 0x1d2c86b84cd0d66))) (q (q (w 0x101c13d80cb039a 0x199c54940cb911e 0x17ec44780cb1f62 0x32e3918721170a) (w 0x292404b84d70c6d 0x81c18486971136 0x1b841a1832301ae 0x2b425e43078e42)) (q (w 0x2c21d8011087a 0x1a1c0bd87571b4a 0xef620386030eb6 0x2e141de83071db9) (w 0x136c7d840cb8196 0x1c8c1228b850196 0x1a7478d89068197 0xaec44843078d2e)))) (q (q (q (w 0xef45c542bb935e 0xab40c643bd970a 0xef47d88fd70562 0x2e14065815b070a) (w 0x35c10382bb048a 0x32e0338003048a 0x1d5a0c6c3070e45 0x15e47048da51ab6)) (q (w 0x1d6c06588f9031a 0x101c5c2860301ae 0xac414340cb8006 0x1d5c135872305c6) (w 0xf2459d815b1c36 0xe0c1c08d3103ae 0xc3ad84070196 0x3e5a065c067170e))) (q (q (w 0x75e5c5818d8626 0x3ec215dccb51715 0xc5c282bb03ae 0x19c30180cb04b6) (w 0x96e34d80d283af 0xef659d8405001d 0xac41de81b11bb9 0xe040ad82bf0e46)) (q (w 0x2e1c06581d70706 0x17ec3ad8067170a 0x1d5a033c0030c06 0x32e6d284590d0a) (w 0x35c0ebc5ff2125 0x236a033c0670787 0xddc17881c1048a 0x15241c881210f86))))))) (q (q (q (q (q (q (w 0x23f45058977135a 0xe4452241c1840e 0xc1404b8a630993 0x37cc090869b1132) (w 0x18de06b820709b7 0x134c26384cb14ad 0x14b4297828d051e 0x1e7456f8b1106f6)) (q (w 0x152404b81211b66 0x269c4de888712de 0x35c10386371362 0x2fc4305428f8646) (w 0x299c41586378e2e 0x43443a5c7e10fc6 0x242c43d85490722 0x101c14788f711e6))) (q (q (w 0xc103875b048a 0x35c03383230382 0x23aa147c5fb0c06 0x1f744e684250722) (w 0xdec3e289330ee2 0x1d3609082f505f6 0x1a6c3a684c90f85 0xfa4139474d8646)) (q (w 0x1d8e211839d0732 0x17023a6c74d1be5 0x234c4b788df8a92 0x301a3a6c74d137a) (w 0x109454b871905fe 0x20bc41487e514ce 0x15241c885b50c16 0x23dc479890b118e)))) (q (q (q (w 0x81c0e0828f0e9a 0x19c30180d70bf6 0x10dc73241c18646 0x20dc41c87e70f52) (w 0x1b8438988070c4e 0x16c42d784cb0eaa 0x20bc431860b0b5a 0x226404b8f51102a)) (q (w 0x1d6c34b869d0d36 0x342c819828f8a92 0x2f43da840701ae 0x1d3606b8207048a) (w 0x35c4e4c5fb2035 0x24e42da80d294af 0x152452188e513aa 0x1a7434d8a4514e3))) (q (q (w 0x116c0de4a898686 0x81c5448a569527 0xc0e0874d01ae 0x70630185fb00ce) (w 0x4841c885b50c85 0x1ed42a4898111ca 0x180c06b869b148a 0x35c34d89c9136e)) (q (w 0x19c10383b90e9b 0x3ea2544c1c10006 0x1ed254bc75b080a 0x2aa40f7428f851e) (w 0x5e4305882f0f46 0x3142554c8e50b6a 0x1a6c5544b478b6a 0x3fac3da854901ae))))) (q (q (q (q (w 0xee406b8603040e 0x19c0e08a8914ae 0xbcc21240678006 0x2b7c3ee81c1a05e) (w 0x23744e6879d14aa 0x4848258891048a 0x26bc1038979164a 0x19e0338b928773)) (q (w 0x6142a885550521 0x295441581f10c16 0x1f743f1811d0232 0x46604b90d12096) (w 0x17fc06b80672125 0xa041718e1c80cf 0x2cec165411d8eb6 0x40b2148c75b0792))) (q (q (w 0x10140614a89945a 0x10147d140c38eb6 0x220a5a9c75b1553 0xb2a5d0c89f0722) (w 0x189406185a900ea 0x67c3aa83cb0eae 0x1d6c6c585d7080e 0x2fc613483808c4b)) (q (w 0x4102603c009001e 0x1c1a627cb85025e 0xf2c46583430186 0x2c32061c75b192a) (w 0x1d6c22a84570bd2 0x1c24225827498a3 0xd0c19a88cb1f8a 0x281a668c383070a)))) (q (q (q (w 0x223a677ca4d0b66 0x2932689c8a10b66 0x250269cce2d05c2 0x3c8448649418eb6) (w 0x239c1f68a4c9ab7 0x239c0bc8a069abf 0x4661c881189adb 0xf426b7c9ff0b89)) (q (w 0x362e3ad887d07e2 0xe126d0c7a31c59 0x22825c0c3191702 0x2224449888520ea) (w 0x1a5c04b82f105f2 0x4842514dc98d36 0x223c5068dd187b6 0x141a6ecc99312ee))) (q (q (w 0xc245268a2713b2 0xf6c5234309933e 0x2ab43cd87cf0762 0x1a6c191899d030e) (w 0x34bc7fb450781ae 0x110470082e91bbb 0x134436c86df0dea 0x2ab43cd8b4f0b1a)) (q (w 0x1d6c283899d030e 0x3eba283c0d70d36 0x134436c86df0dee 0x2ab43cd8b4f0b1a) (w 0x1d6c4ce8d1f030e 0x414c28380d70d36 0x291a283c29f108a 0xc242838d1f8b66)))))) (q (q (q (q (q (w 0x17ec6ec870f0d72 0x35c6e4869b0d2e 0x61c338837e8613 0x22744c28a510a0f) (w 0x29324c2cdd91342 0x267c44d89830a0e 0x266a283c6971bb2 0x35a45564e0b9c1e)) (q (w 0x1a7414f8e0b030e 0x212c1eb85029c17 0xcac3cd904b0946 0x25244c48aad0242) (w 0x344c2d98a33134a 0x261426b85071c16 0x37643878dc90612 0x35c34d869d0bf6))) (q (q (w 0x22446e889948613 0x81c1848a1d12f2 0x2262281c06701ae 0x3fda283c69b012e) (w 0x35c283829f19fe 0x33fa4c2cb8b0de6 0x1a147fb89d71c12 0x26142d68b0d1a02)) (q (w 0x1a6c3ad86f31716 0xbdc1da498581ae 0x2604090832b06f6 0x1f3c56f89851486) (w 0x61c556879b0f3a 0x1a6c4e48507133a 0x2e4c4c2c95701ae 0x19c4ab8503040e)))) (q (q (q (w 0x140e30180d70f6a 0x1f741d982ef0845 0x37463cd8a550f9e 0x37446ecc3d911c9) (w 0x61c34d8a9d1c17 0x1a6c4ce89c91302 0x1ed4709c95701ae 0x81c3018503048a)) (q (w 0x1ed2281c06701ae 0xe448254e1d8c06 0x268c66f88849c4f 0x223a66fc96d11ea) (w 0x702713ca0b1c4e 0x1e7456f90330722 0x389c54e8a550fba 0x180c3da85fb0242))) (q (q (w 0x16bc2658a7c8383 0xf541eb839d0b62 0x20942118b9f0c16 0xc1482e8a550fba) (w 0x23cc4418987163e 0x25ec489897112ee 0x70630185fb0382 0x70447f83b913f9)) (q (w 0x81c2fd860319be 0x19c4ab850301ae 0x2a741ec90448383 0x265446e89fd16f6) (w 0x35c090874d164a 0x374486c43b98bf6 0x61c6b883d90e9b 0x25b458f88cf12ee))))) (q (q (q (q (w 0x255c06b83b912f2 0xe446e943b98bf6 0xf642da8cdf8a92 0x23fc47988f511fa) (w 0x17ec1dc88c71216 0x704122823912ae 0x43c03382070a06 0x8e60338b708383)) (q (w 0x1a745c5865b1405 0x61c6e88aac8773 0x1a5c5aa83db0772 0x317c68945038d3a) (w 0x2954412860b148e 0xc8c4e48187155a 0x1c8c2a1815b0706 0x17ec1038dc90a06))) (q (q (w 0x28ea281c0d70d36 0xea48698a490cb6 0x1e7c425876f05fa 0x2ab46bc82890f36) (w 0xafc1dc86e11e76 0x1a5c3918721166a 0x275c70443a98d3a 0x209430585ad12ca)) (q (w 0x2e2c4e48aad14aa 0xc1404b83a90a86 0x1d6c34d85031132 0x17ec5c280d7040e) (w 0x15c42208d448753 0x1d6c59a86f32166 0xea44ab43b9970a 0x19e11c81c100ce)))) (q (q (q (w 0x35e21d4cdd103e1 0x27240c38dd90e9a 0x914281c0d70d36 0x8e40e0820700ce) (w 0x1d3620a8fa280cf 0x2e4c06b80671c39 0x1dbe15a831c80cf 0x182c1ce85af14f9)) (q (w 0x209426584c7173e 0x15245568a550fba 0x25245298a0d1142 0xf541eb89e51466) (w 0x41d44474c5f87b6 0xbbc44488931142 0x222634d8697060a 0x28346a085490619))) (q (q (w 0x223c4ff8929138a 0x20ac55781f11416 0x47c3ee87e314aa 0x222462f8acd0846) (w 0xa5479d48899b92 0x24e45118a7c9127 0x16c42d784cb13aa 0x40cc2a4839d0c16)) (q (w 0x29543ee8825173e 0xf541eb889920ba 0x228606b869b1af2 0x226262fd05d1131) (w 0x27244508d71860a 0x19c11c81c1040e 0x19e06b869b12ae 0x7063e682f90765)))))))) (q (q (q (q (q (w 0x108c6e887dd155e 0x1a6c4e481871bb2 0x61c7054d7981ae 0x35e417a8ffd1392) (w 0x81c34d8067048a 0x19e06b85fb0472 0x2ab417a82f91ac9 0x8e61ed81871ba2)) (q (w 0x2b0a033c0671725 0x189c3894ac385f2 0x387406b462b8c56 0x1ac2033c0671b93) (w 0x19c0874dd3855a 0x37661ec8dd080cf 0x2efa033c5ff00cd 0x1f741bd84230646))) (q (q (w 0x1d6c3ce8a5515be 0x3a4e28380d6977f 0x1a32365c5b30d95 0x1c3c305829f0ce2) (w 0x86c0f88a55104a 0x3372346cd1f0ce3 0x2d6c4fd87230b66 0x7c452a88250d1a)) (q (w 0x2d4c7f6468d8436 0x150c2d68845057e 0x290c26b80f50b1a 0x1a3484983b90242) (w 0x1a6c34e86971716 0x1e74588879b169e 0x367410d80d703e2 0x1a6c2fd889907a6)))) (q (q (q (w 0x1a367498a5701ae 0x1f743468d710845 0x1a6c10d81f114aa 0x11a346ce9301ae) (w 0xfcc16b80b30996 0x1d7c36587d90eee 0x9841468bd91ad6 0x1e7c5df8b110efa)) (q (w 0xe9c0908db30f3a 0xc140c0818502e2 0x86c5cf83570616 0x27ca023c0d72126) (w 0x11c3ee8a551b66 0x35c34d821b0296 0x2b340909092808f 0x35c182821b008e))) (q (q (w 0x3a4c3468d9d1132 0x295c06b869b0376 0x2aac59d826e808f 0x2ce3ad83431f82) (w 0xca451f87f70795 0xf4c34e875b1716 0x7c452a87dd0846 0x35c182821b012e)) (q (w 0xc744eb86f084c3 0x16b435a8d2f16a6 0x196c39185430c16 0x1a745158261146e) (w 0x3d444178b850d36 0x86c04b81f11716 0xf4c059909301ae 0x7c452a87dd0846))))) (q (q (q (w 0x2e1c52b85fb0436 0x98606b8097060a 0xb5e1e587f7146d 0x1a6c34e875b1716) (w 0x3f5c51b430b81ae 0xf4c2018acd0216 0x434c84943298436 0x28dc83c86e11486)) (q (w 0x2cc5c583cb0646 0x214413081710652 0x25a418280971ea2 0x295c0238b87170a) (w 0x35c3ad869d0d36 0x25da023c5fb0436 0x389c130c9e90242 0x136a194c21b12ee))) (q (q (w 0xfce34d89f30436 0x16cc26dccf30c15 0x35c04b8f51105e 0x1a6c6858a470436) (w 0xa3c522468d81ae 0x7ac34684072036 0x86c06b869b0bf6 0x11c1f9869b13e6)) (q (w 0x35c34d889901ae 0x19c40b88172808f 0xa7c3918b551b3a 0x1a5c04b821b1de6) (w 0x1738d3a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,76170591781472191932211287),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(16,188591443028348073291686319979840440484618743069278239),(19,9187577550176570228888),(20,10200932376),(23,57128497300361709953925264),(24,557134074335985921978352648332),(26,12282093703),(30,1044962122311057576),(33,693282995252667918627511648273),(35,37056571293585209575284125051405213727),(38,65289410570967669760229511),(45,20771215915279992755492794126762762269),(46,480499473145944359174848778923432426545168),(48,871584749912597875665628561425),(51,1008928924963709081),(54,1544923142264418372219234862131602544272563768641226022944),(60,703177750375228977241928114187),(61,9187564044322940010664),(73,309519770017737215563647942678),(78,163421989087055435124835434502),(88,123314123386405015691739153),(89,601706264750882619001729900690),(94,12885426223),(97,5132063715387909427436043535450266),(101,5132068672589708609348208655040669),(102,4564091872694453267553924000710688),(105,156547503123621811077211596800598703620128),(106,100616522227759),(107,46),(108,282270278373146871828672757766),(111,65289816489413132611166344),(122,12618090910408166268950),(123,703177750965524787600633831443),(128,76473782579687914745856205),(135,1572928),(138,122059280867463),(140,11053721301619726183210795354219865268137601785873),(142,599234616097030856250735616173),(167,136904701657289),(175,16712007769),(177,26296202859679909463449626),(179,65289410570967669760229521),(181,42041886238867055265281617001987579993),(185,103679292471175763865725864388376630256875480489302328098538381329),(186,1121528813870096557),(189,136905372827849),(198,139104395567249),(215,878304192523108507),(217,981886983952629915),(218,64080595611984007657504902),(222,12618090910408166268998),(224,15237280853300479213583),(228,103679242248228154880972565519442634074717863776079676002640592927),(235,14965981231),(238,8301904128513366237320),(250,18136064199188363872485390),(253,5866758253904959512715),(284,37782289463144991374442527),(301,156546838408199490898281799091337990258720),(303,80273610948643),(304,8043744286519219970071),(307,194620672491619),(308,873790146729820294),(309,873792345753075846),(310,873796743799586950),(311,124804368777350),(313,14905419600110310195234),(314,873791246241448070),(315,873793445264703622),(316,873797843311214726),(323,107214464712872),(325,2028404386284037923464322595741730),(328,1004406083547447468),(332,100066833784966),(333,126455112851590),(335,537320986753730234229943689230),(340,131951596265496),(349,16711491729),(351,139104932790453),(354,10588976081698453446681),(356,12483657899),(357,11544125578),(363,41875753086192747195645112979951534182),(365,11806461178467179749408),(367,623989184498667170528427737242),(368,710652842794202206631362822173),(376,8227896424701978992655),(387,1121524410923474974),(388,2810232853308436836260247153430833383700955167),(389,76171514118676428910682266),(390,8276094665860160089353457924046865),(399,72542633501309161520087180),(404,41210489964519336376204854528336846879),(407,139101174456496),(408,11289920813158069854226),(409,11289920815357093109778),(413,401447),(419,73450582456316567458594962),(420,1089971177462849682),(421,1089973376486105234),(422,1089973376620322962),(424,1013428126947156118),(428,1116992773347090489),(429,14020088496554242416693),(431,517249969341432039186687935647780430217282),(441,626472622208523625060424384684),(442,11437526291494759424041),(447,2535541388330389455694742132350993),(459,11806208973589042167833),(465,1116998270905163831),(468,160950341171321142648986877966),(471,52174511276858908223245567086349860904),(475,131956025942106),(476,5132066197313908507983530291339417),(478,626466576878210581934686666891),(481,1826902),(483,6936818042713188524179),(503,108862054187147),(504,564566551012904980684949651611),(525,309521583664748077786442694688),(536,80273610948675),(540,1884387),(545,12953550881),(546,14794739153262386675778),(558,1468229558448218118),(562,69823878766432928203858114),(566,8523395679932774531207),(567,8486502190684971794626),(582,2072795),(583,1486246156249423882),(585,1026942225236975816),(587,119860459298954),(593,19647258389713345988182033),(605,118211057164423),(609,108862389870731),(612,1116950986066698295),(621,106394622188582820301692960),(622,282280555275775397087943393298),(623,1116928445541441583),(626,999917329071677587),(631,1117015867454570701),(633,1089990970954121427),(634,981902380739747986),(635,1089988771796639890),(636,1089990970819895442),(637,1089990970954113170),(641,67404366654443834143146015),(643,79167991570447),(657,127008761110663),(660,27506309415048039130251290),(669,76473745596118427655225504),(678,16926990841650492131713038),(694,626472924218563573681246240962),(704,8966117539901095518355),(709,136905574195247),(714,6715326495140123959319),(716,121509726740635),(717,127558852468871),(718,9335178534809304006837),(719,999907981142663335),(731,100617260621971),(736,240187873930778806523334483997),(738,2515266406971510306941989988876316),(743,9335052420825128337562),(746,8412710713539151020189),(749,8412728729037172129949),(757,123155503587415),(758,68916963040788673358667911),(759,76170628670473784838586524),(782,1621353595046060072),(783,1982691),(784,136355079839911),(786,9335169516614865871005),(789,206716307021912),(795,62480855836544756093117255289928089632),(801,1967621539120206901572308702584854),(805,138554640236747),(812,13282160193960348811304),(821,1080992019110232232),(822,1117020816129196200),(823,9150666051479267508390),(826,851282596369686674),(827,8486502190685038903435),(828,309519768837001462063827255318),(833,13429734148749316948012),(837,9335178522163913654445),(839,131957301805228),(840,69521425964112284789309634),(847,1121530463137759433),(850,14966145114),(853,41873197185623791077024988981063008278),(864,3914968098394426103016306505924625),(871,134704335896755),(875,76171551124784806201032882),(882,1540340479873966102),(886,13724918087124272185396),(887,511805285337479959051515661745160391819330),(897,76473598022154291630325941),(898,1135043461982863572),(899,626473226892803394847127330996),(900,1117027414004367540),(901,1135041812513849524),(902,8301904115868982468750),(906,36574286156377732283760672),(914,1121520015226888345),(931,1139548710609158337),(933,6511279955996864855181091962028064),(934,9335178533709792256157),(943,14351864145614343323654),(944,122060488687755),(945,67132504457823135167063773071087501341),(946,14315123789751604543522),(947,14942159955973048975366),(948,15089733908562725388294),(949,15089887040847405711394),(950,1085473625619144864),(951,1049444278173270160),(952,3514655),(953,3547451),(954,309521584070553929409848901682),(956,73148498426729117535846543),(957,837768498281513018),(961,3350805),(963,3449113),(964,3514649),(965,3547417),(966,103),(967,871584749285408577159705583648),(968,940939013525403965817992208413),(969,3416349),(970,1013430876934185105),(971,3547421),(972,1139540462862344379),(976,136905573982361),(977,3547423),(978,14499591230488700059682),(979,14647165183078376472610),(980,14499591248083033849922),(981,122406174417886809864421391),(982,8191075032089131950227),(983,214019743157674430025922052971258104918595119113035782),(984,3383599),(985,1126021967399051459),(986,10603585566),(987,3186995),(989,15436529718),(990,36272091640008663909163026),(991,9187482946541747650607),(993,26296202859679909463449614),(995,3547447),(996,1445673074652561422),(998,3383611),(999,3416379),(1000,3039547),(1002,343044839546978005104021739617202131435551),(1005,80273610948709),(1010,3547457),(1011,3187015),(1012,2028448957264014187361744988487686),(1013,127008492830921),(1014,14647165200672710262850),(1015,3285357),(1016,14942313105852063088706),(1017,15052993570294320398402),(1018,3318091),(1021,103679292471175761033966049229284264357824293450610666512757030943),(1022,3318097),(1023,32039338462675541940060166),(1024,10469367836),(1026,711649014735487006),(1027,931039717331005828323848421448),(1028,126453636219014),(1030,3383639),(1032,284755528881373903497283764246),(1033,3514711),(1035,3383643),(1036,2842911),(1038,3514715),(1040,68915893012521213693763723),(1041,1035908187906162790),(1045,3514721),(1046,1089951383434608754),(1048,1080944184179867760),(1049,702641815480746012),(1054,2271899778577775211286597128749090),(1055,1116972981198831736),(1057,80273610948714),(1058,16711876777),(1059,3579060201952221806617),(1060,1080981567977562198),(1061,3416435),(1062,3449203),(1063,1544798451580682290),(1066,65587804796810836253736992),(1067,123708817064096),(1069,132504104575136),(1070,14631493833),(1071,76171477306276167280058568),(1074,11585118278274758623261),(1075,72846340947973834312057026),(1077,1715919842378825750),(1078,2332704912893443004169322554933273),(1080,11806208971939372072975),(1082,3383667),(1086,1026919682631098536),(1087,16980533470),(1088,1179664),(1092,23021416383934435288224577241400084791294725193759),(1097,8929264565456209346729),(1104,337590516996881706505994612448606374068255),(1107,810742502202212376),(1108,702645111263445025),(1124,186338171774934747293373585068039325027680246630006790),(1125,1026919683100868776),(1126,9150593986187641815192),(1135,299610809315886946104511815709),(1143,9335178535360402260172),(1144,1294366),(1159,10551929440923711381518),(1160,11584965138294637936671),(1162,86749614598901636551639072),(1164,837749804301860922),(1166,864771402066083904),(1167,11806208973589243494429),(1168,8191178615430451511443),(1169,1126002723126460554),(1171,963869287847886934),(1173,981864992377716826),(1175,1008886590141939808),(1176,4888330613217268276931212305760282),(1177,3383607),(1179,76169447916702588174860444),(1181,1135045111116079305),(1183,4464634531228745654297),(1184,1067475719784079514),(1185,8523413697628678111376),(1187,1896081970556502072),(1189,1135006073687965820),(1191,1121528813870399686),(1193,1089988771796639923),(1194,139103322202328),(1195,1753174),(1198,999918978607972553),(1200,122060422193353),(1201,1121531013564825817),(1202,76473782584190963208102093),(1204,9664061456),(1209,16107421726),(1210,963870386016215063),(1214,106115020095645),(1215,9187527987483609186358),(1218,344407132068865766704381797066595753000991),(1249,64684431138816591129526358),(1252,14966013999),(1254,86441553801710807428620317),(1255,1089990971155439762),(1257,1126033512673812693),(1262,16912449583),(1275,9298249001915302977622),(1304,76171477310752275358351477),(1308,1966310),(1322,3383583),(1323,1826906),(1324,1292568831210160160),(1325,19647258394216945615585302),(1326,9150666047626010296409),(1327,10551947470165694996502),(1328,5801383230797183359292692140400662),(1329,19647110820264355939139598),(1330,1126002723125698587),(1331,3449209),(1332,3088705),(1333,122059079475335),(1334,8412692696941886718105),(1335,343045836467987231050517902065183668568095),(1336,4908729397949878493747656711135264),(1337,2892063),(1338,1589788262728384526),(1339,576930535424586147048366473271),(1340,999886538786652299),(1341,1080950781651984414),(1342,2028448957264014187371642338213922),(1343,2765597333844362201865158963498706369933213727),(1344,12987052816778924843040),(1345,15503909066),(1346,74962256293719262832951494),(1347,122059415404683),(1348,1089970077414260850),(1349,8412670172346411663499),(1350,122059347943563),(1351,122059079426183),(1352,1116971880479072353),(1353,12618469225971206258775),(1354,1933488),(1355,9335119977016817238189),(1356,8855419025868775497821),(1357,2482463),(1358,86441553801713007995387935),(1359,708131022280062442320593084447),(1360,14899331143),(1361,122059079540881),(1362,14898749455),(1363,100617260572819),(1364,9335178533709792370861),(1365,75566829861467523177136274),(1366,10551947470165694996494),(1367,86441775180659589822799886),(1368,1008911880251637793),(1369,896295497529737232),(1370,6494033124652764766350),(1371,968374535870169230),(1372,127008090284179),(1373,27808651491856696255627278),(1374,564568668182714883271296229521),(1375,10551974489564368805902),(1376,76473745573571838792843370),(1377,160950341171325654495018565647),(1378,1013416029701980302),(1379,914317595439652998),(1380,123709823869088),(1381,9335178538109382574258),(1383,1013431975439237273),(1384,309521584070576447957808676896),(1385,1121520017172799521),(1386,1139513522008596634),(1387,8191322730618527359118),(1388,999887088878043281),(1389,2892097),(1390,132504104542368),(1391,3449143),(1392,1896046233139855382),(1393,309517654212968340240143351840),(1394,309521584070549411513952895005),(1395,707150362641645626),(1396,29319845736440270149992480),(1397,27808651491857247890653210),(1398,2580767),(1399,37783211917454912755327005),(1400,1134987379708313724),(1401,9298010295745849467036),(1402,9298028310144358809756),(1403,76472970819354881825177753),(1404,9335079445720152146073),(1405,9335079445721964413122),(1406,139102919434394),(1407,1094495120471548102),(1408,139103322202272),(1409,36574286084320138514333728),(1410,2629943),(1411,69292378575947752997978706248991203359),(1412,2810167),(1413,1292563883072208918),(1414,139105000005852),(1415,1139534415682822304),(1416,3449175),(1417,2810143),(1418,26599578080272879938953242),(1419,3088727),(1420,41377150546516975381548854882301378582),(1421,7896026205551691227270),(1422,9335079443522806939842),(1423,9150593984536427307062),(1424,3416445),(1425,1121529912374952103),(1426,9150593972441799458873),(1427,11548112178695171801122),(1428,999887088878043275),(1429,999901932352168075),(1430,14315123807345938333762),(1431,16779059359),(1432,9334975834338937225364),(1433,8191196629828960985235),(1434,139104933011672),(1435,16980361403),(1436,1126006022265520301),(1437,1004406083547447435),(1438,29319845722916825407553568),(1439,67103315912804819283296390),(1440,5050872178460365669648960066953369),(1441,122060220686486),(1442,87421510402190),(1443,29319808829410534100279318),(1444,16980361435),(1445,2048225),(1446,986406526632845459),(1447,3416411),(1448,2842967),(1449,9335137991417541386413),(1450,9298280537558256320614),(1451,127008492937358),(1452,1004408832326475930),(1454,139104395829424),(1455,1085473625686253728),(1456,1139543209829310624),(1457,999907979531780230),(1458,1035945575462789254),(1459,127008224501964),(1460,26599578080260235488075790),(1461,1135041812513890484),(1462,1134992872366907451),(1463,12482723887),(1464,1523770),(1465,1135044011537268916),(1466,1134992875118403645),(1467,80273610948654),(1468,116560246309013),(1469,8265123215508995563547),(1470,1135044561695826115),(1471,118211594076295),(1472,1085468126852858001),(1473,1130538209128112274),(1474,2040037),(1475,102816619372691),(1476,132505715417264),(1477,240),(1478,113),(1479,1044962120431968425),(1480,15033172015),(1481,1835104),(1482,1135030266030686301),(1483,127008492339335),(1484,16174096433),(1485,11585037196439035699226),(1486,94905289007684416478355482),(1487,11806208971939372072977),(1488,9150404794861318774800),(1489,14429569159),(1490,8191070527389791625366),(1491,1080983767000817754),(1492,1818819),(1493,1715907196183052320),(1494,5050706266383849330842322646335516),(1495,309521584070576445756839010321),(1496,138554371571884),(1497,122055925284999),(1498,8191075032089131884683),(1499,2028404384168011861222355525255174),(1500,13872496542212319518776),(1501,13872496542762679066649),(1502,9298275992726473170974),(1503,47690577789161591998040458512669343766),(1504,16175136877),(1505,9224385467731911786650),(1506,1116998267818156087),(1507,136905372336297),(1508,122056999026823),(1509,13651153631026661179442),(1510,571996609764109550677930729494),(1511,1116976274834137143),(1512,7379494858986439647366),(1513,14020088512500852293692),(1514,3121467),(1515,999887088878010503),(1516,188022327369750),(1517,74961665682618988334882871),(1518,11806461178466844147744),(1519,6957492967278382196123699555794976),(1520,1080947483117101080),(1521,1080950778497318929),(1522,1116999922856960055),(1523,963849492678582358),(1524,127008022683795),(1525,14430060745),(1526,1117027414004408500),(1527,19647258430258388293386262),(1528,7158160957197448724614),(1529,8191345281055680061587),(1530,11585073225236054728730),(1531,58336906516558436010918024),(1532,132506990731465),(1533,11807001702232020680736),(1534,1134992874514653275),(1535,1126021967331745946),(1536,1013416029702013078),(1537,999887088878010513),(1538,9335178535359059861691),(1539,564559297568703791647675449490),(1540,9187505485983650283693),(1541,9224471048768611377335),(1542,309519165923789295375412863002),(1543,133602944999571),(1544,136904835883177),(1545,1094495120404332698),(1546,68917073748282960992985282),(1547,7084252354570109820987),(1548,8412710712439907877058),(1549,9150670557827942875336),(1550,8412728726839155589314),(1551,1035947225669755014),(1552,1013431976714297501),(1553,9187505493132019597506),(1554,74962256293719262833090758),(1555,8412728729038447247554),(1556,14899962043),(1557,5903647236803349586055),(1558,13872496542762007986201),(1559,113643639274792352479641625),(1560,136903694622889),(1561,1013397337668722827),(1562,999899733328912531),(1563,60453412140099823989784715),(1564,74961702850856956909060248),(1565,477899565403894972799394144400),(1566,9224466514380846350490),(1567,9224241334398806737050),(1568,12953428128),(1569,309521584070535900715876286496),(1570,100616656593031),(1571,1013412731167121555),(1572,999917328870744214),(1573,999887088877944971),(1574,819734300642762767),(1575,9187320822454532907143),(1576,9335083948771970334876),(1577,75566829870475272254603414),(1578,10551929440923711389721),(1579,1094498968359362743),(1580,8412539550912639918227),(1581,27808651491856696322809878),(1582,9298280541963484430557),(1583,708145227711863247523851534367),(1584,1013431976714576017),(1585,1292566082363932698),(1586,122060422086854),(1587,41377150546516975381792052011294449696),(1588,138554640236685),(1589,2810231495502667975904231691603669340910878866),(1590,15101149382),(1591,136905372786864),(1592,106115489833113),(1593,2028466291749516060052333485178886),(1594,8412728726838417309849),(1595,13873036977466138624049),(1596,931027632500050764523907579929),(1597,1135039612819636445),(1598,136905372786777),(1599,10551803340134145040406),(1600,10552235715936553009183),(1601,16309272763),(1602,5756068777307792465944),(1603,1139544862452711644),(1604,72845935015996678770720913),(1605,127008023134358),(1606,12765709902292852490266),(1607,999907980135874704),(1608,14899437707),(1609,29319845736440270149648410),(1610,139103590383803),(1611,9224471048769685119159),(1612,986376289995956366),(1613,136905574113449),(1614,1396214294534086678),(1615,16926990841650492131721238),(1616,1544752266454679566),(1617,26599578134303431016497166),(1618,69521462785535140917526662),(1619,58337349238422802915295372),(1620,1085494518957400233),(1621,12987052816778924392473),(1622,106114214789265),(1623,126455716831366),(1624,139101174235293),(1625,1715924790516842528),(1626,136905372278929),(1627,15101264032),(1628,106115422724249),(1629,139101174210713),(1630,122059347976331),(1631,284753715345052483775252078606),(1632,122060488712331),(1633,1288108110657085462),(1634,9335079445720152416409),(1635,1013431976445812881),(1636,123709554942105),(1637,76473745663671322218406041),(1638,68008017916567488914604166),(1639,14899822727),(1640,5030644241240535726044349096673418),(1641,123708011675801),(1642,123709958094937),(1643,132504104698025),(1644,1950088878576943126),(1645,12765561280206010277917),(1647,299610809352780439751368302624),(1648,116009685147786),(1649,126456119574696),(1650,10551929453568162258970),(1651,999917878961684615),(1652,2515308503280075497729613917339700),(1653,132504104468625),(1654,27808651550416138681237526),(1655,9298239996914467348573),(1656,16309272795),(1658,14161469587),(1659,136904701575337),(1660,1121523315976364201),(1661,309514329630174497402702397472),(1662,1116946039875231791),(1663,1121530463808970968),(1664,1139547611231781084),(1665,104576695600647841765384221),(1666,1711502556964552764),(1667,9224493566766748197045),(1668,15100108871),(1669,1785946),(1670,1121528814205739184),(1671,2048219),(1672,37782510927659966457446429),(1673,9298140877039728304144),(1674,16175169641),(1675,41543283761114278759935602358188392587),(1676,11544125587),(1677,11437373169657520209951),(1678,1121496374787244079),(1680,14020088505352482938909),(1681,68915671624575129729958038),(1682,123709958037664),(1683,9224241334399142174874),(1684,15101296856),(1685,4464548965583463874585),(1686,127008090284242),(1687,136905372827879),(1688,12282380423),(1689,2048159),(1690,8412728724089369837728),(1691,8296213655892576140887563882840074),(1692,2810232856131423514154371470479472278078988302),(1693,4612172457219889520669),(1694,100617260769449),(1695,9187573055923462799573),(1696,123615100291544634567647238),(1697,626473226708250377472519364789),(1698,75566866831521262576779476),(1699,4503239689706928515274841466798220),(1700,1013431975707648145),(1701,8265136760399987286172),(1702,36573843362462369216593952),(1703,72846488039968136470396960),(1704,11806479223652350337056),(1705,98967590600750),(1706,8458383848191200402402953375744026),(1707,127000640020519),(1708,164713282278481511039913544070692832624646),(1709,9298140884736309698590),(1710,981886983818403975),(1711,9298239962829606625341),(1712,10551947485558790660121),(1713,117269494144196338226946082),(1714,37781330205425513064038426),(1715,299616249518986732073845473305),(1716,1292583676697788442),(1717,122407096840658888262115334),(1718,8855419025868774957083),(1719,4421872330836653025046226767724572),(1721,1121528813870399654),(1722,9335178535359059812509),(1723,12618009843415447429145),(1724,552168409207205689857069547551),(1725,36573216146123571549315086),(1726,15101296800),(1727,12617969311018800898073),(1728,12765709898993713274909),(1729,2271899778577775247328590166507564),(1730,13651113095330674655303),(1731,122105197422654854925770786),(1732,75566055066686831132631199),(1733,37887521397010097752385427063348379804),(1734,8191075032088662122631),(1735,7626953570371634206016490371997718),(1736,86749319432977109074837529),(1737,122056529404039),(1738,1080970024716599440),(1739,1035949974650273994),(1740,3039579),(1741,13873037040690272305240),(1742,1490998),(1743,16107618358),(1744,15975290212992829071374),(1745,972895731106177177),(1746,9335079443521531822237),(1747,9335178533710866383021),(1748,73148203422957272563351750),(1749,93696068076206599713513494),(1750,63140865388219903370051416335550316610),(1751,1085494518957547718),(1752,1085494518957662409),(1753,10551929453568162258958),(1754,1558361475721682970),(1755,1085473625686147217),(1756,127008291610829),(1757,115158375190626696721793111),(1758,132506990485703),(1759,8194403001458791881268203455152162),(1760,132506721984657),(1761,127005875314838),(1762,1126033512673779925),(1763,846853145309220565352855535686),(1764,1826846),(1765,132504104444049),(1766,7564079388915934544008),(1767,37783211944482009621430304),(1768,86742825904327641916506138),(1769,1085497268139008167),(1770,16779010263),(1771,65289816484907333759189128),(1772,86742825899817444212711450),(1773,68917073752785460169080992),(1774,136905372827695),(1775,13872514559911175979096),(1776,14698496142),(1777,9224462031674356187341),(1778,1013431976714576029),(1779,981904030141407378),(1780,9335178535359059763379),(1781,6369280803736230665563365718851643),(1782,123709823836320),(1783,73148535482366097423524041),(1784,138554640228553),(1785,12214255663),(1786,133603213631654),(1787,2048215),(1788,119861331779735),(1789,127005875232903),(1790,16712106073),(1791,14497276039),(1792,75264524628591470422917293),(1793,9187505488733838868674),(1794,8117414157133615882380),(1795,8523395679932774801543),(1796,9187505488733100589209),(1797,710624734567775758370862268442),(1798,106114684543121),(1799,136905372786904),(1800,11806479192865622130720),(1801,552185941915637521584260120607),(1802,11806479192865622065184),(1803,139104932921525),(1804,9335178535359059812533),(1805,1139547609687875765),(1806,14965661726),(1807,75566792796825545340256426),(1808,9224214310602556022938),(1809,132506990387373),(1810,7969754636150751019153),(1812,94905289007702009469853725),(1813,381162111102365693441758055586132855504904),(1814,10551947455322220896270),(1815,136905506881717),(1816,977399330800853170),(1817,1085497268139040913),(1818,616566985867709920896671506464),(1819,76473081513328474905436314),(1820,9335178535360200933549),(1821,9224439512026951860429),(1822,9224466514930870706330),(1823,9224493566766748229813),(1824,9335178535360469106861),(1825,106115422879917),(1826,2810197457960568382411236205814832161175625754),(1827,87421711761553),(1828,5829873742162616893457),(1829,626466576841461225469494444186),(1830,1103514961828012178),(1831,127558852821207),(1832,999910181239398539),(1833,80274080784430),(1834,1121528814004134022),(1835,76473745672681269380055234),(1836,132506990256273),(1837,122060489146507),(1838,67103352950434546278785162),(1839,1126034609567867034),(1840,5071166968674295311745459713974426),(1841,619037122183862229513085903002),(1842,103375185313602399407587400),(1843,106115489833105),(1844,15503909006),(1845,14899789839),(1846,122060489203910),(1847,1026942225639629000),(1848,9261233907786281304210),(1849,1121528813870309581),(1850,67707778714526292569571424),(1851,873796744135131270),(1852,977387234629197975),(1853,75566829861463123251609746),(1854,76171514199763214113800386),(1855,1094498968963571890),(1856,1040455772025569414),(1857,8043465016613079097377),(1858,11806208973588706598929),(1859,968376734960574611),(1860,48060409819999336426815512),(1861,127008761372838),(1862,8191340745017036750987),(1863,1040455773166420102),(1864,73148498426729117535846534),(1865,9663930383),(1867,111829918476942290041921591),(1868,1876088),(1870,11437499272096421175334),(1871,15369691238),(1872,132504104689837),(1873,127558852731046),(1874,129757943210096),(1875,127008760782983),(1876,986391685037899935),(1877,41210976767120716790848391944898527378),(1878,96718677547955175890878481),(1879,963870386017198219),(1880,873798944165191818),(1881,1089992620221554834),(1882,1135039612148326542),(1883,15503450247),(1885,15101296729),(1886,76473081513331774044299458),(1887,1049465171377447046),(1888,12617969311018801094687),(1889,106115020071065),(1890,8929034874177625145458),(1891,73148498426727470214742183),(1892,986376289995923603),(1894,87971601760391),(1896,133055739748507),(1897,810742502202261534),(1898,864790096045736000),(1899,36574286124867380446691360),(1900,7084391984856363483200),(1901,8523143442064859005063),(1903,999886538719502471),(1904,995415378779332754),(1905,8264857502583775559738),(1906,1013397337601654926),(1907,837748703112208442),(1908,8191322730618527391891),(1909,131948509667345),(1910,309521584070576447957808644128),(1911,67103315912809767085621382),(1912,37222846487516248348453008865515143308),(1913,1135026963334570077),(1914,8265136760400859725980),(1915,106115422920864),(1916,1139547611231781052),(1917,9335151511560124850348),(1918,9335178535360401997996),(1919,6494015110253986848910),(1920,6530908598401405993108),(1921,16175112368),(1923,15436333086),(1925,107),(1926,1121530463741853863),(1927,623997044361407791260415451303),(1928,123709958062113),(1930,1013431976446140561),(1931,1121528814205984944),(1934,138003810549920),(1935,8191345281055680061597),(1938,8043694749126906568850),(1939,76473561164692741804105885),(1940,34760011924705551143452694),(1941,9150404799260976144438),(1942,132503836164269),(1943,125909114495063),(1944,1117015863091470423),(1945,1117015867252736089),(1946,8080547694432385982598),(1947,67102135172563114608607318),(1948,1008889886528970839),(1949,1089973376687440038),(1950,7121294485151041167390),(1951,5132068666241372136679530912972944),(1952,68917073752778312739192985),(1953,8892199937224012447774),(1954,9335151512113102160045),(1955,9261355500028149792934),(1956,34760233285634986286137366),(1957,14430060742),(1958,131951059877985),(1959,1044958273214808153),(1960,71948988712245071390691105830720380942),(1962,75264672202539662455619765),(1963,123709756276893),(1964,564568668182836499153134264473),(1965,7969808679346547925128),(1966,616555801939071663091001532552),(1967,1013431976714297489),(1968,1008925627905581208),(1969,106114214731921),(1970,13288857742),(1971,14698463371),(1972,75263934283211826116313222),(1973,8191178615430451536019),(1974,1094475325906346131),(1975,68915413320611904489668742),(1976,7084252339176946802713),(1977,1094502817254269129),(1978,16309248159),(1979,14698463374),(1980,8191178615430451511449),(1981,139101174227101),(1982,75869024256230603103805609),(1983,106115020087453),(1984,136904768463029),(1985,1121523862846480534),(1986,114852565094406981989916701),(1988,1116991675178483832),(1989,14698004619),(1990,8191178614880360095886),(1991,846818694760842776950768074774),(1992,846824135148410040490903928854),(1993,132506654941293),(1994,9298023757610624966720),(1995,139104395591853),(1996,9039904513996642492566),(1997,8043492070650799120522),(1998,596740298017998938806875652231),(1999,118209782366361),(2000,1094478076094898346),(2003,626473226892803397595906343085),(2005,68917073748281861346967709),(2006,7896102766745155199122),(2007,124806650757288),(2008,8412557571359201657000),(2009,564559297457987292910505246854),(2010,8412526040113757872262),(2011,103367400738063698075312153),(2014,619038935314314707081465405594),(2015,68915893003520062491336849),(2016,133603213631623),(2017,8412557571358731862166),(2018,8412557571358731853959),(2020,68916963067816319242567830),(2022,103367622207080622914215958),(2026,118209782366355),(2027,8523422685585472848022),(2028,132506721984681),(2029,9298280542513910939817),(2030,132506654736553),(2031,132506654875817),(2033,9298280544163245916340),(2034,9298280542513239851177),(2035,11437499272096421175318),(2036,1139513522210095258),(2037,2031736),(2038,98967590600810),(2040,1597487),(2041,80273610948655),(2042,9799024774),(2043,1884207),(2044,230),(2045,981870484633411611),(2046,86446239585456102966550542),(2047,15436562490),(2048,139104932995265),(2049,98967590600751),(2050,1139516821147631786),(2051,9187564043226314096808),(2052,1974501),(2053,136905372475561),(2054,139104933011688),(2055,1035908187906162795),(2056,1884355),(2057,1035908187906162735),(2058,981891933634019483),(2059,136354877866031),(2060,67707889381477186628796509),(2061,14630469679),(2062,1008905284121591904),(2063,684626314707345437),(2064,711654509138894875),(2065,6862891406993494630427),(2066,7896044219949998620695),(2067,1008885483583037465),(2068,564555065922452710034360025104),(2069,139101174407328),(2071,11437373169657520111647),(2072,16241279023),(2073,16643981359),(2074,869298093987979409),(2075,8191075032088930541703),(2078,68916963067816319242567703),(2079,11806208974138932191257),(2081,16107962464),(2082,710595718614070529746301829142),(2083,41875225666782005104206695762565955729),(2084,126458870366255),(2085,19647110815760756311769105),(2086,123160268374102),(2089,16711983320),(2090,123708548309145),(2091,123708548309127),(2092,1067448230181216398),(2093,10551749296938616569873),(2094,86441553675605619815735313),(2095,1013416029702013070),(2096,7895918079570966880271),(2097,122408351372412926619615298),(2098,123315045737123898500644930),(2100,127005875183751),(2101,127008492363911),(2102,7969817686545534189703),(2103,18611402986109135305767187556520525841),(2104,986404330495336599),(2105,75566054954087493592670365),(2107,117570471193471488694116358),(2108,136905574195431),(2109,136905574064281),(2110,7895909072372517560347),(2112,68917073626653331433922705),(2114,7896075762190894997590),(2115,1013431976647196829),(2116,11437274089915626496022),(2117,87971601784967),(2118,1139547611231649980),(2119,11843327642267988451354),(2120,106114684543129),(2121,14362001455),(2122,8892357585753643434160),(2123,11584965138844997795871),(2124,76171219006822038487269570),(2125,131955757334575),(2126,616563056637872164558351892637),(2127,75264044999740254328471712),(2128,75264044999740252650471581),(2129,1013416029700972567),(2130,262474119626695491017844785186),(2131,9335178534809304211644),(2132,7896026205551489368087),(2133,69291080484382313696507512052232183839),(2134,11585037196439035723823),(2135,8892294512816187121750),(2136,7895855029176183808015),(2138,1139547611097522349),(2139,136904701452441),(2140,103916131229862),(2141,1013431976714248337),(2142,65590129361330985631858828),(2143,623979815212880184710983262357),(2144,326707630415743316579713729050961891147916),(2145,6715317470896962609180),(2148,9298276025712023183453),(2151,16107405340),(2153,13651113095329869389874),(2160,1825580289944514897476308764278790)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577496 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c016810902d1 0x1bf406f848900aa 0x211415f87230e42 0x36742e088e48213) (w 0x2954716428f8a86 0x2e7c09087dd119e 0xfce04b821b2096 0x295c0b9828f0211)) (q (w 0x17ec10d80670d36 0x35c4b4804701ae 0x16d453f41738786 0x1dac058428f919e) (w 0x251447583e90b82 0xe2425189e1145e 0xfcc0908391071a 0x16d408c40b18436))) (q (q (w 0x27b449289f911b2 0x2c610d80b11382 0x223444f88df10f1 0x5cc194828f0162) (w 0x11c10d80d70bf6 0xfb446a8d828163 0x1ce439e862905b2 0x1c8c3908b550dc2)) (q (w 0x150c2a38545098e 0x239208ccef30c16 0x4242a1860b0b6a 0x1a5c34e869b0232) (w 0x17ec52b821b01ae 0x25c7a88873105e 0x27ea08cc21b01ae 0x182c17085430212)))) (q (q (q (w 0x27a446c85b51c5a 0x3d4441785fb0232 0x42610d80d7012e 0x1a6c40085b509b5) (w 0x86c04b8f51105e 0x4662fd8d0b01ae 0x1f743f88763173d 0x29542aa8551098e)) (q (w 0x23642da8e2d0c16 0x27b449289e913f2 0x20bc08481191382 0x35c18280971ea2) (w 0x35c4b485fb0436 0x11e03380470162 0x1a0c26787fd1081 0x2c841f587390942))) (q (q (w 0x362058c79b122a 0x108c1bd8f2907ce 0x1f943e3845d0936 0x1da443987f90fe6) (w 0x10dc67641099b5a 0x336208cc433086a 0x36b4084887304ca 0x196c51341098232)) (q (w 0x33940c08109143e 0x1b84058897f0242 0x150c391872116aa 0x86c30585450a8e) (w 0x1a6c34e8697015e 0xbec17a80990136 0x18a43d7410981ae 0xdec39c811904ca))))) (q (q (q (q (w 0x25fc37083eb0242 0x86c391872116aa 0x135c06c411986ae 0x484672837b086e) (w 0x5ce2a18d9d1d82 0x108c21283570232 0x1e8c3e3880d1642 0x20bc41288270fca)) (q (w 0x1a7434b821b0212 0xbec17a80990136 0x126c639410981ae 0xdec2c6858f04ca) (w 0x2efc5a78adf02e2 0xf2a08cc79b0f3a 0x462147c75b1a3a 0xa3c0b88ce51446))) (q (q (w 0x86c391897f0242 0x26c34d869d0d2e 0x35c17d82f50132 0x150c2a38845080e) (w 0x25fa170c21b0c16 0x2114391828f1902 0xd5c0b9869d0d2e 0x1f1c4068423084a)) (q (w 0x20bc41287e50f46 0x86c084840705c2 0xbd404c809b074e 0x21f2084c0d705f6) (w 0x5ce3ad83c9152e 0x32540b9811d1195 0x5ce21d864c823b 0xaec08e42e18882)))) (q (q (q (w 0x101c70d908d0eae 0x1d6c2d685b3148e 0x1b840588db2823b 0x86c391872112fe) (w 0xbcc56f902e8163 0x4846d98a630f3a 0x2b0476242bb8436 0x16341a484d70792)) (q (w 0x2cd41478171032e 0x2c45238407057e 0x20945a7860b0a8e 0x25fc6d9879b14aa) (w 0x42414f88450e46 0x1a7434d89c9023a 0x86c06b875b0d2e 0x2c148174109815e))) (q (q (w 0xa3e1898ab4823b 0x302194c33d0521 0x42484943898112 0x151c08c410981ae) (w 0x4662da89cd0b82 0x48410d88e3143e 0x3fb42da8b18871b 0x32d4697905911ca)) (q (w 0x35c34d80911716 0x4621f4c21b14ae 0x48410d88e7144e 0x32d430f90068233) (w 0x295c1c683e90232 0x1a5c34e82f505f6 0x48406b80990136 0xe367f48d8a8233)))))) (q (q (q (q (q (w 0x4666ce80670231 0xa7c30585470161 0x2bc10d8ef3148e 0x1a6c34e86970bf6) (w 0x211468e40b181ae 0x16d42e0829f02d6 0x35c34d80b111ca 0x86c6d98a55104a)) (q (w 0x11c084811914ae 0x1a744bf87228163 0x182c2a180d70d2e 0x16d47168a55104a) (w 0x4640588977119e 0x11c08485fb0436 0x1092058c0d72126 0x46610d8109823a))) (q (q (w 0x1a6c17a82fb0992 0x137c15d411d81ae 0x7ba08ec0d7023a 0xfac3d182731ad6) (w 0x2cf41ce8399105e 0x86c2d986430c16 0x2cf46df842482d7 0x47c3af87671ac6)) (q (w 0x7c40f981850302 0x20bc3f287a31aa2 0xfa610d85b30c16 0x2c406b811d1be5) (w 0x1e741798ae08163 0x424a08ec1f314c6 0x5ca058c0d70162 0x338c13782691caa)))) (q (q (q (w 0xa3c7d88c4f0702 0x2e1c0cd8b8b196a 0x21f47de4173970a 0xffc2018b8b196a) (w 0x2e143ad81730616 0x20c4137894e85e7 0x28401a84b71046 0x32d41478fb08617)) (q (w 0xbcc2038b8b0796 0x1a5c34e830b02e6 0x2e145c380d70eb6 0x3f041378aaa82e7) (w 0x302179c75b0686 0x57c72243f3810e 0x7ac0b887fb16aa 0x319c16f44a18436))) (q (q (w 0x7ba16fc3430706 0x293448a88c90236 0x1a5c10d8d6d1abe 0x132604c809b1de6) (w 0x2d5216bc75b05ad 0x2c8439187211a0a 0x108c59e87df0a86 0xbd426482d707a6)) (q (w 0x1a7434b80af0436 0x13262fd8ef30d36 0x136e10d8d3911cd 0x86c5d689151c59) (w 0x2d540af87d48c87 0x136c16b83d30c86 0x3bcc25082df0992 0x1a7434b85fb0436))))) (q (q (q (q (w 0x57415f415f8d36 0x32d40608fc307e2 0x6c40328b8b031a 0x2e142fd81eb00ce) (w 0x35c34b869d0616 0x3ec41c6415d970e 0x5745c5818d196a 0x7ac8498a5702be)) (q (w 0x5cc5c285fb01ae 0x57603380470162 0xe0c1e9810b14b5 0x57e10d83430166) (w 0xf320b9c2ff0189 0xb1e3ad8405058e 0x9bc09780d5070d 0x1d6c0cd81971556))) (q (q (w 0x2e1c63540d58686 0x3541e583ff0806 0x280a16bc75b0686 0x34a16fcae720d2) (w 0x24d44e8830b8a92 0xc2a1c6ca3d1476 0x20fc416843104be 0x2bc212fc38d20d2)) (q (w 0x97c2d98a3f20d2 0x3b6a1c6c2df0617 0x12409780a5052e 0x66c0cb838c8863) (w 0x1a6c34e85fb074e 0x12867d88ce2871b 0x3fb2264c75b1c41 0x2e2c060828f009e)))) (q (q (q (w 0x1a94185807d0142 0x1a741c684c9170e 0xb5e2fd82d70d36 0x249a185c19b1385) (w 0x1ad4359865f1282 0x10c418584c9215e 0x1a7416b89f513e2 0x4bc42142d78d2e)) (q (w 0x16b45a9875519a2 0x1d6c5c582df04be 0x66c2038c95074e 0x3e9c5c542df832e) (w 0x1a7406a82de8617 0x187c65440d58d36 0x30c1a18b8b146e 0x75c06a84c90796))) (q (q (w 0x1a7434d82d7080e 0x302061c5fb0eb6 0x35a06ac07d0142 0x2912061c21b0186) (w 0x1a6c10d81eb00da 0x57406189f301ae 0x1a6c03380470162 0x13c05f406d81ae)) (q (w 0x100417f83bd05af 0x57e1a180b302be 0x1d6c14084050615 0x3ec42008b3a85bf) (w 0x13c060430b87e2 0x5c40af82df0616 0x17ec0d880650142 0x1b46288b8703d6))))))) (q (q (q (q (q (q (w 0x2c40ae80c30bf6 0x210a0afc067008e 0x6c634d8ff70862 0x5b40b2851b16f1) (w 0xb7e024812f1a62 0xbcc80c825f1255 0xa5443e425f970e 0x2aac1e88fe90872)) (q (w 0xb1c3ad83431bea 0x29145388a04858f 0x75c12f82c705e7 0x17ec628869d0d36) (w 0x86c06b82df170e 0x232c6c540c38186 0x57c061806c83af 0x2c4023806702ba))) (q (q (w 0x240099028808f 0x2c61b388ca80db 0x6e2061c21b0611 0x43020aec005000e) (w 0xa3c06284bd1cde 0x15e46ce8b1508b6 0x4c0b480870a86 0x3594526415f81f6)) (q (w 0x3c0dc425f933e 0x7ac0b8815f058f 0x12f42548ddc85bf 0x36747048b1508b6) (w 0xb7c08181690a86 0xbe412f8cb5051e 0x1a5c0b8809105ea 0x7ac80a8b8501ae)))) (q (q (q (w 0x38042d98a4c84bf 0x59405b8571053e 0x2e1407d815f02d2 0x267c11c8a4c82bf) (w 0x57c0dc80a1051e 0x35c34b81710f7e 0x86c12f81eb202a 0xb1e00982c682bf)) (q (w 0x57e5c281eb02be 0x200c6e889970fd9 0x11cc0f484cf07a6 0x126404484330a02) (w 0x382458a8ec10b5a 0x5a42a18d9d053e 0x2c4465a815f0206 0x2c6c12f81f10f3a))) (q (q (w 0x7ac033901502ba 0x2bc34b81710436 0x11c5c589570186 0x57e2fd8b8501ae) (w 0x266451a82391401 0x31bc7fb425f8436 0x401c41142df8626 0x240098faf001e)) (q (w 0x1241c48f5c8613 0x2152185c9d704f2 0x7840b483d30b5a 0x1403e814903be) (w 0x40c10d81eb0616 0x16b46fe8b3c8713 0x77c0f083d306d6 0x1447aa8720871b))))) (q (q (q (q (w 0x2241decf5d1c12 0xbd41c48015071a 0x35c34d821b0122 0x1f40b9438d8206) (w 0x19520b9c30b0712 0x12dc14c882304de 0x5ce0b980a1014a 0x2240f08c5d1fed)) (q (w 0x1a6c0b98015077a 0x32d416f83090206 0x97c06b869d1716 0x19c06185fb01ae) (w 0x30e0af804712ae 0x1124253807704ed 0x77c0f281050bce 0x31402482dd05ca))) (q (q (w 0x2bc20afc0870182 0x86c49589190472 0x22422583bc82e7 0x97e08181df208e) (w 0xafc1de85e512c9 0xa6680a875b058e 0xc2e31690071441 0xe340f185ad053d)) (q (w 0xa6408182bf0826 0x32d418582df0612 0x7ac2fd89851716 0x35c34e89570436) (w 0x30e061804700ce 0x104c1de85e50ea9 0x7a214cc75b0dfe 0x1994391429f86d6)))) (q (q (q (w 0xc26704845905bf 0x782185c6670e45 0x5ba1c4c1e5217e 0x78402780891c12) (w 0x5ba1c6c0fb0026 0xc24227810500aa 0x3c921f8cb851c12 0x3292200c4b31c0a)) (q (w 0x100473b84a700d6 0x39541728ce3070a 0x1a243578e011a5e 0xfc422684530116) (w 0x57480a8b8504f6 0xc2c1f8408b8bf6 0x3cea200cb851c12 0x9f467c83810d9a))) (q (q (w 0x41e4637831d055a 0x10ce0768aa68863 0x100422684311949 0x57480a8b8b0116) (w 0x10cc0dc806b1e4a 0x179a045c1eb0bf6 0xa3c5c544318a3a 0x317414f90788933)) (q (w 0xb1c0288103194a 0x126418f8cb50182 0x3c94032806b0116 0x40540ae84330372) (w 0x2e1402381eb00ce 0x41b2045c5fb0186 0x382418483f1020a 0x1a246ee429f970a)))))) (q (q (q (q (q (w 0x9ec5c580d7053e 0x4400a81728613 0x311414f41738016 0x1dbc357429f8802) (w 0x12c41c4431f8d66 0xc2414f831f095a 0x35c2fd81731716 0x116402880c8853f)) (q (w 0x7840f2810505ca 0x38243908431010e 0x9da028c5fb170a 0x17ec0af80a1006a) (w 0x411c1728c0882bf 0x144229815f01f6 0x35c2fd8173170a 0x19a44658ce280a3))) (q (q (w 0x78a0afcb85216e 0x57c22c81050a3a 0x382420b87230e42 0x97a184cb85077a) (w 0x34bc67188cb06c6 0xe242568b8b196a 0xa7c02883090112 0x19c2fd808b02e6)) (q (w 0x30c5c2804701ae 0x174408281e080a3 0x5ce08181648117 0x1224671837d02d9) (w 0x1c8437e8459216e 0x97e5c28e090e46 0x10543ad85e50d15 0xee412f8f3a853f)))) (q (q (q (w 0xa0413d8415053e 0x1c840af8e5684bf 0x2e1470482bf0e46 0x2cd41588f3a82bf) (w 0xa54652429f8e46 0xb1c14f8ccb1e76 0x1ac792815d170a 0x7ac2fd84330372)) (q (w 0x40c2098f3e82bb 0x2413442c78eb6 0x2cd414f8f3b001e 0x232c603429f970a) (w 0xd2c158900c8613 0x7840ab8383070a 0xc246228275010a 0x55e2f28b85053e))) (q (q (w 0x4c1c282af02c9 0x5740ab80fb024a 0x57c22685e5058e 0x17ec5c28ff104be) (w 0x4400a81b0853f 0x17ec06b825f0363 0x5741c6815684bf 0xa640af844d0bca)) (q (w 0x104c0f14157970a 0x6c40ab415d8206 0x14406b829f04be 0x146061804700ce) (w 0xe12061c26d17e1 0x86c7094157855e 0x2dba0afc04700a2 0x6c610d80d70a06))))) (q (q (q (q (w 0x57a12fcdd903e1 0x14602380510362 0xaea0afc23914a5 0x29543ee84df10e2) (w 0x27244c0821b153a 0x35c4ab8b6f0d36 0x46c1f58d588363 0x5ac59e8d51084a)) (q (w 0x26c04c82f50fca 0x152430583e9105e 0x26944c989a30b66 0x86c48b898d132e) (w 0x86c0af8a0a82d7 0x11cc2d884ce82bf 0x1e9c297860b1006 0xe74588882507ae))) (q (q (w 0x1e7452a8dd10732 0x297c4a48a330d56 0x86c80d81870472 0x152405786970bf6) (w 0xbe40f68d648533 0x11e46ef8dc683db 0x3504405906508e6 0x203453381ed03e2)) (q (w 0x1f743f085bb14aa 0x28341ed8e15167a 0x86c4ff8929138a 0x291a0f6c11f0a92) (w 0x86c14c81ed0472 0x7b62fd815f0d36 0x251a14cc21b0751 0x2abc14c879d083e)))) (q (q (q (w 0x1ad432b901b030e 0x15240f682ff05ea 0x2e2c0b5888902be 0x57e2fd821b01ae) (w 0x86c06b88a11391 0xe742d88a7c82d7 0x1094305850108e6 0xf5c1ea852d0a5e)) (q (w 0x374458887dd104a 0x86c52f879d14aa 0x24f451381870a92 0x10920f6c69713b2) (w 0xbf214fc75b0e96 0x1eac1608aaf1536 0x1d9413982890ebe 0xf5414f839d070a))) (q (q (w 0xa7e10d83d307ae 0x108c14c81c10fb9 0x46c14f41c18436 0x27640f6810b023e) (w 0x152434b8a27127a 0x133a0f6c1870382 0x11cc2d887ed1006 0x14b4297860b0a02)) (q (w 0x2c44412862b17b2 0x297c3ce8a5514ce 0x2c43aa42af8a92 0x20ac30585ad161a) (w 0xbe414783b50fa6 0x2c6191875b0122 0x16443158437053d 0x98c16085b10ffe)))))))) (q (q (q (q (q (q (q (w 0x299c41283b50c16 0x1e7452a87cf169e 0xc8c0588aaf0f36 0x47c08d83831702) (w 0xf4c0f682af0216 0x2bc4e481870382 0x1a6c34b821b02d6 0x3fac6bc854901ae)) (q (w 0x1a6c033815f133a 0x255c02881b101ae 0x18da033c21b008e 0x299c41290330a92) (w 0x1e7452a83d3083e 0x27240c38aaf0532 0x57c4ce806705ea 0x86c06b875b0d36))) (q (q (w 0x17fc023805112ae 0x2c21d8e80808f 0x2e4a033c44100a3 0xc647ee4047808e) (w 0x2cec698826a8163 0x22420afc75b0792 0x180c47e416ba0ba 0x11c6e441b18bf6)) (q (w 0x7063ad8e1e808f 0x7b6113822f10f1 0x23aa131c33d0795 0x4c419428fa186) (w 0x7ea14cc00f0012 0x4c41841fb8322 0x1b0a14fc00f0012 0x281215dc32b09ae)))) (q (q (q (w 0x3e5a160ca470b66 0x1bdc83c42c785ca 0x1fc18980c485f3 0x62c3b3407f813e) (w 0x55e0ab816c8317 0x26d20c4c1890315 0x2c9c1d2418b8d3a 0xc7e37b871e8633)) (q (w 0x234a023c047021d 0xb0c4884389841e 0xea617586b0871b 0x21f21dcc19b1239) (w 0x103c7d343bd85ba 0xf441fc887c8793 0x7c21f4c75b0796 0x400452243eb82ee))) (q (q (w 0x24121f8ca471482 0x3eba200c99d18be 0x86443c44178622 0x232c148441f841e) (w 0xc4419483170622 0x10c64658aaa8653 0x294c4758e291415 0xc22219c9a3148a)) (q (w 0x3e7a184c2870026 0xae2244c1331bae 0xa546e1865f02b2 0x1bec6a1875482b3) (w 0x9f414083208573 0x12ce1288cea8933 0x12de20f8e4910f5 0x2372267c20f18fd))))) (q (q (q (q (w 0x41f44c844db8416 0x103c205900289bf 0x35c5378e1c8a07 0x146e20c836b0b16) (w 0x81c2ff895701ae 0x28122b8c047048e 0x3cb42b844018802 0x400a2b8c047085e)) (q (w 0x12cc2b84579881a 0x15c602380d70a06 0xb0c04b818703e9 0x23fc44889fd0242) (w 0x7d650a8979132a 0xf4c4ab84b30ae2 0x17fc2fd860301ae 0x3b0c8014571808e))) (q (q (w 0x162c25b851a8b17 0x180c06b850312ae 0x15c418d82e50bfe 0x15c418d81f5008e) (w 0x255c02380d70c06 0x2e2c1e985fb0bfe 0x140e188858a83eb 0x26041f888df11c9)) (q (w 0x12dc34d8a05120a 0x180c214831b0a06 0x7d42fd895701ae 0x17fc02387350d42) (w 0xc4480145039726 0x146e7618247085a 0xcac3e78b071485 0x83c267805b0f36)))) (q (q (q (w 0x291c472812107ca 0x28144828981133a 0x1a6c4ea8a231272 0x180c2fd875b0a36) (w 0x140c5c985ff12ae 0x2e2c0fa804701ae 0x140e10785c083eb 0x10a228dc6971061)) (q (w 0x11c1fe8c950652 0x83c179432983ea 0x27cc482832911ca 0x400430185fb0bfe) (w 0x1a6c34e81f51972 0x1a6c50a804701ae 0x400a194cb8b01ae 0x424a2b8c3f707f2))) (q (q (w 0xca42b8842b0006 0x11c2ff80d703ea 0xca62a4850283eb 0x15c612880031091) (w 0x75e77b876d03ad 0x26022c5c697142d 0x24144728a050652 0x32ec39a85fb07e2)) (q (w 0x35c34d86970c06 0xca62ff8957008e 0x28544ca83d31735 0x1f3c18b832f0852) (w 0x17ec5bd8ce50f36 0x3d8c448820b12f2 0x180c47f8cbb11ba 0xca42c585ff13d6)))))) (q (q (q (q (q (w 0xca602381f501ae 0x10640018fdd13e1 0xc5c2178429048e 0x1a745c5827b04fa) (w 0x11c0fa80d70bfe 0xc20c41f58652 0xca62178429048e 0x1706207840b0611)) (q (w 0x27ca15cc75b0571 0x1a742e8c69b05e6 0xc4418482b90bcf 0x400425980d7096e) (w 0x170421486030bfe 0x7d42fd8cbb18a2 0x3fda2e0cb8b008e 0xc5c06b842f02b2))) (q (q (w 0x56602385c103ea 0x2e2a2e0ca731ff9 0x10aa0accb9302b2 0xc0eb46379e7a) (w 0x3b0c2bc8c708007 0x41741f289148c87 0x23644fd888d1322 0x1b8450f8dac8ce3)) (q (w 0x1c8c390865b16aa 0x182c21a84d30a86 0x2c84412858f0b1a 0x132c3cd8a55169e) (w 0x25c47281791c5a 0x19c434e869b1132 0x12cc25b86a10bfe 0x24547fe44358c06)))) (q (q (q (w 0x236c50682f107ca 0x12dc2fd84351326 0x2d0221ac6030966 0x10d40eb8ea11f62) (w 0x17ec3018643170a 0x23ac2a4837e83af 0x2c1a21ac8ed11a2 0x293c52989a307ca)) (q (w 0x163430584d70a92 0x29543e78b4f104a 0x10d40bc8e2d0f36 0x1a6c3ad8899012e) (w 0x2c844fb8dac8ce3 0x1e6c2a885552156 0xf9482e837f0646 0x22344c889f900b6))) (q (q (w 0x27ec49289c113da 0x1d6c34d867111b2 0xbc42e0878e8aa3 0x12dc2a8899313d2) (w 0x840e48a348aa3 0x12cc25b8b950006 0xf4c6aa4003970e 0x2ce3ad83430166)) (q (w 0x2cc4fb869b1b59 0x20942c6860b09fe 0x29542658b4f1642 0x23640bc81f10f36) (w 0x27e44f689c113f6 0x2234059c9e9012e 0x75c2a88b870006 0x387435084b3096e))))) (q (q (q (q (w 0x7d43018643172a 0x17ec0ac80470bfe 0x8641bf40039716 0x1b3467c8a388393) (w 0x1a5c44d41d78e3e 0x16cc84b89a486ff 0x29543e7882500c2 0x86404b81f30f36)) (q (w 0x29ec4248ba706fe 0x3cec085832303ae 0xad415683850702 0x31c421783d3062e) (w 0x17ec2ff82471972 0x1867b1827d0c06 0x2dac0ad8df5126d 0xab4391871f070a))) (q (q (w 0x75e13d827d056a 0x10bc20c900b0ae1 0x9ec13e81d70852 0x8434b855083af) (w 0x9f419482ad0702 0x3d8c25b8b9504f6 0x17ec30181d71c3a 0x2e1c05940218bfe)) (q (w 0x8444684cd0aa2 0x2e5425b8e1d03ae 0x17fc0018f6300c2 0x56402381f50bf6) (w 0xc4421440038c06 0x34428287bc8043 0x21946c087910e7a 0x1f3c5a78b21038a)))) (q (q (q (w 0x82c716879b0f26 0x2e4a023c3e5012e 0x1d52001c0d70006 0x2ce37f8061804e) (w 0x56610d8215115d 0x75e10d822d1149 0x7d60098faf0861 0x132c24f85011add)) (q (w 0x7cc52a88250c16 0x44c178888f1af6 0x244954329938a 0x3cea1bfc013001e) (w 0x10c614a8663201a 0x13fe5058b4711d5 0xf2c59d8f9b0705 0x10a421582591f7e))) (q (q (w 0x83c45145518eb6 0x8844634555842a 0x9622aac555114a 0x15c621584290636) (w 0x1a6c2fd8b471409 0x17fc30280031e66 0x22f408989f28b83 0x1a6c2ff88e50b82)) (q (w 0x170630280030f6a 0x1704338d0011715 0x170630280030aaa 0xe0432980e91f59) (w 0xab415a8a39070a 0x32fc5214689862e 0x282a345c899012e 0xae434543298652))))))) (q (q (q (q (q (q (w 0xca430280031e66 0x18140018f330e6a 0x424c3028003117a 0x1a245c583111fda) (w 0x1a6c21584290496 0x181400184110376 0xa7e514829e8573 0xae2194c3111f2d)) (q (w 0xae62e085ff0bf6 0x1a6c39a870f07e1 0xae4482468b8d2e 0x1044221869b0d16) (w 0xdfa15cc0bd0b82 0xc3c81a437f9402 0x1a2e43e90048b83 0x21e2346c89500d9))) (q (q (w 0x1a9680f88a30456 0x1aae45382210531 0xae22e0c40f0b81 0x1b8486942b98c06) (w 0x1b3682e888c8d97 0x249a378c5ff1c3a 0x17fc4fd474b8bfe 0x2954412860b0b66)) (q (w 0x17fc4c846f18de2 0xb02378c6f10ec7 0x20943b2c60b0d36 0x22123b7c58514aa) (w 0x294a3bbc1f3012e 0x3cca3bec8c50ab2 0x417402e478f8bfe 0x27ec49289c111b2)))) (q (q (q (w 0x17fc70e87631166 0x16143028b950006 0x27a202ec82f0f46 0x133a3c8c5fb0bfe) (w 0x22d44c988db0226 0x20bc3d181b10bf6 0x1e4630280030f22 0x61c82e8c5510ed)) (q (w 0x1eae04b81f28f3f 0x14943cf90250eed 0x10c41c861c8eef 0x44c3d48fcd0dde) (w 0x27945198a530996 0x16bc2d98d13118a 0x2c44412860b093e 0x1e7452a8a670f0e))) (q (q (w 0xc3788e1d0eee 0xc3c785850c0a 0x1b3447d46f18c0a 0x1ddc3da46cd8ec6) (w 0x20bc3d185ff0d9a 0xc223c7c6050006 0x2e14188807b06ce 0x27d43cfc7210e46)) (q (w 0x22340e484cd0a86 0x1d8e3b188fb13f6 0x2f823b2c5850ec9 0x1d942a1854b0f3e) (w 0x1bc43c785ff0ec6 0x243a3b1c6050006 0x6c445a89e905e2 0x20bc3d185fb0bfe))))) (q (q (q (q (w 0x38aa3b2c6050006 0x14bc22e80010082 0xc243f3834f0d3a 0xc4459687871622) (w 0x127c26585bb0f3a 0x182c0f98a070f06 0x152c08984cd061a 0x27fc44789e905e2)) (q (w 0x283450088b5138a 0x1d942fd85ff0362 0xc0dd824b0ec6 0x10a421582070c0a) (w 0x42b88b8a8003 0x33ba000c6050006 0x17ec020cd13099a 0x17fc344430d8c16))) (q (q (w 0xc000834f8852 0x65c0af40018c0a 0xdfc0afcfb10992 0x152c125830d0622) (w 0x271c45a89e90aa2 0x10a421586051402 0x279c0af894a8ae3 0x1e7c799415f946a)) (q (w 0x57c2d9860b0a86 0x57e21486050622 0x1a26462854b13f5 0x207c3d181ef060d) (w 0x42c2458689191a 0xd42358385097a 0x112c335826d052e 0x66c390870b089e)))) (q (q (q (w 0x3ccc1a0834302e2 0x2ce45ac85431e9e 0x57c24c8321061a 0x10a4215875b04b2) (w 0x42fd85ff0ae2 0x27ba0afc6050006 0x2ff42a8860b1e5e 0x17fc2b8815f0496)) (q (w 0x1814001842b0bf6 0xc6c14f415f8002 0xbc40f9429f861e 0x27a42a881130496) (w 0xc0d88a01116a 0xc1e2ff85fb0856 0x65c1c18d310289 0x1eaa264c4c9066a))) (q (q (w 0x3d0c45388950226 0x15c6188874b0612 0x7c462a809710ed 0x223482d88fa8e17) (w 0x1c2c360887a8e97 0x2ce45ac81710e96 0x96426485710642 0x132630280030eb6)) (q (w 0x22e44708d6113dd 0x132412585511202 0x10a42fd85ff060e 0x1e8c30280030856) (w 0xd3c000815f105e 0x622186050006 0x23420afd0791715 0x1745a38435055e)))))) (q (q (q (q (q (w 0x13fc30587910d2e 0x42c0af8e1d1e66 0xdac5ca838319c6 0x1814001840906c6) (w 0x1762fd85ff0002 0xc1e17282eb1529 0x1740008b850612 0x2e543c8860a869f)) (q (w 0x10d6302837f081a 0x1dec089876f14bd 0x3ccc2069085114e 0xc1c20c44c98c0a) (w 0x387479984350992 0x17ec2ff805d069e 0x17600086050006 0x170c2ac8ad11459))) (q (q (w 0x18cc4708e99192e 0xc244a588a71f5e 0x1741fb83fb07f2 0xf4c30280030eb6) (w 0x854453405d8002 0x15542048f3d081a 0x4302800300ba 0xc1e125842e80bb)) (q (w 0x402c186434f862a 0x44c53a830c886b 0x22d44f4900b0a96 0x181400181b105e2) (w 0x1b32178c5ff0bf6 0x16cc48a430d8eee 0x295441284350d12 0x21ec8058be2886b)))) (q (q (q (w 0xc1788435061a 0x406a178c5ff0c0a 0xd3c2fd82f10de2 0x17400083d307f6) (w 0xad46fa8b728003 0x3e72178c27d055a 0xe040748145000a 0x370415882b7070a)) (q (w 0x9ec18b842f04b2 0xc00085ff1716 0x2292000c05d0c0a 0x21da15bc2190456) (w 0xc3615b887b042a 0x1740008555069e 0x239a000c6050006 0xf3202ec8bf0442))) (q (q (w 0x88447044358326 0x2264c6ab114e 0x3e4c2be40018c06 0x1c8c37085190e72) (w 0x2f227fc65b20f2 0x232a000c2b90002 0x102454442b99d32 0x2da422d89428aa3)) (q (w 0x3fdc2b8c899012e 0x372c355c69b0c3e 0x33c42e187b51002 0x3102304c6091716) (w 0x2a8429746c18496 0x2443058825101a 0x20bc3d1811303e6 0x18263da86090c16))))) (q (q (q (q (w 0x3cf443d8db712e5 0x81c2aa82b7042a 0xade4ee814b0c12 0x406a304c24b1b6d) (w 0x2e5a366c2b70b66 0x104473346f18066 0x3714334857c8e17 0x13fa334d00d166a)) (q (w 0x2e2c1608a471966 0x13fe29286050d36 0x443f82b71fee 0x152c10a814b083a) (w 0x8540a584fe8ec7 0x1074000854b056e 0x28ec366881089ff 0x44c10a8a3f1406))) (q (q (w 0x1074000854b056e 0x19c43b184ff0d3a 0x26740e482ae89ff 0x1a5c5238a05148a) (w 0x415b86cd8d36 0x44c2a58215083a 0x443f82b789fe 0x25c65f4763883a)) (q (w 0xf2614083c88ecb 0x3d43b7cb1314bd 0x1074000875c8eef 0xaba3c7c7290f07) (w 0x29144ce8571015e 0x1a6c30f8ff7140a 0x85420e80010d42 0xabe3c781130a96)))) (q (q (q (w 0x13fc3b182b71716 0x10740008c82856f 0x1e0a3b1c2b709ff 0x20423c7c2b70e62) (w 0x1a6c5028a430582 0x8543b1878f0f23 0xadc59b81130a96 0x33c215bc41d0002)) (q (w 0x1b323b1c41d0002 0x1d8c5c58317178e 0xadc089854b042a 0x106412586aa8d9b) (w 0x418b842f0852 0x9f42a58215083a 0x2e2c15b86cd04f6 0x19a63938668856f))) (q (q (w 0x1aae20e800110fd 0x400415746cd856e 0xabe5c582b70d9a 0x30a43c842b789fe) (w 0x85420e8001056e 0xade15781130a96 0x3c7c1e585cf12a5 0x1b36395819f0bae)) (q (w 0x41578b37056d 0x103446c42af883a 0x2644188805b0852 0x27ec49289c113da) (w 0xc5412c42b7924e 0x9f420c842b0852 0x159c335478f84f6 0x10ca2b3c7210e3e))))))))) (q (q (q (q (q (q (q (q (w 0x29543e788251956 0x10ce3028b950f36 0x1b1c3698e310e41 0x1c7c32386da8cd7) (w 0x14e438d864c8c8f 0x14d432487228c9b 0xe0432386c50c9a 0x1952323c66b0706)) (q (w 0x1502326c37d0a6a 0x19341c286c78c92 0x1b4436487210e3e 0x10a2323c66b0c8e) (w 0x1e3a326c3110752 0x1372183c315060e 0x182c06e85530aae 0x2d3c412838d0b1a))) (q (q (w 0x1e6c52a849b0f9e 0x16cc10a8a5f18b6 0x1b045f344dd830e 0x16c15b88d913ea) (w 0xe0c19183391196 0x26444f984dd0216 0x24944e089ed13de 0x1ae410a89e913f6)) (q (w 0x106020860a80b7 0x223c442838d1131 0x1e8c3b981f3012e 0x10a21c6c041105e) (w 0x1b242b383111e5a 0x191c67183391196 0x10740008b850f06 0x15645488a5c8acf)))) (q (q (q (w 0x52c302838d0cd7 0x188c26e46db842a 0xdfc7f6894b0ef6 0x119c64746239196) (w 0x16c67183810f23 0x107400082af0ec6 0x24ec336864c8f3f 0x1b443118e8b0db6)) (q (w 0x1e7c191833906fa 0x16c2b387830d72 0x188e0858763055e 0x2d9c54184a90d65) (w 0x3dba3cfc31b0db7 0x1b04125842b0812 0x1ebe73581f28f53 0x119c74f87a90866))) (q (q (w 0x467183810c6a 0x5040858215083a 0x3a2c7fb44338272 0x188c219837d0da2) (w 0x1d8c02d85670f06 0x119c5b14433855e 0x52c302866a8acf 0x19ae05084c08c47)) (q (w 0x1b463ae86d31915 0xa6c5bf86d30eb9 0x1b461c183850da2 0x1b423decc250a7d) (w 0x1074000805b0866 0x27ca02dc763055e 0x27ec4f6899109ba 0x188c020443393d2))))) (q (q (q (q (w 0x1b460488a748c47 0x14d45e384c10082 0xe041568b230a86 0x42c20e800104f6) (w 0x1c84364875c8083 0xc8c805838d0a86 0x42c20e80010082 0x2bc426e892a8083)) (q (w 0xe363ed88431232 0x42b44d285b31325 0x1cfc3be44dd8582 0x1acc33e84dd0c16) (w 0x29543e78b21104a 0x1dc04881f30f36 0x197c1c0832310be 0xf4c0ea81cb0562))) (q (q (w 0x24ec21784290d6a 0x1e3c13f83170eba 0x107400082c90c0a 0x61c442407784f6) (w 0x7cc0f78097111e 0x188c41787a30397 0x4e4020838d00ee 0x85408584330282)) (q (w 0xc1c3b186b9055e 0x106302814b00b6 0xac415686b51715 0x320c02d8041070a) (w 0x2082020c41d0002 0x159c849405b881a 0xe4157841d0002 0xbac7368bb080ef)))) (q (q (q (w 0x370435984290c92 0x1d7439980770636 0x2e2c020841d0002 0x424a03bc38119c6) (w 0xabc7fb861f1d16 0xc1e3498a4483ab 0x7521c6c19d0b45 0x1de03b804106fa)) (q (w 0x322a0eacf8316e5 0x125454140f181e2 0x137614b8f370867 0x137414d87791745) (w 0xa6a26ec3372126 0xadc00384ed1916 0x1d7439984dd0696 0xc8c1c2841d0002))) (q (q (w 0xabc02080770706 0x187c7454007842a 0x119c74f87bc80ef 0x1e0038b8a8537) (w 0x34b46f790711505 0x119c74f8c25150a 0xa6a15bc66f0c6a 0x2f24748429b8c6a)) (q (w 0x224a2b3c3850ef2 0xac47ec462384fa 0x104003827d1e76 0x1c02086231472) (w 0x3a2c3cf8790800f 0x1e4401089268d93 0xe0c1c283350776 0x1e4474540218eba)))))) (q (q (q (q (q (w 0x1b2636489f28777 0x187c39887638d36 0xabc20e80010eba 0x12823bcc0070082) (w 0x3fda250cb851d42 0x3efc721477d8ef2 0x39c4424478f9f62 0x19241a0878f0eba)) (q (w 0x2e140ea8383070a 0x7cc12590b08f23 0x20bc1fd87a30856 0x16cc5a3860b11b2) (w 0x1eba3dec9fb13d2 0x2e54305882f0f46 0x50409c8c8f0f52 0x1cc43de84671d16))) (q (q (w 0x187c3c8810b0eba 0x10740008605170a 0x187c15b909a8f23 0x187c14d909a8f53) (w 0x107400087910f52 0x1c02082af042a 0x1e463be8a390efa 0x9f414a8f470eb9)) (q (w 0x3f6a3d7c3170852 0xac47a347bd84fa 0xc5c214875d0d6a 0x2e2c13e841d0002) (w 0x405a3c8c0410f22 0x156400387790942 0x26c3b447798f22 0x7bc0f98181030a)))) (q (q (q (w 0x21cc26287a30fe6 0x27d433f85b30e72 0x27044f689f313d2 0x36a20c0c9fb124a) (w 0x13162338d2d0a26 0xa5c324878f16c5 0x60408583850706 0x1d743708731098a)) (q (w 0x45c287230e42 0x119c29f4181883a 0x60479987a9098b 0x52c20e80010c0a) (w 0x150c0038041042a 0xabc3c885570aa6 0x1e3bc8a390ef2 0xa5467b80771e65))) (q (q (w 0x1df451c85430c0a 0x52c0208791000e 0xa1c0048fb2800f 0x1ca43b14041801e) (w 0x1074000861f0eba 0x1ab43a340778d56 0x10a41b387550eb2 0x1dc7fb41818816)) (q (w 0x160a003c2af000e 0x1de29e854108fe 0x1c22003c0071715 0x78a157cbed1f32) (w 0x459b424b8496 0xab47d84553883a 0x32541978383070a 0x191c3ae455787fa))))) (q (q (q (q (w 0x1e00387b48c8f 0x2fc2250c7bd0941 0x1034184467f8026 0x3b0c03646ad9d86) (w 0x1b610c841f112a 0x28140e484b31131 0x33c445e899d148e 0x1074000869b1716)) (q (w 0xba41904763800e 0x91c02d84268ed3 0x1d2e26f874a80b7 0x2dcc0ea836b1cf1) (w 0x1de632d90790e46 0x291444c8baf11c9 0x1a6c4ee899d1486 0x12cc3bc86430efb))) (q (q (w 0x1d8c31180070052 0x2e143568c708ec7 0x1d8e3b18b8a8d5b 0x4cc7cf86d30a79) (w 0x1e3c67e90928f1f 0x43ae80070052 0x1d8c2a18e0f083a 0x1e00380288f1f)) (q (w 0x14f402a84e10911 0x12260998e071b62 0x26443cd87cf1739 0x27cc46c89fb09be) (w 0x122481985490e96 0x1c2598643096e 0x1e3c311861f0e66 0x1074000875d1c1e)))) (q (q (q (w 0x2de2244c7630a86 0x3e7c29e81690a2a 0x12245c544df8266 0x190e34e88ba8913) (w 0x91c35682b5085d 0x3cea3a5cec316e6 0x3fda3b1cce31d8e 0x1a244c7b50912)) (q (w 0x1e3e244841118e2 0xa62355c6ab0911 0x23842058791862a 0x107c215842f1882) (w 0xfc220fc207041e 0xfc639a86a10d36 0x1ea663f8a5f11b5 0xfc624483f11715))) (q (q (w 0x1ca434d82f30d91 0xfc4387878f0eba 0x4244861f0c6a 0x3fdc5c586ab083a) (w 0x1ed43c78489083e 0x320c3bc903287e3 0x41f880071716 0x13fc1f8441f883a)) (q (w 0xfc42508a388913 0x107e20f8489202e 0x12cc3d781330041 0x1a6c5c582f313e6) (w 0x32e464187830e62 0x1c3c1f8841d0002 0x8631a8007083e 0xbce14a82b50c9d))))))) (q (q (q (q (q (q (w 0x3fda14cc8e10531 0x32e425b40218042 0x107e1f880070042 0x10bc1fb83f90f21) (w 0xfe665c88e10856 0x84103841f041e 0xfc42a983f1000e 0x1bd42be40078f6a)) (q (w 0x383c83c86471be2 0x232c22b80768043 0x4fc1c183390da6 0x193436986c687e3) (w 0x4fc1f88383070a 0x15e421543f18eba 0x1c20fc2351efe 0x129483744899fbe))) (q (q (w 0x1cfc26983b3059e 0xf9466d817d038e 0x1e5c3b988171642 0x288c4728899140a) (w 0x209c4ce8a4713aa 0x1a6c849882f104a 0x12243528b950c16 0x3ccc3ae872d0d42)) (q (w 0x840038fdf07e2 0x86302841d0002 0x3fda167c3172005 0x14d42be40218042) (w 0x37c40ea83f18a32 0x383c32d9079129e 0x3ccc3be41d58c3e 0x75400387af083e)))) (q (q (q (w 0x1814010841d0002 0x1374276834a883f 0xe1429287af1916 0x1ccc20f813f0706) (w 0x1074000875d000e 0x27d2010cff70042 0x27ca20fc8bf0a96 0x64459444899e72)) (q (w 0x22b42a5899089bb 0x860108b8a89ff 0x80c0c880350185 0x3dac09f8b4303fe) (w 0x15e6330857c8aa7 0x10bc323c31b1715 0x860038021047e 0x3ac2326c09f1d19))) (q (q (w 0x3632355c0c3052e 0xab421746c78276 0x55c02a46ad8d5a 0x1ab4579415782da) (w 0x55c2bd842b085e 0xce459f84470896 0xe0c1c280350186 0x7fc101806b181e)) (q (w 0x5a20abc23b0256 0xd94223844b0af6 0xd406185530696 0x7fc101806b0706) (w 0x8ec3a58f6b0256 0x10bc0178af286cb 0x8ec0ab83650856 0x4ac10180a70256))))) (q (q (q (q (w 0x430280210476 0x1372010c007083a 0xea42164157846a 0x2fa459f43658622) (w 0x68c49043a980d6 0x154e2068b5e8347 0x80a356c19103fd 0xea609f81ff0752)) (q (w 0x8120eac1d50941 0xa5c7538387078a 0x75410385d0852f 0x1cc464186350476) (w 0x8420e80010eba 0xe1e00382350c0a 0xd0422b84f900ed 0x1cc475083831fae))) (q (q (w 0x7541c3813f0eba 0x840038c830476 0x1de302841d0002 0x4521c3c4a70b31) (w 0x1cbc60541158c06 0x13e61b88594878b 0x38fa14fc315053d 0x1cb46ea45958e5e)) (q (w 0x17462fb8f5e8b33 0xf22364c5f518c1 0x8cc5da43c9a002 0x19362fe864c8da7) (w 0x30ea1e3c0e9078d 0x9f47f2474b8502 0x1ee333807a8efb 0x3e9a333d0010f79)))) (q (q (q (w 0x1cac38347838502 0x1e3e314883c8e0f 0xa2a3c8c2452101 0x91455e426584ca) (w 0x128e10b84a28517 0x3982128c25107f1 0x17d484e43f997fe 0x1efe1418e008f7b)) (q (w 0xa6a366c4070d99 0x2e14787429b8bfe 0xade2ff82b68fab 0x2b5a377c62b0ddd) (w 0x1f6e11d87d98c02 0x1d2a386c2430e19 0x1cb4629474b846a 0x10c613e84308fbf))) (q (q (w 0x1efa3f6cf032129 0x83c5a347bf8626 0x1fe61138d108fef 0x128214bc75b052d) (w 0x20420eac1d50ef2 0x2a241bf89270216 0xfdc0ff86a5172a 0x1cc430283c107f6)) (q (w 0x3ccc215842f0636 0x320c3d7875d03aa 0x10740008605000e 0x75601080770eda) (w 0x7fc14b81a5167d 0x10aa14bc13f1d0e 0x75409581ff0782 0x1d7430f8077052e)))))) (q (q (q (q (q (w 0x400380211906 0x345a010cff7083a 0x4d4135407780de 0x845c541d58276) (w 0x36541fb8f7c8043 0x1aaa14bc42b085e 0x9b41e843c1801e 0x2484019807703aa)) (q (w 0x6a45ff820103fe 0xb8c43e40778e62 0x756465868a8353 0x10740008b490bcd) (w 0x1c11a82070042 0x10bc20582ce85c7 0xb3e5c5842b0652 0xf02171c02105c6))) (q (q (w 0xb8a1e0c28718b2 0x10a2171c0210ce2 0xb8a1e8c40b0932 0x8420e800110fe) (w 0x3c6078834a85c7 0x18847558ef50a7d 0xe1462c83c10302 0x8d409f83830652)) (q (w 0x21fc3d78b490476 0x3fdc3ae87470c5e 0x107400086051716 0x60600382e30042) (w 0xab43ae87430851 0x2cdc0788f0d0ec6 0xf4409f83850706 0x60443f823f2002)))) (q (q (q (w 0xb8c010841d0002 0xd459f40f1800e 0x7fc101806b186a 0xb8c0788181827e) (w 0x3c620e8001000e 0xd2e12182e39722 0x187c7fb85711179 0x1a6c48283c18d36)) (q (w 0xf442a7802887a3 0x95481983d1a126 0xd2c10382e304ae 0x12860cf8d268933) (w 0x15c644f854f10ed 0x16e45b48d091575 0x26742a78113012e 0x291c4f98905140a))) (q (q (w 0x291445e88e51132 0x81c34d8cf11906 0x95c12784990696 0x12621a5c2e304aa) (w 0x11a1a5c34b10fe 0x31f41e040478b72 0x1c945c5890513e6 0x95c1038ff70d36)) (q (w 0xf0617182430696 0x26745028177008d 0x291c48288e51132 0x1c3c1b8869b19e2) (w 0xf046418257049e 0x11e1a582e30486 0x11a1a5c43f0da9 0x1aaa023c3c110fe))))) (q (q (q (q (w 0x188c6ca43c1986a 0x179e369892e8933 0x15fa14bc2970eb9 0x19c630b86239a4a) (w 0x11c14b468b8bde 0x1aae09d8ecc852f 0x11c14b84991471 0x126634b8a48852f)) (q (w 0x1dc21583fb0d15 0x10ba392c2e3008e 0x7747728743816e 0x3dfc34547798256) (w 0xa1c36983c08d17 0x16e446843c18832 0x1a2c1e047fb9326 0x1de43928cad1472))) (q (q (w 0x10ac21782e5052e 0x146a1e0c04705c6 0x1b1c1e0864d0346 0xa7a0d1c047052e) (w 0x428c2c642978d2e 0x21a440688171f9a 0x249c2dc84d717a6 0x252c4538f8906fe)) (q (w 0xfec1fb82991512 0x15214fc42b07a6 0x774772802b0ef2 0x77656e812b159e) (w 0x2b743b68077053d 0x11c215407783ba 0x9a43288822853f 0x415c242847f001e)))) (q (q (q (w 0x1a7465b867108a2 0x3ebc14384191ed6 0x10bc17281dd15ba 0xa7c0ee868b008e) (w 0xb8c02381a300ee 0x32dc5c486228783 0x19c42428c7a8a37 0x106414286170c2a)) (q (w 0x10ac21782e5210e 0x68c03b83c103ba 0x21e203bc04705c6 0x321445241a38422) (w 0x241c10488e683bb 0x42ec2e48f408783 0x194620484268c47 0x3cf4463821d07a1))) (q (q (w 0x2b7403b88a510f6 0x68a345cb8b008e 0xf440d1c1dd0412 0x146a1e8c68b00ee) (w 0x245b1451b8636 0x32dc338845108fe 0x1a2e28d85530812 0x146c34583d11489)) (q (w 0x1dc078829f1722 0x1a6c5c5804715ba 0x2b741fb8fec80ef 0xf46215842f05ca) (w 0x16b422d886b0e79 0x277437186151a6a 0x150c085828507a6 0x4bc02a816f0ade)))))))) (q (q (q (q (q (q (w 0x10641b48acf005e 0x10bc1728b9307a2 0x1a6c215909301e2 0x1dc259804715ba) (w 0xbe34d8a431716 0x173439e8dbb06fd 0x32dc2a186150b5a 0x4214544894b1462)) (q (w 0x29121e8c3d31d86 0xb945c983d1005e 0x1a6c03b842b085e 0x11c0788b8b15ba) (w 0x24007867e805f 0xfdc17882870572 0x1de1728b850e1e 0xbc613e82b516e5))) (q (q (w 0xd8c1b5807b0e3d 0x2dcc32d876287a3 0x1dc1788b8b07a2 0x11c017842b085e) (w 0x19c2017c047059e 0xb3e61c861712ba 0xbc64f9854f1179 0xb9431090b91fd9)) (q (w 0x34943f68c7b1a6a 0x28946f88cb70c2a 0x1a6c5c88ff713ae 0x3c414f8b8b15ba) (w 0xbe017887f008e 0x35a023c34104d9 0x15244ca429f805e 0x1a6451f44199322)))) (q (q (q (w 0x136c47f451b948e 0x182a25bc4b71122 0x1a6447244db8b66 0x1a64502467f91c6) (w 0xf0445f468b9406 0x1c9610488dc8783 0x3a2c14d82b1056d 0x1cb42d0429b9c9e)) (q (w 0x5dc1d842b189d6 0x82447442b787ca 0x37ec1d445a19182 0x1d8e20482968753) (w 0x287226fc56509bd 0x2d5a3b6c96b01e2 0x119c63647798122 0xb8c06b47fd8916))) (q (q (w 0xeea401c24305c7 0x16e47c243bb8c3e 0xb8c12b83ba9017 0x3fe414f88039006) (w 0x2d3c3fe858e9043 0x33ac1dd48238f36 0xa7c7fc88210752 0xc6c3f643a99716)) (q (w 0x172484c43bb8c2a 0x25c71648218b8e 0x20c64c988d1110a 0x207464584d119b5) (w 0x27f45ca8e290fa6 0x26543b688dd142a 0x3c409f8243046a 0x1e7c0b5481d81ae))))) (q (q (q (q (w 0x27f471487d30ee2 0x1db447f88dd142a 0x81c06b80f1132a 0x1ff4575416b903a) (w 0xb0c1f290210b72 0x231c486890511fa 0x5e441147fd91ea 0x264c3fd88d11062)) (q (w 0x1fbc3dc47fb934a 0x12941b083310d06 0x3dc39f873d057a 0x16e41d981c7038a) (w 0x239445e83e5056e 0x236a07bc69b148e 0x3dc5068a05173a 0x1e4c3e78b211ff6))) (q (q (w 0x3de3fd8ffd0f36 0x95412b87790ffa 0x1ae4350837102d6 0x5ae40e820701ae) (w 0x3c40b5824f1721 0x12dc82e416b81ae 0x1f4c3b8879f1122 0x237450a89fd1c52)) (q (w 0x3c44ca876d11fe 0x68c07b41c581ae 0x137c67587790ffa 0x1ae43508371038a) (w 0x3de678816b01ae 0x3dc2a9897d2005 0x33c406b816b0302 0xea47fc8c831fbe)))) (q (q (q (w 0x338a07bcb8b053e 0x87443d416b9a7a 0x6060d181dd118e 0x268a0d1c5e10c29) (w 0x21fc40141c58832 0x3dc7fc80d7005e 0xa1c57d8dec838f 0x71c8158b61203a)) (q (w 0x1ebc06b80f1005e 0x1d1c32e862f10fe 0x3fe45c580f70eba 0x3de1a08fd4805f) (w 0x23da0e3c315084d 0x221a0ebc15903ae 0x8b445641dd8456 0x8cc490429f9316))) (q (q (w 0xaf62d98d2a8467 0x20421b0c19d07f1 0x65c1dc43a98b6a 0x3b6447b820f11a6) (w 0x117c57e84588773 0x6840c9883287f3 0x137e0ee88ae894b 0x1d1e07d824502c9)) (q (w 0x14a21c4c38911ed 0x1db625f848b1542 0x1aa635486a71a99 0xe24113821b118d) (w 0x1de62eb85a48713 0x1e4e4da821b1205 0x65c3d7c21b1009 0x24723dcc3890772)))))) (q (q (q (q (w 0x1cbc61e47af8f5e 0x1fbe1188f788fa7 0x1fee4da8699136d 0x266a3fecd9114bd) (w 0x12a460d48038d3a 0x319425c844d08aa 0x20761cf8c2c88ab 0x37a2411ccf51d21)) (q (w 0xf641d9483186ce 0x20fe1f28ad0907b 0x212607680ef0dbd 0x2156117822d10ed) (w 0xee40d282270949 0xe240cd87b88773 0x129639487788337 0x7b44698225110d))) (q (q (w 0x240410d89b283db 0x40639481008ef3 0x345a3dcc1a714f1 0x14e20d6c00d035a) (w 0x1d8229cc43f0876 0x18bc32548698152 0x9bc745485f90be 0x21ae2338ab91cba)) (q (w 0x1cea438c4ed17e5 0x1f445fa487d9756 0x10f42488c1c8fa3 0x224e24a81ac9113) (w 0x2d9a27cc4f92151 0x32da450ca83094e 0x88c43b48bb983a 0x235609e8d8c9193)))) (q (q (q (w 0x237e10f822910f1 0x19ba464c8c91145 0x9bc75b826904ea 0xb9c047466f9d6e) (w 0x5a047c0c1018e 0x14e423249118452 0x402473e446595fe 0x193c1568bc68a73)) (q (w 0x39ea48ad0070cb6 0x2466220843f002a 0x2812083c0e5020d 0x237c46443b7876e) (w 0x237e1d1896e9193 0xde01b80330a7d 0x248610b820d10f1 0x2064492c1870b19))) (q (q (w 0x409c47f492794be 0x26da186c30d116e 0x26b2495ca150436 0x226249ac88f045e) (w 0x24ac4824937845e 0x23f410688da9257 0x22bc10488f69277 0x84c451493d91a6)) (q (w 0x251e74189ac9287 0x252e4db822d1179 0x254e02783150191 0x28524aec2131351) (w 0x1bdc67f4937926e 0x12cb 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1004403328727646255),(1,15034212505),(3,869295344000442415),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(16,1135013221251162159),(19,9187577550176570228888),(20,10200932376),(23,136354341593271),(24,557134074335985921978352648332),(26,12282093703),(27,999917878961627271),(30,1044962122311057576),(32,1026919682631073959),(33,693282995252667918627511648273),(35,7158178974346951868550),(38,65289410570967669760229511),(40,127008761209014),(45,68915892953972218776461451),(46,8855139800492855271457),(48,626473226929705883598476247192),(51,15503745206),(54,477896845173195353846318374943),(59,76171513983568989845381297),(60,703177750375228977241928114187),(61,1121528814004265138),(63,8892109854235140694155),(69,66196547657538609962229900),(71,61661120461090940959932552),(73,309519770017737215563647942678),(78,163421989087055435124835434502),(88,132506654679185),(89,626473226929615806106625810584),(94,12885426223),(97,873798942822842502),(101,5132068672589708609348208655040669),(102,4564091872694453267553924000710688),(105,156547503123621811077211596800598703620128),(106,720662261773983880),(107,46),(108,282270278373146871828672757766),(111,65289816489413132611166344),(120,106115153797167),(122,12618090910408166268950),(123,118210050842771),(128,76473708765689470978318541),(131,954879131560116373),(132,215421213946507966182341214239),(135,1572928),(138,13490184327),(140,240186664156269352916145717279),(142,160949132097927575430135726094),(167,136904701657289),(171,999905230819926155),(172,864774697848676383),(174,76472675473257231524511897),(175,16712106215),(177,26296202859679909463449626),(179,65289410570967669760229521),(181,126456119574705),(185,6678442016945168629896),(186,1121528813870096557),(189,136905372827849),(192,711654513233231905),(196,122407096840672632358789126),(197,126456722620463),(198,139104395567249),(205,58035339135439730027274273),(209,1139534415682338973),(212,1067478468093370536),(214,619043167846117597221368586379),(215,878304192523108507),(216,14966013982),(217,981886983952629915),(218,64080595611984007657504902),(222,12618090910408166268998),(224,73148240181321486027882666),(226,9150593984536695742522),(227,869298093518225553),(228,309514329630174494103362068497),(229,708167595791243854139286085654),(234,76472970675220451356410024),(235,864778000075071521),(238,7084198295981418356761),(246,864776900026572833),(250,619043470298928926162072993960),(253,5866771764703841624203),(281,67102135213101559642742929),(284,37782289463144991374442527),(293,66498041368780108440174737),(296,869297542688546844),(301,156546838408199490898281799091337990258720),(303,160950038497076826678363373582),(304,8043744286519219970071),(305,9224466514930870689946),(306,247607957310063223079140941863),(307,194620672491619),(308,873790146729820294),(309,873792345753075846),(310,873796743799586950),(311,124804368777350),(313,14905419600110310195234),(314,873791246241448070),(315,873793445264703622),(316,873797843311214726),(323,107214464712872),(325,68917073752772812697968785),(327,9150404801458388541468),(328,1004406083547447468),(331,869293696008462383),(332,810742502202245148),(333,9150675063626660593879),(335,7084387477404552478753),(340,131951596265496),(343,74962440810696296556298390),(344,8966117539901095993546),(347,11585118260681968443421),(348,810746350761476216),(349,111829881506892948957519927),(350,37783396411922195417628697),(351,139104932790453),(352,1135026959979126877),(354,10588976081698453446681),(355,139104395698349),(356,12483657899),(357,11544125578),(359,74961702850859156536295576),(363,53198971783200660266270860),(365,11806461178467179749408),(367,136905372664009),(368,15571148995),(369,15033966775),(376,963853891262038105),(377,1040455771018895529),(380,1121529914053157045),(387,16643981425),(388,1026921332435419304),(389,136905372663977),(390,1008893188151312417),(396,2434136759790973803798492227059736),(399,136905507012789),(404,139104395731117),(407,139101174456496),(408,11289920813158069854226),(409,11289920815357093109778),(413,401447),(419,73450582456316567458594962),(420,1089971177462849682),(421,1126034063570518211),(422,1089973376620322962),(423,106114214764689),(424,1013428126947156118),(428,1116992773347090489),(429,14020088496554242416693),(431,517249969341432039186687935647780430217282),(432,619038936605748939422052884619),(434,1085495066498539680),(441,626472622208523625060424384684),(442,11437526291494759424041),(447,981883686357368922),(451,14832722075),(452,864778000343506977),(454,67103500542408132071235723),(459,11806208973589042167833),(465,1116998270905163831),(468,284755528844466903997535723542),(471,52174511276858908223245567086349860904),(475,16107913306),(476,58035339139943329654644769),(477,596755109204238371904216629393),(478,1026919682966642856),(480,8855148809893817745441),(481,1826902),(482,1099011913835569335),(483,846779545826812051),(484,9335178534260957520045),(488,1121528811051475125),(500,564568062649862405480688976026),(501,10551803340134145040398),(503,108862054187147),(504,74054971570132142487961751),(505,6383294111765278867592),(508,626466576730762747728172171418),(512,708167595791306957865349406752),(523,8892353066758370107560),(524,8265105217604838694970),(525,309521583664748077786442694688),(527,8855401009271242760281),(536,9335174024610325127337),(537,127008291610763),(538,9224218816400468467869),(540,1884387),(545,12953550881),(546,14794739153262386675778),(554,9150670554528871039174),(558,1468229558448218118),(562,4929197530902468817515855537144012),(566,8523395679932774531207),(567,8486502190684971794626),(580,1008923974476578905),(582,2072795),(583,1486246156249423882),(585,1026942225236975816),(587,119860459298954),(588,133057014022191),(592,9224358431288592842909),(593,2398346971400487747601),(594,9335052420824926757018),(601,132504104411281),(603,1008893188419747873),(605,118211057164423),(609,108862389870731),(610,1040453574210543766),(612,54408008319310178454085665),(615,10551974491763392094230),(621,12987070831177367224352),(622,999887088878067851),(623,7084234350619175419937),(626,999917329071677587),(631,1117015867454570701),(633,1089990970954121427),(634,981902380739747986),(635,1089988771796639890),(636,7896026205551489114135),(637,1089990970954113170),(639,7896044216647773003834),(641,29319808829440772280672285),(643,79167991570447),(653,16913318012),(657,127008761110663),(660,27506309415048039130251290),(668,9298280541962209165506),(669,76473745596118427655225504),(678,16926990841650492131713038),(680,73147133381172415805235314),(681,1085473624679514269),(682,711654513232846881),(683,9334921798841735151766),(691,73148498588860355603251346),(694,626472924218563573681246240962),(696,9150269686874108518416),(700,616564568016516616730908983448),(704,8966117539901095518355),(709,131956428505135),(714,1121529911972421813),(716,16309248215),(717,127558852468871),(718,9335178534809304006837),(719,999907981142663335),(720,8928926776787827171359),(731,100617260621971),(736,1139516820207952017),(738,2515266406971510306941989988876316),(743,9335052420825128337562),(744,123709823377553),(746,8412710713539151020189),(749,8412728729037172129949),(755,554664238849610735929219137632),(757,123155503587415),(758,68916963040788673358667911),(759,76170628670473784838586524),(772,1085473625686122641),(782,1621353595046060072),(783,1982691),(784,136355079839911),(785,564568668182827491953879490705),(786,9335169516614865871005),(789,206716307021912),(795,7121199905160819875870),(801,126454038126616),(803,12953460881),(805,138554640236747),(806,986376289995858059),(808,869294245697290397),(812,13282160193960348811304),(819,1121529364297031849),(820,626472924476808986263375126680),(821,122059079426187),(822,1117020816129196200),(823,74962256293700566638542986),(824,74961702850856956573515928),(826,851282596369686674),(827,8486502190685038903435),(828,309519768837001462063827255318),(831,15436316700),(833,13429734148749316948012),(836,9298122867041077305433),(837,15436824666),(838,810742502202146832),(839,131957301805228),(840,69521425964112284789309634),(847,1121530463137759433),(850,702645114417979425),(852,4464621020978478514208),(853,100616052662407),(854,8191075032089131925643),(864,106114483200145),(867,8191178615430451437703),(868,123709823656081),(869,13651694059681800183858),(870,76473487314676498885468317),(871,134704335896755),(872,1589849285690908694),(873,999886538987937931),(875,76171551124784806201032882),(877,1085494518420791472),(882,1540340479873966102),(886,13724918087124272185396),(887,62476231120297846563851675032787419202),(888,127008492413063),(897,76473598022154291630325941),(898,1135043461982863572),(899,76473708765686720051503284),(900,1117027414004367540),(901,139101174210705),(902,1013416029701955726),(906,36574286156377732283760672),(914,8264843959342521901081),(929,869282698744684681),(931,5792966772361025167496),(933,7121258451406152687760),(934,9335178533709792256157),(943,14351864145614343323654),(944,122060488687755),(945,7121294490098776285231),(946,2332702436106670014641409597054993),(947,14942159955973048975366),(948,1080994214576455824),(949,15089887040847405711394),(950,67100622273804803150331930),(951,12654876294568583880726),(952,3514655),(953,3547451),(954,309521584070553929409848901682),(955,284753715345052498618726211606),(956,1031429878388105249),(957,837768498281513018),(958,1135044011537260713),(961,76473782579687914745594029),(963,3449113),(964,3514649),(965,3547417),(966,103),(967,277331515939561726010775109666),(968,8412728714190879137937),(969,8486367051903113371681),(970,1013430876934185105),(971,3547421),(972,1139540462862344379),(975,8892371094903123878033),(976,136905573982361),(977,3547423),(978,14499591230488700059682),(979,14647165183078376472610),(980,86446239585456102966550550),(981,10551749296938616537105),(982,8191075032089131950227),(983,58034269170230913495998497),(984,3383599),(985,1126021967399051459),(986,10603585566),(987,3186995),(988,999919524471029899),(989,15436529718),(990,75264044999739702894657693),(991,9187564032778806075537),(993,26296202859679909463449614),(995,3547447),(996,1445673074652561422),(998,3383611),(999,3416379),(1000,13688002049638943612954),(1001,1094477526070542490),(1002,76171514204273412018692263),(1004,968361891486441614),(1005,968380033428299918),(1007,8966144560948835467414),(1010,3547457),(1011,3187015),(1012,2028448957264014187361744988487686),(1013,127008492830921),(1014,1085489020795371696),(1015,8191178614880561479833),(1016,14942313105852063088706),(1017,15052993570294320398402),(1018,3318091),(1019,3579078226246335963158),(1020,4612122915974116999197),(1021,15436611648),(1022,40045447769914318439661676736358326294),(1023,32039338462675541940060166),(1024,10469367836),(1025,126456319918127),(1026,711649014735487006),(1027,931039717331005828323848421448),(1028,126453636219014),(1029,114852565094406981922807837),(1030,3383639),(1032,284755528881373903497283764246),(1033,3514711),(1035,3383643),(1036,2842911),(1038,13872496542762008059929),(1040,623994626103886146435678953666),(1041,73148498539320759702175878),(1045,3514721),(1046,1089951383434608754),(1048,1139548159443640499),(1049,702641815480746012),(1054,11584848044703789326362),(1055,2535600816706162261670368614023197),(1057,80273610948714),(1058,16711876777),(1059,3579060201952221806617),(1060,1126033512673271955),(1061,3416435),(1062,3449203),(1063,1544798451580682290),(1066,684626314707607585),(1067,123708817064096),(1069,132504104575136),(1070,14631493833),(1071,9298276038363789746376),(1074,11585118278274758623261),(1075,72846340947973834312057026),(1076,122060488827019),(1077,69823657410009291912462470),(1078,2332704912893443004169322554933273),(1080,8191345281056015605907),(1082,3383667),(1086,37783211994006760236449824),(1087,16980533470),(1088,1179664),(1092,8412728727938801524939),(1097,75566792949965527004438667),(1104,127008425853143),(1107,810742502202212376),(1108,702645111263445025),(1117,8412728725738905682080),(1124,702645114417717281),(1125,1026919683100868776),(1126,9150593986187641815192),(1130,8191322730618527293575),(1135,9150449851754151936057),(1143,9335178535360402260172),(1144,1294366),(1159,10551929440923711381518),(1160,44131105699797613446176793),(1162,1121528813870399670),(1164,1126033510593151158),(1166,864771402066083904),(1167,11806208973589243494429),(1168,702640711069343775),(1169,1126002723126460554),(1170,12765561280206010277919),(1171,27808651527885493341773846),(1173,1008911880251326497),(1175,1008886590141939808),(1176,4888330613217268276931212305760282),(1177,3383607),(1178,8043645186437167136801),(1179,1008885488482263073),(1181,8043492070646436339745),(1182,7084261378817700397089),(1183,4464634531228745654297),(1184,1067475719784079514),(1185,5756068733877083168796),(1187,8043645190835213647905),(1189,864774698453180449),(1191,1121528813870399686),(1193,7121204408760111603852),(1194,139103322202328),(1195,1753174),(1198,878307482668359705),(1200,122060422193353),(1201,1121531013564825817),(1202,9187573055923462799541),(1209,16107421726),(1210,963870386016215063),(1214,106115020095645),(1254,86441553801710807428620317),(1255,1089990971155439762),(1257,1126033512673812693),(1262,16912449583),(1308,1966310),(1322,3383583),(1324,1292568831210160160),(1327,10551947470165694996502),(1328,5801383230797183359292692140400662),(1330,1126002723125698587),(1331,3449209),(1332,3088705),(1333,122059079475335),(1334,8412692696941886718105),(1337,2892063),(1339,576930535424586147048366473271),(1340,999886538786652299),(1344,12987052816778924843040),(1345,15503909066),(1347,122059415404683),(1348,1089970077414260850),(1349,8412670172346411663499),(1350,122059347943563),(1351,122059079426183),(1353,12618469225971206258775),(1356,8855419025868775497821),(1358,86441553801713007995387935),(1359,708131022280062442320593084447),(1361,122059079540881),(1362,14898749455),(1364,9335178533709792370861),(1365,75566829861467523177136274),(1366,10551947470165694996494),(1368,1008911880251637793),(1369,896295497529737232),(1371,968374535870169230),(1373,27808651491856696255627278),(1375,10551974489564368805902),(1377,160950341171325654495018565647),(1378,1013416029701980302),(1379,914317595439652998),(1380,123709823869088),(1381,9335178538109382574258),(1383,1013431975439237273),(1384,309521584070576447957808676896),(1385,1121520017172799521),(1386,1139513522008596634),(1388,999887088878043281),(1389,2892097),(1390,132504104542368),(1391,3449143),(1393,309517654212968340240143351840),(1394,309521584070549411513952895005),(1396,29319845736440270149992480),(1398,2580767),(1399,37783211917454912755327005),(1402,9298028310144358809756),(1403,76472970819354881825177753),(1404,9335079445720152146073),(1405,9335079445721964413122),(1408,139103322202272),(1409,36574286084320138514333728),(1410,2629943),(1412,2810167),(1413,1292563883072208918),(1415,1139534415682822304),(1416,3449175),(1417,2810143),(1418,26599578080272879938953242),(1419,3088727),(1422,9335079443522806939842),(1423,9150593984536427307062),(1424,3416445),(1425,1121529912374952103),(1426,9150593972441799458873),(1429,999901932352168075),(1430,14315123807345938333762),(1431,16779059359),(1432,9334975834338937225364),(1433,8191196629828960985235),(1434,139104933011672),(1435,16980361403),(1436,1126006022265520301),(1437,1004406083547447435),(1438,29319845722916825407553568),(1441,122060220686486),(1442,87421510402190),(1444,16980361435),(1445,2048225),(1446,986406526632845459),(1447,3416411),(1448,2842967),(1451,127008492937358),(1454,139104395829424),(1456,1139543209829310624),(1457,999907979531780230),(1458,1035945575462789254),(1459,127008224501964),(1460,26599578080260235488075790),(1462,1134992872366907451),(1463,12482723887),(1464,1523770),(1465,1135044011537268916),(1466,1134992875118403645),(1467,80273610948654),(1469,8265123215508995563547),(1470,1135044561695826115),(1473,1130538209128112274),(1474,2040037),(1475,102816619372691),(1477,240),(1478,113),(1479,1044962120431968425),(1480,15033172015),(1481,1835104),(1482,1135030266030686301),(1483,127008492339335),(1484,16174096433),(1487,11806208971939372072977),(1488,9150404794861318774800),(1490,8191070527389791625366),(1492,1818819),(1496,138554371571884),(1497,122055925284999),(1499,2028404384168011861222355525255174),(1500,13872496542212319518776),(1501,13872496542762679066649),(1502,9298275992726473170974),(1504,16175136877),(1505,9224385467731911786650),(1506,1116998267818156087),(1507,136905372336297),(1509,13651153631026661179442),(1510,571996609764109550677930729494),(1511,1116976274834137143),(1512,7379494858986439647366),(1513,14020088512500852293692),(1514,3121467),(1515,999887088878010503),(1517,74961665682618988334882871),(1518,11806461178466844147744),(1519,6957492967278382196123699555794976),(1522,1116999922856960055),(1524,127008022683795),(1525,14430060745),(1526,1117027414004408500),(1527,19647258430258388293386262),(1530,11585073225236054728730),(1531,58336906516558436010918024),(1532,132506990731465),(1533,11807001702232020680736),(1535,1126021967331745946),(1536,1013416029702013078),(1537,999887088878010513),(1538,9335178535359059861691),(1542,309519165923789295375412863002),(1543,133602944999571),(1544,136904835883177),(1545,1094495120404332698),(1546,68917073748282960992985282),(1547,7084252354570109820987),(1548,8412710712439907877058),(1549,9150670557827942875336),(1550,8412728726839155589314),(1551,1035947225669755014),(1552,1013431976714297501),(1553,9187505493132019597506),(1555,8412728729038447247554),(1557,5903647236803349586055),(1558,13872496542762007986201),(1559,113643639274792352479641625),(1560,136903694622889),(1561,1013397337668722827),(1562,999899733328912531),(1563,60453412140099823989784715),(1567,9224241334398806737050),(1568,12953428128),(1569,309521584070535900715876286496),(1571,1013412731167121555),(1572,999917328870744214),(1573,999887088877944971),(1574,819734300642762767),(1578,10551929440923711389721),(1579,1094498968359362743),(1581,27808651491856696322809878),(1582,9298280541963484430557),(1584,1013431976714576017),(1585,1292566082363932698),(1586,122060422086854),(1588,138554640236685),(1590,15101149382),(1591,136905372786864),(1592,106115489833113),(1594,8412728726838417309849),(1595,13873036977466138624049),(1596,931027632500050764523907579929),(1597,1135039612819636445),(1599,10551803340134145040406),(1601,16309272763),(1603,1139544862452711644),(1604,72845935015996678770720913),(1605,127008023134358),(1606,12765709902292852490266),(1607,999907980135874704),(1608,14899437707),(1609,29319845736440270149648410),(1610,139103590383803),(1612,986376289995956366),(1613,136905574113449),(1614,1396214294534086678),(1615,16926990841650492131721238),(1616,1544752266454679566),(1617,26599578134303431016497166),(1619,58337349238422802915295372),(1620,1085494518957400233),(1622,106114214789265),(1623,126455716831366),(1624,139101174235293),(1626,136905372278929),(1627,15101264032),(1628,106115422724249),(1629,139101174210713),(1630,122059347976331),(1631,284753715345052483775252078606),(1632,122060488712331),(1633,1288108110657085462),(1634,9335079445720152416409),(1635,1013431976445812881),(1636,123709554942105),(1638,68008017916567488914604166),(1639,14899822727),(1641,123708011675801),(1642,123709958094937),(1643,132504104698025),(1645,12765561280206010277917),(1647,299610809352780439751368302624),(1648,116009685147786),(1649,126456119574696),(1650,10551929453568162258970),(1651,999917878961684615),(1652,2515308503280075497729613917339700),(1653,132504104468625),(1654,27808651550416138681237526),(1656,16309272795),(1658,14161469587),(1659,136904701575337),(1660,1121523315976364201),(1661,309514329630174497402702397472),(1663,1121530463808970968),(1664,1139547611231781084),(1665,104576695600647841765384221),(1667,9224493566766748197045),(1669,1785946),(1670,1121528814205739184),(1671,2048219),(1673,9298140877039728304144),(1674,16175169641),(1676,11544125587),(1677,11437373169657520209951),(1680,14020088505352482938909),(1681,68915671624575129729958038),(1682,123709958037664),(1684,15101296856),(1686,127008090284242),(1687,136905372827879),(1688,12282380423),(1689,2048159),(1690,8412728724089369837728),(1691,8296213655892576140887563882840074),(1693,4612172457219889520669),(1695,9187573055923462799573),(1696,123615100291544634567647238),(1698,75566866831521262576779476),(1699,4503239689706928515274841466798220),(1700,1013431975707648145),(1701,8265136760399987286172),(1703,72846488039968136470396960),(1705,98967590600750),(1706,8458383848191200402402953375744026),(1707,127000640020519),(1709,9298140884736309698590),(1710,981886983818403975),(1713,117269494144196338226946082),(1715,299616249518986732073845473305),(1716,1292583676697788442),(1721,1121528813870399654),(1722,9335178535359059812509),(1723,12618009843415447429145),(1725,36573216146123571549315086),(1726,15101296800),(1727,12617969311018800898073),(1728,12765709898993713274909),(1730,13651113095330674655303),(1731,122105197422654854925770786),(1732,75566055066686831132631199),(1735,7626953570371634206016490371997718),(1736,86749319432977109074837529),(1737,122056529404039),(1738,1080970024716599440),(1739,1035949974650273994),(1740,3039579),(1741,13873037040690272305240),(1742,1490998),(1743,16107618358),(1744,15975290212992829071374),(1745,972895731106177177),(1746,9335079443521531822237),(1747,9335178533710866383021),(1748,73148203422957272563351750),(1749,93696068076206599713513494),(1750,63140865388219903370051416335550316610),(1751,1085494518957547718),(1753,10551929453568162258958),(1754,1558361475721682970),(1755,1085473625686147217),(1756,127008291610829),(1758,132506990485703),(1762,1126033512673779925),(1764,1826846),(1765,132504104444049),(1766,7564079388915934544008),(1767,37783211944482009621430304),(1768,86742825904327641916506138),(1769,1085497268139008167),(1773,68917073752785460169080992),(1776,14698496142),(1777,9224462031674356187341),(1778,1013431976714576029),(1779,981904030141407378),(1781,6369280803736230665563365718851643),(1782,123709823836320),(1784,138554640228553),(1785,12214255663),(1787,2048215),(1788,119861331779735),(1789,127005875232903),(1791,14497276039),(1793,9187505488733838868674),(1794,8117414157133615882380),(1796,9187505488733100589209),(1797,710624734567775758370862268442),(1798,106114684543121),(1799,136905372786904),(1800,11806479192865622130720),(1802,11806479192865622065184),(1803,139104932921525),(1804,9335178535359059812533),(1805,1139547609687875765),(1807,75566792796825545340256426),(1809,132506990387373),(1810,7969754636150751019153),(1815,136905506881717),(1817,1085497268139040913),(1818,616566985867709920896671506464),(1819,76473081513328474905436314),(1820,9335178535360200933549),(1821,9224439512026951860429),(1822,9224466514930870706330),(1824,9335178535360469106861),(1827,87421711761553),(1829,626466576841461225469494444186),(1830,1103514961828012178),(1831,127558852821207),(1832,999910181239398539),(1833,80274080784430),(1836,132506990256273),(1837,122060489146507),(1839,1126034609567867034),(1841,619037122183862229513085903002),(1842,103375185313602399407587400),(1844,15503909006),(1845,14899789839),(1847,1026942225639629000),(1849,1121528813870309581),(1850,67707778714526292569571424),(1851,873796744135131270),(1855,1094498968963571890),(1856,1040455772025569414),(1858,11806208973588706598929),(1859,968376734960574611),(1860,48060409819999336426815512),(1861,127008761372838),(1863,1040455773166420102),(1864,73148498426729117535846534),(1865,9663930383),(1867,111829918476942290041921591),(1868,1876088),(1870,11437499272096421175334),(1872,132504104689837),(1873,127558852731046),(1874,129757943210096),(1875,127008760782983),(1876,986391685037899935),(1878,96718677547955175890878481),(1879,963870386017198219),(1880,873798944165191818),(1881,1089992620221554834),(1882,1135039612148326542),(1883,15503450247),(1885,15101296729),(1886,76473081513331774044299458),(1887,1049465171377447046),(1888,12617969311018801094687),(1889,106115020071065),(1892,986376289995923603),(1894,87971601760391),(1896,133055739748507),(1897,810742502202261534),(1898,864790096045736000),(1899,36574286124867380446691360),(1903,999886538719502471),(1904,995415378779332754),(1905,8264857502583775559738),(1907,837748703112208442),(1908,8191322730618527391891),(1909,131948509667345),(1910,309521584070576447957808644128),(1911,67103315912809767085621382),(1912,37222846487516248348453008865515143308),(1916,1139547611231781052),(1917,9335151511560124850348),(1918,9335178535360401997996),(1919,6494015110253986848910),(1920,6530908598401405993108),(1923,15436333086),(1925,107),(1928,123709958062113),(1930,1013431976446140561),(1931,1121528814205984944),(1934,138003810549920),(1939,76473561164692741804105885),(1941,9150404799260976144438),(1942,132503836164269),(1944,1117015863091470423),(1945,1117015867252736089),(1946,8080547694432385982598),(1952,68917073752778312739192985),(1954,9335151512113102160045),(1956,34760233285634986286137366),(1957,14430060742),(1958,131951059877985),(1963,123709756276893),(1964,564568668182836499153134264473),(1965,7969808679346547925128),(1966,616555801939071663091001532552),(1968,1008925627905581208),(1969,106114214731921),(1970,13288857742),(1971,14698463371),(1972,75263934283211826116313222),(1973,8191178615430451536019),(1974,1094475325906346131),(1976,7084252339176946802713),(1977,1094502817254269129),(1978,16309248159),(1979,14698463374),(1981,139101174227101),(1984,136904768463029),(1985,1121523862846480534),(1989,14698004619),(1990,8191178614880360095886),(1991,846818694760842776950768074774),(1992,846824135148410040490903928854),(1994,9298023757610624966720),(1995,139104395591853),(1999,118209782366361),(2000,1094478076094898346),(2005,68917073748281861346967709),(2007,124806650757288),(2010,8412526040113757872262),(2011,103367400738063698075312153),(2016,133603213631623),(2018,8412557571358731853959),(2020,68916963067816319242567830),(2022,103367622207080622914215958),(2027,8523422685585472848022),(2029,9298280542513910939817),(2030,132506654736553),(2031,132506654875817),(2033,9298280544163245916340),(2035,11437499272096421175318),(2037,2031736),(2038,98967590600810),(2041,80273610948655),(2042,9799024774),(2043,1884207),(2044,230),(2045,981870484633411611),(2047,15436562490),(2048,139104932995265),(2051,9187564043226314096808),(2052,1974501),(2054,139104933011688),(2055,1035908187906162795),(2056,1884355),(2057,1035908187906162735),(2061,14630469679),(2062,1008905284121591904),(2064,711654509138894875),(2065,6862891406993494630427),(2069,139101174407328),(2072,16241279023),(2073,16643981359),(2075,8191075032088930541703),(2078,68916963067816319242567703),(2079,11806208974138932191257),(2081,16107962464),(2082,710595718614070529746301829142),(2083,41875225666782005104206695762565955729),(2084,126458870366255),(2085,19647110815760756311769105),(2086,123160268374102),(2089,16711983320),(2090,123708548309145),(2095,1013416029702013070),(2096,7895918079570966880271),(2097,122408351372412926619615298),(2098,123315045737123898500644930),(2101,127008492363911),(2105,75566054954087493592670365),(2107,117570471193471488694116358),(2108,136905574195431),(2109,136905574064281),(2115,1013431976647196829),(2116,11437274089915626496022),(2117,87971601784967),(2118,1139547611231649980),(2119,11843327642267988451354),(2120,106114684543129),(2121,14362001455),(2127,75264044999740254328471712),(2128,75264044999740252650471581),(2130,262474119626695491017844785186),(2131,9335178534809304211644),(2138,1139547611097522349),(2139,136904701452441),(2140,103916131229862),(2141,1013431976714248337),(2142,65590129361330985631858828),(2148,9298276025712023183453),(2151,16107405340),(2153,13651113095329869389874),(2160,1825580289944514897476308764278790)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577496 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x215445b82291121 0x25a63b983ae90ab 0x10ba4b5c97d2039 0x8344a1497f9862) (w 0x9fc317803c9287 0x252c50a403d8c5a 0x237410688fe9297 0x7ba1c4c389135e)) (q (w 0x11346a549859616 0x215426f89ae889b 0x2636105801689bf 0x10924c8c56115f5) (w 0x1a4c4cf499986b2 0x87c463499b933a 0x24f649e8943114a 0x26fa4a1c5650c2d))) (q (q (w 0x31724e0c8ed041a 0x65c13549c3a012 0x1c67d08e3d00e2 0x65e2f98fab0c2d) (w 0x21ea135c2410c2d 0x248649088c70446 0x202e4058bd510c9 0x41e432d86871fc5)) (q (w 0x11041a548659e2e 0x25d427c88f28697 0x2716589853089f3 0x18b457d8c2305bd) (w 0x17642ee85cb1a8a 0xb7e39386f30696 0x414c38e866515f5 0x1bcc1a582df0ac6)))) (q (q (q (w 0x6bc5ff42df8e4e 0x7bc52f9022835f 0x2236830888c8c5b 0x3652145c28b11d1) (w 0x8ec3ed816d0e86 0x7823a1c56b025a 0x2446d049c780fa 0x124c6c084bf103e)) (q (w 0xe6c3b5449389a2 0x27262fb826a8737 0x19524e8c5ef186d 0x1f2474249d98c3e) (w 0x17cc4a147c982ee 0x17fc0a08ce693c3 0x27962ff84c08283 0x512072c0e503cd))) (q (q (w 0x1fa24f3c005001a 0x1fa206dc50101b6 0x322a285c50b019e 0x1bf467f44ed89da) (w 0x34bc1748c6e8fd3 0x13162ff84c485d3 0x4340a880cf03dd 0x7fc0c7882c819f)) (q (w 0x20b2086c1fb1dbe 0x2272051c0a3013e 0x89c474822f021a 0x86c484822d1182) (w 0x1b4c416410d840e 0x227408681230252 0x8bc48488c111d2 0x43610d822d044e))))) (q (q (q (q (w 0x20b20fdc20709b9 0x28ea4f6c1290246 0x36dc524869520d6 0x74c5fb8a8893df) (w 0x27bc0e9c40d0812 0x28c4168201005a 0x227408689bb040e 0x7ec4f688c10456)) (q (w 0x27bc0738e4693df 0x27b4460822b113a 0x303452141fb83f6 0x2a24215840b14a2) (w 0x314187831512ce 0x1944d084b31492 0x27c1008171034a 0x894460889d13da))) (q (q (w 0x81c0fd88e90442 0x2a220d2c10d1376 0x40c05f86c1062a 0xc6c24c415582aa) (w 0x13c02d41fb9376 0x1ac4b381fb017e 0x23044dd8a2d00fa 0x9440dc405b913a)) (q (w 0x1c2c38240bf8b0a 0x67c1a6836f0a32 0x3d740b780bf1412 0x74c4ef83151512) (w 0x23a40e78089010e 0xb40e980c1084e 0x16c4168033025e 0x227446089bb01ce)))) (q (q (q (w 0x3bfc544405b91d2 0x2fe04384270812 0x23a4302870b208d 0x3a4128834c839f) (w 0x73c2eb870506de 0x3d6c003824b0a2e 0x2a2408184091eba 0x2fc18a80bb12ce)) (q (w 0x23a44ef80870112 0x2a2418a82d6800f 0x5540ef840d0812 0x329a003c8e9000e) (w 0x2d418a8a890206 0x16c00386c1085e 0x83c460889d11d2 0x69448482150432))) (q (q (w 0x1e08689bb040e 0x1b0408189531511 0x77c027855080b7 0x16e360805b02ca) (w 0x764043c1c71511 0x194454440b58206 0x2d40b2804f0176 0x227447486c100b6)) (q (w 0x7fc4848219041e 0x1c08689bb040e 0x13c7618a8880b7 0x40c043404f82ca) (w 0x23a4360804f03a2 0x81c10c820f113a 0x16c003810d1376 0x63c055882c809f)))))) (q (q (q (q (q (w 0x2272043c20300d6 0x21c4748225014e 0x16c02789090406 0x80a027c007040e) (w 0x23a40ff818f0146 0x8ac1108909113a 0x1c02788c1042a 0x1a5c4b34007840e)) (q (w 0x1c30a8a18809f 0x1fb430a405b840e 0x13e0278a48810f 0x28641038f150776) (w 0x1fb2051c9df000e 0x130c41640b5862e 0x2d4544874b022a 0x154c02d85db08fe))) (q (q (w 0x277c5168b8d1492 0x24240038a19040e 0x2304051889d0422 0x1c50c82070c2e) (w 0x39a4757866e8147 0x277c01786951476 0x12bc01840b58d42 0x2b1405a8c23094e)) (q (w 0x29c65b86c90e1a 0x286410389df145a 0x22742d08909000e 0x230405188e9043a) (w 0xc46758a488063 0x28c474821d113a 0x592018c2071182 0x12fc02a80a913da)))) (q (q (q (w 0x242421583692116 0xc5c44e8a890416 0x23a4359831b0622 0x31d42ed8e6f095a) (w 0x277c51686170c2a 0x1c50c8207159e 0x1852018c04f0062 0x4154484404f9eb2)) (q (w 0x88c47485db042e 0x1c50c89df145a 0x28e44e80311376 0x27b403290bd196d) (w 0x81c05382010406 0x2d605180071432 0x2d4484820d0515 0x1c50c89df145a))) (q (q (w 0x28e05180311376 0x1f845338d150e31 0x16e051805a816b 0x176c135847f1545) (w 0x1c50c89df145a 0x8a444e82131212 0x16c460821f11d2 0x24242e880311376)) (q (w 0x22740038a190426 0x26ec02d88c10452 0x330c25f40078062 0x16e11d81fe8063) (w 0xf12051c0f51359 0x84445740bf89a2 0x1b8c58b8c2c821b 0x1cc40d641559f9a))))) (q (q (q (q (w 0x2fe37080be834b 0x2472000c001135d 0x284a0d6c13d026e 0x5dc0b141c78d32) (w 0x1f4474b41cf8656 0x74e40c859083a3 0x7665d48ebd18c9 0x1ad434286650d21)) (q (w 0x7ee5d486b318de 0x9460bc81d31399 0x3960cc80e50b49 0x1d616580750349) (w 0xeca0d2c65b05c1 0x237a135c2d905a2 0xcac1bd428b86b2 0xb5e6cc858c85a3))) (q (q (w 0xb660088015002d 0x1efa03ac0750591 0xb263438f270dfa 0xd360c381d31559) (w 0x24342814f0369 0x34bc7d78013001e 0x33dc31986ff05d2 0x33fc3f4865b05c2)) (q (w 0xa46148875c836b 0x6d47fc42e18e56 0x1ea43168992836b 0xece09d838486df) (w 0x31521ddc54f1afd 0x108453284998426 0x84c3ad87e50f46 0x15463978e3c8a33)))) (q (q (q (w 0x5922d0c5f50005 0x2be2328c04b025e 0x17dc001466f847a 0x1a5639890728d23) (w 0x2bec34cc575198d 0x16d42c746c9a176 0x13e124804e8b1f 0x1abc17f86570e29)) (q (w 0x29c7b247058d66 0x165c07784f48e17 0x1c4474b45978a22 0x1f1c0908ec11fce) (w 0x206c4268b11103e 0x129c25c471189ae 0x1d2e2fd84b88e2b 0x1ea62a285470fe5))) (q (q (w 0x1efe3ee885918f1 0x163a3e8cc1d1a51 0x21c30b458f82fa 0xb4c1ae8bb6810f) (w 0x33c0a882a70036 0xa9e0f98153084a 0xd7626384cb1659 0x12fc260847f1cdd)) (q (w 0x15cc3308722898f 0xa9e15384208ae7 0x32da3f4c93b1359 0x16e44724819898e) (w 0x98447e481b948e 0x262a130c1bd0a5e 0x376a40fc9a30722 0x15d665b85f50aea))))))) (q (q (q (q (q (q (w 0x2b92311c5f50c45 0x29144728a43041a 0x28144db8a47120a 0x834475482d8d36) (w 0x1cbc36f484d937a 0x8e419f8493133a 0x210c0098645041a 0x28144db8a47120a)) (q (w 0x12e4058831318f6 0x20045c5869b1fee 0x15d417f8af9105a 0x15dc34c87910c46) (w 0x2942fa90bb196e 0x12fc05380d70142 0xcfe32385750bea 0x28520acc159135d))) (q (q (w 0x1dc21741c7838e 0x2bb415b40778856 0x15d65848fe68927 0x180c64846238a5e) (w 0x1e464e281ee8c8b 0x2320b3c24502cd 0x101c21a408d848a 0x5a42438c18886b)) (q (w 0x20346bb480182ca 0x4844e28db2905b 0x158c83d8144913b 0x213e427852c9183) (w 0x22dc47f821302b1 0x125c25e415983ae 0x26aa46fc45303af 0x35cc7fc40a38146)))) (q (q (q (w 0x23a61be83430c3e 0x2e2a20fc41f142d 0x230439048e991d2 0x1de63bc8a109183) (w 0x242600185ff0289 0x242249dc53516c9 0x3f5c3ea49098bea 0xd0c4658fdb070a)) (q (w 0x256a3eac8e9066a 0x845c948a99152 0xf245c5495381ae 0x254e4a9875b0686) (w 0x335c2ab88e906e5 0xd0c1fe8c951196 0x162a2abc953066a 0x256e06b85570042))) (q (q (w 0x335c80e80f11aa5 0x256e4a9833512b6 0x27ac4fe8b950ee9 0x1dd650e86010bfa) (w 0x2e545bd8d672099 0x17ec50c8a1b13fa 0x286445b877511fe 0xd0c19180211436)) (q (w 0x35c1fd83d30aae 0x1f523bac95b0006 0x155c3ba870f1d32 0x3c45bb455792a6) (w 0x2ce459d83c7125e 0x155c69883830eb6 0x35c01090488eeb 0xff41fb8309052a))))) (q (q (q (q (w 0xe043ad8b390eea 0x3c44af40218aae 0x37da010c0211422 0x164c6a243098eb6) (w 0x155e3ad89d30daa 0x6c44f4890f1169 0x249a0d8c5fb0bfe 0x267a2c9c4d70b66)) (q (w 0x6944ed46d585d2 0x243e08b852e8eeb 0xff403b49538a96 0x124c63f40778856) (w 0x230401a8bb28927 0xd6074802f1706 0x3da2460c23f1805 0x24ec260495b8486))) (q (q (w 0x10aa1d9c3b303f2 0xc4415c493ba172 0x412249dc93b085e 0x199449d83b3006a) (w 0x2e0c83c87210e3e 0x1c3c1c0838501d2 0x2e2c3ae802f01e2 0xd9c83c8566806b)) (q (w 0x3c61be83370672 0xcde0a2853516c5 0x7e409f8eb50af9 0xcde0ad895b066e) (w 0x4d4056864b097d 0x41e43808337001a 0x5ac03d80391c1e 0x1ee18d80f10706)))) (q (q (q (w 0xd8c1b5907919c5 0x3ed203dc07b0852 0xe0c671803902ea 0xe479682b88073) (w 0xe65c2870f0852 0x2e1401c83110081 0x1ec1e8842a8073 0x35c01a802f0072)) (q (w 0x15c444640359716 0x2f1c0174039812e 0xd65c58035062e 0x2c3c30a896115f5) (w 0xba03dd009196e 0xd65c580352002 0xd601a85f505c5 0x3c61c088e90709))) (q (q (w 0x2c8c641860d0041 0x2e2c75080f100ee 0x56c1f842b9806a 0x41e44a78df112b6) (w 0x5ac30f83c71c1e 0x199c7da83f70852 0x1f547e283830572 0x1dc80080f11d42)) (q (w 0xbc5c58035170a 0xbc2fa8020805f 0xd0c1c14021806a 0xd60558204805f) (w 0x1de22784e11c95 0x2d8a0adc6310351 0x82c443416b8cd6 0x6a649088d311ee)))))) (q (q (q (q (q (w 0xac215cc5fb1981 0x1cac60242b18bf2 0xcde395843485c7 0x155a19cc5f910e1) (w 0x174c08043098612 0xd8e2fd87b88203 0x29e2119c18f0465 0x17ec434437d8c06)) (q (w 0xf1e11887ac8767 0x36221e8c00b1011 0x180c01a43f18bfa 0x10d62fd8892806b) (w 0xcfa038c72f00e1 0x17d403d433f84a6 0x1de22b807680f7 0x306a22bd00918f5))) (q (q (w 0x2ea42374557a012 0x172c410446f8cee 0x15c62ff886a8acf 0x1f221fcc43b07f1) (w 0x7ac01c460d841a 0x5ae002816a8073 0x98206dc43701b5 0x180c25f42618a4a)) (q (w 0x441e84437814e 0xfc639883f087a3 0x242221ac7310869 0x17e403b46678c06) (w 0x19de140886480ef 0x7c2232c5f908c9 0x1c0604b830514b2 0x1eb62fe81951749)))) (q (q (q (w 0x1b623dccbdf0a59 0xff41e582e30b2e 0x1f262a48ed68b2f 0xb8a31ec63d08b9) (w 0x3a9c73447d58dc2 0x102c2ce48219d1e 0xff464a81d48b3b 0xa7e14f899483ab)) (q (w 0x1c962aa8725116d 0x193a432c8311195 0x1d4232fc65f1ba6 0xab41c247519c72) (w 0x21ae001830c90d3 0x292a40fc81f12d9 0x21c64c189b90722 0x3402435c6c110d5))) (q (q (w 0x3842175d08d05d6 0x49c3a3488d8722 0x224e0b88db48e8f 0x2db446883ed1349) (w 0x23143df8a4c91d3 0x169c75985aa9213 0x24ee76184b69243 0xf6c571494f861a)) (q (w 0x20de3f3883692b7 0x13a1b0c49506c1 0x14c06f495fa012 0x37e28b886680a7) (w 0x23744d782231121 0xac10141ed83da 0x2faa015c2070252 0x22ea433c45f150e))))) (q (q (q (q (w 0x1d1422b49a19a92 0x37c70747458d5e 0xcac40549bb8cb6 0x273626b893e9017) (w 0x5447c898d1065 0x2bea4c6c00b0022 0x9f413f8c7500a6 0x14e2ee85d90bc2)) (q (w 0x26dc4c08bdd1489 0x277e1c8870493a7 0x27b60bc902111a1 0x27be4d489b315f5) (w 0x178447088d715f5 0x3fec4f6899293e3 0xa1e7b1828693db 0x27de44c820b11c9))) (q (q (w 0x2fe2500cd6903dd 0x8344d44a038d0e 0x153c3df4a0991ae 0x22d41c789ac9433) (w 0x3c614a80f0943f 0x26b4505881d1169 0x834473429593d2 0x1cac5a5481d920e)) (q (w 0x11743f3877e9443 0x14141a9804501f2 0x3743c3815102a6 0x153c0f98d7b0f3a) (w 0x7c3c38152808b 0x15340f980450f3a 0x7e1ca854f0222 0x2a0c260806f0ae1)))) (q (q (q (w 0x2d4466d40459bfe 0x1fba037c4d701ea 0x8bc44f40dd8d22 0x36ac29643539436) (w 0x429a22ec80d1266 0x105a282c7270bc6 0x87c46e44179fbe 0x25e40b188fe8fdf)) (q (w 0x28ae23d850a9453 0xdf2516c5db1841 0xfdc1314a319922 0x221c027810c84c7) (w 0x13a086c9b31352 0x85c43b888b112a 0x6a4558810d0426 0x135c3888924821b))) (q (q (w 0x17f481b8c988e23 0x1a4c4db4925832a 0x406b4a359372 0x2a3c01085f50003) (w 0x1fea51bc021123a 0x8448e8a3708d6 0x81c355815888d7 0x9347ab4a378042)) (q (w 0x241424c88bc9477 0x217c25f4a3f93e6 0x19b42428cb690bf 0x81c3558ab08cdb) (w 0xcc5d94a438042 0x148c7e0861e9493 0x242a528c0d71fee 0x293c50588c31f6e)))))))) (q (q (q (q (q (q (q (w 0x20343df48c393f2 0x166c32d8b8a949f 0x295e2538cce8b37 0x33c2378c5fb0de1) (w 0x166c7fb4a598bf6 0x373425d459b81ae 0x29423485ff0bda 0x8436387790092)) (q (w 0x15ea234c5ff040e 0x389401f810508c6 0xfcc00482930ca2 0x1aac1c4877902e6) (w 0x290c052804908d2 0x4bc2cd8021040e 0x3ac017403f946e 0x4be1a18c571556))) (q (q (w 0x3c420b9c20d11c1 0xfce2b282938be6 0x2402231c389127a 0x118a0b9c9b302e6) (w 0x1a641c444698042 0x12ee01081a9127a 0xd045e589ed05ad 0x3c441c442d78646)) (q (w 0xd141c145ed8042 0x1946010893d024a 0xb5c0798b870365 0x1fa406484d702c2) (w 0x309c25784f3109a 0x12ec63a856f0aee 0x11a44ab82070bda 0x1b244e0833f024a)))) (q (q (q (w 0x24f40b98389002a 0x1c2d680210352 0xe2449e90bb0ca2 0x20ca003c0210352) (w 0x31a064c46b041a 0x2c0528049067e 0x3140408f40818f 0x32400880a1067e)) (q (w 0xe241038007018e 0x840b981a9127a 0x20634988e4800f 0x31e65b89911bd9) (w 0x3260c8809f03f9 0x3842079c5ff10fd 0x4b402d412595b6 0x1047d78d7280b7))) (q (q (w 0x119c2cf8e8a82c3 0xb5e0888a5e8367 0x3ba2234c54b15d1 0x8d46ae446b8c02) (w 0x180409e8203040a 0x12be11a846a840b 0x3a2a20dc5590835 0x25483b44bb8512)) (q (w 0x268204ac1f303de 0x40c44b344f3849a 0x167e30181fe8adf 0xa422f6c2b3085d) (w 0x1cc425043c98792 0x18f441b86588943 0xde420d828d08ea 0x45c1ca804312a6))))) (q (q (q (q (w 0x20bc3e3878b0a92 0x16cc5408825101a 0x81605582048087 0x17c45678c270c29) (w 0x17c62f8909e88eb 0x32dc31ec33f0fd9 0x19462fa82532176 0xfaa34cc39506f1)) (q (w 0x243a15bc2b715da 0x17d440c454f8a9e 0x1b261c881188d8f 0xf6c59e85bb06b9) (w 0x1de615a8b8e8b77 0x25423f4c2551e81 0x3c2c45e47ed8042 0x34ec0be89309033))) (q (q (w 0x1122dcc3db0b72 0x1a4c45e483388ce 0x22c403d4837917e 0x16bc2d88b2c909b) (w 0x101c3958e62917f 0x117c385490f8326 0x39fc2b7445f88b2 0x1b044be88a69263)) (q (w 0xb7421448a7869e 0xff4215495187fa 0x1e643b4842892a7 0x2cda3ccc27b07fa) (w 0x1d724b3ca210006 0x1e640e6825903ee 0x28841978329061e 0x259c4a88c3f12a6)))) (q (q (q (w 0x1bcc77e41cd8e56 0x40040e683fd0e56 0x11fc3bc8a3883ef 0x4004391860f0afa) (w 0x75419782b50a3a 0x1bfc1fe842b039a 0x40041fe81cd1dfa 0x3464726430f8e56)) (q (w 0x7341fe82e0865f 0xb8c70d8e1f065e 0x1cac01081f7061e 0x1eea0fbc1cd07fa) (w 0xc8c14842e18042 0x1bec19e859685c7 0xd8c165430f8e56 0xc6c214432f9d52))) (q (q (w 0x225a2cbc3fd067b 0x183e51c85970f1a 0x7e04b801f16d1 0x6ec34e8903147a) (w 0x81c30780af04b2 0x7dc799895301ae 0x34ca307c9571442 0x16b43ea47238e56)) (q (w 0x190c391860e8ef3 0x3aa2170c2e101ae 0x15bc1d4897700ea 0x3dec30188cf10fe) (w 0x255c79581cd07fa 0xa42307c1f70042 0x260c2d68fdf10ca 0x295441284cd0c16)))))) (q (q (q (q (q (w 0x183c4798c4d03e6 0x325439588830456 0x3cac17081cd07fa 0x7dc01088ab12ae) (w 0xdcc1b38efa899b 0x367a148c72b0522 0xd9e01084cd0b2e 0x841b38a2112f1)) (q (w 0xdce30188c086cf 0x90c4bc85b504b5 0xdcc441821d12a6 0x25dc467887f0ade) (w 0x13e41978f7b0c06 0x7341fe83670216 0x25c448982e10c6a 0x25344ab81f71e56))) (q (q (w 0x75212dc0211156 0xc54214432f9fbe 0xff4148436787fa 0x7dc1b381d5061e) (w 0x7561fe833d039a 0x2042148c6250d99 0x32fa19ec9cd0ef2 0x7c44743678a0e)) (q (w 0x1d94505401f86ce 0x328200fc01f113e 0x22d443b80f5012e 0x6ec14888f1003e) (w 0x18d44ab825901ae 0x754103825b05c2 0x7e2b781f71e66 0x756475833d11b5)))) (q (q (q (w 0xea44ac83a92035 0x22d20eacf7b03aa 0x3dec0ea88a30752 0x1f1c171837683ab) (w 0x7545ed8f91102a 0x7341fe872b12ae 0x7dc799820704b6 0x756187801f0ade)) (q (w 0x75475485fd00e9 0x7341fe830f003e 0x7e17081cd065e 0x7c03ac1171031) (w 0x76200fc25b12ae 0x7a0e6c5cb0bea 0x7e5c5872b1696 0x75645b81171f21))) (q (q (w 0x259c1fe801f0855 0x7664998784803f 0x20620fbc72f0add 0x320c2b742598222) (w 0xa46367853c84b7 0x187a170c5fb1c95 0x8432d8915063e 0xb8c20b86b485c7)) (q (w 0x21a187c65b122a 0x318c1f5432f8bea 0xcf604b81770416 0x15ba214c1111159) (w 0x10f463644cd8dbe 0x1cac1e4453d8876 0x165e43f856e8793 0x183e2fa85cb0f65))))) (q (q (q (q (w 0x6de38681b720bd 0xc9e1ee83270761 0x9421eecacb0add 0x17740e6462589ae) (w 0x2e3432889b8839b 0xe2449e81a902e6 0x25940b046439352 0x20440e46cd85d2)) (q (w 0x2064b98a35041a 0x3c42367c5f50711 0x282436790bb0c7a 0x20449e817311e2) (w 0x1b32040c1a90712 0x150c2a489bd0616 0x1fb44d6896f0a06 0x1fec34d85fb1372))) (q (q (w 0x234c47b89b70d26 0x17fc4d789ab1366 0x180c0ac41738bea 0x229c10a86368c7b) (w 0x81c2aa830d069e 0x1b476946378c0a 0x21ec109887680db 0x8a410b88a48d9f)) (q (w 0x2fc61646cf8d9e 0x146440a88630776 0xe3205fc56f0686 0xe3624a85fb0baa) (w 0x15ba1ddc4eb0add 0x1bdc2b744eb8e5a 0x175637d856e8a33 0x15ba36cc6d90add)))) (q (q (q (w 0x1ae438446dd8dba 0x187e35c861e8dbf 0xd22362c6c50add 0x1c9c2b743498d72) (w 0x1bce379856e8def 0x15ba37cc6f90add 0x139c2b744e389c6 0x13de35c84f689cf)) (q (w 0x15ba27dc6b909f5 0x1ae439944f189e2 0xd0e1a1856e8df7 0x15ba37ac6f50add) (w 0x304c2b74345868a 0x1c3635c8bec8e13 0x15ba391cc870add 0x1ae46d447279a0e))) (q (q (w 0x1cbe69f856e8e5b 0x15ba399cc0f0add 0x35142b747659bd6 0x1e66717856e8ef3) (w 0x15ba3ddcdc50add 0xd1c2b745818b02 0x1f5635c8e90868f 0x15ba40ec6b91da1)) (q (w 0x3dd42b746d78dae 0x1e0e35c878290cb 0x15ba43bcef90add 0x1ae4383487b96fa) (w 0x1df635c877c8e0f 0x15ba1e2c3c50add 0x16542b7487fa01a 0x16662cc856e8b2b))))))) (q (q (q (q (q (q (w 0x15ba3efc7df0add 0x42342b748839ee6 0x228e59a856e913f 0x378a453cd550add) (w 0x1ae40e048ab8d72 0xa6e35c829a8383 0x15ba157c6b9055d 0x1ae441146698cd2)) (q (w 0x40635c81009047 0x15ba21ac6b90869 0xac42b748499092 0x1c6038856e8563) (w 0x15ba232c4650add 0x1ae433b48c19232 0x1f4e3e9856e8cef 0x15ba0fac1f50add))) (q (q (w 0xb7c2b7434b8696 0xc7e18f856e85bf 0x15ba2a8c5510add 0xc242b742f985f2) (w 0x240e35c8b728613 0x273a017c02f0add 0x1ae449049138d72 0xbae175856e9233)) (q (w 0x15ba2cec59d0add 0x14142b740f381e6 0x98e131856e8a0b 0x15ba461c6b91185) (w 0x3db42b7412f825e 0x253652c856e9243 0x7524a8c6b913b1 0x1ae41e441d58d72)))) (q (q (q (w 0x1ae6366856e8793 0x221a0b9c1730add 0x18bc327456f9742 0xa42366c8cb1f5e) (w 0x1e847cf81330ad6 0x8b40ee41338eb6 0x29c0c781ec83bb 0x180c103820303fe)) (q (w 0x15ae3008eee8523 0x1d5c3aa86850e05 0x3fc0f34703850a 0x15640ec815081ff) (w 0x260450a88bd06f2 0x6e40f247a1948a 0x95412c41b99c0a 0x2566116881892a7))) (q (q (w 0xb122f3c8d50bcd 0x13ba162cc5509ae 0x7c4c444ef8bba 0x258e4b1875892cb) (w 0x37924b3c5210dbd 0x369a0cbc24f032e 0x7345c949718dee 0x277c4db497d8c66)) (q (w 0x36940f6869b148a 0xc4c1888bf901ae 0x1bcc31986e10d66 0x1444d0c97d0c0a) (w 0x175432f88cb12e2 0x133637b84cd0c66 0x43a2eac8830d5d 0x3fac5c987c90722))))) (q (q (q (q (w 0xb940f687530dc2 0x1ca434383130622 0x1acc2e585d70b5a 0x2c742ea868712ae) (w 0xd1a2eac6870506 0x11041b885ff166e 0x19d2319c5d5002a 0x110472086dd080a)) (q (w 0x1f2232fc015087e 0x7c1f88be50102 0x255c32f86e11182 0x10f44f189cb0c66) (w 0x175c2e585d5087e 0x369c39483710b5a 0x15b21f8c6870e52 0x174c1a582e51a1a))) (q (q (w 0xfc417586f310ee 0xd2e39486870506 0x1a8400a877507a1 0xf440bd8b1c87a3) (w 0x6d21f8c6870506 0x1d4417286b10e36 0x1ca41f886870eae 0x15b6163878287e3)) (q (w 0xd2e1a5872907e2 0x5bc0168e5900a9 0xa52016c27b02d2 0x24cc409885901ea) (w 0x3ccc03a8fe70f8a 0x255c103802d053e 0xa563958aa882df 0x1d640ef83870971)))) (q (q (q (w 0xc4c17282e703da 0x2d8434386b31b7a 0x5bc22786df040e 0x2d841a586870502) (w 0x3fda0b7c2070c2e 0x1a1c1c3c0d717f2 0x174e72c81ec87e3 0xa0436f85d59e4e)) (q (w 0x18ce1038b610d0e 0x18cc28f85211e89 0x185c343816f07e2 0x1a1c2ea416f840e) (w 0x1b84103861716c2 0x2fe422a416f82de 0xd2c343816f1b7a 0x1e0c3a2875882df))) (q (q (w 0x1a1c7938415090a 0x1e0a1f8c2810e1a 0x12143a286b705ca 0xa0c28b84ef08b2) (w 0x5bc3868f450d0e 0x1c1a0b7c6870502 0x5bc202c281080a 0x1e0a0b7cba90d0e)) (q (w 0x1a1c0b7875b1c46 0x6343018ab082df 0x115610385f516c2 0x62a1a9c3531379) (w 0x8bc22c84ef97f2 0x1bdc3a986f91182 0x11645fc90488a2f 0x1a7444b451f9396)))))) (q (q (q (q (q (w 0x230428b845917f2 0x1d4c37c82830a3e 0x35c0b786870dee 0xef419b831106e2) (w 0x1794141827b0502 0x5bc37b86870eae 0x7b455886870d66 0xcde0c6820716c2)) (q (w 0x27c4005822305b1 0xb662ee845913de 0x185c359831312c2 0x1d4c37c8b61066e) (w 0xd2c34382830eae 0x5bc22a86f7040e 0x31a0b7c6871c46 0x5bc10382830a7a))) (q (q (w 0x36946de872c866f 0x259c0f443bd8bc6 0x18041f883bd0eb2 0xc4c17381ed1562) (w 0x3cc10382830502 0x2d0a173cf970d0e 0x1ebc4ac8601025a 0x4400a89cb1352)) (q (w 0x2d84173c2e70016 0xd2c0b782c7066e 0x31c173416f840e 0x7b2063c2070506) (w 0x2f9413b86ad031a 0xb9e1038b6102de 0x63c598880103c5 0xa0c0c681ed01f6)))) (q (q (q (w 0x2d840b78be50746 0x74437b418d840e 0x1a1c3ac874d0dc2 0x74408a8da483a3) (w 0x9cc3eb818907ea 0x269c48d881f0f4e 0x243c1c9838b1362 0xd4c49a8225045e)) (q (w 0xa0c39a856f03da 0x2f940638957059a 0x2d8400c8b250696 0x3b7c0b78371040e) (w 0x2d841d1818d05ce 0x369200cc16f040e 0x64404181e509de 0x1fc2b781ed045e))) (q (q (w 0x4a4091827701ae 0xe8c34382830032 0x2d840b78b2517ca 0x2ac200cc371040e) (w 0x81c5b086871cb2 0x2f9422a8af70032 0x81c1418b610746 0x22c200cc2c702de)) (q (w 0x1fe4d488d7043e 0x40041038ad30a76 0x6480085d28107 0x199471940c78d0e) (w 0x24da08ac6870592 0x31c1e881151e16 0x5ec6d240c78032 0x4004063810e822b))))) (q (q (q (q (w 0x68c04140c78032 0x81c00c80c70bea 0x1a1c4b140198506 0x31e13d90068107) (w 0x20e20a80830369 0x20c17490110229 0x2f32041c6870506 0x1784808857b207a)) (q (w 0x11244f18be50eb2 0x111c21f843b0896 0xa042a183f10e1a 0x187c3ad86870506) (w 0x20c20a87830652 0x1461b88050822b 0x36920b7cdbd1b5d 0x187c0b7828300a2))) (q (q (w 0x207c38240518d0e 0x15246cd41899316 0xb20c6c87510b2 0x34a447f88b70462) (w 0x21443d18a9d031a 0xdc44e681891d2e 0x45419484050032 0x1484370861f02de)) (q (w 0x1d6404182810dbe 0xb6343841500a2 0x6401689df1359 0x1d6437083290696) (w 0xb6343841500a2 0x4540168d2d12ad 0x20c14086df0a26 0x1a1c20a80510eb2)))) (q (q (q (w 0xb67fc80831fd6 0x1332028cbf90195 0x1d4c1b88441087e 0x1a1c20a802d0dee) (w 0x14141418ff900a2 0x1a1c20a802d0dee 0x106428188f4805b 0x255c4688993132a)) (q (w 0x247c1ec908e80a3 0x23944db899d02fa 0x3c2c5e28083940a 0xca401680190696) (w 0x3fe2065c6f70e56 0x1bdc30f80cb018e 0x42d42b640c786e2 0x155a065c0c71ff2))) (q (q (w 0x32c22688771342 0x1d4c28e85e90892 0x3e5c17287570696 0xb601680c70d0e) (w 0x2bea08ac2df05d5 0x3fe41418a031182 0xe9c01680cb06e2 0x1a1c0638da7018e)) (q (w 0x262c37080cc82df 0xa5439189a3103e 0x33608a86870bea 0xa0c08ac38715f5) (w 0xb40b780cd0d0e 0xdc400c83290196 0x197c4be88088313 0x6240058011002a))))))))) (q (q (q (q (q (q (q (q (w 0xb4302816f019a 0x31c194801906e2 0x25f4807402d8196 0x2c008801513ae) (w 0xb41e987530eae 0x4543028687018e 0xb41e987570506 0x2f12066c0c70d0e)) (q (w 0xf4c43b83291e16 0x4560658687005a 0x2e4c78587c91489 0x3fdc2d688a112ae) (w 0x1b8406680d7022a 0xf4c3ab875310ee 0x6406380cb005a 0x1cfa00cc6870696))) (q (q (w 0x253c558402d8d02 0x32e2058db6818f 0xe24066cceb096d 0x86400b4115840e) (w 0x1044221416f925e 0x86c0874115822a 0x23c408a81899726 0x7ac2f09043022b)) (q (w 0x234438888ea831b 0x1bc45a41a391b6 0x150c0d18209115a 0x81c2238f150a76) (w 0x367412c85f50302 0x7c4ab87250042 0x22c20d1c1eb127a 0x68c4f88afb0412)))) (q (q (q (w 0x7ac39285cb0b5a 0x22e410488e08347 0x82446b88ba83a3 0x17740e881a31032) (w 0x68e0f582070e4a 0xaa40d182150319 0x68c2f080d7022a 0x8ac44c411583d6)) (q (w 0x81c6db8f0b1726 0x6362f088190822 0x6345c68f7b120d 0x1984327418d822a) (w 0x116430d8641136a 0xa244d489b31e92 0xe3c50f828b029a 0xcac1b88fe706f6))) (q (q (w 0x28c1168f8e8347 0x18fc0a78a128147 0x135c15d85310c36 0x272c50889fd08b2) (w 0x212c051854b1e66 0x68c3e287c11026 0x391a03ac95700ea 0x34ca0d1c58d02e2)) (q (w 0x1c2c240871d0e82 0x28444d7845910aa 0x150c2a58f331396 0x178c2f289571032) (w 0x7462f0818d02b2 0x26bc26b81a310a9 0x203c5a7815913fa 0x251c26b81a2852b))))) (q (q (q (q (w 0x203c5a7829503ba 0x255c40c81d10146 0x6340ac85ad0bae 0x32448e40a38bc2) (w 0x77401f86030522 0xfe0ac8207045a 0x2154064c6031805 0x28c085803f135e)) (q (w 0x81c14f80751b3a 0x178c2eb85e51032 0xfe2f0818d02b2 0x5640c98e4710a9) (w 0x1d62f0803f031a 0x1d44d48603121d 0x81c0c68159007e 0x235448e403f8bc2))) (q (q (w 0x774300846b0da6 0x81c0ac8819135e 0x39d203ac03f0bc2 0x284422f40a3826e) (w 0x1d442a822d1396 0xfc0c681591032 0xfe2f085e30bca 0x26ba03ac22d0fdd)) (q (w 0x1d640c80751ee2 0x221c4e4847f0e15 0x234c45789ef043a 0x63601f8075127a) (w 0x304757806503f9 0x23820d1c0a7011e 0x8020e8c8b9043e 0x29c04780c100ca)))) (q (q (q (w 0x272424385f5040e 0x2bec4648075127a 0x1d42ee818d03a2 0x68a03fc03f00fe) (w 0x2bec4e48487183a 0x1fc010803f040e 0x1ba047c5dd0bea 0x5f408b886d029a)) (q (w 0x8401e8ff880df 0x10f421b403d80fe 0xf601e808f029b 0x223c46d821d1169) (w 0x7c0378884811f 0x8740108d9d12ae 0x87444a888b1176 0x177403f85ad040e))) (q (q (w 0x5f601f85cb011e 0x23842ee82071175 0x6360be803f11ae 0x23ac3a786610e3d) (w 0x1a7a0d1c3950856 0x434c47585430dc2 0x204c4258fcd01ea 0x68c7f387c50f82)) (q (w 0x45c468832b1ff2 0x27c40c68957003e 0x846ce820702fa 0x172c01e808f00fe) (w 0x213441b403d807e 0x23d201ec207007a 0x22ec4ab801f00de 0x240445288fd118e)))))) (q (q (q (q (q (w 0x172c2ee803d11f2 0xfc08a85ad040e 0xf603f80211b3a 0x22a2037c55511fd) (w 0x81c065805d0d2e 0x132418a8e0c80bb 0xf403785c100ba 0x17603f8115007e)) (q (w 0x22a203fc0a306e5 0xfc01e805d1722 0x22dc10e88dc80bb 0xf402e86a51122) (w 0x89414c403d807e 0xc5c5c5403f8d1a 0x10bc207840b007e 0x7b45c982070856))) (q (q (w 0x1761948b8a807f 0x14a047c53d00f5 0x1a5c047832113b6 0x81c01e803f00ba) (w 0x1d243ae405381ae 0xfc2fa8053085a 0x88c14c4053840e 0xb6202eced50d1a)) (q (w 0x17413f808fa0aa 0x14c01f85d9007a 0x174142808e80bb 0x14c01f85d9007a) (w 0x174141808e80bb 0xfc2ec803d00a6 0x23c4105889480a7 0x1fa202ec9f115f6)))) (q (q (q (w 0x6a44c6805d08a2 0xfc2fa85dd00a6 0x3a43ef403d807a 0x13ac1a389311092) (w 0x14e371893e807f 0x25e44ca81171fcd 0x24bc117891c80bb 0x12c0b2408f802e)) (q (w 0x20442d687b88097 0x1763e3805c8197 0x204c415860b03a9 0x5f68648a1a822b) (w 0x107a0c6c54b1725 0x305c4df41a38d26 0x1a4c51241d191d2 0x776318862f1d4a))) (q (q (w 0x18620fec5651b45 0x81c564420b8b9a 0x9fe1fd842c845b 0x7740d487e90301) (w 0x2843d7892e8353 0x10d427d42839562 0x2c5c38c428584b6 0x2a2c25c42958a5a)) (q (w 0xa660ee85ff10ce 0x2ac214fc5ff0cd5 0x61c0e942a98c2e 0x223c44281cb03a7) (w 0x74e0e98a5e8577 0x14cc0a08ac713c9 0x3fdc72942c79e96 0x3ac21f857113ca))))) (q (q (q (q (w 0x50616385330282 0xb264d681d31315 0xb1a166c61702b1 0x13d20a0c141053e) (w 0x17ec524429f91be 0xcc378829e858f 0x3ac7fc865504de 0x12f214fcce10282)) (q (w 0x12540038f570506 0x81c00280210bf6 0x1f41f781e085b3 0x81c00282831562) (w 0x78216fc0210102 0xb7a173c06900e6 0x13d428a82070c32 0xb6616c8de71dc2))) (q (q (w 0x50414f85a113cd 0x236c161883c85bf 0x16444d68a051326 0x27b43cd87cf169e) (w 0x128c164431386de 0x79c12283d30576 0x1cc06b831305ce 0x1344085848b00d2)) (q (w 0x23c44f382d90042 0xa1427a85151dc2 0x3ac0a0829f05be 0xf4c2828a4683cf) (w 0x3c2c4db84a31d5a 0x220452a87dd01ae 0x2dc406b80210396 0x382c4ce42bb9ca2)))) (q (q (q (w 0x27b4164cf0b136e 0x79c06b82bb06de 0x13d427d82df050a 0xa7c16c80210216) (w 0x3d9c07588f10282 0x2446504141853e 0x116c2688de10a62 0x2ac20f3c957092a)) (q (w 0xd842e6848301aa 0x840f38207000e 0x3560ee84eb0bf6 0x5c40ce80810f21) (w 0x134427580d50b4e 0x12542fd845b0042 0x42c01840d592ae 0x2ac2018c4950bf6))) (q (q (w 0x8401882070c26 0x20543d182b90bf6 0x13dc28785110a62 0x1344085895701aa) (w 0x14dc075845b11e2 0x9144e340318282 0x6765a5800281ab 0x96c2a887d3077e)) (q (w 0x7bc0b880d506de 0x79e001825a81ab 0x67612d81f70339 0x20543d1818901a9) (w 0x379c3ca80210a62 0x255c268845b0a2a 0x35677084fb09ea 0x9167708de71a51))))))) (q (q (q (q (q (q (w 0x255c06b89c50395 0x84558845b09a2 0x13ec06a8245033a 0x514478810b0062) (w 0x50429b80eb0076 0x3ac0a0803b1fea 0x3ac16381488063 0x1eac44c40d58062)) (q (w 0x23a44c54141920a 0x29844de419d83a2 0x7462a48ae88397 0xcc01d800503ad) (w 0x13d422980310292 0x412a018c0eb01aa 0x25dc44789ad143e 0x5be0b7880481ab))) (q (q (w 0xc42ff85370971 0x3ac524880883af 0x12546708e8b0bfe 0xc41dd861f03ae) (w 0x14dc299804483af 0x25b2022c5ff087e 0x3192122c97703a6 0x14cc29b872d08a6)) (q (w 0x75e0eb80310bfe 0xc429b84e30531 0x29aa0ebc1d7087e 0x11429b88090bfe) (w 0xc6075803103ae 0x379a022c6031655 0x415430b8615184e 0x3ac21f8147047a)))) (q (q (q (w 0x7e426041d783ba 0x180c29985370c2e 0x29240eb41f98062 0x75e018860303f2) (w 0x3b840fcc4f710c9 0x180c07586110a22 0xa7e01881d7027e 0xa7c6f3850f03f1)) (q (w 0xc40eb813f01d6 0xc409f895683af 0x10fc73b838083f3 0x4ee018813b19c2) (w 0x3ccc27f86071c69 0x113c295868908de 0x13ec27a845b0b2e 0x1f7440683b30982))) (q (q (w 0x180c14280a909a2 0x14547784285845e 0x13d4770820100d2 0x180c1d98c91097e) (w 0xa1421183d30152 0x84057822f060a 0x2e547238d1280d3 0x14ac40688250c16)) (q (w 0x81c2378cff1e62 0x116c2cb844f0a26 0x37e427d84f50402 0x42c1d98c910982) (w 0x75c30180eb09a2 0x2e2c0fc813f0256 0xa16018813b0152 0x75c085806901ad))))) (q (q (q (q (w 0x4ec5c581f90256 0xa140758031027e 0x165c7ca846880d3 0x122c24a84fb135a) (w 0x22bc25f802109a2 0xa14057806909be 0x180c075813b0152 0x4fc095802103ae)) (q (w 0x75c5c981f90062 0x2be524814680d3 0x14cc30188331ff1 0x3ac0578031087e) (w 0x1a603480310c06 0x2be229849109e9 0x239452285b503a1 0x2e4c785872f140a))) (q (q (w 0x8041188ff91716 0x122c0eb860309a2 0x13d427d8df912ae 0x2bc24b80730152) (w 0x3ac0188069025a 0x1cc24a8ff480e7 0xc407580690252 0x3c2c65e884280d3)) (q (w 0x3ac03480310c06 0x180c03484b90076 0x3ac7fa403b8062 0x1a601886031492) (w 0x180c03480a91895 0xc601d82070062 0x5240188d2d1ff1 0xa6201dc021000a)))) (q (q (q (w 0x4401d85350abe 0x8400281430292 0x1a61238c408077 0x34a039c1dd09e5) (w 0x28144ea89390582 0x77422c40af9e16 0x4ee0ee8a6c81d7 0x30720a1c1dd1a69)) (q (w 0x77461141d183ba 0x7e60ee8c7483af 0x3a009c1dd0025 0x774004400f83ba) (w 0xa160ee8e028013 0x369214fc1dd1c11 0x77466242bb83ba 0xb660ee8e36858f))) (q (q (w 0x3f2216fc1dd1cdd 0x7747eb42e783ba 0xc860ee87bc8627 0x348a194c1dd2141) (w 0x7741f4433783ba 0xd2e0ee8566868f 0x22221a9c1dd07f1 0x7744c8437383ba)) (q (w 0xe1e0ee84648703 0x3eaa1d1c1dd184d 0x77445d43b383ba 0xefe0ee85da877b) (w 0x13a0fac1dd03e9 0x774263404f83ba 0xcfe0ee833e87a3 0x1021f4c1dd0cdd)))))) (q (q (q (q (q (w 0x77406f404183ba 0xd860ee836081bf 0x26ea1f7c1dd0d8d 0x7740b043f183ba) (w 0xfd60ee8a2c82c3 0x11d21fcc1dd0ca1 0x7742f8440583ba 0xb860ee82e08817)) (q (w 0xe3220ac1dd0d71 0x7740e6438d83ba 0x65e0ee8196839b 0xfa20cc1dd0fa1) (w 0x77460a403f83ba 0x291c115841a83bb 0x22f45028899148a 0x1a6220dcf0b1726))) (q (q (w 0x28ac0a9441f822e 0x105a221c49f02a2 0x105e48a8f1705c6 0x111e69680310989) (w 0x346a142ce73050a 0xe3c81f84990756 0x112678589d48757 0x1852225c80d1431)) (q (w 0xe0612b89c90702 0x1842226c4eb0eb9 0x21fa227c5f5039a 0x1eec3bc44518cb6) (w 0x116630184dc88ab 0x26ba22fc5f516ad 0x240a232ca1d003e 0x17cc03944698cc6)))) (q (q (q (w 0x11d610383bc80e7 0x7ba1a4c8310691 0x180c186447f98c6 0x81c21783150bea) (w 0x221c10888f6862b 0x18f2240c6cf115e 0x22c218ac3150bea 0xc52243c8f912ba)) (q (w 0x304443f43158b42 0x17fc2d085f50cd2 0x17fc3ad8454892f 0x19f40bd8b8a88ab) (w 0x1b8437a87390afa 0x304438f44998bfe 0x209c590849908aa 0x17d42a185b309b6))) (q (q (w 0xc5668583150b42 0x1bd42be817b2085 0x71c331871f1762 0x125c7b0827b062a) (w 0xc562ff85a10bea 0x5ec22acb8d1499 0x1c7c5d886f50afa 0x17fc7b0827b0cc6)) (q (w 0x16842fa8497062a 0x5ee24b83150a36 0x211218acb210e71 0x16bc674417b82f6) (w 0x13b224bc4490b62 0x87c48f41398272 0x12661148b9e843f 0x11dc2a286ed1b59))))) (q (q (q (q (w 0x2954590882509b6 0x11de22485b30f36 0x1bcc17584390611 0x10e645182c08613) (w 0x1c41ff840303e9 0x28fa1ffc5ff0eb6 0x19cc1f688e50326 0x1d6c0b88c8d114e)) (q (w 0x1e8c41385b30bfe 0x100e4128817105e 0x2dc42a888930789 0x1ce41e983db0dc2) (w 0x2c8441288170e7e 0xc41e244bd904e 0xf4c39e84c78dc2 0xd0c2018551005e))) (q (q (w 0x425e88271642 0xd0e2d986050042 0xb541d782ef01ad 0xf6c7088e15054a) (w 0x12f4314834316e2 0x44ac85b306e2 0x1dcc3f286050042 0x10540d142a5905e)) (q (w 0x150c2448f3302f6 0x44ac82a50c16 0x181401085850bfe 0x170c41f41a38b66) (w 0x15941248168854b 0x2541ae424981f6 0x116c4a840958892 0xd0e3988d0e85ab)))) (q (q (q (w 0x11aa1d7c38f0931 0xe3c10f4403840e 0x12261f78614843f 0x1d7216ac28905a9) (w 0x8e406b44998df6 0x12f608987f68473 0xc8c26886f707b9 0x150c4cf83b11d82)) (q (w 0x227c4518d7507a6 0x16cc52686f70de6 0x1f3c50385ad1532 0xf763ce8b110f36) (w 0x214c341827108ed 0xd7c3f886731082 0x228c5268c8d0936 0x182c2a185470a8a))) (q (q (w 0x2d3c590882507ba 0x289c672879b14aa 0x1c3c4fa8a17140e 0xd5424b42718892) (w 0x209438b860b09b6 0x1e7452a847314ce 0x86c6728b1502c6 0x260c51389b910e2)) (q (w 0x11e424b435f9496 0x1c6430584db06aa 0x295453388250e2e 0xf760f78c9f0f3a) (w 0x34da23bc4490ecd 0x11242e244978892 0x111622484448937 0x2cb2264c4490fe1)))))))) (q (q (q (q (q (q (q (w 0x11243f944cd8892 0x138e224875e89bb 0x3502069c44901a5 0x112437744ed8892) (w 0x13ce224906289df 0x41da27ac44920c9 0x112413244fb8892 0x13fe22490e084cb)) (q (w 0x142a06cc44901b1 0x112415345058892 0x142e22487a8854f 0x2721aec44906b9) (w 0x11242dd409d8892 0x144e22488be8a23 0x183a221c4490885 0x7ac39244498e52))) (q (q (w 0x98e0fb82628a2f 0xea000c0210001 0x145c037403b801a 0x145e37b859c80df) (w 0x235228ec72b1ae9 0x7ac003451f8c02 0x4be0fb812e800f 0x66a0fbc0410d99)) (q (w 0x17cc0cb419b8772 0xee62fb83f4832f 0x6ca1fac6031461 0xff41e441b38bfe) (w 0x7560ea89ea8793 0x322a08ac5250229 0x16aa1fec4471226 0x17ec0d383630062)))) (q (q (q (w 0xc143064031892a 0x3c2c4ce88e51132 0xcf20d3c0d711e2 0x23dc4c588d30586) (w 0x6740d38887136e 0x8416c846106c2 0x12e415c803104b6 0x2442fd85ab09ce)) (q (w 0x13ac24a8de101ae 0x97e0bb825e834f 0x200a161c69d11c5 0x62c47882c304be) (w 0x115a0c5c0d70102 0x69c75f818b0bae 0x1425c8de10122 0x1c24018825b0042))) (q (q (w 0x17ec27584950b4e 0x11840b540319716 0xc4035876082d7 0x383c52240318bf6) (w 0xeb429386c28317 0xa2450a82fd0a22 0x20d41c2804f04ce 0x44c24b84fb117a)) (q (w 0x288c49c8957023e 0xc1430688e50e02 0x29541ed84a30216 0x3ab43ee88750f62) (w 0x69e01089b7042e 0x119c64584e10531 0x2414251810b034e 0xf6c25f80910152))))) (q (q (q (q (w 0x447858a47136e 0x35c31a802100b2 0x2dc42fd84950062 0x10cc21a82b91102) (w 0x12e202ccff90062 0x17ec48c807706a6 0xc424a800d0022 0x17ec64880590e52)) (q (w 0x26744468a448063 0x1665238981136e 0x23941958e93056d 0x291c4c0899d120a) (w 0x5b418640779e16 0x307c0188149040e 0x145b2800d0906 0x69e7c580a10152))) (q (q (w 0x85e103816d0301 0x120c10b820b034d 0x81c0508b65183e 0xc4002800d0292) (w 0x17ec72d8f8b0152 0xe3427b84ea8293 0x3400885fb06c2 0x17ec0b583a2834f)) (q (w 0x143c27b416b8022 0x168c2d384eb0c26 0x125400685fb02d6 0x69a006cf8b0152) (w 0xc3425b808b0fd6 0x12542fd8149001a 0x3e2c05480630142 0x10cc7fb400d840e)))) (q (q (q (w 0x36006806381ae 0x17ec2e685c90351 0xe34268889c8117 0x3c2c03b8981120a) (w 0x3fe4740846108b6 0x1ca439884eb0c3e 0x2840488011000a 0x255c0068f8b0152)) (q (w 0x2602002c03100c6 0x116c78588f1113a 0x3e2c05480910e96 0x18c0188957001a) (w 0x17ec00285ab09a2 0x17ec24a8a8d092a 0x13ac1dd85a4800b 0xcb427184cc801b))) (q (q (w 0x379a018c3771772 0x18e3cc872719ea 0x328a050c3911b1d 0x17d424441498216) (w 0x69e3018f8c82d7 0x74c3e7867b0769 0x9ac39f41d38f36 0x6c27f420b87c6)) (q (w 0x85e02f8153019e 0x11ec00d85b10a09 0x20ac0a981510c16 0x327c02f87c50f12) (w 0x44410a854d06ee 0x6c0c2844284bf 0x54c0f78abf0c16 0x8543c487711056)))))) (q (q (q (q (q (w 0x1aec649401b8222 0x111419981850b62 0x1dfc3c087b709c6 0x74068850d01f2) (w 0x8540a9815108fa 0xc406c40d186aa 0x61401185b108f2 0x20bc0f78abf0c16)) (q (w 0x3443c2878b14aa 0x2eec38c837906aa 0x97c00d88610f8a 0x6e2ac82150222) (w 0x8844728dcb1715 0x3c2c0a5894b1e16 0x8ac78588990c0a 0x22f41e388428063))) (q (q (w 0x81c22c86030062 0x180c1038d931e16 0x3b0c56e806c81a3 0x181418682070aa6) (w 0x226c10c890680db 0x346068806d171a 0x226206cc2f701ad 0x34478588e5044a)) (q (w 0x5c091829081a3 0x2ac410384592116 0x344018881903da 0x8bc08740178c0a) (w 0x6ba00bc0d1002e 0x327a0d7c7b30bae 0x1c0a10ac3950222 0x10c210cc4130576)))) (q (q (q (w 0x35a078c46901e2 0x1240b6422f9b0e 0x99e018881882db 0x9ae23585ff0bcd) (w 0x55c0518ecd125d 0x99c103846b0bfe 0x31418d858a8147 0x27c100806501ae)) (q (w 0x237410e88910bfe 0x81c13388190146 0x237410e889100fe 0x1fe13388190146) (w 0x6da04fc5ff0701 0x2d347f940a3814e 0x5340394157840e 0x147c03f81570146))) (q (q (w 0x3a1c7fa40a3840e 0x28e10380a30a3e 0x30cc04f806513a1 0x28c00886d30c9a) (w 0x19603f82070bfe 0x17fc2ad83b31a8d 0x28e29e8196813f 0x87455988570779)) (q (w 0x1a7429e80a311ca 0x28e10385251e16 0xb7c18b8a830cd9 0x21c2b0856301be) (w 0x21e2ff8cb71bda 0x19403f80a31031 0x17fc5d4808680cb 0x19603280d680ff))))) (q (q (q (q (w 0x28e47c82111115 0x284a0a6c207085d 0x276a0abc69d1d46 0xc6c2c580730d2e) (w 0x6de06b8267029a 0xef2108c5ff18c1 0x2e341e0831b1912 0x23c410488d70422)) (q (w 0x206410381b700de 0x177c1de41b780ca 0x60440c80a3040e 0x185403281b7061a) (w 0x17fc03281b7061a 0x81c4f08065840e 0x3b0c36082868147 0x8260988c2a836f))) (q (q (w 0x2dc05d83d11c09 0x17fc093874702d2 0x17fc64840b78206 0x2dc13c807d03be) (w 0x6dc14b81030412 0x53406b820700ca 0x1f60a680d70ec6 0x239a05bc4b300c9)) (q (w 0x1a5c50b8907041e 0x35c051807d016e 0xdd485286be80fb 0x28c03e893a816f) (w 0x12c00440bb80ca 0xec0b7404b8262 0x28c03e8065024e 0x5e00b81568077)))) (q (q (q (w 0x1362b481310099 0x17fc2b484830a7d 0x40c2f680548207 0xec03e8065040e) (w 0xc44036901c8207 0x40c0b2406d896e 0xee03282070076 0x2ec02583111715)) (q (w 0x10b4032803b040e 0x2ec01d804b081a 0x1f40328207096e 0xc5c036403b8146) (w 0x24007816e8097 0x2ec01d80fb00d2 0x194051807d096e 0xad415680168013))) (q (q (w 0x35c051807d085e 0x404a004c2070012 0x35c010826f1d1e 0x4c7809090802f) (w 0x422c00b403b81c2 0x17fc02d87d900d6 0x17fc02d812d0076 0xabc3b48758802f)) (q (w 0x103c5b08743085a 0x4b42ff801704f6 0xf42f282e6802f 0x17fc02d8017103a) (w 0x194004902b025a 0x1f6405380f3040e 0x5e0328009040e 0x1b5a01ec0a70fb1))))))) (q (q (q (q (q (w 0x3b32034c26f04da 0x344497406d825a 0x16c3ec806b0076 0x17fc096803d13c2) (w 0x81c032800900da 0x3a1c1e38af48077 0x1ac036803b04ee 0x5c02d82070fb2)) (q (w 0x194004812d1686 0xac5e840178bfe 0xda40b481650ad2 0x1f642ff842f0856) (w 0x9f4004812d040e 0x2f5a004c01700ca 0x5e09e82070bfe 0x2324443821d11a5))) (q (q (w 0x12401b80c08057 0x17fc15482070bfe 0xb3400b8009040e 0x5c00482070bfe) (w 0x81c2ff82cc806f 0x13201dc0170012 0x2c30c83bf03b6 0xf40b68ab0807b)) (q (w 0x81c01b803b0262 0xe2201bc0170012 0x81c2ff80370c2e 0x284a01bc0170012) (w 0x294060403b8f26 0x4ec04482070092 0x2455883890016 0xde00b80370aca)))) (q (q (q (w 0xf649e80730901 0x2c004803702b2 0x29c0f6400b802e 0x17fc10382030012) (w 0x5e0048075025a 0xde00b820704d5 0x2409689590359 0xdc00b85ff0da6)) (q (w 0x81c2ff80a70406 0x3141598056806f 0x312407540498182 0x23a026c5ff1686) (w 0x1ab4004800b0806 0x137c09682070bfe 0x5e00b80370012 0x2d0c0fe82291d11))) (q (q (w 0x10fc00889a91116 0x2c00485ff0a4a 0x644042809e8023 0x244448e40378aca) (w 0x18642b28819006e 0x2410385df08d6 0xac40c40378016 0x185c00485650057)) (q (w 0x11d202bc2070bfe 0x5c0088057006e 0x74425580488023 0x10f400582070ac2) (w 0x17fc05384370c2e 0x4400b83f3040e 0x5e15083188023 0x17fc24089431561))))) (q (q (q (w 0xea01bc009040e 0x44149803b8f1a 0x2401d40498012 0x12600880490aca) (w 0x56424380731279 0x4400480370092 0x564243803c806f 0x3ac2538a82807b)) (q (w 0x17fc01b84e5002a 0x15e2b481668093 0x1240448be903c1 0x54103805701d6) (w 0x17fc01b84e5024e 0x924558401581f6 0x49c0088009002a 0x56008800908c6))) (q (q (w 0xa0a024c447006d 0x1242b2800b002a 0x17fc5ab80090022 0x24008803d006e) (w 0x2e50488f88013 0x210a008c27900d1 0x422c7238191031e 0x252c49b822711ca)) (w 0x81c30289b71256 0x2b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,123160269086784),(1,15034212505),(2,1794187),(3,999899733059444767),(4,1761313),(5,878307491057991713),(6,8191345281056015335538),(7,98967590600843),(8,623997346814016412033836171378),(9,98967590600851),(10,105560230600737),(11,2434136759790973803798492159950872),(12,139104395567159),(13,164713282907300581937537245383196120678425),(15,139102583791803),(16,1581239),(19,9187577550176570228888),(20,10200932376),(21,864776900563828769),(22,14020088496555383291949),(23,102816619348082),(24,6509830169),(26,87421510402183),(28,614082942625356764696279244815),(29,1035951072483721249),(31,8338914727845095194738),(32,98967590600871),(33,1393961290185014667518567250128259823287083025),(34,102815075917963),(35,7158178974346951868550),(37,596754805902705669437358473249),(38,968390482211733654),(39,1013431974969450649),(40,4543799557759496850596632258363447),(41,37783396492984790827851801),(44,792357796619728951528634794016),(45,8191322748760469225625),(46,8782838011740538888822141059792921),(48,626473226929705883598476247192),(49,75567051186365409569185906),(51,15503745206),(55,1008893188419813409),(56,58639839069354975934070898),(58,1008911880117485601),(59,623978001565770236148755357728),(60,703177750375228977241928114187),(61,1139543211976966304),(63,1085491219684401312),(64,105563720744993),(65,4422040718791956252649551070421024),(67,8892344071654682927264),(69,68010231800598452325449761),(70,61661563205473305934012554),(71,67706930105748257946779681),(73,309519770017737215563647942678),(74,47521929330456864863798118352574136337),(78,13903901385238838151036934),(80,7626953570371634206016490975977494),(87,623987670500211213286588997664),(88,132506654679185),(89,626473226929615806106625810584),(90,11843895192582221398072),(91,276895188119542529707702894009510433681369394770706466),(94,12885426223),(95,37056023646223041410304920798164672537),(97,873798942822842502),(99,1008905832937685025),(100,87971601760401),(101,23112782398160493931781146104996713171454676697110),(102,72846045642409129272377377),(103,708186330525489717430808944659),(105,19109802627395240610011181250072821792),(106,36225357558438977451441559272291557398),(107,46),(108,352295),(109,2028471242300489109506482273075206),(110,824246153520562329),(111,8892375600152152965314),(114,619037123143232533483985461388),(117,116561924391106),(120,9187518980838674210931),(122,12618090910408166268950),(123,118210050842771),(127,66497856869814173953056908),(128,9335169526510470668403),(131,954879131560116373),(132,215421213946507966182341214239),(134,8191219146726578593823),(135,1572928),(138,71284395073505132211378290059744043040),(140,240186664156269352916145717279),(142,160949132097927575430135726094),(146,13023964301730452537376),(151,8338910223695779127410),(153,9261387039519393898649),(156,1040451924875731091),(157,977399330331181209),(160,86444025922149901821804566),(161,1013426477814300832),(164,45640196709267473931952142),(167,136904701657289),(170,309521584070549423609117614102),(172,1008911880251703329),(173,130304208887976),(174,76472675473257231524511897),(175,16712106215),(176,9187564043223227007144),(177,26296202859679909463449626),(181,15100805262),(185,8228112634874803667008),(186,1121528813870096557),(189,1121518917392867442),(190,9298276029017134923869),(192,711654513233231905),(196,123158187483167),(197,1085494518285795434),(198,123151275712537),(203,1013428126679048349),(205,7084391982655930638369),(206,1135012671697158205),(209,571995702516482149428069408859),(210,136905372786883),(211,824246153319178382),(212,557140120588555102896897785889),(215,76473782462581676963217566),(216,10552541996447690915854),(217,1040455773166420145),(218,139104932995288),(220,4462669911486872350414054800588938),(222,12618090910408166268998),(224,67404551261560489238675571),(226,9150593984536695742522),(227,15436873824),(228,309514329630174494103362068497),(229,5801383230797404846343258486087702),(230,139103724904669),(231,284752505349182113926925770781),(233,47688224791941319975341748846529298454),(234,6937138747480824195424324179132471),(235,1121520016837673154),(236,2547993),(238,8302030249098034733250),(243,123157852921970),(246,1008911880117420065),(250,75565907470199748631527538),(251,1040430481982980264),(252,1013429226861772953),(253,76473745654663573275328688),(258,8043748796172604792967),(261,114859537981668596111482906),(266,36572035410388216220696601),(267,214036185039945389884543622185169514101459907418177551),(268,76473782548139624455643293),(271,11806208973589176360985),(278,123709823868961),(279,14905419607257672720418),(281,8191178614880561422481),(284,4612095881731566207007),(290,4422025862299828705672540457263126),(293,66498041368780108440174737),(296,225331384312115152915699851293),(300,83566574952471),(301,14899699826),(303,16617317566374688207582504735411003417),(304,846816880043695580120248672326),(305,869297544567668850),(306,30225322453892447301099559),(308,873790146729820294),(311,124804368777350),(312,338961118836927814842548535442753462722586),(313,14905419600110310195234),(314,873791246241448070),(316,873797843311214726),(319,869297544232173725),(322,1121528813870309570),(325,1116998272919207993),(327,9150404801458388541468),(330,36573843362474465589395478),(333,9150666051479267893363),(335,1121515617918664857),(338,309521584070576445756839034909),(339,29233222134314316329594321042099601097795785900042),(344,990912328974811250),(350,37783396411922195417628697),(351,139104932790453),(352,1135026959979126877),(354,299616249482075199291347124249),(355,1139534413803561113),(356,86747511944829243505246234),(357,11544125578),(359,74961702850859156536295576),(360,11437499272096353927190),(362,127001311109159),(363,86441553675610017862246425),(364,9335092953221707653274),(365,11806461178467179749408),(368,9335038905077571535002),(369,1121528813870129333),(372,136905372786861),(373,1139547609687761010),(376,963853891262038105),(377,1040455771018895529),(380,1121528813870030962),(387,16643981425),(388,9335174024063052259442),(389,136905372663977),(390,1008893188151312417),(391,1121528813870129334),(393,1040434330542112918),(394,1878069771875745884),(396,2434136759790973803798492227059736),(399,136904768397426),(400,9187491980132570366109),(403,11585073224685896048666),(404,9187491980682326179997),(407,1085491218274975904),(408,11289920813158069854226),(411,6899906541266771706006),(412,990912328974688403),(413,401447),(415,1013416580665778321),(417,1794235),(418,100617327632498),(419,67404735729000126688329882),(420,76473782453554135669293171),(421,8892371098751817441474),(422,27506087995559712257204238),(423,106114214764689),(424,1013428126947156118),(428,1116992773347090489),(429,14020088496554242416693),(430,1747451637511389201),(431,2765619107595204950145381918234197714673066010),(434,1085495066498539680),(435,2920951736641185593540425841631257),(439,86446239720617418101612566),(441,1013430327245988043),(446,87421510402187),(447,981883686357368922),(451,69823546729544850863652978),(452,1008911880251736097),(459,11806208973589042167833),(461,1012665177679264893948108488729),(465,1013431426891710658),(468,284755528844466903997535723542),(469,6491138682434297600114784385359897),(471,11806208971389616201745),(475,16107913306),(476,1013419880341561501),(477,120410953375858),(479,1013431425616593053),(481,1826902),(482,1098993770350174322),(483,999886538988003475),(484,9335137974922652303475),(488,122060623519886),(494,1349350269887736214376938461898709597021224982),(500,1139534413803282585),(501,10551803340134145040398),(503,123709890494606),(504,9187564043225978699970),(506,10671538315),(508,1085491218274787473),(510,8523377664980147126387),(511,4523517142111253088184276723220594),(512,708167595791306957865349406752),(514,1013430325702033561),(517,1121520016971808928),(522,9187564043225642893426),(523,9187564045975428800694),(524,1013430876867494082),(525,623996741465770978871184523320),(527,11437526309087280939033),(532,6862873374452841963543),(539,13557293201),(540,75263676024267002279108701),(545,3122240456195116056904715727660354541403062278),(546,1805998431794724936),(547,15503917271),(548,139103322202307),(549,103674280907581367764910105),(550,14899961970),(551,139103724904664),(552,1139547611097522290),(554,16913399932),(555,138554640236765),(556,87971601817739),(558,1022573837773095336522956595222),(559,127008694263950),(562,8265105218154795892800),(566,8523395679932774531207),(567,1035949974448832651),(571,1823976541990764550),(575,18136064199188913963876374),(582,2072795),(583,1486246156249423882),(585,37781108803955435071840278),(588,1135029166519304307),(589,307039356319764441765379637276),(592,986394433817034909),(594,9335052420824926757018),(599,968380033428332691),(601,132504104411281),(605,127008761372711),(606,29319808829440770670043161),(609,108862389870731),(610,127008090284182),(611,842273745766621298),(612,1824012830304206920),(615,10551974491763392094230),(621,12987070831177367224352),(622,1837523629186318408),(623,1008911879848984609),(629,16846119026),(630,15089702383366206349318),(631,7626493056676983223126425174900808),(632,120410684416114),(633,14942425704640249831496),(634,15053106169082507141192),(635,963886882650996851),(636,963870386419859479),(637,14351832620417824284678),(639,222846737750257574251306500102),(641,29319808829440772280672285),(643,79167991570447),(645,15052993577442018517068),(649,14315123814493904920648),(651,1139531664957284466),(652,136905640812658),(653,16913318012),(654,1139544860908806301),(657,127008761110663),(660,27506309415048039130251290),(668,9298280541962209165506),(670,1843395),(678,16926990841650492131713038),(679,12618117929805699014681),(681,1085473624679514269),(693,7932924197847889428614),(697,136904701649097),(698,12654984380961251581974),(700,616564568016516616730908983448),(704,8191345281052122964082),(711,12765583798203610259485),(713,2535585955985303265378411156332566),(714,1121511768487010418),(715,16980361330),(716,14698602610),(717,16711606407),(719,87971601793174),(731,100617260621971),(732,596724881225056973188738842653),(743,9335052420825128337562),(744,123709823377553),(757,123155503587415),(759,76170628670473784838586524),(772,1085473625686122641),(782,1621353595046060072),(783,1859699),(784,136355079839911),(785,284752808613717738307371589654),(786,284753715308100461477128036381),(789,206716307021912),(790,86445058993852977741291542),(795,869281599702442017),(798,1008928924963635233),(801,864778000343236641),(802,10671579275),(803,12953460881),(805,138554640236747),(812,13282160193960348811304),(819,122605681131654),(821,122059079426187),(824,74961702850856956573515928),(827,9187564043222958579827),(828,309519768837001462063827255318),(831,15436316700),(833,13429734148749316948012),(837,15436824666),(839,131957301805228),(840,14966579353),(842,67103463536320647112417437),(852,4464621020978478514208),(853,100616052662407),(864,106114483200145),(866,138005152817266),(868,299610809168213914324107051039),(869,13651694059681800183858),(872,1589849285690908694),(874,9187518982487471423546),(876,1126034061355532402),(877,1085494518420791472),(879,1117027411990839411),(882,1540340479873966102),(889,139104933027954),(890,136905641074802),(891,16980598898),(893,1135045109437907059),(897,626473226634449878832584818869),(906,122060623421638),(921,100615985455218),(930,138004884422877),(946,6369280797389296321101713841291323),(949,15089887040847405711394),(950,67100622273804803150331930),(951,12654876294568583880726),(952,3514655),(953,3547451),(954,136904701403248),(955,284753715345052498618726211606),(957,837768498281513018),(958,1135044010798555251),(961,76473782579687361432887411),(963,3449113),(964,3514649),(965,3547417),(967,277331515939561726010775109666),(971,3547421),(975,8892371094903123878033),(976,41210611579739727426178725123325083668),(977,3547423),(978,14499591230488700059682),(982,986375740105891990),(986,10603585566),(987,3186995),(988,344407298161287724538416036308078697906198),(991,124528251295934270784405529),(993,26296202859679909463449614),(995,3547447),(996,36574286124867380379582496),(998,3383611),(999,3416379),(1002,69520097640877802478682227),(1004,968361891486441614),(1005,968380033428299918),(1010,3547457),(1011,3187015),(1014,12281446446),(1018,3318091),(1019,3579078226246335963158),(1020,4612122915974116999197),(1021,15436611648),(1022,40045447769914318439661676736358326294),(1023,32039338462675541940060166),(1027,931039717331005828323848421448),(1029,37783396492986988307603485),(1030,3383639),(1032,284755528881373903497283764246),(1033,3514711),(1035,3383643),(1036,1245208),(1037,1134992875118633051),(1039,9150449853955188408377),(1040,127008761372854),(1041,69521019991610429048668275),(1045,3514721),(1046,15237447501882203758617),(1057,80273610948714),(1059,3579060201952221806617),(1061,3416435),(1063,35063091916325800731099158),(1067,123708817064096),(1069,132504104575136),(1070,14631493833),(1071,76171477306276166877380750),(1074,14698143858),(1076,100617193595030),(1077,67708074015565954686361633),(1080,9150666030035837517881),(1082,3383667),(1085,1135044561695432818),(1086,37783211994006760236449824),(1103,1139547609687883890),(1104,127008425853143),(1105,139104932790386),(1109,9224385467181820387443),(1121,6937198168602709920719459677266008),(1126,9150593986187641815192),(1143,9335178535360402260172),(1144,1294366),(1153,1135044010865754227),(1156,8356976724428044529208138765180960),(1162,1121528813870399670),(1167,11806208973589243494429),(1168,824250001945419890),(1169,1126002723126460554),(1170,986376289995956359),(1171,27808651527885493341773846),(1177,3383607),(1182,864778000343957537),(1184,1067475719784079514),(1190,1794162),(1192,127006881923187),(1193,8301904116411758010391),(1194,139103322202328),(1195,1753174),(1197,37782916774043986778521632),(1199,8892344075502973329561),(1200,122060422193353),(1202,7896075761092322623542),(1204,71946777714159531832689697108019986472),(1205,67706967116343191293632608),(1209,16107421726),(1210,963870386016215063),(1215,1121515067424448672),(1218,16926990787607296603275286),(1228,96723215973969593341706272),(1229,16107651130),(1249,1135044011470151901),(1254,36574286205931623916429337),(1257,96723216019022085041291296),(1262,16912449583),(1267,963857191877664907),(1275,702640713820807199),(1280,27808651527870649867649046),(1292,124528251295933721028591641),(1295,8043645190834743615543),(1296,16980385979),(1300,4543710409148386094868209466605594),(1309,123709756252305),(1316,14899404935),(1319,103674280907581917520723993),(1320,12550856839),(1322,3383583),(1323,122060623421575),(1327,10551947470165694996502),(1331,3449209),(1332,3088705),(1337,2892063),(1339,576930535424586147048366473271),(1344,12987052816778924843040),(1345,15503909066),(1353,12618469225971206258775),(1358,86441553801713007995387935),(1359,708131022280062442320593084447),(1362,14898749455),(1366,10551947470165694996494),(1368,1008911880251637793),(1371,968374535870169230),(1373,27808651491856696255627278),(1377,160950341171325654495018565647),(1380,123709823869088),(1384,309521584070576447957808676896),(1386,1139513522008596634),(1388,999887088878043281),(1390,132504104542368),(1391,3449143),(1399,37783211917454912755327005),(1408,139103322202272),(1409,36574286084320138514333728),(1410,2629943),(1416,3449175),(1418,26599578080272879938953242),(1423,9150593984536427307062),(1424,3416445),(1431,16779059359),(1432,9334975834338937225364),(1433,8191196629828960985235),(1435,16980361403),(1442,87421510402190),(1444,16980361435),(1445,2048225),(1447,3416411),(1454,139104395829424),(1457,999907979531780230),(1458,1035945575462789254),(1459,127008224501964),(1463,12482723887),(1464,1523770),(1466,1134992875118403645),(1477,240),(1480,15033172015),(1481,1835104),(1483,127008492339335),(1484,16174096433),(1492,1818819),(1496,138554371571884),(1500,13872496542212319518776),(1501,13872496542762679066649),(1502,9298275992726473170974),(1504,16175136877),(1505,9224385467731911786650),(1506,1116998267818156087),(1510,571996609764109550677930729494),(1511,1116976274834137143),(1513,14020088512500852293692),(1524,127008022683795),(1527,19647258430258388293386262),(1530,11585073225236054728730),(1533,11807001702232020680736),(1536,1013416029702013078),(1559,113643639274792352479641625),(1562,999899733328912531),(1569,309521584070535900715876286496),(1571,1013412731167121555),(1578,10551929440923711389721),(1581,27808651491856696322809878),(1586,122060422086854),(1588,138554640236685),(1590,15101149382),(1591,136905372786864),(1592,106115489833113),(1595,13873036977466138624049),(1599,10551803340134145040406),(1605,127008023134358),(1607,999907980135874704),(1608,14899437707),(1609,29319845736440270149648410),(1613,136905574113449),(1614,1396214294534086678),(1615,16926990841650492131721238),(1620,1085494518957400233),(1622,106114214789265),(1623,126455716831366),(1624,139101174235293),(1626,136905372278929),(1627,15101264032),(1628,106115422724249),(1629,139101174210713),(1631,284753715345052483775252078606),(1636,123709554942105),(1638,68008017916567488914604166),(1641,123708011675801),(1642,123709958094937),(1647,299610809352780439751368302624),(1650,10551929453568162258970),(1654,27808651550416138681237526),(1658,14161469587),(1659,136904701575337),(1660,1121523315976364201),(1661,309514329630174497402702397472),(1665,104576695600647841765384221),(1669,1785946),(1677,11437373169657520209951),(1680,14020088505352482938909),(1682,123709958037664),(1684,15101296856),(1687,136905372827879),(1703,72846488039968136470396960),(1707,127000640020519),(1709,9298140884736309698590),(1713,117269494144196338226946082),(1721,1121528813870399654),(1726,15101296800),(1730,13651113095330674655303),(1736,86749319432977109074837529),(1738,1080970024716599440),(1739,1035949974650273994),(1742,1490998),(1743,16107618358),(1745,972895731106177177),(1751,1085494518957547718),(1753,10551929453568162258958),(1756,127008291610829),(1764,1826846),(1765,132504104444049),(1767,37783211944482009621430304),(1768,86742825904327641916506138),(1784,138554640228553),(1785,12214255663),(1789,127005875232903),(1799,136905372786904),(1802,11806479192865622065184),(1803,139104932921525),(1804,9335178535359059812533),(1818,616566985867709920896671506464),(1821,9224439512026951860429),(1831,127558852821207),(1839,1126034609567867034),(1842,103375185313602399407587400),(1844,15503909006),(1845,14899789839),(1851,873796744135131270),(1861,127008761372838),(1863,1040455773166420102),(1865,9663930383),(1870,11437499272096421175334),(1873,127558852731046),(1876,986391685037899935),(1879,963870386017198219),(1880,873798944165191818),(1882,1135039612148326542),(1883,15503450247),(1885,15101296729),(1888,12617969311018801094687),(1892,986376289995923603),(1899,36574286124867380446691360),(1903,999886538719502471),(1905,8264857502583775559738),(1907,837748703112208442),(1909,131948509667345),(1910,309521584070576447957808644128),(1923,15436333086),(1925,107),(1930,1013431976446140561),(1934,138003810549920),(1946,8080547694432385982598),(1958,131951059877985),(1963,123709756276893),(1968,1008925627905581208),(1973,8191178615430451536019),(1979,14698463374),(1981,139101174227101),(1984,136904768463029),(1985,1121523862846480534),(1991,846818694760842776950768074774),(2030,132506654736553),(2031,132506654875817),(2035,11437499272096421175318),(2037,2031736),(2038,98967590600810),(2041,80273610948655),(2042,9799024774),(2043,1884207),(2044,230),(2047,15436562490),(2048,139104932995265),(2051,9187564043226314096808),(2069,139101174407328),(2073,16643981359),(2082,710595718614070529746301829142),(2095,1013416029702013070),(2108,136905574195431),(2115,1013431976647196829),(2116,11437274089915626496022),(2117,87971601784967),(2121,14362001455),(2139,136904701452441),(2148,9298276025712023183453),(2151,16107405340)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577496 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10242068cad1fd9 0x109a01bc015040e 0x5410380370c8e 0x8ac63888bc806f) (w 0xf600a80371132 0x10347f68add1dd5 0x81c00a803d0812 0x2e2a01bc0371132)) (q (w 0x226400a803d8966 0x239411088bd044a 0xf47a64037806e 0x40ac00c8fec8093) (w 0x8ec56e80211302 0x422c002884280af 0x14bc4f940658476 0x80c3ed845b0216))) (q (q (w 0x422c42180a90986 0x136c412880d0006 0xdc3028065140a 0x1fd442040658476) (w 0x1e424e848f0d06 0xf94690858f0416 0xf1c0ff88e502e2 0x226401b86050006)) (q (w 0x3b245028123007a 0x1dcc40b8b210476 0x20bc41288270f2e 0x3b2450282c109b6) (w 0x8ec01b86a100ca 0xf60248057148e 0x1c844bf836b1fd9 0x3bc42140498856)))) (q (q (q (w 0x368c02d846d00d6 0x8ec2ff87d9025a 0x10ac172804880af 0x27cc2a48a45085e) (w 0x3fe42a1823b00ae 0x8ec845403d807a 0x2ccc02288428093 0xf44ce80490d22)) (q (w 0x84410403d8476 0x3fb2022cff90c3e 0x844c080190a2e 0x35c0e48a468093) (w 0x150c44c8fdf0092 0xf448284470f3e 0x3fe402288a1140a 0x267402285991716))) (q (q (w 0x11602285ff04b6 0x1fdc02bccb911c9 0x1144f98121140a 0xf448280211302) (w 0x13bc353880680cb 0x227c3aa8a450dc2 0x132437b84111076 0x14042d682c10b62)) (q (w 0x11cc296860b09b6 0x2c545338b11104a 0x2a740c3879d14aa 0x1fdc4728065133a) (w 0x27cc09080371446 0x24140108981008a 0xc52032ca05007a 0x1a654e879b0d46))))) (q (q (q (q (w 0x291c03481e71339 0x383c45186e11482 0x152452287210872 0x181431a80650a86) (w 0x24140108981006e 0x281402289f3007a 0x5e402b40659ff2 0xdc00f82c11402)) (q (w 0x241401089810242 0x281403284d7007a 0x239202bc04513e6 0x249c16085b51976) (w 0x19426b8057133a 0x27cc0908037140a 0x24140108981008a 0x3641bd4057807a))) (q (q (w 0x1e743e78adf076a 0x48401b8ce50f36 0xf4482804513e6 0x844c0899d0656) (w 0x1b7c800868e80cb 0x1d5408282ed0962 0x5740f181e50eae 0x5dc47282470822)) (q (w 0xf4482806502e2 0x19602b8729133a 0xdec54083e1002d 0x2b7c4128bf5064e) (w 0x1e6c3ce8a550f9e 0x23940bb84cf039e 0x24e403285ad0bae 0x52c20e80371446)))) (q (q (q (w 0x241402289f30242 0x26741958057007a 0x5a032c0211302 0x82c1bd8a8107be) (w 0x2c8456f882517ea 0x1e6c3ce8a550f9e 0xcac0908ce502c6 0xf8c0168444802f)) (q (w 0xb61d283190f96 0xb6016835706b5 0x182c15085450a8e 0x20947f3837b1502) (w 0x1e7452a8b2115be 0x213a034c32b0f36 0x1ae26a86e70a8a 0x1b61bd82fb01ad))) (q (q (w 0x151c305882f0f8e 0x1144f98121006e 0xf448280211302 0x8c04a809c80e7) (w 0x21cc3e3837b05f6 0x2e2c8038ff880f3 0x187c522802d053a 0x1a46d9807900e6)) (q (w 0x52c00b817f0306 0x194523806b083a 0x27cc090899d0656 0x260401e8905008a) (w 0x24e451180370042 0xdec0118476805b 0x20bc1f187c704e6 0x2a041c9838b17a6)))))) (q (q (q (q (q (w 0x1a46d98079005a 0x52c00b817f0306 0x194523806b083a 0x27cc090899d0656) (w 0x260401e8905008a 0x24e451180370042 0x2e2c48a8ff8802f 0x20ac5408a450047)) (q (w 0xdc00b8d1b0f8a 0x26044ce832b0c3e 0x27cc01e89050042 0x26c06b4017808a) (w 0x288c49c850b09da 0xf4482804513e6 0x11cc01280da805b 0x4843118ec1004b))) (q (q (w 0x204c0b187c300be 0x1a61958d1b0f8a 0x24e43e18163005a 0x267419580371446) (w 0xf448280211302 0x5c2df804513e6 0x3392035c065148e 0x844c08037005a)) (q (w 0x1144f9803d120a 0x1e7456f806c805b 0x4844ce832b005a 0xf448280211302) (w 0x5c2df804513e6 0x3dda016c065148e 0x1e74588852f08b6 0x1f1403640738122)))) (q (q (q (w 0x3b04012852e80f3 0x33940c180791026 0x48401b802d00e6 0x241402b804513e6) (w 0xcac5118939007a 0x16fc0108981133a 0x960328a47002e 0x13d428584730a5d)) (q (w 0xa3406b402d8b7e 0x1daa039c0211302 0x13b45fa83e307be 0xdec150802d00e6) (w 0x1e743e78adf1622 0x1ac0128db30f36 0xcac0328a47002e 0xdc5118939133a))) (q (q (w 0x260402289f30242 0x5e01e89050042 0x5e00b834300ad 0x2e2c7fb8fdf0091) (w 0x15c00b894c804b 0x1f1c64e86d8802f 0x182c3e4882f0dc2 0x2e2c1878ff6805b)) (q (w 0x3fb201ec02101ae 0x2e2c7fb85531fbe 0xf72022c0d7046a 0x6c12f81870656) (w 0x24e402289050222 0x26041ca80371446 0xf452285590042 0x1164728017117a))))) (q (q (q (q (w 0x11e424f87370935 0x2eec38c860b0a12 0x295423f8a67104a 0x26140f782650f3a) (w 0x4442ac8395193e 0x3fb4360814080af 0x3fdc4318fdf0f46 0x35c01b8bbb1716)) (q (w 0x2414088803d148a 0x5c45e80211302 0x3e417d87a080cb 0x24e404d84fb0efe) (w 0xe5406b80370c0a 0x2604088803d148a 0x5fc00b88bd0042 0x182c00e844280d7))) (q (q (w 0x2b7c412815306f2 0xe543ce8a550f0e 0x1ba4035401d8ab2 0x239452380650dd6) (w 0x15c0c1801d03e6 0xf452280d7008a 0x241408889391446 0x5c45e80211302)) (q (w 0x41c1254065806e 0x104425285d70b9e 0x740a085fb00ca 0x24e402b81710306) (w 0x291406b80371446 0x11450288e5007a 0x844c089050222 0x13fa00ec017117a)))) (q (q (q (w 0x26c3c48771019e 0xddc2a687c500be 0x26742508323042a 0x24e44828111003a) (w 0x26041ca80d7006e 0xf452285590042 0x28144728017117a 0x17f434a401d808a)) (q (w 0x1d747f384ea80af 0x16040a340659266 0x2eec2d686e3001a 0x19441288590c16) (w 0x42c5238057133a 0x65449281ff1962 0x281400e85fd046a 0xe5401b89d7008a))) (q (q (w 0x29142ac80211302 0x239400b88bd007a 0x11641d861c803b 0x142402bc2ab0992) (w 0x2eec38c847b093e 0x209442c81530c16 0x1962ac83950f0a 0x1944998fe71299)) (q (w 0xe5406b80371446 0x5c45e803d148a 0x27ca032c0211302 0x106c02186571d46) (w 0x165c3048a471132 0x1a5c48282890c06 0xde45c5869d1fee 0x295449982d71fce))))))) (q (q (q (q (q (q (w 0xe5406b80370c0a 0x5c45e803d148a 0x7420480211302 0x10e0328a0511ca) (w 0x11f424f85af00ad 0x21640a9860b0e32 0x28140218785104a 0x35c01b8a2300ca)) (q (w 0x15640108981072a 0x5c45e803d148a 0xb0477682628087 0x24147bd8193148e) (w 0x288c49c8a050036 0x844c08395006e 0x22f401e8a450ab2 0x267400e88e5002e))) (q (q (w 0xf3400282ca80af 0x267402b8731033e 0x7420482810086 0x814421401d91ca) (w 0x7fc0c88193032a 0x24142ff84af046a 0x42c08b811113e6 0x844c088e5003a)) (q (w 0x233200ec017117a 0x3fdc2628c8b10ba 0x42c01e80d70c0a 0x5c45e811713e6) (w 0x160a021c0211302 0x322c5a4850f1be2 0x35c5c58ff7098a 0xf430280430bfe)))) (q (q (q (w 0x260408b89f30216 0x10e00b88bd0042 0x16b42e18025148d 0x153a012c01d01ae) (w 0x3a8c32989f308b6 0xde438c82890cae 0x20a43e3880d14ce 0x182c7fb882f104a)) (q (w 0x15641ca80d7004a 0x22f401e8a450086 0xdc0108981002e 0xde425d89f2804b) (w 0x20bc41287c708ba 0x35c3058ed71fee 0x29140218559072a 0x260400b88bd007a))) (q (q (w 0x9430f80370042 0x6fc0e18bf480af 0x1f043c487cf02a2 0x2e2a032cfe70f8a) (w 0x7c19c83490792 0x291c3948065133a 0x16b42da85c3140a 0x74021802500ae)) (q (w 0xf452283950ab2 0x844c08017117a 0x31dc4e94017806e 0x24cc00ec7dd10b2) (w 0x290438783711fce 0x5c4db80370d52 0x5c01b801c804b 0x187406b401d8e1e))))) (q (q (q (q (w 0x1cac70c403d853a 0xa8c31d86588087 0x3fb4021899d1d3a 0x132400c883b007a) (w 0x1b8c23c849f148e 0x1c5c38c8bb90dc2 0x1f743f0893314ce 0x1aa452085ad1446)) (q (w 0xf600b89b7006e 0x3a7200ec9330039 0x1aa4520801d0676 0xdc400b89b7006e) (w 0x1ad432e8ff88087 0x10c4ce872b0e06 0xdc3548a4113ae 0x10e17f8017136e))) (q (q (w 0x16a42d385f909ed 0x114c25884a901fe 0x67c3988d4f1762 0x10c1608b7500b2) (w 0x1aa452085ad0502 0x274c4db82db07a6 0xdc3878371007a 0xc8c1e74043802e)) (q (w 0x353c34e80b702b6 0x1c5c42c80d710ea 0x1b8c1f3819f0e62 0x291c1608b7500b2) (w 0x288c49c8fed0032 0x274c16d82d307a6 0x290400e870f007a 0x5c4db80370d52)))) (q (q (q (w 0x3fe200ec04306e2 0xdc44e982ff1fba 0x7400b80370e1e 0xdc01e86a91482) (w 0x22ca00ec017136e 0xf0a01ec5ff0bd6 0xf2021c03d0a96 0x17fc02189eb031a)) (q (w 0x1d6c72f8720807b 0xf62fa803c8087 0x2b5428e83230d95 0x5c42d6817d11d6) (w 0x212c40883a90396 0x203c08987a318aa 0x180c461890b102a 0x842ff8a1b1416))) (q (q (w 0x32a02bc03d0786 0xa9a032c75b09ae 0x1ae3f287a30f16 0x1ce1cf80651a15) (w 0x203448440798002 0xe7c01e80f502aa 0x2161ed8c4280fb 0x1aa403e8993141a)) (q (w 0x404ac03d073e 0x23c203cc03d00f2 0x15c03c809b8226 0x1ca03cc6030786) (w 0x15c1e18001007a 0x6c410b8c5480e7 0x1fe443187a30f16 0x24a447e8a0d185e)))))) (q (q (q (q (q (w 0xf41cf86a900fa 0x26b404989be80fb 0xf0c010807300fa 0x1e41d38057007a) (w 0x1ce30183c30136 0x14b40c2806b1029 0x135c08982c5073e 0x27f430188ff135e)) (q (w 0x15c039892d141e 0x17ec01e83c30042 0xc8c145825e80af 0x5c44d18ad5003e) (w 0x23ac0be8ce514be 0x205428188110f46 0x180c461890b022e 0x282c5178945130e))) (q (q (w 0x17fc02b8957007a 0x116c225826080d7 0x281c30f868b179a 0x17fc4ab806512ee) (w 0xe9c03e40658d52 0xf41ac8065012a 0x1962ff84f912ae 0x61c2d9896512d9)) (q (w 0x23cc4bb82c51022 0x13e44ab83950516 0x91448b801a80e7 0xa542c481870c4e) (w 0x135c40883a9058a 0x45424f806880f3 0x25dc4c98fe70f8a 0x1a603c892913fe)))) (q (q (q (w 0x23f447a857501e9 0x6a034c06911e6 0x246c4b789b10752 0x6a03cc8f7135a) (w 0x262403ec9491466 0x36ca04ac3a902aa 0x170c04dcce5042e 0x218c76b87a30f16)) (q (w 0x25dc5068c2f0dc6 0x273204ac0951252 0x25447988fd177a 0x1a41d38079003e) (w 0xf427c806500e6 0x1ac2ff805712ae 0xa9c23240658c06 0x26543ee87850f46))) (q (q (w 0x61c0c2845d102a 0x13e41ca81d500a6 0x25e426b82c5139a 0x27f430188ff1436) (w 0xf4032892d141e 0x17ec2ff805712ae 0x2054232805c80a7 0x17ec4fe8f8f02aa)) (q (w 0x44c0108d9d072a 0x23fc50d81590426 0x14c4ab80310c06 0x1c2029c03d0bfe) (w 0x49426d4057880e 0xf5c1cd815080bb 0xcc43c083b101f2 0x127c3db844509ba))))) (q (q (q (q (w 0x182c28984d309b2 0x2094239852d072e 0x1f3c3c38b110fba 0x1e6c3ce8a55108e) (w 0xdc44d181cb030e 0x844de8945145e 0x242c50581130fee 0xf4c2638dce80cb)) (q (w 0x1c452990c9005e 0x23ac0328a5100ae 0x27e448581130fee 0x180c50589e30bfe) (w 0x44c3fe88f0805f 0xf478588f1133a 0x342c5c585ff12ae 0xf4029802f0002))) (q (q (w 0x1b8426883c480cb 0x16d40bc8ed71926 0x27ec1e982bc80d3 0x1a446c805700e2) (w 0x26ac4f488fb073e 0x15e09784410042 0x15c478839f017d 0x19400085ff14a2)) (q (w 0x180c01e8053005e 0x18f2000cb930bf6 0x6a000c0010042 0x14447a801b8376) (w 0xbe4b68917132e 0xb441284d11059 0x1962016c75b0c16 0x13bc41d86a70c72)))) (q (q (q (w 0x136c26985b10992 0x2094239852d0c16 0x29544238a671622 0x23cc52f81870f3a) (w 0xe844bd897712da 0x299c3154051872a 0x297c0c3879d07ba 0x1446ce802f11e2)) (q (w 0x3fac68585ff12ae 0x4029803d09f2 0x3672017c6030bfe 0xd7c4b940518002) (w 0x364467288f080af 0x1d6c3dc858700ae 0x255c2d686a9083a 0x1f448640578bfe))) (q (q (w 0x16cc2da805700cb 0x17fc4ab802d074e 0x13e47f580511a16 0xbc2ff8053007a) (w 0x146301800106b2 0x26c40b9801b11ed 0x6e30183951236 0x6c00f860300c9)) (q (w 0xe5401685b30b6a 0xf46ce81171fd6 0x17fc000895700a6 0x342c028802f074e) (w 0x2e4c01885fb1726 0x36140de40018bea 0x16cc26b86e301a6 0x136c4128875101a)))))))) (q (q (q (q (q (q (q (w 0x2c44050852c8037 0x2062016ca6715be 0x9c17540018002 0xbe00085ff0de6) (w 0x18a018c2e90001 0xe12028c5ff0eb6 0x17fc0208013028a 0x264c04989a480a7)) (q (w 0x19fc1d4868a80af 0x3d8447784130cb6 0xafc70b802700c2 0xf42ff875b0dfe) (w 0x18d405740278002 0x1a2c2c9851a80c3 0x14c013805700c2 0x166c4ab8113007a))) (q (q (w 0x9e00081eb0bfe 0x14e13e80f11ff1 0x3e3c4fe876f1329 0x255c089803d004e) (w 0x17d400080530bfe 0x28143bb86d4804f 0xf406b8f0b0d2e 0x17fc4ab81130002)) (q (w 0x1a2c3bb8ffe80a7 0x255c089803d00a6 0x291a013c0270bfe 0x3c2c5c98a050346) (w 0x1d6c02881f5005e 0x14e2ff800102f6 0x182c2d682eb0a35 0x29cc000803d09b6)))) (q (q (q (w 0x71c345811314be 0x1d6c02881f51ffe 0x255c029800102f6 0x9e01385f50bfe) (w 0xe3c62a8185054d 0x265c3f287a30f16 0x20544b6898b122e 0x14608980f50eee)) (q (w 0x1e243b887dd054d 0x327c3e289330306 0x264c1c7832b1fce 0x24a44ff89ad12ee) (w 0x57a028c11300a2 0x9c02880538a32 0x17fc000803d12ae 0xc8c8448d9c80c3))) (q (q (w 0x2c4429684d10db2 0x146401e875b15be 0x297c7ff40638002 0x1962ff89570226) (w 0x287c1d581d9054d 0x24a44ff89771326 0x44c0f98c5500be 0x18c3f0879d00ca)) (q (w 0x14408980610ff6 0xf42ff8957004e 0xbc26d8a4680bf 0x20941388693142a) (w 0x367c52f818714aa 0x17fc000803d076e 0x1d6c0fa82e91336 0xbe2ff800102f6))))) (q (q (q (q (w 0x20940e384db0a35 0xf43458a5f14aa 0x44c01783091ffe 0x5ec02f875b03ea) (w 0x17fc4ab802700a2 0x9e2fa8001007a 0x199c4f380e71245 0x17fc3ad83350626)) (q (w 0xcda017c0010b36 0xbc0788013028a 0x4e000859b0bfe 0x4c017c2e91715) (w 0x9c7fc800103d6 0x9f430f90068027 0x17e0098b8b0002 0x2c406a8e93197d))) (q (q (w 0x35c5c5805f02c2 0x25d44ab8001007a 0x17e7fc85ff0026 0x5d433b82dd0381) (w 0x3fdc14080011716 0x4c013805f01ae 0x143c2bc871e8027 0x1e8c62a81710086)) (q (w 0x1654268852d102a 0x255c000803d0a32 0x2392021c5ff12ea 0x424c5c98a05097a) (w 0x5ec01e859b07fe 0x1a5c3ba8f0b0bfe 0x7d202fc00101ae 0x1d6c02f8043005e)))) (q (q (q (w 0x4009817b004e 0x17ec2fa8ff90bfe 0x4e2fa863d1b92 0xdbc3bd84110165) (w 0x7c000875b0eee 0xf407a88150f46 0x13e447885ff12ae 0x53a013c5ff0042)) (q (w 0x1bf435e857d0c36 0x33dc331871f0dc2 0x3d4407884b004e 0x255c000803d09ae) (w 0x9e2ff802109f2 0x26544cf86c11dcd 0x20543d1877706de 0x25cc2ff895701ea))) (q (q (w 0x8427c803d004e 0x17fc00f80012002 0x9e0009001076e 0x1b2017c0571329) (w 0x36741fb83cb0646 0x3d440a87c70eb6 0x844ab84f9007a 0x7dc1a340438bfe)) (q (w 0x31540b8802f0086 0x9c3be8cbf0eee 0x3d440a87a30002 0x844ab84f9007a) (w 0x2042021c5ff0026 0x2e2a02bc8ff1ab6 0xbc0b88941082e 0x15c3bb8c550086)))))) (q (q (q (q (q (w 0xf407a88150f46 0x17fc27c89570002 0xbe00980270042 0xbc1db82e30001) (w 0xba41db403d8026 0x1df4017803d06fe 0x9e0098001004e 0xbe01380530001)) (q (w 0xbc0fa80311715 0x9c0bd85ff0eb6 0x3fe42fd86030002 0xd3c4b540018bea) (w 0x18dc037830d10d6 0x180c00082070026 0xb42000c8190bea 0x4843bb40138242))) (q (q (w 0x17d40018000804f 0x6e2001c5970003 0x130433580890172 0x119c5b386db1142) (w 0x2e4647402f8002 0x117c74584670db6 0x6cc36d40318002 0xf4c0178b62807b)) (q (w 0x61c0f58aad1ba2 0xbe00080d708ce 0xb22021c0011cd5 0x26dc0218aad005e) (w 0x148c23380d71e16 0x2a4c25c402f830e 0xd343ce848b1622 0x14e00084d7155a)))) (q (q (q (w 0x10c3ff845b0a51 0x47c2d880530132 0x15243bb8c930236 0x2e4c7858a451272) (w 0xbc4ab84d701ae 0xbe30f8b71030e 0xfe402782c90801 0x255c0c382c5117a)) (q (w 0x3c2c018899d148a 0x14f403d861f01ae 0xbe00081eb005e 0x2fea018c04f0c59) (w 0xb414a87e10cae 0x255c09089a3038a 0x1e7401888ac80af 0x113c2a1802d00a2))) (q (q (w 0x255c26b812100ae 0x268c4b6881f007a 0x187c017898f1316 0x187c01e40318002) (w 0xcac09081d2807b 0x26f44c38a45153e 0x14626b81871436 0x152419583911451)) (q (w 0x43b64057963e 0x7ac02b80530122 0x9a029c4d7030e 0x14c4b789af0a92) (w 0x9c6ce405180a2 0x255c028844f0a86 0x12640178031007a 0x8e452340278002))))) (q (q (q (q (w 0x1c54632402f936e 0x45d440318002 0x40138596807b 0x2dc4785802e804f) (w 0x150c6a74027804e 0x31b46328d290952 0x342a028c0010062 0x29a43894027804e)) (q (w 0x1abc17f86571c2a 0x1c4a029c6e30d66 0x1f945338e151732 0x19f439d887310de) (w 0x14e37183db00a6 0x3a2c727854314ed 0xfe41674057888e 0x2e4a02fc0011752))) (q (q (w 0x24086805f0436 0x401381eb040e 0x26bc785801480c3 0x24086805f00c2) (w 0x40f58027040e 0x15242238956802b 0x545c540278a86 0x17e000875c802b)) (q (w 0x19e2030c24d1af9 0x48401640638242 0x1a60b88bc280cb 0x233c147806311d9) (w 0x3a2c09c826880c7 0x15a035c523000a 0x187202bcd9d0722 0x20e410c871308e2)))) (q (q (q (w 0x1e944728fed0dc2 0xf5c1ec87830eaa 0xb646d7406d87a6 0x126c0cc84fd01d6) (w 0x1be39a858511ca 0x1f7452a8ac307d5 0x8bc038c1770846 0xf403785bd0992)) (q (w 0x1ce00285231086 0x7c447282f500e1 0xb840b881991ba2 0x1cc23880eb09d2) (w 0x2a042d6849f00da 0x32a401e882f10c6 0x187c29188430a92 0x1b60808729000a))) (q (q (w 0x7c40f9811f09f5 0x572039cd6305ea 0x6642eb80e5011a 0xf643c188e51fda) (w 0x1e8c039842307a6 0x1ca4080806d0fca 0x187c29188431952 0x112036c001000a)) (q (w 0x218c389847909e6 0x1cc70a40458a92 0x2b4402287e50f46 0x1b452383db0dc6) (w 0xe6406b8f0b117a 0x255c2a4839d073e 0x11630f803d00d6 0x1bc17f83d900e1))))))) (q (q (q (q (q (q (w 0x127c32b84790d6a 0x20bc4318a810e32 0xf54039406d8a92 0x1f943d18421084a) (w 0x210c523810100da 0x11404280d71e16 0x15245b88523000a 0x187c01e806b12ae)) (q (w 0x3c2c51140459fd6 0x114785893880db 0x1165c58b9300da 0x119c09d84291799) (w 0x1b66dc898f088e 0x3fac02283911b39 0x484012406f802a 0x3c2c50a89810a92))) (q (q (w 0x2dc402b895700de 0x187c7f58015008a 0x1a6c3f640458312 0x114087406f936e) (w 0x1c60008b96808b 0x116022894d0029 0x427581af10f5 0x2fa4524826e80e7)) (q (w 0x7741c340798002 0xe8a03ec5c70b92 0x8b46f885cd0016 0x3d5c867400b83d6) (w 0x190a046c207041a 0x2c04005808d1eae 0x81c022801503d6 0x23651d88e48017)))) (q (q (q (w 0x5402287291695 0x15fc66684be8127 0x400284530922 0x291c1cf8084812b) (w 0x1a6c014899d148a 0x148c06b809503f2 0x150c564861f00d6 0x24c6f883a31a52)) (q (w 0x1140f5803d002a 0x1a037cb8b00de 0x1bc0008207210e 0x542268015008a) (w 0x2a943e140078002 0x9645b8832b0c46 0x150c0fc89570516 0x4044aa84191b3a))) (q (q (w 0x11400a84490b96 0x1be5c58001000e 0x165a049c3730561 0x26a037c00100de) (w 0x218c3ce88ad0f16 0x1c5c0328121009e 0x1b8c4ab819d07da 0x207c4d2806d1886)) (q (w 0x187c2c289171346 0xe8c6948d9d0a86 0x14f400a806f1be2 0x1960008007008a) (w 0x1b6145825917dd 0x18c22d81771629 0x159424889570972 0x150c0ce806d03f2))))) (q (q (q (q (w 0x34a46ce80650656 0x540378df10746 0x400380450a7a 0x294c3df88c480c7) (w 0x9641bb86791266 0xcac031804f0516 0x34a42a18d9d00ca 0x5429e8df10746)) (q (w 0x4003806f008a 0x1140038d9e808b 0x196022899a80c7 0x1b64388391060d) (w 0x194036867908a9 0xa6c4ab80630242 0x1bc003861f008a 0x24a003c015129a))) (q (q (w 0x43a00ac44700fa 0x35f2003c00b000e 0x1c7fc400b840e 0x11600084c0800f) (w 0x14e0008cd500a5 0x475a800110bd 0x7ac1fc810c80c7 0xc2c20a40658002)) (q (w 0x4362875c80db 0x106174804080df 0x101203ec0011e29 0x95401c409384aa) (w 0xe62a1807d196e 0x16b430586d11cd1 0x150c0028079001a 0xeec645810b088e)))) (q (q (q (w 0x846ce400d8002 0x1f6785801680f3 0x118429783a31d75 0xa244a8845b0876) (w 0x1e7456f8b110026 0x255c03c81211b66 0x3a4a04ac07d1726 0x48463f8f0b011a)) (q (w 0x14ba046cb9300f2 0x2b7c588801305aa 0x1e4090808d0f3a 0x4e04a807d12ae) (w 0x254009803901ad 0x2dc44a6807d1726 0x4c30f88208027 0x345c940398042))) (q (q (w 0xe4039803f002a 0x360f580210026 0xb1c4af83f900ed 0xcac0c382150052) (w 0x2e4c4ce8a45140a 0xf478580d70042 0x2e2c03c800103d6 0xb3a009c07d001a)) (q (w 0xa6000804f049e 0x411424e83930f1d 0x348462d820b064a 0x291c40d849307ca) (w 0x2c843e781871272 0x12201cc8e50f36 0x2a7201fcfdf039a 0x255c01481210072)))))) (q (q (q (q (q (w 0xe65028a45133a 0x206c4a9848b1575 0x65c0438a830086 0x281401f803908ce) (w 0x35c34b8b93133a 0x4c4c08b8b007a 0x84006807d1e16 0x4e30f8914801b)) (q (w 0x69414240398042 0x3401c8b8a807f 0x3f7c1748fec8093 0x12432d831f1e16) (w 0x2e4a006c00d1716 0x3401bcf0b006e 0x1ce18d832e8093 0xc6c1df8f0b13ed))) (q (q (w 0x1ec19786151be2 0x340338001040e 0x3602480211716 0x115a00bc0171429) (w 0x2c0430a8671090a 0x24c03f8cb70816 0x65c01440498002 0x1de000824f0652)) (q (w 0xc41f784b51b2d 0x403f8cb70c2a 0x360068ff88063 0x5a03ec00115b1) (w 0x152400d407f9e16 0x5847c0842a8037 0x23656e865b06ca 0x1502049c00d1e0d)))) (q (q (q (w 0x425c40958002 0x26e00084be8133 0x96a04ec0010401 0x4648409f8002) (w 0x28e0008b368143 0x1d92052c00108dd 0x471d40af8002 0x2ce00089608163)) (q (w 0x160205bc00118c9 0x476f40bb8002 0x30600085ee817f 0x3daa062c0011a49) (w 0x419440cb8002 0x3460008670819f 0x30d206ac001059d 0x425240d98002))) (q (q (w 0x386000823281b7 0xf1a072c00103f5 0x402740e78002 0x3be00083d0809f) (w 0x2922078c00114ad 0x40d440f38002 0x6000805a81f3 0x196c18f82e902c1)) (q (w 0x153c45e405b8072 0x1240184101948a 0x24e04982430063 0x592081cd57083d) (w 0x3f7c02d41058246 0x3600688f080b7 0x2914523880b11c9 0x1a6c03b8a05133a))))) (q (q (q (q (w 0x90c06b807b0092 0x12603f8b8b001a 0x2a413c80fd0209 0x1a6c02a80ef1fda) (w 0x3adc6be80d510b6 0x1cc06b8087196e 0x37c47ef82430062 0x124018800310ca)) (q (w 0x2e2c03f800d0486 0x3402d8092801b 0x1fc29e807f1716 0xc84005400d80f2) (w 0x8dc067400b840e 0x2e00580808093 0x383a02ac5b31c69 0x239202dc1a5053e))) (q (q (w 0x13da03cc8bd043e 0x36c0f1851501f6 0x40c38c40818bae 0x255c17888bd0202) (w 0x226411188e48127 0x36e006810e819f 0x35c00680070f69 0x8c40ca808081df)) (q (w 0x34c45e83d3140a 0x15c4ab811719be 0xdc430f8025003a 0x29145e280031272) (w 0x2bc2788842804b 0x745028eb7000a 0x20ac30585ad0b6a 0x1f743f186e10f9a)))) (q (q (q (w 0x23941ec891f1606 0x2f145228027004a 0x1a6c34e8b91133a 0x35c06d800d1fee) (w 0x24a012c03701de 0x203453386850832 0x1f743f080b51266 0x73422780790a86)) (q (w 0x267403d83e9046e 0xe447fb869b0a7a 0x9407780d701b6 0x9606b90331716) (w 0x2e2c01283710025 0x212012cff90006 0x291c5228bc5004e 0x2dc406b869b1722))) (q (q (w 0x3fe4012800d01b6 0x3adc0084057806e 0x16b427580050176 0x1fe43058a0511ca) (w 0x1f8c013882b00ba 0x291c02c8a45178a 0x1ed403389b7133a 0xdc406b869b1722)) (q (w 0x15c0068007004a 0x14a008c0371ff2 0x37c429e80830746 0x344db8b8b1ff2) (w 0x15e0128a47133a 0x5600a846700a1 0x150c0fc84ad0169 0x24c11e8cc91afa))))))))) (q (q (q (q (q (q (q (w 0x20345338057002a 0x1f743f083b91266 0x1644828a45178a 0xdc406b869b136e) (w 0x37c429e800d000e 0x2e2c0128ff90022 0x34419f80ce802b 0x26dc482832f0772)) (q (w 0x81c00480d70d36 0x4429e8df1002a 0x3fe4012800d000e 0x9a46b940079716) (w 0x2534502401184de 0x267452380550c3e 0x2e4401b8915136e 0xdc400680d70d36))) (q (q (w 0x3fe45c58007004a 0xe3c370887c802b 0x267445e907907b6 0x35c34d89dd136e) (w 0x34a433e82070aee 0x3469789c31afa 0x2e2c7fc8007004a 0x3b43ea4007802a)) (q (w 0x5609f8ab70706 0x9605480a10139 0x1563f3880d1cc9 0x22f202bc0071b39) (w 0xa941cf88e50f5a 0x210c5238135010a 0x123406d869b133a 0x3fe46fd80d7004e)))) (q (q (q (w 0x40cc002805701de 0x33d41fe405981ae 0x19e233813f012a 0x42c45e8a4f01e9) (w 0x11640c88b450462 0x1543df40798152 0x226445e835d0996 0x30c0c780e101ba)) (q (w 0x16d42d788e500f2 0x19c4ab80d309ae 0x9c0778dfb0c6a 0x3fe402b80db1716) (w 0x28144eb89391446 0x40cc06b869b00b2 0x15606b8b9101ae 0x25a202cc0ef10ca))) (q (q (w 0x20bc180830305de 0x182c1ed8cfb00ba 0x267450282c1148e 0x9c05e80071446) (w 0x1b92013c00d01ae 0x2a41fa80450216 0xc34d802680bb 0x16402a8ff901ae)) (q (w 0x9e06b8b912066 0x12341a5805313b9 0x36c7fc853d01ae 0x14e0138b8b16e2) (w 0x119c40c839f00a1 0x22f422581bc80a3 0x2dc22d869b140a 0x1444ab857f08a6))))) (q (q (q (q (w 0xfa422785430166 0x2cbc06d80530df6 0x3bc06b8b8b0a7a 0x2f02029cff9004e) (w 0xc14490895b0c92 0x10dc05488990186 0x16e4245809b18da 0x281440d88e5148e)) (q (w 0xee45b780bd0d36 0x14f44328df11d6e 0x15c02980031716 0x3bc7fc80d7001a) (w 0x9e06b9033004e 0x7b403a812b0191 0xf40614053840e 0x1aac02980cb08b2))) (q (q (w 0x1bec4904053840e 0x37c1d180c30c42 0x35f406280a90286 0x1ec0b58df1165e) (w 0x14c5c5853d196e 0x9c1038d9d0d56 0x1c0068ff901de 0x35cc67c8040800f)) (q (w 0x9e32d8e170c3e 0x31a40b08f8101fd 0x170c472819905d2 0x2e444db8a471c6a) (w 0x9a41f88b710d36 0x187c6b98cf9029e 0x9c32d859b000a 0x2e2c06b803d1ff2)))) (q (q (q (w 0x14e006800700ae 0x2dc434d802f1409 0x3fe40138053005f 0x35c02b8007001a) (w 0x2c469740539716 0x13c436c86f50a72 0x442758451068a 0xba02ac59b000a)) (q (w 0x15c02a800d0006 0x3fe406b803d00a6 0x26a017cb8b000e 0xbc3da40538c96) (w 0x2e418e402f81ae 0x187c179809b1afa 0x31bc013864b08ae 0x347fc865b05d2))) (q (q (w 0x2e2c017800700ae 0x32a40378c9a804f 0x3fe417482f902c2 0x2e2c0038057004e) (w 0x2247c081e8804f 0x37c02d816106da 0xba485b8e0f20f2 0x2ac465a803b0cb6)) (q (w 0xf400681590712 0x9c10380071716 0x3401e80270016 0x21a418e4027800e) (w 0x3b45ae825d1662 0x13405380d901c6 0x543ea83831046 0x3409f81330aba)))))) (q (q (q (q (q (w 0x1c0da805f0b36 0x3ac200ac0270006 0xf407280a5195e 0x6d4059859b002a) (w 0x1c02b8027091a 0x385c02040159716 0x5432d8d7319f2 0x15c5c580030c3e)) (q (w 0xba418e4003800e 0x9a40d380a718de 0x6946b98cf91e6a 0x187c37d80051ff2) (w 0x15c02f859b001a 0xc00380271716 0x460d28010802b 0x166c00880a900a5))) (q (q (w 0x196c02b80270006 0x1ccc0038b8b1ff2 0xe02b8027002a 0x17c18e87450ba1) (w 0x3430f801319f2 0x31bc174865b004e 0x2e2c0038ff90006 0x17c3628d728023)) (q (w 0x174418e9079055a 0x31bc008806d01be 0x2e2c29e865b05d2 0x340018ff90ae6) (w 0xe9c001c027000e 0x360518002800f 0xa008c3f70005 0x64c00140138356)))) (q (q (q (w 0x9e0d08002802b 0xa017c3fb0005 0xd04001403b8e62 0x1066238002807b) (w 0xa026c09f0005 0x1c77140559d52 0x15e07b8002800f 0xa02cc9230005)) (q (w 0x2884001405b8686 0x19e528800280bf 0xa00fc01f0005 0x9fc001406d8336) (w 0xe023800280df 0x334a003c06d000d 0x13c06a40118022 0x5aa023c009040e))) (q (q (w 0x2c144cc406d84ae 0x2f3c17d82f506f2 0x28743648a5280f3 0x6c4de407b937e) (w 0x20648d89ad135e 0x20e4fe86c91415 0x114245845b19d9 0x422042c0910136)) (q (w 0x135c042817d0722 0x48403d80810106 0x94412688d280f7 0x2064d6888709ae) (w 0x1a6c4db8bc50239 0x26dc5e281188107 0x1a6c17d82f51722 0x20844ab81210106))))) (q (q (q (q (w 0x21606b861f122a 0x150c28780691629 0xe8c075845b1a52 0x2146f888ab008a) (w 0x48404180910076 0x187c48a882112ae 0xbd403d404581ae 0x1a64ab869b05f6)) (q (w 0x20403c82530a0d 0x1a404d816b0916 0x20c0488097008a 0x4840068b8b122a) (w 0x3fe430f882112ae 0x1a6c00b404581ae 0x281468188e4802f 0x1e6c34d8b4f148e))) (q (q (w 0x189444740699b66 0x26c03688790916 0x1dc0348091012e 0x255c022805b002e) (w 0x3406b861f1042 0x37cc06b87b51ff2 0x244029401781ae 0x150c0a48f82808b)) (q (w 0x135c32d8e0f1206 0x2814022803f13e6 0x1a6c5c5865b00b6 0x3fdc00b800d01ae) (w 0xc02c403f81ae 0x142001c03b000a 0x136c0858b9106a2 0x21843d1882b03e6)))) (q (q (q (w 0x10c2a1871310c6 0x111c3718a050cae 0x291c0358e4f08ce 0x187c7fb8a45136e) (w 0xfc00b8021001a 0x10e5c580d70d36 0x1400180131085 0xbc403083668027)) (q (w 0x37c402783bf117a 0x6c5778b9111ca 0x1b8c0098a0509ae 0x26dc4f9800d148e) (w 0x19c7fb8a451272 0xfc34d8b8b0086 0x1ed400b802101ae 0x81c066401381ae))) (q (q (w 0x1bc063804a802f 0x5e10380171b96 0x11a01bc0370025 0x2c6be893d0b9a) (w 0x4c103803700ca 0x3c056400b9716 0x3e40c080f10022 0xa2007c2071afa)) (q (w 0x3fe41038009011a 0x35f418b808b001e 0x5c197816b00e6 0x81c5c5800b10b6) (w 0x2e06b87b50026 0x4fc1be80570ad5 0x460798034801f 0xec0028e7700b1))))))) (q (q (q (q (q (w 0x187c7478ff68027 0x64165401781ae 0x1b8c02a8005148e 0x34c3e483d3140a) (w 0x29142a4801d19be 0x24e44db8915178a 0x187c7fb8b911302 0x2e2c005801712ae)) (q (w 0x1606b869b0d3a 0x34c00d85430315 0x281400682c1148e 0x2e44001893913e6) (w 0x2c002800f1fee 0x35c34d869d1716 0x210a001c00b0022 0x1600580270c8a))) (q (q (w 0x1405580711fed 0x2c06b869b0006 0x137c073808e8007 0x27401980a703da) (w 0x1610380250b3e 0x7b403a80bf000d 0x2c0018005002a 0x1611f807c8007)) (q (w 0x3aba001c07f0005 0x841be80250476 0x36017842a800f 0x3fda00ac24100f9) (w 0x5e30f80d71042 0x29143f082f10059 0x260448a8117075e 0x3fdc4db88bd1132)))) (q (q (q (w 0x5c4ab869b1716 0xc00a861f01ae 0x3c00540178016 0xba4654831c801f) (w 0x35c5c58ff718de 0x2c00180150c3e 0x6601e85b6802b 0xbc450c880d00b9)) (q (w 0x22f44f98a451086 0x6434d8b8b136e 0x35c00b800f002a 0x44005400f8016) (w 0x947f9400f801e 0x10411e859f0252 0xc00580d7001e 0x16002800a801f))) (q (q (w 0x9404382751b29 0x417c0198243026e 0x14001800b1802 0x563be8d948023) (w 0x2d9442b81d71e39 0x90c00f80c1002a 0xc200ac0030016 0xc12180150072)) (q (w 0x4c02c80d50016 0x51c75780e9001a 0x90c01080050022 0x2c600905f0066) (w 0x1c7f940058006 0xcc00280410002 0x2c06b8c0120be 0x81c03e40018006))))) (q (q (q (w 0x160058001001e 0xc015804901a9 0xcc00980050012 0x3c103859f013a) (w 0x3fd2002c00b0002 0xcc01280050082 0x3c103859f013a 0x6001800b0002)) (q (w 0x8a001c05f0005 0x166c7f940058c3e 0x9c32280d7000a 0x18a002c00b0002) (w 0x2e2c7f980ab1d6e 0x4013864501ae 0x13400280030016 0x2001c43b0003))) (w 0x18099087a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  intro h40 h55 h59 h61 h87 h92 h95 h103 h117 h123 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u104 := (R u40 Z2011 40)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577496 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3690,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z774 u95 95),Z4126,(R Z774 u95 95),(R Z774 u95 95)⟩,Z1533,(R u127 Z2427 127)⟩,⟨⟨Z277,(R Z3900 u87 87),Z277,Z277⟩,(R u82 Z910 82),(R u98 Z1828 98),Z2773⟩,⟨⟨Z492,Z3974,Z492,Z492⟩,Z1184,(R u34 Z2122 34),Z3007⟩,⟨⟨Z631,(R Z4045 u117 117),Z631,Z631⟩,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2274,Z3417⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3745,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z790,Z4142,Z790,Z790⟩,(R (R Z1629 u31 31) u64 64),(R Z2539 u117 117)⟩,⟨⟨(R u103 Z330 103),Z3917,(R u103 Z330 103),(R u103 Z330 103)⟩,(R u18 Z972 18),(R u40 (R u34 Z1917 34) 40),Z2859⟩,⟨⟨Z531,Z3991,Z531,Z531⟩,(R Z1231 u87 87),(R u98 Z2163 98),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨⟨Z656,Z4062,Z656,Z656⟩,Z1414,Z2323,Z3465⟩⟩,⟨⟨⟨Z146,Z3816,Z146,Z146⟩,⟨Z812,(R Z4158 u117 117),Z812,Z812⟩,(R u98 (R u65 Z1695 65) 98),(R u55 Z2607 55)⟩,⟨⟨(R Z401 u104 104),Z3937,(R Z401 u104 104),(R Z401 u104 104)⟩,Z1037,(R (R (R u103 Z2009 103) u104 104) u119 119),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z558,Z4011,Z558,Z558⟩,Z1273,(R Z2222 u123 123),Z3209⟩,⟨⟨Z681,Z4081,Z681,Z681⟩,Z1483,Z2344,Z3574⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3863,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 (R u1 Z833 1) 18),(R u103 Z1778 103),Z2681⟩,⟨⟨(R u65 Z437 65),Z3954,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1108 82),Z2091,Z2965⟩,⟨⟨Z606,(R Z4028 u87 87),Z606,Z606⟩,(R u18 Z1308 18),Z2254,Z3318⟩,⟨⟨Z719,Z4099,Z719,Z719⟩,Z1508,Z2371,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3703,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z778,Z4130,Z778,Z778⟩,Z1538,(R u40 Z2450 40)⟩,⟨⟨Z288,Z3904,Z288,Z288⟩,Z917,(R u98 Z1841 98),Z2795⟩,⟨⟨(R Z510 u66 66),Z3978,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1192,(R u34 Z2134 34),Z3015⟩,⟨⟨Z637,Z4049,Z637,Z637⟩,Z1395,Z2285,Z3437⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3760,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z794,Z4146,Z794,Z794⟩,(R (R (R Z1654 u92 92) u95 95) u128 128),(R u34 (R u18 Z2560 18) 34)⟩,⟨⟨(R u103 Z341 103),(R Z3922 u87 87),(R u103 Z341 103),(R u103 Z341 103)⟩,(R u18 Z985 18),(R u98 Z1937 98),(R u55 (R u40 Z2869 40) 55)⟩,⟨⟨Z543,Z3997,Z543,Z543⟩,Z1247,(R (R Z2191 u47 47) u59 59),(R u127 Z3153 127)⟩,⟨⟨Z660,Z4066,Z660,Z660⟩,Z1452,Z2327,Z3491⟩⟩,⟨⟨⟨Z172,Z3833,Z172,Z172⟩,⟨Z816,Z4162,Z816,Z816⟩,(R u98 Z1731 98),Z2630⟩,⟨⟨(R Z405 u104 104),Z3941,(R Z405 u104 104),(R Z405 u104 104)⟩,(R (R Z1071 u87 87) u117 117),(R u40 Z2028 40),Z2945⟩,⟨⟨Z564,Z4015,Z564,Z564⟩,Z1285,Z2229,Z3213⟩,⟨⟨Z698,Z4085,Z698,Z698⟩,(R Z1495 u95 95),Z2357,Z3582⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3873,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 (R u65 Z859 65) 82),(R u103 Z1790 103),Z2693⟩,⟨⟨(R u65 Z446 65),Z3958,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1115 82),Z2097,Z2977⟩,⟨⟨(R Z614 u92 92),(R Z4032 u87 87),(R Z614 u92 92),(R Z614 u92 92)⟩,(R u82 Z1331 82),Z2258,Z3327⟩,⟨⟨Z723,Z4114,Z723,Z723⟩,Z1514,Z2377,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3719,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z782,Z4134,Z782,Z782⟩,Z1542,(R (R Z2482 u104 104) u128 128)⟩,⟨⟨Z300,Z3909,Z300,Z300⟩,Z940,(R u103 Z1880 103),(R Z2804 u117 117)⟩,⟨⟨Z518,(R Z3982 u87 87),Z518,Z518⟩,Z1223,(R u98 Z2148 98),Z3087⟩,⟨⟨Z646,Z4054,Z646,Z646⟩,Z1401,(R (R Z2302 u47 47) u61 61),Z3451⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3765,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z804,Z4150,Z804,Z804⟩,Z1659,(R u98 (R u82 Z2586 82) 98)⟩,⟨⟨(R u40 Z363 40),Z3927,(R u40 Z363 40),(R u40 Z363 40)⟩,(R u82 Z1000 82),(R u98 Z1950 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z547,Z4003,Z547,Z547⟩,Z1259,(R (R Z2196 u47 47) u59 59),(R u127 Z3166 127)⟩,⟨⟨Z666,Z4071,Z666,Z666⟩,(R (R Z1470 u31 31) u61 61),Z2331,Z3536⟩⟩,⟨⟨⟨Z185,Z3841,Z185,Z185⟩,⟨Z820,Z4166,Z820,Z820⟩,(R u98 Z1737 98),(R Z2643 u119 119)⟩,⟨⟨(R u1 Z414 1),Z3945,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u18 Z1083 18),Z2064,Z2956⟩,⟨⟨Z588,(R Z4019 u87 87),Z588,Z588⟩,(R u18 Z1290 18),Z2235,(R Z3224 u128 128)⟩,⟨⟨Z703,Z4091,Z703,Z703⟩,(R Z1499 u95 95),Z2362,Z3593⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3878,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z894 18),Z1799,(R u55 Z2701 55)⟩,⟨⟨(R u65 Z452 65),(R Z3963 u87 87),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1135,Z2109,Z2991⟩,⟨⟨Z618,Z4036,Z618,Z618⟩,Z1341,Z2265,Z3337⟩,⟨⟨(R (R Z748 u31 31) u47 47),Z4118,(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,Z1520,(R u127 Z2411 127),Z3639⟩⟩⟩,⟨⟨⟨⟨Z88,Z3735,Z88,Z88⟩,⟨Z786,Z4138,Z786,Z786⟩,Z1551,(R (R Z2487 u104 104) u128 128)⟩,⟨⟨Z314,(R Z3913 u117 117),Z314,Z314⟩,(R Z964 u87 87),Z1905,(R u63 (R u55 Z2817 55) 63)⟩,⟨⟨Z524,Z3986,Z524,Z524⟩,Z1227,(R u98 Z2157 98),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z651,Z4058,Z651,Z651⟩,Z1407,Z2311,Z3460⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3794,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z808,Z4154,Z808,Z808⟩,(R u34 (R u1 Z1669 1) 34),(R u55 Z2600 55)⟩,⟨⟨Z387,Z3933,Z387,Z387⟩,(R Z1021 u92 92),(R (R (R u103 Z2005 103) u104 104) u119 119),Z2912⟩,⟨⟨Z554,(R Z4007 u117 117),Z554,Z554⟩,Z1265,(R Z2217 u123 123),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z670,Z4075,Z670,Z670⟩,Z1479,Z2339,Z3559⟩⟩,⟨⟨⟨Z194,Z3858,Z194,Z194⟩,Z825,(R u98 (R Z1745 u66 66) 98),Z2670⟩,⟨⟨(R u1 Z423 1),Z3950,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1094 18),Z2077,(R Z2961 u123 123)⟩,⟨⟨Z596,(R Z4024 u87 87),Z596,Z596⟩,(R u18 Z1302 18),Z2242,(R Z3229 u128 128)⟩,⟨⟨Z714,Z4095,Z714,Z714⟩,Z1503,Z2367,Z3603⟩⟩,⟨⟨⟨Z249,Z3896,Z249,Z249⟩,(R u82 Z903 82),(R u40 (R u34 Z1811 34) 40),(R u55 Z2712 55)⟩,⟨⟨(R Z484 u2 2),Z3968,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u55 Z1145 55),Z2115,Z2997⟩,⟨⟨Z622,Z4041,Z622,Z622⟩,(R (R Z1366 u31 31) u59 59),Z2269,Z3375⟩,⟨⟨Z755,Z4122,Z755,Z755⟩,Z1528,(R u127 Z2420 127),Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3691,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R Z775 u95 95),Z4127,(R Z775 u95 95),(R Z775 u95 95)⟩,Z1534,(R u127 (R u103 Z2428 103) 127)⟩,⟨⟨Z281,Z3901,Z281,Z281⟩,(R u82 Z912 82),(R u98 Z1829 98),Z2776⟩,⟨⟨Z497,Z3975,Z497,Z497⟩,Z1187,(R u34 Z2125 34),Z3010⟩,⟨⟨Z632,Z4046,Z632,Z632⟩,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2275,Z3420⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3756,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z791,(R Z4143 u117 117),Z791,Z791⟩,(R (R Z1630 u31 31) u64 64),Z2541⟩,⟨⟨Z331,Z3918,Z331,Z331⟩,(R u18 Z974 18),(R u40 (R u34 Z1918 34) 40),(R u55 (R u40 Z2862 40) 55)⟩,⟨⟨Z539,Z3992,Z539,Z539⟩,Z1235,Z2166,(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨⟨Z657,Z4063,Z657,Z657⟩,Z1418,Z2324,Z3467⟩⟩,⟨⟨⟨Z158,Z3820,Z158,Z158⟩,⟨Z813,(R Z4159 u117 117),Z813,Z813⟩,(R u34 Z1719 34),(R u55 Z2613 55)⟩,⟨⟨(R Z402 u104 104),Z3938,(R Z402 u104 104),(R Z402 u104 104)⟩,Z1038,(R (R u103 Z2010 103) u119 119),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z559,Z4012,Z559,Z559⟩,Z1274,Z2223,Z3210⟩,⟨⟨Z690,Z4082,Z690,Z690⟩,Z1490,Z2345,Z3575⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3864,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 (R u1 Z836 1) 18),(R u103 Z1779 103),Z2682⟩,⟨⟨(R u65 Z440 65),Z3955,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1109 82),Z2093,Z2966⟩,⟨⟨Z609,(R (R Z4029 u87 87) u117 117),Z609,Z609⟩,(R u82 Z1319 82),Z2255,Z3321⟩,⟨⟨Z720,Z4100,Z720,Z720⟩,Z1509,Z2374,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3706,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z779,Z4131,Z779,Z779⟩,Z1539,(R (R Z2458 u47 47) u64 64)⟩,⟨⟨Z293,Z3905,Z293,Z293⟩,Z922,Z1852,Z2799⟩,⟨⟨Z512,Z3979,Z512,Z512⟩,Z1199,(R u34 Z2135 34),Z3016⟩,⟨⟨Z638,Z4050,Z638,Z638⟩,Z1398,(R (R Z2297 u47 47) u61 61),Z3439⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3762,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z795,Z4147,Z795,Z795⟩,(R (R (R Z1655 u92 92) u95 95) u128 128),(R u34 (R u18 Z2561 18) 34)⟩,⟨⟨(R u103 Z344 103),Z3923,(R u103 Z344 103),(R u103 Z344 103)⟩,(R u18 Z986 18),(R u98 Z1938 98),(R u40 Z2878 40)⟩,⟨⟨Z544,Z3998,Z544,Z544⟩,Z1248,(R Z2192 u47 47),(R u127 Z3154 127)⟩,⟨⟨Z663,Z4068,Z663,Z663⟩,Z1453,Z2328,Z3495⟩⟩,⟨⟨⟨Z175,Z3835,Z175,Z175⟩,⟨Z817,Z4163,Z817,Z817⟩,(R u98 Z1732 98),Z2636⟩,⟨⟨Z406,Z3942,Z406,Z406⟩,(R (R Z1072 u87 87) u117 117),(R u40 Z2029 40),Z2946⟩,⟨⟨Z565,Z4016,Z565,Z565⟩,Z1286,Z2230,Z3220⟩,⟨⟨Z700,Z4086,Z700,Z700⟩,(R Z1496 u95 95),Z2358,Z3585⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3874,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 (R u65 Z862 65) 82),(R u103 Z1791 103),Z2696⟩,⟨⟨(R u65 Z447 65),Z3959,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1120 82),Z2102,Z2978⟩,⟨⟨(R Z615 u92 92),(R Z4033 u87 87),(R Z615 u92 92),(R Z615 u92 92)⟩,(R u82 Z1332 82),Z2259,Z3328⟩,⟨⟨Z724,Z4115,Z724,Z724⟩,Z1515,Z2378,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3722,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z783,Z4135,Z783,Z783⟩,Z1545,(R Z2484 u128 128)⟩,⟨⟨Z302,Z3910,Z302,Z302⟩,Z951,(R u103 Z1882 103),(R u63 (R u55 Z2808 55) 63)⟩,⟨⟨Z519,Z3983,Z519,Z519⟩,Z1224,(R u98 Z2151 98),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z647,Z4055,Z647,Z647⟩,Z1403,Z2303,Z3452⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3767,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z805,Z4151,Z805,Z805⟩,(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2587 82) 98)⟩,⟨⟨Z374,Z3929,Z374,Z374⟩,(R u82 Z1008 82),(R Z1955 u104 104),(R (R (R Z2909 u104 104) u119 119) u128 128)⟩,⟨⟨Z548,Z4004,Z548,Z548⟩,Z1260,Z2200,(R Z3175 u117 117)⟩,⟨⟨Z667,Z4072,Z667,Z667⟩,(R (R Z1471 u31 31) u61 61),Z2332,Z3540⟩⟩,⟨⟨⟨Z187,Z3848,Z187,Z187⟩,⟨Z821,Z4167,Z821,Z821⟩,(R u98 Z1739 98),(R (R Z2645 u119 119) u123 123)⟩,⟨⟨(R u1 Z417 1),Z3946,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1087 18),Z2065,Z2957⟩,⟨⟨Z590,(R Z4020 u87 87),Z590,Z590⟩,(R u18 Z1296 18),Z2236,(R Z3225 u128 128)⟩,⟨⟨Z705,Z4092,Z705,Z705⟩,Z1500,Z2363,Z3595⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3879,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 (R Z900 u2 2) 18),(R u40 (R u34 Z1800 34) 40),(R u55 Z2703 55)⟩,⟨⟨Z455,Z3964,Z455,Z455⟩,(R u55 Z1136 55),Z2111,Z2992⟩,⟨⟨Z619,Z4037,Z619,Z619⟩,Z1344,Z2266,Z3339⟩,⟨⟨(R (R Z749 u31 31) u47 47),(R Z4119 u117 117),(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,Z1525,(R u127 Z2414 127),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3737,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z787,Z4139,Z787,Z787⟩,Z1552,Z2488⟩,⟨⟨Z317,Z3914,Z317,Z317⟩,(R Z966 u87 87),(R u40 (R u34 Z1906 34) 40),(R u63 (R u55 Z2821 55) 63)⟩,⟨⟨Z525,Z3987,Z525,Z525⟩,Z1228,(R u98 Z2158 98),Z3111⟩,⟨⟨Z652,Z4059,Z652,Z652⟩,Z1411,Z2319,Z3462⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3799,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z809,Z4155,Z809,Z809⟩,(R u98 (R u65 Z1689 65) 98),(R u55 Z2601 55)⟩,⟨⟨Z391,Z3934,Z391,Z391⟩,Z1023,(R (R u103 Z2006 103) u104 104),Z2922⟩,⟨⟨Z555,(R Z4008 u117 117),Z555,Z555⟩,Z1267,Z2218,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z671,Z4076,Z671,Z671⟩,Z1480,Z2341,Z3560⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3859,(R u1 Z195 1),(R u1 Z195 1)⟩,Z827,Z1746,Z2678⟩,⟨⟨(R u1 Z424 1),Z3951,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1095 18),Z2080,(R Z2962 u123 123)⟩,⟨⟨Z598,(R Z4025 u87 87),Z598,Z598⟩,(R u18 Z1303 18),Z2250,(R u127 Z3255 127)⟩,⟨⟨Z715,Z4096,Z715,Z715⟩,Z1504,Z2368,Z3613⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3897,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u82 Z906 82),(R u40 (R u34 Z1812 34) 40),(R u55 Z2716 55)⟩,⟨⟨Z486,Z3970,Z486,Z486⟩,(R u55 Z1148 55),Z2116,Z2998⟩,⟨⟨Z625,Z4042,Z625,Z625⟩,(R (R Z1367 u31 31) u59 59),Z2270,Z3385⟩,⟨⟨(R Z771 u95 95),Z4123,(R Z771 u95 95),(R Z771 u95 95)⟩,Z1529,(R u127 (R u103 Z2422 103) 127),Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3694,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z776 u95 95),(R Z4128 u117 117),(R Z776 u95 95),(R Z776 u95 95)⟩,Z1535,Z2435⟩,⟨⟨Z282,Z3902,Z282,Z282⟩,(R u82 Z914 82),(R u98 Z1839 98),Z2793⟩,⟨⟨Z498,(R Z3976 u117 117),Z498,Z498⟩,Z1190,(R u34 Z2126 34),Z3012⟩,⟨⟨Z633,Z4047,Z633,Z633⟩,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2276,Z3432⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3758,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z792,(R Z4144 u117 117),Z792,Z792⟩,(R (R Z1631 u31 31) u64 64),(R u34 (R u18 Z2551 18) 34)⟩,⟨⟨(R u103 Z333 103),Z3919,(R u103 Z333 103),(R u103 Z333 103)⟩,(R u18 Z981 18),(R u34 Z1924 34),(R u55 Z2863 55)⟩,⟨⟨Z541,Z3995,Z541,Z541⟩,Z1236,Z2170,(R (R Z3123 u92 92) u128 128)⟩,⟨⟨Z658,Z4064,Z658,Z658⟩,Z1420,Z2325,Z3488⟩⟩,⟨⟨⟨Z159,Z3823,Z159,Z159⟩,⟨Z814,(R Z4160 u117 117),Z814,Z814⟩,(R u34 (R Z1729 u2 2) 34),Z2623⟩,⟨⟨(R Z403 u104 104),Z3939,(R Z403 u104 104),(R Z403 u104 104)⟩,Z1043,(R u40 Z2025 40),Z2943⟩,⟨⟨Z560,Z4013,Z560,Z560⟩,Z1277,Z2224,Z3211⟩,⟨⟨Z694,Z4083,Z694,Z694⟩,Z1492,Z2354,Z3578⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3866,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 (R u1 Z838 1) 18),Z1780,Z2690⟩,⟨⟨(R u65 Z441 65),(R Z3956 u117 117),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1113 82),Z2094,Z2968⟩,⟨⟨(R Z612 u92 92),(R Z4030 u87 87),(R Z612 u92 92),(R Z612 u92 92)⟩,(R u82 Z1322 82),Z2256,Z3323⟩,⟨⟨Z721,Z4101,Z721,Z721⟩,Z1510,Z2375,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3716,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z780,Z4132,Z780,Z780⟩,Z1540,Z2468⟩,⟨⟨(R Z296 u66 66),Z3907,(R Z296 u66 66),(R Z296 u66 66)⟩,Z934,Z1872,(R Z2801 u117 117)⟩,⟨⟨Z513,Z3980,Z513,Z513⟩,Z1202,(R u34 Z2137 34),Z3017⟩,⟨⟨Z643,Z4051,Z643,Z643⟩,Z1399,(R (R Z2299 u47 47) u61 61),Z3445⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3763,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z796,Z4148,Z796,Z796⟩,(R (R Z1656 u95 95) u128 128),(R u98 (R u82 Z2577 82) 98)⟩,⟨⟨(R Z347 u87 87),Z3924,(R Z347 u87 87),(R Z347 u87 87)⟩,(R u82 Z997 82),(R u98 Z1948 98),Z2898⟩,⟨⟨Z545,Z3999,Z545,Z545⟩,Z1251,(R (R Z2193 u47 47) u59 59),(R u127 Z3162 127)⟩,⟨⟨Z664,Z4069,Z664,Z664⟩,Z1464,Z2329,Z3496⟩⟩,⟨⟨⟨Z176,Z3837,Z176,Z176⟩,⟨Z818,Z4164,Z818,Z818⟩,(R u98 Z1735 98),(R (R Z2641 u119 119) u123 123)⟩,⟨⟨(R u1 Z408 1),(R Z3943 u87 87),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1076,(R u40 Z2031 40),Z2947⟩,⟨⟨Z584,(R Z4017 u87 87),Z584,Z584⟩,Z1287,Z2231,Z3221⟩,⟨⟨Z701,Z4089,Z701,Z701⟩,(R Z1497 u95 95),Z2359,Z3589⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3875,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 (R u65 Z864 65) 82),Z1792,Z2697⟩,⟨⟨(R u65 Z449 65),Z3960,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1121 82),Z2103,Z2989⟩,⟨⟨(R Z616 u92 92),Z4034,(R Z616 u92 92),(R Z616 u92 92)⟩,(R u82 Z1334 82),Z2261,Z3333⟩,⟨⟨Z735,Z4116,Z735,Z735⟩,Z1516,Z2379,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3724,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z784,(R Z4136 u117 117),Z784,Z784⟩,Z1546,(R (R Z2485 u104 104) u128 128)⟩,⟨⟨Z305,Z3911,Z305,Z305⟩,Z952,(R u103 Z1893 103),(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨Z521,Z3984,Z521,Z521⟩,Z1225,(R u98 Z2152 98),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z648,Z4056,Z648,Z648⟩,Z1404,Z2306,Z3456⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3774,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z806,Z4152,Z806,Z806⟩,(R u34 (R u1 Z1666 1) 34),Z2594⟩,⟨⟨Z382,Z3930,Z382,Z382⟩,(R u82 Z1009 82),(R u103 Z1997 103),(R (R (R Z2910 u104 104) u119 119) u128 128)⟩,⟨⟨Z550,Z4005,Z550,Z550⟩,Z1262,Z2205,Z3177⟩,⟨⟨Z668,Z4073,Z668,Z668⟩,(R (R Z1473 u31 31) u61 61),Z2333,Z3543⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3849,(R Z190 u66 66),(R Z190 u66 66)⟩,Z822,(R u98 Z1740 98),(R (R Z2646 u119 119) u123 123)⟩,⟨⟨(R u1 Z420 1),Z3947,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1089 18),Z2067,(R Z2959 u123 123)⟩,⟨⟨Z593,(R Z4021 u87 87),Z593,Z593⟩,(R u18 Z1297 18),Z2240,(R Z3226 u128 128)⟩,⟨⟨Z711,(R Z4093 u117 117),Z711,Z711⟩,Z1501,Z2364,Z3596⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3881,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z901 82),(R u34 Z1802 34),(R u55 Z2704 55)⟩,⟨⟨Z459,Z3965,Z459,Z459⟩,(R u55 Z1139 55),Z2112,Z2994⟩,⟨⟨Z620,Z4039,Z620,Z620⟩,(R (R Z1363 u31 31) u59 59),Z2267,Z3341⟩,⟨⟨(R (R Z750 u31 31) u47 47),Z4120,(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,Z1526,(R u127 (R u103 Z2416 103) 127),Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3739,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z788,Z4140,Z788,Z788⟩,Z1606,Z2511⟩,⟨⟨(R Z323 u39 39),Z3915,(R Z323 u39 39),(R Z323 u39 39)⟩,Z970,(R u34 Z1911 34),(R u63 (R u55 Z2824 55) 63)⟩,⟨⟨Z529,Z3988,Z529,Z529⟩,(R Z1229 u87 87),(R u98 Z2160 98),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z653,(R Z4060 u117 117),Z653,Z653⟩,Z1412,Z2320,Z3463⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3813,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z810,Z4156,Z810,Z810⟩,(R u98 (R u65 Z1692 65) 98),Z2604⟩,⟨⟨Z396,(R Z3935 u117 117),Z396,Z396⟩,Z1025,(R (R (R u103 Z2007 103) u104 104) u119 119),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z556,Z4009,Z556,Z556⟩,Z1268,(R Z2219 u123 123),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z674,Z4077,Z674,Z674⟩,Z1481,Z2342,Z3561⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3860,(R u1 Z200 1),(R u1 Z200 1)⟩,Z829,(R Z1769 u39 39),Z2679⟩,⟨⟨(R u1 Z426 1),Z3952,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1103 82),Z2088,Z2963⟩,⟨⟨Z600,(R Z4026 u87 87),Z600,Z600⟩,(R u18 Z1305 18),Z2252,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128)⟩,⟨⟨Z716,Z4097,Z716,Z716⟩,Z1506,Z2369,Z3614⟩⟩,⟨⟨⟨Z275,Z3898,Z275,Z275⟩,(R u82 Z907 82),(R u34 Z1815 34),Z2753⟩,⟨⟨Z488,Z3971,Z488,Z488⟩,(R Z1150 u31 31),Z2117,Z3003⟩,⟨⟨Z628,Z4043,Z628,Z628⟩,Z1381,Z2271,Z3395⟩,⟨⟨Z772,Z4124,Z772,Z772⟩,Z1530,(R u127 Z2424 127),Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3697,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z777,Z4129,Z777,Z777⟩,Z1536,(R u40 Z2446 40)⟩,⟨⟨Z287,Z3903,Z287,Z287⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1840 98),Z2794⟩,⟨⟨(R Z509 u66 66),Z3977,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1191,(R u34 Z2131 34),Z3013⟩,⟨⟨Z634,Z4048,Z634,Z634⟩,(R (R Z1393 u95 95) u123 123),Z2283,Z3434⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3759,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z793,Z4145,Z793,Z793⟩,(R (R Z1653 u92 92) u95 95),(R u34 (R u18 Z2557 18) 34)⟩,⟨⟨(R u103 Z335 103),Z3921,(R u103 Z335 103),(R u103 Z335 103)⟩,(R u18 Z982 18),(R u98 Z1936 98),(R u55 (R u40 Z2865 40) 55)⟩,⟨⟨Z542,Z3996,Z542,Z542⟩,Z1242,Z2174,(R u127 Z3151 127)⟩,⟨⟨Z659,Z4065,Z659,Z659⟩,Z1447,Z2326,Z3489⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3830,(R Z165 u2 2),(R Z165 u2 2)⟩,⟨Z815,(R Z4161 u117 117),Z815,Z815⟩,(R u98 Z1730 98),Z2624⟩,⟨⟨(R Z404 u104 104),Z3940,(R Z404 u104 104),(R Z404 u104 104)⟩,Z1057,(R u40 Z2026 40),Z2944⟩,⟨⟨Z562,Z4014,Z562,Z562⟩,Z1282,Z2228,Z3212⟩,⟨⟨Z695,Z4084,Z695,Z695⟩,(R Z1494 u95 95),Z2356,Z3579⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3868,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 (R u1 Z840 1) 18),(R u103 Z1789 103),Z2691⟩,⟨⟨(R u65 Z443 65),Z3957,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1114 82),Z2096,Z2971⟩,⟨⟨Z613,(R Z4031 u87 87),Z613,Z613⟩,(R u82 Z1323 82),Z2257,Z3325⟩,⟨⟨Z722,Z4102,Z722,Z722⟩,Z1513,Z2376,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3718,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z781,Z4133,Z781,Z781⟩,Z1541,Z2474⟩,⟨⟨(R Z298 u66 66),Z3908,(R Z298 u66 66),(R Z298 u66 66)⟩,Z935,(R Z1875 u39 39),(R Z2802 u117 117)⟩,⟨⟨Z517,(R Z3981 u87 87),Z517,Z517⟩,Z1222,(R u98 Z2145 98),Z3071⟩,⟨⟨Z645,Z4052,Z645,Z645⟩,Z1400,(R (R Z2300 u47 47) u61 61),Z3449⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3764,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z797,Z4149,Z797,Z797⟩,(R (R (R Z1657 u92 92) u95 95) u128 128),(R u98 (R u82 Z2583 82) 98)⟩,⟨⟨Z353,Z3925,Z353,Z353⟩,(R u82 Z999 82),(R u98 Z1949 98),(R (R (R Z2906 u104 104) u119 119) u128 128)⟩,⟨⟨Z546,Z4000,Z546,Z546⟩,Z1256,(R (R Z2195 u47 47) u59 59),(R u127 Z3163 127)⟩,⟨⟨Z665,Z4070,Z665,Z665⟩,(R (R Z1469 u31 31) u61 61),Z2330,Z3505⟩⟩,⟨⟨⟨Z184,Z3840,Z184,Z184⟩,⟨Z819,Z4165,Z819,Z819⟩,(R u98 Z1736 98),(R (R Z2642 u119 119) u123 123)⟩,⟨⟨(R u1 Z411 1),Z3944,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u18 Z1082 18),(R u40 (R Z2034 u39 39) 40),Z2948⟩,⟨⟨Z587,(R Z4018 u87 87),Z587,Z587⟩,Z1288,Z2233,Z3222⟩,⟨⟨Z702,Z4090,Z702,Z702⟩,Z1498,Z2361,Z3591⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3876,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 (R u65 Z866 65) 82),Z1796,Z2699⟩,⟨⟨(R u65 Z450 65),Z3962,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u55 Z1133 55),Z2106,Z2990⟩,⟨⟨(R Z617 u92 92),Z4035,(R Z617 u92 92),(R Z617 u92 92)⟩,(R Z1337 u92 92),Z2262,Z3335⟩,⟨⟨(R (R Z747 u31 31) u47 47),Z4117,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,Z1519,Z2380,Z3637⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3733,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z785,Z4137,Z785,Z785⟩,Z1548,(R (R Z2486 u104 104) u128 128)⟩,⟨⟨Z308,Z3912,Z308,Z308⟩,Z963,(R Z1903 u117 117),(R u63 (R u55 Z2815 55) 63)⟩,⟨⟨Z522,Z3985,Z522,Z522⟩,Z1226,(R u98 Z2154 98),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z650,Z4057,Z650,Z650⟩,Z1406,Z2309,Z3458⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3793,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z807,(R Z4153 u117 117),Z807,Z807⟩,(R u34 (R u1 Z1668 1) 34),(R u55 Z2595 55)⟩,⟨⟨Z385,Z3931,Z385,Z385⟩,(R u82 Z1012 82),(R u103 Z2002 103),(R (R Z2911 u104 104) u128 128)⟩,⟨⟨Z551,Z4006,Z551,Z551⟩,Z1264,Z2211,Z3196⟩,⟨⟨Z669,(R Z4074 u117 117),Z669,Z669⟩,Z1478,Z2335,Z3553⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3854,(R Z191 u66 66),(R Z191 u66 66)⟩,Z823,(R u98 Z1742 98),Z2647⟩,⟨⟨(R u1 Z421 1),Z3948,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1093 18),Z2076,(R Z2960 u123 123)⟩,⟨⟨Z595,(R Z4023 u87 87),Z595,Z595⟩,(R u18 Z1299 18),Z2241,(R Z3227 u128 128)⟩,⟨⟨Z713,(R Z4094 u117 117),Z713,Z713⟩,Z1502,Z2365,Z3601⟩⟩,⟨⟨⟨Z244,Z3895,Z244,Z244⟩,(R u82 Z902 82),(R u40 (R u34 Z1810 34) 40),Z2706⟩,⟨⟨Z460,Z3966,Z460,Z460⟩,(R u55 Z1142 55),Z2114,Z2995⟩,⟨⟨Z621,Z4040,Z621,Z621⟩,(R (R Z1364 u31 31) u59 59),Z2268,Z3351⟩,⟨⟨Z754,Z4121,Z754,Z754⟩,Z1527,(R u127 Z2418 127),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3741,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z789,Z4141,Z789,Z789⟩,Z1617,(R Z2537 u117 117)⟩,⟨⟨Z328,Z3916,Z328,Z328⟩,(R u18 Z971 18),(R u40 (R u34 Z1916 34) 40),(R u55 (R Z2829 u39 39) 55)⟩,⟨⟨Z530,Z3990,Z530,Z530⟩,(R Z1230 u87 87),(R u98 Z2161 98),(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨⟨Z654,Z4061,Z654,Z654⟩,Z1413,Z2322,Z3464⟩⟩,⟨⟨⟨Z139,Z3814,Z139,Z139⟩,⟨Z811,Z4157,Z811,Z811⟩,(R u98 (R u65 Z1694 65) 98),(R u55 Z2606 55)⟩,⟨⟨Z400,Z3936,Z400,Z400⟩,Z1032,(R (R (R u103 Z2008 103) u104 104) u119 119),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z557,Z4010,Z557,Z557⟩,Z1271,(R Z2221 u123 123),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z678,Z4078,Z678,Z678⟩,Z1482,Z2343,Z3572⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3861,(R u1 Z205 1),(R u1 Z205 1)⟩,Z830,(R u103 Z1777 103),Z2680⟩,⟨⟨(R u65 Z434 65),Z3953,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1107 82),Z2089,(R Z2964 u123 123)⟩,⟨⟨Z604,(R Z4027 u87 87),Z604,Z604⟩,(R u18 Z1306 18),Z2253,Z3317⟩,⟨⟨Z718,Z4098,Z718,Z718⟩,Z1507,Z2370,Z3615⟩⟩,⟨⟨⟨Z276,Z3899,Z276,Z276⟩,(R u82 Z909 82),(R u98 Z1827 98),Z2755⟩,⟨⟨Z491,Z3972,Z491,Z491⟩,Z1182,(R u34 Z2119 34),Z3004⟩,⟨⟨Z630,Z4044,Z630,Z630⟩,(R (R Z1388 u92 92) u95 95),Z2273,Z3412⟩,⟨⟨(R Z773 u95 95),Z4125,(R Z773 u95 95),(R Z773 u95 95)⟩,Z1532,(R u127 (R u103 Z2425 103) 127),Z3670⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
