import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s1864910 : Store4 := (node (node (node (node (node (lf 90119) (lf 8929043885775664726162) (lf 128108407095464) (lf 13825064995)) (node (lf 96217938911371) (lf 1745101) (lf 3252619) (lf 14630469699)) (node (lf 50029725442067) (lf 114363102478478) (lf 3473751) (lf 50029725442067)) (node (lf 1482925) (lf 119311240331416) (lf 128652524994576) (lf 1482925))) (node (node (lf 1006706695) (lf 100617327796375) (lf 68727060930637) (lf 1015843)) (node (lf 5570256915) (lf 118211393151111) (lf 3277077) (lf 119860592590926)) (node (lf 102815008776331) (lf 50033483997203) (lf 3506535) (lf 102815008776331)) (node (lf 8486285992611741450374) (lf 8389369933) (lf 126454038577176) (lf 8486285992611741450374))) (node (node (lf 1138699) (lf 12550750362) (lf 133605898215603) (lf 11677958190)) (node (lf 954862087519248530) (lf 15638143177) (lf 3211569) (lf 14362312790)) (node (lf 10478164998020038557708) (lf 6241853525) (lf 3424627) (lf 10478164998020038557708)) (node (lf 8633913990596238000266) (lf 106994141370980030466244642) (lf 126454307012636) (lf 8633913990596238000266))) (node (node (lf 42333143965709) (lf 680003) (lf 66528306077753) (lf 13087752250)) (node (lf 118209782145171) (lf 5167996941) (lf 3260741) (lf 15435956326)) (node (lf 319523) (lf 118761685926086) (lf 3473789) (lf 319523)) (node (lf 62125695672337) (lf 1612345848116068390) (lf 15369224222) (lf 62125695672337)))) (node (node (node (lf 9518817198302440800262) (lf 7852171315) (lf 1630362445917470762) (lf 14630469667)) (node (lf 113810124955783) (lf 47834058006599) (lf 3326211) (lf 15435874371)) (node (lf 85231410240267290920763402) (lf 5436465225) (lf 3408225) (lf 85231410240267290920763402)) (node (lf 1368103) (lf 1558296054712582170) (lf 9664692240) (lf 1368103))) (node (node (lf 4764917767) (lf 100617260679318) (lf 62129722695729) (lf 11677491246)) (node (lf 12013723795) (lf 8486430125394151096454) (lf 3244315) (lf 13825343566)) (node (lf 120409073868939) (lf 63228026183699) (lf 3441003) (lf 120409073868939)) (node (lf 1400875) (lf 121510733389981) (lf 10201563160) (lf 1400875))) (node (node (lf 5033287691) (lf 68723570745373) (lf 133605831098546) (lf 113261912113206)) (node (lf 47830836387863) (lf 43435877294091) (lf 3522871) (lf 128657491050586)) (node (lf 10671579287) (lf 14564368595) (lf 3252619) (lf 10671579287)) (node (lf 7315267629) (lf 8929278099347788546210) (lf 10469998620) (lf 7315267629))) (node (node (lf 43431850270731) (lf 1728707) (lf 1693419988130136120) (lf 12483076154)) (node (lf 118209782145159) (lf 100344827939109294114947084) (lf 3342663) (lf 15704391786)) (node (lf 1368227) (lf 1777753) (lf 85771570872336) (lf 1368227)) (node (lf 92484965266054652776169490) (lf 127558852821190) (lf 133051511095326) (lf 92484965266054652776169490)))) (node (node (node (lf 1597575) (lf 7852236853) (lf 129758144512170) (lf 15436374118)) (node (lf 1187857) (lf 56630687948871) (lf 3482023) (lf 917571)) (node (lf 120407194837147) (lf 5436416017) (lf 3514795) (lf 120407194837147)) (node (lf 127005338443943) (lf 990912328639266970) (lf 95667712540696) (lf 127005338443943))) (node (node (lf 11208417415) (lf 66524279119897) (lf 1657386792259289136) (lf 119858445107246)) (node (lf 14161436819) (lf 5973352521) (lf 3195173) (lf 119861129461846)) (node (lf 15944730714125) (lf 133605361377491) (lf 3285391) (lf 15944730714125)) (node (lf 129204361732267) (lf 23623073880) (lf 95667980976156) (lf 129204361732267))) (node (node (lf 13624254603) (lf 483359) (lf 68727329415253) (lf 15369420854)) (node (lf 84022336846697872777953286) (lf 129207314800843) (lf 3309885) (lf 14630748250)) (node (lf 1302685) (lf 16443482325) (lf 3473785) (lf 1302685)) (node (lf 129753983303820) (lf 958565) (lf 100066161770526) (lf 129753983303820))) (node (node (lf 87420906365067) (lf 827469) (lf 1711436585663037532) (lf 12483166266)) (node (lf 10330573011789929414664) (lf 13758980237) (lf 3457357) (lf 16241279088)) (node (lf 335907) (lf 66526426882073) (lf 100065222246416) (lf 335907)) (node (lf 100617462112403) (lf 1908841) (lf 11678277678) (lf 100617462112403)))) (node (node (node (lf 1335443) (lf 1499191) (lf 68727060930667) (lf 1335408)) (node (lf 10035389090457605750796) (lf 98531217785703672605851654) (lf 3244301) (lf 1597560)) (node (lf 120407060603019) (lf 114912656949392) (lf 3342691) (lf 120407060603019)) (node (lf 127005875364007) (lf 6241869853) (lf 13087473688) (lf 127005875364007))) (node (node (lf 22541129293831) (lf 11584825526706189451290) (lf 1666395641519816786) (lf 128654538260526)) (node (lf 10182836931263069331474) (lf 14564270279) (lf 3326245) (lf 128657222615126)) (node (lf 10478020865789331144716) (lf 8929188018558074372242) (lf 3457393) (lf 10478020865789331144716)) (node (lf 129205167055019) (lf 1859683) (lf 13087506460) (lf 129205167055019))) (node (node (lf 11476885643) (lf 1432176570965278750) (lf 68727329169461) (lf 133053121708086)) (node (lf 100615582834823) (lf 8043708269824413548682) (lf 3350935) (lf 917605)) (node (lf 1286289) (lf 1540279456911376406) (lf 3375485) (lf 1286289)) (node (lf 11745443982) (lf 2007269) (lf 113260301500446) (lf 11745443982))) (node (node (lf 113809185431687) (lf 1745091) (lf 3162371) (lf 13825065027)) (node (lf 972861642219094152) (lf 1504246261309063182) (lf 3391829) (lf 16241361010)) (node (lf 10773348927599370633250) (lf 5973286937) (lf 113259361976336) (lf 10773348927599370633250)) (node (lf 133603213631667) (lf 66528037642313) (lf 12483584058) (lf 133603213631667))))) (node (node (node (node (lf 155655) (lf 1482805) (lf 1925227) (lf 13825761358)) (node (lf 113810124955787) (lf 1876173) (lf 3260675) (lf 14631329882)) (node (lf 50029725442059) (lf 114363102445710) (lf 3359067) (lf 50029725442059)) (node (lf 1876141) (lf 1794139) (lf 9664593936) (lf 1876141))) (node (node (lf 1543577607) (lf 12282380454) (lf 68727060930605) (lf 1335420)) (node (lf 5570453523) (lf 127007486173319) (lf 3211543) (lf 13825253454)) (node (lf 120407194820747) (lf 63227623530515) (lf 3211625) (lf 120407194820747)) (node (lf 3825606697) (lf 6241755165) (lf 128653061865496) (lf 3825606697))) (node (node (lf 5033271307) (lf 102816283967642) (lf 134156727894226) (lf 102266795671606)) (node (lf 1237015) (lf 1663051) (lf 3162419) (lf 14630559834)) (node (lf 990878240020267148) (lf 6241820693) (lf 3473779) (lf 990878240020267148)) (node (lf 3288703019) (lf 133606435250403) (lf 128653330300956) (lf 3288703019))) (node (node (lf 9887797121271134789642) (lf 811075) (lf 66527500640313) (lf 113262180548666)) (node (lf 100615985488007) (lf 6241787981) (lf 3293509) (lf 133056342933606)) (node (lf 352291) (lf 118761685926038) (lf 3506557) (lf 352291)) (node (lf 62125695639569) (lf 1612345298024710182) (lf 126454441230366) (lf 62125695639569)))) (node (node (node (lf 1138823) (lf 4094107701) (lf 1630362445917274154) (lf 14631067738)) (node (lf 113811198697607) (lf 56630151028807) (lf 3350935) (lf 15436636262)) (node (lf 85232590957988797898440714) (lf 7583965263) (lf 3440993) (lf 85232590957988797898440714)) (node (lf 88858040197222780681601030) (lf 120410684874907) (lf 85772107743256) (lf 88858040197222780681601030))) (node (node (lf 10134610055) (lf 31339772813337) (lf 1657386792527921232) (lf 13087653934)) (node (lf 14161207443) (lf 8486466154191170060422) (lf 3522845) (lf 133054732320846)) (node (lf 8043492070650799079562) (lf 102158438002440724053245970) (lf 3457387) (lf 8043492070650799079562)) (node (lf 90067113590792198824411146) (lf 121510263619740) (lf 86871887822876) (lf 90067113590792198824411146))) (node (node (lf 5033385995) (lf 11658617006051033448476) (lf 2007157) (lf 117659958689846)) (node (lf 30238247673863) (lf 58829979639883) (lf 3211577) (lf 14630649946)) (node (lf 10671579279) (lf 14832804051) (lf 3375481) (lf 10671579279)) (node (lf 4094009357) (lf 827491) (lf 10603487262) (lf 4094009357))) (node (node (lf 43431850270727) (lf 1859779) (lf 1693419987324829752) (lf 15369453626)) (node (lf 7895918115861830975622) (lf 14027432139) (lf 3424585) (lf 133056611369066)) (node (lf 1400995) (lf 5973401673) (lf 86871082516496) (lf 1400995)) (node (lf 92487031301390908245950482) (lf 127558852821158) (lf 10604183582) (lf 92487031301390908245950482)))) (node (node (node (lf 1204363) (lf 7852171285) (lf 129758144315562) (lf 15704342563)) (node (lf 26939175854093) (lf 47834057990151) (lf 3547567) (lf 1597552)) (node (lf 102814874558611) (lf 7583965201) (lf 3539297) (lf 102814874558611)) (node (lf 100616656707719) (lf 120410617757850) (lf 100065759117336) (lf 100616656707719))) (node (node (lf 13355901063) (lf 66524279021593) (lf 1990771) (lf 11677769774)) (node (lf 15944596496403) (lf 7047028745) (lf 3227941) (lf 14362124374)) (node (lf 33537051025429) (lf 120410953375891) (lf 3375473) (lf 33537051025429)) (node (lf 102815948431499) (lf 23623073872) (lf 100066027552796) (lf 102815948431499))) (node (node (lf 10403045515) (lf 450607) (lf 68727329415221) (lf 126456051843126)) (node (lf 100615582834835) (lf 120410416439435) (lf 3211583) (lf 15435874405)) (node (lf 1302681) (lf 1761367) (lf 3506553) (lf 1302681)) (node (lf 1433647) (lf 1876195) (lf 102265185058846) (lf 1433647))) (node (node (lf 96216999387275) (lf 11953940565911115726914) (lf 1711436585663037500) (lf 133053390143546)) (node (lf 10330573028832560988180) (lf 14832771277) (lf 3359055) (lf 983152)) (node (lf 434221) (lf 8120901717) (lf 102264245534736) (lf 434221)) (node (lf 133602945179827) (lf 66528037642343) (lf 12214255651) (lf 133602945179827)))) (node (node (node (lf 1597587) (lf 3825655859) (lf 62129722712141) (lf 16241680498)) (node (lf 10035389090457605750792) (lf 98531217821732469624815622) (lf 3522833) (lf 1015875)) (node (lf 120409073885339) (lf 1728595) (lf 3359079) (lf 120409073885339)) (node (lf 127005338427527) (lf 68725718605853) (lf 113259898847256) (lf 127005338427527))) (node (node (lf 40133315338247) (lf 102816351084699) (lf 1666395641519816754) (lf 11677859886)) (node (lf 10182981046451145187346) (lf 15638012103) (lf 3211559) (lf 14362214486)) (node (lf 10478164980977407000588) (lf 8929206032956583854226) (lf 3482023) (lf 10478164980977407000588)) (node (lf 129204361715851) (lf 63229100089443) (lf 113260167282716) (lf 129204361715851))) (node (node (lf 13624369291) (lf 1597507) (lf 112434528969722038816768052) (lf 12214796342)) (node (lf 118209782161559) (lf 8634004080183119200394) (lf 3547567) (lf 1876088)) (node (lf 1253521) (lf 1540278906820018198) (lf 3391869) (lf 1253521)) (node (lf 11745411214) (lf 1892455) (lf 117658348077086) (lf 11745411214))) (node (node (lf 96217938927759) (lf 1679561) (lf 3187075) (lf 13826023502)) (node (lf 1269787) (lf 1504246261309030414) (lf 3424597) (lf 1015928)) (node (lf 1417379) (lf 8120901657) (lf 117657408552976) (lf 1417379)) (node (lf 133602945163411) (lf 66528037642281) (lf 1597475) (lf 133602945163411))))) (node (node (node (node (lf 286727) (lf 3825639475) (lf 59930565173323) (lf 14362001443)) (node (lf 113811198697611) (lf 1026937276964864194) (lf 3285391) (lf 1597541)) (node (lf 50031738724379) (lf 113813011087502) (lf 3318163) (lf 50031738724379)) (node (lf 1876149) (lf 1558296054712647754) (lf 133050571571216) (lf 1876149))) (node (node (lf 1543626759) (lf 12282380438) (lf 110016824868412175078228012) (lf 100067235512366)) (node (lf 12013707411) (lf 127008023044231) (lf 3522841) (lf 126457662455886)) (node (lf 120409073901723) (lf 63228026216531) (lf 3342697) (lf 120409073901723)) (node (lf 7046832169) (lf 8389369885) (lf 10201464856) (lf 7046832169))) (node (node (lf 1812062219) (lf 68723570860061) (lf 134156727894194) (lf 12214362166)) (node (lf 30238247673875) (lf 50033081294923) (lf 3277107) (lf 15369715802)) (node (lf 1302559) (lf 7852433429) (lf 3506547) (lf 1302559)) (node (lf 4094009387) (lf 8634112179769926238370) (lf 10469900316) (lf 4094009387))) (node (node (lf 918828891648401546) (lf 1630403) (lf 1693419988130267224) (lf 117660227125306)) (node (lf 118208171532423) (lf 6241755149) (lf 3342661) (lf 15436021862)) (node (lf 417827) (lf 118761685827734) (lf 3383707) (lf 417827)) (node (lf 11215841098488869093392) (lf 128108608643271) (lf 128653464518686) (lf 11215841098488869093392)))) (node (node (node (lf 1204359) (lf 7852204085) (lf 1630361895557480490) (lf 1335397)) (node (lf 113811198828687) (lf 56630687899719) (lf 3416479) (lf 15704342595)) (node (lf 87421711769747) (lf 5436465169) (lf 3473761) (lf 87421711769747)) (node (lf 100617059377319) (lf 120960977617050) (lf 86871619387416) (lf 100617059377319))) (node (node (lf 11208351879) (lf 31339772715033) (lf 1657386792527921200) (lf 113261375242286)) (node (lf 12013756563) (lf 1646665) (lf 3359007) (lf 13825409102)) (node (lf 8043618171440365453450) (lf 133605092925651) (lf 3506539) (lf 8043618171440365453450)) (node (lf 102816082665643) (lf 193520221225040) (lf 10469269532) (lf 102816082665643))) (node (node (lf 5033517067) (lf 483383) (lf 68727597867123) (lf 119858981978166)) (node (lf 47830433718279) (lf 50033081278475) (lf 3522875) (lf 133055537627226)) (node (lf 10671546511) (lf 16443416787) (lf 3424633) (lf 10671546511)) (node (lf 7315365933) (lf 860261) (lf 10940039198) (lf 7315365933))) (node (node (lf 43432789811215) (lf 696393) (lf 68727329366077) (lf 126456320278586)) (node (lf 7896026202252887867526) (lf 14832738507) (lf 3162443) (lf 15704457322)) (node (lf 1466531) (lf 8120901719) (lf 10939924496) (lf 1466531)) (node (lf 92487031319405306755432466) (lf 127558852591782) (lf 10604216350) (lf 92487031319405306755432466)))) (node (node (node (lf 1335435) (lf 12148170901) (lf 129207784521898) (lf 15704809578)) (node (lf 26939175837705) (lf 56630151012359) (lf 3383707) (lf 16241942642)) (node (lf 120407060603027) (lf 114912791199888) (lf 3162467) (lf 120407060603027)) (node (lf 127005875314855) (lf 1810525) (lf 102264782405656) (lf 127005875314855))) (node (node (lf 13356032135) (lf 11511025036863824265240) (lf 64329148555347) (lf 15369355310)) (node (lf 29139004497941) (lf 99135754527527676485877768) (lf 3260709) (lf 15369683030)) (node (lf 33537050976269) (lf 133605092909203) (lf 3408241) (lf 33537050976269)) (node (lf 129205167038635) (lf 23623041104) (lf 102265050841116) (lf 129205167038635))) (node (node (lf 11476787339) (lf 450591) (lf 68727597867093) (lf 128655075131446)) (node (lf 100615985504407) (lf 129206509461643) (lf 3244351) (lf 15436914790)) (node (lf 1302673) (lf 1540279456911474758) (lf 3187075) (lf 1302673)) (node (lf 26941189349391) (lf 1908965) (lf 10603749406) (lf 26941189349391))) (node (node (lf 87420906365063) (lf 1646787) (lf 1711436585662906428) (lf 12483231802)) (node (lf 10330573028832560988168) (lf 1695823) (lf 3408207) (lf 1015920)) (node (lf 827437) (lf 5973385241) (lf 9664225296) (lf 827437)) (node (lf 133603213615283) (lf 62129454243913) (lf 12215148598) (lf 133603213615283)))) (node (node (node (lf 873787397950750854) (lf 3825655847) (lf 68726792478797) (lf 983075)) (node (lf 1204243) (lf 127008023060679) (lf 3178773) (lf 1597564)) (node (lf 102815008776339) (lf 50033618231379) (lf 3408231) (lf 102815008776339)) (node (lf 127005875298439) (lf 8389369941) (lf 117657945423896) (lf 127005875298439))) (node (node (lf 22541666230281) (lf 12550815914) (lf 1666395641519685682) (lf 133052584837166)) (node (lf 10182981059645284720658) (lf 13490512009) (lf 3162411) (lf 133055269191766)) (node (lf 10478164998020038606868) (lf 5973385299) (lf 3506545) (lf 10478164998020038606868)) (node (lf 129205167022219) (lf 106993846205060452603936802) (lf 117658213859356) (lf 129205167022219))) (node (node (lf 13624500363) (lf 581699) (lf 134705476960436) (lf 12214829110)) (node (lf 100615985488019) (lf 8634058123378647646346) (lf 3178821) (lf 1015909)) (node (lf 86871888822416) (lf 119311441649815) (lf 3416479) (lf 86871888822416)) (node (lf 96218677297294) (lf 1612345848116297798) (lf 119857371365406) (lf 96218677297294))) (node (node (lf 113810124972175) (lf 1745097) (lf 3195139) (lf 14362001475)) (node (lf 50029859676187) (lf 1504245711217672206) (lf 3359063) (lf 50029859676187)) (node (lf 1417385) (lf 119311441764505) (lf 119856431841296) (lf 1417385)) (node (lf 133603213598867) (lf 62129453998121) (lf 1335363) (lf 133603213598867))))) (node (node (node (node (lf 548871) (lf 3557187605) (lf 1630362445917470794) (lf 14362632278)) (node (lf 96217938911367) (lf 1630279) (lf 3293443) (lf 1876163)) (node (lf 50031738740763) (lf 1712209) (lf 3375457) (lf 50031738740763)) (node (lf 1026919682631073954) (lf 1558296054712647706) (lf 9664659472) (lf 1026919682631073954))) (node (node (lf 4764852231) (lf 12282282134) (lf 130307430383788) (lf 102266258800686)) (node (lf 10403111059) (lf 7896134315035445444742) (lf 3162395) (lf 128656685744206)) (node (lf 120409073868947) (lf 50033618214931) (lf 3359083) (lf 120409073868947)) (node (lf 15637749927) (lf 121510733455517) (lf 10201530392) (lf 15637749927))) (node (node (lf 2885804043) (lf 68723570810909) (lf 134156727763122) (lf 13087719478)) (node (lf 47830433718291) (lf 58829174317131) (lf 3309875) (lf 126458467762266)) (node (lf 1288046537603203086) (lf 102762974726248130400632852) (lf 3342709) (lf 1288046537603203086)) (node (lf 4094042157) (lf 8929260084949279064226) (lf 10469965852) (lf 4094042157))) (node (node (lf 1171471) (lf 1663171) (lf 1693419988130267192) (lf 119859250413626)) (node (lf 118209782210711) (lf 7315496973) (lf 3260743) (lf 15436054630)) (node (lf 811043) (lf 118211594469526) (lf 83572547584016) (lf 811043)) (node (lf 1466419) (lf 127008828350631) (lf 10604118046) (lf 1466419)))) (node (node (node (lf 1335431) (lf 4094074901) (lf 129758144512202) (lf 15435874339)) (node (lf 7600842263877932630150) (lf 56629748359175) (lf 3449251) (lf 15705071722)) (node (lf 102815008792731) (lf 7583965261) (lf 3490145) (lf 102815008792731)) (node (lf 96218610196615) (lf 120960977551514) (lf 10939990040) (lf 96218610196615))) (node (node (lf 13355835527) (lf 66524279136281) (lf 1657386792527724592) (lf 117659421818926)) (node (lf 14161240211) (lf 7047028807) (lf 3178789) (lf 13825441870)) (node (lf 1286173) (lf 133605361361107) (lf 3342701) (lf 1286173)) (node (lf 96218878664843) (lf 193520221225040) (lf 10940022812) (lf 96218878664843))) (node (node (lf 9597722763) (lf 483375) (lf 66528306159701) (lf 12214640694)) (node (lf 47832447000599) (lf 99740291179273090748661770) (lf 3244349) (lf 14630715482)) (node (lf 87421510402190) (lf 16443449557) (lf 3449251) (lf 87421510402190)) (node (lf 7315234829) (lf 893029) (lf 95668115193886) (lf 7315234829))) (node (node (lf 43433863553039) (lf 696397) (lf 68726792364093) (lf 128655343566906)) (node (lf 1253401) (lf 15906480331) (lf 3342667) (lf 15704490090)) (node (lf 1859747) (lf 5973401625) (lf 95667175669776) (lf 1859747)) (node (lf 102816619602099) (lf 127008761233574) (lf 11677319203) (lf 102816619602099)))) (node (node (node (lf 1597579) (lf 16443154611) (lf 1941613) (lf 917539)) (node (lf 44531361882121) (lf 56630687883271) (lf 3178765) (lf 983107)) (node (lf 102814874558603) (lf 114912791167120) (lf 3309923) (lf 102814874558603)) (node (lf 100617059360903) (lf 8389369947) (lf 10201096216) (lf 100617059360903))) (node (node (lf 13745036271623) (lf 1531963) (lf 64329148424243) (lf 126455514972206)) (node (lf 46731190542357) (lf 14027399367) (lf 3309861) (lf 126458199326806)) (node (lf 51129237020685) (lf 133605361344659) (lf 3441009) (lf 51129237020685)) (node (lf 102816082649227) (lf 193520221225040) (lf 10469531676) (lf 102816082649227))) (node (node (lf 13624270987) (lf 385055) (lf 68727597867061) (lf 12214730806)) (node (lf 118208171548823) (lf 129207314768011) (lf 3277119) (lf 15704342629)) (node (lf 1286297) (lf 1540279456911474710) (lf 3219847) (lf 1286297)) (node (lf 11745444006) (lf 1941733) (lf 13087522846) (lf 11745444006))) (node (node (lf 96216999387271) (lf 1679555) (lf 1711436585126035516) (lf 12483264570)) (node (lf 10330573028832560971784) (lf 1504246261309063238) (lf 3342675) (lf 16241328242)) (node (lf 827445) (lf 8120901705) (lf 13087408144) (lf 827445)) (node (lf 102816619585683) (lf 62129454243881) (lf 12482723875) (lf 102816619585683)))) (node (node (node (lf 1105927) (lf 11437233557518980268054) (lf 68726792478765) (lf 1335416)) (node (lf 1812127763) (lf 127008023109831) (lf 3227925) (lf 117661569302606)) (node (lf 120407194820755) (lf 63228026200147) (lf 3457383) (lf 120407194820755)) (node (lf 6715398561535624495238) (lf 6241820701) (lf 119856968712216) (lf 6715398561535624495238))) (node (node (lf 40133852274697) (lf 12550815898) (lf 1666395090623021106) (lf 11677925422)) (node (lf 954862087250813074) (lf 15638077641) (lf 3309867) (lf 14362280022)) (node (lf 10478164998020038606860) (lf 7852433491) (lf 3359091) (lf 10478164998020038606860)) (node (lf 8633859947400709554314) (lf 106994141352965631956762658) (lf 119857237147676) (lf 8633859947400709554314))) (node (node (lf 15944059559947) (lf 614467) (lf 66528306077785) (lf 12482797626)) (node (lf 118208171532435) (lf 1679437) (lf 3195205) (lf 1876092)) (node (lf 1335331) (lf 118211661586583) (lf 3441021) (lf 1335331)) (node (lf 62125695688721) (lf 1612345848116297766) (lf 10604027934) (lf 62125695688721))) (node (node (lf 113811198713999) (lf 1876169) (lf 3227907) (lf 14362894422)) (node (lf 32437539397651) (lf 114363102478534) (lf 3424599) (lf 32437539397651)) (node (lf 1876137) (lf 119311441666201) (lf 126453501706256) (lf 1876137)) (node (lf 6863008549520194945170) (lf 108807751456828358694338600) (lf 1597603) (lf 6863008549520194945170))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf72212c3cf0849 0xf7a37ec25d04c6 0xc0237fc16102ce 0xadc1804701860e) (w 0x159428d4703860a 0x12b62b284ac8e0b 0x1bce379837b0b49 0x1532383c0a7047d)) (q (w 0x153c29b47098a9e 0xf0c1f4470b8a9a 0xdfe1bf82848e1b 0x1534387c54f0a15) (w 0x11a4389c3b50e23 0x1c5e1f984648e2b 0x152a256c4ad0a0d 0xc4c2bf47198e0a))) (q (q (w 0xc4c2b5471b8dc2 0x138c28284b68e3b 0x147a38fc27302f2 0x69c200451f8922) (w 0x1c8e2b285328e43 0x892392c1b903b9 0x65c113472783f2 0x1cae0fc823c8e53)) (q (w 0x1cb60fe811d047d 0xfb2397c3130769 0x7f400e47318336 0x1554261473382da) (w 0x5e40f584af0987 0x1cd6073814e83d7 0x146e21587230a35 0x1cde20c83f307c2)))) (q (q (q (w 0x12d4031827102f1 0x128424084850932 0xc00080b9093e 0x9bc05d4271800a) (w 0x424b849d00c6 0x6641f540638006 0x8440e5827084df 0x11d2240c47108ee)) (q (w 0x73c138820f0426 0x83c13844818902 0x5cc05c41cb8396 0x18e001849d00c6) (w 0x400182510215 0x4c4031847b094e 0x14c42704063806e 0x2ec13980b98942))) (q (q (w 0x7dc0db801c8177 0x16542c9823f0482 0x55c2c785990b22 0x1422085c25504ae) (w 0xecc0b9c55b0aba 0x12161cb8481041f 0x7c242810b0b91 0xe409880fb012e)) (q (w 0x18e0318107006e 0x41e33f86070039 0x42e312808d0c91 0x191c2fa80810039) (w 0x12542ac44858c4a 0x1266288850e892f 0xdc0ab81510b19 0x54c2c5449d80c6))))) (q (q (q (q (w 0x4c401b849d0b56 0x12b41d9406380c6 0xb9405d4131828e 0x2ee00380030686) (w 0x720a3c24d0ba5 0x140a08ac1150232 0xb9628381198aca 0x5d60ba817704e1)) (q (w 0x19842fc81150ccd 0x1a0c305801c822b 0x46c089811702ef 0x4642ac4113822a) (w 0x188c34e801c822b 0x19842fc801c84e3 0x9cc05c80bc8687 0x1c00183450426))) (q (q (w 0xa7c17f400387a2 0x2f609885ec8173 0x2ea098c37d06fd 0x72a05dc13702ea) (w 0x1840014135826a 0x4de2a784fe8007 0x720bac56509f9 0x7620e5c6470bea)) (q (w 0x141c1d942ff835e 0xdb432d437d892a 0xdf427e437f8c96 0x5d4283437d86b2) (w 0x156a24fc359093b 0xc23a44a18aba 0xe09a80bb0902 0x61a09ac4dd04e5)))) (q (q (q (w 0x12e2240c6df0c46 0xbea245c1790916 0x142c1db44a789e6 0x2f2247c54d091e) (w 0x16411e40bd8006 0x156c05e44ad847e 0x2ec1d98509091a 0x8404b80630072)) (q (w 0x54c01b803b0046 0x5a40b682288043 0x48408e81768047 0x2040a74063824a) (w 0xd9a25ac121017b 0x129a25cc26504d2 0x6e42094495892a 0x125624a8506894f))) (q (q (w 0x2340a744e18766 0x5ce0b983b689fb 0x12342ad80030b51 0x2ec04b83b30a12) (w 0xdc01d80210072 0x861e184108007 0x13ca01cc11f0039 0x25e283803b8aca)) (q (w 0xd641f0851f0a01 0xaae13282aa8177 0x12362e782510c4d 0x123412b824f0ba5) (w 0x14060cc81dc891b 0x140e37183250d8d 0x1536132826b07dd 0x722fac3f307c1)))))) (q (q (q (q (q (w 0x722f8c5f10c56 0x72011c4b90046 0x17922fcc67b0c06 0x302301c5e90776) (w 0xf6422140c1842a 0x6dc0ec460787a6 0x682311c0850c17 0x7bc11e41a182d2)) (q (w 0x19860fb82248c8f 0x124429c40d381a6 0x18bc1b6863e8923 0x9f414083188d07) (w 0x1ce62b285268dbf 0x1cee161831b0725 0x149a39ec54f0a81 0x159429f45278e46))) (q (q (w 0x10ac29384088acb 0x125e24b853e8e7f 0x12bc29fc55508f1 0x11a23a0c1790012) (w 0x11342f5474386f6 0x10ec2b2854a8e8b 0x1d260a9859c8e8f 0x223a2c7450bd9)) (q (w 0xaaa23cc47b08f2 0x128429a447b856e 0x11ee23d83008e97 0xd2c1d5474d860a) (w 0x124e24984cc8757 0x123c266c22f0e85 0x30c0a7448f86f6 0x5bc1e983c68e87)))) (q (q (q (w 0x1d3e1d28470878f 0x10523a8c2d10609 0x11aa3a9c05500ae 0x1d5e1db87558e22) (w 0x762279c72309e5 0x14ec29547238372 0x1d2611787488a57 0x15062a0854f0a51)) (q (w 0x1d6613382690725 0x1d5e18983f30ead 0xe2276c55509d9 0x11da01cc6cf0d32) (w 0xc40a7475b8832 0xcc41c9475d8112 0x1d8620c842e8ebf 0xd9a3b1c29f0609))) (q (q (w 0xc023b2c031006a 0xbb41c64767811a 0x1da608f814e85db 0x723b5c08d0609) (w 0x13722c7c5990b1e 0x137613980090a7e 0x2dc059803f006e 0x111229fc0f301ea)) (q (w 0x7e412145998772 0xf161e983c48edb 0x110a3b7c5110a79 0xcbe197838d06a2) (w 0x1122176c2ed0725 0xf9c1e3435183f2 0x7c60f882248ee3 0x1dce01e823301e9))))) (q (q (q (q (w 0x1dd616282cd09b9 0x8fa3bbc3c30885 0x25c1d64779824a 0x101a3bdc30b05f2) (w 0x12741da477d8832 0xc7426e477f86b2 0x3f41c4431d864e 0x85c11e47818596)) (q (w 0xdec389846a8f07 0xa7c1b3471387e6 0x1e1e1cb83888f0b 0xe1c3c4c2e50761) (w 0x122426c84ee8f17 0x143a277c009059e 0x7e4222476f8ede 0xed404b82f68f1b))) (q (q (w 0x13fc38783b08f1f 0x1c3e185842a89ff 0xec23b6c1bd0ed9 0x14241d8479186f6) (w 0x11c42adc55b0aba 0x1e560aa856e8f27 0x10aa3cbc193044d 0x9ca3ccc3b10ede)) (q (w 0x95431244e589ca 0xf7628d83dc8f37 0x132228dc0cf0efd 0x158c23b44c989b6) (w 0x143e1d8850f0a22 0x1172288c30b0765 0x1e762218449042e 0x6823cfc033044d)))) (q (q (q (w 0x1e8611182250062 0xeca3d1c3c30f39 0xb941d947a58626 0x83e10784768f4f) (w 0x14e429d850d0769 0x4dc1ab45398856 0x1e241c241378a16 0x10ac3a584708f13)) (q (w 0xfa439083ee8e97 0x6860be81a08e43 0xd841b380db0701 0x138e27182728f53) (w 0xeca3d5c71108c9 0x1b43d6c2f9012e 0x12541da47af861a 0x1ec60948392892b))) (q (q (w 0xd823cdc79b0b9d 0x9ac1e347b3853e 0x30605280c0878f 0xf123b8c2650ee1) (w 0x5a40cf43c582de 0xf260b783c8833f 0x802153c265054d 0x9a419d420182da)) (q (w 0x7060b581c08677 0xb620dfc16b037d 0x9a419c42d984ce 0xaa613282a88673) (w 0x11720ffc16d03fd 0x99c16e43d987b2 0xb6e13382da85bb 0x109a200c3d50801))))))) (q (q (q (q (q (q (w 0x97414d442787ae 0xb3e12f82ce8537 0x116a1ffc3cd07fd 0x5940f6445b87a2) (w 0x7a60b281e883db 0xcaa0b0c1610315 0x58c0d5418b84c2 0xa6612e82988357)) (q (w 0xef2195c167077d 0x59c1e043bd82ce 0xf0606c8796877f 0xe222ec7490d7d) (w 0x5940f540398c3e 0x7ae12f84ee82cb 0xc72277c25f0ee9 0xdbc28d431d84c2))) (q (q (w 0x121e24380088e93 0x22244c4890011 0x11fc004447d88fa 0x26241800888ff) (w 0x5e2241c4af02f1 0x12cc0bc44af8962 0x5e625b81788963 0x962259c4d504b1)) (q (w 0x134c12c44b789ae 0x9ce26f827284b3 0xba215ac4eb0569 0x13e41a342e989e2) (w 0xd1e27d834689a7 0xad2269c55d09a5 0x153c1a342b58a9e 0xba629d82e8868f)))) (q (q (q (w 0x129224dc4db0935 0x136c25544a589b6 0x13562aa85148957 0x11f225ec5550979) (w 0x155c257447d8aae 0x9ce2ab8272895f 0x12c223fc54908fd 0x14c427344b18a92)) (q (w 0x26298800889af 0x138a243c505090d 0x136424444db8a0a 0x5a60b4801c8913) (w 0x720b7c16f0039 0x5ac00e415f82be 0x5b60b6801c82d7 0x720bdc17b0039))) (q (q (w 0x183400e44d98bfa 0x138e2e6801c89bf 0x72273c6110039 0x186400e44eb8c36) (w 0x13e62d7801c89e3 0x7227dc61f0039 0x15b400e45058c2a 0x3e0078186803b)) (q (w 0x61a00ac015030d 0x17fc0c340198032 0xcae131832a830f 0xefa1dec2630779) (w 0xf2c19543bf84c6 0xef61e583bc8657 0xf121dfc3cb077d 0xf4c1e4451584d6))))) (q (q (q (q (w 0x5be135816e8793 0x13620afc5fb02bd 0x1a1426f44d984b6 0x61e343818689bf) (w 0x139a271c5d709c5 0x1a5427544e78d16 0x13c634984f089d7 0x13ea27cc5b909f1)) (q (w 0x1a3c28244fb8d32 0x762bb801c8a0b 0x14c600a800f02d9 0x6fa158c2b10e3d) (w 0x121c263453b80b2 0x11141a68448898f 0x45608a8388869b 0xbe22a4c39b0f01))) (q (q (w 0x1540df454f80da 0x155e225878c8aab 0x892096c00d0259 0xd5a2aec1fb01ba) (w 0xa5417d456d8636 0xca4277429580d6 0x1476250851c8aef 0x13ce21584f305ed)) (q (w 0x5a22d7c0cf06ad 0x4941c745b9805a 0x108c210871e8b9b 0x17fe20c842a8bfb) (w 0xa6a0c5c26d0315 0x1064238426d804e 0x16c40ab85908537 0xc6c1b0460d86f6)))) (q (q (q (w 0xcea308c385050e 0x18561b283610156 0xbda30cc3bd0875 0x103a136c2f904da) (w 0x94244461b8786 0x12617d82f70092 0x11d2292c48b0a49 0x113414d461f8ab6)) (q (w 0x30606080f88537 0x3e61f782bb07d5 0xec209bc1370761 0xa941b242bb874a) (w 0x1a2e0fa84448d0f 0x6f408bc1170481 0x1dd614883548d27 0x105420781b5084d))) (q (q (w 0x1e5e0da82408f03 0x9f613e829d0c29 0xa760f3831b0879 0xe3a30ac2c3071d) (w 0x7e411147b585b6 0xeca3dcc1890f6f 0xe9c14247bb874a 0x39434343a78752)) (q (w 0x1a1e07283648753 0x83e1d28245041d 0x6aa3dec0c90efd 0xfa225ec483097a) (w 0xc7c2bb47bf87e2 0x1f0619287748aef 0xa123e1c4990a59 0xc2c2ff428585e6)))))) (q (q (q (q (q (w 0x1f1609282408bff 0x120a3e3c1f90f41 0xfa23e4c3bf09aa 0x12bc26047cb853e) (w 0x4d427682ce8f9b 0x13b61b785ae859f 0xc022d7c76f085d 0x1f3e16a841500aa)) (q (w 0x16c2388c7110761 0x49c1c947d182b2 0x5442d84127866e 0x1f5616183048fa7) (w 0x1c823ebc3490675 0xed23ecc3e90582 0xdc07847ab8f56 0x1f763b784308fb7))) (q (q (w 0xd5a3efc3130e5e 0xe9428747e1864a 0xc4c2d7872e8a1f 0x187e1d2861e8b5f) (w 0x7a23f1c7dd0769 0x10e421d83230436 0x120c28c84c3077a 0x8fa10dc5fd0916)) (q (w 0xa7608d838d053a 0xc8e22b84550bf9 0x86a032c2f100c9 0x91c12283fb07f2) (w 0x11a423287170492 0x113423a829b08e2 0x142425085070aca 0x186210dc50b0e12)))) (q (q (q (w 0x4d42fe84d5040a 0xe741d083f90832 0x11a4232871708e6 0x141c2b2844d08ea) (w 0x142c38485090942 0xfec119846a826b 0xbc60828386840b 0x5a2261c3c30e41)) (q (w 0xf1226ac0310156 0xf160dc81db0336 0x18661f983ed0ca5 0x1434248843107e2) (w 0x1f9632d837f076a 0x19523f3c1b70481 0x1fa620b84190826 0x195a3f5c1df0cad))) (q (q (w 0x1fb61a987e58fca 0x1fb23f2c7eb0fc9 0x18942b8830d0fd6 0x1d4016802f0c92) (w 0x19623f6c089010e 0xa2419147ef888e 0x1964093864c8fe3 0x17cc22a844d09de)) (q (w 0x49e161809d0c9e 0x11c23f9c1b90ca9 0x9cc04c839d0852 0x11f423282c90086) (w 0xbe41448293024e 0xec250870905f6 0x141c284850b0936 0x17cc322872f0a26))))) (q (q (q (q (w 0x96404e830b0c9e 0x514048808f03a6 0x196c32e87ed00ce 0xbd432b835306fe) (w 0x15c2021c013046e 0x10e021812782aa 0x72c02a80530481 0x1fc2021c7ed0086)) (q (w 0x1c2430f82fb040a 0x142c122820f0076 0x1cbc2d985930a0e 0x1ec2b8815102a6) (w 0x10c321824f0c4a 0x19c32785f30c8a 0xd4c1bf865b0cba 0x190a021c6570616))) (q (q (w 0x86c12786590e5a 0x54439785b3074a 0x197432785f30c8a 0x195c1a9837f0cb6) (w 0x1fb404181cb0216 0x10c324807d0ae2 0xc22883468087 0x106415981eb059e)) (q (w 0xb8432b85af0862 0x2e418380990136 0x12441c282c30096 0x1434285849b0232) (w 0x1e2c1d885130a0e 0xccc32c864d072e 0x19143c2831b066a 0xbd404e864f0be6)))) (q (q (q (w 0x10c41f9865a8007 0xc4c397850d0922 0x24404780030ca6 0x1fac00981d3001a) (w 0x19c021864b01be 0xe32e81270cae 0x1f632d837b0b25 0xe001808382a6)) (q (w 0x16ba047c0d70b25 0x197432b87e90106 0x15c02a85710fd6 0xe00181cb00e2) (w 0xe0421882c10c31 0x12440a9865b0cae 0xda401683b50a1a 0xac1b383650692))) (q (q (w 0xc3401780430c96 0x15c43f580890c92 0x1382001c00300ea 0x19341b38399050e) (w 0x43408f80af0b66 0x37c085830d00ce 0x1ec2b880430c96 0xc3128087090a)) (q (w 0xda4143849480e3 0x90a03ac36306ce 0x195432180838372 0xbe41c382cb020a) (w 0xecc283803b0232 0x5442d940898732 0xccc32680890133 0xc3403a831b0162)))))))) (q (q (q (q (q (q (q (w 0x19c085807b0ae2 0x21c24280df00e2 0x10c32580030c4a 0x10e1bd865a8007) (w 0x1932038c05902d5 0x23a03ac5b30222 0x22632d837f06f6 0xb0c16583050c91)) (q (w 0x10643f987e8811f 0xe941cb807481af 0xfe41fd85fc80eb 0x121c05985928217) (w 0x10c40f1817902a6 0x17c1a282130216 0x4fc09e8475039e 0x16cc00f8245041e))) (q (q (w 0x49408881cb0c86 0x17cc322811f0246 0x12ac32d80fb0c9e 0x128428684910a26) (w 0x197403a83b30a12 0x7e09386570626 0x28c103843702c9 0x91411c813d08ea)) (q (w 0x195401a808e80bf 0x190c08e81b90396 0x7640d4805900be 0x7840f1862503b6) (w 0x12ac001864f0fd6 0x142425085130926 0x7c32683870712 0xecc283811901f6)))) (q (q (q (w 0x1d409386570626 0xc7c085405f8cba 0x11d430d82470cb2 0xfe41f983230ca6) (w 0x19142178431082e 0x1d8432a864f0be6 0x196c02f843107f6 0x1424250850d0922)) (q (w 0x19341c383890586 0x141c08c80fb003e 0x49c32b83130766 0x7e04c865d00ea) (w 0x187c225844d0fdd 0x2a411f8643048a 0x16cc32d865d0156 0x7c0a7808902a2))) (q (q (w 0xa3c329405f8006 0xa1c05984c3090e 0xab401f82b501e2 0x1964085865502f2) (w 0x115c20c84230646 0x187c23b8455089a 0x193c2f986450ca2 0x1dcc28484a10a16)) (q (w 0xc4c1db8513094a 0x5442d983a50cae 0x30c0a985930cba 0x22432d81550ae2) (w 0x1d6001801f029e 0x195431287eb0ec1 0x23e12081bd036e 0x23c321824500e9))))) (q (q (q (q (w 0x124402f81cb0082 0x195c18983b70a1a 0x16cc1d281550ae2 0x53c044865d02a2) (w 0x189202fc003003e 0xc401981db0fca 0x15c4189805f01ca 0x7c0a781550cae)) (q (w 0x4941c940038006 0x6400a81ca803f 0xe643c5405f8ca2 0x17e007805e80eb) (w 0x110a044c3b90f7d 0x902047c34f0692 0x23418140998372 0x42e17582dc8147))) (q (q (w 0xb62086c0690639 0x44620a841105de 0xfc1da82b50a15 0x17e328805e807f) (w 0xf82093c1fd047d 0x11c209fc46b0e32 0x2b411e416588be 0x153c2e841cf8482)) (q (w 0x193416881250c92 0xec16180fb0f0e 0x46c2d941eb8232 0xecc1cb83a50c9a) (w 0x75a0f5c1eb0a0e 0x77c31281d9005a 0xa8403c8302840f 0xc4c0b9875a80f3)))) (q (q (q (w 0x10ba109c3a502e7 0x13541b24239882e 0x37c3b4425986c2 0xad602e81d884e7) (w 0x5b2160c7d706c9 0xd2c14242cf8152 0xa1615b8393071e 0x7fa15bc03103b5)) (q (w 0xb862248443042e 0x1dac085c10b0605 0xd8c15c82a8863f 0xc4c354434586ce) (w 0xd3e1bd8756868f 0x76a1bfc1bb03b1 0x66411343b7832e 0x5ac0b481dc8887))) (q (q (w 0x994133876a88bf 0x39406f8176890b 0xfbc0d3819e8927 0xa7c1f7419f87d2) (w 0xc14142830089c3 0xd3e117834e850b 0xf4c1ea87cb0da9 0x98c1e587408a9f)) (q (w 0x103439d843e8797 0xb401783ee8c33 0x47c055814e8c37 0x38c06e81068dab) (w 0x1cee01983ee8e33 0x2c009815301d9 0x1d5e0aa857a8e83 0x1ec419c834b071d)))))) (q (q (q (q (q (w 0x2c00980ec8ed3 0x1dce0ef875681db 0xb3a3c2c719029d 0x1efe113822301c6) (w 0x523f2c0ab088d 0x8ec11441d183a2 0x2cc09e41dd83ba 0xbbc20a413d8202)) (q (w 0xa4417d42298822 0x14e6185853885df 0x1fa612b82530ba1 0xbe23f5c05b05b1) (w 0xe2c3f547ed8616 0x90411d8229082a 0x1fbe3d383888fd7 0x121c25f47f18732))) (q (q (w 0x3c1a141ab8356 0xd0a25fc66b002a 0x19323f9c1cb049a 0x17423fac667049a) (w 0x5a40eb4147828e 0x61c00a800f02d6 0x14c0e784e28fef 0x1fe60ec81d7005a)) (q (w 0x7640eb80530b71 0x1fee192878a8b73 0x1ff612a82510c85 0x51a3ffc019097d) (w 0x1e6a400c7fd02a6 0x484120479b8fd2 0x1ff63fe81469007 0x1fda402c1cf0b71)))) (q (q (q (w 0x201412047f78032 0x17843fb81ad100b 0x5427145d78bae 0x178400c85e1001e) (w 0xb2c08a875a900f 0x1d1e3a38466822b 0x452404c29107b9 0x4740a74115872e)) (q (w 0xb2c18687f09017 0x11a2407c105101b 0xb2c3d647118e22 0x3e415347ad861a) (w 0x20461e183ee854f 0x111a409c3c307d5 0x1c141ef4447815e 0xbb404682da902b))) (q (q (w 0xe643d648178726 0x125618684948f5b 0xd1a40cc087029d 0xe642e44347861a) (w 0x2034333481b872e 0x19bc33185730b6a 0x3ec0908123103b 0x47408f881c903f)) (q (w 0x2034031481d81f6 0x14142fc84f90686 0x3ec40f881d003a 0x20360ef85ae8a0b) (w 0x2076367837b0b3d 0x39c0cc87670689 0x20861898712903f 0x16442b786370c76))))) (q (q (q (q (w 0x2043f948238c7e 0x93402f4825810e 0xe642da44bf897e 0x17c126866a904f) (w 0x32c29f48298032 0x122c28c832a9057 0xbde16582f6905b 0xb02417c3350689)) (q (w 0xb6a418c765006a 0x1862419c39305da 0x10fa30cc7390aca 0xb0c18d840d0a82) (w 0xecc1ca838f071a 0x15061dd86190a0e 0x9ca30cc0e51031 0x18640b58333102e))) (q (q (w 0x6e40db81250eb2 0x205e226848e84e7 0x206631882530c99 0x20d62f882530395) (w 0x206c2df83a50da1 0x195c129863a9037 0x192c129862e906f 0x13fe27f87e09073)) (q (w 0x15c202bc0570ebd 0xc7241dc56f04a6 0x125241ec2cd058a 0x954271483f8522) (w 0x95402f41cb8396 0x6e4088405f900e 0x195c12a85e68223 0x111e22381269083)))) (q (q (q (w 0x76a421c37b0b5d 0x211e30d88458336 0x175a15bc02b056d 0xac22ebc17d0302) (w 0x71c0d1820b05c6 0x10b423984710856 0x104402e840e8417 0xc5413d83168563)) (q (w 0x1df43e1851085c7 0xc5e16585dc862b 0xe323e1c2cb0711 0xd341ec48498236) (w 0x1fc18043d9888a 0x88c03b82ce888b 0x15aa03bc1db044e 0xc3fe484b82b6))) (q (q (w 0x1002426c24d046e 0xdbc2d342bf857e 0xdec2ce484f86da 0x47c091816890a3) (w 0x213c42886be90a7 0xc4c3d382f090ab 0x1bba178c5c70732 0x8c08347a78596)) (q (w 0x47c091872910af 0x125c23947298292 0x150c28f83de892f 0x147628e83de8a3f) (w 0x89404080b10045 0x39c39a861906c6 0x216e02a81d690b3 0x21762c6837b0bd5))))))) (q (q (q (q (q (q (w 0x65c0b480590b71 0x21641b18227015e 0xda442a80e70972 0x2166426825110ba) (w 0x21642c8837b0c7d 0x217e0a98859849e 0x15ac2d583130f75 0x12643ddc15b02ae)) (q (w 0x178c1f983e10a42 0x89c14381890332 0xdb42ed80db06ca 0x12342f685eb0bce) (w 0x94442c885f028e 0x76a0a3c23706d2 0x69c0ed485990b6 0x217e06f845e90b7))) (q (q (w 0x1cd4090811d10ad 0xb74381485781ce 0xc1c3f7427b84f6 0x2343b583030586) (w 0x198606e866085bb 0x14123f7c0810c15 0x218611b81250222 0x53a431c2910efd)) (q (w 0x5bc0a8815510c2 0x202e4058169090a 0x202e4058121029d 0x21860b484850bf1) (w 0x8fc12081b7059d 0xe541c6881a90cb 0xf2613583c8871b 0x19226ac26909a9)))) (q (q (q (w 0x39c38c405180a2 0x1c661b6885080cb 0x1ff2298c0190a61 0x20a425f4825904a) (w 0x1e1639a8784897f 0x1e721e5c1670795 0xdbc3de46078c0e 0x6ae0b181aa8f3b)) (q (w 0xc8a2fec3cf0bf9 0xc4401f4323879e 0x104402e82d8807f 0x61c29842d9881e) (w 0xc460fe8446830f 0xc7a1e2c0110789 0xde401f431f811a 0xf3e0a987ba807f))) (q (q (w 0x8240f4804b098d 0xe1c1c2809f019a 0xc943f0843f0872 0x19ac3ff409f8776) (w 0x1ac14982fa819b 0x1dfc033874283d3 0x73438f440f892a 0x4ec09c839f0746)) (q (w 0x1fea07fc0ff0166 0x4b209cc147020a 0xc342c4412d8016 0x914287413b8d5e) (w 0x3740f841cd828e 0xf8c28c83be83e3 0x5d438280490f82 0xeb41be85070076))))) (q (q (q (q (w 0xe7e429814e8093 0xd120f8c1f10fed 0xe8e11280230162 0x111e35782910dcd) (w 0xf7a263c02b044d 0x12843ad45318b32 0x1c7e148840e8b33 0x4e23ddc05d0e99)) (q (w 0x16401141398732 0x89c05681970b72 0x1002011c4b9044a 0x17b207cc3eb01f2) (w 0x53427144018832 0x89c111802b0152 0x21640ed884d04a2 0x1afc41f85868f7b))) (q (q (w 0x1c7c35d47f78d5a 0x21340a3814901ce 0x8343e4471f861a 0x142c3848717026a) (w 0x1aa417786ba826b 0x47c1cc857c85df 0x37424c84fd0762 0x1741f081690a42)) (q (w 0x28c3b381d9050e 0x15a41f9808d090a 0xc2c18985870af2 0x65c0c481470e36) (w 0x54442687bd0332 0x1bc21f0c30702aa 0x1aec36581390aba 0x37427e8023023e)))) (q (q (q (w 0x1d9c0ec805d09e2 0x17142c18347011a 0x1ef40cb830707c2 0xf860aa8151109a) (w 0x1fc416e82c308f5 0x8c08f86cb0732 0x37404684fd01f6 0x1aec148804885bb)) (q (w 0x1fc418d82c3103e 0x203c08280750732 0x185c0cb8189028e 0x21340cc86e10d22) (w 0xe8c03382ee8093 0x124365811f029e 0x37416e82e30d52 0x1b840cb8013013a))) (q (q (w 0x171442687bd0332 0xec0aa858302a2 0xf840a383b50a0e 0x214c38f814e85bb) (w 0xc9c40f86ba85df 0x1fc4024831b0586 0xbbc365810500ea 0x65c0a382e30d52)) (q (w 0x160c42681990dc2 0x1c0c39a82aa8093 0xb8e02e8059060a 0x5c040804903b2) (w 0x65c2e282dd09e2 0x54442687bd0332 0x7c2024c3e102aa 0xaac13f827b0362)))))) (q (q (q (q (q (w 0x53c011811f031a 0x764171816901ba 0x65c0cc808d090a 0x7c213dc84d0f7a) (w 0xbac18c81b104fe 0x1d3413d80a3063e 0x3740a78023023e 0x12140ec82e302d2)) (q (w 0x6640cb818d011a 0x7c60aa884d0f7a 0x9ee06e80130745 0x140c08f840f0d49) (w 0x5d41aa85f50afe 0x9fe1da85070e0a 0x51c122844d0c3d 0xb7637186e70557))) (q (q (w 0xa4435582ab0d5d 0x9fe0a3827f05ba 0xa443e08039081d 0x1b9435685870dee) (w 0x5d40aa801304fe 0x7c40cb83b50a0e 0x62442681990092 0x15741f081470f7a)) (q (w 0xb242124039909a 0x1a429783bb05f2 0x15741e5848b0d7a 0x10ac11881c90646) (w 0xa2c14a83df0862 0x1c5c1f985f50e26 0x1a7c35f857b040a 0x19f4359859d0d6e)))) (q (q (q (w 0x124438480390c0a 0x1434285803b0e0a 0x27413d83b50a0e 0x6640cb8189028e) (w 0x5540a9884d0f7a 0xe60f8804907c2 0x121c27282e701fd 0x41c35e8041089e)) (q (w 0x214c39a427b87a2 0xe8c1a480810676 0x39c25c834506ca 0x9ea13fc199032e) (w 0x9fc34f828b052a 0x130426581e5046a 0x8340bc848b095e 0x11ac14381c90346))) (q (q (w 0x1bf437f84310856 0x1c1424887090bea 0x142c1e884ab0076 0x1eac28985070a1a) (w 0x9340a3824f076a 0xfcc42681970312 0x39c011873484f7 0x139c35b80810047)) (q (w 0x21343de8199032e 0xc6c17886ce84ff 0xd1439a87290557 0x1afc2c3808101ce) (w 0x65c13f827b09f6 0x54442687bd0332 0x7c402483e102aa 0xe7c367427b8072))))) (q (q (q (q (w 0x20443181390186 0x13ec35686f7002e 0x6640cb81470dca 0x31c1ab4139909a) (w 0x5e421a8041090e 0x8342cd86ab0bf2 0xa5c1e881c90346 0x11ac37e86ff0522)) (q (w 0x1c5c1ef84310856 0x1c140ba83f30bea 0x1c2428684910a0e 0x51c1da82dd0a16) (w 0x21340cc81970312 0x1ef40a9827b0272 0xe40f8804907c2 0x68c19186ae8273))) (q (q (w 0x10ac235828d0522 0x1c5c37e86ff0862 0x73213dc3f30bea 0x1b9c122861f0646) (w 0xa5e3078689028e 0xa5c1fc8289007d 0x1684352857f040a 0x1c14248870904f6)) (q (w 0xed4283850d0a16 0x1241f08189028e 0x7c40cc815302aa 0x1bea13dc84d0f7a) (w 0xf8c1df8405041e 0x141c24387050a2e 0xed4012878f018e 0x1fdc020829110c6)))) (q (q (q (w 0x1b9427d85a70d5a 0xd4c13d861d0d2e 0x6640cb8189028e 0x5540a9884d0f7a) (w 0x10cc01c81f107c2 0xcc415540258272 0x1afc2c380e7068a 0x8c42640c7909a)) (q (w 0x101417c40238102 0x146407f83bf0126 0xa2c0e4848b0796 0xa542fa83df0862) (w 0x12ac01d87050922 0x141c28682330462 0xed429c87130a26 0x1acc2ce869f0af6))) (q (q (w 0x10401186050cfa 0xf840a98189028e 0x4e406383f30866 0x6640a8815503e2) (w 0x9fc42687bd032e 0x8e0248039004a 0x8c08380650745 0x6640cb8039004a)) (q (w 0x8e0f8884d0f7a 0x17d414583230b91 0x14e411985070e0a 0xfcc38983b50f56) (w 0x16b42c585c10b76 0x7c401185c70b6e 0x5440a983e10092 0x1ef40cc8189028e))))))))) (q (q (q (q (q (q (q (q (w 0xc8c2f64023909a 0x10c4235828b0346 0x1c1424887090bea 0x14e4283850d0a16) (w 0x6240a383b50f56 0x17ac1f985cb0baa 0x21343de81990bc6 0x94401185e70616)) (q (w 0x9612880230bb2 0xc1c2b5807f0605 0x12641da872f0073 0x11ac09f8553050e) (w 0x1061f9814704a2 0xed439782870071 0x154c38284990bea 0xe60a382510a96))) (q (q (w 0x108c28381351029 0xe940e683b10832 0x1261f98147048a 0x12440ad871d0861) (w 0x8140d1850d0b1a 0xe41d280490762 0x177c2e585d5028e 0xe602083f304a2)) (q (w 0x24e215828d0645 0x78420c846d0269 0x12441ef84310856 0x1eac283850d0e0a) (w 0x1634189872f0466 0x16ac0ac81570ad6 0x172c2ea81470072 0x17b41f982510bbe)))) (q (q (q (w 0x6642f185eb0312 0x8c42685e70f7a 0x94020802504a2 0x8c2f385eb0bc6) (w 0x9443de81890332 0x51c1d84023909a 0xe61d287d2804b 0x11dc020c2450fa5)) (q (w 0x11a41fd83f90646 0x142c250870908d6 0x18ec0a380250a12 0xe431f86290bde) (w 0x93c0118237091a 0x1024102882c804b 0x141c28587390e12 0x3dc04a8140818f))) (q (q (w 0x8c0128640812b 0x12ec0b04025849e 0x124257803f051e 0x8c430f84230646) (w 0x15bc12281cd0466 0x54c0aa85b10b22 0x17bc126814702a2 0x9432086290c66)) (q (w 0x18fc1f98237091a 0x18dc12780230c76 0x1e52024c24f0046 0xa1c01f40ff8626) (w 0x132c26181e5046a 0x12bc31e82ad0982 0x68c106844d0646 0x108c31c843108ca))))) (q (q (q (q (w 0x18d412687990832 0x18fc31486330bde 0x142c384850d0922 0x18ec02480ff075a) (w 0x123401286410072 0x51c011824f046e 0x11840208474807f 0xeb428484a1007e)) (q (w 0x94320803901fe 0x8c246863b0c7e 0x8e0a3824f046e 0xffa012c06b0135) (w 0x65c0b4403f8a4a 0x21427140418f7e 0xcc16740498116 0x4e61f985ea826b))) (q (q (w 0x4fe2088229084d 0x3c00a801909f5 0xa9c1f7400f8db6 0x6620c85ae802b) (w 0x4408380650971 0x1af422686c08283 0x586165840c828f 0x68e0dc87f90481)) (q (w 0x604323853b047d 0x73606d82248393 0x1edc1ec81950a29 0xe9438841f183f2) (w 0x1474239420d86f6 0x61a107c4190776 0x71425e41ef83de 0x12c4267824a8463)))) (q (q (q (w 0x16ac12a85b28467 0x15ac42e85ae846b 0x9160ab81591082 0x15c42c988430cb5) (w 0x5640ab824504aa 0x71c2118249046a 0x80c10041c79082 0x8fc05883310496)) (q (w 0x136c08d884909a2 0xe5c1d0864b0c9a 0xdbc1bc8375072a 0x1914011872f0766) (w 0xfa100c3130c9e 0x10f414d82ad08a6 0xc6c1ca83a70a82 0x1d7c1c9838f0cb2))) (q (q (w 0x1d8421582c303c6 0x79c32a84190816 0x8fc3ac81a90372 0x193c2f9811b0482) (w 0x8ca01fc3130ca2 0x1d8423881e30422 0x129a101c0230832 0x72c0f582070472)) (q (w 0x6e434981cf0482 0xe5c0f5c2030caa 0x17cc3cd803f0c9a 0x159439c83130c9e) (w 0x128428684910a0e 0x55c2c982010a12 0x71c11a81590ae2 0x1952103c7fd1082)))))) (q (q (q (q (q (w 0x6a40dc82c30816 0x193408d82410722 0x7ac1ca839708de 0xdbc06483570636) (w 0x124425082070c96 0x143428481750e72 0x164c18982010a0e 0x17442f9864f0ae2)) (q (w 0x5640e388410f36 0x7ae3fe823502ae 0x1792100c2c30711 0x128410182078346) (w 0xecc28685090922 0x177c2e581c70f36 0x7ac12a856b0626 0x21043fe823502b2))) (q (q (w 0xb6c02481da8407 0x201c0b58281031e 0x50c10a80a5017e 0x6b41c7826700a2) (w 0x90411f81b70372 0xe541cb85dd0236 0x55c0f582550406 0x1ff43cd823502b2)) (q (w 0x177412a864c80a3 0x2fe1d28050814b 0x50e32c844d0cb5 0x50c12a87450bd1) (w 0x90402d812a8287 0x9542ec41eb839e 0xb1c32a42038c92 0x194c0bc870d09b6)))) (q (q (q (w 0xfcc1fd814308aa 0x14412381c70cb6 0xa1c32785f30c8a 0xfc428484a108e2) (w 0xb0c06b870f055e 0x1434248879b0fda 0x1444283803b05f6 0x210418580bf0ffa)) (q (w 0x84612a857100da 0x7960d287cd03c9 0x856185870f085e 0x99c119c1b91009) (w 0x85420c80d70caa 0x17cc32782110122 0x71c3f4879b04aa 0x14342488051048e))) (q (q (w 0x210405f87fd0a22 0x1e6c20c820681af 0x81e06b88410ffa 0xfe418a82c709b5) (w 0x1d1419585e508aa 0x146409c81a30bd6 0x11c40d281790916 0x177c103870f085e)) (q (w 0x128406b85d50b96 0x144428685090922 0x21043fe879b0616 0x2fc0288247038e) (w 0x63c345805e81af 0x7640ed83c5035a 0x188c18880490396 0x112c0a1879b0ffa))))) (q (q (q (q (w 0x1632024c0d70406 0x126438483cf099a 0x12423885630abe 0x174405f88410bd6) (w 0x72c15187308093 0x50c1f983110ca6 0xc4c21583f10cb6 0x12412a86230ae2)) (q (w 0x80c3fe879b1082 0x112c286849101ae 0x2fc28484a108e2 0x10bc0f2842a8273) (w 0x195420582c30e02 0x1fc0ec81a90372 0x1ce424881390122 0x71c3f485070a1a))) (q (q (w 0x193c2f98051048e 0x1e6c420804904aa 0x24606b82030ffa 0xc4c2b8815b00f9) (w 0x95404883b10766 0x12605f88410092 0x1f62f282550ca9 0x6e425382d103d5)) (q (w 0x12420b841900fa 0x14409780d70406 0x126420879b0ffa 0x99c3cd88050ff9) (w 0x1ff420b81b9094e 0x1e6c420841900fa 0x99c13b878080a3 0x2fe402809184d6)))) (q (q (q (w 0x112206bc7fd0f36 0x73c0e54139815e 0x1ff431181d90116 0x45405241438f36) (w 0x1ff412080fb0236 0x35c03e80491082 0x144208ac1430406 0x21043ad85630932)) (q (w 0x80c06b807d0092 0x45411a83a50286 0xc4c222857081af 0xecc1618203060e) (w 0x1ce424c840b0a22 0x21043ad85590ac6 0x1f40d480510092 0x1e6c3fe80d70372))) (q (q (w 0x1ce430a840a822b 0x3242b641438ab2 0xfc161864b0722 0x1ce42b284910816) (w 0x141c28681e102ea 0x50c02183b50b5e 0x46c2b885930626 0x8d4052815902ae)) (q (w 0x4541ca83a5072e 0x1f40d480511082 0x1e6c3fe80d70372 0x149c3b0403f8ba2) (w 0x45608d838e8087 0xfc12a83cf1081 0xc1c22282028287 0x21043cd83b30a22))))))) (q (q (q (q (q (q (w 0x63c3d2856a831f 0x156439c840b0586 0x14402488410eb6 0x35c0dc807d0352) (w 0xfc12a879b0ffa 0x15ac42e872e831f 0xfc12a884102b2 0xe940c741a381de)) (q (w 0x8d20c7c1a3046a 0xe5c1d280a5022a 0x102c3ad82c3072a 0x141c28487390942) (w 0x1440248841031e 0x35c0dc807d0352 0x1662028c79b0ffa 0x50c11a8509074a))) (q (q (w 0x954028858d02ae 0x35c0dc807d007e 0x1ff43cd88410092 0x77c25884b2807f) (w 0xc4c215842f034a 0x91c124884b0046 0x142424884a10eb6 0x172c01f82190a1a)) (q (w 0x1261e784190bbe 0x1462ed836d0bd5 0x14c3cb407d81b6 0x1dc40ca830503de) (w 0x178416a8415078e 0x29601185d303f2 0x7bc3a8812b0f2d 0x138c1e08035005a)))) (q (q (q (w 0x8c2e980d30bc2 0x176c3b8836481af 0x17ac02d836d082a 0x8c2e983690f2e) (w 0x4fc0ca83c68287 0x1420c7c1f903de 0x68e1b4803506ca 0x138c0de8143031d)) (q (w 0x7e406985e10346 0xfc11080230ba6 0x89a0a1c58d0bca 0x12401f814300fa) (w 0x734028407d8b1a 0x1462c6803f00fa 0xa423e84a301a1 0xd541c2804b0202))) (q (q (w 0x4640ba8075026e 0x8f2014c3b10a0e 0x34c11f812b037a 0x8c2e9812f0706) (w 0x4a42ee803f0b1a 0x36427181bd0486 0x179401f80d3044a 0x8c2e9858d0092)) (q (w 0x1f616b87b08097 0xd8c3b882290261 0x34606d8367044e 0x1f42ee83250bb6) (w 0x6f42f485e10636 0x175410c802880fb 0x1faa014c03f0b96 0x2941a483650ee2))))) (q (q (q (q (w 0x36c06882270676 0x17841c180290bb6 0x24403e81bd03ee 0x1242f2804b03f2) (w 0xfc01185d30b1a 0x177409482408053 0x1242f281bd0052 0xa601185d30b1a)) (q (w 0xc2c1d6821b0bd5 0x36411380d70bb2 0x172c2ea802909c6 0x1242f2812f0bbe) (w 0x7e42f481f70b1a 0x8c2e9803f0096 0x1632014c5e700a2 0xa601485ab02ae))) (q (q (w 0x17743c382c30825 0x105c12080fb0236 0x12443b0842f0bca 0xecc283850d0232) (w 0x179c2e781df0626 0x15aa024c0230ba6 0xec2024c04902b2 0x1cac2f4404b8436)) (q (w 0x17ac1bd83b10436 0x8c2e9803f0b56 0xa42ef85cb0baa 0x174a024c0490bce) (w 0xfa028c023039e 0x7dc11f80a7044a 0x1f601185d3007e 0x2961bd855b0535)))) (q (q (q (w 0x7bc3d0819d0445 0xee41f785e281a3 0xcc3a2843b0e2e 0x88c11385e903ce) (w 0x138c06881930f6e 0x174c01f81bd036a 0x17ac2f385e10046 0x17a41dc855681a3)) (q (w 0x1064052840908e2 0x128438480d10bca 0x142428587390aca 0x21741d885eb0a0e) (w 0x3bc01185d3007e 0xfb2052c1a90bce 0x178c1f8819d0f3e 0x892068c71708ca))) (q (q (w 0x35e0fc87b70062 0xc40c981ef0449 0x12403e80a48257 0x175c2e940298052) (w 0x191c40340498046 0x174c0dc803f0092 0x75a024c0290046 0xfc0dc8049031a)) (q (w 0x12601480230ba6 0x138a03ec30b0bcd 0xcf4105405380a6 0x156423284670872) (w 0x1ce4384873d0a66 0x180c1f984090a52 0x10642ef85cb0baa 0x138a052c5e90bca)))))) (q (q (q (q (q (w 0x89c11180a9056e 0x4c61948478825f 0xb0c2ee81150b55 0x102c1ca8397074a) (w 0x174c2f684190052 0x16aa08ac5e70046 0x2920a1c159074a 0xdc43f0418f8e8a)) (q (w 0xdec18987148347 0x72e01f85ec838f 0x73e008801709c5 0x16aa016c02d098d) (w 0x174c01483a5022e 0xac02941178046 0x14e08b85ec8057 0x45e22683f3041d))) (q (q (w 0x75e2f583f30bcd 0x796011823d0ba5 0x106414d83410415 0x152c2ac87170bda) (w 0x1d1c2a185650922 0x17542f286030876 0x17a42f585df0b96 0x8c2e981cb0e56)) (q (w 0x75c2f381e503ce 0x1c5c1e7885c83cb 0x14f429b84990e12 0x7ae2f685e70bd6) (w 0x50c21681df0ad5 0x16e401484170b9e 0x90402881cf0822 0x17b40f580230ba6)))) (q (q (q (w 0x1cac1ed83c703ca 0x179c01185d30396 0xac221402983ae 0xae02881cb0a02) (w 0x178c0ce873b044d 0x138a0a1c1cb0052 0x904015814300a6 0x174c01485e300a2)) (q (w 0x217406841438046 0x14a068c1cb01b2 0xa42f182410056 0x89a015c0230ba6) (w 0xac271819d01a2 0xee421d85650a96 0x179c11e81e70286 0x1442f580290bc6))) (q (q (w 0x174c0e5872b0bd2 0x1cac2f487450046 0xa601185d30396 0x89401880a709c5) (w 0x174c02c823b0446 0xae01481cb0046 0x8fa018c0e10449 0xae01185d30056)) (q (w 0x2942f1819d01f1 0xf242f687450bd6 0x6a42f081ef0f2e 0x17a4014823b0bce) (w 0xac0fb84e303f2 0x14601185d30396 0x138c0288193025d 0x174c0e5802b03ee))))) (q (q (q (q (w 0x159414e40538046 0x3442d585dd0a96 0x89c1ca83a5072e 0x17b43a285eb0092) (w 0x64c0fc85e90bce 0x72c01581f709c6 0x14c0df80230ba6 0x126028817d0052)) (q (w 0x12402a805d0601 0x7ba028c3070052 0x14e1128227032a 0x1762052c15b01d5) (w 0x1d32068c07d00a2 0x2c0e585e100a6 0x17401185d30366 0x294014804900aa))) (q (q (w 0x29602480130016 0x6a408a80430bd9 0x6f42f281b70bce 0xa401185d30092) (w 0x173c052856b03be 0x174c0148049036e 0xd4c06885e70046 0x2960ca80148087)) (q (w 0x178c1f986031011 0x7bc06885d9014a 0x179c20083c90bc2 0xac0de85e503f2) (w 0x12400581b306a6 0x8c2e981cb0052 0x1ee430140438086 0xfcc20c83dd0e6e)))) (q (q (q (w 0x178c02885ed050e 0x1742f38763060a 0x1240de85e500aa 0x176c01480230ba6) (w 0xaa028c1cb0086 0x72c01185d303f2 0x178c0c785ec814b 0x179c0d481cb032a)) (q (w 0x8c2e98049037a 0x34605285e90052 0x6a41f986030e7d 0x1240de85e50bce) (w 0x1f401480230ba6 0x36605280510bb2 0xfc427987b1062d 0xfbc1f5828706be))) (q (q (w 0x34411380d90bc6 0x179c2f081ef0802 0x176c2f2805d0366 0x176403e81cb0086) (w 0x6f405283c900a2 0xa401185d30092 0x10ea014c5eb0056 0x4d4111402b892e)) (q (w 0x6541f7854d00a6 0x16402e875e8087 0x374071858e8093 0x166011862680a3) (w 0x1f601182530c85 0xdbc3f0849d075d 0x1bc35540a5819e 0x366161840a81a3)))))))) (q (q (q (q (q (q (q (w 0x53a08ac2cf06c5 0x892097c0e3005a 0x4ac113413581c6 0x7ec3f282248257) (w 0x63e12b80288287 0x13e02a804f03a1 0x9ac13482790c0d 0x2c405483628327)) (q (w 0x1fbc3308040832b 0x7240f887c68083 0x8c41c866503f2 0xe7426d41b383a6) (w 0x10c41898756837f 0x112c3c681468393 0x1c5c0a98854839f 0x1dcc0e441d18d7e))) (q (q (w 0x73c0e885510922 0x8cc3178839031e 0x199435f83f30cfe 0xee435c86bb0046) (w 0xc040d480d883a3 0xfa03fc07f03b2 0x3660e7885502a6 0xf6426a81b70f05)) (q (w 0x7e41a887b70e4e 0x117401f41d78f1a 0x8c33281d70c96 0x36423541d78d82) (w 0x8c33286bf08ce 0x1fc2bd40d98d82 0x1c3c18383130d3e 0x154439c84910856)))) (q (q (q (w 0xfcc0eb80d90a96 0x6cc35d84190c5e 0x100c1dd86bd0d82 0xf6c1dc86bf03a2) (w 0x6ce16b841480ff 0x20b20dfc3a1037d 0x10a0e8c44d08ae 0x66407c885902fa)) (q (w 0xfac42d80f88087 0x5960b283ac82fb 0x75e0df837708c9 0xac40da806500a5) (w 0x1adc1dc86b50822 0x20e4011866500fe 0x722029c62f031e 0x63c1dc80d90e16))) (q (q (w 0xdcc26d40d98c5e 0x1c242178469061e 0x11c42b0855f0922 0x105c06c83f9037e) (w 0x20e435f81cf00a6 0x19fc359867d0466 0x1ae401186650772 0x1dcc03f83bd0a2e)) (q (w 0x8cc317818f0d82 0x19fc01186650d72 0x1c240eb847081b3 0x72429a85370942) (w 0x145c36086b30cfa 0x105c0c7807f077a 0x18bc35f81cf00a6 0x199435c82331072))))) (q (q (q (q (w 0x7261dc867f0046 0xfe423181bf0f25 0x1b04359867d0392 0x105c03f83bd0a2e) (w 0x20e435f81cf00a6 0x8c33286b90466 0x1dcc06c83b90cfe 0x1ae4119862f031e)) (q (w 0x14e01186650cfe 0x5542ce88430af5 0x6fe01f80d982a6 0x10c31780d9031d) (w 0x1adc1dc86b5037e 0x1afc011866500fe 0x14e36080530832 0x71c0f181e103a1))) (q (q (w 0x54c0aa859d0af6 0x1acc325803f08ba 0x63a06cc6bf0c0a 0x364021862f0ee6) (w 0x1adc1dc86b500a6 0x1b04011866500fe 0xbc16740438d76 0x216c42c84430446)) (q (w 0x9bc0cc83ef01f2 0x14e08d85bc805f 0x182a03fc75306fd 0x216403b40d980e6) (w 0x46e03982fe80ef 0x520dfc52b0811 0x1ac20bec17d0c36 0x14e1cb83a500a6)))) (q (q (q (w 0x13520e4c02d076d 0x4843b641cf85a6 0x16f20ebc72700ca 0x51c30f81e582a2) (w 0x63c0a9871903ae 0x19fc119862f1072 0x75e35f80230cca 0x15ec2de87190425)) (q (w 0xfc0aa815102a6 0x11dc029823e83d7 0x6a420487390ab2 0x199402181f90e56) (w 0x1ae40f584190046 0x14e35d86bf03ae 0x79c08b81890445 0x51c017802b0d6e))) (q (q (w 0x19fc02986bd0792 0x1ae40f584190086 0xae35d86bf03ae 0x54c38c850f03c9) (w 0x1064015862f031e 0x1aec35f81d70d72 0x208422680c68057 0x1cbc0e38249048e)) (q (w 0x167438c81a90832 0x1aec35f857b0b7a 0x54c22e88050d72 0xfc119815502a2) (w 0x1814359864b1072 0xac01186650cfe 0x65c083402b8d82 0x12b41128223014e)))))) (q (q (q (q (q (w 0xac0118665047e 0x150c0d481be805f 0x1af40a3843b100a 0x106401781e703f2) (w 0x8cc35d86bf0d72 0x8c33280430cfe 0x41a017c02b0d82 0x4d411f84ad023a)) (q (w 0x63c01580230cca 0x1d5a029c02f0c5e 0x10ec2a284990e5e 0x79c0fc86bd028e) (w 0x215435d86bf00a6 0xbc317818f02a6 0x10c01186650056 0xbe1cb84748057))) (q (q (w 0xb3a021c06f0d3d 0x110c1118859056e 0x9841ad40538332 0x22c422410784ba) (w 0x45e18986f48117 0xa241b583090efd 0x15e41858582826b 0x95432e4147868e)) (q (w 0x1e9201fc03f0396 0x1a820dfc3a50436 0xec41da8397061a 0x72e0b48222838f) (w 0x75e288876f0e1d 0x79618587dd0a21 0x7ae2c483970af9 0x4220e5c16d0395)))) (q (q (q (w 0x284084c47f0952 0xe242bb838683df 0x1bbc1cb86c883e3 0x81e1e182d88407) (w 0x30606d80c10399 0x1ab2105c1530f35 0x19d2107c59b06f6 0xdec2b3421186f6)) (q (w 0xecc107830d0b0e 0xdec37d42138762 0x8442ca42158b52 0x8a61d285c68423) (w 0x8d62dd83a50d5d 0xed41d883970275 0x84c1cb82148277 0x16a41b786c0842b))) (q (q (w 0x8a611486fa8473 0x1bca09dc2150275 0xec41d9820f0616 0x1a84037857c842b) (w 0x1b2c10d86cc8487 0x1b3c2df86d10c12 0x208435242458d02 0x166c35685790d52)) (q (w 0x660ef80188497 0xe5c0f582030d96 0x1b4440e81c68407 0x4ee109813b03d6) (w 0x71e11383e706cd 0xec40f58203022d 0x1f641b24117876a 0x80e011867483d7))))) (q (q (q (q (w 0x7ae14f854f03d5 0x1ecc13e81cf0171 0x1f2c3ec8721057e 0x3e41ed829f0a9e) (w 0x3e61ed81ea8173 0x10543b882c1038d 0x6f4120812900b6 0x89c0ce84b902d2)) (q (w 0xfa202dc22503ee 0xae41c0412987aa 0x199a0e3c36306ce 0x29c03841cf904e) (w 0x35c11f823d044a 0x35e011867080e3 0x1f7a0f5c0230199 0x44c11f421383be))) (q (q (w 0x24434981ca8227 0x9360de81ca847b 0x93e13382d30395 0x199212bc4191085) (w 0x95a133c59506de 0x19bc338867503be 0x6fa12bc5950ae6 0x19a42fb86750422)) (q (w 0x72a137c0230cbe 0x1c3415883eb006a 0xfc41f9866d0786 0x95c4068213082e) (w 0x15cc33886750422 0x15740c980230cee 0x5442da4257831e 0x19cc338826f04ef)))) (q (q (q (w 0x95c01186770ae6 0x6743df4257831e 0x55412b426f8396 0x95e0c78153031e) (w 0x19d42da844d0419 0x8c2ca86770ce6 0x19427f817684f7 0x19606e80c309d6)) (q (w 0x15ea068c0d10b09 0x90c06884ff0086 0x180404f86a08087 0xa4435386ab0b36) (w 0x4dc1ac81070a06 0x1ac43d6869e813f 0x27c2bd85bd0d72 0x159408c81750086))) (q (q (w 0x142021c3b10a0e 0x8c25b405181aa 0x34600b8140813f 0x1c1a06ac35310ad) (w 0x58c11841078152 0x5de0b381d08283 0x9120e8c0230a09 0x6c06842318d86)) (q (w 0x5de1e8817681a3 0x8fa121c30d05f1 0x9160fc82250292 0x19213ec7690395) (w 0x38c028878506de 0x1d64127827c80a3 0x1da402e824080cb 0x95c12287590396))))))) (q (q (q (q (w 0x3760c780dd01c6 0x45a071c0910499 0xfbc0328287093e 0x7dc0618221002a) (w 0x6fc27d40158792 0x57c26c84df04e2 0x13ac27884f9003a 0x38c00a814f00aa)) (q (w 0x4bc11f824103ee 0x21540aa81510056 0x63c12b824502a6 0xd2c14087b4802b) (w 0x10a032c8330672 0x86440d80510f76 0x8dc0a680dd0186 0x7dc097824101c6))) (q (q (w 0x21540a88155047e 0x95c122801502a6 0x6842aa4043831e 0x38c021814f044e) (w 0x4bc11f824103ee 0x95c0c781d3002a 0x1bc400c86ea802b 0x1e2c19286f90b0a)) (q (w 0xac42a83b10462 0x91407d815302aa 0x95c00a81251036 0x8c200cc18f02a2) (w 0x141c20a81190402 0x8ec13783b1078e 0x64112809110aa 0x494090811d1036)))) (q (q (q (w 0x54400a80fb0292 0x63c12b824502a6 0x5a402a8240802b 0x89c11281f7005a) (w 0x1cd41a980d101ce 0x49441880d48033 0x7dc00c80e70296 0x660738227044a)) (q (w 0x1c9c00a8257031e 0x63c12b801501ce 0xb61f987de802b 0x10e333839b0b69) (w 0x19c4336802d0ae5 0xdb4332402d8046 0xb6011802d00a3 0x16d202ac1b9017d))) (q (q (w 0x197c2fb8573037e 0x19dc33986710cd2 0x9442f340918046 0x19b412885e2817f) (w 0x2fe05f867081a3 0x19d406ac2510bd5 0x39e397857281bb 0x45e13282790f51)) (q (w 0x15241c487d50cc5 0x199c2da804301fa 0x3f618987aa8087 0x15cc22683f306f6) (w 0x4be339866d0b2a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,12215115830),(4,14794586003383372562438),(7,98967590600824),(10,1499183),(12,1089989319874502815),(14,657604719695413264),(15,986403780672577695),(16,1094504467595583658),(17,59),(18,82209907568657337390530567),(20,1294366),(21,1753174),(22,8486466146490897080368),(23,1711436585662898236),(24,118209782366355),(28,783713754726244398),(29,3383631),(31,1491102),(32,873801144329429151),(33,57493532873271683930888475845706858527),(36,1094495120404078731),(37,20771641890461717246048053725839507485),(39,8707890122473270796427),(40,963872582959571002),(41,127006613627055),(42,15772115119),(43,8966104026349072146571),(44,12483674158),(45,73148683096849432532410518),(47,819754099772031134),(49,842260551895662682),(50,599233709255209296722970951818),(56,1094481374629781682),(58,409875950105501722),(59,873798944769228945),(60,968388282986668167),(62,12483739695),(63,129207784300683),(65,1058448728716075162),(68,127006881423459),(69,127007485976711),(71,133605831155925),(72,8929061886977685528664),(73,33615931619901783123973475719641144025665392410658),(74,386607293668238145668766643469147292467217),(75,2892111),(76,129205167055002),(79,219905949810718),(81,936862535235526815),(82,34760011924705551545983001),(92,73148535500378846061199511),(93,31435871735624143372337174),(94,788217356300238987),(95,12483543152),(96,65289927314005407328051336),(99,264157013802066686670622294039328351100254361189892121),(102,837768498281513018),(104,126456320737382),(105,102816619372691),(106,10604183611),(107,1523824),(108,102816082436235),(110,12483543160),(113,8670811988390598295686),(115,12987345576594636472378),(118,963870386017198219),(124,1040455773166624918),(126,4464634545523873480721),(127,783713753920839726),(131,12550594707),(132,1338782645162543749576811622776838),(133,70730204160228680669446282),(134,136128068501602596246709990553058151620614),(136,71032730812578761746538634),(137,6899884010621700358202),(138,65289927305004256930644102),(139,968389382028943543),(140,3383643),(141,96218878451851),(147,133603213394067),(148,127008962789574),(149,8412557571358731714695),(150,981886983818403975),(151,4908912632722434588387426675073082),(152,963152110539021030930667094022),(154,47834058006550),(155,414379550068850710),(156,1094498966211616915),(157,1585386929427513488),(158,85837127803408787347546131),(159,129207784276138),(160,247606446115881703097323814922),(161,134156727541907),(163,13825605713),(175,80273610948643),(176,13355924648408021327914),(178,940940819941246109653683372112),(180,873790146729820294),(181,873792345753075846),(182,873796743799586950),(183,124804368777350),(185,37783101309053563637825553),(186,3383639),(187,37783396502000237560561704),(188,14905419600110310195234),(189,873793445264703622),(190,8523413693231168610470),(195,1026919683100868776),(197,12470512451469747757074),(201,1990851),(202,118761685672083),(207,8523413684433464967302),(209,103367622207080622914215958),(213,163425616307353245215308726278),(217,1058470171944239243),(223,20771641890461717246030027230554595345),(224,1053944578930204810),(227,968390482211307670),(228,12282355847),(229,873798942822842502),(230,118209782366361),(231,981886983817895994),(232,70729761222172288117506182),(235,508966138500841551),(238,56524034363536096271450254),(242,508963938672173104),(244,12322816898391328563207),(245,102266662387880),(246,11289920815357093109778),(247,1683603422718953213516427619811334),(248,57491443542417847953778846112267059206),(255,837769598330101906),(257,1523832),(258,13872496541112807530521),(259,73450951463264433928257740),(261,12215238809),(262,4612231017757732479001),(263,113259898937422),(264,102264782659642),(265,508963938403475473),(266,193527872159836),(269,480499473734255572127530993747382554083357),(276,10469965917),(280,106696632786993186939289688),(281,129205636915375),(282,113260167405646),(284,117657945735257),(286,8670811988389658771590),(289,1504245711217238030),(293,8486430099002180091960),(300,7969961822627082592394),(307,963872585039945786),(310,827042477460455760500823244872),(312,80273610948732),(313,8080642281020750913695),(315,102265252167708),(317,1089973374875271224),(322,68916852324294334302339214),(330,12322888955985366491143),(332,12027736546106405347334),(340,1035941177416278150),(346,111612175433867),(347,11745288327),(349,193522435817501),(365,1053955576194228362),(368,8966135548799832473746),(370,2892123),(372,128452353245149422426865676),(374,120410617782426),(379,12322906976431257542726),(398,2028466291749516060052333485178886),(399,70730204160225930347012234),(401,2535600817311215543840439949131810),(407,1094498968963555482),(417,837749804301860922),(418,8486470663288824971398),(422,133605831123122),(423,36574175471424533738758161),(446,3394597274163891191830),(454,115459191160925),(468,1040450275608092807),(469,121510196510876),(483,16242229475),(484,16242262243),(511,13282196222757367775272),(547,1035941172315086919),(557,13724918087124272185396),(559,7158124910807975280774),(572,14351864145614343323654),(574,14499438098204019736582),(576,98967590600828),(577,14315123789751604543522),(578,113812541137055),(579,14942159955973048975366),(580,15089733908562725388294),(581,15089887040847405711394),(583,4464634533977390506009),(584,3481969),(585,8043748777478558138458),(586,396360202615660558),(588,3514721),(589,3547409),(590,2892119),(592,3416445),(594,3547417),(597,3547421),(602,842269348257251467),(607,837769598330044584),(612,3547447),(614,1693419988129865753),(617,126034796753829742013726740),(619,3285319),(620,80273610948675),(622,2028448957264014187361744988487686),(623,80273610948709),(624,1040455773166624934),(626,15052993570294320398402),(627,1035908187906162790),(629,1089951383434608754),(630,1540278906819895321),(631,2028466290842674116885172300431366),(632,80273610948720),(636,702641815480746012),(637,80273610948728),(638,932341340804694166),(647,563009332955283485),(648,193521630543951),(650,15705358563),(653,3247018814125625499673),(655,1670892643272114214),(664,108207863961089854363459622),(668,508966138500808783),(671,3122240455364105195389349438561857214248787978),(678,15503745190),(685,25569230936),(690,3383667),(699,2332724719933924086383570313297926),(727,508966137426739217),(732,873794546387083410),(742,990912328102273183),(760,783706608773414958),(764,927821796849270862),(766,2535581007851665260734022372622370),(767,13577366650333239771215),(771,133605831114962),(773,102816082411659),(774,783692861589012508),(776,104580053358429769665429575),(780,968370137823658119),(785,113812004266123),(833,117659421843502),(835,972895730300870791),(874,986404327542382734),(879,14295900304),(898,3383655),(900,3449209),(902,1094503917638443206),(905,4464621029225822355481),(906,544999332492476472),(907,13872496542763753201752),(913,129205167054990),(914,1058448728514674830),(918,133603213435027),(919,193521630511121),(921,8965991420966902775942),(924,3383659),(928,963870386486960267),(929,87421510336535),(932,391857152744415257),(933,37783212016548400826384464),(935,1711436585663037469),(938,1589837195895308344),(941,14020088508102268911676),(942,932336942758183047),(944,13577366650333239574576),(946,118211594215559),(947,936862535503962271),(949,932356186829086879),(951,3023201),(954,12618036865563303231567),(955,1099011915513651410),(956,120409074057375),(957,4169378540207890579470),(958,13356005721448725102666),(959,396364601333694486),(963,1558314196654440474),(964,414381199403401290),(965,414381199403401242),(967,396360752975921222),(968,193522167414809),(973,12215238814),(974,391857152744218649),(977,8966176092744169717970),(978,193521630543889),(979,1053910488633172043),(981,544999333566283856),(982,3948013102772590354446),(983,414374601393692689),(993,12765628834750780792858),(994,120409073991839),(997,1044962122311327951),(999,1058470171206344843),(1000,95667242778652),(1003,1089990971155439762),(1004,1040456873416532166),(1005,84628054112583101765001223),(1008,12618090910408166268950),(1009,508963938403745840),(1011,102816082509963),(1014,1504264403250921486),(1015,102816082550923),(1016,409871551522119706),(1017,837769596048064646),(1018,119859251167322),(1022,12483739806),(1024,12483739801),(1025,102815747006603),(1026,106665178685610),(1029,56523739179598271273353350),(1032,1094503917571063974),(1033,1094503917638443174),(1035,37783396492987539472703513),(1036,119858982666330),(1037,14631010397),(1040,4464621029224211488785),(1041,8486285983814104055854),(1042,837769597994287247),(1045,25577393810342749760629556947743772732714110763015),(1047,73450730012249808406995078),(1049,8634062630277010899082),(1050,819750799492071558),(1051,12215238768),(1053,100067236249616),(1054,2028466291749516073564784185065478),(1056,12215107696),(1058,127005338222727),(1059,127008761045127),(1063,10201276503),(1066,14362542169),(1068,11745411211),(1071,532372856252041408883350126726),(1072,52896666536813259746492494),(1074,7158178969947227742342)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1864910,get4 s1864910 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1864910 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x138407c81a70171 0x5432040b98f96 0x17e41f9853881f3 0x53627884e709f6) (w 0xb6011802d0ce9 0x19d2073c0e70ce1 0x147c21f405180a2 0x89c0f3831b0312)) (q (w 0xfcc06d81cd06c6 0x19b433785950776 0xb943e1418f8ce6 0x41608283990a22) (w 0x12642b782bb0fa1 0x11943d585530626 0x18ec31e83f3089a 0x54341863f0c6e))) (q (q (w 0xe9430641a181f2 0x1e42100c74b0f56 0x16441d2837b0436 0x9160ac815b0b62) (w 0x106410083130ade 0x18f431c83f3089a 0x17bc31486370c76 0x3e400a863f0c66)) (q (w 0x38c0da812a849b 0x164420880db01a6 0x1eac100837b082e 0xc2071c63b0c6a) (w 0x1e42f8812b83ee 0xc4c316856f0f9e 0x113407183070616 0x18dc31d863d07e6)))) (q (q (q (w 0x68412680150c7e 0xeca03cc0f9078e 0xe407f85b10436 0x18a42f7863302a2) (w 0xa1c3ce40398c76 0xfc40ab83e90b22 0xc4c0df87ab0b62 0x113431485ef0c66)) (q (w 0x12e1d2804a81c7 0x68c0f3819d0225 0x5d42b2843b07da 0x141c1dc83f1050e) (w 0x38c06487ab0f3a 0x15bc2c883130e5e 0x12c2d8815902ae 0x18f422680390b9e))) (q (q (w 0x18cc2f786290c76 0xac00a86830c7e 0xe603c823701f2 0x16443a781570b61) (w 0x125427a837b0942 0xfc41f4828705f6 0x1064316820100da 0x11341e486390172)) (q (w 0x18ec189863f0c7a 0x38411e815c80db 0x1b402d80db01d2 0x6412285cf0ade) (w 0x17bc314863b0c7a 0xe400a863f0c66 0x1c200cc0f900f2 0x6401cc1f90326))))) (q (q (q (q (w 0x6400a80588033 0x13c420c814c802b 0x6c242869d0d1e 0x54c02087ef10aa) (w 0x20140db81ca8033 0x12c27840418392 0x1a6434a84f906da 0x5c12d85fb0d0a)) (q (w 0xac0ae80d30082 0x16e0e480550032 0x3ac00d80a710c9 0x13c402584f88037) (w 0x57c26c84df09f6 0x6c11281f709d6 0x16c0ad80d910aa 0x16e02a81c90032))) (q (q (w 0x7422683f301f9 0x1a6434a84f109ce 0x8940fb8041002e 0x5640ab88550036) (w 0x72402a801900b6 0x34c00d8224803b 0x7434e804103ee 0x540e480550032)) (q (w 0x9d413481168033 0x6c09580408037 0x6600a80390032 0x760cc854d00a5) (w 0x24200cc0150032 0x19c4028812f02ae 0xe601186750cee 0x6540c7807f02d1)))) (q (q (q (w 0x36c3d5822706d2 0xfcc189844d01de 0x19b42b98673025e 0x72433a86770ce2) (w 0x54011801b078e 0x16d200dc0190072 0x197c2fb86730096 0x84401186770cd2)) (q (w 0x56c10180d70046 0x6400d804182b2 0x19dc09786708037 0xe40e680230cea) (w 0x64020801b0032 0x10ac20b804e8037 0x14340d7849103b2 0x39c06683f30626))) (q (q (w 0x19ac338866d0ae6 0x80c1b680230073 0xaf406040418056 0x55c04282a9065a) (w 0x8440ec836506c6 0x33401c81af06d2 0x21640c680410442 0x64c0e481fb02da)) (q (w 0x5400c801b03e6 0x21415a83008073 0xe2020c307028e 0x20406a40398046) (w 0x19d400781af03b2 0x5b442c818d0072 0x72400c81fb03e6 0x3e00d8193002a)))))) (q (q (q (q (q (w 0x2ec3d584910125 0x78c1f983130a1a 0x17dc336857301ce 0xb433b86710cbe) (w 0x30c00c836d0046 0x3c1118189044a 0xb600c82030056 0x141c22587050a61)) (q (w 0x8441f9872f0f56 0x8c338866d0ae6 0xc40e580410406 0x88c0c4802d039a) (w 0x540e48019001e 0x7aa007c01b0326 0x7ec0f9816d0236 0x37438b80be805b))) (q (q (w 0xec4285870901a2 0x2ac053844b071a 0x56c42a80eb0286 0x1dc0c6802d044a) (w 0x64c007815902aa 0x5400c81c90036 0x19dc021866e8073 0x141c08c80230052)) (q (w 0x11241af8305042a 0x12402e85151036 0x72c03981d90376 0xb411280390062) (w 0x5540ad8077031a 0x6c0c9800f02b2 0x3e00c80150392 0x1240ec85b900ad)))) (q (q (q (w 0x3c00e80148033 0x560b5813e801f 0x6e1cb855b005d 0x13ea00ec1bb0365) (w 0x4e2016c11d0242 0x9941b0402f815a 0x4a43ec403184d2 0x6000882a8073)) (q (w 0x560b7817b0029 0x222020c0b501e5 0xbdc20385ff050e 0x158401d87390922) (w 0x1d6c20c830b0ab2 0x2a422440438596 0x61a024c36305c2 0x7ba025c1f5035a))) (q (q (w 0xe143e1804500d6 0x141c01d811905f2 0x116165830d0766 0x12e120804b047d) (w 0x14cc2ac81650bfd 0x106429687390932 0xc2c374404f8616 0xa940cd83ee80a3)) (q (w 0xbec165805080a7 0x1f402c405185fa 0x166087861880af 0x1eba02dc1b702d5) (w 0x42c182406d8596 0xecc04b824280e3 0x66c4054073861a 0x58c0b3840c80ef))))) (q (q (q (q (w 0x1f61cb83b080f3 0xaea042c22f0e29 0x12743f040898eaa 0x120a048c36f076a) (w 0x1a32049c2470492 0x25e12f8263080e 0x200a053c2550051 0xc2c38940a9837a)) (q (w 0x2b63f686ae8157 0x2e61c783ab0725 0xeca05dc1b90821 0x124c27e40bf8ede) (w 0xa840ec8063036e 0x1d2401540c1811a 0x199c0a9859f0182 0xc1c3b582870046))) (q (q (w 0xd40ed40c18ece 0x48c08f83430193 0x1dac0118393003e 0x99c28d40d1811a) (w 0xa8401581530b2a 0x19ac14281230686 0x2e2069c2870046 0x34c2e6812505e6)) (q (w 0x1dac24280d10daa 0x2340a88767060e 0xdbc067835881a3 0xac36f81c681a7) (w 0xc6c2ca817501a6 0xecc2838119070e 0x3ec0a48023060e 0x3440e781550182)))) (q (q (q (w 0xa1c0a9876702a2 0x9ea060c0230ed6 0x19cc1dd83e3043a 0x1c1402480230cde) (w 0xac14f85150cda 0xecc283817501a6 0xc1c0a880d1039e 0xa1c0a985950ece)) (q (w 0x8c014876b0432 0xd741af845f0376 0xa840ec84fd01be 0x5d4069802b0182) (w 0x73c2ca83b30a0e 0x1214011815102a6 0xc1c3b58287011a 0x12601480d10ece))) (q (q (w 0x37c015884f0efd 0x30c019860b08be 0x54c143808d090a 0x32422f40338052) (w 0xcc0a784b5023a 0xc1c3b5808d090a 0xce02480290ece 0x76c31182b710c1)) (q (w 0x1c2024c107011a 0x47422f80c90466 0x1240a784b5024a 0x4b2024c08d090a) (w 0xd0c3ae807182a2 0x30601182d105aa 0x3ec08f87f10ccd 0x112433940c98046))))))) (q (q (q (q (q (q (w 0x141c39c840d0776 0x16d433b83a50766 0x7fc0a883070716 0x19b428a80a3063e) (w 0x1d7404580350302 0x3041a1866f0382 0x76c16182190046 0x2340ec805d0352)) (q (w 0x22e189867080bb 0xdc26284d70531 0x3d421b820903da 0x8bc266821f1042) (w 0xc6415686750046 0x1c2417584ed0ce2 0x28c25284c902ea 0xa1c28985070a16))) (q (q (w 0xac133877f076a 0x32427e80c301be 0x15cc2da85950116 0x2740aa815102a6) (w 0x1240ed818900ba 0x8c04680330586 0x2fc3b040338052 0x1c92024c6af046a)) (q (w 0x2640a5814900ee 0x1de011866300bb 0x78440281a9018d 0x12420c81bf08ae) (w 0x198c33d86a30d5e 0x16ec30086790046 0x1c543548821076a 0x83c356859b045e)))) (q (q (q (w 0x8bc12580770d4e 0x15e40a881470d5a 0xcc0a9859b02aa 0xb442e640338052) (w 0x1261ca83991032 0x1c3440980350be1 0x208c31e83f10e5a 0x8bc1bd821b0112)) (q (w 0x1e94320863f0152 0x18a42f7863b0092 0x15bc10585910c66 0x189c0a885b102aa) (w 0x12612982190046 0x5dc0a0804d0ef9 0x5cc1fd8249018e 0x94c0118419069e))) (q (q (w 0x115c226837b0112 0x141c39c822f041a 0x17bc41b83a50f22 0x15bc10585910c66) (w 0x8640a885b102aa 0x94c32080490c72 0x94c31682530c7e 0x3c00180290066)) (q (w 0x51401f40298052 0x7a4014c00f0052 0xc601882588067 0xa2024c7ad0051) (w 0x1cc014404d892a 0x5e00b801880ef 0x5a000c0050001 0x1c00040058026))))) (q (q (q (q (w 0x1e1cb80428003 0xe2009c06d0089 0x167a00bc3a9054a 0xecc1b78239072e) (w 0xfa00cc353076a 0x7f42244039801e 0x1e9c3684043866a 0x11635786f5015a)) (q (w 0x2aa036c02708f1 0x22e3678089845e 0xd5c32980cf0b41 0xb2c17c40998eea) (w 0x28e006882e813b 0x4040e181d50355 0x102c3b080270206 0x1ce424882f70f86))) (q (q (w 0x141c286803b0232 0x160c0a384190a22 0xb2c1d282f50aea 0x2ac01d809c8157) (w 0x51c28881050a0e 0x2ae1d282f50b06 0x9e41a6808f0229 0x1ccc041408f865a)) (q (w 0x13dc0c5826c8107 0xe14050848909d2 0xcbc30340ad8f0e 0x76a017c02f066e) (w 0x7740a740bf810e 0x5ba060c087032e 0x11640bc40bf817e 0x30e1fa83f709ca)))) (q (q (q (w 0x134a063c1b10199 0x13bc1ba80b708a2 0xa2c0f885770202 0xa064c30d052a) (w 0x3c01c800384a6 0x18ec044863e819b 0x82c2c8800f0c4a 0x3460078029019a)) (q (w 0x10cc07283c9033d 0x1ac14380ad029e 0xbdc07d810300ce 0x18e416587c3013a) (w 0x18a428381190076 0xc341d985b10bde 0x206c01481551076 0x18dc01c838302a2))) (q (q (w 0x334007802b01a2 0x10c00b8834815b 0xdec10d863d0786 0x2b431d863f0152) (w 0xecc01580d10c6e 0xa40aa883b061a 0x18cc02b83831036 0x82c2c885ef0c52)) (q (w 0x3c0a880cd0b62 0x81c31c40178072 0x1841748417083a 0x1fc4081831d05be) (w 0xa2431e8637107a 0x34c27680a50522 0x16442d880170066 0x33431286330bde)))))) (q (q (q (q (q (w 0x141c286803b02ea 0x206c41d830d0766 0xe0c105815102aa 0x3c01482f50072) (w 0x2ec0638020802f 0x11c440884170322 0x34c2258217050e 0x5d425087770892)) (q (w 0x4dc28385090636 0x8c1b780cf0762 0x54c2ca40218786 0x442021c0230067) (w 0xf0c01482f500fe 0x190c010804280c3 0xe4011838300c2 0x861cb8017001e))) (q (q (w 0x10e1b780cf026d 0x190c33983250066 0xe5c00780390046 0x5c01c802100ba) (w 0x1dc03387228043 0x4d43bf8293107a 0xc341b780cf0086 0x5540a9857f0b42)) (q (w 0x84329866d0da6 0x3c01c80290046 0x5a010c397002e 0x123c2ca405d80aa) (w 0x186007864302a6 0x19d4338844d0616 0x8c33980390052 0xcd43d14077872e)))) (q (q (q (w 0x14c03f808f0fe6 0x19ac33680770786 0x8c010802b00ba 0x17da010c017001e) (w 0x86011802100ba 0x14e0728071029d 0x14c0ec81bb0685 0x14e0078023104a)) (q (w 0xbd40a780af0689 0xe406f800d0052 0xbec064803280bb 0x141c284803b0232) (w 0xe5c01c80730766 0xc3401186690bee 0x28c33982770052 0x174033807b0ae6))) (q (q (w 0x8c1c1805301be 0x5c01482f50072 0xdf2019c02107b6 0x8c2ca8267019e) (w 0x5542b9830d02a6 0x8c32183970072 0x3c019802b0522 0x20a019c0290042)) (q (w 0x4441e3814b04d6 0xcc3918081010e 0xe41c1802107b6 0x8600b802905ea) (w 0x1064014839703ad 0x8c010866f0067 0x7140bb806080a7 0x19b43be840b000e))))) (q (q (q (q (w 0xfec1cb804f0616 0xb2c01c805307e6 0x19bc20c86750052 0x8c33880230042) (w 0x31405b84dc800f 0x26c07a80f700d2 0xf34000803d07fa 0x14e1bd86ec809f)) (q (w 0x4240d282470281 0x11dc01380470142 0x1e404b840b085e 0xbdc04e87c3070a) (w 0x46439c84910942 0x141c28685090076 0x5c0e981450046 0xe0c0a8881b0042))) (q (q (w 0xe417a8155028e 0x106401482cb079a 0x14c02ec511008f 0x54440d80210052) (w 0x14a030c3830072 0x18603080210066 0x168c1d980470065 0x54440d81530042)) (q (w 0xbd40aa81470706 0x1f6a023c0390052 0xa2034c4790196 0xe40a8881b00ba) (w 0x40c036405d8706 0x1e3c3bd87890142 0x4c2036c0290fe2 0xfe4028845b00d6)))) (q (q (q (w 0xf3419f84e5055e 0x4cc03440518a8e 0xb3402880750202 0x120c245806d058a) (w 0x11c41248247034a 0xbd40a3850f0b5e 0xf3402380610052 0x129434686130caa)) (q (w 0x1284283803b0a26 0x16042e187a50a12 0x206c010805d02aa 0xe0c01c800f02a2) (w 0x9601b802480a3 0x30c22b82b307fd 0x8ac05a801b01ee 0x122429184830126))) (q (q (w 0xf3423e8479090e 0xc8415985fc8037 0x3141c3824701e2 0x184080813d0166) (w 0x1a343098655008e 0x46428984ab094a 0x16042e187a50a0e 0x206c010805d02aa)) (q (w 0xe0c01c800f02a2 0x40c3f8403780a2 0x6a034c029059a 0x184c32a8061006e) (w 0x108421184a50d1a 0x126c0288429004a 0xe0c40d87a50a26 0x170c03480470b02)))))))) (q (q (q (q (q (q (w 0x51c010815100ba 0xe401482f502aa 0x8b4027401b801e 0x14421084290036) (w 0x1e94289849b094a 0x184c34685c30b02 0x206c010805d0caa 0x5540a3838302a2)) (q (w 0xe4007802905ea 0x25200dc04700c2 0x11e42418093016a 0x6000853f018a) (w 0x12ac000822f0dd9 0x108c21081e3094a 0x14e403481e50a26 0x1b5c2e185810f4a))) (q (q (w 0xcc32a86130d1a 0x51c02380610036 0x554010802905ea 0xe400781511036) (w 0x8ac02040018706 0x143c20f84830e86 0x40423c86d90126 0x1f0c033802701f6)) (q (w 0x1a437482f7013a 0x54440d80210052 0x129400083830072 0x141c08c803b0a26) (w 0x2ac2c0401b80fa 0xe40aa80210052 0x400d8656804b 0x3c0148025061a)))) (q (q (q (w 0xb2c30882f68037 0xda41b7802b00a6 0x141c08c803b0052 0xc3400d80338766) (w 0x54440d8029004a 0x6e01c80210706 0x58c0b381610c25 0x97417b868c806f)) (q (w 0x1ce401b801b0083 0xc341d985070076 0x206c0108029004a 0x6e1c1803902a2) (w 0x16dc2b480130b85 0x8b407a40138b5a 0x404004809f0e86 0x1f0c033802701f6))) (q (q (w 0x51401482f7013a 0xf40e986e902e2 0x8c0aa801300d2 0x46401d8513094a) (w 0xa418683b30a0e 0xe0c01c81511036 0xcc283803b0082 0x9400d830d0766)) (q (w 0x5c01480230026 0x54440d81550042 0x169400083830072 0x26000803902a6) (w 0x4e011823f0ce5 0x2c4120827300c9 0x18f402a87e71066 0x1b34007865904a6))))) (q (q (q (q (w 0x4c37c80390002 0x8c339802905ea 0x1b3400486f88003 0x3c32c80a7024a) (w 0x1bc401186730002 0x16a4004859e8003 0x18dc12986528027 0x6e2248000802f)) (q (w 0xb2010c6990465 0x3c32d4025810e 0x8a40214027814e 0x20cc18d83330d7e) (w 0x171c2d380490d9e 0x3c32d815102a6 0xa417a86ed00ce 0x9427d8587004e))) (q (q (w 0x9c043808100f6 0x1c33b40218042 0x2003c0230fea 0x110400040258786) (w 0xb619b8000804f 0x2019c72d0001 0x49c00040378e1a 0x1060c98000807b)) (q (w 0x2023c4330461 0x12c0004005800a 0x12e21980648093 0x1f5a027c8130001) (w 0xbc00040518866 0x1b1c04586ca8003 0x4641c3864d0b3e 0x302017c2150a0e)))) (q (q (q (w 0xa8418f405381ca 0x1443b2405d8016 0xd4092800d0d0e 0x1e2c01786a080a3) (w 0xc418d881b06d2 0x16e411d80510036 0x54c02980fb0016 0xd40cd851500b2)) (q (w 0x49402e8011001a 0x8cc04381db0c32 0x16c120400b8022 0x2432e400d807a) (w 0x10400640118c9a 0x188c42f400d8016 0x2c242808d09fa 0xbe13982408037))) (q (q (w 0x19c01088170089 0xc600482708043 0x53c3f380df0926 0x4ec283803b0042) (w 0xbc40d80110026 0x3c005801b028e 0x54c0aa815100aa 0x24377400d801a)) (q (w 0xc4031401b8d92 0x3408e800b0242 0x190400486308017 0x861298010801b) (w 0x9da017c7410969 0x11342ca822f041a 0xd0a018c0230cea 0x2e201ec11f0246)))))) (q (q (q (q (q (w 0x2c092802f05b6 0x18d436281510176 0x17c129800905ea 0xf5c14183d30052) (w 0x5fc240800f0ca2 0x61425f81850306 0x124007818302fe 0x16dc1d280428083)) (q (w 0x54433e869b0b2e 0x984053800b02a6 0x12412986288093 0x1912024c0230cbe) (w 0x19c2024c049001e 0x165433a866d0112 0x14601180290c86 0xb6a029c00f1081))) (q (q (w 0x7c176802f00aa 0x13b4365831b024a 0x1aec37a85a50012 0x195c41b800b02a6) (w 0xbd402980230ce2 0x84006401f8052 0x16441298592801b 0x94c32d40218416)) (q (w 0xe9440b863e80a7 0xc31285b10c82 0xbd40a381510042 0x3c3cd81550052) (w 0xc00580388007 0x16e007880080b3 0xc2c108844d0109 0x19dc02d85950cea)))) (q (q (q (w 0x8c02c86710c86 0x211202cc00f0052 0x8c08f803d104a 0xc433b403d80ae) (w 0x3c01186430072 0x1de2018c03902a6 0xbd4419804b0162 0xc401781250052)) (q (w 0x15402c8039001e 0x62001c0030062 0x33c1b78091008e 0xc00880131036) (w 0x5540a98151028e 0xbd402c80390056 0x102001c00f0052 0x69c018c19b03a2))) (q (q (w 0xa417a83e907de 0xc02a815102aa 0x162420d810c8073 0x188436e80450da2) (w 0x10617a85ff0a72 0xa417a81910061 0xc02a815102aa 0x33c1b7837c8063)) (q (w 0x11600880131036 0xbc41980270ef1 0xa1c0228027824a 0x5440a983eb07da) (w 0x55401482f5028e 0xc02a800b0056 0x5f2023c031001e 0x12e01482f507ca))))) (q (q (q (q (w 0x11c02580270071 0xa417a80550062 0x9e001800f0016 0x5d42488041003d) (w 0xa2414981370076 0xdbc06785070a1a 0x206c00d8019008a 0xfc401380110026)) (q (w 0x5440a98055008e 0x55401482f5028e 0x46007800b0056 0xc6c092802f1065) (w 0x241d280430d8e 0x111c32985c10b42 0x54c01482f50522 0x3c005802b02a2))) (q (q (w 0x127404c40098022 0xc6c42a8029076a 0x114092802f1066 0x51c0a881530012) (w 0xac0aa802905ea 0x154008800f0016 0x18fa004c00f007e 0x84c312400b80a6)) (q (w 0x2c1f9837b0112 0x20ec0108837002e 0x3c3cd81550052 0x1d8432e40118012) (w 0xfc414380370caa 0x1bc0ef87e3009a 0x20ec41b800304a6 0xed428684910022)))) (q (q (q (w 0x51c010800b06f6 0x1e6c0aa802905ea 0x52009c00f0012 0xdc02780a9006a) (w 0x9240bb84090c72 0xc8c3e284770352 0x343208033074a 0x8bc23583f107f2)) (q (w 0x16c431585ef099a 0x1c2410280130c4a 0x142428587390942 0x2c1bd83b50a0e) (w 0x5440a3801107b6 0x1e6c41b802102aa 0x3c01482f50012 0xd0a004c0490006))) (q (q (w 0x9400e8001108e 0x2400180570046 0xb41a14001801e 0xa417a80231066) (w 0x1ff4000803d0006 0x3b2005c00f0012 0x1600780bd000a 0xb40cd80bf108d)) (q (w 0x54c00288330016 0xa417a8001007a 0x243fe800300ae 0x54c0284001801e) (w 0x243fe80070002 0x1e 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h31 h48 h55 h59 h61 h80 h95 h96 h123 h125 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u94 := (R u128 (R u96 (R u80 Z1648 80) 96) 128)
  have u92 := (R u128 (R u96 (R u80 Z1651 80) 96) 128)
  have u88 := (R u128 (R u96 (R u80 Z1652 80) 96) 128)
  have u34 := Z1712
  have u98 := Z1713
  have u112 := (R u48 Z2435 48)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1864910 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1285,(R (R Z2699 u120 120) u124 124),Z3993⟩,⟨Z340,(R u98 Z1739 98),Z3322,Z4083⟩,⟨Z625,(R (R Z2008 u111 111) u119 119),Z3721,Z625⟩,⟨(R u82 Z910 82),(R (R Z2275 u112 112) u124 124),Z3913,(R u82 Z910 82)⟩⟩,⟨⟨(R u1 Z89 1),Z1381,Z2767,(R Z4015 u126 126)⟩,⟨(R u1 Z424 1),Z1790,Z3417,Z4104⟩,⟨Z658,Z2071,Z3791,Z658⟩,⟨Z966,(R u48 Z2343 48),Z3934,Z966⟩⟩,⟨⟨Z194,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2958,(R Z4033 u126 126)⟩,⟨(R Z510 u66 66),(R u98 Z1839 98),Z3546,(R Z4123 u126 126)⟩,⟨(R Z697 u16 16),(R u34 Z2128 34),Z3837,(R Z697 u16 16)⟩,⟨Z1074,Z2513,Z3955,Z1074⟩⟩,⟨⟨Z262,(R u34 (R u1 Z1668 1) 34),Z3086,Z4052⟩,⟨Z554,(R u34 Z1912 34),Z3637,(R Z4154 u120 120)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2217 u111 111) u123 123),Z3877,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1198,(R (R Z2619 u55 55) u59 59),Z3974,Z1198⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z1297 18),(R (R Z2722 u55 55) u61 61),Z3997⟩,⟨Z344,Z1751,Z3327,Z4091⟩,⟨Z639,(R u48 Z2016 48),Z3759,Z639⟩,⟨Z917,(R (R Z2300 u47 47) u61 61),(R Z3917 u126 126),Z917⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1393 u95 95) u123 123),Z2872,Z4020⟩,⟨(R u65 Z446 65),Z1795,Z3445,(R Z4110 u120 120)⟩,⟨Z664,Z2083,Z3805,Z664⟩,⟨Z1023,Z2364,(R Z3939 u126 126),Z1023⟩⟩,⟨⟨(R u1 Z207 1),Z1520,(R (R Z2964 u123 123) u125 125),Z4038⟩,⟨Z519,Z1856,Z3579,Z4128⟩,⟨(R u80 Z751 80),(R u98 Z2145 98),Z3854,(R u80 Z751 80)⟩,⟨(R u18 Z1089 18),Z2539,(R Z3960 u126 126),(R u18 Z1089 18)⟩⟩,⟨⟨Z304,(R u98 (R u65 Z1694 65) 98),(R (R Z3094 u59 59) u64 64),Z4057⟩,⟨Z558,Z1929,Z3651,(R Z4158 u120 120)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2223,Z3896,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1256,(R (R Z2641 u119 119) u123 123),Z3978,Z1256⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u18 Z1306 18),(R (R Z2748 u119 119) u125 125),Z4006⟩,⟨Z353,Z1763,Z3335,(R Z4095 u120 120)⟩,⟨Z648,(R u48 Z2029 48),Z3763,Z648⟩,⟨Z950,(R Z2327 u125 125),Z3922,Z950⟩⟩,⟨⟨(R u65 Z128 65),Z1410,(R (R Z2884 u55 55) u64 64),Z4024⟩,⟨(R u65 Z452 65),(R u34 Z1810 34),Z3489,Z4114⟩,⟨Z676,Z2102,Z3823,Z676⟩,⟨Z1053,(R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64),Z3943,Z1053⟩⟩,⟨⟨(R u65 Z227 65),(R u63 (R u31 Z1569 31) 63),Z2971,Z4043⟩,⟨Z533,Z1892,Z3603,(R Z4132 u126 126)⟩,⟨(R u96 (R u80 Z806 80) 96),(R u98 Z2160 98),Z3862,(R u96 (R u80 Z806 80) 96)⟩,⟨(R (R Z1126 u88 88) u94 94),(R u34 (R u18 Z2561 18) 34),Z3964,(R (R Z1126 u88 88) u94 94)⟩⟩,⟨⟨Z328,(R u34 Z1724 34),(R (R Z3198 u61 61) u64 64),(R Z4061 u120 120)⟩,⟨(R Z587 u16 16),(R u98 Z1938 98),Z3675,(R Z4162 u120 120)⟩,⟨(R u18 Z885 18),Z2233,Z3901,(R u18 Z885 18)⟩,⟨Z1264,Z2647,Z3982,Z1264⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1341,Z2755,(R Z4010 u120 120)⟩,⟨(R Z377 u16 16),Z1769,Z3375,(R Z4100 u124 124)⟩,⟨Z653,(R (R Z2063 u112 112) u120 120),Z3774,Z653⟩,⟨Z961,(R u48 Z2333 48),Z3927,Z961⟩⟩,⟨⟨Z147,(R Z1472 u61 61),(R (R Z2933 u59 59) u61 61),Z4029⟩,⟨(R Z480 u2 2),(R u98 Z1827 98),Z3496,Z4119⟩,⟨(R Z692 u16 16),Z2114,Z3829,(R Z692 u16 16)⟩,⟨Z1064,Z2488,Z3948,Z1064⟩⟩,⟨⟨(R u65 Z237 65),(R (R u31 Z1574 31) u32 32),Z2984,Z4047⟩,⟨Z546,Z1900,Z3613,(R Z4145 u120 120)⟩,⟨(R u96 (R u80 Z817 80) 96),(R (R Z2195 u47 47) u59 59),Z3873,(R u96 (R u80 Z817 80) 96)⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),(R u98 (R u82 Z2587 82) 98),Z3969,(R (R (R Z1179 u88 88) u95 95) u119 119)⟩⟩,⟨⟨Z333,(R u98 Z1732 98),Z3317,Z4079⟩,⟨(R Z615 u92 92),(R (R Z1982 u47 47) u55 55),Z3708,(R Z4166 u126 126)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u48 Z2241 48),Z3906,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1274,Z2664,Z3986,Z1274⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1288,Z2700,Z3994⟩,⟨Z341,(R u98 Z1740 98),Z3323,Z4084⟩,⟨Z627,(R (R Z2009 u111 111) u119 119),Z3733,Z627⟩,⟨(R u82 Z912 82),Z2276,(R Z3914 u120 120),(R u82 Z912 82)⟩⟩,⟨⟨(R u1 Z90 1),(R (R (R Z1389 u92 92) u95 95) u123 123),Z2768,(R Z4016 u126 126)⟩,⟨(R u1 Z426 1),Z1791,Z3424,Z4106⟩,⟨Z659,Z2074,Z3794,Z659⟩,⟨(R u18 Z981 18),(R u48 Z2344 48),Z3935,(R u18 Z981 18)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z1499 u95 95) u125 125),(R (R Z2959 u123 123) u125 125),Z4034⟩,⟨Z512,Z1852,Z3553,Z4125⟩,⟨(R Z722 u94 94),(R u34 Z2135 34),Z3839,(R Z722 u94 94)⟩,⟨(R u18 Z1077 18),Z2525,Z3956,(R u18 Z1077 18)⟩⟩,⟨⟨(R Z272 u2 2),(R u34 (R u1 Z1669 1) 34),Z3091,Z4053⟩,⟨Z555,(R u34 Z1916 34),Z3639,Z4155⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2219 u111 111) u123 123),Z3878,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1201,(R (R Z2620 u55 55) u59 59),Z3975,Z1201⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u18 Z1299 18),(R (R Z2724 u55 55) u61 61),Z3998⟩,⟨Z345,Z1752,Z3328,Z4092⟩,⟨Z643,(R u48 Z2019 48),Z3760,Z643⟩,⟨Z938,Z2320,Z3918,Z938⟩⟩,⟨⟨(R u65 Z125 65),Z1397,(R (R Z2880 u55 55) u64 64),Z4021⟩,⟨(R u65 Z447 65),Z1796,Z3458,Z4111⟩,⟨Z666,Z2088,Z3806,Z666⟩,⟨Z1044,(R (R Z2381 u112 112) u126 126),Z3940,Z1044⟩⟩,⟨⟨(R u1 Z212 1),(R Z1521 u32 32),Z2965,Z4039⟩,⟨Z520,Z1866,Z3582,(R Z4129 u120 120)⟩,⟨(R u80 Z752 80),(R u98 Z2148 98),Z3858,(R u80 Z752 80)⟩,⟨(R u18 Z1093 18),(R u34 (R u18 Z2551 18) 34),Z3961,(R u18 Z1093 18)⟩⟩,⟨⟨Z307,(R u98 (R u65 Z1695 65) 98),(R (R Z3096 u59 59) u64 64),Z4058⟩,⟨Z560,(R u98 Z1932 98),Z3654,Z4159⟩,⟨(R u82 (R u65 Z862 65) 82),(R u48 Z2228 48),Z3897,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1259,(R (R Z2642 u119 119) u123 123),(R Z3979 u124 124),Z1259⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z1308 18),(R (R Z2750 u119 119) u125 125),Z4007⟩,⟨Z356,Z1764,Z3339,(R Z4096 u120 120)⟩,⟨Z650,(R u48 Z2031 48),Z3764,Z650⟩,⟨Z951,(R (R Z2328 u111 111) u125 125),Z3923,Z951⟩⟩,⟨⟨(R u65 Z129 65),Z1414,Z2912,Z4026⟩,⟨Z460,(R u34 Z1815 34),Z3491,Z4116⟩,⟨Z677,Z2103,Z3826,Z677⟩,⟨Z1057,(R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64),Z3944,Z1057⟩⟩,⟨⟨(R u65 Z231 65),(R u63 (R u31 Z1571 31) 63),Z2972,Z4044⟩,⟨Z541,Z1893,Z3608,Z4141⟩,⟨(R u96 (R u80 Z809 80) 96),Z2170,Z3863,(R u96 (R u80 Z809 80) 96)⟩,⟨Z1129,(R u98 (R u82 Z2577 82) 98),Z3965,Z1129⟩⟩,⟨⟨Z329,(R u34 (R Z1729 u2 2) 34),(R (R Z3199 u61 61) u64 64),Z4062⟩,⟨(R Z588 u16 16),(R u98 Z1942 98),Z3680,(R (R Z4163 u120 120) u124 124)⟩,⟨(R u18 Z894 18),(R u48 Z2235 48),Z3902,(R u18 Z894 18)⟩,⟨Z1265,Z2652,Z3983,Z1265⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u31 Z1342 31),Z2756,Z4012⟩,⟨(R Z378 u16 16),Z1770,Z3399,(R Z4101 u126 126)⟩,⟨Z654,Z2064,Z3784,Z654⟩,⟨Z962,Z2339,Z3928,Z962⟩⟩,⟨⟨Z148,Z1490,(R (R Z2934 u59 59) u61 61),(R Z4030 u120 120)⟩,⟨(R Z481 u2 2),(R u98 Z1828 98),Z3500,(R Z4120 u120 120)⟩,⟨(R Z693 u16 16),Z2115,Z3830,(R Z693 u16 16)⟩,⟨Z1065,Z2499,Z3949,Z1065⟩⟩,⟨⟨(R u65 Z238 65),Z1659,Z2989,(R Z4048 u124 124)⟩,⟨Z548,Z1901,Z3620,(R Z4150 u124 124)⟩,⟨(R u96 (R u80 Z820 80) 96),(R (R Z2196 u47 47) u59 59),Z3874,(R u96 (R u80 Z820 80) 96)⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),Z2594,Z3970,(R (R (R Z1180 u88 88) u95 95) u119 119)⟩⟩,⟨⟨Z334,(R u98 Z1735 98),Z3318,Z4080⟩,⟨Z618,(R (R Z1983 u47 47) u55 55),Z3710,(R (R Z4167 u124 124) u126 126)⟩,⟨(R u82 Z902 82),(R u48 Z2242 48),Z3907,(R u82 Z902 82)⟩,⟨Z1277,Z2665,Z3990,Z1277⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u18 Z1290 18),Z2706,Z3995⟩,⟨Z342,(R u98 (R Z1745 u66 66) 98),Z3324,Z4089⟩,⟨Z628,(R (R Z2010 u111 111) u119 119),Z3756,Z628⟩,⟨(R u82 Z914 82),(R (R Z2297 u47 47) u61 61),Z3915,(R u82 Z914 82)⟩⟩,⟨⟨(R u1 Z99 1),(R (R (R Z1390 u92 92) u95 95) u123 123),Z2778,Z4017⟩,⟨(R u65 Z440 65),Z1792,Z3439,Z4108⟩,⟨Z660,Z2076,Z3800,Z660⟩,⟨(R u18 Z983 18),(R u48 Z2345 48),(R Z3936 u120 120),(R u18 Z983 18)⟩⟩,⟨⟨(R u1 Z205 1),Z1510,(R (R Z2960 u123 123) u125 125),Z4036⟩,⟨Z515,Z1854,Z3559,Z4126⟩,⟨Z724,(R u34 Z2137 34),Z3840,Z724⟩,⟨(R u18 Z1081 18),Z2537,(R Z3957 u120 120),(R u18 Z1081 18)⟩⟩,⟨⟨(R Z296 u66 66),(R u98 (R u65 Z1689 65) 98),(R (R Z3092 u59 59) u64 64),Z4054⟩,⟨Z556,(R u34 Z1923 34),Z3641,(R Z4156 u124 124)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2221 u111 111) u123 123),Z3881,(R u18 (R u1 Z838 1) 18)⟩,⟨(R Z1203 u32 32),Z2623,Z3976,(R Z1203 u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u18 Z1303 18),(R (R Z2726 u55 55) u61 61),Z4003⟩,⟨Z346,Z1754,Z3331,Z4093⟩,⟨Z645,(R u48 Z2020 48),Z3761,Z645⟩,⟨Z948,(R (R Z2325 u111 111) u125 125),Z3919,Z948⟩⟩,⟨⟨(R u65 Z126 65),Z1402,(R (R Z2881 u55 55) u64 64),Z4022⟩,⟨(R u65 Z449 65),Z1799,Z3460,(R Z4112 u124 124)⟩,⟨Z669,Z2093,Z3808,Z669⟩,⟨Z1051,(R (R u48 (R Z2456 u47 47) 48) u64 64),Z3941,Z1051⟩⟩,⟨⟨(R u1 Z213 1),(R u63 (R u31 Z1566 31) 63),Z2966,Z4040⟩,⟨Z521,Z1867,Z3596,Z4130⟩,⟨(R u80 Z755 80),(R u98 Z2151 98),Z3860,(R u80 Z755 80)⟩,⟨(R u18 Z1094 18),(R u34 (R u18 Z2557 18) 34),Z3962,(R u18 Z1094 18)⟩⟩,⟨⟨Z309,(R u34 Z1720 34),Z3195,Z4059⟩,⟨Z562,(R u98 Z1936 98),Z3661,(R Z4160 u124 124)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u48 Z2229 48),Z3899,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1260,(R (R Z2645 u119 119) u123 123),(R Z3980 u126 126),Z1260⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1322 82),(R (R Z2752 u119 119) u125 125),Z4008⟩,⟨Z365,Z1765,Z3341,Z4098⟩,⟨Z651,(R (R Z2061 u112 112) u120 120),Z3765,Z651⟩,⟨Z952,Z2329,Z3924,Z952⟩⟩,⟨⟨(R u65 Z130 65),(R Z1415 u32 32),Z2920,Z4027⟩,⟨Z471,Z1824,Z3493,Z4117⟩,⟨Z688,Z2106,Z3827,Z688⟩,⟨Z1058,(R (R u48 (R (R Z2460 u16 16) u47 47) 48) u64 64),Z3945,Z1058⟩⟩,⟨⟨(R u65 Z232 65),(R u63 (R u31 Z1572 31) 63),Z2977,Z4045⟩,⟨Z544,Z1894,Z3609,Z4142⟩,⟨(R u96 (R u80 Z811 80) 96),(R (R Z2191 u47 47) u59 59),Z3866,(R u96 (R u80 Z811 80) 96)⟩,⟨Z1132,(R u98 (R u82 Z2583 82) 98),Z3967,Z1132⟩⟩,⟨⟨Z331,(R u98 Z1730 98),(R (R Z3200 u61 61) u64 64),(R Z4063 u124 124)⟩,⟨(R Z590 u16 16),Z1958,Z3682,(R (R Z4164 u120 120) u126 126)⟩,⟨(R u18 Z896 18),(R u48 Z2236 48),Z3904,(R u18 Z896 18)⟩,⟨Z1268,Z2653,Z3984,Z1268⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u31 Z1346 31),Z2761,(R Z4013 u124 124)⟩,⟨Z406,Z1780,Z3412,(R Z4102 u126 126)⟩,⟨Z656,Z2065,Z3786,Z656⟩,⟨Z963,(R u48 Z2341 48),Z3929,Z963⟩⟩,⟨⟨Z158,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R Z2935 u59 59) u61 61),Z4031⟩,⟨(R Z483 u2 2),(R u98 Z1829 98),Z3517,Z4121⟩,⟨(R Z694 u16 16),(R u34 Z2119 34),Z3831,(R Z694 u16 16)⟩,⟨Z1069,Z2511,Z3950,Z1069⟩⟩,⟨⟨(R u65 Z239 65),(R u34 (R u1 Z1663 1) 34),(R (R Z3017 u124 124) u126 126),(R Z4049 u126 126)⟩,⟨Z550,Z1903,Z3632,(R Z4151 u126 126)⟩,⟨(R (R u80 Z825 80) u112 112),Z2205,Z3875,(R (R u80 Z825 80) u112 112)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2615 u55 55) u59 59),Z3971,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z335,(R u98 Z1736 98),Z3319,Z4081⟩,⟨Z622,(R (R Z1984 u47 47) u55 55),Z3716,Z622⟩,⟨(R u82 Z906 82),Z2253,Z3908,(R u82 Z906 82)⟩,⟨Z1280,Z2666,Z3991,Z1280⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u18 Z1296 18),(R (R Z2721 u55 55) u61 61),Z3996⟩,⟨Z343,Z1746,Z3325,Z4090⟩,⟨Z634,Z2011,Z3758,Z634⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2299 u47 47) u61 61),(R Z3916 u124 124),(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R u1 Z101 1),(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R Z2805 u120 120) u126 126),Z4018⟩,⟨(R u65 Z443 65),Z1794,Z3441,Z4109⟩,⟨Z663,Z2077,Z3801,Z663⟩,⟨(R u82 Z1000 82),Z2362,(R Z3938 u124 124),(R u82 Z1000 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1519,(R (R Z2961 u123 123) u125 125),Z4037⟩,⟨Z516,Z1855,Z3560,Z4127⟩,⟨(R (R Z746 u16 16) u47 47),Z2140,Z3849,(R (R Z746 u16 16) u47 47)⟩,⟨(R u18 Z1087 18),Z2538,(R Z3959 u124 124),(R u18 Z1087 18)⟩⟩,⟨⟨Z300,(R u98 (R u65 Z1692 65) 98),(R (R Z3093 u59 59) u64 64),Z4055⟩,⟨Z557,(R u34 Z1924 34),Z3647,(R Z4157 u126 126)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2222 u111 111) u123 123),Z3895,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1235,Z2636,(R Z3977 u120 120),Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u18 Z1305 18),(R (R Z2747 u119 119) u125 125),Z4005⟩,⟨Z349,Z1756,Z3333,Z4094⟩,⟨Z647,(R u48 Z2025 48),Z3762,Z647⟩,⟨Z949,(R (R Z2326 u111 111) u125 125),Z3921,Z949⟩⟩,⟨⟨(R u65 Z127 65),Z1404,(R (R Z2883 u55 55) u64 64),Z4023⟩,⟨(R u65 Z450 65),(R u34 Z1802 34),Z3488,(R Z4113 u126 126)⟩,⟨Z671,Z2096,Z3817,Z671⟩,⟨Z1052,(R u48 (R (R Z2457 u16 16) u47 47) 48),Z3942,Z1052⟩⟩,⟨⟨(R u65 Z221 65),(R u63 (R u31 Z1568 31) 63),Z2968,Z4042⟩,⟨Z522,Z1875,Z3601,(R Z4131 u124 124)⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z2157 98),Z3861,(R (R Z776 u95 95) u111 111)⟩,⟨(R u18 Z1095 18),(R u34 (R u18 Z2560 18) 34),Z3963,(R u18 Z1095 18)⟩⟩,⟨⟨Z310,(R u34 Z1723 34),Z3197,Z4060⟩,⟨Z565,(R u98 Z1937 98),Z3670,(R Z4161 u126 126)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u48 Z2230 48),Z3900,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1262,(R (R Z2646 u119 119) u123 123),Z3981,Z1262⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u82 Z1323 82),Z2753,(R Z4009 u120 120)⟩,⟨Z366,Z1766,Z3372,(R Z4099 u124 124)⟩,⟨Z652,(R (R Z2062 u112 112) u120 120),Z3773,Z652⟩,⟨Z960,(R u48 Z2332 48),Z3926,Z960⟩⟩,⟨⟨Z146,Z1447,Z2922,Z4028⟩,⟨Z472,(R u98 Z1826 98),Z3495,Z4118⟩,⟨Z689,Z2109,Z3828,Z689⟩,⟨Z1063,(R (R u48 (R Z2461 u16 16) 48) u64 64),Z3947,Z1063⟩⟩,⟨⟨(R u65 Z233 65),(R u63 (R u31 Z1573 31) 63),Z2978,(R Z4046 u120 120)⟩,⟨Z545,Z1898,Z3610,Z4143⟩,⟨(R u96 (R u80 Z815 80) 96),(R (R Z2193 u47 47) u59 59),Z3868,(R u96 (R u80 Z815 80) 96)⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),(R u98 (R u82 Z2586 82) 98),Z3968,(R (R (R Z1177 u88 88) u95 95) u119 119)⟩⟩,⟨⟨Z332,(R u98 Z1731 98),(R (R Z3201 u61 61) u64 64),(R Z4064 u126 126)⟩,⟨(R Z591 u16 16),(R (R Z1979 u47 47) u55 55),Z3706,(R Z4165 u124 124)⟩,⟨(R u18 Z898 18),(R u48 Z2240 48),Z3905,(R u18 Z898 18)⟩,⟨Z1273,Z2654,Z3985,Z1273⟩⟩⟩,⟨⟨⟨Z88,(R Z1365 u59 59),Z2762,(R Z4014 u124 124)⟩,⟨(R u1 Z417 1),Z1789,Z3415,Z4103⟩,⟨Z657,Z2070,Z3789,Z657⟩,⟨Z964,(R u48 Z2342 48),Z3930,Z964⟩⟩,⟨⟨Z159,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R Z2938 u59 59) u61 61),(R Z4032 u124 124)⟩,⟨(R Z509 u66 66),(R u98 Z1837 98),Z3524,(R Z4122 u124 124)⟩,⟨(R Z695 u16 16),(R u34 Z2125 34),Z3833,(R Z695 u16 16)⟩,⟨Z1072,Z2512,Z3951,Z1072⟩⟩,⟨⟨Z249,(R u34 (R u1 Z1666 1) 34),Z3085,Z4051⟩,⟨Z551,Z1905,Z3633,(R Z4152 u126 126)⟩,⟨Z830,Z2211,Z3876,Z830⟩,⟨Z1192,(R (R Z2616 u55 55) u59 59),Z3973,Z1192⟩⟩,⟨⟨Z336,(R u98 Z1737 98),Z3321,Z4082⟩,⟨Z624,(R (R Z2005 u111 111) u119 119),Z3719,Z624⟩,⟨(R u82 Z909 82),Z2258,Z3912,(R u82 Z909 82)⟩,⟨Z1282,Z2671,Z3992,Z1282⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
