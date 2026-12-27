import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2332797 : Store4 := (node (node (node (node (node (lf 155655) (lf 118211393167559) (lf 13872528070709319761976) (lf 155655)) (node (lf 7674638256168252833928) (lf 113813011087502) (lf 3473723) (lf 7674638256168252833928)) (node (lf 12081004712) (lf 16980336797) (lf 3416479) (lf 12081004712)) (node (lf 133602810945683) (lf 62129722712141) (lf 133602810945683) (lf 133602810945683))) (node (node (lf 13355901063) (lf 7047094345) (lf 1056863) (lf 13355901063)) (node (lf 5838659603) (lf 63228026216531) (lf 3457359) (lf 5838659603)) (node (lf 12416524425) (lf 15705358563) (lf 113260167282716) (lf 12416524425)) (node (lf 170428060712982) (lf 1135037413930401964) (lf 170428060712982) (lf 170428060712982))) (node (node (lf 10403045515) (lf 129207314784459) (lf 3482023) (lf 10403045515)) (node (lf 6107144219) (lf 1744981) (lf 3260771) (lf 6107144219)) (node (lf 15906218155) (lf 66528037642343) (lf 128657222615126) (lf 15906218155)) (node (lf 172627352502314) (lf 1990771) (lf 172627352502314) (lf 172627352502314))) (node (node (lf 5301723143) (lf 14027432077) (lf 3326245) (lf 5301723143)) (node (lf 1812127759) (lf 66526426882133) (lf 3482023) (lf 1812127759)) (node (lf 7583703081) (lf 1117020816129196200) (lf 131957099724906) (lf 7583703081)) (node (lf 4094042145) (lf 13724936101522781667380) (lf 4094042145) (lf 4094042145)))) (node (node (node (lf 1204363) (lf 118210990497927) (lf 16712106168) (lf 1204363)) (node (lf 10403111059) (lf 12396716465226405969936) (lf 3375425) (lf 10403111059)) (node (lf 1324114368224616454) (lf 138552693850268) (lf 3408255) (lf 1324114368224616454)) (node (lf 7852236853) (lf 68727060930605) (lf 7852236853) (lf 7852236853))) (node (node (lf 110511187435657) (lf 15638077641) (lf 1056893) (lf 110511187435657)) (node (lf 118207768879251) (lf 12470512453668838203410) (lf 3162451) (lf 118207768879251)) (node (lf 7181017131) (lf 1612345848116297798) (lf 136349911810076) (lf 7181017131)) (node (lf 466985) (lf 13577380161132188991568) (lf 466985) (lf 466985))) (node (node (lf 13624369291) (lf 120410416439435) (lf 3244303) (lf 13624369291)) (node (lf 6107127819) (lf 1745107) (lf 3408231) (lf 6107127819)) (node (lf 15906218125) (lf 66528037642313) (lf 131956025983066) (lf 15906218125)) (node (lf 1548349) (lf 1666395641519685682) (lf 1548349) (lf 1548349))) (node (node (lf 9731956871) (lf 43435743043599) (lf 3162411) (lf 9731956871)) (node (lf 1288081172219478030) (lf 12691900403601361141784) (lf 3506547) (lf 1288081172219478030)) (node (lf 16174686381) (lf 1630362445917470794) (lf 138554706460786) (lf 16174686381)) (node (lf 1441222253529661472) (lf 136905641320629) (lf 1441222253529661472) (lf 1441222253529661472)))) (node (node (node (lf 2617368583) (lf 127007486173319) (lf 68727329366077) (lf 2617368583)) (node (lf 14161240211) (lf 114912858284177) (lf 3547567) (lf 14161240211)) (node (lf 3288670247) (lf 6376054863) (lf 3539327) (lf 3288670247)) (node (lf 12685090997) (lf 132507057873069) (lf 12685090997) (lf 12685090997))) (node (node (lf 1812062219) (lf 50033081294923) (lf 3162371) (lf 1812062219)) (node (lf 1253401) (lf 133605361361107) (lf 3211609) (lf 1253401)) (node (lf 15771984011) (lf 128108608643271) (lf 126457662455886) (lf 15771984011)) (node (lf 8120639529) (lf 132507057856689) (lf 8120639529) (lf 8120639529))) (node (node (lf 112709673787531) (lf 1053962173263995018) (lf 3473695) (lf 112709673787531)) (node (lf 85772310036618) (lf 1761367) (lf 3539303) (lf 85772310036618)) (node (lf 1400999) (lf 132506789404873) (lf 1917034) (lf 1400999)) (node (lf 1024061) (lf 134156727763122) (lf 1024061) (lf 1024061))) (node (node (lf 13892706439) (lf 12322848423038629232654) (lf 3359031) (lf 13892706439)) (node (lf 270361) (lf 1558297154224209946) (lf 3252619) (lf 270361)) (node (lf 132503030833297) (lf 130307900137643) (lf 132503030833297) (lf 132503030833297)) (node (lf 1745097) (lf 139104933028021) (lf 1745097) (lf 1745097)))) (node (node (node (lf 13355786375) (lf 1035945575462789254) (lf 1711438235534458940) (lf 13355786375)) (node (lf 117108525703317) (lf 1080978823360118984) (lf 3244363) (lf 117108525703317)) (node (lf 12416524455) (lf 63229100089443) (lf 117657945423896) (lf 12416524455)) (node (lf 3825623063) (lf 139104396091597) (lf 3825623063) (lf 3825623063))) (node (node (lf 5033385995) (lf 12175328519691929477130) (lf 3293443) (lf 5033385995)) (node (lf 828750302635262088) (lf 133605092909203) (lf 3490139) (lf 828750302635262088)) (node (lf 4094009387) (lf 127558852821158) (lf 136353267253326) (lf 4094009387)) (node (lf 4094058539) (lf 132506990739632) (lf 4094058539) (lf 4094058539))) (node (node (lf 1171471) (lf 1679563) (lf 3195173) (lf 1171471)) (node (lf 6936696433977169445004) (lf 14430126278) (lf 3457387) (lf 6936696433977169445004)) (node (lf 1450033) (lf 136905372803273) (lf 2064508) (lf 1450033)) (node (lf 139100905906333) (lf 66528306159701) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 7674566190327676371080) (lf 114363102478534) (lf 3506487) (lf 7674566190327676371080)) (node (lf 160532187676712) (lf 16980336853) (lf 3187075) (lf 160532187676712)) (node (lf 7717953587) (lf 129758144315562) (lf 7717953587) (lf 7717953587)) (node (lf 56630151028807) (lf 1135043461982617780) (lf 56630151028807) (lf 56630151028807))))) (node (node (node (node (lf 141838208024582) (lf 127007486189767) (lf 136905641238713) (lf 141838208024582)) (node (lf 5570224147) (lf 1712209) (lf 3506491) (lf 5570224147)) (node (lf 1368103) (lf 16980287645) (lf 3539325) (lf 1368103)) (node (lf 12081062034) (lf 62129722712109) (lf 12081062034) (lf 12081062034))) (node (node (lf 13356032135) (lf 14027399367) (lf 25636634718) (lf 13356032135)) (node (lf 188423) (lf 50033618214931) (lf 3490127) (lf 188423)) (node (lf 15637881001) (lf 16242229475) (lf 1277980) (lf 15637881001)) (node (lf 170427658059798) (lf 1135039063399170220) (lf 170427658059798) (lf 170427658059798))) (node (node (lf 11476787339) (lf 120410282221707) (lf 3514795) (lf 11476787339)) (node (lf 221203) (lf 5973385299) (lf 3309923) (lf 221203)) (node (lf 12685025453) (lf 62129454243913) (lf 1785946) (lf 12685025453)) (node (lf 172627352502298) (lf 63228563054643) (lf 172627352502298) (lf 172627352502298))) (node (node (lf 9961593089371192508422) (lf 1941709) (lf 3162407) (lf 9961593089371192508422)) (node (lf 1288081172622163990) (lf 66526426882121) (lf 3359091) (lf 1288081172622163990)) (node (lf 7583703057) (lf 1117024664621220008) (lf 136355146301546) (lf 7583703057)) (node (lf 3825606689) (lf 13724936103172250435636) (lf 3825606689) (lf 3825606689)))) (node (node (node (lf 9799024774) (lf 127007083520135) (lf 16712007864) (lf 9799024774)) (node (lf 12013723795) (lf 132505178595533) (lf 3408193) (lf 12013723795)) (node (lf 15503532199) (lf 6376087639) (lf 3441023) (lf 15503532199)) (node (lf 12416622771) (lf 13429788193594314162220) (lf 12416622771) (lf 12416622771))) (node (node (lf 900812294115631238) (lf 15638012041) (lf 8658034801) (lf 900812294115631238)) (node (lf 118207768879239) (lf 120410953392339) (lf 3342675) (lf 118207768879239)) (node (lf 7181000715) (lf 1612345848116297766) (lf 138548935098396) (lf 7181000715)) (node (lf 466969) (lf 13577380161132188991536) (lf 466969) (lf 466969))) (node (node (lf 13624500363) (lf 129206509461643) (lf 3359007) (lf 13624500363)) (node (lf 745499) (lf 16443416787) (lf 3424615) (lf 745499)) (node (lf 1450155) (lf 66528037642281) (lf 136354072559706) (lf 1450155)) (node (lf 499765) (lf 1666395090623021106) (lf 499765) (lf 499765))) (node (node (lf 113809185431687) (lf 12322848423588720623686) (lf 3244331) (lf 113809185431687)) (node (lf 1318945) (lf 1794139) (lf 3178869) (lf 1318945)) (node (lf 11879653521) (lf 1630362445917470762) (lf 138555109113976) (lf 11879653521)) (node (lf 1441222253261226016) (lf 139104664576213) (lf 1441222253261226016) (lf 1441222253261226016)))) (node (node (node (lf 4764852231) (lf 127008023044231) (lf 1711438235534524524) (lf 4764852231)) (node (lf 14161436819) (lf 132505178595473) (lf 3195205) (lf 14161436819)) (node (lf 3825541159) (lf 778327) (lf 1179664) (lf 3825541159)) (node (lf 12416622741) (lf 139104127639757) (lf 12416622741) (lf 12416622741))) (node (node (lf 2885804043) (lf 58829979639883) (lf 3187075) (lf 2885804043)) (node (lf 720660063086346376) (lf 133604958691475) (lf 3342681) (lf 720660063086346376)) (node (lf 128654404575370) (lf 128108608413863) (lf 128656685744206) (lf 128654404575370)) (node (lf 136901614280857) (lf 132507057660081) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 95118293082253) (lf 5436448843) (lf 3490079) (lf 95118293082253)) (node (lf 119857170497674) (lf 12617996333166656798742) (lf 3342697) (lf 119857170497674)) (node (lf 1400975) (lf 132506789404841) (lf 1966192) (lf 1400975)) (node (lf 8389107757) (lf 133605831098546) (lf 8389107757) (lf 8389107757))) (node (node (lf 1187857) (lf 114912858300615) (lf 3408183) (lf 1187857)) (node (lf 270353) (lf 12765570287405265141786) (lf 3375481) (lf 270353)) (node (lf 132503030800529) (lf 129758144512202) (lf 132503030800529) (lf 132503030800529)) (node (lf 1745101) (lf 136905641074869) (lf 1745101) (lf 1745101)))) (node (node (node (lf 10134610055) (lf 1646665) (lf 16980549869) (lf 10134610055)) (node (lf 1237015) (lf 941365585509941392) (lf 3342667) (lf 1237015)) (node (lf 15637749927) (lf 194620672491619) (lf 1245208) (lf 15637749927)) (node (lf 3422871575) (lf 139104396091565) (lf 3422871575) (lf 3422871575))) (node (node (lf 5033517067) (lf 120410416455883) (lf 3326211) (lf 5033517067)) (node (lf 1269787) (lf 133605361344659) (lf 3539291) (lf 1269787)) (node (lf 4094042157) (lf 127558852591782) (lf 138552290541646) (lf 4094042157)) (node (lf 4094058523) (lf 132506990543024) (lf 4094058523) (lf 4094058523))) (node (node (lf 1140973579) (lf 15906480331) (lf 3227941) (lf 1140973579)) (node (lf 2214813719) (lf 14430126230) (lf 3342701) (lf 2214813719)) (node (lf 3288702993) (lf 136905372803241) (lf 128658296356966) (lf 3288702993)) (node (lf 103915929829532) (lf 66528306159669) (lf 103915929829532) (lf 103915929829532))) (node (node (lf 7674638247921714299016) (lf 936862535504150670) (lf 3522871) (lf 7674638247921714299016)) (node (lf 1417385) (lf 14698586269) (lf 3219847) (lf 1417385)) (node (lf 417811) (lf 129207784521898) (lf 417811) (lf 417811)) (node (lf 56630687899719) (lf 2039929) (lf 56630687899719) (lf 56630687899719))))) (node (node (node (node (lf 1138823) (lf 113812943986823) (lf 16712106216) (lf 1138823)) (node (lf 5570256915) (lf 62127843434573) (lf 3522875) (lf 5570256915)) (node (lf 6912548903) (lf 16980222109) (lf 3359103) (lf 6912548903)) (node (lf 7852171315) (lf 68726792478765) (lf 7852171315) (lf 7852171315))) (node (node (lf 84122371432583) (lf 15638012103) (lf 8658067577) (lf 84122371432583)) (node (lf 5838659591) (lf 63227757748243) (lf 3211601) (lf 5838659591)) (node (lf 15637749897) (lf 16242262243) (lf 126454307012636) (lf 15637749897)) (node (lf 1515577) (lf 1974385) (lf 1515577) (lf 1515577))) (node (node (lf 13624270987) (lf 129206375243915) (lf 3547567) (lf 13624270987)) (node (lf 6107127827) (lf 7852433491) (lf 3342691) (lf 6107127827)) (node (lf 15906250925) (lf 62129454243881) (lf 126458467762266) (lf 15906250925)) (node (lf 172627352436762) (lf 1666395641519816786) (lf 172627352436762) (lf 172627352436762))) (node (node (lf 9731956875) (lf 15906480269) (lf 3211559) (lf 9731956875)) (node (lf 1288081172622163982) (lf 66526426882073) (lf 3391859) (lf 1288081172622163982)) (node (lf 11216124826914660876304) (lf 1925227) (lf 138554169589866) (lf 11216124826914660876304)) (node (lf 1441222253529727024) (lf 139104933028083) (lf 1441222253529727024) (lf 1441222253529727024)))) (node (node (node (lf 1105927) (lf 127008023109831) (lf 136905574121656) (lf 1105927)) (node (lf 14161207443) (lf 114912858316945) (lf 3440961) (lf 14161207443)) (node (lf 15503515783) (lf 6376087631) (lf 3473791) (lf 15503515783)) (node (lf 12685058227) (lf 139104396091627) (lf 12685058227) (lf 12685058227))) (node (node (lf 900812294652502150) (lf 1044949476249747592) (lf 1056889) (lf 900812294652502150)) (node (lf 83573018345606) (lf 133605092925651) (lf 3424599) (lf 83573018345606)) (node (lf 1342130966025822218) (lf 1612345848116068390) (lf 119860592590926) (lf 1342130966025822218)) (node (lf 991289) (lf 13577380161131920359472) (lf 991289) (lf 991289))) (node (node (lf 7453250302387237781643) (lf 129207314768011) (lf 3408159) (lf 7453250302387237781643)) (node (lf 120407060603027) (lf 2007253) (lf 3457383) (lf 120407060603027)) (node (lf 11879669903) (lf 13282196226605859799080) (lf 138553095848026) (lf 11879669903)) (node (lf 499757) (lf 134156727894226) (lf 499757) (lf 499757))) (node (node (lf 13892722831) (lf 12322848423588720623630) (lf 3309867) (lf 13892722831)) (node (lf 270365) (lf 1558297154224275530) (lf 3277173) (lf 270365)) (node (lf 16174686377) (lf 1630361895557480490) (lf 16174686377) (lf 16174686377)) (node (lf 178126521466952) (lf 139104664576181) (lf 178126521466952) (lf 178126521466952)))) (node (node (node (lf 2617434119) (lf 963883583378350214) (lf 14020102025498824900668) (lf 2617434119)) (node (lf 86321931657363) (lf 132505178579089) (lf 3293509) (lf 86321931657363)) (node (lf 3825606697) (lf 778319) (lf 138548129792016) (lf 3825606697)) (node (lf 16443187381) (lf 139104127639725) (lf 16443187381) (lf 16443187381))) (node (node (lf 5033287691) (lf 58829174300683) (lf 3195139) (lf 5033287691)) (node (lf 828750302635278484) (lf 133605361377491) (lf 3359067) (lf 828750302635278484)) (node (lf 1417261) (lf 127008828350631) (lf 131955220676686) (lf 1417261)) (node (lf 136901614182553) (lf 132506789224625) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 112710479126669) (lf 7315497035) (lf 3522847) (lf 112710479126669)) (node (lf 1286173) (lf 12617996332616565440534) (lf 3359083) (lf 1286173)) (node (lf 1368207) (lf 136904835915977) (lf 1982578) (lf 1368207)) (node (lf 8389107741) (lf 2007157) (lf 8389107741) (lf 8389107741))) (node (node (lf 97316511015053) (lf 114912858300559) (lf 3424567) (lf 97316511015053)) (node (lf 88521223381137) (lf 14698569931) (lf 3424633) (lf 88521223381137)) (node (lf 1466419) (lf 129758144512170) (lf 1466419) (lf 1466419)) (node (lf 14228750536) (lf 1117027414004367540) (lf 14228750536) (lf 14228750536)))) (node (node (node (lf 13355835527) (lf 5973286983) (lf 16980484285) (lf 13355835527)) (node (lf 204823) (lf 1728595) (lf 3408207) (lf 204823)) (node (lf 12416589993) (lf 194621209395299) (lf 136349643374616) (lf 12416589993)) (node (lf 170428060811302) (lf 132507057627309) (lf 170428060811302) (lf 170428060811302))) (node (node (lf 11476770955) (lf 129206509478091) (lf 3350935) (lf 11476770955)) (node (lf 237595) (lf 981902380739747986) (lf 3318163) (lf 237595)) (node (lf 11879686315) (lf 127008761233574) (lf 119861129461846) (lf 11879686315)) (node (lf 4093992987) (lf 132506722107568) (lf 4093992987) (lf 4093992987))) (node (node (lf 5301739535) (lf 1712333) (lf 3260709) (lf 5301739535)) (node (lf 2214813711) (lf 118211594469526) (lf 3285391) (lf 2214813711)) (node (lf 7583703085) (lf 132506789159081) (lf 131956831289446) (lf 7583703085)) (node (lf 4094107697) (lf 68727597867093) (lf 4094107697) (lf 4094107697))) (node (node (lf 7674638256168252850316) (lf 114363102478478) (lf 3359035) (lf 7674638256168252850316)) (node (lf 1482921) (lf 16980336845) (lf 3375485) (lf 1482921)) (node (lf 942131) (lf 1941613) (lf 942131) (lf 942131)) (node (lf 56630687948871) (lf 13872528070710125199448) (lf 56630687948871) (lf 56630687948871))))) (node (node (node (node (lf 1204359) (lf 127008023060679) (lf 136905574121656) (lf 1204359)) (node (lf 5570453523) (lf 62127843434569) (lf 3350935) (lf 5570453523)) (node (lf 6912532487) (lf 119860996178076) (lf 3383707) (lf 6912532487)) (node (lf 7852204085) (lf 68727060930637) (lf 7852204085) (lf 7852204085))) (node (node (lf 92919001391241) (lf 13490512009) (lf 8658067569) (lf 92919001391241)) (node (lf 712727) (lf 12470404365078758055954) (lf 3342673) (lf 712727)) (node (lf 1400875) (lf 1892455) (lf 128653330300956) (lf 1400875)) (node (lf 466997) (lf 62129722695729) (lf 466997) (lf 466997))) (node (node (lf 11476885643) (lf 129207314800843) (lf 3383707) (lf 11476885643)) (node (lf 221195) (lf 7852466261) (lf 3359079) (lf 221195)) (node (lf 15906349229) (lf 66527500754985) (lf 128657491050586) (lf 15906349229)) (node (lf 172626681348122) (lf 1666395641519816754) (lf 172626681348122) (lf 172626681348122))) (node (node (lf 113809185431691) (lf 1695823) (lf 3309863) (lf 113809185431691)) (node (lf 1288081172622131214) (lf 12691760790363645214744) (lf 3424627) (lf 1288081172622131214)) (node (lf 11879686289) (lf 58830516477995) (lf 138554572243056) (lf 11879686289)) (node (lf 1441222253529727008) (lf 136905641320661) (lf 1441222253529727008) (lf 1441222253529727008)))) (node (node (node (lf 1543626759) (lf 118211393151111) (lf 2072701) (lf 1543626759)) (node (lf 12013756563) (lf 132505178595529) (lf 3522881) (lf 12013756563)) (node (lf 126455112851590) (lf 778331) (lf 3506559) (lf 126455112851590)) (node (lf 16443154611) (lf 132507057873101) (lf 16443154611) (lf 16443154611))) (node (node (lf 1138699) (lf 1663051) (lf 1056881) (lf 1138699)) (node (lf 117657878806662) (lf 118211795902611) (lf 3490135) (lf 117657878806662)) (node (lf 15772000427) (lf 1612345298024710182) (lf 1687630) (lf 15772000427)) (node (lf 8120639541) (lf 132507057856721) (lf 8120639541) (lf 8120639541))) (node (node (lf 86321394720907) (lf 981897982156300426) (lf 3440927) (lf 86321394720907)) (node (lf 120407060603019) (lf 1745045) (lf 3506535) (lf 120407060603019)) (node (lf 1450151) (lf 136905372803303) (lf 1884262) (lf 1450151)) (node (lf 499741) (lf 134156727894194) (lf 499741) (lf 499741))) (node (node (lf 13892706443) (lf 12322848423588720590862) (lf 3211569) (lf 13892706443)) (node (lf 2214797329) (lf 1558297154224275482) (lf 3342709) (lf 2214797329)) (node (lf 16174686353) (lf 130307900334283) (lf 16174686353) (lf 16174686353)) (node (lf 1679561) (lf 139104933028053) (lf 1679561) (lf 1679561)))) (node (node (node (lf 4765048839) (lf 1035941177416278150) (lf 1711438235534524476) (lf 4765048839)) (node (lf 99516339658901) (lf 132505178546321) (lf 3342661) (lf 99516339658901)) (node (lf 7046832169) (lf 1859683) (lf 85772107743256) (lf 7046832169)) (node (lf 3825623079) (lf 130307900154029) (lf 3825623079) (lf 3825623079))) (node (node (lf 2885902347) (lf 58829979607051) (lf 3227907) (lf 2885902347)) (node (lf 828750302635278472) (lf 120410953375891) (lf 3391835) (lf 828750302635278472)) (node (lf 3288703019) (lf 127558852821190) (lf 133054732320846) (lf 3288703019)) (node (lf 101716906541208) (lf 132506990739664) (lf 101716906541208) (lf 101716906541208))) (node (node (lf 918828892453707914) (lf 14027432139) (lf 3178789) (lf 918828892453707914)) (node (lf 10537312397) (lf 118211661586583) (lf 3391851) (lf 10537312397)) (node (lf 96768433111182) (lf 136904835915945) (lf 2031736) (lf 96768433111182)) (node (lf 139100905971869) (lf 68727597867123) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 6493974569610265067656) (lf 113813078204559) (lf 3473719) (lf 6493974569610265067656)) (node (lf 10805805200) (lf 120410617757850) (lf 3449251) (lf 10805805200)) (node (lf 434227) (lf 1062978719843958954) (lf 434227) (lf 434227)) (node (lf 1630279) (lf 1135041812513849524) (lf 1630279) (lf 1630279)))) (node (node (node (lf 11208417415) (lf 7047028807) (lf 139104597409980) (lf 11208417415)) (node (lf 188435) (lf 50033618231379) (lf 3440975) (lf 188435)) (node (lf 15637815465) (lf 133606435250403) (lf 138548666662936) (lf 15637815465)) (node (lf 170428060811286) (lf 1080994218401956012) (lf 170428060811286) (lf 170428060811286))) (node (node (lf 13624254603) (lf 113813212455051) (lf 3449251) (lf 13624254603)) (node (lf 6107144219) (lf 1089990970819895442) (lf 3514795) (lf 6107144219)) (node (lf 12684992683) (lf 1908841) (lf 1753174) (lf 12684992683)) (node (lf 1414163271698956314) (lf 1085497268139327664) (lf 1414163271698956314) (lf 1414163271698956314))) (node (node (lf 5301723147) (lf 15906513101) (lf 3309861) (lf 5301723147)) (node (lf 2214780943) (lf 14430027926) (lf 3375473) (lf 2214780943)) (node (lf 3288670225) (lf 1080992019110232232) (lf 138553901154406) (lf 3288670225)) (node (lf 4094107681) (lf 68727597867061) (lf 4094107681) (lf 4094107681))) (node (node (lf 7674638256168252850312) (lf 114363102445710) (lf 3391803) (lf 7674638256168252850312)) (node (lf 1482925) (lf 14698520733) (lf 3391869) (lf 1482925)) (node (lf 7717937171) (lf 68727060930667) (lf 7717937171) (lf 7717937171)) (node (lf 47834057990151) (lf 13872528070710125199416) (lf 47834057990151) (lf 47834057990151))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15b6140822304f9 0x112a263c507098d 0x155a225c4890a0e 0x12222b7c54f0682) (w 0x32c07145718a0e 0x15d6146827c8ae7 0x1114247457780da 0x123427b84f4891f)) (q (w 0x13d618f8336891b 0x108a2bcc0cb0a89 0x14122bdc4470a0a 0x141c23e457d8a0e) (w 0x15fe22084cc88fb 0x15f42794581865e 0x6c13f457d8846 0xa3414881f48b07))) (q (q (w 0x16162228454851b 0x14422c3c50f0845 0x115622a8423088a 0x3922c4c0ab05bd) (w 0xc3c2a1458b8196 0x163e07985128b1b 0x7922c8c1ad0339 0x88c16f459383a2)) (q (w 0x62e0c581828b2b 0x165e09f8141083d 0xeda2ccc47d0911 0xe341b9459b871a) (w 0x167e1ac84048b3b 0x1282223c44709f9 0x12fc25144a189c2 0x10fe21f84748947)))) (q (q (q (w 0x11d627f85010915 0x120a245c5070969 0x140423f44838886 0x120e24184b888ff) (w 0x156225ac4290ab1 0x10f424b45a18602 0x9e224bc46103da 0x142c21145a3841a)) (q (w 0x11c628384708a17 0x13dc25645a58912 0x169e169844f095b 0x7d2227c43f089d) (w 0x140427f45a985fa 0x110e22184528b57 0x1182229c1ad0aad 0x102221ec0f9087a))) (q (q (w 0xf941e7446187ca 0x16be28084b68b5b 0x10122d8c20104fd 0x128422845b387ca) (w 0x16de21585568b6b 0x10222dcc42d0aad 0x73c29545bb834a 0x15c428245bd83a2)) (q (w 0xcb2282c42303d2 0xc4c29f45718682 0x170618c85508b7f 0x2fc2a145c38aaa) (w 0xe5c1bb40bf8a46 0xb6a1bbc23d025e 0x8a41b042af855e 0x143a1cbc3bb0772))))) (q (q (q (q (w 0x1154073450f897e 0x16de2db85528b8b 0x171e14783510459 0x172609f814706f1) (w 0x139a26ac50709a9 0x10c03b44e789ee 0x141c271403d807a 0x11d623a81e68a0f)) (q (w 0x13561b484d509f9 0x172e272850108e5 0x10c2223c44709c5 0x3e4001845709f2) (w 0x139628084e489c7 0xa2b1c1ad0ac5 0x862218c4330862 0x10ce140827d0446))) (q (q (w 0x14760d581ad0a39 0x12122e6c28f03e9 0x11f427e4445888a 0x11062208476890b) (w 0xa6a23bc2470501 0x173e1dc83bb0452 0x1746021804506f5 0x14ba2e9c38d06e9)) (q (w 0x163412385d5862a 0x16a617c85a88baf 0x3e425484f908ad 0x136627084d88953) (w 0x70a220c4410999 0x140426b44cd82fa 0x1386147827e89af 0x7022ecc31906d9)))) (q (q (q (w 0xd441db45db888a 0x177e1eb853a8bbb 0x10622f0c24705ed 0xb240fa45e386fe) (w 0x179e15a82f68bcb 0xa02265c4f70995 0x10413e44f7841a 0x17ae04482da8bd3)) (q (w 0xedc1dd811f06c1 0x102c0ca83f68bdb 0x48c1af45ef880a 0x10622f8c4050812) (w 0x138a26ac42109aa 0x3e22f9c17702f6 0xad416d4497892e 0x17de16683cc8beb))) (q (q (w 0x91c13c45f98562 0x101409184088bf7 0x17fe12c82f68bfb 0x113219ac3350645) (w 0x16bc28446018a02 0x181621182ed0c07 0xe82303c31f0799 0x89c016460984c6)) (q (w 0xb609080198032 0x12da113c34f0779 0x143421144b78c02 0x12e425f85868a1b) (w 0x12602485e88c03 0xdca015c1210055 0xe4e11e81218726 0x38a2f4c44f033d)))))) (q (q (q (q (q (w 0x1322d3c0a70b4e 0x143c257460b809e 0x15ca287c2d30846 0x1424211460d88aa) (w 0x13fc28085088c1f 0x104e20984ff8846 0x38a280c4fd0829 0xebc202445588aa)) (q (w 0xca419f8404875f 0x12be25f84ae8a13 0x1442287c0a70a1d 0x108c0e38611888a) (w 0x70c24284188c27 0x124423d461583aa 0x108c0cf851108f7 0xb6401082da8923))) (q (q (w 0x9f400e82788c2f 0x185c10b82d88c33 0x9e430c82188c37 0x187e05380e28c3b) (w 0x102a310c3410651 0x4661ab83390232 0x852311c2c90579 0xcdc312c3390046)) (q (w 0x846108833c8c4f 0xb72314c34f0809 0x8f430e42dd83ee 0x18b61ea85f08c57) (w 0xbc2317c3170651 0x12540f646318196 0xf4c0c783f8892b 0x15f420043f9879a)))) (q (q (q (w 0x18ce14a83ba8afb 0x12e22ddc5bb03cd 0x184421144b9897e 0x1846053819e897f) (w 0x93a25fc4bf0385 0x18d61ba83730096 0x180e211860305dd 0xb6231bc1fd04d5)) (q (w 0xd3c1db4639841a 0x18f602e80e48c77 0x171a157c0a9055d 0xc3c2b945c78406) (w 0x10e621c80028ae7 0xa21dc43b0005 0x10dc0014435886a 0x10de22b80f88007))) (q (q (w 0x3e222bc45901f1 0x117407c445988b6 0x3e622f80f888b7 0x108a0f6c49303d9) (w 0x13e423144238a22 0x117e27c846888bb 0x115a21ac4fb0869 0x13ec0f6445789f6)) (q (w 0xe278800283db 0x130222cc4f108b1 0x137422d446389ba 0x10e625e843888b7) (w 0x10ea234c4bd0929 0x10a42c9443b890e 0x124e189861e890f 0xdca24ac3130a1d))))) (q (q (q (q (w 0xb8423444bd84b2 0x9642f2446985c6 0x137611986368983 0xf3a278c1cf03cd) (w 0xeea27cc2bd0126 0xe642f644fb84c6 0x14462bd84888a1f 0x70a2c9c1d10385)) (q (w 0x187230fc1cf017a 0xb242fb46378476 0xf3c16583d28bef 0x9e402282508c7f) (w 0x5141d0464184fe 0x18a2321c3b7077a 0xab431c464587ce 0x144628881ea8c8f))) (q (q (w 0xf42324c43b0955 0x19360ba864b853a 0x133a242c4850389 0x7f419482ed0972) (w 0x86413f44cf8466 0x944327c045000a 0x5041d146518c3a 0x19561c686348ca7)) (q (w 0xe261c48387092d 0x102232bc29d05b5 0x12f431a465987aa 0x18161198604897b) (w 0x196e181830503e9 0xb7c16c808d057d 0xcda32fc2070cbb 0x7c432f466186a2)))) (q (q (q (w 0x198e10383368cbf 0x18d2332c20705bd 0x88c1db466783de 0x8a41dc4669844a) (w 0xc7c1fc466b8776 0x19b618f837287f3 0x19be200818707c1 0x19c61f582ad0799)) (q (w 0xcea1fec66f07f9 0xfb41e7466f840e 0xf1404382a687db 0x9041b942a7878e) (w 0x33c2f34673871e 0xcf411283388ceb 0x19b412c86348cef 0x84c16f4679863e))) (q (q (w 0xe3433482d88cf7 0x19fe24481ea8cfb 0x1a060b081b1090d 0x792341c1d10a09) (w 0xf741c481b102c2 0xe2620c841707be 0xe1e14283870751 0xf760f882230cb9)) (q (w 0x7d21efc09b0cad 0x194a17fc2ff05f6 0x194e1b9837b04c6 0x116622c846b0259) (w 0x16ea235c11d0815 0xb2c2f745bb87aa 0xdca165c34f0c52 0xd640fa4657871e))))))) (q (q (q (q (q (q (w 0x1a1e1aa83368d0b 0x17ba331c3550cc5 0xd3c3148689859a 0x7442dd84168d17) (w 0x1a360e881e68b77 0x482347c1d103d1 0x119408441218482 0xd6c23583b888cb)) (q (w 0xe3425e446b871a 0xd7c07e83f6897b 0x11d420b43f78be2 0x1a460b883be88eb) (w 0x102a349c25d03e9 0xe6c20f4695834a 0x13e627c83cc8d2f 0x11ba34cc3f30811))) (q (q (w 0xb7a0b2c16508ae 0x17c222bc20f0b06 0x1012237c1f107de 0x58421e45838d12) (w 0x1a6e1aa85a88d13 0x16a234ec2cd03e9 0x194a34fc2d90402 0x80432e46a1848e)) (q (w 0x10c13e46a383e2 0x1a9e125837b0d4b 0x105a32bc23d0cad 0x7c418346a987ae) (w 0x1a260ae86888d57 0x1ab61a381050655 0x9f2357c0a701cd 0xf9c1e646b18496)))) (q (q (q (w 0x15d611e85748d67 0x190a2e6c28b0b99 0x1ad60fa828f06b2 0x18aa35bc2b905b5) (w 0x4741de462b83de 0x1aee19085f68d73 0x1af61dd8143083d 0x119235fc0a70ae5)) (q (w 0xe3433544658222 0xca419f86428d83 0x9fc13e81f70476 0x1b0e095836c8c87) (w 0x83416f808d0c71 0xd5c0da840a8d8b 0x1a1e101868686af 0xb62363c25f03e9))) (q (q (w 0x712364c2010572 0xbd416c44838906 0xad410082d88d97 0x1b3e20d84048d9b) (w 0x1b4e1ac86d1876e 0x1a7612e869d083d 0xca236ac4450389 0x30417744418882)) (q (w 0x1b6622983fe8daf 0x1b6e00f808d0015 0x10ea36ec31f06f5 0x15da36fc0c3018e) (w 0x4942054577847a 0xcea00cc019005a 0x1bc140402d829e 0xcd61e083348dc3))))) (q (q (q (q (w 0x43a371c25704a1 0x50c1dd411b8236 0x163415b85ea8dcb 0x49c24245eb8b7e) (w 0xc841ea8379082e 0xdcc2ca86c6890b 0x1c414045fb8bf6 0x17542df86c7841e)) (q (w 0x1ba6044800a8dcf 0x17ba375c2d90b7d 0x97c35343f787ee 0x83c100800b03ea) (w 0x175c2ea83730b7e 0x6c021800a8d4f 0xdec35385fb0502 0xadc15a82ab0646))) (q (q (w 0x17542df85d70d3e 0x1bc00540438b1a 0x1a7e14086e70bf7 0x6941e285cb0341) (w 0xf16202840b07aa 0x1a9e2ea86390b7d 0xf4c1e881d50909 0x124291800b011e)) (q (w 0x2ec2ac825d05fe 0x8ec2ff82630b52 0x80410786a70842 0x16342df85d50dd6) (w 0xde41be8614890b 0x2240ba800b008e 0xb6c1e880bb0a46 0xb342f3855905f6)))) (q (q (q (w 0x1a9c21085d70086 0x12140fa858d041e 0x16fc2ea86eb0402 0x1a9c24281f50d76) (w 0x16fc2ea86eb0402 0x15fc32185528087 0x70c26a848106fe 0x175405e817d03aa)) (q (w 0x170c2a885550b1a 0x9dc13985590a9e 0x148c04482f7045e 0x8042d482fb05b6) (w 0x83c00586a70086 0x16fc2c685d50dd6 0x3ec0b4839684ef 0x105c0ea85228903))) (q (q (w 0x1564210848585f6 0x16fc2ea82010b52 0xca426485ab0b1a 0x7dc02185c3067e) (w 0x1964353854f0dd6 0x43c0ab44d58816 0x148a30ac1270bff 0x712321c0bd05f6)) (q (w 0x1344222836b0822 0x1852208c4c909ae 0x1044037827d076a 0xcfc09183290be2) (w 0x17542c682490a9e 0x10c2c1441187aa 0x175437582010b52 0x1212268c58d0b7e)))))) (q (q (q (q (q (w 0x104419484c90b56 0x135432184d1067e 0x154410781f70842 0x1a9c2a780430b86) (w 0x80413b85a90ab2 0x16fc2c685d50dd6 0x5e41a384a884ef 0x70c19482a70252)) (q (w 0x11142638507038a 0x148c28184fd03aa 0xc4c21082fb090a 0xf5c160858d05d6) (w 0x156432182770aae 0x16342a885c30b52 0x8040fb86a70a9e 0x15542df85d50dd6))) (q (q (w 0x11c37441798086 0x175c1bd82f705b6 0x1bac107858d02f2 0x10c19185d50b7e) (w 0x17ac00540438d4e 0xbdc107825d0092 0x80402181f50476 0x16fc2c685d50dd6)) (q (w 0x18642fd827c8087 0x10c17a85d5056e 0x1a7a0bcc5bf0b1a 0x5e412e81f50402) (w 0x10c15b82ab05ea 0x10e2df85d50b1a 0x1a4a0bcc08b0015 0x60a0eac2f70592)))) (q (q (q (w 0xf4c1e6820f831e 0x9de371827e8477 0xf4a153c3850829 0x63c1e942ab856a) (w 0xf4a0c7c2b5079a 0x63e15a818f0306 0x75215ac0950169 0x756140827d0446)) (q (w 0xbde20f8263060d 0xd1e117837d06f1 0xb7a208c17d0339 0x89416f4415841a) (w 0x81610284e08843 0x151a242c34f0671 0xc641e344a98632 0x13261ac83b6898f))) (q (q (w 0xf34049818b0811 0x13561f284d1879e 0x13861ba825b06f5 0x140e07580810b1d) (w 0x141e0e885db0845 0xee41de825f0741 0x85633b82148b1b 0xfd22dfc31f0671)) (q (w 0xe6c24043f5859a 0x4bc1ca83748903 0x17561c683b88b87 0x14da2ebc23304d5) (w 0xf9420f45378bbe 0xe7e131839e8bb7 0x107a2efc3d50c95 0x185c056439f873e))))) (q (q (q (q (w 0xe441bc45eb85b6 0x7ce0f9829a8c2b 0x2ca14dc3410755 0xd3c1dc46178052) (w 0x190e1cd86e48c33 0x1ae2325c3f10809 0xe3420f465986b6 0x1a9e11982f08d3f)) (q (w 0x85a35dc29703e9 0x1b8e15f865d000e 0x1b961c7835103e9 0x160618c85810a19) (w 0xb962ab82e50a35 0x1b9e16c82250c35 0xb6c1e6808b041d 0x2e2107c63f055a))) (q (q (w 0x1bae0d986e9812e 0x1bb61b0822b0171 0x18c2347c4290d1d 0xa3c2644631861e) (w 0x1aa621286a88993 0x18522f1c4270bc5 0xc3426e412f825e 0xc5618a863c89bb)) (q (w 0x1aba2c5c30f0b15 0x7bc31b46158626 0x11d621484748c6f 0xe1a267c311099d) (w 0xc343024387884e 0x18f621486828c0b 0x18a283c4290a0d 0x342031c0030892)))) (q (q (q (w 0x1892068c005000e 0xcaa224c4f5063e 0x91c0ea46258632 0x8c199811a8d07) (w 0x46e10b82de8047 0xe8a199c04b0865 0xcf2357c37509c2 0x99402b4215842a)) (q (w 0x9961fa869680af 0xffa1fac2cd07ed 0xfbc20443f78682 0x1bc6114840a8ddf) (w 0x1aa2267c2a1099d 0x13fc3544447888e 0x177c20b44ff884a 0x15ec25c84fd05de))) (q (q (w 0x5f40cf45df8b0e 0x11c02585e68de7 0x1bde1ad840a8deb 0x150a267c319099d) (w 0x107a37cc52f0466 0x27428c46fb8806 0x3bc2894519814e 0x1bf614983bc81df)) (q (w 0x3e237fc0a70341 0x2a0c3c113030e 0x1c0e05487018156 0x2400281b30159) (w 0x12d41f885b88e0b 0x7f4119855a8e0f 0x14422adc26f04da 0x7f41374511835a)))))))) (q (q (q (q (q (q (q (w 0x120e24182f084df 0x1c260a4814500f9 0xdea385c4290831 0x434108470d849a) (w 0x84600a8108821b 0x9f2387c4d906d5 0x10c2388c0670492 0xd3c2034713818e)) (q (w 0x1c5618f8118880f 0x108a38bc1b30811 0x10c28346d58daa 0xe3c12083788a0f) (w 0x1c6e1a7840a8e33 0xaf61e9863f0579 0x10c2066c0cd0bc1 0xd4c2ea463f8146))) (q (q (w 0xe6c335865a86a7 0x1c7e33585a88e3b 0xf8a390c3e50bf9 0x117421b42c5858a) (w 0x1bde0da86f687c7 0xd321fbc42b07ed 0x87e195832f043e 0x10dc195c0c30e25)) (q (w 0x18fe04f863e869b 0xf2a389c39903e9 0x1352162c3c7058a 0xf6c1e34723863e) (w 0xc6e26180f90636 0xeea049c0930305 0xc7c10a4725871a 0x174402381d48e4f)))) (q (q (q (w 0x5141bc45d186f6 0xe743424729827a 0x1aea1cec3bb077a 0xe761ce8295852a) (w 0x107a35dc05300f9 0x1772395c1950322 0xb1c1f045dd852e 0xe2a1f0c3ff0802)) (q (w 0xa5c1de425584aa 0x177432d438b86a2 0x1cb6269821e8803 0x124a397c15f03d5) (w 0x10da2f4c0a70bd2 0x50c30c4731834e 0x5cc1de4147828e 0x1c5a399c29306b6))) (q (q (w 0x5d425f471787e2 0x14f6053853c8e6b 0x1aea39bc1b30201 0x176a35dc29302e2) (w 0x2d239cc39503b2 0xd7437e473b812e 0x13c03c473d82e6 0x1d060be84be8e7f)) (q (w 0x1d0e0d983e90811 0x14a23a2c2cf0165 0x6b429c4747835a 0x5f415083ca8e93) (w 0x1d361cc863a8e97 0x326064823705e5 0x47c09ec13d0201 0x1d3e2c5854c823f))))) (q (q (q (q (w 0x15f23a8c0cb0a99 0x90432947538682 0x15e0a480568eab 0x175a0a4c31104dd) (w 0xc3c064426f861a 0xa6e215829a8193 0x169a132c0ff04c9 0xc2c2ad430f8626)) (q (w 0xc4621783888617 0x1442186c30d0d4d 0x5c41ce4313885a 0xe7633987548713) (w 0x15120f9c1f103e5 0x9f2288c5250182 0x1b5a0a6c379029a 0x11f424581c30c9a))) (q (q (w 0x156e33281f48917 0x196a2d3c0670d61 0x4c438645d78052 0x1a9e07a80d88c9b) (w 0x46a358c02900f1 0x1a9208dc2bf03e2 0x46c16d404b8096 0x6c60d8872e8237)) (q (w 0x17b2287c50f03e9 0x190413c81ef04b6 0x9e620e871e84b7 0x23e047809107a5) (w 0xb6a048c2930e21 0x89410b46a5855a 0x114362800a8e1b 0x7c19e46c584fe)))) (q (q (q (w 0xef200fc67b0426 0x17c2016c351005a 0x18e42f8421387ea 0xb7a19ec2c9059a) (w 0xbba00ec01d0036 0x146a177c0430196 0x3c428b40ef81de 0x6f60de85e286a3)) (q (w 0xfd602187350bbd 0xbba28bc3e90c51 0x19ee14e85df8c02 0xc3231ec0430c79) (w 0x32c1fa4711896e 0x19141c4858c87eb 0xb2430d458d869e 0x12d40e883f48e3f))) (q (q (w 0x13ee12e84fa87eb 0x13ea1fac3f50a85 0x1562397c2590e52 0x22c0c543f587ea) (w 0x101419883cc8e6b 0x180630086d68eab 0x16221a8c0ed06a1 0x3b429142098412)) (q (w 0x154437c86308b13 0x8ec04583d28c63 0x16bc31846d785b6 0x150c02185b90c1e) (w 0xe2e0b7838a8c63 0x1d5e04a80a90165 0xc7c1318671060d 0x19ec30347598cf2)))))) (q (q (q (q (q (w 0x10c1fa86790836 0x19e60f786aa8c0f 0x148a0d7c1af086d 0x186c14e80430c02) (w 0x18c41fa87590cf2 0x19f414e82ee8c03 0x7dc31786d68cf7 0x15bc177829d05b2)) (q (w 0x12e4265867b0aa6 0x181c2a785870a16 0x18c41fa86010cb6 0x18062dc85430086) (w 0x154c2c4842f03cd 0x5d42d68321069e 0x12ec24484450386 0x3040e7830d0916))) (q (q (w 0x15442a1852f0a46 0x11840d2804307ca 0xfd430083e5080a 0xf3c15c818a8977) (w 0x196c1aa83210dce 0xf9420284610976 0x76a25dc3f50c02 0xbdc26081910b92)) (q (w 0xb2423083e50cf2 0x154c21785de83b7 0x196c1ac80430a86 0x1c8c373829d03b6) (w 0x18041f284050976 0x30424541db87ea 0x1c4407243f58086 0xa7416e448b8086)))) (q (q (q (w 0x12ee021860285bb 0x76c30d871f0dc5 0x14de29b85388983 0x38a2efc10302ad) (w 0x10c07340e38086 0x39602180e481cf 0xbc2074c04301d1 0x10c17642f18086)) (q (w 0xb4e02182d285db 0xbca16ac04305a9 0x10c13642f38086 0x9ae021826a84db) (w 0x1712138c04304e1 0x10c24845c58086 0x15ee021857a8923 0x142a211c0430845))) (q (q (w 0x10c307450b8086 0x161e02185868c03 0x184a286c0430a19 0x10c22a46038086) (w 0x1606021858088ab 0x13fa209c0430825 0x10c25f44ff8086 0x120e0218482897f)) (q (w 0x1412189c0430625 0x10c36a45058086 0x183e02187408c0f 0x15f2309c0430ea5) (w 0x10c306457d8086 0x183625c85868087 0xb4a30dc3590d9d 0xfa40804631895e))))) (q (q (q (q (w 0x30424144f989f2 0x17dc265862e8907 0x18be117826b093e 0x15022f5c0090bd5) (w 0x942185c2330616 0x9fc13e82190bd6 0x6de0ca81b68a83 0xd7a2f5c2570531)) (q (w 0xfbc314435f8842 0x18ec0a282268cf7 0x196c14a86b0828b 0x1614211467d8606) (w 0xc42367c0e90d57 0x108c2bd848f09fa 0x1cfa36ac42903a2 0x16ac30046e380ce))) (q (q (w 0x9de13b82808e23 0x16a2317c62f0645 0x2f42f4473f852e 0x1d4e0be85e88e83) (w 0xbca3acc72b0811 0xf042c144b7896e 0x12742d782ec8b07 0x1ec01f805685db)) (q (w 0x5a4080405784fa 0x10241ad870700f7 0x1c1c080449d8816 0xd643adc39b080a) (w 0x4023aec4b50992 0x7d41cc875f8e56 0x127425a811d0eba 0xedc20186bd0b72)))) (q (q (q (w 0x4743ae81f50732 0x16e424e85cd096a 0xeec1ac87128807 0x16e42e68403077a) (w 0x10bc2a94403896a 0x16da201c403085f 0x172219ec1f1067a 0x40416c864304e6)) (q (w 0xe3439582c9083e 0x12d41f784090bfa 0x1bca139c33d0b72 0x15442aa83190882) (w 0x694202833f0a9e 0xb640fb809b0812 0xc8433882c905b6 0x16e41f7867b04e6))) (q (q (w 0x9ce25a8403067a 0xcf625a83ef0b2d 0x4cc002806f0665 0x173433d8273067a) (w 0xcce2dc842f096a 0xe641ac82510c39 0x89c1dd83bd0096 0x100e0c88100867b)) (q (w 0xcf421744418812 0x9cc25a814b0666 0x17f422043338b72 0x165c220c41f067b) (w 0x7d431d862a893b 0x12722cbc4c90b9a 0x9cc2dc859707de 0xccc25a842f071a))))))) (q (q (q (q (q (q (w 0x32c3a985548667 0x1bbc2fb81a50b1e 0xc842a182730a7e 0xa2c0fa867b096a) (w 0x12762dc828f096a 0xed40c580070bfd 0x11ac20283d104ea 0xc8c1bc82c90dde)) (q (w 0x19ec24e85d3071a 0xa3c14581f507de 0x62e19985b9096a 0xef41cc83590ca1) (w 0x9d639283bb044e 0xed625a86430805 0x100e13a83b10df5 0xed4201875b076d))) (q (q (w 0x62c32c84b504e6 0x186c26443b58b72 0x165e1d8840a893b 0x193c2e9825904a1) (w 0x132431d861d0646 0x9d41da84610b2e 0x16e413984b50316 0x16a20c5c42f0666)) (q (w 0x19642054259893a 0x10bc12c84b484e7 0x1c1c0d9840c8667 0x16e4199818a876b) (w 0x62c149842e8317 0x40438387588667 0xccc25a83bb02e2 0x16e40c5842f0e66)))) (q (q (q (w 0xec40368056893b 0x190420287170032 0xe641c6841b0202 0x96432d849d0736) (w 0x1ccc19984b50eba 0x662dc818b085e 0x5c408040578a5e 0xa84176826a8317)) (q (w 0x24127426b83fa 0x1c1c395840c849f 0x5b421742ed896a 0x1b0403dc2ed00f6) (w 0x5a433542ed871a 0x10bc1ac85e48667 0x16d418a440d8b72 0x4bc220449d84da))) (q (q (w 0xcfc317412f871a 0xfbc2ea812f0caa 0x9ac2aa412f8cf6 0x15441908233079a) (w 0xb242a781fd025e 0x97414a83ef0cf6 0x16e400c84b50506 0x4be217816f0a86)) (q (w 0xb241e684cf0aa9 0x106c2a8832103ea 0x1c942a7833f06b2 0x89c1de84fb0776) (w 0x150c2dc84b5025e 0x174289842f02de 0x1b9c1cc840c825f 0x12d411383bd0776))))) (q (q (q (q (w 0x9ae2dc842f0032 0xa5c14a867b0e3d 0x174289816f04d6 0x10bc00c84b50a7e) (w 0xeba097c12f0b72 0xd641de426b87de 0xbe42d48295075f 0x4bc02e851302de)) (q (w 0x4be2dc842f096a 0xbf417c86d303e9 0x103625a85b9085e 0x16e421783b300f5) (w 0x10bc1ac83b880f7 0x101420d807b0b72 0xbe40fa8359081a 0x12d42dc842f05fa))) (q (q (w 0x3c6078851a80f7 0x16cc08c846b0649 0xf7435c440d86b6 0xd6c2d984c10816) (w 0xc2c2a143dd881a 0x39c22884a104da 0x6d41df85190506 0x17f4205841b023a)) (q (w 0x10341ad812f08d6 0x10bc2dc807b07ba 0x3c200cc4b50032 0x642dc842f0dee) (w 0xed40c583bc8033 0x12d432d8359052e 0x163c00c85b9085e 0x16e20c5c0f10b12)))) (q (q (q (w 0x172419e41b5880a 0xe34178841f045e 0x122c22685510b5e 0xd6432d80bf01ca) (w 0x16e421784b5036a 0x1ec2a1818b025e 0x1cbc2458550836b 0x10bc32d81f5017e)) (q (w 0x1ec2a1818b025e 0x6d41f8810107de 0x6600c84b50b72 0x641ac82ed0969) (w 0x122a00cc42f0b72 0x62c00c85510196 0x15c03d8543025e 0x15e0b486188033))) (q (q (w 0xfc420681010736 0x15ec33f407b8c52 0xd6c1cd8100825f 0xd6c080418b8da2) (w 0x62c1dd81690da2 0x6d60b483ba8317 0xd442a080590b89 0x9d416d809b0032)) (q (w 0xec412c865b0592 0xe341ac839903ea 0x1cac368818b0e2e 0x6442d4840308ae) (w 0xd640c583f10812 0x12220c5c07b0da2 0x640c8c1e70af6 0xa4c0e4858f04b3)))))) (q (q (q (q (q (w 0x1bbc2e6426d8316 0x9b60c5826d034a 0x9d600c84f10a45 0xa3c34e826b0b99) (w 0x1a720c5c18b04da 0x95c31a426b871a 0x62c297425786e6 0x189c111833684db)) (q (w 0x7ee0fd8328851f 0xf2c27484b905dd 0xbbe25782d485db 0xb52185c2a10c09) (w 0x9a617980e904d2 0x1fa19bc2930775 0x8b2034c069004a 0x6dc205422d8042))) (q (q (w 0x136428641b7880a 0x109c2bd8500867b 0xfc41cf435186fe 0x65c10f439981fe) (w 0xe7e2518586843f 0x12721dac7110831 0xe7c26e43bf80ba 0x7f4318858687bb)) (q (w 0xed60e883b48807 0x6ba206c3d70825 0x7a40f3815b02be 0x57e07684f082b7) (w 0xdb20d7c0190c01 0x64097433d867a 0x104e065854886db 0xe5a1a8c1d106a1)))) (q (q (q (w 0x180a07dc0fb0736 0x1694346439782fa 0xdc409944198de6 0x5060ab804b0282) (w 0xb4c16a82c30551 0xdc60e580f885a7 0x9f413f80230281 0x5bc03686fd066e)) (q (w 0xd3407241418526 0x28c0d381a9039a 0x171409785050b0a 0x10da097c0190846) (w 0x38431f81c30396 0x1244195873081c3 0x11142f980e108aa 0xdea070c0190846))) (q (q (w 0xb2213c24b0262 0x382217c595040e 0x6a4220c05f00c2 0x7a40f5812f039a) (w 0x4be00c857b0912 0x4b2226c2470ba1 0x274021445188da 0x11b607a861688d7)) (q (w 0x153a245c2470ad9 0x131c293449d8b82 0x8a611485ea8943 0x81225ac6ab0b15) (w 0xc042c4406b80d6 0x131e1f283cc840b 0x6c2267c4290d19 0x4841ce41b1885a))))) (q (q (q (q (w 0xe760f8871e8243 0x19f220cc4290831 0x640f4442d81ea 0x10ae215861283d3) (w 0xed2206c4250819 0x98c2ed43b58852 0x76c2b6865a84c7 0x74e0e982a6884b)) (q (w 0x150c37c80cb077d 0xf42153c51304ce 0xf9c3aa43bf8e6a 0xeec08f83b68853) (w 0x47e270838f04ae 0x146a12bc0cb0a59 0x34a235c54308d6 0xa9c2a840418082))) (q (q (w 0x15bc36c40d38a5e 0xa9e2db85530aae 0x141226cc1ad099d 0x5f42b444dd82c6) (w 0x13a60e281c703a2 0x176a27dc24d0ce9 0x1342280c3950b92 0x4dc22c43e987d2)) (q (w 0x14660e181c1006e 0xc322a0c5ab035d 0x64c05945498c1a 0x1c840804193816e) (w 0xd4e0b683528ad3 0x168a0ffc1ff05a5 0x76a22bc4570d8a 0x17341d7458b8bce)))) (q (q (q (w 0xc7c04743af83ea 0x47e339811e811f 0x1b822cac4a304e1 0x9ac2cd45978496) (w 0x1a0c17f80d08b47 0x112c2b940d183e2 0x173412d45a5899e 0x144025804c84b7)) (q (w 0x1260338049047e 0x136115812506c5 0x1460ed820d08ad 0x76c02886470b99) (w 0xb6c1df840880a3 0x7d4092c2ad07ce 0xe3c0a683ba841b 0x9ca0a6c28b047a))) (q (q (w 0xcc436b422b86b6 0x1524297423d85b2 0xdfc1da42738aa2 0x115404182f28517) (w 0xbce2c384b9018a 0x9a2135c6c104d5 0x1c92134c2a30142 0x91c363426b84d6)) (q (w 0x6440dd84908547 0xb4a0c8c01908aa 0xb241e843318956 0xe7c137435b859a) (w 0x58c079863c84df 0xffc0f183ac871f 0xefe00c857a873f 0x155222bc16f0df9))))))))) (q (q (q (q (q (q (q (q (w 0x13542aa426384c6 0x15261be83b489ab 0x1552155c2ab0aa9 0x89412d43d387a6) (w 0xf4a0f8c36103e2 0x89614e83170786 0x4021b0c6b70aa9 0x2e20a2c1450a2e)) (q (w 0x13602683630246 0xa1c1d681e30af9 0x642bd84df0692 0x600081fe8173) (w 0x164a091c1b30d31 0x31413441ff8196 0x5f40d38518818b 0x1943054269822a))) (q (q (w 0xd2618f83e880cb 0x15520c0c1810aa9 0xf342aa4363879e 0xf361e885548787) (w 0xc9218fc31f0aa9 0x640f543258782 0x79600c81e483d7 0x155215fc3c1057d)) (q (w 0xfac2aa43cf87ca 0xf9600c83fe87a3 0x1552156c2ad0aa9 0xacc2aa42b18562) (w 0xaee15d85548567 0xea215cc2b90aa9 0x641d543a98032 0xfa600c84168757)))) (q (q (q (w 0x79a1f3c3e70aa9 0x641d641e78032 0xfae00c85c4875b 0x17ba191c3c10645) (w 0x17e42aa43ff8782 0x124600c8490882f 0x155224ac0190929 0xf0432e43f987f2)) (q (w 0x15ee32285548a2f 0x15522c9c6710aa9 0x6421144f589ea 0x142e00c850a8847) (w 0x14322c3c0190b0d 0x64302450d8032 0xff600c83fc8b57 0x11522dac0190c05))) (q (q (w 0xf0434544558032 0x16e633685548b6f 0x1a8a2e0c3c10cbd 0x1b242aa45c58782) (w 0x174636685548b93 0x15520c7c18f0aa9 0x642c044d189a2 0x16b62d685548b03)) (q (w 0x992224c4490aa9 0x176c2aa42658782 0x83e10785548bb7 0x15521f6c3ed0aa9) (w 0x1bd42aa423b8476 0x12fe00c84be8bcb 0x14122f3c5f50aa9 0x11842aa45058032))))) (q (q (q (q (w 0xaf615e855488c3 0xf822f5c7230aa9 0x1b742aa43e18032 0x17d638a85548bdf) (w 0x183a2fbc0190c0d 0x642be45f98032 0x10e00c80428afb 0x155208dc3c10235)) (q (w 0x1b5c2aa41db83b6 0xfd61fa85548bfb 0x12ea2ffc7390aa9 0xf0410944bb8032) (w 0x14de1e085368427 0x1552165c3c10595 0x131c2aa44f989f2 0x16ce2d98554898f))) (q (q (w 0xe5a0afc01902bd 0x6427843978032 0x16fe2df855489e3 0x100a0adc01902b5) (w 0x6418544038032 0xcf600c833c8617 0x1b3a1eec01907b9 0x16342aa46018032)) (q (w 0x74e00c81d28b1b 0x1552212c4250aa9 0x1acc2aa44298852 0x140628085548c07) (w 0x15522b4c5690aa9 0x6426e458b8b16 0xf061e084e889bb 0x155225ac0190969)))) (q (q (q (w 0x13ec2aa44e98e42 0x11ae00c846a89f7 0x1552028c0510aa9 0x64139408f811e) (w 0x496092855484e7 0x1552302c6a50aa9 0x64179423d847a 0x181e393855485e7)) (q (w 0x9ba1adc35b0aa9 0x641cf426f8032 0x6600c85ba873f 0x1552106c20d0aa9) (w 0x1d0c2aa4145828a 0xd261a485548b77 0x7340df813703d1 0x6a40d38199086e))) (q (q (w 0x9620dfc445091e 0x59c08041e98356 0xc64387416b82d6 0xd0431245558a1a) (w 0x18360be84908c17 0x9aa307c06101d1 0xe6c19946138392 0xa5c34843338b52)) (q (w 0x9940ec8678852f 0x196c2c446178666 0x18cc18346178c2e 0x186c20084808c37) (w 0xf44199858f02e2 0xf4630b839b083e 0x7661e881d90b11 0xe6c32d8359052d)))))) (q (q (q (q (q (w 0x7660ec85890b1e 0x1c7214bc6690cc1 0x73c12c435982d2 0x87c16243d18a42) (w 0x116c21e84ed09a6 0x195210fc1a70352 0x17e2200c72f0316 0x116e2888525039e)) (q (w 0x49c2e984a9043d 0x13340e081ad0182 0x103c1d281cf09e2 0x5f419181d9026a) (w 0x132c2118445091e 0xd6422d850b09ce 0xc6429340c18666 0xf5420084a08903))) (q (q (w 0x10061cd841f04ca 0x174c0d68481043d 0x10040e4813f04b2 0x132c273845b0182) (w 0xe94191817d0a16 0xd640ec8135081e 0x15c13240c18666 0x114c13a40578736)) (q (w 0x108c2478274827f 0x15c0a3826588a6 0x15e060835903b2 0x6b41f2848d03cd) (w 0xe6c1dc833f0aae 0x190c2ed40c183b2 0x93c0c141478736 0x99c190835b0a02)))) (q (q (q (w 0x97413684d1060e 0x30430c83cf028e 0xd64199839b01fe 0x17a2060c16900ae) (w 0x14429f8453017e 0xb241e6817501f6 0x50c1dd825d060e 0x1a5c1cd83590666)) (q (w 0x76402b80c107aa 0x3ee0d2846080a3 0x148c1fa848904ea 0x3041ea80510a86) (w 0x15c1ac81d90666 0xc1c12e81b480a3 0x1440e4841f059a 0x1461cd833306b2))) (q (q (w 0xb3c05a802b0e89 0x67c108819c8057 0x3ac39586e880af 0x16ac2a840c18052) (w 0x6041e641438a5e 0x106c0a1829d0542 0xc042a180c1071a 0x196c01487570a7e)) (q (w 0x30607880eb0b1e 0x10cc0f880750779 0x64c2e3808901b2 0x107412881010dd6) (w 0x24003838d0736 0x25418182950602 0x1cf418280290eae 0x1d7c37640758cb6))))) (q (q (q (q (w 0xcdc1db84c902e2 0x3ac39e80750bba 0xc0c2c782950cb6 0x1d606080f1012a) (w 0x14e0b880530101 0x4040b9835d0779 0xa54014807500a6 0x3ac2c780f10cb6)) (q (w 0x2ca03ac5890606 0x20606b804f0e02 0x75c04b804101b1 0x140c21681730202) (w 0xa402983010102 0x163c14a80eb01e2 0xc0c182807503ea 0xec411640418b12))) (q (q (w 0x64c374872b015e 0x14c03a81730202 0x14e07585890052 0x2cc040c01b0015) (w 0x140c03f80d7009e 0xa4075804100a6 0x7d42c7829501e2 0x1624181830500ea)) (q (w 0xaac04585e68083 0xa5c0fa4053831e 0xc7c339838d05f2 0x22618b850880eb) (w 0x22e2d483cf0b3d 0x142a060c22103f5 0x65408040d789ce 0x5b40b4871b0c52)))) (q (q (q (w 0x50e0d681e681b3 0x51e211848f03c9 0x15520b4c5410bc5 0xa3413d417186fe) (w 0x32c25b417380ce 0x161a0c7c5430ae6 0xbd4140419585de 0x234057801b0042)) (q (w 0x9fa010c08d0c46 0xab416b828d00da 0x2342fd419d8042 0x2a0dac0210156) (w 0x2ac0da82810496 0x6d601082d7011a 0x6d40ce80ef08d5 0x6d61648516833b))) (q (q (w 0x67601082d7033a 0x11dc00d85970015 0x8416b808d033a 0xa0404680808037) (w 0xb5c370802105ae 0x6d2040c2f50042 0x676040802105ae 0xa74370822f031d)) (q (w 0x8416b80810136 0xab4146858e831f 0x6d60c78021033a 0x8fc01f86b103e9) (w 0x6d42c7806702e6 0x8416b819d055a 0x3ac0468005015a 0x2ac077403f831e))))))) (q (q (q (q (q (q (w 0x16413b40ad8016 0x23404d80ad07d6 0xfc00d808105ae 0x1b413b408d8042) (w 0x6c040803f011a 0x76a00dc02105ae 0x195c08f4021857e 0x21432482a8807f)) (q (w 0x7f420181950586 0xfac22a803100c2 0x18e400d84148103 0x133c134868e810b) (w 0x564309408d83a2 0x2b60d681eb0286 0x1432077c6c10cb5 0xf9c204411f8afe))) (q (q (w 0x63e2e885a882e7 0x23e04782bb0bc1 0x180a0cec2b10c05 0xa541dd41b58566) (w 0x38c22581e683af 0x58c079836c83b3 0xca416e83ca82c7 0x7e18f801e83cb)) (q (w 0x13820f3c6050ab5 0x4c618f81e70262 0xae411e81510b7d 0x138400f81310016) (w 0xffa00fc31f03ce 0x113c071413183e6 0x108433740e3833e 0x79e1ea83e8833f)))) (q (q (q (w 0x68c0c381070871 0xd820c3c0a70c22 0x8431141f18152 0x9242b685a88043) (w 0x56428241f380de 0x2ec2fc41fb82ae 0x84606781f30b7a 0x43c1d183b302ad)) (q (w 0xd6c0c180fd01fe 0x974190830906f2 0x33c0f9821100a6 0x9f40048005008e) (w 0x754037824909ee 0x7ea07ec06f0492 0x16f402385830046 0xac42144023819e))) (q (q (w 0x1b842b686930046 0x1bc07e843304fa 0x33c2c48249000a 0x924037856d0b52) (w 0xac172830e8047 0x15b404885cd01ee 0x1bc13e86e103ee 0x2405780bb0492)) (q (w 0x14fc0118589000a 0x762004c0cf01fa 0x154c2ac81690ac6 0x16f4004853f014e) (w 0x2ec07e802303e6 0xe8a004c0cf0b12 0x55c1d987290b52 0xde42f7833504be))))) (q (q (q (q (w 0x1b842b68009089a 0x924037843304fa 0x75407e8005008e 0x1892002c24900de) (w 0x8d43614009823e 0x12fc0cc84548047 0x5ac04b86a68057 0x15fc273821e808f)) (q (w 0x142c1b68319039a 0xc4c31e85050a1a 0xcc22c406f8ac2 0x16cc274835e8123) (w 0xb6101802c812f 0xa22057c31f0475 0x161a07bc1ed094a 0x38a07ec1fd0b2a))) (q (q (w 0x16640a140ff813a 0x4440b2410f899a 0xc4c2c881cb039a 0x59c2c7411f8286) (w 0x2ac012819282cf 0x60e04c81f482d7 0x1da066c2b70199 0x3c203bc07f04c2)) (q (w 0x402012c58f004a 0x5ac05b811d02ce 0x7410481f500ee 0x9405580b30132) (w 0x3ac2c7858901e2 0x7040e48046803b 0x11140328127007a 0x13c075817d0846)))) (q (q (q (w 0xa42c4801d0016 0x162c17f858f01e2 0x7400580cf000a 0x11b417f40258b12) (w 0x3c401280a9012a 0x1622012c58f0b12 0x88c365403d8b42 0xbec0fa802900f2)) (q (w 0x3ac02780450486 0x1162c7858901e2 0x2c17f80290ead 0x3c400e80eb008a) (w 0x96012858f0b12 0x1832022c1d109fd 0x1d5a023c5f903be 0x111c1e4404f8bae))) (q (q (w 0x7c14e817d07ae 0x2ba032c1d105b6 0x19405482d7008a 0xa62032c55901e2) (w 0x2bc2db807784ba 0x1942ab80a905ae 0x3c4111801d042e 0x7c165807680f3)) (q (w 0x1942ab807905b6 0x196111801d042e 0xa0c032826f0aa1 0x7dc29780250a86) (w 0x1624111865a80cb 0xb2416c406580ca 0x19401082d880ef 0x58421b4021804a)))))) (q (q (q (q (q (w 0x19403b802080f3 0x8405482de8043 0xf32010c0f100ca 0x5d42fc82ad07ce) (w 0x11bc2ac81d103fe 0x2140d7847f0196 0xb9c10e857080cb 0x1a240ab84b30206)) (q (w 0x17dc2be8185024e 0x5640f081e3097e 0x15bc1d6839f00da 0x13cc26580650aae) (w 0x32c1df850b09be 0xb04042854f0aa6 0x150c0588293051a 0x9416880f10b1e))) (q (q (w 0x7d2010c0210506 0x2c03e82af00aa 0x74075804b0296 0x12e2c7806d0b12) (w 0x7d415c80490015 0x154418c820f0bfa 0x5641d5837d06ea 0x40c18b804b02ae)) (q (w 0x154c1a085710c42 0x1b413f81f70282 0x132c1df84df003a 0x155c010858f0a16) (w 0x1d5c005404b8a9e 0x162402580290dc6 0x842c7801d01d6 0x1c0c15a404b81e2)))) (q (q (q (w 0xdcc31a82450016 0xfdc0d2840d06fa 0xc8c078801d01d6 0x941df84f30b12) (w 0x155c1eb804b0a9e 0x154c33385ec80cb 0xdf4191802100ca 0x155c0258559081a)) (q (w 0x5f41e34065804a 0x6bc27285510632 0x1564032855707ae 0xf6424b40658a9e) (w 0x5f435683c707b6 0xe041c1862103f2 0x1de28584cb0632 0x18d4122804f0015))) (q (q (w 0x162400e80eb06e6 0x1dc1b4404f8b1e 0x12c203bc3190466 0xf9416382e703da) (w 0x78c14282870856 0x13c1be829b0752 0xb441a080770aa2 0x155c2a183230162)) (q (w 0x135c1df84f309be 0x14bc2a781af09ca 0x9402580f100ca 0x76c03280410aa6) (w 0xd42025c0250096 0x15642f8855307aa 0xa4080865b0d76 0x169c3718551004e))))) (q (q (q (q (w 0x162407880eb00ce 0x7c400540278b1e 0x740ed85bb004e 0xe2439b404f81e2) (w 0x2a404a82af016a 0x12409186b480cb 0x19400585a7004e 0x171432d82130e66)) (q (w 0x3c42c78589003a 0x1832013c04f01d6 0x46c205809b034a 0xa428b87570e1a) (w 0x13c01384c1073a 0x3c42c78589003a 0x12c010802501d6 0x150c06585f8803b))) (q (q (w 0x170432d855903a2 0x74012808503b6 0xf7c25d401d8b12 0x10e4228402188aa) (w 0xc24c8238804b 0x9e03086de8007 0x12600880130b01 0x16ca025c17d0345)) (q (w 0x7440f4404f8d36 0x19e0ba822480cb 0xc042914077832a 0x42421c8466812b) (w 0x2a606585428133 0x115a055c1b30e75 0x29c02540af869e 0xefc244808c8097)))) (q (q (q (w 0x1532046c1af08fe 0x2a424940b38d7e 0x2d629f85870886 0x2fc29f80a708a9) (w 0x15641458550819f 0x5bc0eb411b8aa6 0x48e1f18056823b 0x55e18e843b0989)) (q (w 0x15620b3c58904c9 0x196a0b5c55709b2 0x2a418a85130716 0x59e2c3844302ce) (w 0x5ae211848f02d5 0x11940d0416782ce 0x114c21a81d1028e 0x29c300860f00be))) (q (q (w 0x314211847b0196 0x12bc22181af0b5e 0xc9c00e853f0b0e 0x17bc270824e830b) (w 0x17dc0ba8127057a 0x6142ac419383fe 0x59e2a181670082 0x108c0e8848f0285)) (q (w 0x29c00f853e830b 0x21405a41b38136 0x44409580e0816b 0xe5c20880a3039a) (w 0x10c25a810f0626 0x95c29c85330e92 0x14fa0eac42308f6 0x7341b841d7810a)))))))) (q (q (q (q (q (q (q (w 0x10c421c815b0362 0x196c217853e82b7 0xf440c8809b014e 0xb20ecc1670e92) (w 0xb6181865b0b9a 0x33a0c0c18107d9 0xb60ec8085005a 0x14ec0e8874904b1)) (q (w 0x33e042802d02ce 0x155c0d680a70b49 0x33c29f802d0ab2 0x33e042853c805b) (w 0x14ba016c02d0a85 0xb42c781670282 0x17c0b080e0805b 0x73405184b50626))) (q (q (w 0x154c0be810f01c6 0x32c29784530aae 0x2d605a8543005a 0x14fc05480a7008d) (w 0x2d605a8167803a 0x10c0ebc0a703ad 0x77e016855283b3 0x18fc0e681cb00f1)) (q (w 0x17c229825906da 0x14bc0ef84b50086 0x7660ec80798a86 0x152c0d680cf0321) (w 0x181a03cc07903b2 0x1bfc15e8103000e 0x108c248847b02ea 0x29c05a831f08a6)))) (q (q (q (w 0x1e03c801d0a7e 0x150c00380a904e5 0x19dc0c1804c800f 0x402026c31f0b7e) (w 0x33e18f85c30302 0x7140ae81770121 0x744340848703fe 0x122407480cf0ab2)) (q (w 0x11cc238844308fe 0x40c08586ff08f2 0x434213804d0016 0x154c05484530aee) (w 0x3c42ab85430b1e 0x3ac0168365063e 0x29c00380b50b12 0xb603c801d0a7e))) (q (q (w 0xa7419e831707a5 0x18c064812b046e 0x1bfc00885870972 0x124423d817502f6) (w 0x114c2a886010846 0x29c07985430152 0x99c016801d0a7e 0x1e05a8079000e)) (q (w 0xdb2016c27904d5 0x173c026c15908a6 0x1e600382fd071a 0x119c18d85cb00ad) (w 0x7441eb847480af 0x155c2ac8453016b 0x17742d4407980f2 0xd9404640c9871a))))) (q (q (q (q (w 0x67c17f40cf8ad6 0x40c04d853f0a56 0x164437986110c3e 0x7ac244847108fa) (w 0x108a085c1ad02fa 0x594088841108f6 0x1cc1d281cd0396 0x10e402b4181835a)) (q (w 0x70400a8111026e 0x11c423e85910de6 0x30c0c081430912 0x5f41b28327018e) (w 0x17c0124015835a 0x110c23f80e50782 0x444208847908e6 0x72c04f80a302ca))) (q (q (w 0x5408780e3039a 0x1cc1d283650216 0x6b405a81ad02fa 0x1c03c80c9019e) (w 0x14ec0e88474802b 0x32400a87490a6e 0x48a00ac00700f2 0x4bc0e681cb02c2)) (q (w 0x11ec229817d0286 0x14bc1df84230912 0xc9c00a85530aae 0x5740b08440802b) (w 0x5aa02bc12f07d6 0x1d600a800700ea 0x1d42a981b300ad 0x148a00ac52f002a)))) (q (q (q (w 0x29c3a084190b42 0x114c0be80850a7e 0x2a03ac007002a 0x1d418f810d011e) (w 0x560038015000a 0x1aa203ac31f082d 0x1e6020855903a2 0xc0410d86d50ab1)) (q (w 0x1832047c58905fe 0x14fc22980b5814e 0x33e00a80c9803a 0x13d4105864d0015) (w 0xbd42dc86530dca 0xbec18083f90576 0x1c18f858905fe 0x5aa00ac0cf002a))) (q (q (w 0x33e00382650602 0xc04022c0450ab1 0x1c06785570b12 0x14a40be861e81c7) (w 0x43e09481c08217 0x57a09bc1410b1d 0x122405e81cf0056 0x179c29f415f877e)) (q (w 0x28c073416b814e 0xdac18b836281cf 0x4a40e9838507aa 0x1564243811102ca) (w 0x122407983a50082 0x6bc26b83bf09fa 0x29c248817702ea 0x14fc285843f0dfe)))))) (q (q (q (q (q (w 0xd2c1f04165803a 0x17c21d85f309de 0x7340dd86010c1e 0x161c22183bf09e6) (w 0x606248817702f6 0x12ac22e80010211 0x5740b08689086e 0x62c384af028e)) (q (w 0x154c00081d10301 0x10fc0bb86ff02ca 0x29c229850b0922 0x7429f85510a5e) (w 0x1c1758327019e 0x62ab80e3002a 0x4dc047c08f0aa5 0x155c00080cf01c7))) (q (q (w 0x9c22a4001800e 0x9cc2a1400787d6 0x12f4026802c804f 0x14b2016c0010646) (w 0xc5408f404d83aa 0x5f402680a90aae 0x161c22183bf0912 0x138a026c50b087e)) (q (w 0x4140838023013e 0xc640c881cb039a 0x149c3a381430b22 0xefc244810b0a4a) (w 0x108c222850b087e 0xc04290815f02fa 0x6bc26b804d02be 0x8e1d28001005a)))) (q (q (q (w 0x120a016c14b01dd 0x2b42a58529039e 0x2fc0e3847d0912 0x8bc123817d005a) (w 0xc8c2e9859d024e 0x18a016c0230002 0x4ac24480e10362 0xefc024809f0252)) (q (w 0x153c25a8043072e 0x150c05485510aae 0xb401182670002 0x1114180810a8093) (w 0x2f404a404d8846 0x4cc0ac85de815b 0x114c02883130822 0x10fc05680e500b2))) (q (q (w 0x1342c3850b0886 0x8c0168049000a 0x5740b080908047 0xa9c189839707b6) (w 0x2a42ab8553096a 0x41df84f30a86 0x4fa016c3650046 0xefc244802d0602)) (q (w 0x8bc1798062805b 0x99c13b8281005e 0x114c0b1402f80b2 0x7dc00b8027005e) (w 0x154c31084b50c16 0x2a42a885570a9e 0x142c265849d0a86 0x5e0008023005a))))) (q (q (q (q (w 0xb7c017c4930a7d 0x188422a81f70136 0x155c2a78553015a 0x110c2658017093a) (w 0x8c01685870a16 0xe141b540178002 0x1142ab40238252 0x95419e4017802e)) (q (w 0x13bc16281b906d6 0x72c0e6843d09b6 0x22016c50b09ce 0xdb401681170222) (w 0x10e2004c31904b2 0x39419e800f006a 0x5fc0dd81b908aa 0x10f407c84ef058a))) (q (q (w 0x161c22181cb039a 0x164201ac50b09ce 0x6ec051834d020a 0x50c0c8813b0396) (w 0xefc2448313035a 0x152c2a2850b087e 0x642022c0010196 0x1362298049814e)) (q (w 0x11602280ad0ab1 0x24614685b103e9 0x173412d82010a1d 0x382056c3210b26) (w 0x4bc02f816102ba 0x16c31f81be817b 0x2fe22a842302c6 0x161c22181db005d)))) (q (q (q (w 0x18140fa40cf802e 0xb7c0a680ef8402 0x16c0ad40ad815a 0x33c056802e80b7) (w 0x161c22a84430136 0x33a017c0170002 0x181404840ad808a 0xcc2da40918aea)) (q (w 0x27c05f819b00c6 0x99c16f81f70ae2 0x3942a9800f0136 0x132c22a85870886) (w 0x14fa067c54f0a16 0x2b4067804d809a 0x155c0228001005e 0x15401481f4805f))) (q (q (w 0x76c146807d00fe 0x147c28a860501ea 0x56429f852b00b6 0x2cc0af809f013a) (w 0x1224221809b0626 0x161c22a8059001e 0xbc2a684b5077e 0xbe02280170aae)) (q (w 0x5c017809b02d5 0x962017c04508aa 0x7442a580cb0056 0x1160178185005e) (w 0x9c412980390005 0x1c0c2f340038292 0xc843a384fb0073 0x74412c805302be))))))) (q (q (q (q (q (q (w 0x74412c851d009a 0x5c0228001005e 0x26c07782de802f 0x1c641ce8308805f) (w 0x1a0a022c5e509f6 0x1854026c0bb00b2 0x32400b40538926 0xbc41a3870a80b7)) (q (w 0x17dc093802700ff 0x150c020855903a2 0x161c25c83bf09fa 0x8c423483fc804f) (w 0x13cc25d82f1053e 0x130c2c384b9077e 0x7429f846309da 0xc4423480b88083))) (q (q (w 0x130c02081d1070e 0xd04310830d063a 0x14bc0fe80270aa6 0x12242a1801d0a7e) (w 0x12e41df84fd09be 0x9e28584cb0b0e 0x1062a78557026e 0x196a04ec06d04f9)) (q (w 0xbc4117809d0522 0x16242ac85870972 0x154204ec0170b1e 0x17dc093816900fe) (w 0x1042a9809d03a2 0x161c27e84b9004e 0x153c2a1805b077e 0x5c05485570002)))) (q (q (q (w 0x14fc17180b8804f 0x3da020c6d5003a 0x3f417182e104a6 0x14fc02084030292) (w 0x16e2c384a3003a 0x1e61df84fd00f1 0x1fe2f083210785 0xac4005806b03e9)) (q (w 0x1ae002858f0576 0x13f41f483d500fd 0x1e403581d1077e 0x2ec2c782930c6e) (w 0x2542ac805b0a5e 0x153c2ab80db01ba 0x23c00e80f301da 0xf4013405b8aae))) (q (q (w 0x10ec198406b802e 0x183c16a805f010e 0x1e6257844301d2 0x8e414483670181) (w 0xec21d849b094e 0x2840a480fd04a6 0x13fc03c80df014a 0x7429f81fd0082)) (q (w 0x132c2c384a301e6 0x17dc25f854f0a16 0x38c297403b83a2 0x155c02d806b0076) (w 0x400b802705d6 0x127c25682d2802f 0x30c36f80030956 0x14fc0fe80db01ba))))) (q (q (q (q (w 0x1bc42d14003803a 0xdb428281a50392 0x9e2cd85d502b2 0xdb201dc34f0261) (w 0xec11381590d2a 0x9e00b834f004e 0x166c20283ef0529 0x16e0b782268083)) (q (w 0x104035c5b7002d 0x9e00b834f004e 0x1d32020c67b03e9 0x5c331804104ba) (w 0xa3c06c82268083 0x53c1134079869e 0x121403c80410076 0x9e00b8027064a))) (q (q (w 0x1ac02d867b0529 0x402013c017004e 0xfc31a81190722 0x16ca01dc349063e) (w 0x8ac0a24041869e 0x34a03cc01700d7 0x9c01d80790506 0x16c00b403b802e)) (q (w 0x15ec14a405b8076 0x5c013803b00b6 0x12d400780bc804f 0x14bc2a1855300ae) (w 0x18405e4027804e 0x16e0b081ea8077 0x104c2b381d10bf1 0x16e0d4805a80f3)))) (q (q (q (w 0x1562030c06101cd 0x2ac267810100a2 0x154c07a81bf0dee 0x148c05e85130c7e) (w 0x26c051805d00be 0x10c25a815f0912 0x2a423583bf0846 0x10e00b852f0a86)) (q (w 0x159202ec73f0e49 0xa741e2407f811a 0xcec16c809b0206 0x21e1aa82070cca) (w 0x5bc1c584490b19 0x44c04c408f869e 0x5f437980c30346 0x27601880110133))) (q (q (w 0x6e00d817907a5 0x6941e986db016d 0x40c0d181a102ea 0x9040fa86770052) (w 0x5c2014c31f049a 0xd1427140a1837a 0xf1c0f280830312 0x139c26581c30796)) (q (w 0x26c21184450a16 0xefc27e80a08107 0x4e409580828143 0x17e40be83970632) (w 0x92041c4550146 0xe5c04f80330272 0x1512007c00f0bf2 0x34410c40218042)))))) (q (q (q (q (q (w 0x96245847703ea 0x24e2d68093098d 0xc7a04fc01d0a7d 0x92051c3170e96) (w 0x16ec2b440258aea 0x54c1bd40a58bfe 0x7d42e282470916 0x2ae191839308de)) (q (w 0x2ec02c86830151 0x2ac29f84930c2a 0x2ae00b84230b0a 0x172438280710015) (w 0x11842b48425012e 0xbdc1ca836f041a 0x63c1e785db04c6 0x3ec12c4071824a))) (q (q (w 0x1c626a80710392 0x1c429f80fb0091 0x252024c0170156 0x124021807182be) (w 0x11c04a80a88093 0x162406a809f014e 0x3c42c480a50092 0x1562024c0170092)) (q (w 0x25e1b28095811a 0x141c093854906e9 0x1240be80a58ab2 0x3c22a40ab8646) (w 0x1614046874f0ea2 0x14c29f400f8846 0x334151800a80a7 0x57c2958053000a)))) (q (q (q (w 0xfaa002c4230b0a 0x14640cc802b009a 0x18f42678115034e 0x12241b2800503a2) (w 0x1362118445077e 0x14fc04d80910a29 0x2cc02c8455017e 0x1242b3874f0ea2)) (q (w 0x14e21185850156 0xe9c048c0130659 0x15e426e83b500c6 0xfac01580310826) (w 0x74431e850b0996 0x5ec1df8489099e 0x69c28c81970332 0x74431e84cf022a))) (q (q (w 0xd94133804d00a6 0x11141df84890092 0x24429840318846 0xed402b8063074e) (w 0x18f428584cb071e 0x133c01580c707d6 0x1360e883bf0912 0x18400381570e59)) (q (w 0x31c026855d0a6a 0x142c26585850056 0x14640bd8199032e 0x4542118445034e) (w 0xefc24484cf0c7a 0xc41b2855903a2 0x2ac00b804907f6 0x163c0368024800f))))) (q (q (q (q (w 0x1dc1974025803a 0xcc03181070026 0x7fc30085f702f6 0x108c22280a70152) (w 0x1cc0e8850b0996 0x153c2ac858f0a86 0x94133809f0092 0x2242684013800e)) (q (w 0x68c0838002804b 0x79c1e68175097e 0x7440538195053a 0xefc27e836505d6) (w 0x7f42ac842308f6 0xe04f852f0a9e 0xca4259834305d1 0x19c14f805f0876))) (q (q (w 0x12540ca86010c1e 0x29c05481ff018a 0x7f400185430aa6 0x1564078852f0162) (w 0x2ac02483fb0a9e 0x11142c28007013e 0x161c25c84af0846 0x4c00b850b0996)) (q (w 0x99c13680048007 0x62c1b2800f011a 0x62003c0170006 0x4e1df84fd0912) (w 0x2cc22a802f0a7d 0x108c2c280050ea2 0xc133814d04da 0x5cc1d74005802e)))) (q (q (w 0x18f42678159034a 0x5341df8489000a 0x1600380170006 0x102a003c1ab01fd) (w 0x1200cc1730d0a 0x1a7a002c003026e 0x5b409e81c907e2 0x16a409386c10382)) (q (w 0x108c22280950ba6 0x5c0be832306ca 0x174052402b8006 0xac2c7817d02de) (w 0x3a015c3230006 0xac25e800f86ca 0x59c00280030646 0x2b8056)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2031847),(1,16108052710),(2,15772467407),(3,27489938391065),(4,7342539321923665311814897436655648),(7,1135036313344303136),(9,16711131168),(10,16644923623),(11,248),(12,1121528812058116210),(13,8338860649461973041266),(14,1761313),(15,1058472920454709362),(16,8486484176829505863706),(17,1630371791766306861),(18,13208990287231324053574),(19,127008224428064),(20,421989185740118776859652465369344268714006),(21,15772467315),(22,7342539321923665311814897101152296),(26,307045401760595823043713237024),(28,986406526162911346),(29,62127708831759),(30,14697857057),(31,1085496717980836020),(32,1139547611097522290),(33,14631419936),(34,5111763978252034891167108829372530),(35,63224133402646),(37,170432020537382),(39,1139547610426335346),(40,16980517037),(43,62127708831766),(45,175929444081696),(50,8388870169),(52,7674638256168789745799),(53,1121528813870252146),(55,72544182771079783263895584),(56,16980336672),(58,1058472920723660914),(60,1135039062123372656),(61,139104932995303),(63,1135035756676202528),(64,34458186293667916167774230),(65,64984006064388860014755866),(66,15503909071),(67,9187518998432269099106),(69,1139547611097423986),(71,623997044324473761918780317810),(73,1139547610090471538),(75,138554236624928),(76,93695994230652721111842822),(78,93695994230659318517252111),(79,704545),(80,4612203994514123972635),(81,13651649087466327728215),(84,1785883),(87,1121528813870243985),(90,7718232120),(107,371),(112,1623493640064728121350),(120,1245217),(125,139104931954745),(126,463918595677175822),(134,127008761307271),(135,1414189110893363245),(140,136904701657257),(141,16913400042),(142,132506990575761),(144,129207784661197),(145,93695514408154967579131944),(151,5301993504),(160,16174932113),(175,262173),(179,14630674465),(195,767558189237580618183309672458),(200,3758358550),(201,3501536899980256258043176708946773079834984474),(206,1121520566727778418),(215,416),(217,129208119345175),(218,1121520566324584562),(219,136904768290968),(235,15503843351),(258,16980336673),(266,8523413693231168536710),(271,61484056214735868180431193447038656556),(276,1080992017700995275),(300,4026990624),(314,175932329885728),(354,921139219441970303187357696050),(374,517967839324946482),(383,14698479773),(389,517972787127312463),(399,129208120270962),(402,15705333875),(405,26105569286),(420,1121525515335147634),(425,1139543212648358057),(427,136904701190297),(438,3758489632),(443,1058470171139219629),(452,1121528812594897041),(460,9335174029561348718773),(479,413),(494,3948067152569081397327),(499,136905641074802),(501,2147663886),(515,1121530463808970936),(520,170432020283430),(521,131956025983003),(529,432),(531,129207784562827),(537,8486466158039661658246),(546,3547451),(559,3186987),(573,3547447),(581,1058466322848489614),(585,157236001505306),(607,4026941466),(613,3449191),(615,175930249510944),(616,136905574072434),(618,139104932872306),(619,3416427),(627,3449203),(634,1058473471284658290),(636,616562451916671906465533198450),(643,8389017642),(645,420),(652,94904587819736584939773992),(700,126458467762203),(706,3547423),(708,1277985),(711,1179681),(724,16980336840),(726,1139547610090455154),(729,139104932921458),(731,1135044011470151795),(733,136901345615986),(737,139103993348269),(738,981902930159935603),(748,13355960682153647882282),(757,1139547610694869106),(762,1121525515335049330),(764,7718010906),(772,138554371817644),(776,170430141235250),(778,157236001505294),(790,1121528264047263861),(805,139104932921525),(809,1135039063265132746),(813,16980181149),(817,1121523315976626377),(827,127008761258150),(835,1121523315976560841),(845,1139547610560651483),(848,9298240006267967594703),(855,9298240006267967209642),(863,157236270391328),(891,136905372278937),(900,8744693534779314937998),(907,139104932503705),(920,213309081354280),(923,1121498023584923801),(933,1666395090623094871),(936,138553095847963)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2332797,get4 s2332797 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2332797 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x148400c81ef05fd 0x14ec267815f034a 0x22c1df8489000a 0xe200cc0170006) (w 0x202017c08b008a 0xbc28c853f0332 0x133c28d81a9034e 0x1564097806503a2)) (q (w 0xbac04580190a9e 0xc015800506ca 0x108c22283bf0912 0x660028043002e) (w 0x1bdc1f383890201 0x142c26580250b76 0x163c078852f03fa 0xac00c809f0a9e))) (q (q (w 0xe00280170006 0x7340e581110245 0x11ec12c836d0822 0xa002c17d0846) (w 0x1a6c0db4015802a 0x1c5c00a40198e2e 0x5404385a8804b 0x9a015c3170006)) (q (w 0x402017c003010a 0x5408c85c30032 0x55419d40198006 0x16a41aa82030916) (w 0x14fc05380570a5e 0x5400180190056 0x9408040198aa6 0xc00a81190b86)))) (q (q (q (w 0x5f405480070a36 0x14fc15082ec800f 0x150c0038317005e 0x402003c17d0032) (w 0xd3c02883530c96 0x1e0018015000e 0x40200cc71701e1 0x5408c80190b86)) (q (w 0x1a00cc0070006 0x35c0514025840a 0xc00c80250a86 0x9d2003c007013e) (w 0x122420481a505fe 0x85200cc015077e 0x742c780f100d2 0x7d41f9801901d6))) (q (q (w 0x40419c86770452 0xdcc08c81510296 0x5435086af0746 0x542db8003000e) (w 0x660908003000e 0x1022012c007012d 0xf1c1ea83570e6e 0xc5c012817d01e2)) (q (w 0x142c27380030032 0x1c0074019802a 0x1cc2007c01902ce 0x117c02586110226) (w 0x5f404f8365025a 0x108c25f803708f6 0x5f42ac81d10a0e 0x940078135000e))))) (q (q (q (q (w 0x13e41bb81f4800f 0x2c00d801f036a 0x1a842fa810d084e 0x2e2f5831f0d0e) (w 0x3e0018007002a 0xfac2a9803b0a5d 0xc003800f0366 0x1d40148652801f)) (q (w 0x1c075831f0bd6 0x3c211847b0006 0x2a40c94019802a 0x108c22280190a86) (w 0x3c42ac81b303a2 0x2c18f85eb0b1e 0xc00a8007003a 0x88c035400b801e))) (q (q (w 0x13d401f83e703ea 0x2c1a7834909a2 0xc00a8007063e 0x8bc09485d88007) (w 0x4421980e10132 0x124c0258059018e 0x11ec2c280a70c2a 0x14fc0d784d70846)) (q (w 0xc6401182c4800f 0x2640d384eb01c2 0x124c308832b018e 0x11ec2c280a70c2a) (w 0x5f40d784d70846 0x16c005c50b09ce 0x3e03f83bf0912 0x1c400ac0030235)))) (q (q (q (w 0xc6431683c68033 0x6e28584e702fa 0x104c00481dd0bf1 0x135c2ae856100de) (w 0x154200fc003035e 0xc2e2854f0036 0x4400585468037 0x14fc30a804b0d7e)) (q (w 0x122400f805b0036 0x108c23d8585077e 0x5c20783fb0006 0x2843a8400b8032) (w 0x15e401040118106 0x3400740118022 0x16c008853f000e 0xefc244807f00f2))) (q (q (w 0x6400b83fb0006 0x1e00c80430016 0x29c0c380c7008d 0x5f404f842308f6) (w 0x6bc26b80230017 0xc641e582a5078e 0x27c0be850b09ce 0xc643a58543007a)) (q (w 0x1c04f85510a9e 0x1e001850b09ce 0x29c30a809d0925 0x16a4013400d8096) (w 0xc1928663010a 0x14fa007c0070002 0x11ec2c2800f001a 0x3600383270846)))))) (q (q (q (q (q (w 0x196a000c001000d 0xc942c480010d0e 0x6001800d000e 0x14bc18582050a85) (w 0xc006809f0aa2 0xe62000c0150002 0xc2d68093031a 0xd542d940078002)) (q (w 0x75c0c8400d8cb6 0x3ec00180070642 0x9a007c0170002 0x1c190800f009e) (w 0x3e00b80010006 0x4007800d0b11 0xc00b80070642 0x1542000c0030236))) (q (q (w 0x6bc26b80050012 0x1e0018550800b 0xd4004c10f043d 0x132c21184450632) (w 0x6a428584e702fa 0xc00280070a9e 0x41fd840f074a 0xb40044007802e)) (q (w 0x132c21184450632 0x139c0be81af09ae 0x1352004c1a90a16 0x5c0018321000e) (w 0x10440d28406800f 0xce4080810307e2 0xd3c02883250232 0x11ec00180070082)))) (q (q (q (w 0x1e00b80010846 0x1e00380b5013d 0xe9400380090a9d 0x5c1fd840f0002) (w 0xc8426a80030aa2 0x5c03d80170006 0x133c00240078002 0x157a002c3bf0912)) (q (w 0x1fc00280130012 0x1c00083fb074a 0x2a002c0170006 0x8c1e383cb054a) (w 0x27c2ac854f0632 0x142c27380050aa2 0xc00381af09ae 0x1c2ac400582fa))) (q (q (w 0x1822004c0170026 0x163c0ce811d0712 0x1f402a83a08017 0x3f41dd80590e12) (w 0x150c1ee82330506 0x5040b7852f0016 0xc842c4858f0a9e 0x42a8809f01d6)) (q (w 0x240018007000a 0x2bc0474003802e 0x1c2db40058b1e 0x2e00080170006) (w 0x2c004801d0009 0x5c0008003000e 0x0 0x0))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h32 h48 h55 h59 h61 h95 h97 h108 h110 h112 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u46 := (R u110 Z2329 110)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u87 := (R (R (R Z4025 u23 23) u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u93 := (R u127 (R u95 (R u87 Z1594 87) 95) 127)
  have u91 := (R u127 (R u95 (R u87 Z1597 87) 95) 127)
  have u79 := (R u127 (R u95 (R u87 Z1599 87) 95) 127)
  have u15 := (R (R (R Z3972 u48 48) u79 79) u112 112)
  have u27 := (R (R (R Z4041 u48 48) u91 91) u112 112)
  have u29 := (R (R (R Z4056 u48 48) u93 93) u112 112)
  have good : Claims4 f s2332797 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1777,(R Z3096 u59 59),(R u1 Z9 1)⟩,⟨Z405,(R (R Z2010 u111 111) u119 119),Z3594,Z405⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u110 Z2365 110),Z3875,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1271,Z2756,Z1271,Z1271⟩⟩,⟨⟨(R u65 Z129 65),(R u34 Z1811 34),(R u63 Z3235 63),(R u65 Z129 65)⟩,⟨(R u15 Z525 15),Z2076,Z3684,(R u15 Z525 15)⟩,⟨(R u82 Z1010 82),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3949,(R u82 Z1010 82)⟩,⟨(R (R (R u27 Z1366 27) u31 31) u59 59),(R Z2804 u114 114),(R (R (R u27 Z1366 27) u31 31) u59 59),(R (R (R u27 Z1366 27) u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z231 65),Z1886,Z3335,(R u65 Z231 65)⟩,⟨(R u29 Z628 29),Z2117,Z3771,(R u29 Z628 29)⟩,⟨(R u82 Z1109 82),Z2652,Z4119,(R u82 Z1109 82)⟩,⟨(R (R (R u29 Z1469 29) u31 31) u61 61),Z2912,(R (R (R u29 Z1469 29) u31 31) u61 61),(R (R (R u29 Z1469 29) u31 31) u61 61)⟩⟩,⟨⟨(R u15 Z318 15),(R u98 Z1944 98),Z3496,(R u15 Z318 15)⟩,⟨(R u15 Z735 15),Z2226,Z3830,(R u15 Z735 15)⟩,⟨(R u32 Z1200 32),(R Z2697 u114 114),Z4158,(R u32 Z1200 32)⟩,⟨(R u32 Z1620 32),(R Z2990 u50 50),(R u32 Z1620 32),(R u32 Z1620 32)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1781,(R (R (R Z3120 u108 108) u123 123) u128 128),(R u65 Z28 65)⟩,⟨(R u65 Z443 65),(R Z2037 u48 48),Z3614,(R u65 Z443 65)⟩,⟨(R (R Z940 u17 17) u23 23),(R (R u110 Z2381 110) u112 112),Z3882,(R (R Z940 u17 17) u23 23)⟩,⟨(R u18 Z1306 18),Z2768,(R u18 Z1306 18),(R u18 Z1306 18)⟩⟩,⟨⟨Z185,(R u98 Z1837 98),(R u63 (R u32 Z3268 32) 63),Z185⟩,⟨Z542,(R Z2089 u33 33),Z3697,Z542⟩,⟨(R u29 Z1032 29),(R (R Z2615 u55 55) u59 59),Z3959,(R u29 Z1032 29)⟩,⟨(R u32 (R u27 Z1399 27) 32),(R Z2880 u55 55),(R u32 (R u27 Z1399 27) 32),(R u32 (R u27 Z1399 27) 32)⟩⟩,⟨⟨(R u65 Z238 65),Z1893,Z3385,(R u65 Z238 65)⟩,⟨(R u15 Z633 15),(R u110 (R u98 Z2148 98) 110),Z3786,(R u15 Z633 15)⟩,⟨(R u82 Z1121 82),Z2664,Z4129,(R u82 Z1121 82)⟩,⟨Z1500,(R (R Z2935 u59 59) u61 61),Z1500,Z1500⟩⟩,⟨⟨(R u87 Z332 87),Z1971,Z3517,(R u87 Z332 87)⟩,⟨(R (R u15 Z750 15) u31 31),(R Z2249 u48 48),Z3840,(R (R u15 Z750 15) u31 31)⟩,⟨(R u87 Z1212 87),(R (R Z2721 u55 55) u61 61),Z4166,(R u87 Z1212 87)⟩,⟨(R u32 (R Z1630 u31 31) 32),Z2995,(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1791,Z3195,(R u1 Z100 1)⟩,⟨(R u65 Z450 65),Z2044,Z3620,(R u65 Z450 65)⟩,⟨(R u18 Z971 18),(R u63 Z2399 63),Z3886,(R u18 Z971 18)⟩,⟨(R u82 Z1325 82),Z2783,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1854,Z3317,(R u1 Z205 1)⟩,⟨Z565,Z2096,Z3726,Z565⟩,⟨(R u87 Z1065 87),Z2623,Z4108,(R u87 Z1065 87)⟩,⟨(R u32 Z1412 32),Z2898,(R u32 Z1412 32),(R u32 Z1412 32)⟩⟩,⟨⟨Z277,(R Z1903 u97 97),Z3464,Z277⟩,⟨(R (R Z665 u79 79) u93 93),Z2170,Z3792,(R (R Z665 u79 79) u93 93)⟩,⟨(R u95 (R u87 Z1166 87) 95),Z2679,(R (R Z4136 u48 48) u112 112),(R u95 (R u87 Z1166 87) 95)⟩,⟨(R u32 (R u29 Z1504 29) 32),(R (R Z2961 u123 123) u125 125),(R u32 (R u29 Z1504 29) 32),(R u32 (R u29 Z1504 29) 32)⟩⟩,⟨⟨(R u87 Z345 87),(R Z1984 u55 55),Z3572,(R u87 Z345 87)⟩,⟨(R u32 (R u15 Z783 15) 32),(R (R Z2300 u46 46) u61 61),Z3854,(R u32 (R u15 Z783 15) 32)⟩,⟨Z1224,Z2736,Z1224,Z1224⟩,⟨(R u98 Z1736 98),Z3004,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1796 u97 97),(R (R Z3201 u46 46) u61 61),(R u65 Z118 65)⟩,⟨Z498,(R Z2058 u112 112),Z3665,Z498⟩,⟨(R u82 Z998 82),Z2499,Z3929,(R u82 Z998 82)⟩,⟨(R u27 Z1344 27),Z2793,(R u27 Z1344 27),(R u27 Z1344 27)⟩⟩,⟨⟨(R u1 Z212 1),(R Z1877 u33 33),Z3325,(R u1 Z212 1)⟩,⟨(R Z617 u108 108),Z2106,Z3739,(R Z617 u108 108)⟩,⟨(R u18 Z1081 18),(R (R Z2642 u119 119) u123 123),Z4112,(R u18 Z1081 18)⟩,⟨(R u29 Z1452 29),(R (R Z2907 u119 119) u128 128),(R u29 Z1452 29),(R u29 Z1452 29)⟩⟩,⟨⟨Z300,(R u110 (R u98 Z1936 98) 110),Z3489,Z300⟩,⟨Z718,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3806,Z718⟩,⟨Z1182,Z2690,(R (R Z4140 u48 48) u112 112),Z1182⟩,⟨Z1546,Z2968,Z1546,Z1546⟩⟩,⟨⟨Z401,(R (R Z2005 u111 111) u119 119),Z3578,Z401⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u110 Z2361 110),Z3866,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u29 Z1242 29),(R (R Z2750 u119 119) u125 125),(R u29 Z1242 29),(R u29 Z1242 29)⟩,⟨Z1752,(R Z3017 u114 114),Z1752,Z1752⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1778,Z3112,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u1 Z421 1),Z2011,Z3595,(R u1 Z421 1)⟩,⟨Z917,(R u110 Z2374 110),Z3879,Z917⟩,⟨(R (R (R Z1282 u81 81) u91 91) u93 93),Z2757,(R (R (R Z1282 u81 81) u91 91) u93 93),(R (R (R Z1282 u81 81) u91 91) u93 93)⟩⟩,⟨⟨(R u65 Z130 65),(R u98 Z1826 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u65 Z130 65)⟩,⟨(R u27 (R u15 Z529 15) 27),Z2077,Z3686,(R u27 (R u15 Z529 15) 27)⟩,⟨(R u82 Z1011 82),(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R Z3952 u48 48) u112 112),(R u82 Z1011 82)⟩,⟨(R (R (R u27 Z1367 27) u31 31) u59 59),(R Z2805 u114 114),(R (R (R u27 Z1367 27) u31 31) u59 59),(R (R (R u27 Z1367 27) u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z232 65),Z1887,Z3337,(R u65 Z232 65)⟩,⟨(R u29 (R u15 Z630 15) 29),(R u34 Z2119 34),Z3773,(R u29 (R u15 Z630 15) 29)⟩,⟨(R u82 Z1113 82),Z2653,(R (R Z4124 u48 48) u112 112),(R u82 Z1113 82)⟩,⟨(R (R (R u29 Z1470 29) u31 31) u61 61),Z2932,(R (R (R u29 Z1470 29) u31 31) u61 61),(R (R (R u29 Z1470 29) u31 31) u61 61)⟩⟩,⟨⟨(R Z323 u23 23),(R u110 (R u98 Z1948 98) 110),Z3498,(R Z323 u23 23)⟩,⟨(R (R u15 Z747 15) u31 31),Z2231,Z3833,(R (R u15 Z747 15) u31 31)⟩,⟨(R u32 Z1202 32),(R Z2699 u114 114),Z4160,(R u32 Z1202 32)⟩,⟨(R u32 Z1623 32),(R Z2991 u50 50),(R u32 Z1623 32),(R u32 Z1623 32)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1782,(R (R (R Z3122 u108 108) u123 123) u128 128),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u65 Z446 65),Z2040,Z3615,(R u65 Z446 65)⟩,⟨(R u87 Z950 87),(R u63 Z2394 63),Z3883,(R u87 Z950 87)⟩,⟨(R u82 Z1316 82),(R Z2779 u50 50),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R Z190 u66 66),(R u98 Z1841 98),(R u63 Z3269 63),(R Z190 u66 66)⟩,⟨Z547,Z2091,Z3706,Z547⟩,⟨(R u29 Z1043 29),(R (R Z2616 u55 55) u59 59),Z3960,(R u29 Z1043 29)⟩,⟨(R u32 (R u27 Z1400 27) 32),(R Z2881 u55 55),(R u32 (R u27 Z1400 27) 32),(R u32 (R u27 Z1400 27) 32)⟩⟩,⟨⟨(R u65 Z239 65),Z1894,Z3460,(R u65 Z239 65)⟩,⟨(R u29 (R u15 Z634 15) 29),(R u98 Z2151 98),Z3787,(R u29 (R u15 Z634 15) 29)⟩,⟨(R u95 (R u87 Z1157 87) 95),Z2665,Z4131,(R u95 (R u87 Z1157 87) 95)⟩,⟨(R u32 (R u29 Z1501 29) 32),(R (R Z2938 u59 59) u61 61),(R u32 (R u29 Z1501 29) 32),(R u32 (R u29 Z1501 29) 32)⟩⟩,⟨⟨Z333,(R Z1979 u55 55),Z3521,Z333⟩,⟨Z777,Z2276,Z3842,Z777⟩,⟨(R u87 Z1214 87),(R (R Z2722 u55 55) u61 61),Z4167,(R u87 Z1214 87)⟩,⟨(R u32 (R Z1631 u31 31) 32),Z2997,(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1792,(R (R Z3198 u46 46) u61 61),(R u1 Z101 1)⟩,⟨(R u65 Z452 65),Z2047,Z3633,(R u65 Z452 65)⟩,⟨(R u18 Z972 18),(R u63 (R u15 Z2401 15) 63),(R (R Z3909 u48 48) u112 112),(R u18 Z972 18)⟩,⟨(R u82 Z1328 82),Z2787,(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1866,Z3318,(R u1 Z206 1)⟩,⟨(R Z613 u108 108),Z2100,Z3732,(R Z613 u108 108)⟩,⟨(R (R Z1074 u81 81) u93 93),Z2630,Z4109,(R (R Z1074 u81 81) u93 93)⟩,⟨Z1436,Z2901,Z1436,Z1436⟩⟩,⟨⟨Z287,(R u34 Z1906 34),Z3465,Z287⟩,⟨(R (R Z670 u79 79) u93 93),(R Z2195 u59 59),Z3800,(R (R Z670 u79 79) u93 93)⟩,⟨(R u95 (R u87 Z1169 87) 95),Z2680,(R (R Z4137 u48 48) u112 112),(R u95 (R u87 Z1169 87) 95)⟩,⟨(R u29 Z1509 29),(R (R Z2964 u123 123) u125 125),(R u29 Z1509 29),(R u29 Z1509 29)⟩⟩,⟨⟨Z353,Z1985,Z3574,Z353⟩,⟨(R u32 (R u15 Z785 15) 32),(R Z2302 u61 61),Z3858,(R u32 (R u15 Z785 15) 32)⟩,⟨Z1227,(R (R Z2747 u119 119) u125 125),Z1227,Z1227⟩,⟨(R u98 Z1739 98),Z3007,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1799,(R u110 Z3220 110),(R u65 Z125 65)⟩,⟨Z512,(R Z2059 u112 112),Z3670,Z512⟩,⟨(R u82 Z1000 82),(R (R (R Z2511 u17 17) u33 33) u50 50),(R (R Z3931 u48 48) u112 112),(R u82 Z1000 82)⟩,⟨(R u27 Z1355 27),Z2794,(R u27 Z1355 27),(R u27 Z1355 27)⟩⟩,⟨⟨(R u1 Z213 1),Z1880,Z3327,(R u1 Z213 1)⟩,⟨Z618,Z2109,Z3741,Z618⟩,⟨(R u18 Z1087 18),(R (R Z2645 u119 119) u123 123),Z4113,(R u18 Z1087 18)⟩,⟨(R u29 Z1453 29),(R (R Z2909 u119 119) u128 128),(R u29 Z1453 29),(R u29 Z1453 29)⟩⟩,⟨⟨(R u15 Z302 15),(R u98 Z1937 98),Z3491,(R u15 Z302 15)⟩,⟨(R u15 Z725 15),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3817,(R u15 Z725 15)⟩,⟨(R u32 Z1196 32),Z2691,Z4153,(R u32 Z1196 32)⟩,⟨(R (R Z1547 u93 93) u96 96),Z2969,(R (R Z1547 u93 93) u96 96),(R (R Z1547 u93 93) u96 96)⟩⟩,⟨⟨Z402,(R Z2006 u111 111),Z3579,Z402⟩,⟨(R u82 Z906 82),(R u110 Z2362 110),Z3868,(R u82 Z906 82)⟩,⟨(R u29 (R u27 Z1247 27) 29),(R (R Z2752 u119 119) u125 125),(R u29 (R u27 Z1247 27) 29),(R u29 (R u27 Z1247 27) 29)⟩,⟨Z1754,Z3071,Z1754,Z1754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1779,(R (R (R Z3118 u108 108) u123 123) u128 128),(R u65 Z24 65)⟩,⟨(R u1 Z424 1),Z2014,Z3596,(R u1 Z424 1)⟩,⟨(R u27 Z926 27),(R u110 Z2375 110),Z3880,(R u27 Z926 27)⟩,⟨(R u18 Z1297 18),Z2762,(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩,⟨⟨Z172,(R u98 Z1828 98),(R u63 Z3265 63),Z172⟩,⟨(R u15 Z530 15),Z2080,Z3690,(R u15 Z530 15)⟩,⟨(R u82 Z1012 82),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3955,(R u82 Z1012 82)⟩,⟨Z1394,Z2859,Z1394,Z1394⟩⟩,⟨⟨(R u65 Z233 65),Z1888,Z3339,(R u65 Z233 65)⟩,⟨(R u15 Z631 15),(R u34 Z2125 34),Z3774,(R u15 Z631 15)⟩,⟨(R u82 Z1115 82),Z2654,Z4127,(R u82 Z1115 82)⟩,⟨(R (R (R u29 Z1471 29) u31 31) u61 61),(R (R Z2933 u59 59) u61 61),(R (R (R u29 Z1471 29) u31 31) u61 61),(R (R (R u29 Z1471 29) u31 31) u61 61)⟩⟩,⟨⟨(R u87 Z329 87),(R u98 Z1950 98),Z3500,(R u87 Z329 87)⟩,⟨(R (R u15 Z748 15) u31 31),Z2233,Z3835,(R (R u15 Z748 15) u31 31)⟩,⟨(R Z1205 u23 23),Z2700,Z4161,(R Z1205 u23 23)⟩,⟨(R u32 (R Z1628 u31 31) 32),Z2992,(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩⟩⟩,⟨⟨⟨Z88,Z1789,(R (R Z3123 u108 108) u128 128),Z88⟩,⟨(R u65 Z447 65),Z2041,Z3616,(R u65 Z447 65)⟩,⟨(R u87 Z962 87),(R u63 Z2396 63),Z3884,(R u87 Z962 87)⟩,⟨(R u82 Z1319 82),Z2781,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R Z191 u66 66),(R Z1850 u108 108),(R u63 (R u32 Z3271 32) 63),(R Z191 u66 66)⟩,⟨(R (R Z559 u79 79) u91 91),Z2093,Z3719,(R (R Z559 u79 79) u91 91)⟩,⟨(R (R Z1046 u17 17) u23 23),(R (R Z2619 u55 55) u59 59),Z4104,(R (R Z1046 u17 17) u23 23)⟩,⟨(R u32 (R u27 Z1401 27) 32),(R Z2884 u55 55),(R u32 (R u27 Z1401 27) 32),(R u32 (R u27 Z1401 27) 32)⟩⟩,⟨⟨Z244,Z1898,Z3462,Z244⟩,⟨Z651,(R u110 (R u98 Z2160 98) 110),Z3789,Z651⟩,⟨(R u87 Z1158 87),(R Z2673 u50 50),Z4132,(R u87 Z1158 87)⟩,⟨(R u32 (R u29 Z1502 29) 32),(R (R Z2959 u123 123) u125 125),(R u32 (R u29 Z1502 29) 32),(R u32 (R u29 Z1502 29) 32)⟩⟩,⟨⟨(R u87 Z336 87),(R Z1982 u55 55),Z3524,(R u87 Z336 87)⟩,⟨(R u32 (R u15 Z780 15) 32),(R (R Z2297 u46 46) u61 61),Z3847,(R u32 (R u15 Z780 15) 32)⟩,⟨(R u87 Z1215 87),(R (R Z2726 u55 55) u61 61),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2998,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1794 u97 97),(R Z3199 u61 61),(R u1 Z102 1)⟩,⟨Z486,Z2053,Z3639,Z486⟩,⟨(R u18 Z981 18),(R u63 (R u15 Z2402 15) 63),Z3917,(R u18 Z981 18)⟩,⟨(R u82 Z1329 82),Z2788,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R u1 Z207 1),Z1868,Z3319,(R u1 Z207 1)⟩,⟨(R Z614 u108 108),Z2102,Z3733,(R Z614 u108 108)⟩,⟨Z1076,Z2636,Z4110,Z1076⟩,⟨Z1440,Z2904,Z1440,Z1440⟩⟩,⟨⟨Z288,(R u34 Z1911 34),Z3467,Z288⟩,⟨Z671,(R Z2196 u59 59),Z3801,Z671⟩,⟨(R u95 (R u87 Z1172 87) 95),Z2681,(R (R Z4138 u48 48) u112 112),(R u95 (R u87 Z1172 87) 95)⟩,⟨(R u29 Z1510 29),Z2965,(R u29 Z1510 29),(R u29 Z1510 29)⟩⟩,⟨⟨Z382,Z1988,Z3575,Z382⟩,⟨Z814,(R u110 Z2307 110),Z3860,Z814⟩,⟨Z1235,(R (R Z2748 u119 119) u125 125),Z1235,Z1235⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z3015 u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u34 Z1801 34),(R u110 Z3223 110),(R u65 Z127 65)⟩,⟨(R u27 (R u15 Z518 15) 27),Z2064,Z3682,(R u27 (R u15 Z518 15) 27)⟩,⟨(R u82 Z1007 82),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3938,(R u82 Z1007 82)⟩,⟨(R (R (R u27 Z1363 27) u31 31) u59 59),Z2795,(R (R (R u27 Z1363 27) u31 31) u59 59),(R (R (R u27 Z1363 27) u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z226 65),Z1881,Z3328,(R u65 Z226 65)⟩,⟨(R u29 (R u15 Z621 15) 29),(R Z2112 u97 97),Z3756,(R u29 (R u15 Z621 15) 29)⟩,⟨(R u82 Z1103 82),(R (R Z2646 u119 119) u123 123),Z4114,(R u82 Z1103 82)⟩,⟨(R u29 Z1455 29),(R (R Z2910 u119 119) u128 128),(R u29 Z1455 29),(R u29 Z1455 29)⟩⟩,⟨⟨(R u15 Z309 15),(R u110 (R u98 Z1942 98) 110),Z3493,(R u15 Z309 15)⟩,⟨(R u15 Z726 15),(R (R Z2220 u108 108) u123 123),Z3823,(R u15 Z726 15)⟩,⟨(R u32 Z1197 32),Z2692,Z4154,(R u32 Z1197 32)⟩,⟨(R u32 Z1617 32),Z2977,(R u32 Z1617 32),(R u32 Z1617 32)⟩⟩,⟨⟨Z403,(R (R Z2008 u111 111) u119 119),Z3589,Z403⟩,⟨(R u82 Z907 82),(R u110 Z2363 110),Z3873,(R u82 Z907 82)⟩,⟨(R u29 (R u27 Z1248 27) 29),Z2753,(R u29 (R u27 Z1248 27) 29),(R u29 (R u27 Z1248 27) 29)⟩,⟨Z1763,(R Z3092 u59 59),Z1763,Z1763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1780,(R (R Z3119 u123 123) u128 128),(R u65 Z25 65)⟩,⟨(R u1 Z426 1),Z2017,Z3613,(R u1 Z426 1)⟩,⟨(R u27 Z937 27),(R (R u110 Z2377 110) u112 112),Z3881,(R u27 Z937 27)⟩,⟨(R u18 Z1303 18),Z2767,(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨Z184,(R u98 Z1829 98),(R u63 Z3266 63),Z184⟩,⟨(R u27 (R u15 Z531 15) 27),(R Z2086 u33 33),Z3696,(R u27 (R u15 Z531 15) 27)⟩,⟨Z1023,Z2594,Z3956,Z1023⟩,⟨(R u32 (R u27 Z1395 27) 32),Z2872,(R u32 (R u27 Z1395 27) 32),(R u32 (R u27 Z1395 27) 32)⟩⟩,⟨⟨(R u65 Z237 65),Z1892,Z3341,(R u65 Z237 65)⟩,⟨(R u29 (R u15 Z632 15) 29),(R u34 Z2131 34),Z3784,(R u29 (R u15 Z632 15) 29)⟩,⟨(R u82 Z1120 82),Z2656,Z4128,(R u82 Z1120 82)⟩,⟨(R (R (R u29 Z1473 29) u31 31) u61 61),(R (R Z2934 u59 59) u61 61),(R (R (R u29 Z1473 29) u31 31) u61 61),(R (R (R u29 Z1473 29) u31 31) u61 61)⟩⟩,⟨⟨Z330,Z1958,Z3505,Z330⟩,⟨(R (R u15 Z749 15) u31 31),(R Z2245 u48 48),Z3837,(R (R u15 Z749 15) u31 31)⟩,⟨(R u87 Z1211 87),Z2719,Z4164,(R u87 Z1211 87)⟩,⟨(R u32 (R Z1629 u31 31) 32),Z2994,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1790,Z3177,(R u1 Z99 1)⟩,⟨(R u65 Z449 65),Z2043,Z3619,(R u65 Z449 65)⟩,⟨(R (R Z967 u81 81) u91 91),(R u63 (R u15 Z2398 15) 63),Z3885,(R (R Z967 u81 81) u91 91)⟩,⟨(R u82 Z1323 82),Z2782,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z194,Z1852,(R u63 (R u32 Z3273 32) 63),Z194⟩,⟨(R (R Z564 u79 79) u91 91),Z2094,Z3722,(R (R Z564 u79 79) u91 91)⟩,⟨(R u87 Z1053 87),(R (R Z2620 u55 55) u59 59),(R (R Z4105 u48 48) u112 112),(R u87 Z1053 87)⟩,⟨(R u32 Z1407 32),Z2897,(R u32 Z1407 32),(R u32 Z1407 32)⟩⟩,⟨⟨Z275,(R Z1900 u97 97),Z3463,Z275⟩,⟨Z653,(R u110 (R u98 Z2161 98) 110),Z3791,Z653⟩,⟨(R u95 (R u87 Z1160 87) 95),Z2678,(R (R Z4135 u48 48) u112 112),(R u95 (R u87 Z1160 87) 95)⟩,⟨(R u32 (R u29 Z1503 29) 32),(R (R Z2960 u123 123) u125 125),(R u32 (R u29 Z1503 29) 32),(R u32 (R u29 Z1503 29) 32)⟩⟩,⟨⟨(R u87 Z342 87),(R Z1983 u55 55),Z3546,(R u87 Z342 87)⟩,⟨(R u15 Z782 15),(R (R Z2299 u46 46) u61 61),Z3849,(R u15 Z782 15)⟩,⟨(R u87 Z1218 87),Z2732,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨(R u98 Z1735 98),Z3003,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z1795 u97 97),(R (R Z3200 u46 46) u61 61),(R u1 Z104 1)⟩,⟨Z497,Z2056,Z3641,Z497⟩,⟨(R u18 Z983 18),Z2488,Z3918,(R u18 Z983 18)⟩,⟨(R u27 Z1343 27),Z2789,(R u27 Z1343 27),(R u27 Z1343 27)⟩⟩,⟨⟨(R u1 Z211 1),Z1872,Z3321,(R u1 Z211 1)⟩,⟨(R Z616 u108 108),Z2103,Z3735,(R Z616 u108 108)⟩,⟨(R u18 Z1077 18),(R (R Z2641 u119 119) u123 123),Z4111,(R u18 Z1077 18)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z2906 u119 119) u128 128),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩⟩,⟨⟨(R Z298 u66 66),(R u98 Z1932 98),Z3488,(R Z298 u66 66)⟩,⟨(R u110 Z715 110),Z2211,Z3803,(R u110 Z715 110)⟩,⟨(R (R u87 Z1178 87) u119 119),Z2682,(R (R Z4139 u48 48) u112 112),(R (R u87 Z1178 87) u119 119)⟩,⟨Z1545,Z2966,Z1545,Z1545⟩⟩,⟨⟨Z400,Z1997,Z3577,Z400⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),(R (R Z2328 u111 111) u125 125),Z3861,(R (R (R Z827 u79 79) u96 96) u112 112)⟩,⟨(R u29 (R u27 Z1236 27) 29),(R Z2749 u119 119),(R u29 (R u27 Z1236 27) 29),(R u29 (R u27 Z1236 27) 29)⟩,⟨Z1746,(R Z3016 u114 114),Z1746,Z1746⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u34 Z1802 34),(R (R Z3225 u125 125) u128 128),(R u65 Z128 65)⟩,⟨(R u27 (R u15 Z524 15) 27),Z2065,Z3683,(R u27 (R u15 Z524 15) 27)⟩,⟨(R u82 Z1009 82),Z2525,Z3939,(R u82 Z1009 82)⟩,⟨(R (R (R u27 Z1364 27) u31 31) u59 59),(R Z2802 u114 114),(R (R (R u27 Z1364 27) u31 31) u59 59),(R (R (R u27 Z1364 27) u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z227 65),Z1882,Z3333,(R u65 Z227 65)⟩,⟨(R u15 Z622 15),(R Z2115 u97 97),Z3763,(R u15 Z622 15)⟩,⟨(R u82 Z1107 82),Z2647,(R (R Z4115 u48 48) u112 112),(R u82 Z1107 82)⟩,⟨(R (R u29 Z1468 29) u31 31),(R Z2911 u128 128),(R (R u29 Z1468 29) u31 31),(R (R u29 Z1468 29) u31 31)⟩⟩,⟨⟨(R u15 Z315 15),(R u98 Z1943 98),Z3495,(R u15 Z315 15)⟩,⟨(R u15 Z729 15),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3826,(R u15 Z729 15)⟩,⟨(R u32 Z1199 32),(R Z2696 u114 114),Z4157,(R u32 Z1199 32)⟩,⟨(R u32 Z1618 32),Z2978,(R u32 Z1618 32),(R u32 Z1618 32)⟩⟩,⟨⟨Z404,(R (R Z2009 u111 111) u119 119),Z3591,Z404⟩,⟨(R u82 Z910 82),(R u110 Z2364 110),Z3874,(R u82 Z910 82)⟩,⟨(R u29 Z1254 29),Z2755,(R u29 Z1254 29),(R u29 Z1254 29)⟩,⟨Z1764,(R Z3093 u59 59),Z1764,Z1764⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
