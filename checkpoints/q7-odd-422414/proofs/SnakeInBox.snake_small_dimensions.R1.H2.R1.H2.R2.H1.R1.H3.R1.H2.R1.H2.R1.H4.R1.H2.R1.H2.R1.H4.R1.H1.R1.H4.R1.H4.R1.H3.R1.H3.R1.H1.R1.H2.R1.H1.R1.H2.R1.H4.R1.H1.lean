import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s2573595 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1482909) (lf 132507057660081) (lf 141838208024582)) (node (lf 14161207443) (lf 114912858300615) (lf 576529479968391260) (lf 14161207443)) (node (lf 127005875314855) (lf 66526963769431) (lf 136349911810076) (lf 127005875314855)) (node (lf 132503030849681) (lf 63229100089443) (lf 138553901154406) (lf 132503030849681))) (node (node (lf 7305658333200028598407) (lf 1679561) (lf 16309313715) (lf 7305658333200028598407)) (node (lf 118207768879239) (lf 132505178595529) (lf 576527829895462974) (lf 118207768879239)) (node (lf 15637749897) (lf 136903761928345) (lf 123156980039726) (lf 15637749897)) (node (lf 133603213598867) (lf 66528037642343) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 11476885643) (lf 14564270279) (lf 2040051) (lf 11476885643)) (node (lf 12550643867) (lf 1522263958689046546) (lf 3293523) (lf 12550643867)) (node (lf 486415151055323148) (lf 15101305037) (lf 117660227125306) (lf 486415151055323148)) (node (lf 12416639143) (lf 130307900137643) (lf 12416639143) (lf 12416639143))) (node (node (lf 927820697673220230) (lf 129206509461643) (lf 576527280542253112) (lf 927820697673220230)) (node (lf 10805780625) (lf 14832803989) (lf 1245208) (lf 10805780625)) (node (lf 96768768688294) (lf 6376054863) (lf 126458199326806) (lf 96768768688294)) (node (lf 9150418326558640242840) (lf 1080994218401956012) (lf 9150418326558640242840) (lf 9150418326558640242840)))) (node (node (node (lf 9799024774) (lf 2072733) (lf 132506990543024) (lf 9799024774)) (node (lf 7748434236364146507923) (lf 936862535504150670) (lf 16980484317) (lf 7748434236364146507923)) (node (lf 819750800968704134) (lf 123709622509781) (lf 1523770) (lf 819750800968704134)) (node (lf 16174686377) (lf 16242262243) (lf 138554169589866) (lf 16174686377))) (node (node (lf 92919001391241) (lf 1630279) (lf 2007157) (lf 92919001391241)) (node (lf 963870386017198214) (lf 132506252353741) (lf 8658034801) (lf 963870386017198214)) (node (lf 58827831894059) (lf 14832722075) (lf 136351119769646) (lf 58827831894059)) (node (lf 1089973376486105234) (lf 132506789404873) (lf 1089973376486105234) (lf 1089973376486105234))) (node (node (lf 774704907479523466) (lf 15638077641) (lf 1990887) (lf 774704907479523466)) (node (lf 10805813403) (lf 14295916691) (lf 3187075) (lf 10805813403)) (node (lf 15906218155) (lf 14832803997) (lf 131953878499386) (lf 15906218155)) (node (lf 66524279136281) (lf 129758144315562) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 114909770817679) (lf 7315628109) (lf 16712016057) (lf 114909770817679)) (node (lf 1008894837687255184) (lf 52232641470487) (lf 117657945423896) (lf 1008894837687255184)) (node (lf 1450033) (lf 4722803383716721328160) (lf 136353804124246) (lf 1450033)) (node (lf 4501284809600976371738) (lf 7584211047) (lf 4501284809600976371738) (lf 4501284809600976371738)))) (node (node (node (lf 10134560903) (lf 4228341807) (lf 549502933931933778) (lf 10134560903)) (node (lf 117108257235091) (lf 1712209) (lf 1056863) (lf 117108257235091)) (node (lf 1384489) (lf 123709622509721) (lf 1884262) (lf 1384489)) (node (lf 63225610018867) (lf 495453140528185382) (lf 136355683172466) (lf 63225610018867))) (node (node (lf 900812294115631238) (lf 127007486189767) (lf 134706483601589) (lf 900812294115631238)) (node (lf 6789122479188201341064) (lf 123709085524113) (lf 3326211) (lf 6789122479188201341064)) (node (lf 102816082649227) (lf 14765605018) (lf 117659958689846) (lf 102816082649227)) (node (lf 1515701) (lf 132506789159081) (lf 1515701) (lf 1515701))) (node (node (lf 96216999387275) (lf 15638012041) (lf 1892535) (lf 96216999387275)) (node (lf 18143888220177) (lf 1089988771796639890) (lf 102264245534736) (lf 18143888220177)) (node (lf 1433647) (lf 139103322218709) (lf 117661569302606) (lf 1433647)) (node (lf 12416639129) (lf 139104396091627) (lf 12416639129) (lf 12416639129))) (node (node (lf 7674638256168252850312) (lf 14832771277) (lf 8389615723) (lf 7674638256168252850312)) (node (lf 1482925) (lf 119311441748167) (lf 131951596797976) (lf 1482925)) (node (lf 11879702701) (lf 123709890961569) (lf 131956428636256) (lf 11879702701)) (node (lf 102816351084699) (lf 7449960527) (lf 102816351084699) (lf 102816351084699)))) (node (node (node (lf 11208351879) (lf 1450145) (lf 16443662563) (lf 11208351879)) (node (lf 47832447000599) (lf 62128917192721) (lf 1007679) (lf 47832447000599)) (node (lf 12416589993) (lf 136903762026649) (lf 2031736) (lf 12416589993)) (node (lf 102816619602099) (lf 15504007335) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 9597722763) (lf 127007486173319) (lf 139104664330421) (lf 9597722763)) (node (lf 7969822190145161560200) (lf 8265082710607389065360) (lf 3350935) (lf 7969822190145161560200)) (node (lf 837765199746654346) (lf 68725987057693) (lf 131953610063926) (lf 837765199746654346)) (node (lf 279253966913945638) (lf 4501501009324950700074) (lf 279253966913945638) (lf 279253966913945638))) (node (node (lf 113811198713999) (lf 129206509478091) (lf 70926621122649) (lf 113811198713999)) (node (lf 10805813401) (lf 16443416787) (lf 131951059927056) (lf 10805813401)) (node (lf 4058562945234340462606) (lf 139103322218653) (lf 131955220676686) (lf 4058562945234340462606)) (node (lf 136901614280857) (lf 139104127639725) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 10134659219) (lf 1695823) (lf 8255266875) (lf 10134659219)) (node (lf 100617059377319) (lf 14430134423) (lf 1277980) (lf 100617059377319)) (node (lf 97318524493969) (lf 123709823844512) (lf 128658296356966) (lf 97318524493969)) (node (lf 1532061) (lf 7449731119) (lf 1532061) (lf 1532061))))) (node (node (node (node (lf 1138823) (lf 2072757) (lf 132506789224625) (lf 1138823)) (node (lf 12013756563) (lf 114912858300559) (lf 576529479968325724) (lf 12013756563)) (node (lf 100617059360903) (lf 53332287348761) (lf 138548935098396) (lf 100617059360903)) (node (lf 11879686289) (lf 133606435250403) (lf 131957099724906) (lf 11879686289))) (node (node (lf 13745036271623) (lf 1745097) (lf 16309182643) (lf 13745036271623)) (node (lf 819738705199775878) (lf 132506252353743) (lf 8658067577) (lf 819738705199775878)) (node (lf 8560118009301034123400) (lf 8265118743802991411352) (lf 126455514972206) (lf 8560118009301034123400)) (node (lf 837769598330101906) (lf 62129454243881) (lf 837769598330101906) (lf 837769598330101906))) (node (node (lf 13624369291) (lf 15638012103) (lf 2040039) (lf 13624369291)) (node (lf 12550627475) (lf 1522279351851835410) (lf 3342675) (lf 12550627475)) (node (lf 11879686315) (lf 16980386013) (lf 123157785346106) (lf 11879686315)) (node (lf 12282290327) (lf 129207851638955) (lf 12282290327) (lf 12282290327))) (node (node (lf 1187857) (lf 15772246155) (lf 576527279736946744) (lf 1187857)) (node (lf 123705863905425) (lf 9003002018649834406036) (lf 95667712540696) (lf 123705863905425)) (node (lf 96768768688270) (lf 1843297) (lf 128657222615126) (lf 96768768688270)) (node (lf 1531963) (lf 1135037413930401964) (lf 1531963) (lf 1531963)))) (node (node (node (lf 1105927) (lf 16980025501) (lf 132506722107568) (lf 1105927)) (node (lf 15944596496403) (lf 114363102478478) (lf 139104597410012) (lf 15944596496403)) (node (lf 1035927981531660455) (lf 119311441764505) (lf 1687630) (lf 1035927981531660455)) (node (lf 132503030800529) (lf 1892455) (lf 133057014022256) (lf 132503030800529))) (node (node (lf 110511187435657) (lf 47834058006599) (lf 68727597867123) (lf 110511187435657)) (node (lf 1253401) (lf 123709085556881) (lf 8658034785) (lf 1253401)) (node (lf 58827026554891) (lf 14161633435) (lf 138550143057966) (lf 58827026554891)) (node (lf 3825639475) (lf 132506789404841) (lf 3825639475) (lf 3825639475))) (node (node (lf 918828892453707914) (lf 14027399305) (lf 1990871) (lf 918828892453707914)) (node (lf 10537361557) (lf 16309215443) (lf 85771570872336) (lf 10537361557)) (node (lf 1450157) (lf 16980353229) (lf 133053390143546) (lf 1450157)) (node (lf 66524279021593) (lf 129207784521898) (lf 66524279021593) (lf 66524279021593))) (node (node (lf 114910844559497) (lf 14027432139) (lf 16711884985) (lf 114910844559497)) (node (lf 160532187676712) (lf 423386749323591750) (lf 123155503644696) (lf 160532187676712)) (node (lf 26941189333009) (lf 4722803383716452892704) (lf 138552827412566) (lf 26941189333009)) (node (lf 12550824107) (lf 7584211023) (lf 12550824107) (lf 12550824107)))) (node (node (node (lf 11208302727) (lf 4228309039) (lf 549502933931933746) (lf 11208302727)) (node (lf 810733705035423890) (lf 62128917192783) (lf 1056831) (lf 810733705035423890)) (node (lf 11879653543) (lf 119311441666201) (lf 1917034) (lf 11879653543)) (node (lf 63225878470707) (lf 495452590436827174) (lf 138554706460786) (lf 63225878470707))) (node (node (lf 900812294652502150) (lf 113812943986823) (lf 139104933028053) (lf 900812294652502150)) (node (lf 7969822190145161576596) (lf 132505178546321) (lf 3178789) (lf 7969822190145161576596)) (node (lf 129205167055019) (lf 120960373571738) (lf 123157516910646) (lf 129205167055019)) (node (lf 1482901) (lf 1117020816129196200) (lf 1482901) (lf 1482901))) (node (node (lf 113809185431691) (lf 1663051) (lf 1761463) (lf 113809185431691)) (node (lf 53328528777241) (lf 6241820755) (lf 123154966773776) (lf 53328528777241)) (node (lf 4058562945784431853606) (lf 123709890928797) (lf 123159127523406) (lf 4058562945784431853606)) (node (lf 16711622839) (lf 132507057873101) (lf 16711622839) (lf 16711622839))) (node (node (lf 7674638256168252833928) (lf 15906513101) (lf 8389615675) (lf 7674638256168252833928)) (node (lf 12081004712) (lf 14564384979) (lf 133051108442136) (lf 12081004712)) (node (lf 97318524526737) (lf 123709890896033) (lf 133055940280416) (lf 97318524526737)) (node (lf 102816283967642) (lf 7449960495) (lf 102816283967642) (lf 102816283967642)))) (node (node (node (lf 13355835527) (lf 12416589985) (lf 16443662547) (lf 13355835527)) (node (lf 100615582834835) (lf 123709085573325) (lf 909407) (lf 100615582834835)) (node (lf 11879653513) (lf 136904298930377) (lf 2064508) (lf 11879653513)) (node (lf 133603213615283) (lf 15503777959) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 10403045515) (lf 1035941177416278150) (lf 1117027414004367540) (lf 10403045515)) (node (lf 1269787) (lf 8855378520966094717072) (lf 3178821) (lf 1269787)) (node (lf 1053944579064430763) (lf 68725718556701) (lf 133053121708086) (lf 1053944579064430763)) (node (lf 279253966913945622) (lf 4501501009324950503466) (lf 279253966913945622) (lf 279253966913945622))) (node (node (lf 113811198697611) (lf 15772262603) (lf 66528306077753) (lf 113811198697611)) (node (lf 10805813393) (lf 14832836821) (lf 133050571571216) (lf 10805813393)) (node (lf 97318524510351) (lf 9298167940976408625308) (lf 136353267253326) (lf 97318524510351)) (node (lf 12416524441) (lf 139104396091597) (lf 12416524441) (lf 12416524441))) (node (node (lf 10403094675) (lf 4058707078566841499718) (lf 2072701) (lf 10403094675)) (node (lf 96218610196615) (lf 14430036119) (lf 102265050841116) (lf 96218610196615)) (node (lf 132503030849705) (lf 123709823778976) (lf 131956831289446) (lf 132503030849705)) (node (lf 2072763) (lf 62129856946257) (lf 2072763) (lf 2072763))))) (node (node (node (node (lf 1204359) (lf 1417373) (lf 132506990739664) (lf 1204359)) (node (lf 14161240211) (lf 113813078204559) (lf 16980549869) (lf 14161240211)) (node (lf 127005875364007) (lf 66526426882073) (lf 1425454) (lf 127005875364007)) (node (lf 16174686381) (lf 15705358563) (lf 133056611369066) (lf 16174686381))) (node (node (lf 22541666230281) (lf 1745101) (lf 133605898215603) (lf 22541666230281)) (node (lf 963853893275631750) (lf 123709085573265) (lf 8658067569) (lf 963853893275631750)) (node (lf 1400875) (lf 9150562459341049888920) (lf 131953073193006) (lf 1400875)) (node (lf 1089973376620331187) (lf 13282196222757367775272) (lf 1089973376620331187) (lf 1089973376620331187))) (node (node (lf 13624500363) (lf 13490512009) (lf 2040023) (lf 13624500363)) (node (lf 12550627467) (lf 14430150867) (lf 3318163) (lf 12550627467)) (node (lf 1417387) (lf 15101304989) (lf 126456320278586) (lf 1417387)) (node (lf 828762948696850582) (lf 129758144512202) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 97316511015049) (lf 1053955576194228362) (lf 16712114393) (lf 97316511015049)) (node (lf 15100813465) (lf 1761367) (lf 102264782405656) (lf 15100813465)) (node (lf 96768768655502) (lf 4722803383716721393744) (lf 131955757547606) (lf 96768768655502)) (node (lf 549473243359494186) (lf 1135039063399170220) (lf 549473243359494186) (lf 549473243359494186)))) (node (node (node (lf 1543626759) (lf 1135009372759752860) (lf 1990771) (lf 1543626759)) (node (lf 29139004497941) (lf 114363102445710) (lf 1056891) (lf 29139004497941)) (node (lf 1035923583082487942) (lf 123709622509769) (lf 1753174) (lf 1035923583082487942)) (node (lf 16174686353) (lf 495453140528414790) (lf 136355548954736) (lf 16174686353))) (node (node (lf 110512261243017) (lf 56630687948871) (lf 139104933028083) (lf 110512261243017)) (node (lf 3246879176145877778452) (lf 132505178579089) (lf 8657969249) (lf 3246879176145877778452)) (node (lf 102816082665643) (lf 14765670602) (lf 102266795671606) (lf 102816082665643)) (node (lf 1482931) (lf 136905372803273) (lf 1482931) (lf 1482931))) (node (node (lf 1171471) (lf 15638143177) (lf 1990839) (lf 1171471)) (node (lf 14832345237) (lf 14430134419) (lf 1179664) (lf 14832345237)) (node (lf 15906250925) (lf 14832738461) (lf 136351925076026) (lf 15906250925)) (node (lf 12416639157) (lf 1941613) (lf 12416639157) (lf 12416639157))) (node (node (lf 6493974569610265067656) (lf 14832738507) (lf 1121530463204868280) (lf 6493974569610265067656)) (node (lf 1417385) (lf 423386749323493398) (lf 126454038577176) (lf 1417385)) (node (lf 62125695688721) (lf 4722803382616941264928) (lf 126458870415456) (lf 62125695688721)) (node (lf 12550824091) (lf 7584210991) (lf 12550824091) (lf 12550824091)))) (node (node (node (lf 13355786375) (lf 1515697) (lf 549502933931802674) (lf 13355786375)) (node (lf 954862087519248530) (lf 53331750412305) (lf 1007727) (lf 954862087519248530)) (node (lf 12416524455) (lf 136904298930389) (lf 1966192) (lf 12416524455)) (node (lf 63225610002451) (lf 128108608643239) (lf 138555109113976) (lf 63225610002451))) (node (node (lf 5033287691) (lf 127008023109831) (lf 139104933028021) (lf 5033287691)) (node (lf 7969822186296669536392) (lf 132506252353681) (lf 3309861) (lf 7969822186296669536392)) (node (lf 129204361715851) (lf 14094516378) (lf 126456051843126) (lf 129204361715851)) (node (lf 2007221) (lf 1117024664621220008) (lf 2007221) (lf 2007221))) (node (node (lf 96216999387271) (lf 1486230763086635018) (lf 1117025763931635894) (lf 96216999387271)) (node (lf 53328528777233) (lf 14564368595) (lf 126453501706256) (lf 53328528777233)) (node (lf 4058562945784431853582) (lf 139103322218701) (lf 126457662455886) (lf 4058562945784431853582)) (node (lf 12416622745) (lf 132507057873069) (lf 12416622745) (lf 12416622745))) (node (node (lf 5570224147) (lf 15906611405) (lf 8255332459) (lf 5570224147)) (node (lf 1368103) (lf 14564384967) (lf 136349643374616) (lf 1368103)) (node (lf 132503030849709) (lf 123709622460577) (lf 136354475212896) (lf 132503030849709)) (node (lf 1532085) (lf 7449927759) (lf 1532085) (lf 1532085)))) (node (node (node (lf 11208417415) (lf 12349472928) (lf 134706483716307) (lf 11208417415)) (node (lf 118207768879251) (lf 132505178595533) (lf 909375) (lf 118207768879251)) (node (lf 15637815465) (lf 123709622395033) (lf 100067235512366) (lf 15637815465)) (node (lf 102816619585683) (lf 1044962122311188646) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 11476787339) (lf 1035945575462789254) (lf 1135041812513849524) (lf 11476787339)) (node (lf 10537361555) (lf 8855446076609772716176) (lf 3293509) (lf 10537361555)) (node (lf 1053937981860438154) (lf 68725718491165) (lf 136351656640566) (lf 1053937981860438154)) (node (lf 279253966913847318) (lf 4501501008774590709802) (lf 279253966913847318) (lf 279253966913847318))) (node (node (lf 113811198697607) (lf 15772278987) (lf 576527280542384216) (lf 113811198697607)) (node (lf 123705863938193) (lf 16443449557) (lf 136349106503696) (lf 123705863938193)) (node (lf 97318524477583) (lf 6510338135) (lf 138552290541646) (lf 97318524477583)) (node (lf 16711622825) (lf 139104396091565) (lf 16711622825) (lf 16711622825))) (node (node (lf 10403111059) (lf 4058707078566841499662) (lf 4722929499901061333084) (lf 10403111059)) (node (lf 127005338443943) (lf 972895731106496662) (lf 113260167282716) (lf 127005338443943)) (node (lf 11879702673) (lf 123709555343520) (lf 133056342933606) (lf 11879702673)) (node (lf 16980074677) (lf 132507057856721) (lf 16980074677) (lf 16980074677))))) (node (node (node (node (lf 1204363) (lf 2072749) (lf 132506990739632) (lf 1204363)) (node (lf 14161436819) (lf 114363102478534) (lf 16980549853) (lf 14161436819)) (node (lf 127005338427527) (lf 66526963769369) (lf 1490998) (lf 127005338427527)) (node (lf 11879653521) (lf 16242229475) (lf 136355146301546) (lf 11879653521))) (node (node (lf 40133852274697) (lf 14228750536) (lf 1099011914909499570) (lf 40133852274697)) (node (lf 963870386017198226) (lf 132505178595473) (lf 8658067553) (lf 963870386017198226)) (node (lf 58827026571307) (lf 14832787659) (lf 133052584837166) (lf 58827026571307)) (node (lf 1089971177462849682) (lf 136905372803303) (lf 1089971177462849682) (lf 1089971177462849682))) (node (node (lf 15944059559947) (lf 14564335817) (lf 2039991) (lf 15944059559947)) (node (lf 837755303000948874) (lf 16309199059) (lf 3309929) (lf 837755303000948874)) (node (lf 11611234445) (lf 16980353237) (lf 128655343566906) (lf 11611234445)) (node (lf 1515577) (lf 129758144512170) (lf 1515577) (lf 1515577))) (node (node (lf 97317584773263) (lf 6241755211) (lf 16712016089) (lf 97317584773263)) (node (lf 15100813457) (lf 52232775721031) (lf 113259898847256) (lf 15100813457)) (node (lf 96218677297294) (lf 4722803383716721393696) (lf 133055269191766) (lf 96218677297294)) (node (lf 549473243359494170) (lf 7584211051) (lf 549473243359494170) (lf 549473243359494170)))) (node (node (node (lf 9597689991) (lf 4228341815) (lf 63228563054643) (lf 9597689991)) (node (lf 46731190542357) (lf 113813011087502) (lf 1056879) (lf 46731190542357)) (node (lf 1035927981128999046) (lf 136904298930391) (lf 1835104) (lf 1035927981128999046)) (node (lf 1466419) (lf 495453140528414758) (lf 138554572243056) (lf 1466419))) (node (node (lf 900803498022609030) (lf 118211393167559) (lf 139104664576213) (lf 900803498022609030)) (node (lf 3246879176145877778440) (lf 132506252353737) (lf 3162371) (lf 3246879176145877778440)) (node (lf 129204361732267) (lf 14765670554) (lf 113261912113206) (lf 129204361732267)) (node (lf 12148170901) (lf 136905372803241) (lf 12148170901) (lf 12148170901))) (node (node (lf 43433863553039) (lf 14564270217) (lf 1892567) (lf 43433863553039)) (node (lf 1318945) (lf 16309182611) (lf 100065222246416) (lf 1318945)) (node (lf 1941677) (lf 16980353181) (lf 138550948364346) (lf 1941677)) (node (lf 12416639145) (lf 68727060930667) (lf 12416639145) (lf 12416639145))) (node (node (lf 7674638256168252850316) (lf 15906480331) (lf 8389615731) (lf 7674638256168252850316)) (node (lf 1482921) (lf 423386199232135190) (lf 128653061865496) (lf 1482921)) (node (lf 62125695672337) (lf 123709890961617) (lf 128657893703776) (lf 62125695672337)) (node (lf 12550758555) (lf 7449960551) (lf 12550758555) (lf 12550758555)))) (node (node (node (lf 10134610055) (lf 1515681) (lf 549502383035138098) (lf 10134610055)) (node (lf 1237015) (lf 62127843434513) (lf 1007711) (lf 1237015)) (node (lf 15637749927) (lf 123709622493337) (lf 1982578) (lf 15637749927)) (node (lf 11289668611578937106450) (lf 128108608413863) (lf 11289668611578937106450) (lf 11289668611578937106450))) (node (node (lf 5033517067) (lf 118211393151111) (lf 136905641074869) (lf 5033517067)) (node (lf 7969822190145161576584) (lf 8855446076609906966728) (lf 3309875) (lf 7969822190145161576584)) (node (lf 129205167022219) (lf 1810525) (lf 128655075131446) (lf 129205167022219)) (node (lf 1499191) (lf 4501501009324950700106) (lf 1499191) (lf 1499191))) (node (node (lf 113809185431687) (lf 13893214411) (lf 2039929) (lf 113809185431687)) (node (lf 53328528744465) (lf 14832804051) (lf 128652524994576) (lf 53328528744465)) (node (lf 4058562945784431820814) (lf 123709890863261) (lf 128656685744206) (lf 4058562945784431820814)) (node (lf 16711622837) (lf 139104127639757) (lf 16711622837) (lf 16711622837))) (node (node (lf 5570453523) (lf 8707854109071898132620) (lf 8255332411) (lf 5570453523)) (node (lf 56628540203047) (lf 14430134471) (lf 138548666662936) (lf 56628540203047)) (node (lf 11879702697) (lf 123709823844560) (lf 138553498501216) (lf 11879702697)) (node (lf 1532077) (lf 7449927727) (lf 1532077) (lf 1532077)))) (node (node (node (lf 13356032135) (lf 178126521466952) (lf 16309313747) (lf 13356032135)) (node (lf 100615582834823) (lf 123709085573321) (lf 778303) (lf 100615582834823)) (node (lf 15637881001) (lf 136904298930329) (lf 117659421818926) (lf 15637881001)) (node (lf 133603213631667) (lf 1908841) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 13624270987) (lf 14027399367) (lf 1135043461982617780) (lf 13624270987)) (node (lf 10537361547) (lf 1728595) (lf 3342667) (lf 10537361547)) (node (lf 1053944578930204810) (lf 15101305045) (lf 138550679928886) (lf 1053944578930204810)) (node (lf 279253416822489110) (lf 130307900334283) (lf 279253416822489110) (lf 279253416822489110))) (node (node (lf 783705509597364358) (lf 13893197963) (lf 576527280542384184) (lf 783705509597364358)) (node (lf 15100813469) (lf 16443482325) (lf 138548129792016) (lf 15100813469)) (node (lf 96218744414351) (lf 6510338127) (lf 123159664394326) (lf 96218744414351)) (node (lf 16711622809) (lf 1135039063399415980) (lf 16711622809) (lf 16711622809))) (node (node (lf 12013723795) (lf 4058707078566841466894) (lf 576529479968391276) (lf 12013723795)) (node (lf 100616656707719) (lf 1777753) (lf 133051376877596) (lf 100616656707719)) (node (lf 16174686383) (lf 1859683) (lf 136354877866086) (lf 16174686383)) (node (lf 16980074669) (lf 132507057856689) (lf 16980074669) (lf 16980074669))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x165e269816d0a41 0x15522ccc3eb04f5 0x89a2cdc3e907d6 0x8fc145459d848e) (w 0x3dc1c9459f851e 0xc4e18982268727 0x168628a82990999 0xcb22d1c3e90941)) (q (w 0x9ac2ce45a584ba 0xa0c12580208b4f 0x16a609981668043 0xf122d5c0f702a5) (w 0x14222d6c32d083a 0x11722d7c5050266 0xfbc2bd45b1873e 0x4a40aa45b387ce))) (q (q (w 0x16de0d080088b6b 0x16e612183970765 0x128c2ddc3a108c5 0x8ec14e82268b7b) (w 0xfc1e445bf847e 0xf4420245c182c6 0xdec16a85a68b87 0x1716198832f06f2)) (q (w 0xdf22e3c1d501e5 0x82428d45c98546 0x17360c4821c8b97 0x14222e7c2af06f9) (w 0x2fc00445d1841e 0xa7c11340bf817a 0xdf41aa83510ba7 0xd042e945d586f2)))) (q (q (q (w 0xd5414d837a8ba7 0x175418e8317044e 0xd541a882268baf 0x171e0ed85c68bb3) (w 0x582185c30b0625 0xa6c1134313820a 0x142c1b0850c8bb7 0x10ec139848a8bbb)) (q (w 0xd2c11345df844e 0x178e0bb80f28bc3 0x3ca2f2c1f70b8d 0x17a629585e782e2) (w 0x14aa2f5c46f0901 0x142a2f4c5e902ee 0x143a2f6c51507d6 0x5dc2f345ef86ba))) (q (q (w 0x17c609981608bcf 0xcba2f9c25f0011 0x128c28d45f58686 0x129c25185748bef) (w 0x143c25585188bf3 0x12a425685748bf7 0x14cc255853c8bfb 0xb8406680948a7b)) (q (w 0xfc02f40cd8366 0x3322ffc28d050e 0x844284460180f2 0x97c19642118a0a) (w 0x14541f385128c07 0x14441fa850a8c0b 0x142c1f885128c0f 0x182e23784a08c13))))) (q (q (q (q (w 0x5d4204814902c1 0x17bc286460d8546 0x18461c085128c1f 0x6bc04a46138a2e) (w 0x15b4255857e8c2b 0x16c09881628c2f 0x16fe2df840a8c33 0x102420382490765)) (q (w 0xfbc1f485828c37 0x3e40bb81648c3b 0x15c4255858c8c3f 0x93420545fd8bfa) (w 0xc042944621848e 0x10ac23046238a3e 0x189e11c828c8c4b 0x18a607680f103c1))) (q (q (w 0x104a315c19303cd 0x15b4316c381092e 0x15d42bb842b0ade 0x18c61e783b88c5f) (w 0xf341e784070ae1 0x6c40f0811f08fe 0x15bc24b8491042a 0x15cc2ba85770856)) (q (w 0x17bc2af84530896 0x18bc0c985430bca 0x15cc2298533089e 0x18be2f7855f0896) (w 0x102c203827307c5 0x145231ac11f0c67 0x144c28886130c62 0xa3a318c49b092e)))) (q (q (q (w 0xd7c285833505ee 0xa1418582fc8c6f 0xb3404e833504ae 0x18ee15f84108c73) (w 0x125c11b80a105fa 0xc2c22585170856 0x138418384608c7b 0xa3c12b863d0c7f)) (q (w 0xd7c2858491046e 0x190622585170856 0x1454321c3cf08f9 0x8bc14682a10c8b) (w 0xcbc19b8349044e 0x97c12b8009059a 0x124432080bf0c6e 0x10ac1af850b092e))) (q (q (w 0x18de307844b0a2e 0x97c00486390c7d 0x18fe1af850b0922 0x18fc320c63b0669) (w 0x145c2158497017e 0x125c32040bf8896 0x190622585170856 0x5b41e684090a29)) (q (w 0x125c0ab83b702d2 0x94c141849f0936 0x64c2094647809a 0x190406085090c93) (w 0x141426680f70c8e 0x18dc05f805d00ae 0x141c1af850b092e 0x10ac227851108a6)))))) (q (q (q (q (q (w 0x2fe307844b0a2e 0xcb416d827106b5 0xa1c20882bf05fa 0xec02f8237002e) (w 0x192231bc60f092e 0x15c31b4649892e 0x30c01d800900ba 0x112c28b86490a12)) (q (w 0x18de30784530a0e 0x3140048237051d 0x142432080c30c6e 0x112c28b842b0c92) (w 0x146c30784530a0e 0xc1c069836c8c6f 0x18f414684e10522 0xd7c2858491046e))) (q (q (w 0x18d4079436d8672 0x4940d882150c62 0x27403f862903e6 0xcbc1ad82db05fa) (w 0xdb400480c3059a 0x142c31b825f04ae 0x13e4324850906be 0x10ac0e38513017e)) (q (w 0x112c30985170a32 0x114c283844f0a22 0x18c6317851b0c1e 0xbec044818f0825) (w 0xcbc1ad82e10c62 0xdb400482cd0186 0x10ac3248509092e 0x97c22985070a2e)))) (q (q (q (w 0x2fc27c863704ae 0x144422586130a36 0x1464289860f089e 0x18bc1af850b038e) (w 0x14061863e85f7 0x133407b86468c63 0x17402b86358a0a 0x97c17d86310012)) (q (w 0x2fc32485090c6e 0x144430985170856 0x114c227844b0a0e 0x183c28d85130a16) (w 0x18bc1af81c70a32 0x18be0d8820c85f7 0x56231ec4910b75 0x18fe24f849b0252))) (q (q (w 0x7cc09ec1450279 0x192e222860e8c8f 0xf409e42fb85f6 0x1324257413d83e6) (w 0x3ac00084b3095f 0x117a093c1270256 0x49c0ac412b873e 0x7dc0fa80f30222)) (q (w 0xec06180090016 0x6540c88543027a 0x127c24d85730c7e 0x4460c78151009a) (w 0x133406180570011 0x14240f9803b0a16 0x2c09344b386be 0x7cc01d815100be))))) (q (q (q (q (w 0x5ac2848125031e 0x55c09284b300c6 0x18fc0ca819102b2 0x63c026849f0936) (w 0x18e28981110a2e 0x18e031844b0c1d 0x6e2088c42b0a31 0x1422031c49f00c6)) (q (w 0x2432486370c62 0x17402d80bf0856 0x144c28285190a2e 0x11141af850b0a36) (w 0x184c287860f0896 0x18c05fc60f0896 0x18c07b80be80c7 0x105417481ba80c7))) (q (q (w 0x144205fc49f092e 0x18c093c60f089e 0x5ae229850680c7 0x183a031c60f00c6) (w 0x18e4004419188a6 0x1422174c05b09c2 0x2406184158c92 0x142c02e805b05d2)) (q (w 0x19405844b386be 0x38404e807b043a 0xec270805f0012 0x36406580b080cb) (w 0xce424885ea8197 0x5c27080cb09f2 0x12cc17d8065001e 0x6dc22b838b08aa)))) (q (q (q (w 0x143c03181c9081a 0x32e127803080cb 0x138432086390be5 0x4f420a424f8a16) (w 0x2d416280d90c2a 0x95c18582fd016e 0xd7c28584e10c82 0x115c1c584550966)) (q (w 0x5c1c0840d036e 0x93c002801b001e 0x143c1af82fb00ca 0x11541c080630392) (w 0x10340db84570716 0x15a2007c1270a36 0x1582031c57f089e 0x18e0318443088a))) (q (q (w 0x183c032c4450a31 0x44428d400f801e 0x144c007864b0223 0x11042228566801f) (w 0x16442258568824f 0x112c28b4127824e 0x3e007860f049f 0xbee298844d0acd)) (q (w 0xbec229844b0a75 0x5ae0b5860e85f7 0x8fc11e400f801e 0x7240c98126882b) (w 0xee2259c1bd037e 0xf3c24144c98702 0x17ce0e481bc8a63 0x105614784150515))))))) (q (q (q (q (q (q (w 0x59c0b28143027d 0xd6e16b835a8c2b 0x832318c3810779 0x120231bc0ed01de) (w 0xcbc19b84970922 0x19260e484608c83 0x8dc147825706d9 0x304062800909f2)) (q (w 0x64c28486410186 0xd7c28584970826 0x146421584530a0e 0x18ec2258517088a) (w 0x146c28c85170856 0x112c28886130a1e 0x3c3078445089e 0xa84113400f892e))) (q (q (w 0x9d414383e50183 0xcd419882f7058a 0x125c0c981e886db 0x3dc0ac463b893e) (w 0x13431d85af0c83 0x114c283849f0936 0x2ec09285170a22 0xf141e5814906da)) (q (w 0x974227844b070e 0x183c1af850b001e 0xcb419b847c86db 0xf341b6828f05ee) (w 0x146428b83c50856 0x113c225825d070e 0x183c285851b088a 0xd7c00784970922)))) (q (q (q (w 0xdb612e828e801f 0xae2007c00f0a1d 0x192e20384090492 0x193601e803f0795) (w 0x55a327c42b017d 0xf441e3465181ee 0x143c1af850a8ca7 0x59232ac25d06bf)) (q (w 0x4cc0b14657803e 0x196e0c981b88cb3 0xcc232ec3d10915 0x54a32fc00f0912) (w 0x18ec2d780f702da 0xf4428a865f0176 0xe1c1e583c5024a 0x127c24d8517099a))) (q (q (w 0x14442258655001e 0x3840a9c60f089e 0x111428c81c909c2 0x3ca0b5c16b0c1e) (w 0x1986101865f830e 0x8740a983cb0286 0x141c227844b070e 0x71c32a800f0c1e)) (q (w 0x64c20b415382d6 0x54e0c8815282d7 0x6462218441070d 0x1134331c451070d) (w 0x5562cb81548ccb 0x14822cbc3470bc1 0x55624f849b02aa 0x2416684890659))))) (q (q (q (q (w 0xd7c092815500ba 0x15c41e5803d009a 0x112c1c383c507a2 0x183c227800f0caa) (w 0x30c166833482ab 0x16402b81390012 0x3c1e283d902aa 0xe1c1e5803d06be)) (q (w 0x1954307844f0896 0x127c24d864082ab 0x18ec05d82e88bc3 0x178428285af00ba) (w 0x14541d08463060e 0x55428385190a2e 0x114c0a98491009a 0xf2c0928511088a))) (q (q (w 0x112c1c383c507a2 0x3c32a860f089e 0xd1c113415386be 0xa3c17b822f065a) (w 0xf141eb835f02a6 0x183c227844b070e 0xbf20a9c655001e 0x89c1178287048e)) (q (w 0x30c0a2813e82ab 0xef428942e9866a 0x1444309849b092e 0x183c2258153089e) (w 0x49417482530c83 0xba630782cd02a6 0xbf232ac1fb001d 0x6ea333c30b013a)))) (q (q (q (w 0x19a60e481bb8326 0x179a335c17f0a29 0x3d40b0866d8406 0x14240e481930372) (w 0x127c28385190a2e 0x183c225844508a6 0x18fa0dcc4e1001e 0x6e4282463f81ee)) (q (w 0x144c28385090c7e 0x95c14286550cce 0x1444229835f02a6 0xb34174804d089e) (w 0x5520dcc0090c1e 0xcb403e83470696 0x2416681b9066a 0x5561af860f001e))) (q (q (w 0xa1c1a3834b0b39 0x18d428341b9865a 0x144430984530a26 0x15c2258153089e) (w 0x17400782370372 0x183c179815506be 0x5ae0b5850880af 0x184c24b85070a2e)) (q (w 0xbf415f81fb0373 0x55411b801700ae 0x114c1af8153001e 0x183c22785110896) (w 0x4f40fe81a680af 0xfc19a82bf0372 0x15c003803b00b6 0x114c1af8153001e)))))) (q (q (q (q (q (w 0x183c22785110896 0x122c15083e080af 0x6f209ec43b044e 0xcba0aac2fd012e) (w 0x241a381b98186 0x95c1178237044e 0x183c007828b051a 0x22142c05706be)) (q (w 0x199c17e80a18142 0x183c12b82810616 0x165c30142e986be 0x97c14782f7045e) (w 0xcb411785968617 0x12cc2844635851e 0x138417e8097093e 0x8bc14682e90b4e))) (q (q (w 0xc2c2f78347044e 0x1414229850701ee 0x95c32a844f0a22 0x3c30780570c6a) (w 0x4a431d42e986be 0xcbc05d85170a12 0x114c283844b05d2 0x14140a985130c1e)) (q (w 0x3bc09e42e98caa 0x89c010810b01da 0xa340048257064e 0xbdc16682c5051e) (w 0x114c0a982e905f2 0xc2c225844f088a 0x3c307835f00ae 0x42e0da848a8043)))) (q (q (q (w 0x122a09ec2030279 0x51421d8163029a 0x3c6146813d01e2 0x111417b82c5064e) (w 0x3c209ec2570896 0x112c2228227045e 0x5140a5816281e3 0x18540f7816685d3)) (q (w 0xbf403e8009003a 0xc2c0a9848b05ba 0x3c307835f00ae 0x4fa17cc32f0042) (w 0xf84200816303de 0xcbc185828105f2 0xd7c12b80f1027a 0x8417481530c1e))) (q (q (w 0x58a078c00f00ae 0x4fc08782f98226 0xa3414282370c2a 0x113c22982e901e2) (w 0x15c010813d0616 0x3c0a9860f06be 0x44c00e810e81e3 0x1902142c16302ce)) (q (w 0x169c17e8285024a 0xd1c113822f051a 0x94c12b813d01e2 0x15c227845302a6) (w 0x84007860f06be 0xa3c17b86348043 0x183c1af80570042 0x1040b3400f801e))))) (q (q (q (q (w 0x15e1e683b68043 0xb42078c2bf082d 0xa84146413d85b2 0x18c1c0812682a7) (w 0x126c24b83bc80c7 0x8be19f85d2824f 0xdda142c37906fa 0x97419a42f78546)) (q (w 0x91412181228617 0xd7e1828462848b 0x89a259c1250775 0x174e184830d04ae) (w 0xa3a2f7c2cb0669 0xd041134235846a 0x18d61a0832c8c1f 0xeca31dc3a108bd))) (q (q (w 0x18fe2028409023a 0x1906184830d044d 0x102232ac49f0be5 0xc6c11346678546) (w 0x19c6043832e8cdf 0x11f2136c26d065d 0x183a339c405079a 0x3dc32a4675867e)) (q (w 0x19de12e82868cab 0x19e624b84910905 0xa1a2edc29f0bb5 0x6c410e467b8546) (w 0x425784ba8cfb 0x22c0138023043e 0x34405680af011e 0x121c0da843e8047)))) (q (q (q (w 0x23e15782268117 0xc941be827106f1 0xde221fc221044a 0x122a257c37b048e) (w 0x91411e44bb85ba 0x19fe14c836a848b 0x31a136c26d0669 0xdea0f6c08303da)) (q (w 0x2ba340c0e70556 0xe1a012c0250396 0x9920e5c44b089e 0x1a0e197832d0086) (w 0xddc1bc80dd0575 0xf8a342c2250446 0x624203468784ea 0xf9c1e783b68d13))) (q (q (w 0xe9c205468b88e2 0xc7418b8226874f 0x19be18a866e8d1b 0x1a1a047c2a9011d) (w 0x1a1e2058405029a 0x1a3e1d0830708c5 0xa2a17cc2f902cd 0xf12348c0430076)) (q (w 0x98c1e5469387ae 0x1a5e18383668d2b 0x43234cc33706cd 0x8b4176469b8226) (w 0x1a7e19c83668d3b 0xda2350c4730941 0x3942eb46a38522 0x1a961bf838c8baf)))))))) (q (q (q (q (q (q (q (w 0xa1a353c02f0245 0x1922354c28b0036 0x47c10e4649860a 0x1aa2355c1890816) (w 0x1aa411e46ad8546 0xc3c1bb46af850e 0x9d4137832c8d63 0x1ad611682ea8d67)) (q (w 0x1ade13a827306ed 0x18d235cc1fb0421 0x12f410f463584b6 0xe84254845c843f) (w 0x1aee0628334897b 0x122a35ec22d0719 0xd442454347868e 0x122a360c42f0d7f))) (q (q (w 0x129425046c38bb2 0x22e16f808a8d8b 0x1a1233fc4ad0cfd 0x83c0df468586a6) (w 0x1a3e255868e841f 0x3aa000c4b10001 0x131426040eb896a 0x87e262821e8963)) (q (w 0x16e2000c4b90001 0xd8435a44b5822e 0x130612d83c48973 0x53407683b30815) (w 0x16e631f84c587c6 0x191a258c4b1096d 0x1aba25bc007010a 0xf6c31f464784ae)))) (q (q (q (w 0x102c0a683e28d6b 0x53c1f046c7880a 0xdea35fc6bf0d93 0x1b2e1ab82ab01ba) (w 0x1042366c26b0659 0x72422f46cf8702 0x75c0ee80f28da3 0x120c1e684088da7)) (q (w 0x1b5e0a483e48dab 0x2236cc3c50796 0x87c26346db8032 0x1b7621584bc898f) (w 0x1a4436fc6a90011 0x11dc250432b8656 0x1b8e1e7847e8dc3 0x10cc372c6c90915))) (q (q (w 0x1ba605d832e8dcf 0x10ea36cc25d0db1 0x12ea375c48b036a 0x1bb637584bb85b6) (w 0x1012377c37f0825 0x101a378c243047e 0x102a379c4090492 0xe0c1e246f5831a)) (q (w 0xd400680008707 0xb0c261827f04f6 0x3617582ed00ea 0xd610386610439) (w 0x104c20880770581 0xb061e984c080eb 0xeda161c20101e5 0x190a133c26904ce))))) (q (q (q (q (w 0x98c19842698856 0xa4c1b544c1818a 0x7cc0d681a68987 0x91c12685c28c87) (w 0xcc404282d08cc3 0xd0412d86350def 0x23c1bd46f9844a 0x1bf612686c68df7)) (q (w 0x2e225bc087096d 0xde2300c0b70c02 0x1b1a37fc6fb0612 0xcc2380c2210752) (w 0xb44003808504ca 0x1e404a47038d06 0xda203cc0b70172 0xd2411340958672))) (q (q (w 0x63410e40b7869a 0xf2c13a86d68693 0x131c1d2434d878a 0x131e0c68408874b) (w 0x89a36bc2bf0659 0x872190c3210632 0x9c42ce470583be 0xf4c202459d85b6)) (q (w 0x1bde37b832c8e0f 0x10f2349c25b0d25 0x23c2e1443d836a 0x1c1e04787068e13) (w 0x89a385c2530d15 0x89437b470d84e2 0x1bda387c6d9069a 0x1aba388c5a505aa)))) (q (q (q (w 0x1692389c2870482 0x95c37b471585aa 0x1c660a481388e2f 0x1c6e16f82d90b49) (w 0xda2373c6e7044d 0x1c3a38ec29901aa 0xf5c375470f84ba 0xf4145471f844e)) (q (w 0x1c8e13083cb0e43 0xa1a38ac2db0e29 0x21419547258462 0xcae12e85a50662) (w 0x3ca2f5c42b0bd5 0x1ca610387278406 0x1ca201ac0e10069 0x11f201ac03503b6))) (q (q (w 0xd96215836507f6 0xfee16780c30669 0x302395c26f0809 0xeb436340c1853a) (w 0x89a396c2270542 0x12ee1e886610976 0x1b1a262c26f0989 0x131431f46618e56)) (q (w 0x18fe1d58688898b 0x1172395c1a103e5 0xf6c375472f8856 0x44c0844731844a) (w 0x1c5e1a087168213 0x1ca238fc5d90e3d 0xc6c2ec47338312 0x1a0a39ac37d06f6)))))) (q (q (q (q (q (w 0xa6c337473785aa 0x1cee10c86208e73 0x25239ec34305ed 0x7e4108473f8532) (w 0x1d0e19c84808e83 0x1d1624c849308fd 0x18923a3c3390905 0x124c2f547498926)) (q (w 0x93408e83b48e97 0x1a6634c83308e9b 0xdaa3a7c13303e5 0x14c23a8c30306ba) (w 0xd4c113453188e2 0x6b40f9435386ae 0x640ae810886af 0x57602a81648213))) (q (q (w 0x59a3a9c05b051d 0x59a3aac2f9021e 0x9743884757803e 0x183e16d860e8eb3) (w 0x1d6e19880850659 0x1d7616d82d5065d 0x1d7e1c2842708a9 0x872006c3610019)) (q (w 0x5923b0c18703b6 0x814161476380b2 0x1d9e08b810e8ecb 0x3ca3b4c0fd02c1) (w 0x1db60fb876b83ea 0x3ca3b7c4490a75 0xb6421d477183b6 0x15c376443b8836)))) (q (q (q (w 0x1dce06a84f880af 0xcba3bac1290771 0x1bf426247778b2e 0x1dee15082868ef3) (w 0xef23bec39f071d 0xef23bfc167024a 0x5d430d47818252 0xec198478381da)) (q (w 0x1e1e13582b88f0b 0xcd419882d70e19 0x190a3c4c23f0e1b 0xf54317478b8262) (w 0xef612983bc8f1b 0xf123c7c27507c9 0xa2a38cc3cb0e32 0xf2a3c4c28f0f12))) (q (q (w 0x5b4268479184ba 0xe4607b83908f27 0x10f21c7c381071d 0x53c1f2443d890e) (w 0xb4416b8330890f 0x94c1dd47958d76 0x193e0c9864e8777 0x54a3cbc2d705a1)) (q (w 0x90c14641538466 0x17ca3ccc2a10d8e 0x1ce439a45f38132 0x1b3e24b86ce8e73) (w 0x6a23cdc2430479 0x90411e41a9835a 0xf1c13783ca8f3b 0x1a8625286a08f3f))))) (q (q (q (q (w 0x1e86285804f0999 0x6fa3d1c2130a0d 0xf541e347a58132 0x1e7c24383c68f4f) (w 0x17462e88506890f 0x58c0b0803b0db5 0x7442f285d08db7 0x1e8e3d185048bcb)) (q (w 0x117a3d4c0c303e5 0x30c36d47ab8926 0x1d2e19c874a8f5b 0x1ebe08c811502c1) (w 0x1e0a3d8c14f0915 0xf641e347b387ba 0x127c33f47b5825e 0x1ee6047840a8f6f))) (q (q (w 0x2523ddc29704fd 0xf4420347bd852a 0xcd413682648f7f 0x1a5e19c869684db) (w 0x1d223e0c49308c1 0x179410e4749860e 0x5dc0b8876a8f87 0x1e8c27087c30ed7)) (q (w 0x1f16040826c8f87 0x1d7a3e3c1330795 0xe7422a47c98892 0x3ca3e6c3890f97) (w 0x1f3e0fb81f50f5e 0x145c18381110f81 0x77410e47c18a32 0x1f4e19b81b88fa3)))) (q (q (q (w 0x14323a2c3cf0e89 0x1a5a1afc44b06be 0x18ca34bc49f0926 0x17123eac1610266) (w 0x1dac3d147d7866e 0x1f6e08381648fb3 0x2407980fb02b9 0x220aec12d0262)) (q (w 0x5740b1805500a2 0x144c2d7876880a3 0xce434785310a22 0x1f5c298405582a2) (w 0x124c09981ef0a26 0x15428781610a36 0x146c0e3849303c6 0x1f5428a8519022a))) (q (q (w 0x13e43e88115023e 0x7e40fd81f501e6 0x1f0c3ec821d03ee 0xac411340558f46) (w 0x740b2415d8556 0x5d4079468f802e 0x52c3d647c382f6 0x1e9a0a5c19f03e6)) (q (w 0x89415c47d7825e 0x59401e813e8fbb 0x45407687af0fbf 0x23c38041198232) (w 0x6d432e47018446 0x1f8602180c6836b 0x11b23f1c1890815 0x23c1bb47e583ba))))))) (q (q (q (q (q (q (w 0x1fa630984128fcf 0x1f0c09c47eb8a2e 0xf1c1e287bf008a 0x14440c987eb07a2) (w 0x111c0c884430a0e 0x11dc21483af01de 0x7ec284842d0a2e 0x6ea216c3af0fca)) (q (w 0x143428b84e10132 0x71c0ec85070ba2 0x11b422384450882 0xb8a0ecc4350a12) (w 0x6cc1ed822701e2 0x165c32e848b0c26 0x145c0c9851708ee 0xeb422384410a0e))) (q (q (w 0x10d4221851103b2 0x7ec284842d01e6 0x7661d7872681e3 0x3c42ce84890809) (w 0xa9c341442d83b2 0xb542e587d101d2 0xf6c190866f044e 0x11ec0c484070f7e)) (q (w 0x3c407987e3048e 0x3c6101842d03b2 0x89a0ecc4270a2d 0x111c28c42b38566) (w 0x10d612e828a885b 0xcfc3f1c75b0011 0xa3c2ed805b00ba 0x146a3f2c25d0cee)))) (q (q (q (w 0x16523f5c50908e6 0x17e62fc85770956 0x2ca290c6230a41 0xc1428f46238bca) (w 0x138c22384530a52 0x114c286451d8a3a 0x14623f6c5d10a3f 0x13840f187ed060a)) (q (w 0x1fb422385d08fdb 0x9241da47ed83c6 0x1fbe0f185d0876b 0x13aa3f8c14f0c35) (w 0x15d23f9c301060a 0xc0e3f984f50606 0x13a62af830709d1 0x8723f9c30709c1))) (q (q (w 0x1fde0bb87f5839e 0x1fe611182250575 0x1bdc3fdc26b0e05 0x13a42b447fd86e6) (w 0xf40b043038606 0x13a61258030807b 0x27c018824b06f9 0x3cc0d986230172)) (q (w 0x8740bb817102fa 0x14322f2c5e501ca 0x111c22985190602 0x1fb417f85e50a1e) (w 0x17960f182110ba2 0x364266873f09f1 0x1702311c0cf01c2 0xf40b245c1826a))))) (q (q (q (q (w 0x88434685ce807b 0x6240c280f28e7f 0xa8c15a87a08fdb 0x200622485168fff) (w 0x200e08e811702c9 0x18ca3ccc2210f31 0x57c0f94805875e 0x8ae11583a4900f)) (q (w 0xe961bd83090bb5 0x16d2404c64106f9 0xb7c21e45b587e6 0x10f6070876085bf) (w 0x17aa1a3c42f068d 0x129429845eb8946 0x1dd623c87748a63 0x2012134c47504d1))) (q (q (w 0x8b4115480581da 0x202e25184a08457 0x191a23ec4a508f9 0xf9c36246478442) (w 0x20361b082ea8d8b 0x188a407c4ab06d5 0x126c1b24623895a 0x361f8800c86cb)) (q (w 0x29e05380050151 0x9a2054c3f30ee9 0x1c3c542698952 0x1e2e237880a8eeb) (w 0xd92362c4710d89 0x5241f04365891e 0xe6421083869017 0xc00280c68733)))) (q (q (q (w 0x204612e87888843 0xe5e00f83970ecd 0x204e24f84930d3d 0x137e2ae829509bd) (w 0xa56265829509f9 0x1140a4c149027d 0xf40a444cb8782 0x734079414982c2)) (q (w 0x8841f144fd839e 0x1f5c0a4861a902b 0x13f422886650382 0x78c3f78211039e) (w 0x51418987828faf 0x3e430d4783829e 0x19941e24817820a 0xf40b280610506))) (q (q (w 0x71422681a89033 0x20640d4c005002e 0x58401e8069027e 0x1e0c204881702ca) (w 0x145c088847e902f 0xf4440cc51b089a 0xf3424c84930292 0x8443eb821d102e)) (q (w 0xeca40dc1e30fde 0x80c40c4815902a 0xf3440d80f901e6 0x1f5c10e8783102e) (w 0x8443f784990926 0x1f5e3f7844703c6 0x1d0e24c84930e85 0x203240bc4470fdd)))))) (q (q (q (q (q (w 0x8b43dd480d857e 0x206602284148f77 0x144240dc4510fdd 0x124c28a85190b76) (w 0x71c40b87d70bca 0x14542f287b68b77 0x9143f247b78fae 0x6a403087b70a1e)) (q (w 0x114c40d84cd02ca 0x78c0b08145027e 0x8743f780cf007a 0x3cc101870e8f6f) (w 0x6a433280610f6e 0x5840a2813f02ca 0x114c226803d03c6 0x143a3dbc7d70fde))) (q (q (w 0x1d8c073850b0986 0x87406785150f6e 0x1f5c2f2849f0926 0x1a722ddc81b0b76) (w 0x39c266469d893e 0xa4c14b87b78a1e 0x206e22685168fcb 0x1ca425e87ef0222)) (q (w 0x1f5c28a80f90bca 0x41428888170a32 0x4e22ddc7ef0b76 0x1f5e1e383c5008a) (w 0x16ec40bc1e30421 0x17402d80088b77 0x207e2288510903b 0x146425e82030221)))) (q (q (q (w 0x113422385110a2e 0x5c40bb80f308a2 0x205c2dd87ef0bca 0xf1c3cf83e48bcb) (w 0xc13084148fdf 0x159c215856a9043 0x205c2f2866a8ad7 0x7ac0e245bb8b76)) (q (w 0x7d407980f902c2 0x14240bf821703ee 0xbd414345e58b76 0x16e426286b70d5e) (w 0x39c03082a30812 0x1b5217ac00502fe 0x146c19c84990926 0x7e427c817f03f6))) (q (q (w 0x2d2335c5bb0a12 0x304048808905aa 0x7e402c80e90cd6 0x143c09081eb03de) (w 0xebc1d883ab05ea 0x7d40fb80f30faa 0x59401e81610266 0x5fc2dd850903f6)) (q (w 0x38434b84e08113 0xbd4287808900c2 0x13e428d80cf000a 0x4cc01e816503f2) (w 0x14641d583b102c2 0x3cc0fd87d5075e 0x16ec28481f503ee 0x124c3de408982fe))))) (q (q (q (q (w 0xd7c28b4091893e 0x13840e487ab0222 0x142c048850f01ca 0x224028881d099a) (w 0x1f541cf83af0a32 0x141c067849302ca 0x13e40fd851b0bca 0x7d40fb80f303f2)) (q (w 0x2260bf85bb0a12 0x193401d839903e5 0x58c03482a300c2 0x143a048c17f0266) (w 0x18cc1488091012a 0x22408b80fb0816 0x7e4079851b09f2 0x124c0fb81fb03ea))) (q (q (w 0x16ec284817f093e 0x13f2044c217019e 0x25610e809183ee 0x1f02090c17f00aa) (w 0xbd40e4850f0896 0x200c1d583b10a32 0x7cc0998633100a 0x7ec003807d00fe)) (q (w 0x5fc0fb81f501e6 0x22405384e10a0e 0x29e2dd85090242 0x133428787bd0a15) (w 0x2402880e50c32 0x33c24f84930146 0x13e40fa81fb0a36 0x484044868f03f2)))) (q (q (q (w 0x1460bf85bb0a12 0x1d0c214811103b1 0x18cc40283ab070a 0x7cc07281330a1e) (w 0x1f403f8081014e 0x146c090808900a2 0x7dc0fa80f303f6 0x14240fc84f902fe)) (q (w 0x4443a140518b76 0xbd4226850f0a2e 0x241d783ab0762 0x58401e87d50266) (w 0x1a3c028861f01f2 0x7e428d80f309f2 0x2240fb81fb03ea 0x5fc2dd85090242))) (q (q (w 0x1fe097816080a3 0x3a2044c3011025 0x1742053c2a70546 0xec030412183f2) (w 0x102414183c485eb 0x14422387a286bf 0x1f408681c48733 0x7d4108410d800a)) (q (w 0x8422f2c7ed00a2 0x179402887a3012a 0xa8c15486828cd7 0x126420882bf0812) (w 0xf3419b83390a1e 0x444309847f0902 0x146c27c85170a22 0x7ec1cc84990926))))))))) (q (q (q (q (q (q (q (q (w 0x1442f287410422 0x147407285208d2f 0x1e8c22886968a43 0x1d0c287469780a2) (w 0x142c116827f0ffe 0x1434148849f093a 0xf2c0f7870c8dab 0x114c36a825d0542)) (q (w 0x1d0427c82110f46 0x146c1c5838700a2 0xe6428b81110d2e 0x1a5e028821103f6) (w 0xc0427080e50a1d 0x16c420546d5860a 0x1b5422885110d2e 0x146428b850d0222))) (q (q (w 0x7ec33583990926 0x8443d184530bca 0x1134028850500a2 0x1a72028c0510f46) (w 0x148425e4211860a 0x14860cc80f28733 0xa3a2d8c5310b09 0x145a2f2c05d0cae)) (q (w 0x19ae23d86578222 0x14542e887e500a9 0x184c35e469780a2 0x1a7624e850d0a22) (w 0x84235ec3750e25 0x141c28c850d0132 0x30c395421189c2 0x3ec1c380090e83)))) (q (q (q (w 0x3cc0b085c10ed2 0x1540fb81f50432 0x1e8c2e88133078e 0xf341e785130b83) (w 0x1823a1c0510a2a 0x6402a80e70f0a 0x9d41df816302c2 0x7dc3f785c107ca)) (q (w 0x11ec02885d10f46 0xf943a3850e87cb 0x126424981f909f2 0x15410c85d10e86) (w 0x1f642e843e58ba2 0x1da43a083868b83 0x1743f780f30012 0x18640b181f703ea))) (q (q (w 0x1e8c23d83e50b82 0x17421f2c0510ba2 0x1f4c2e847418186 0x1d040f980870a62) (w 0xf9428980510a2a 0x18640b1805d0012 0x144a30cc7a30ba2 0x14428a83e50a62)) (q (w 0x17062e086188e83 0x144c02885310a29 0x143411685988c33 0x1da432185110596) (w 0x8640798253010e 0x7dc198832f03ea 0x1543d1849f03e6 0x1a5c02885150ba2))))) (q (q (q (q (w 0x1d0419b85c10a16 0x1a74358866a8b33 0xce4287833707ca 0x11fc09084f90e82) (w 0x126424985c10a16 0x8b4006469d8e86 0x1a74206844b0a1a 0x170428586970a26)) (q (w 0x48427c87410676 0xbb2006c3e50716 0x1ac428680990456 0x341d083a30a32) (w 0x142c0288515093e 0xcf419b85070b82 0x143c07284e10676 0x48427c87410672))) (q (q (w 0x1f32006c5d100aa 0x110c227801b0e9a 0x112408386db02ce 0xddc17f800d0a22) (w 0x143c1f280510f46 0x243a083370672 0x13e42cc80c3018a 0x1f32006c5d10242)) (q (w 0x110c0bb801b076a 0x112408386db02ce 0x84422087fc8037 0xf943d1801b0a22) (w 0x31400480e50a16 0x343fc85990186 0x1d0419c850f01ce 0x174402a812109f2)))) (q (q (q (w 0x1eaa006c0510b82 0x19ac28c83a10392 0x6e28380510a2a 0x112c22784450a22) (w 0x394270800d0423 0x13e43a083390a1e 0x362e880550242 0x174400681330c31)) (q (w 0x844286422b8f46 0x143c07284e10132 0x14c409084f90672 0x144c028851500aa) (w 0x1e8c2e8800d0266 0x188c28742118a0e 0x174402a849f01ca 0x11b21d1c0510a2a))) (q (q (w 0x176c14182d91006 0xcbc198826b04ca 0x1b4c0fa81ef01e6 0x3409681330262) (w 0xf961bb85d10f46 0x113c288844b0035 0xf9428c83050a1a 0x5bc0a0401b85fe)) (q (w 0x234013821f01d6 0x8c05680af008e 0x15406781c9004a 0x4943a180510a2a) (w 0x84428385d1001a 0x19bc1dd82768047 0x8c28c83e506ea 0x39c26680490036)))))) (q (q (q (q (q (w 0xce419e833b0a1e 0x127424c822b066e 0x4c4092874300aa 0x4cc09683df0a26) (w 0x1443d185d1001a 0x3609084f908f6 0x3600683a309c1 0x6e24f84930e39)) (q (w 0x8740fb81f50cbd 0x8e06780d5099a 0x9622684470cad 0x144a013c2630d75) (w 0x52c33140478e8a 0x1424099814f078e 0x1db428440498b76 0x85c02a408d8b76))) (q (q (w 0x142404885bb0a12 0xc1428f40918b76 0x7ec28d40ad89c2 0x362dd8509001a) (w 0x11a057c7c302c1 0x111c00640d58fde 0x340ce87a881d7 0x232090c5bb0a12)) (q (w 0x34062800901fe 0x4842dd850903e6 0x207400b82f4811b 0x1b6c0b380f302f2) (w 0x142435c81fd03fe 0x145200bc1210b76 0x9402881f701aa 0x2340e280170a36)))) (q (q (q (w 0x7cc00680910cca 0x133200bc5bb0a12 0x20740bc850b0f76 0x584288850d009a) (w 0x1454228845302ce 0x7fc29080f9015e 0x664090849f093a 0x16ec2848017001a)) (q (w 0x19942438046811b 0x145c04681110a36 0x2bc28a80eb033e 0x142400680170332) (w 0x1243f440478b76 0x3e408285210a22 0x12640468111008e 0x67c28b818f01d6))) (q (q (w 0x16ec284800d002e 0x12643778486808f 0x3ac28b811100a2 0x12437185128093) (w 0x14428d81110a2a 0x67c28b80470d72 0x12642498017031e 0x3ac00685bb0a12)) (q (w 0x1443a28514802f 0x5b426640478856 0x23640a86328093 0x12f206ac44d0019) (w 0x114c286821d0daa 0x3cc08981010a22 0x5140fd81f50222 0x16ec28480eb0a32))))) (q (q (q (q (w 0x145400b800d0122 0x3ae06a851700a2 0x26c056c0ad0979 0x114428880510a2a) (w 0x3422381110a32 0x2404f80ac81ff 0x14540fd811101fe 0x71406a851700a2)) (q (w 0x114428885bb0a12 0x24407584470a32 0x7ac00b4091801a 0x2462dd85090122) (w 0x146c22680470a2d 0x4dc289800d03f6 0x5c2dd85090122 0x12f2006c00d085a))) (q (q (w 0x29c2054017860a 0x2460c48666808f 0x1462056c6dd0a29 0x5dc3b440d58bd6) (w 0xfb42d780eb8a0a 0x138207fc5150c0a 0x13e4069802303b6 0x7dc0fa80f303f2)) (q (w 0x4061f485108047 0x2ba07fc51501fe 0xfbc28285130266 0x45c1d5851107ee) (w 0x2bc351840a815f 0x78c01180ff0312 0x3c0fb81f501e6 0x146c2878339094e)))) (q (q (q (w 0x2be0fc84f903f6 0xd9a07fc22d0a15 0x416225850d0602 0x34220860b0a2d) (w 0x41428b4121894e 0x8c09085190bd6 0x143c19c84a7001e 0x7e427c81fb0a36)) (q (w 0x11bc4004023815e 0xde408d8600815f 0x11fa082c0e5043a 0x46e1e784a50856) (w 0x4860ed80e50439 0x50616f837108d9 0x13920a5c06900c1 0x7a202ac5bb00aa))) (q (q (w 0x5be2dd83310176 0x6661fb83f30af1 0x1bda0cfc4850d11 0x11b422283190b4e) (w 0x102c20384850912 0x6243e8820901d2 0x7a639483af0882 0x67a0ffc4770c55)) (q (w 0xc8a0cfc729075e 0x11c1ed84890e6e 0x11b422284070c42 0x7a407087bf0412) (w 0x1ca40c483af0fa2 0xdd42364047833e 0x11c203840b090a 0x1ca40c483af0fa2))))))) (q (q (q (q (q (q (w 0x67e1ee80f2808f 0x75e02381dd03ae 0x11a40eb8215080d 0x11d42a34047808e) (w 0x16ec32d41d788ee 0x6409f816283d3 0xa9c20542118006 0x87e2dd86a0842b)) (q (w 0x17ca0f3c5bb03cd 0x274050422b81ee 0x9de2dd84a0813b 0x16d429b80f70af1) (w 0xf3c05442f582ae 0xb7616e83248153 0x9fe11683f504fd 0x59218cc3d1098d))) (q (q (w 0x9743ad432381f6 0xcf612e86ac8677 0xf221d1c2b50811 0x19da1ddc3d304b2) (w 0x9742ee43df8486 0x874102877087cb 0x191a216c0d90402 0x3d40b044698536)) (q (w 0x127615183a68933 0x10b621682010bcd 0x1a32263c2250e2d 0x92c20545218536) (w 0x4c065425184a2 0x6c40d980b30162 0x2c637985968027 0x1262065c0190ecd)))) (q (q (q (w 0x176c1bb4499824a 0x16d623b82768b33 0x1ee22e0c343001d 0xc541bc45d1875a) (w 0x16ec0ff43158df6 0xdec18b815c83ff 0x64c0f3460b86f2 0x47c3df81188c33)) (q (w 0x18ae23b85668c47 0x89a32bc0e306f9 0x9d6204862104ea 0x64c0f2c5bb03c9) (w 0x197e33785ce8cb7 0x198e1e8863f0e51 0x9d2333c3d10811 0xa8c205427585b6))) (q (q (w 0x1a5e2ec83788cd7 0xf2c32680410f11 0x50c0a683c88d3b 0x53615682b28287) (w 0x89a156c17b0c45 0xac42ec42b38762 0x38e071860a8c47 0x6b407780130389)) (q (w 0x13fc21585028027 0x16cc30e857889ff 0x16ce1d582148a07 0x402305c05d0fb5) (w 0xbe2080c5150892 0x11bc2c2461d80b6 0x8b41c946a188e2 0x1a8e22486068727))))) (q (q (q (q (w 0x163235cc05d02cd 0xda41b382990602 0x6e19c801a8533 0x58a36ac4a50ae1) (w 0x26427046ef82e6 0x19461fb86508e2f 0x156238ec67f0b15 0xe4239bc3f907da)) (q (w 0x20042884391845a 0x62e0c585b28e83 0x16ce203814f0c65 0x75c2a584790b09) (w 0x11d623a858883af 0x1d0e28984790a11 0x151a024c0490a29 0x1a7c14a454788e6))) (q (q (w 0x153a14ac36b09be 0x163a26fc47908e2 0x160a3a2c4ad094e 0x146a2c1c5490252) (w 0xd223a3c51308e2 0x1dcc266434981c2 0x1d9e3c985488e9b 0x164a3b8c4770a2d)) (q (w 0x152a3b9c47708e6 0x1dce3b9854f08de 0x13e23c2c2630011 0x18fa069c4e101a6) (w 0x130c2b2479387a2 0xce428044c38aa2 0x35c27045018b2a 0x73c2e640d7899a)))) (q (q (q (w 0x151e26f85468aa3 0x207a38cc25d0e31 0xf443eb47a387ee 0x1eae10383870f53) (w 0x193441047bb88a2 0x1a8423a85928f7b 0xcd4212834c88eb 0x151c2c444258662)) (q (w 0x4dc1e544df89be 0x6241d58632826f 0x34250454781da 0x1f0608580f28d43) (w 0xd9a3e6c1f901a5 0x10ac37147d38a02 0x15ec2c0857d0af2 0xcc41ad83348dc7))) (q (q (w 0x1f5e33f854886b7 0xca3ecc3390bd5 0xce036806f0496 0x153c2a587490a99) (w 0x9fa036c5bb09ca 0x640d4406f86c2 0x4160ed81048353 0x43213fc3f50725)) (q (w 0x6c4009410d8106 0x6c611185d08027 0xe421b0c2130ca1 0x12ac230439187ea) (w 0xbd62dd82f48727 0x6fa14cc35d0531 0x11d4371435d8426 0x5be23b816e8ba3)))))) (q (q (q (q (q (w 0x1afa0ddc5bb0375 0x12541b24651885e 0xbd60cc82f486cb 0x1f7208dc4710235) (w 0x61c3fa46bf8446 0x1d26237851a8dc7 0x113428b87a30d42 0x3fe07f85108d43)) (q (w 0x340fd86e10a11 0x1e8c22685170d42 0x136c23b84d08d43 0x160c0b684d689b7) (w 0x73c07944d78252 0x1b86346837c8b07 0x1e8e1bc83170df5 0x13c3edc29700dd))) (q (q (w 0x158c18284ee8fbb 0x1fb61a1837a8fd3 0x14a4291842b0731 0x5dc2f485270a4a) (w 0x1643e2439981de 0x222f4c0e9014a 0x1a3c2f4809b8136 0x7ac0fc81ef038a)) (q (w 0x187c01e8161027e 0xe64076850501f2 0x73c0db86a108a2 0x148c28e86dc8bd3) (w 0x149c29285290a56 0x13261e784c88a3b 0x140c23a86310ba1 0x148c2f585888a47)))) (q (q (q (w 0x164c2d8858a8a47 0xcd419b82530a46 0x13242bf45238372 0x16442ca858d0b0e) (w 0x1a3c05280810a46 0x4940f581ef038a 0x83428e80f902c2 0xe642f4812101be)) (q (w 0x6dc23a84510a06 0x73c07680ef0d42 0x2960bb85048103 0x1c3c03043998d42) (w 0x4cc10681a901b6 0x3e40b28161007a 0x73c07680ef0a0a 0x3e42f844c9870e))) (q (q (w 0x20435084c88a3b 0x1372040c4510732 0xa662ba85690532 0x1524268867f0a85) (w 0xc042a143998b76 0x16ec1cc84c98a82 0x15ec1fa85588733 0x1c3c25085238b36)) (q (w 0x149e3b983870a4b 0x13b200bc42b002d 0x1512294c561060a 0x153c2a58549002e) (w 0x5e2a684e50a82 0x14543b985a30a21 0x13ea295c0170b76 0x15242a184d10036))))) (q (q (q (q (w 0x13ea00dc5bb0a9e 0x15042a785430112 0x11d406784a10b76 0x2263b687650a06) (w 0x16542ba85010905 0x16342c383cf0eca 0x22623a80890b2a 0x152c2a1874b09f5)) (q (w 0x13462dd876d0a9e 0x13ee0fb81330fdd 0x1dcc1c384d10a49 0x5c2dd852689a3) (w 0x153200bc4d101b2 0x15fc1f4877304ee 0x22427d80170b1a 0x1a842828451070e))) (q (q (w 0x1db429540178102 0x5c07284510113 0x1f4c2ba40178102 0x16ec03685428103) (w 0x236046861a80db 0xa542b683f50aa5 0xce427f42958942 0x143c3b9848308fe)) (q (w 0x186c040851b079a 0x18dc1818219019e 0x1a9a040c0170046 0xf0414383fd0542) (w 0x18409f824506be 0x187c0b0803d0352 0x80410280f301f2 0xe1c10c808101b6)))) (q (q (q (w 0x1a84011850508a2 0x26a040c017042e 0x59401e81c50352 0x36e3b982948137) (w 0xa560b183c10829 0xa540af83870f21 0x23404d810301b6 0x36e228861b029e)) (q (w 0x2d2128c2510061 0x26c08182510386 0x6b40d980db05fe 0x18dc30d814f041a) (w 0x20407080d900a2 0x864011850508a2 0x5c06786a1042e 0x19ec05384c480a3))) (q (q (w 0x714347824500c2 0x58401e83b103d6 0x147407c861f0c66 0x85c0fb876d08a2) (w 0x5fc07380e501be 0x26e3cd840a8103 0x6a4030867b014e 0x5840b2803d0782)) (q (w 0x102c25a8676816b 0xcdc3f140a7814e 0xf0428d87730906 0xf343508505026a) (w 0x58c326806081b7 0x2d408180a701b6 0xe1c30d814f011a 0x20410b84510c6e)))))))) (q (q (q (q (q (q (q (w 0x394073850502fe 0x1a8400b805101be 0x14143b58094802f 0x1492028c6a1002e) (w 0x6e1c387730036 0x2563b983990941 0xa62053c74d0a1d 0x140c04a85750a02)) (q (w 0x5f4228801b014e 0xf1c28184a08037 0x5140a78773070e 0x7440a2831300da) (w 0x19f410e820d038e 0x5dc161801b8036 0x8142c1406d82e2 0x6c036867d043a))) (q (q (w 0x5c350850500a2 0x1b619b82688037 0x22204ac6a10a09 0x1a84282845102ee) (w 0x152c36e85488113 0x168c28a40b58a9e 0x2d63b980b50b76 0x36e1be84e90171)) (q (w 0x36c17f80b50a21 0x8340d98013013e 0x7440b8817d02ee 0x11440bb801b0eca) (w 0x22435080510a0a 0x14aa009c519002e 0x4c10e81d100a2 0x3ca009c451002e)))) (q (q (q (w 0x14140bf801b8cfa 0x1e0c28240518aa2 0x5c0098051030a 0x15b2009c44d0d42) (w 0x1fc404640178602 0xa2a044c17f0c6e 0x4a04fc3c902b6 0xb2c196401388a6)) (q (w 0x36e1f88554816b 0x13320e1c1fb0025 0x34627084f901a2 0x7462dd83990a99) (w 0x9463eb84770e39 0x58214ac12503c9 0x5dc07c82998fbe 0x81c189c7270587))) (q (q (w 0xe6604a81c30026 0xfc628587e500dd 0x14441f884c30abd 0x3e430f8763009a) (w 0x5f418180cf01e6 0x1dc428443f181d2 0x80c1f885148907 0xfc60098095040e)) (q (w 0x12d62a184770ae5 0xfc2128c4db04a2 0x12821f8c0130412 0x33c1f880e103a2) (w 0xfc407082510386 0xaf2128c1c3019e 0xaf612e84350b3e 0x17400484890eb5))))) (q (q (q (q (w 0x1a4c12e83c5057a 0xe1c12885230f7a 0xe641f880e1012a 0xc042b842518026) (w 0x153215ec58d0aca 0x13221e2c59108ee 0x12d41e283010c56 0x158400b857e878b)) (q (w 0xaf41e284a107d2 0xfc407081d104a2 0xcea00bc0cf0386 0x6a403080090686) (w 0x3cc07c861f007a 0x81c10c84fd0406 0xe6404a81c301ce 0x5e22680170026))) (q (q (w 0x3ca0e8c1770439 0x80c04a82070fee 0x5e2298013002e 0xf44333835f0295) (w 0x187c161803d0352 0x1441c381cf01f2 0x1ecc101844d01e6 0x5c04a815102fe)) (q (w 0x4e22880130386 0x5e0b181470065 0x3ca019c1330f21 0x4d434a40298052) (w 0x25612e841480a3 0x89a022c0450e41 0x51432941358d6a 0x122405841478f52)))) (q (q (q (w 0x19740da843a8163 0x36e06d85788297 0xa1a0e1c17b0815 0xfd42ab42518182) (w 0x144a06dc0db07de 0x102a15ec51107de 0x4340e281170d36 0x1052086c07d0106)) (q (w 0x176a021c0430076 0x95c33741c5858e 0xef61de86ac8733 0x170419885cb0841) (w 0x2a4093851b04a6 0xef428481290a2a 0x145c28881290702 0x114424b849b0a12))) (q (q (w 0x1774007844d0a0a 0x177400187190a26 0x32414240a98cca 0x20442ed84210e2a) (w 0x40c02e8615086a 0x1774001800f0152 0x126c173838c8153 0x444093c45d0207)) (q (w 0x124428b861303f6 0x146422885110742 0x40c25e42e78a2a 0x145c30981110207) (w 0x40e0128102871b 0x1134054844705cd 0xef60fd80a885cf 0x1dc03a84b1032d)))))) (q (q (q (q (q (w 0x18b413481ab05a6 0x146c2b5845f0822 0x15941c083a1077a 0x124417382fb0ac2) (w 0x111c28c81b7092e 0x113428980a903c6 0x15c17b407588a2 0x111c24b849b0b82)) (q (w 0x3c2ee86ad04a6 0x19841cf812680af 0x14443098057004a 0x144c22385190922) (w 0xa8c3568451089a 0x1db2012c5dd001e 0x15c2dc86610762 0x9417d85610702))) (q (q (w 0x6dc03a86ad0546 0x113428980a9088e 0x3c2ee845108d2 0x10ec1118776804b) (w 0x122c37581ef03fa 0x7bc1e540578b82 0x1c34332807584ba 0x9412e86a9053e)) (q (w 0x9600785dd0152 0x1aa203bc641001d 0x92054c00f0bb6 0x2b428b402588a6) (w 0x1b742b341278a22 0x14641d0838c832f 0x184c3c085088357 0x144c0fd84970936)))) (q (q (q (w 0x17043ad82530a0a 0x40a0dbc0250012 0x159a081c3a10c26 0x6dc28d81030236) (w 0x111c28c8513089a 0xf8208dc5110a2a 0xb0c07941b7840e 0x1bac21c820704d3)) (q (w 0x6de22381b70916 0x6740f9880b00ad 0x3c2ee84c70186 0x131c2e081b7088e) (w 0x24007844d0bba 0x1a2a02bc11b004a 0x1b43ad411b8702 0x40c2b383810e16))) (q (q (w 0x111c28c80570a36 0x1454288844d0a26 0x1d6a02bc0250012 0x15c12e870f0b82) (w 0x11341c380250012 0x4f437240578bba 0x177426385c10c06 0x1e52036c007001e)) (q (w 0xb42081c007018a 0x3c19a8331067e 0x1c12f8043027b 0x17740128057089a) (w 0x1b24375405788a6 0x3c1a18683058a 0x6de309868a833b 0x94c19682bf0d9d))))) (q (q (q (q (w 0x145c289842b036e 0x125c24d83b6836f 0xd0c0a786ec8587 0xb4c3ac83e085a7) (w 0x3c26383430dda 0x89413786f685cf 0x1a44226813c85f7 0xa8c012800904be)) (q (w 0x43209ec057001e 0x4d41d9875d023e 0x17fc03382150c42 0x7ec189410d851a) (w 0x1134169879d021a 0xbdc1bd866f0976 0xa8c32380250686 0x43609e8057001e))) (q (q (w 0x19bc35e83e50ef1 0xc4e00782a30c8e 0x1c4c30783e50df9 0xa8c32385c906f6) (w 0x39c02f438d801e 0xbdc19f82270f32 0xa8c323838d0626 0x19c3dc43b7801e)) (q (w 0x25433b805f0f36 0x1c1518025076e 0xc4c17b833f027a 0x3c02b810d071a) (w 0xd140408088827b 0x4341c6831305ee 0x4f40078057088e 0x1e6c0ad87b88103)))) (q (q (q (w 0xf9404a86770796 0xcfc09e86650102 0x4341c6831305ee 0x15c00782a3004a) (w 0xc241868134804b 0x9202bc2a3061e 0x934330402588a6 0x206389825d098a)) (q (w 0x114422980250bb9 0x97c3488330804b 0x25616681b88113 0x43634182630659) (w 0xc3c32082730dd9 0x9ce0128506827b 0x124439886250a35 0x72432082ff0a2e))) (q (q (w 0x14641bb831109c2 0x9cc2ee800f0d62 0xe3636686828627 0x3c37586b70339) (w 0x72407284e0833b 0xef6139800f076f 0xddc18982ff0159 0x111428c8517001e)) (q (w 0x2b62ee844f0a22 0x6dc162808f0a29 0x146400780ad071a 0x17742278511088a) (w 0x1bb417986b2815b 0x6de222800f0c82 0xe34162808f0339 0x2b428d81b706ee))))))) (q (q (q (q (q (w 0x2b62ee8445001e 0x67632082f30c69 0x8ec004807d05f9 0x37c21041b78bba) (w 0x3ca179c00f03c6 0x7d410b83138246 0x3dc0aa801f002a 0xf541e087ad0a0a)) (q (w 0x177424f83fd0802 0x178200fc3bd04e6 0x49409985050ffe 0xbcc284801f078e) (w 0x144413982af036e 0xcb4197837906ee 0x7e0078635021a 0x7c0aac63b0a29))) (q (q (w 0xde41de85110922 0x55200fc42b001e 0x10ac00f82c5011e 0xddc28885dd0922) (w 0x7e0078379077a 0x2ec0ff81fb0a11 0x7c28d8273065e 0x111428c800f033a)) (q (w 0x17740e58517089e 0x86418941b7815a 0x7a407a8203042e 0x92c1ec81fb0a12) (w 0xb1438f86eb0492 0xef400f851b036e 0x2b40ce837706f2 0x72c222844f0a32)))) (q (q (q (w 0x3c2ee851704e6 0x3c1db864e803f 0x1da056c0250a0e 0xbc4143419d84ae) (w 0xddc00f819d065a 0x124423f419d801e 0x92621581b7892e 0xe7c28b84910e5d)) (q (w 0xa1e28d82ff0d8e 0x118c0e4824909e5 0x8e400c839d073e 0xe2413984910c4e) (w 0x9262898515079e 0x92428881ab032d 0xbfc00482870a2a 0x131c33785190d1a))) (q (q (w 0x180c007819d0a36 0x2b428b4197803e 0x65a056c50d0a12 0x146c1bd80ad0372) (w 0x7c263866f0a32 0x12da0cbc19d001e 0x21c1ce828d100e 0x216120824d010a)) (q (w 0xc940428081024d 0x2b40cb82d505a2 0x146434682ff06f6 0x3c00f84c70cde) (w 0x2160ce83890a36 0x2b600f83e50e21 0x3cc10581fd0841 0x8e400c839d0756))))) (q (q (q (q (w 0xe2401284550c4e 0x2b404282e705a6 0x67400784c70cde 0x1382093c32f003e) (w 0x142438b85170cd2 0x49c00481b90a1a 0x14643468273093e 0x3c263866f0112)) (q (w 0x1f2a093c01f033a 0x904310828d0212 0x49c16a8325049a 0x2b41c4808505ce) (w 0x131c012868d0cde 0xddc007801f033a 0x37c0634085801e 0x14d2056c07d001e))) (q (q (w 0x14dc29f853b0236 0x59a084c0250a72 0xb0a08dc5050966 0x13ba093c3cf0702) (w 0x14441d081270da2 0xa8c28a842b0922 0x1dfc2824167801e 0x160427b83810caa)) (q (w 0x125c24d81670b12 0x19541e7811a82cf 0x15f427985850b26 0x7408481670b16) (w 0x9424b849b0146 0x7604b800f0546 0x16542c380630d15 0x1f4050801d0b1a)))) (q (q (w 0x94c141828105fa 0xb94301832f065a 0xa8c227829b00ee 0x7600f800f010a) (w 0x74031c2c50bb5 0x7600f800f010a 0x72031c0630b49 0x7c0428063088a)) (q (w 0x7ec056401d801e 0xa0417e860306f2 0xb14197813d065a 0x3c042801d0bb6) (w 0x1d803e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224851335921670),(6,63),(7,1835103),(9,136351723815006),(11,3570137421548684402711922130141318),(13,96768567345312),(14,133055672672351),(15,133055672598623),(16,788221204657979531),(17,1835195),(18,1499231),(19,129206710657163),(20,810742501195522185),(25,1058470171139072175),(26,16979796113),(30,96768768655499),(33,8486466158036507517062),(34,114363102224523),(35,16980582641),(36,131951059410991),(40,129207784300683),(42,819743103312715800),(43,76473450457220447221768399),(50,1761400),(54,76473487395749538514952287),(55,463918595744325646),(58,1058470171139072155),(60,534854176828936409132123234440),(63,1058442681200779430),(64,623996742093014356311664099535),(66,133055672615007),(68,120960239394955),(69,16645005533),(70,623996742093032377854448730280),(71,132506252378321),(72,1085497267669557417),(74,120960708993171),(77,72846267097939996992471174),(78,118207768879242),(79,71335294263840300300902575),(82,11879653422),(83,123155772473377),(84,954876934013116511),(87,15503171707),(88,139104395960496),(90,133605428486346),(91,14832697501),(95,35063091947850996377903154),(96,132505379938511),(101,1049465169229701263),(102,14832279698),(104,85772108693537),(105,85772108308513),(106,136347831394396),(107,83572548182049),(109,128658297176175),(113,123709823328401),(117,127005002899502),(120,139104932995244),(127,126457662332999),(128,16309420143),(129,1089988771125354635),(130,123709555024025),(133,139104060407989),(134,990907380568522891),(136,138555109056627),(140,1053944579802652841),(144,123706870669465),(147,37783175123059703584383050),(149,1049409090042626104),(154,76473708761179823500034248),(155,1058470170803527819),(160,75264561540101164989087905),(161,129206173704365),(163,9335137998015013798062),(164,8744810635517526139046),(165,9335169526511544533203),(166,132505379938449),(169,1085481323139809415),(170,8855013682661127151672),(174,123709286916241),(181,6862738297802988339255),(183,8117477182782809980970),(197,1085494517682217105),(200,2040035),(204,128658296397871),(207,1139543212782157992),(212,837770698042761351),(216,1121528813467541680),(218,1139543212648267957),(219,68727262249055),(221,517946396499173398),(225,1085495067505189033),(226,1094498418670837967),(229,1859799),(232,101166815191200),(235,133056611958907),(236,1099002567986659442),(242,67074169126954),(243,67074169126938),(244,517946396499173414),(246,98416760938634),(255,63225878470682),(263,265742617940377622),(264,70729023428980979902242951),(266,1085495067438088337),(271,563012083211026491),(277,36573806464468972835561497),(279,123709890896079),(282,1040449725315760270),(290,569517102945257209550647640198),(295,1761394),(296,1085484072322023622),(307,4501501008774590865485),(308,8633913996644156039340),(310,1053957775351300234),(313,778294),(314,1085489020795486384),(315,576527829895462971),(319,3800470679781707800623),(322,123709555335328),(330,94016431939634),(332,8633913992795529773222),(342,9335137971074227364009),(345,1085495617529675945),(350,15705358447),(352,132506923581645),(366,9150688561780017922200),(367,16443654365),(371,626472622208523641005155147871),(372,11745468558),(378,70730646769417284110114830),(379,1085491220020134095),(380,96218677321870),(381,1090001416717254861),(385,1117015867252736089),(389,129206710821018),(394,1121528813467697312),(396,1139543212648169617),(400,136903761952921),(401,792729753027199111),(405,129207381917903),(413,129207381909651),(414,1085496717913743495),(419,139104530301141),(420,132503500431505),(422,9298240006267967611082),(425,123709890822301),(427,102816485294234),(429,9298167931629888307354),(430,247725470450499606),(431,72846488553454369823391887),(432,463901001410535438),(434,309521584070648515997811310680),(438,129206509420686),(449,1094504467595583690),(455,4243246591743059877926),(456,3837386685927263756335),(457,544999333096521784),(459,128106460790951),(460,1121520016837697739),(465,1085497267669303441),(466,8302025744398761451680),(467,1121528813870252208),(474,1117024664621293736),(477,1085496716705767594),(478,88518806986809),(495,1058474019497042121),(498,129206979223647),(509,133604220297363),(522,8486466158039661658246),(528,102265051635847),(530,76171292834334577591214234),(534,11745337497),(538,129206576603278),(541,136355885244596),(542,11342651537),(543,9150598488137598763160),(564,1035951623716331725),(570,138554707361915),(574,4612235521361185701980),(577,16241868923),(579,1135039063265132714),(588,96768767647783),(590,9187564043226247192752),(599,123709823721632),(604,463919145969926223),(605,1139543212648243404),(608,129207381745803),(610,623996742093032377856596467912),(611,1089994819244777677),(613,130305752514731),(619,594281947880267333963476230187),(623,138554170097787),(637,9298240006267967332527),(641,131957100691567),(655,1499222),(656,1013429227197423769),(660,8486466127797655748697),(664,68727060914268),(670,1117015865105063990),(675,1135039612953878697),(680,132503433453728),(715,16980353224),(716,1013430876934668495),(718,14832836817),(719,113813011112078),(720,131951059804241),(722,129207381934287),(723,119311240405195),(724,1058448728514674830),(725,33249260347934903160397866),(726,9039999100585275785418),(727,129204092354606),(729,1135039612953886896),(730,576523981604765755),(731,1094477525801844870),(734,4612231016111619637304),(735,72846340956976084891861126),(737,1139543212648366288),(738,123709823385754),(739,12416549017),(740,1085491219751624864),(741,1286268),(742,132503500562592),(743,1085491219751575712),(745,1013429227600077003),(746,1139534415280070816),(747,139103322103961),(748,139103322218696),(749,123709286916303),(750,14362984543),(751,626472622208433566263493066932),(752,3800457151388492054542),(753,98967926202540),(754,932356185352691847),(755,12081045679),(757,68727597850716),(758,16107815023),(759,133605092835482),(761,4464503913093844484121),(762,139103322128538),(763,16912490617),(764,138555109933185),(765,16644833409),(766,136355549806721),(767,7674777888649368436870),(768,8154433759264942268552),(769,120960373612683),(770,16108044399),(771,15436726383),(772,15705161839),(773,1040445325188653191),(774,8892344067255361183910),(776,128650578813027),(779,1117019166458519654),(780,549502380417671194),(781,9150670557827942449320),(782,932341341543014539),(783,100617059377294),(785,1139534415615631505),(787,1040445877024571527),(788,1116994424628682904),(791,1135009373095297180),(793,9298244509318241452204),(794,129207717478605),(795,138550948733084),(796,7933032281490637086863),(798,4464621029226829250616),(799,132506990731433),(800,123709622509772),(801,8929066404872709161106),(802,72540272106377651543695452),(803,1035945575999725773),(804,4722911482202070376473),(805,72846488503903778604712080),(808,76473524289237686672859340),(811,1013428677374058641),(812,1058448728581857422),(813,549502380417671210),(814,1139544862318485724),(815,9187564039926302974112),(817,139104396075239),(818,1859767),(819,1139543212648169648),(821,1085495068646301872),(822,16979992751),(823,136904298930380),(824,120958292803731),(825,596757224307513005136652697692),(826,15101305032),(827,129206576603334),(828,68726725271644),(829,1085491219147604166),(830,12148146336),(832,123709823754385),(833,1053963273178300620),(834,8855450584058294812829),(835,9298244509318241820880),(836,132506990739625),(837,563012083009732682),(838,123709622419609),(840,114363102093451),(841,139103993348301),(843,1139534415280013472),(844,61056436064227560790884384),(846,1058470171139195019),(847,38690238350587407785787421),(849,16309141615),(850,1022377595532795974),(853,132505111175328),(855,8486466158589753508040),(857,15906521293),(860,932341341542989959),(861,115462278439051),(863,1008923428546789520),(864,1139544312227045589),(865,1139544861982859464),(866,563012083009699902),(869,123708816728209),(872,4722911482203211227161),(873,16711622828),(874,1080987064529297504),(875,14765604947),(876,9298240006267967496396),(877,792729753094414482),(879,936862535503724682),(880,1013424279059169433),(881,100616656650385),(882,9335151511563212128460),(883,76473745650166570851860680),(884,14765670427),(887,788225053955334286),(888,132506990485703),(889,132506990485680),(890,132506722107537),(891,1089992070465749194),(892,1090000317541171405),(893,1085491220020101280),(895,1085491220020125856),(896,9298244509318174744777),(897,73148646153821141134328012),(898,136901010129049),(899,8892389116998885998797),(900,9335137998015416770772),(903,76171255940846431783010511),(905,8486479672687237652682),(906,129207180632271),(907,83568722632727),(908,8670987641971212140682),(909,134705946730703),(911,76473708765686172778922184),(913,1058470171206344843),(914,1040445877025063113),(915,16979951784),(916,2072744),(917,1094477525197996179),(918,76171514199766512648708300),(920,9335169527061703000269),(921,16980517041),(922,1139547610023592096),(923,131955220668463),(924,9335174021313870815392),(925,132505715417249),(926,1139543211977146575),(927,1085491218744606873),(928,933990),(929,15704998011),(930,138554572284001),(931,16913350779),(932,16912441459),(934,85771571437601),(935,1058448728716075162),(936,4722803379867624931353),(937,932356186829086859),(938,8486322025257252274310),(939,896312544523829383),(941,14765605011),(942,14564368538),(943,614092012594657280801826586802),(944,92919471218833),(946,1376413),(947,8855274904080005603375),(948,1040428282691272873),(950,1532072),(951,127005807755318),(953,138554706968699),(954,8929066404873044705419),(957,1085481323207401670),(958,1049399193229869094),(962,129206240559238),(963,8265082710607321956496),(964,113813010727054),(965,4612231017211601076286),(966,76171219033847482797203612),(967,1135039063399309484),(969,1139543212648358057),(971,1089992620221554834),(972,9298244509316563935374),(975,129207784546474),(976,113259361722383),(977,1085491220019675289),(978,3210012722242284470297),(979,1085496717980573866),(980,76473450479738993033724076),(981,76473487400253688972263598),(982,842269899086971035),(983,101716571013289),(984,139104597278893),(986,1139539913509036205),(987,10805313552),(988,1085495068646342832),(989,76473487400253686019449006),(991,1139543212648366256),(992,1139540462862172328),(993,132503232192687),(995,1058470170803527855),(996,614092012926716688527107997874),(998,102814538539041),(999,102816753770666),(1000,136901010202784),(1002,623994626140594960057253593254),(1004,563016481593106461),(1005,4169428079254035374094),(1006,4169428079254035619857),(1008,914332989407846546),(1010,88518270001231),(1011,1085491220020134100),(1012,8634040080387332194393),(1013,16912957563),(1014,139103322112160),(1017,83571004678233),(1020,1080981022584717456),(1021,599233709292102788172616417483),(1023,1085491219280551951),(1024,1892466),(1025,128104850071694),(1026,9298280541963685331113),(1028,1013428127618662560),(1030,950307905725915206),(1031,4464548966684519170080),(1032,129206509060238),(1036,69521130766643865874161798),(1037,1499250),(1038,113811198722191),(1040,8671005660219421343883)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573595,get4 s2573595 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573595 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18e28d842b0a2d 0xa8c28a83cf036d 0x146c00f800f010a 0x1de289851900c6) (w 0x145a03ec25f0205 0x169415f84970822 0x1dc387837f003e 0x214151851900c6)) (q (w 0x1de00e801f001e 0x49c28b40a18886 0xa8c28a832d04a6 0x3c00f80850a36) (w 0x28e05085110a26 0x2b6139849702d5 0x12fc298826704a9 0x105c01b81950002))) (q (q (w 0x125c24d868b0772 0x1f4004800b079e 0xb2428b8381015a 0x28428880a3057e) (w 0x145413982790a26 0x21428d85db0546 0x6007801d003e 0x43878443070d)) (q (w 0x21400e82a300ee 0x3a000c01f001e 0x175c270400b81be 0xb8c21480bf0392) (w 0x64c00580c700f6 0x9cc28685090a2e 0xb9c2ea85190bb6 0x7400080850546)))) (q (q (q (w 0x7ec197801f001e 0xa8c000801d00da 0xb6400f800f010a 0xa8c2ed829b0dca) (w 0x7c0078001010a 0x14240ff85168017 0x7ec01bc0bb04e6 0x7400583e50662)) (q (w 0x64403a400b8002 0x1b9c1f28331006e 0xa6c00e80010016 0x7c04282a3053e) (w 0x2e2258001801e 0x145200ec4490001 0x7428880810b7a 0x1774007837b077a))) (q (q (w 0xbfc005851b0a32 0x2243ad86de803b 0x724270401f8bba 0x1a3422485110c7a) (w 0x74151829b0a2a 0x1774000800f05fe 0x76005851904e6 0x1d7c03d81af0125)) (q (w 0x10a406f80e505c6 0x112428883a108be 0x176c1de82c7065e 0x94248837706f2) (w 0xbdc28a85190002 0x2c00785dd003a 0xde38b850c803b 0x11241bd873b0269))))) (q (q (q (q (w 0x3c00e83770002 0x1d7c06481ec80db 0x1124163842f0eba 0x14541de863c80eb) (w 0x224288807500da 0xddc1bd82ff0892 0x3c00e8001004a 0x1b600585190bba)) (q (w 0xa8c14d86510bb5 0x7400585dd00da 0x42208001001e 0x16940e2801e803b) (w 0x7400585dd07ca 0x192000c001001e 0xd04320837d077a 0x19ca005c00f0002))) (q (q (w 0x419b84970922 0x146c21584910256 0x554000800f0686 0x1244215844f0a22) (w 0x2c1a1851b0a2e 0x2e032800f0002 0x2a00ec3a10d49 0x1b44270400b8896)) (q (w 0xc9c13182fd013a 0x11f41e78513069a 0x1464288842b0742 0x8fc0e58445089e) (w 0x146c04782270a2a 0x125c248851704e6 0xcfc1a08343066e 0x4007800b06de)))) (q (q (q (w 0x1c04322400b8896 0x18c11886770a26 0x125c248851908aa 0xd0c28d8337004a) (w 0xd0411385dd045e 0x2c0078001067e 0x960ad805e803f 0x2a439183cb00ce)) (q (w 0x1cb40d8825d086a 0xcfc113822f0686 0x7c33782850322 0x2c2ee80010682) (w 0xcdc2984063801e 0x1774387851300cb 0x18c28a801f0322 0x3c1a1800b0a36))) (q (q (w 0xcdc33c401f8002 0x3c00083430a36 0x1784094850880c7 0x5fc07985050336) (w 0x144c2888273030a 0x10a42138799009a 0x18c1e684090902 0x124428d83370762)) (q (w 0x90c33d8327092e 0x89c11783430d0e 0x1774007833f0682 0x11241c280010016) (w 0x19428a4063803e 0xd0c28d851300c6 0xf2a031c001001e 0x17a012c723004a)))))) (q (q (q (q (q (w 0x107c19a869102fe 0x10d42df8067004a 0x89c33b82430152 0x1c4c142833f0682) (w 0x7c224806304ba 0x2c2ee8001045e 0x7436c4025801e 0x19dc11480250a2a)) (q (w 0x1464224851100c6 0x8bc1a183410936 0x3c00585dd0002 0xc9c1444001803e) (w 0x7c22080008017 0x190416586348003 0x1a0a007c3090e3e 0x9b200ec225058e))) (q (q (w 0x4c43aa401f859a 0x874314862e804b 0x19600084a080c7 0x19e25484a30b1d) (w 0x1512036c1490811 0x163203ac52d06c2 0x143a03bc4a3094a 0x410f407b81ae)) (q (w 0x206000836680fb 0x10241d783d501e5 0xac41be40858816 0x24e00082768113) (w 0xda2033c0670b29 0x76c0e8409d8002 0x28e15886568143 0x1452054c3d10de5)))) (q (q (q (w 0x1562056c50b0526 0x156a05fc55b0952 0x145206bc5530956 0x222081c5190952) (w 0x12a42bd408981ce 0xa5c26e41098afe 0xc342ec411b8952 0x19e03b8066824f)) (q (w 0x1de26a80f7099d 0x4f62a984a70ab9 0x14e20aac1310011 0x15da0adc57b01ee) (w 0xbaa0b3c7450daa 0x41b5416b8002 0x65600082ec830b 0x9f20cbc00105dd))) (q (q (w 0x413d419d8002 0x6be000878a8357 0x1b120dbc0010b69 0x440741b98002) (w 0x746000869e838b 0x1a62009c0010025 0x19d417b40018002 0xde01b85068417)) (q (w 0xc3c15183990e25 0x8a60a78408843f 0xd7204cc0990329 0x50c204423f81ee) (w 0x110428b414387aa 0x6ae12981aa8493 0x19d212ac22d032d 0x672133c2190362))))) (q (q (q (q (w 0x94c3d0850b091e 0xebc23682d9065a 0x14420cec1f701e6 0x94e15f850b04aa) (w 0x8340a287a70d06 0x644023819d0a1a 0x111c22280370886 0x1f9c1bb8291044a)) (q (w 0x37c07280e704ce 0xb8c129850c828b 0x110c0a284370366 0x111c0728445006e) (w 0x9520a2c2670fce 0x10dc0d982e3057e 0x1bc02682e901e6 0x37c023850d0c6e))) (q (q (w 0x141428882910fce 0xdc1338377028a 0x111c22180e5088a 0x130407d8060833b) (w 0xebc40287d50cb2 0x6ce02381f70eda 0x14140d9819d0a15 0x99c10c80e7028a)) (q (w 0x11b20a2c26705ee 0xc541be82df0806 0x9242068145043a 0xc6c33a8314828b) (w 0x101417d866e833b 0x119c0ce837506e2 0x1114124840d028a 0x43e00c810e828b)))) (q (q (q (w 0x19d20cec2170289 0x11ac0ce83150b9e 0x19d41bb4145828a 0x6561168194833b) (w 0x6c424e821f0415 0x58406581628367 0x94e33a83788197 0x19212ac27506f9)) (q (w 0xe7c1c8426787da 0x9de13a837a84e7 0x19da13dc4470025 0x121a120c2470482) (w 0x4d2123c3c707aa 0x89415487070756 0xacc38441358442 0x9f624684108443))) (q (q (w 0x1be2078c0f10a31 0x16c40c4281881a 0x4ee09d813f0006 0x1a0a13ec38104f9) (w 0x1f22143c2d50976 0x1c0a149c4270cca 0xd5439842978686 0xa7e2e786968537)) (q (w 0x1bba03ac2f500e9 0xf403042c3825e 0x102201ec61f01f2 0x1f3c10e40f9854e) (w 0x102a164c13302fe 0x43c0b042d18756 0x21c0d3410f82c6 0x28e18e80a2834f))))))) (q (q (q (q (q (q (w 0xf1a169c0e30bb2 0x41c35c42d98322 0xb8e0e4839285bf 0x11c4173c3f300c9) (w 0xbb61fb85aa85d7 0x1d9a177c5f70a31 0x55e0ab815909ae 0xbda0e8c4a703a1)) (q (w 0xe241ce42f18c82 0x200c1da42f38892 0xbd6221839d0806 0xcba007c30d001d) (w 0xcba17dc32d0fc2 0x22e220841b0116 0x186a184c2070bf1 0x1da2189c0ed07ba))) (q (q (w 0xc1404c431b82f6 0xc9e18080808133 0x3042cb871b0cb9 0xe402542a18542) (w 0x12e12e869c8073 0x96c34981cb0ded 0x1a1415b425b844a 0x199c08e85c2856f)) (q (w 0xd3612e859e823b 0x4cc0b181130b51 0xc5c18e871e8227 0x1ce0708072862f) (w 0x143a13ac59d04e9 0x175218ec515095a 0x4cc1e3435d8e72 0x35c023813c86cf)))) (q (q (q (w 0x4f6253851a81af 0x39c1b4c17d0439 0x10e001804286d7 0x19c07386e30e51) (w 0xd0c2fe436f8bfa 0x111c081827a86e3 0xe26177827a8703 0x17e413d438d888e)) (q (w 0x12ac26e4391888e 0x1544394439389a6 0xe7622687ba8733 0x11c1cfc5fb0025) (w 0x10221d0c38d0702 0x73c0e682a3033e 0x67c10d87ec833f 0xa8c3f6419f8546))) (q (q (w 0x108412285fe8437 0x89c1d9875d022e 0x10241ed84510c82 0x176417b82190cd6) (w 0x67c15180470412 0x1cf20cfc21b01ce 0xe8410d819f0e76 0x67e2858381071a)) (q (w 0x91600984a30ab5 0x35e1c080d704f5 0x3cc30f81a90079 0x9142ae82070406) (w 0x67c0bf836b028a 0x35e13d80d70702 0x3cc2ae84510625 0x7340e981cf048a))))) (q (q (q (q (w 0xe040cf817f01ae 0x3cc0e0860c81af 0x3cc18481cd039e 0x7340e981cf0026) (w 0x70639483908353 0x4c2fc83d106bd 0x9a42268447070e 0x70407780ed0c3e)) (q (w 0x9a20e0c17f08a2 0x736077863707a2 0x19ac22383df0765 0x6cc04641cf8546) (w 0x53c0e68729039e 0x70415180df0812 0x35c0d4821d08a2 0x35e1c0819f02fe))) (q (q (w 0x35e06b81fb0719 0x11d20a7c1ef0f59 0x1ee20cfc1d703f6 0x19043f341a98566) (w 0x1a0a0d9c2c50686 0x7ec3a141c1857e 0x89438341cd8e8e 0x74e1a58730839f)) (q (w 0x4320ebc21305d9 0x11dc0f3410d8c06 0x84e18f831683cf 0x5a122c223056d) (w 0xc3c007401781da 0x8961128244801f 0x91a00bc173002d 0x5dc01e41738266)))) (q (q (q (w 0x916224819e807b 0xc8a045c08b084d 0x8cc146424780ba 0x9a606f83788467) (w 0xd0c11681c102d5 0x114413e85108383 0x74c13c8683057e 0x56213dc0d70026)) (q (w 0x86437942b3809e 0x9ec24483990b2e 0x7042bc427b8a2e 0x114413d856f0ac6) (w 0x70606b827903a6 0x7043f4827d0a51 0x145c07282bf08a2 0x74c34180130956))) (q (q (w 0xd0c06b827908ae 0x143425c85108383 0x114400981c108b2 0x74c1a18683057e) (w 0xa7c06b827908ae 0x1a0c0d9829705aa 0x74c06b82790686 0xd0c1c441c188ae)) (q (w 0x7ec1c4427b873e 0x46e08d851484fb 0xa5e26e84a909b1 0xbec30d80050079) (w 0xf441ce814b02fe 0x9f413d80d704f2 0x1cc201ec38908a2 0xa1a0a5c683089a)))))) (q (q (q (q (q (w 0x9f63f686fb0552 0xdbc3fc844d0bbd 0xde410184af04fa 0x4c06b82790fda) (w 0xa1e13d839f0712 0xbfc0b5c0ff02d5 0xafc3f3850d0553 0x7040a5801d0596)) (q (w 0x14640818451007a 0xe2414380df01ce 0x35c13c801304f6 0x43a009c447073e) (w 0x1c030403d825e 0x4f428740d7800a 0xcc43cb8334825f 0x52e10080a6827b))) (q (q (w 0x67c3b9834b04b5 0xb601680788383 0x1e627b847309c9 0x144a12dc4410905) (w 0x19d20dcc00d0372 0x143a051c0e30146 0x6e428d40e38f9a 0x16bc3d741b98a2a)) (q (w 0x45408f87d50372 0x7dc0be836b01e6 0x6e60f1815103ea 0x143401b83050329) (w 0x7ec0dc80e2832b 0x38c050876c81c7 0x65427041b9819e 0x57415a8224832b)))) (q (q (q (w 0x1b2c4048641054a 0x67610f819c82bb 0x139a095c12b0815 0xb42ec41e387ea) (w 0xd6407781db0d1a 0x1c2016c35506a2 0x1b0411040398072 0x73c320407187a2)) (q (w 0x1c54120822681df 0x72e0e583ca839f 0x1d3a110c2730815 0x2dc2d242258b6e) (w 0x88c40882c70842 0x71618081c48483 0x11613080450791 0x96001805b0049))) (q (q (w 0xde2130c3e900f9 0x4e2139c37b0a42 0xf4c0a18409013e 0x27e14e83bb04b2) (w 0x19f40fb811f01e5 0x3740ae4139843a 0x50e18081d081bb 0x5761bc86810cdd)) (q (w 0x1e8a12cc31f0209 0x19d213dc73f0cea 0xa1e18a83410cbe 0x1f2152c04b0e31) (w 0x9dc2e4407d87da 0x95612a837a84ef 0x189c14783c305e9 0x182c11c810705be))))) (q (q (q (q (w 0x2c432e423980ba 0x9ce0728272856f 0xb2e07681170531 0x6d2118c2310ef5) (w 0xe541e342df8686 0x173c1a942ed880e 0x394370427584ea 0xc161ff80ca85eb)) (q (w 0x94a184c5ef0a2d 0x12640f242538112 0x13c2187c19303d2 0x12ac25684f5008e) (w 0x16412e82348627 0x138c27784ed09ce 0xfb41f383e907d6 0x8540f184ec862b))) (q (q (w 0x19418a84f1089e 0x61c0678055023e 0x4c100820501e6 0x1e40798187043a) (w 0x129c0fc82050402 0x13ac067820909ee 0x15627580d300f6 0x1e6253831309ed)) (q (w 0x61e29c84ad0a65 0x19c203cc07909d5 0xd0c0d681a30106 0xa7c09386fe8107) (w 0xa7c1a1827c824f 0x129428d41a38436 0x14240fd81e38a2a 0xbba13ec5130252)))) (q (q (q (w 0x9f40a2850903f6 0x17ec094c5130252 0xa7c023812e853f 0xbba094c12904fa) (w 0x1104081427d828a 0x6b400981fb034a 0x11040d2429f83c6 0xbbc0a2829e834b)) (q (w 0x8fe11f8510853f 0x4c14f81fb0105 0x4bc02385fa8107 0x150c255854c853f) (w 0x63c09481e48627 0x7ec0238313091a 0x796041812f0106 0x17f40b381fb0349))) (q (q (w 0x20c0f281ad0026 0x59e32d85168107 0x4ba0d2c48d0cb5 0xa8c13b41ad84fa) (w 0x9de151828a83cb 0x6b213ec06f0a19 0x864335428b8686 0xc5628581ad0436)) (q (w 0x15e17b844f00ad 0x80c22a83ab01e5 0xb7416a82930f62 0xbdc1268057064a) (w 0xa2c18a850b0bae 0x6b402380830026 0x1ca40d64057853e 0x5341598392849b)))))))) (q (q (q (q (q (q (q (w 0x14f407b8493091e 0x88429e428b8026 0x8860c480470026 0x10f421383031019) (w 0x88414586bf085e 0x4a4225850d045a 0x15c13c80470106 0x20e1c58385035a)) (q (w 0x11c04184490c2d 0x196c1894083835a 0x11c29e848d03f6 0x4a404185170026) (w 0x20e0d68729035a 0xdea110c1ad0686 0xd8c02787ff0f6e 0xbcc00a802e845b))) (q (q (w 0xeac1688123055e 0x56407a80f70a22 0x4c249848f0a0e 0x39c07281890252) (w 0x9340d1822d042e 0x15c04181ad0442 0x15242568542802b 0x15e2078248805f)) (q (w 0x1de03b816d02b5 0xba041c0150205 0x1240eb41238cb6 0x56600a81290a22) (w 0x39c39a862302b9 0x56e009850681cf 0x5660ad844302b1 0x1234017844102cd)))) (q (q (q (w 0x56c0fd80150252 0xbc0738158805f 0x5600a81e30106 0x4c2228037047d) (w 0x142422085170326 0x51422181e303f6 0xbbc017c0130a0e 0x4a60c683a28107)) (q (w 0x5660c682b504a9 0xbba0adc72900cd 0x40a0aec02f0e52 0x540ae80830f26) (w 0xbc0814167805e 0x1c40fd87aa82db 0x20c0b3816d026a 0x540a8802f02ba))) (q (q (w 0xde4188827c805f 0xa5c02780e5005a 0xb4c2eb80bf0236 0x1ca4084802f00ce) (w 0xf5c1c1404f80ce 0x1fe411382130b4e 0xb41bd84af06f2 0xb4c2eb804f02b6)) (q (w 0x5401780e500ce 0x13e072827a805b 0x2ca016c02f005a 0xc40028011019a) (w 0xdf4300806b0496 0x394382810506f2 0xbc01681df063e 0xc74023812f0023))))) (q (q (q (q (w 0x1e9403c402d8022 0x5433185f8805f 0xc6008802d0bfa 0x540a881fb028d) (w 0x4401685f90bfa 0x1ca43be868880cf 0x542fc83d1091e 0x14f430b80f70bfa)) (q (w 0xdfc0098011005a 0xdc2008c03100ce 0x48c0c340158162 0x11c22083430a2e) (w 0x4940fd8013091a 0x17f440187be805b 0x1414101820701e6 0xb400a40318022))) (q (q (w 0xf1c0c88014805b 0x145a00ac02d0912 0x16b40e9402d8832 0x197415082b90f0e) (w 0x87403485fd07a2 0x17f433382ad0152 0x5407981fb0062 0x80c0088505040e)) (q (w 0x200c06b82fa8063 0x1efc04881290876 0x7ec104865d07a2 0x80c103801501e6) (w 0x40c00885050062 0x123414a8160802b 0x145c0c980110a0a 0xba018c0150882)))) (q (q (q (w 0x1214236866f0642 0x57c08b82d90f3e 0x3cc0c9803101ea 0x141410386d30406) (w 0x14340c884930022 0x542208517088a 0x4c28381fb0a12 0xc7412c8036805f)) (q (w 0x1422018c013088a 0xbc0b18125034a 0x1414220851703f6 0x4c28380150022) (w 0x5600885050cda 0x81c00885e30a09 0x3d4107402f8406 0x44282848b0292))) (q (q (w 0x64c017801503f6 0x16643fd40678a2e 0x10cc23283770dee 0x504222803100ce) (w 0x540fd84410596 0x1ca43e881dd008e 0xc60088505005e 0x58430e82110011)) (q (w 0x81c00885050276 0x72033c01503f6 0xb2c20587b906e6 0x540fd80670206) (w 0x141410e84490062 0x112c167802f0022 0x1ca400a81fb0232 0x40a00ec0110a0a)))))) (q (q (q (q (q (w 0x63c10740678062 0x12140a4842701ea 0xb2c2258407006e 0x11241c2801d00ce) (w 0x48400a81fb0026 0xbc00885050e52 0x115404b82fc803b 0x84407e820f0476)) (q (w 0xabc1ba814901ea 0xb2c335840b080e 0x81c00885050026 0xc4394801503f6) (w 0x7428b8193005e 0x40a033c0310206 0x7ec033821d055a 0x4428280310e52))) (q (q (w 0xb1422a4067805e 0x101c3dc814901fa 0x7403381030596 0x141400980310e52) (w 0xbc00a81fb0022 0xc7200ac5fb0023 0x141c0088015008e 0x460fd85090026)) (q (w 0xbba00ac1390b65 0x440f1401d8022 0xbc0a2812e805f 0x194008c01d0022) (w 0xbe3958516803b 0x1ea018c74f0a09 0x5d403f406581c6 0x1ae008809280cf)))) (q (q (q (w 0x146203cc011036d 0x66c28b407f8fe6 0x24621885168107 0x145a049c5b70a2d) (w 0x107428b4097883e 0x2ce00881848163 0x1182040c0110101 0xb1c28b40bf8022)) (q (w 0x38e1678516819b 0x272081c4230a2d 0x103422a409d8022 0x4260d08516820b) (w 0x192208bc40d070d 0xd1c28b41198022 0x4861fd85168237 0x1dd2091c40d0c85))) (q (q (w 0x10342634129881a 0x4e63518516825f 0x1dca080c1010a2d 0x109428b413b881a) (w 0x600880008283 0x145a0a2c40d0905 0x103414d40b5816a 0x56e00887508293)) (q (w 0xc9a0aec01105d5 0x10340cf415f8022 0x22e045851682cf 0x70209ec40d0279) (w 0x1c428b416d881a 0x4ae008812a80e3 0x145a0c2c01104cd 0x441734187844a))))) (q (q (q (q (w 0x62620681a68023 0x520c7c2410a2d 0x3400e401582fe 0x14120cfc0db0337) (w 0xcdc04041a187e6 0xa4419b809c8347 0x696067867c813b 0xd1406f83a504d1)) (q (w 0xf8c1378288834f 0xa9c10a80f9072e 0x7fa0d6c05902ca 0x4b408741b78176) (w 0xac039410f81da 0x1ce0c6814d044e 0x6341ed82710811 0x2e410180288383))) (q (q (w 0xa616d82e10b8e 0x89c039802b0071 0x143c0698029029a 0x33c05381c1031a) (w 0x3ca014c34f040e 0x61428a402b8142 0x1ce069850e8073 0x28610380a10e4d)) (q (w 0xdda05cc18904d9 0x73400e400b8016 0x706281801d801a 0x2e16285db0015) (w 0x520e9c1db0b99 0xfdc3a0401583f6 0x29c0af41d78a0a 0x1f0c33341dd8a1e)))) (q (q (q (w 0xa442d08337036a 0x50c05980810a36 0x56c28640818602 0xcc0b3415b89c2) (w 0x78e0a684088067 0x31e198875b018d 0x44c174835701e5 0x3b401e41138266)) (q (w 0x3b61fb819a807b 0x66a107c7370335 0x3411542118a06 0x20241aa837a8427) (w 0x6f600681bc842b 0x6ba0dfc00d037d 0x342f941af801a 0x55e0068156842f))) (q (q (w 0x6120aec00d02b9 0x340084185801a 0x3600680388023 0x18a01cc7b502e5) (w 0x10c09e40638026 0x206c12f800705ca 0x1e22021c4510a3e 0x14c0ab417384be)) (q (w 0x1043aa4157809a 0x16c12f82350006 0x16c12f87890086 0xe6c01087888443) (w 0x16c11084150ea6 0x66a010c25f0006 0xd0417a405b82ce 0x12a110c273045e))))))) (q (q (q (q (q (q (w 0x66402d4225812e 0x8428281170096 0x12e227825f0612 0x664029807702ad) (w 0x30404d825080a7 0xc03a816900a6 0x5cc02680210a0a 0xcc416b80430096)) (q (w 0x4f4400825f066a 0x7ec12f804b000e 0x14e0ae8512809b 0x84282804d0a36) (w 0x1c09e8335044a 0x2082003c25f0096 0xec020825f0396 0x1d0c035403b800e))) (q (q (w 0xec0cc80418a12 0x1c06280210a0a 0x51430c40219002 0x2ec28380210a12) (w 0x1e0218007018a 0x86003833b0011 0x66a01dc25b0335 0x11404f404387f2)) (q (w 0x1aba022c29d07a6 0x17b40cd404b8ef6 0x1d6303819a809b 0x19f4205811f03c1) (w 0x5ba03bc17f043a 0x17ac31f83370996 0x110c3b285cb0a32 0x4e42f686070326)))) (q (q (q (w 0x5940b08059024a 0x3f43b2409b82fa 0x5c00d409f8c0e 0x164055810701fa) (w 0x1da00bc17d013e 0x1454153867d010a 0x5c28882bd07d2 0x5f4283809b013e)) (q (w 0x1ec03985090026 0x2ac1b180cf00ca 0x14640e4812a802f 0x141c33383a70222) (w 0x144400982a7031a 0x1ec289850b0a2a 0xfe40d080ab03ae 0x5c28283f707da))) (q (q (w 0x74c079401786c6 0x1ec06782050402 0x10b4282401b86c6 0x1ec00d851507da) (w 0xcca00dc74d06c6 0x19611180bd016e 0x34a03bc44f0a19 0x7e43f5409b8412)) (q (w 0x34c00b809b0336 0x26e3f5819a802f 0x27e16680bd0615 0x152055c3690a09) (w 0x18a00bc363002e 0x6e406e817d088a 0x190434b4055819e 0x15410a82ab0562))))) (q (q (q (q (w 0x9d437f4055819e 0x1fac0bb819b0bda 0x69c0fc87650412 0x143c067805501a2) (w 0x5c2874055802e 0x19d4340401781ba 0x33c129830d0c82 0x34200bc01700e6)) (q (w 0x18e00b807b068a 0x83c10487490169 0xdec37f864104d6 0x1ec0d3806306f2) (w 0x154282801701a2 0x17ac28d4017819e 0xcdc22280558a32 0x5c18883790686))) (q (q (w 0x5a031c24f019e 0x1ee3b280cf0ec2 0x81c28d87d9049d 0x76c0ef80f30a32) (w 0x13e4031850f002e 0x60c10e407b80f6 0x3ca03dc07b019e 0x1ee00b807b087a)) (q (w 0x2d63d48793022d 0x5c03d81d50691 0x2de0d2807a802f 0x2dc0be81850a09) (w 0x1faa00bc0170a2a 0x7d403d80170406 0x6c0cd401780f6 0x7e423d87eb0a1e)))) (q (q (q (w 0x1ee0318017014e 0x1ec28d8209014d 0x16a00bc063002e 0x5d4282406381b6) (w 0x29e096850480f7 0x6ea05bc2e90a09 0x15c0df40d1806e 0x141202bc0f704fe)) (q (w 0x5c401e40d38226 0x1f1c282403d8026 0x41e0a2819a81bb 0x78a087c175021d) (w 0x58c28241138302 0x4961808076823f 0x4ae15085970655 0x31a096c2310415))) (q (q (w 0xd0c2ea83310192 0x1c92064c00704ba 0x143209ec675045e 0x1e42a14157849e) (w 0x58e281805a82bb 0x1c2064c1cf0191 0x2c40a34071826a 0x23c3c3832d0cba)) (q (w 0x2a433381e30b2e 0xcaa047c3d10236 0x57c0e283370522 0x2c623480c88153) (w 0xa8c3cc84c504ed 0xa84378804a826b 0x97412783d10256 0x55e0e281568097)))))) (q (q (q (q (q (w 0xf4408e811b0299 0xf44349864a823b 0x1b94359848a829b 0x104c20b8429057e) (w 0x154c1f5857082bf 0xa040e7828482df 0x3ca0b9c017019e 0x5dc0be81710296)) (q (w 0xaea0a5c0cf043a 0x144a0b8c37b095e 0x11e428941758342 0xa3c3ab875482ef) (w 0x60e054850c8303 0x63c11e4199849e 0x63e1a6836d044e 0xc1c21581c9017d))) (q (q (w 0xadc016814c817f 0xf4408d817f0226 0x4ec0b680c88227 0x7b41df81d88193) (w 0x1b0c066810d065a 0xde425782dd064a 0x4361a1843f0b8a 0x90c02f817f0cd5)) (q (w 0xd0433a81cf0112 0xcf421a86770656 0xda02fc2a3000e 0x11a40e74089849e) (w 0x9ac36b816a8237 0xde41bd817105fe 0x19f408a80f28277 0x5f40b282c30156)))) (q (q (q (w 0x146202cc15100b2 0x93c28680a90492 0x14640a281988157 0x456287825b0e86) (w 0x110c22781830a31 0x5961f48511029b 0x19da0b6c50f0a2a 0xa8409583d10de2)) (q (w 0x4ae08a819b02da 0x4fc33e876901e5 0x18140d0820702fe 0x66c0958513057a) (w 0xd92095c007022a 0x14340108301066e 0x110c22782390a32 0xfa41f685110a0a))) (q (q (w 0x412010c1010a2a 0x1b4c1068009013e 0x5fc10e867d0bca 0x4c08b82a5007a) (w 0x146204fc25d000e 0x53404f40a98152 0x30204fc51b0042 0x83435580e300ca)) (q (w 0x63c33e80f3103a 0x114127803d02fe 0x8404f880103ae 0xc3a010c51b04ba) (w 0x2004032c21d038e 0xaf430281a102fe 0x4540cd80210a26 0x141c095850f0a12))))) (q (q (q (q (w 0x181c08340218026 0x71403b409f8042 0x110c0108519015a 0x5bc0ae4077813e) (w 0x138203bc02100ee 0x13e4282842d017e 0x146c03c87d907f2 0x84284850b0a32)) (q (w 0x27c03b86630886 0x5fc03240778a1e 0x132032c3f90a0a 0x182403c409f828a) (w 0x1de03b80210a12 0x55a015c03d0055 0xec28c403d815a 0x842878139007a))) (q (q (w 0x1ccc04740ad80ee 0x66c3f5808f8226 0x1dc0108139015a 0x6540e987268203) (w 0x4c28585190a22 0x81c1278113808e 0x1ac28441159002 0x2b408a84df0272)) (q (w 0x141c01080770202 0x59408340218026 0x66a035c5150a1e 0x27c03581670c0a) (w 0x1de0b3815e80d7 0x146204fc06b0155 0x924035809f007a 0x10201ec50f00d6)))) (q (q (q (w 0x1ac400803d0a06 0xa4403f80b2807b 0x1ae023831901c2 0x64c08b8295078d) (w 0xb432e409f87a2 0x7740408337028e 0x82412784f90a1a 0x3c4284806b013e)) (q (w 0xb601e8021040e 0xb423b804b011d 0x6d2016c03d0a12 0x143407983010346) (w 0x3c4016844f0f26 0x26c016c03d040e 0x44403f82e28097 0x56a035c4e10a32))) (q (q (w 0x8040428291088a 0xb401080d900d6 0xfdc282803d02fe 0xd6a035c04b0a22) (w 0x79c05d825d0582 0x142408b806b0326 0x12c01e8607005a 0x405e881c80d7)) (q (w 0x1414303825d031e 0x1434180851107ee 0x40a184f88003 0x114124850d0a32) (w 0xf4303806b049e 0x6016851b0096 0x200428d80bf0a31 0x8406c844309c2))))))))) (q (q (q (q (q (q (q (w 0x2002010c001005a 0x13e419c800101aa 0x110c016851b0042 0x116c0f440018002) (w 0x5fc14c80f5071e 0x18440c985050826 0xaf428885090022 0x4610380f10e86)) (q (w 0x1d0c010c2bd0335 0x3f4393402d8002 0x66c0d0817f0532 0x81c01680010a26) (w 0x9140cd4045807a 0x1d940e884f88097 0x146c2a38519024a 0xf40168245008a))) (q (q (w 0x143c01684430002 0x324127811a8003 0x41a016c5d50336 0xf628a851107d2) (w 0x1f7428282030055 0xb4c266824f0a1a 0x93c08640458a22 0x142c01e8209008a)) (q (w 0x145428883e9005a 0x11612780b0805b 0x93c28680ff0131 0x394270803d008a) (w 0xfa400e8519005a 0xde2016c5150a22 0x2007c343001e 0x4ec286403d805a)))) (q (q (q (w 0xd0c073835d001e 0x97400380c6801f 0x1243d08360808b 0x3fc0d580c68093) (w 0x11140c8850d00a2 0x142c3f280490a0a 0xd0c00780df008a 0x145428883e901ce)) (q (w 0x18440c98076801f 0x144428483430492 0x3e000803d001e 0x145428882610a35) (w 0x3e007803d8a12 0x17d2035c17d0a09 0x3cc21d8071036e 0x81c1a182df0cba))) (q (q (w 0x86403640718a12 0x6f407a80f70a0a 0x4427080890392 0x14442eb82a30436) (w 0x4c03885130a32 0x1fe093811280ef 0x65412780110a25 0x1dc285807f01ca)) (q (w 0x4c10385110a32 0x46000800f00e2 0x1de007805f0001 0xac33a86ff0329) (w 0x5fc12a867d055e 0x1432015c5110026 0xabc03786750dfe 0xd840b482550522))))) (q (q (q (q (w 0x56401585050f42 0x1d2015c50b0a22 0x4600887eb00ee 0x4600881cd0041) (w 0x6c40ff86750dd1 0x15c282817f0492 0xdc07f8197057e 0x17c28584450a1a)) (q (w 0x1424288828701ca 0xeb434340378026 0xa8c10f819d06ee 0xdc12d802080af) (w 0x40078011006f 0x113c09781ce801f 0x20040a2804d050a 0x142400980d08023))) (q (q (w 0x113c28c84e10392 0x136400801101ca 0x1412037c1330a09 0x3ec282405d80ba) (w 0x1de0b0850480eb 0x141203fc17b0a09 0x4c4282408182fe 0x2260bc8504810b)) (q (w 0x1412047c2f90a09 0x179c28240998252 0x2ae3e18504813f 0x1412056c6db0a09) (w 0x200c28240b1903a 0x2ee3d685048167 0x1412028c0510a09 0x32c282406d80da)))) (q (q (q (w 0xe601c8504817b 0x141205fc2c90a09 0xc6c28240c786ce 0x32e0a785048193) (w 0x1412068c2470a09 0x9428240d5830e 0x36627d8504804b 0x141206fc3050a09)) (q (w 0x19c28240e1861e 0x39e0aa850480cf 0x1412050c0a10a09 0x6b428240f1821e) (w 0x5600a850481ef 0x1412019c0330a09 0x54405a40fb8386 0x3f60a88174816b))) (q (q (w 0x141207fc1810a09 0x16428241018296 0x5e00b850c80b3 0x82403980350e99) (w 0x26a01ac0010a1e 0x144428a803507d2 0x28405a811c806b 0x42c039874d01e6)) (q (w 0x81c1e880290412 0x26c2878001019e 0x16400d4029806a 0x144406783f70c0e) (w 0xa628780010052 0x142401481770041 0x6c03580e08043 0x143c08081c70336)))))) (q (q (q (q (q (w 0x8440080010a12 0xa60108801028a 0x51401486630019 0x1e3201ac0211002) (w 0x62c07c821d0eca 0xfe400d850b031a 0x146c03e851500f2 0xa400080cf006a)) (q (w 0x84400850f0a12 0x407e80408003 0x600985070052 0x176c38a82690089) (w 0x412e813d0656 0x86007804b0037 0xd7410d80110059 0x26c01080cf0002))) (q (q (w 0x1c40164011803a 0x13400040218002 0x1e4c1a187c08053 0x84103802907a2) (w 0x33c01540218002 0x1464000800f007a 0xa40d788008053 0x4428c80210a36)) (q (w 0xda008c01d0076 0x6c28840298886 0x145430285ed07d2 0x5cc303402b8022) (w 0x3e0088001001e 0x46433a873f09c1 0x113c151850d06f6 0x142a016c02b0002)))) (q (q (q (w 0x4424a802d00ca 0x382016c5090056 0x6c28583f90102 0xb407284e10392) (w 0x40108111001e 0x14240158011092a 0x1904286400f8a32 0x19ec17b821704de)) (q (w 0x3d41cb867509c2 0x79403683a901ca 0xa8c04084090816 0xaf4289860907e6) (w 0xac00880010026 0x3c02f81388037 0x4400085190036 0xf54176400f8056))) (q (q (w 0xac014800e8023 0x600985070002 0xa0412e81cf0259 0x6cc341400f889e) (w 0x86066832e8037 0x2014c0ed0a21 0x45c06c802b83f6 0x98c0a0402d8002)) (q (w 0x2ec03a80d50062 0x7d407980a500ee 0xac000806f03ee 0x2201ac02d0063) (w 0x3fc090803780ba 0x4037802504ba 0x97406e81171036 0x7e400040258002))))) (q (q (q (q (w 0x7cc04c80b88077 0x201ec00106ae 0x7d400040418106 0x12e0fe8000808b) (w 0x2026c06f0001 0x31400040598126 0x196061800080bf 0x2035c1f10001)) (q (w 0x29c000406d83e6 0x1c6042800080df 0x2039c1f70001 0x7ac00040798212) (w 0x20e0f7800080fb 0x2017c02f0001 0x26400040858d76 0x9e01380008127))) (q (q (w 0x204cc76d0001 0x2ec00040238046 0x28609b80008137 0x201cc0390001) (w 0x31c00040a5817e 0x25604a8000814f 0x205ac0cb0001 0x35400040b98246)) (q (w 0x2fe06c80008177 0x2061c3570001 0x3c400040c581ce 0x5600a8000818f) (w 0x2019c0330001 0x23c079400181a6 0x30c05bc0b7011f 0x34e01a82108197)))) (q (q (q (w 0x31402c80e30115 0xd40e680d280b3 0x3a431c80b2806b 0x26407b8633020a) (w 0x20400a802b0076 0x13401a80c5018e 0xa3404e832e8077 0x34204ec237058a)) (q (w 0x274082407f80fe 0x54c3c48257044e 0xee01a803b00ba 0x14340b583010a31) (w 0x143c01d819e813b 0x23201dc04d039a 0xd4063807f0102 0xee041803a811b))) (q (q (w 0x3040a98647044d 0x2404e80b380ba 0xafc07180cd0a1e 0x93c03880350116) (w 0x22e02683850076 0x3cc066809103b1 0x1fe127807f0166 0x22c0328009033e)) (q (w 0x31c1c2803b00e2 0xee02681cd006a 0xea02dc04d00b5 0x20405a403b80fa) (w 0x1a4052407d80da 0x405c80d70dea 0x22e040809a80d3 0x29c048c0df00d2))))))) (q (q (q (q (q (q (w 0x9401d8035022e 0x9c04b80a0813b 0x2b403a80bb0f0a 0x1e405580f300ee) (w 0x31c04e807d0082 0x3ea04ec03b006a 0x23c19a80bd0506 0x1b404380ab01e6)) (q (w 0x31c05c803d0186 0x12c0468008810f 0x26c032805f0156 0x27401a803b010e) (w 0x12e04e8167033e 0x2401f81030109 0x3cc03b811f00ea 0x1f402080790156))) (q (q (w 0xd4063803b0096 0x33c05280348077 0xd401d80cf002a 0x9404882d8802b) (w 0x5401a8249009a 0x20440280988077 0x5401d8041808e 0x2da00ac013006a)) (q (w 0xbc061800900ba 0xee0268162806b 0x152016c02d0491 0xb3404a85f5066e) (w 0x11e0628105002a 0x9402380870421 0x2a023c1170066 0x17d408285d3046e)))) (q (q (q (w 0x4d4108400b80ba 0x11c02e87890016 0x45c00a80250066 0x13400f80c48017) (w 0x1e3c04481a8803f 0x3cc03085f5067e 0x29c01c82cd012a 0x2e406180010f3e)) (q (w 0x7e049801f007a 0x412019c04d00c5 0x2c08b8015003e 0x2c01980b8803f) (w 0x89a002c01f000a 0x82005c5db0466 0x174005401f867e 0xe14127805908d2))) (q (q (w 0x7c0038025006a 0x25c0284007802a 0x27c03b400b804e 0x30c00580bb0032) (w 0x162000c04d0002 0x40c036400b80e2 0x1400083850016 0xcd401f80ca8033)) (q (w 0x2c01780090032 0x260028001070a 0x99413582a906ed 0x9b415f83430662) (w 0x2c3a3819e8017 0xc127850d002a 0x1400380010012 0xe05e866a8003))))) (q (q (q (q (w 0x1602e82370519 0x41400280650189 0x400a803b0546 0x160268167033e) (w 0x100408280ef06ed 0xca401580bf01be 0x541e580a70136 0x2c40474007822e)) (q (w 0x414178801a8013 0x541a182110292 0x4002800702ce 0x58c01b81348017) (w 0x1c032805f002a 0x67c0058001000a 0x4002800702ce 0x1e01281c0800b))) (q (q (w 0x1bc032807f0189 0x14000800700d6 0x22003c025070a 0x26032804500e6) (w 0xc2003c0070002 0x1340454005800a 0x13404580008017 0x36c00e4001800a)) (q (w 0x1a2000c0070002 0x29c04080df0006 0x400a804d005a 0x15c0b14003822e) (w 0x40cf80150056 0x4124800302ce 0x4005802c8007 0x1040018163000b)))) (q (q (q (w 0xe0018001000a 0x4c00182490001 0x134302805a8003 0x3ca001c0011002) (w 0x407580c300e6 0x151c04c40038006 0x13400180010056 0x2ac0088066800b)) (q (w 0xc06480c301e6 0x8a2003c0050002 0x14036400b80f6 0xcd4141800a8023) (w 0x30c065818901e6 0xc00880c9007a 0x200400380050002 0x1604180038002))) (q (q (w 0x1e00280090005 0x17b428d80af0335 0x1e00380010056 0x14003808b0005) (w 0xa4000c00108a2 0x11bc015851a8007 0x2bc02140038006 0xc000851b0a16)) (q (w 0x61400040058056 0xc015851b015e 0x2a428740078a2a 0x113c00784430a1a) (w 0x14c0038003000a 0xe01580010a36 0x11bc06782870019 0xc011802b0a36)))))) (q (q (q (w 0x13c01140058002 0x4642704007800e 0x1428c8111000e 0x5c009802b0a0e) (w 0x1612480038006 0x2002003c003049d 0x84c28c40098006 0x2400084e10a22)) (q (w 0x141c00280070a1a 0x1f6c29740058026 0x13c29a84cf0a72 0x8c051824f0a1a) (w 0x1e00980050006 0x2600282210045 0xc009876f000d 0x1243a040078012))) (w 0x1e840038003009e 0x8c00280a30012 0x2 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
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
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h15 h79 h94 h95 h96 h109 h111 h123 h125 h128 h184
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u140 := (R Z3434 u209 209)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2573595 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u96 (R u94 Z1538 94) 96),Z2901,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z447 65),Z1985,(R (R Z3200 u30 30) u190 190),(R u65 Z447 65)⟩,⟨Z952,Z2229,Z3959,Z952⟩,⟨Z1218,Z2499,Z4157,Z1218⟩⟩,⟨⟨Z139,(R u98 Z1735 98),(R u123 Z2953 123),Z139⟩,⟨Z547,Z2043,(R (R u63 (R Z3247 u59 59) 63) u191 191),Z547⟩,⟨(R u82 Z1012 82),Z2269,Z4025,(R u82 Z1012 82)⟩,⟨Z1280,Z2652,Z1280,Z1280⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1827 98),(R u127 (R u123 Z3045 123) 127),(R u65 Z237 65)⟩,⟨(R u109 Z654 109),(R (R Z2086 u33 33) u45 45),Z3704,(R u109 Z654 109)⟩,⟨(R (R Z1100 u30 30) u150 150),(R u109 Z2357 109),Z4054,(R (R Z1100 u30 30) u150 150)⟩,⟨(R u123 Z1376 123),Z2736,(R u123 Z1376 123),(R u123 Z1376 123)⟩⟩,⟨⟨(R Z348 u79 79),Z1894,(R (R Z3094 u59 59) u188 188),(R Z348 u79 79)⟩,⟨(R u96 Z820 96),(R u98 Z2161 98),(R (R Z3919 u15 15) u79 79),(R u96 Z820 96)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u63 Z2399 63),Z4118,(R (R Z1177 u95 95) u119 119)⟩,⟨Z1444,(R Z2802 u114 114),Z1444,Z1444⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u96 (R u94 Z1542 94) 96),(R (R Z2909 u119 119) u128 128),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z455,(R Z2006 u111 111),(R u94 Z3223 94),Z455⟩,⟨(R Z964 u81 81),Z2250,(R (R Z3965 u15 15) u79 79),(R Z964 u81 81)⟩,⟨(R u96 Z1226 96),(R (R (R Z2539 u81 81) u97 97) u114 114),Z4161,(R u96 Z1226 96)⟩⟩,⟨⟨Z184,Z1746,Z2965,Z184⟩,⟨(R Z563 u79 79),Z2051,(R u63 Z3269 63),(R Z563 u79 79)⟩,⟨Z1038,(R u109 Z2311 109),Z4032,Z1038⟩,⟨(R Z1286 u81 81),Z2679,(R Z1286 u81 81),(R Z1286 u81 81)⟩⟩,⟨⟨(R Z294 u66 66),(R u98 Z1837 98),(R u127 (R u123 Z3055 123) 127),(R Z294 u66 66)⟩,⟨(R u94 Z700 94),(R u109 Z2097 109),Z3866,(R u94 Z700 94)⟩,⟨(R u82 Z1109 82),(R u109 Z2362 109),Z4061,(R u82 Z1109 82)⟩,⟨Z1404,(R (R Z2750 u119 119) u125 125),Z1404,Z1404⟩⟩,⟨⟨Z388,(R u34 Z1922 34),(R u123 Z3106 123),Z388⟩,⟨(R Z825 u79 79),Z2183,Z3929,(R Z825 u79 79)⟩,⟨Z1182,(R Z2459 u176 176),Z4122,Z1182⟩,⟨(R Z1473 u157 157),(R u63 Z2811 63),(R Z1473 u157 157),(R Z1473 u157 157)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u63 Z1568 63),(R (R Z2933 u59 59) u185 185),(R u65 Z116 65)⟩,⟨Z489,Z2011,(R u63 Z3235 63),Z489⟩,⟨Z970,Z2256,(R (R Z3975 u15 15) u79 79),Z970⟩,⟨Z1239,(R (R Z2619 u59 59) u179 179),Z4165,Z1239⟩⟩,⟨⟨(R Z190 u66 66),Z1778,Z3001,(R Z190 u66 66)⟩,⟨Z612,Z2055,Z3327,Z612⟩,⟨Z1063,(R (R (R u109 Z2326 109) u111 111) u125 125),Z4039,Z1063⟩,⟨(R u94 (R u82 Z1325 82) 94),Z2692,(R u94 (R u82 Z1325 82) 94),(R u94 (R u82 Z1325 82) 94)⟩⟩,⟨⟨Z329,(R u98 Z1841 98),(R u127 (R u123 Z3062 123) 127),Z329⟩,⟨Z788,(R Z2114 u97 97),Z3902,Z788⟩,⟨Z1129,Z2367,Z4103,Z1129⟩,⟨(R u96 Z1426 96),Z2781,(R u96 Z1426 96),(R u96 Z1426 96)⟩⟩,⟨⟨Z404,(R u98 Z1942 98),(R u63 Z3126 63),Z404⟩,⟨(R u82 Z910 82),Z2198,Z3936,(R u82 Z910 82)⟩,⟨(R u96 Z1210 96),Z2474,Z4137,(R u96 Z1210 96)⟩,⟨Z1490,(R u63 Z2820 63),Z1490,Z1490⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u96 (R u94 Z1646 94) 96),(R u123 Z2940 123),(R u65 Z126 65)⟩,⟨Z522,Z2031,(R u63 Z3240 63),Z522⟩,⟨(R u82 Z1007 82),Z2265,(R (R Z3979 u15 15) u79 79),(R u82 Z1007 82)⟩,⟨Z1262,(R u123 Z2635 123),Z1262,Z1262⟩⟩,⟨⟨(R u65 Z221 65),Z1791,Z3010,(R u65 Z221 65)⟩,⟨Z617,Z2059,Z3613,Z617⟩,⟨(R Z1070 u81 81),Z2345,Z4046,(R Z1070 u81 81)⟩,⟨(R (R Z1363 u59 59) u155 155),(R Z2722 u181 181),(R (R Z1363 u59 59) u155 155),(R (R Z1363 u59 59) u155 155)⟩⟩,⟨⟨Z336,Z1881,Z3083,Z336⟩,⟨(R u96 Z815 96),(R u98 Z2151 98),Z3914,(R u96 Z815 96)⟩,⟨(R Z1155 u151 151),Z2371,Z4110,(R Z1155 u151 151)⟩,⟨Z1436,Z2788,Z1436,Z1436⟩⟩,⟨⟨(R u65 Z434 65),Z1958,(R u63 Z3139 63),(R u65 Z434 65)⟩,⟨Z948,(R u123 Z2212 123),(R (R Z3940 u15 15) u79 79),Z948⟩,⟨Z1214,(R (R Z2484 u111 111) u128 128),Z4153,Z1214⟩,⟨(R u96 (R u94 Z1529 94) 96),(R u63 Z2826 63),(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u96 (R u94 Z1539 94) 96),Z2904,(R u65 Z24 65)⟩,⟨(R u65 Z449 65),Z1988,(R (R Z3201 u30 30) u190 190),(R u65 Z449 65)⟩,⟨Z960,Z2230,Z3960,Z960⟩,⟨(R u96 Z1222 96),Z2525,Z4158,(R u96 Z1222 96)⟩⟩,⟨⟨Z146,(R u98 Z1736 98),(R u123 Z2954 123),Z146⟩,⟨(R Z559 u79 79),Z2045,(R u63 Z3265 63),(R Z559 u79 79)⟩,⟨Z1021,Z2271,Z4028,Z1021⟩,⟨(R Z1282 u81 81),Z2654,(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1828 98),(R u127 (R u123 Z3049 123) 127),(R u65 Z238 65)⟩,⟨(R u109 Z663 109),(R (R Z2089 u33 33) u45 45),Z3706,(R u109 Z663 109)⟩,⟨(R u82 Z1103 82),(R u109 Z2358 109),Z4056,(R u82 Z1103 82)⟩,⟨(R u123 Z1387 123),Z2745,(R u123 Z1387 123),(R u123 Z1387 123)⟩⟩,⟨⟨Z353,(R u109 Z1898 109),(R (R Z3096 u59 59) u188 188),Z353⟩,⟨Z821,Z2166,Z3922,Z821⟩,⟨(R (R Z1179 u95 95) u119 119),Z2435,Z4119,(R (R Z1179 u95 95) u119 119)⟩,⟨Z1447,(R Z2804 u114 114),Z1447,Z1447⟩⟩⟩,⟨⟨⟨Z88,(R u94 Z1545 94),(R (R Z2910 u119 119) u128 128),Z88⟩,⟨Z460,(R (R Z2008 u111 111) u119 119),(R (R Z3224 u125 125) u128 128),Z460⟩,⟨(R Z965 u81 81),Z2253,(R (R Z3969 u15 15) u79 79),(R Z965 u81 81)⟩,⟨Z1227,Z2594,Z4162,Z1227⟩⟩,⟨⟨Z185,Z1751,Z2966,Z185⟩,⟨Z565,Z2052,(R u63 Z3270 63),Z565⟩,⟨Z1039,(R u109 Z2320 109),Z4033,Z1039⟩,⟨(R u18 Z1290 18),Z2680,(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩,⟨⟨(R Z298 u66 66),(R u98 Z1838 98),(R u127 (R u123 Z3056 123) 127),(R Z298 u66 66)⟩,⟨(R u94 Z703 94),(R u109 Z2102 109),Z3896,(R u94 Z703 94)⟩,⟨(R u94 (R u82 Z1113 82) 94),(R u109 Z2363 109),Z4062,(R u94 (R u82 Z1113 82) 94)⟩,⟨Z1414,(R (R Z2752 u119 119) u125 125),Z1414,Z1414⟩⟩,⟨⟨Z398,(R u98 Z1932 98),(R u123 Z3107 123),Z398⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z2191 u59 59) u171 171),Z3931,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1188,(R Z2460 u176 176),Z4123,Z1188⟩,⟨(R u94 Z1478 94),(R u63 Z2814 63),(R u94 Z1478 94),(R u94 Z1478 94)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u63 Z1571 63),(R (R Z2934 u59 59) u185 185),(R u65 Z117 65)⟩,⟨(R Z506 u66 66),Z2019,(R u63 Z3236 63),(R Z506 u66 66)⟩,⟨(R u82 Z997 82),Z2258,(R (R Z3976 u15 15) u79 79),(R u82 Z997 82)⟩,⟨Z1248,(R (R Z2620 u59 59) u179 179),Z4166,Z1248⟩⟩,⟨⟨(R Z191 u66 66),Z1779,Z3003,(R Z191 u66 66)⟩,⟨Z614,Z2056,Z3488,Z614⟩,⟨Z1064,(R (R u109 Z2327 109) u125 125),Z4041,Z1064⟩,⟨(R u94 (R u82 Z1331 82) 94),(R Z2697 u114 114),(R u94 (R u82 Z1331 82) 94),(R u94 (R u82 Z1331 82) 94)⟩⟩,⟨⟨Z330,Z1852,(R u127 (R u123 Z3063 123) 127),Z330⟩,⟨Z790,(R u34 Z2122 34),Z3909,Z790⟩,⟨(R Z1151 u151 151),Z2368,Z4105,(R Z1151 u151 151)⟩,⟨(R u96 Z1427 96),Z2782,(R u96 Z1427 96),(R u96 Z1427 96)⟩⟩,⟨⟨Z405,(R u98 Z1943 98),(R u63 Z3128 63),Z405⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u123 Z2199 123),Z3937,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1211,Z2476,Z4138,Z1211⟩,⟨(R (R Z1499 u95 95) u125 125),(R u63 Z2821 63),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u96 Z1649 96),(R u123 Z2941 123),(R u65 Z127 65)⟩,⟨Z541,Z2039,(R u63 Z3244 63),Z541⟩,⟨(R u82 Z1008 82),Z2266,(R (R Z3980 u15 15) u79 79),(R u82 Z1008 82)⟩,⟨Z1268,(R u123 Z2640 123),Z1268,Z1268⟩⟩,⟨⟨(R u65 Z231 65),(R Z1795 u97 97),(R Z3015 u114 114),(R u65 Z231 65)⟩,⟨Z618,Z2060,Z3632,Z618⟩,⟨(R Z1071 u81 81),Z2348,Z4047,(R Z1071 u81 81)⟩,⟨(R (R Z1364 u59 59) u155 155),(R Z2724 u181 181),(R (R Z1364 u59 59) u155 155),(R (R Z1364 u59 59) u155 155)⟩⟩,⟨⟨Z342,(R u109 Z1886 109),Z3086,Z342⟩,⟨(R u96 Z817 96),(R u98 Z2154 98),Z3915,(R u96 Z817 96)⟩,⟨Z1158,Z2381,Z4112,Z1158⟩,⟨(R u96 Z1437 96),Z2793,(R u96 Z1437 96),(R u96 Z1437 96)⟩⟩,⟨⟨(R u65 Z437 65),(R Z1979 u167 167),Z3177,(R u65 Z437 65)⟩,⟨Z949,(R u123 Z2216 123),Z3945,Z949⟩,⟨Z1215,(R (R Z2485 u111 111) u128 128),Z4154,Z1215⟩,⟨(R u96 (R u94 Z1530 94) 96),Z2862,(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u96 (R u94 Z1540 94) 96),(R (R Z2906 u119 119) u128 128),(R u65 Z25 65)⟩,⟨(R u65 Z450 65),Z1997,(R u94 Z3221 94),(R u65 Z450 65)⟩,⟨Z961,Z2233,(R (R Z3963 u15 15) u79 79),Z961⟩,⟨(R u96 Z1223 96),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4159,(R u96 Z1223 96)⟩⟩,⟨⟨Z158,(R u98 Z1739 98),Z2958,Z158⟩,⟨(R Z560 u79 79),Z2046,(R u63 Z3266 63),(R Z560 u79 79)⟩,⟨Z1023,Z2273,Z4030,Z1023⟩,⟨(R Z1283 u81 81),(R Z2671 u50 50),(R Z1283 u81 81),(R Z1283 u81 81)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1829 98),(R u127 (R u123 Z3050 123) 127),(R u65 Z239 65)⟩,⟨(R u109 Z664 109),(R u109 Z2091 109),Z3756,(R u109 Z664 109)⟩,⟨(R u94 (R u82 Z1107 82) 94),(R u109 Z2359 109),Z4059,(R u94 (R u82 Z1107 82) 94)⟩,⟨(R Z1388 u95 95),(R (R Z2747 u119 119) u125 125),(R Z1388 u95 95),(R Z1388 u95 95)⟩⟩,⟨⟨Z385,(R Z1901 u97 97),(R u123 Z3100 123),Z385⟩,⟨(R u96 Z822 96),Z2170,Z3924,(R u96 Z822 96)⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2456 u176 176),Z4120,(R (R Z1180 u95 95) u119 119)⟩,⟨(R (R Z1469 u30 30) u157 157),(R Z2805 u114 114),(R (R Z1469 u30 30) u157 157),(R (R Z1469 u30 30) u157 157)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u94 Z1551 94),Z2912,(R u1 Z99 1)⟩,⟨Z471,(R (R Z2009 u111 111) u119 119),(R u63 Z3232 63),Z471⟩,⟨(R Z966 u81 81),Z2254,(R (R Z3970 u15 15) u79 79),(R Z966 u81 81)⟩,⟨(R u96 Z1228 96),(R (R Z2615 u59 59) u179 179),Z4163,(R u96 Z1228 96)⟩⟩,⟨⟨Z187,Z1763,Z2992,Z187⟩,⟨(R Z588 u140 140),Z2053,(R u63 Z3272 63),(R Z588 u140 140)⟩,⟨Z1051,(R (R (R u109 Z2323 109) u111 111) u125 125),Z4034,Z1051⟩,⟨(R u94 (R u82 Z1319 82) 94),Z2690,(R u94 (R u82 Z1319 82) 94),(R u94 (R u82 Z1319 82) 94)⟩⟩,⟨⟨Z300,(R u98 Z1839 98),(R u127 (R u123 Z3057 123) 127),Z300⟩,⟨(R u94 Z716 94),(R u109 Z2103 109),(R (R Z3897 u15 15) u79 79),(R u94 Z716 94)⟩,⟨(R u82 Z1115 82),(R u109 Z2364 109),Z4063,(R u82 Z1115 82)⟩,⟨(R u96 Z1421 96),Z2753,(R u96 Z1421 96),(R u96 Z1421 96)⟩⟩,⟨⟨Z400,(R u98 Z1936 98),(R Z3123 u128 128),Z400⟩,⟨(R u82 Z906 82),(R (R Z2195 u59 59) u171 171),Z3934,(R u82 Z906 82)⟩,⟨Z1192,(R Z2461 u176 176),Z4135,Z1192⟩,⟨(R u94 Z1479 94),(R u63 Z2815 63),(R u94 Z1479 94),(R u94 Z1479 94)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u96 (R u94 Z1643 94) 96),(R (R Z2935 u59 59) u185 185),(R u65 Z118 65)⟩,⟨(R Z510 u66 66),Z2020,(R u63 Z3238 63),(R Z510 u66 66)⟩,⟨(R u82 Z998 82),Z2261,(R (R Z3977 u15 15) u79 79),(R u82 Z998 82)⟩,⟨Z1251,Z2624,Z4167,Z1251⟩⟩,⟨⟨(R u1 Z207 1),Z1789,Z3004,(R u1 Z207 1)⟩,⟨Z615,Z2057,Z3495,Z615⟩,⟨Z1065,(R (R (R u109 Z2328 109) u111 111) u125 125),Z4044,Z1065⟩,⟨(R u94 (R u82 Z1332 82) 94),(R Z2699 u114 114),(R u94 (R u82 Z1332 82) 94),(R u94 (R u82 Z1332 82) 94)⟩⟩,⟨⟨Z332,(R (R Z1874 u33 33) u45 45),(R u123 Z3068 123),Z332⟩,⟨Z792,(R u98 Z2145 98),Z3912,Z792⟩,⟨(R Z1153 u151 151),Z2369,Z4108,(R Z1153 u151 151)⟩,⟨(R u96 Z1432 96),Z2783,(R u96 Z1432 96),(R u96 Z1432 96)⟩⟩,⟨⟨(R u1 Z421 1),(R u98 Z1948 98),(R u63 Z3135 63),(R u1 Z421 1)⟩,⟨Z917,(R u123 Z2204 123),Z3938,Z917⟩,⟨Z1212,Z2479,Z4139,Z1212⟩,⟨(R u96 (R u94 Z1527 94) 96),(R u63 Z2823 63),(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R u96 (R Z1657 u95 95) 96) u128 128),Z2946,(R u65 Z128 65)⟩,⟨Z542,Z2040,(R u63 Z3245 63),Z542⟩,⟨(R u82 Z1009 82),Z2267,Z4017,(R u82 Z1009 82)⟩,⟨Z1273,(R Z2643 u119 119),Z1273,Z1273⟩⟩,⟨⟨(R u65 Z232 65),(R Z1796 u97 97),(R Z3016 u114 114),(R u65 Z232 65)⟩,⟨(R u109 Z651 109),Z2063,Z3639,(R u109 Z651 109)⟩,⟨(R Z1072 u81 81),Z2349,Z4048,(R Z1072 u81 81)⟩,⟨(R (R Z1366 u59 59) u155 155),(R Z2726 u181 181),(R (R Z1366 u59 59) u155 155),(R (R Z1366 u59 59) u155 155)⟩⟩,⟨⟨Z345,(R u109 Z1892 109),(R (R Z3092 u59 59) u188 188),Z345⟩,⟨Z818,(R u98 Z2157 98),Z3916,Z818⟩,⟨Z1161,(R u63 Z2388 63),Z4113,Z1161⟩,⟨(R u96 Z1438 96),Z2794,(R u96 Z1438 96),(R u96 Z1438 96)⟩⟩,⟨⟨(R u65 Z443 65),(R Z1982 u167 167),(R Z3198 u190 190),(R u65 Z443 65)⟩,⟨Z950,(R Z2218 u111 111),Z3949,Z950⟩,⟨(R u96 Z1216 96),(R (R Z2486 u111 111) u128 128),Z4155,(R u96 Z1216 96)⟩,⟨(R u94 Z1533 94),Z2897,(R u94 Z1533 94),(R u94 Z1533 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u96 (R u94 Z1541 94) 96),(R (R Z2907 u119 119) u128 128),(R u65 Z28 65)⟩,⟨(R u65 Z452 65),(R (R Z2005 u111 111) u119 119),(R u94 Z3222 94),(R u65 Z452 65)⟩,⟨Z962,Z2242,(R (R Z3964 u15 15) u79 79),Z962⟩,⟨(R u96 Z1225 96),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4160,(R u96 Z1225 96)⟩⟩,⟨⟨Z159,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2963 u125 125),Z159⟩,⟨(R Z561 u79 79),Z2047,(R u63 Z3267 63),(R Z561 u79 79)⟩,⟨Z1027,(R u109 Z2307 109),Z4031,Z1027⟩,⟨(R Z1285 u81 81),Z2678,(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩,⟨⟨Z249,(R u98 Z1836 98),(R u127 (R u123 Z3051 123) 127),Z249⟩,⟨(R Z665 u79 79),(R u109 Z2096 109),Z3799,(R Z665 u79 79)⟩,⟨(R u82 Z1108 82),(R u109 Z2361 109),Z4060,(R u82 Z1108 82)⟩,⟨Z1394,(R (R Z2748 u119 119) u125 125),Z1394,Z1394⟩⟩,⟨⟨Z387,(R u34 Z1910 34),(R u123 Z3105 123),Z387⟩,⟨(R u96 Z823 96),Z2175,Z3928,(R u96 Z823 96)⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2458 u176 176),Z4121,(R (R Z1181 u95 95) u119 119)⟩,⟨(R (R Z1470 u30 30) u157 157),(R u63 Z2808 63),(R (R Z1470 u30 30) u157 157),(R (R Z1470 u30 30) u157 157)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u63 Z1566 63),Z2932,(R u65 Z115 65)⟩,⟨Z472,(R (R Z2010 u111 111) u119 119),(R u63 Z3234 63),Z472⟩,⟨(R Z967 u81 81),Z2255,(R (R Z3972 u15 15) u79 79),(R Z967 u81 81)⟩,⟨Z1235,(R (R Z2616 u59 59) u179 179),Z4164,Z1235⟩⟩,⟨⟨(R Z189 u66 66),Z1777,Z2997,(R Z189 u66 66)⟩,⟨(R Z590 u140 140),Z2054,Z3317,(R Z590 u140 140)⟩,⟨Z1053,(R (R (R u109 Z2325 109) u111 111) u125 125),Z4038,Z1053⟩,⟨(R u82 Z1322 82),Z2691,(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨Z310,(R u98 Z1840 98),(R u127 (R u123 Z3061 123) 127),Z310⟩,⟨Z777,(R u109 Z2109 109),Z3901,Z777⟩,⟨(R u94 (R u82 Z1120 82) 94),(R u109 Z2365 109),Z4064,(R u94 (R u82 Z1120 82) 94)⟩,⟨(R u96 Z1425 96),Z2755,(R u96 Z1425 96),(R u96 Z1425 96)⟩⟩,⟨⟨Z403,(R u98 Z1937 98),(R u63 Z3125 63),Z403⟩,⟨(R u82 Z907 82),(R (R Z2196 u59 59) u171 171),Z3935,(R u82 Z907 82)⟩,⟨Z1198,Z2472,Z4136,Z1198⟩,⟨(R u94 Z1481 94),(R u63 Z2817 63),(R u94 Z1481 94),(R u94 Z1481 94)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u96 (R u94 Z1644 94) 96),(R (R Z2938 u59 59) u185 185),(R u65 Z125 65)⟩,⟨Z512,Z2021,(R u63 Z3239 63),Z512⟩,⟨(R u82 Z1000 82),Z2262,(R (R Z3978 u15 15) u79 79),(R u82 Z1000 82)⟩,⟨(R Z1256 u17 17),Z2630,(R Z1256 u17 17),(R Z1256 u17 17)⟩⟩,⟨⟨(R u1 Z213 1),Z1790,Z3007,(R u1 Z213 1)⟩,⟨Z616,Z2058,Z3560,Z616⟩,⟨Z1069,Z2329,Z4045,Z1069⟩,⟨Z1341,(R Z2721 u181 181),Z1341,Z1341⟩⟩,⟨⟨Z333,(R u109 Z1880 109),Z3071,Z333⟩,⟨Z795,(R u98 Z2148 98),Z3913,Z795⟩,⟨(R Z1154 u151 151),Z2370,Z4109,(R Z1154 u151 151)⟩,⟨(R u96 Z1433 96),Z2787,(R u96 Z1433 96),(R u96 Z1433 96)⟩⟩,⟨⟨(R u1 Z426 1),Z1955,(R u63 Z3137 63),(R u1 Z426 1)⟩,⟨Z935,(R u123 Z2210 123),Z3939,Z935⟩,⟨(R u96 Z1213 96),(R (R Z2482 u111 111) u128 128),Z4140,(R u96 Z1213 96)⟩,⟨(R u96 (R u94 Z1528 94) 96),(R u63 Z2824 63),(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u123 Z2952 123),(R u65 Z130 65)⟩,⟨Z546,Z2042,(R u63 Z3246 63),Z546⟩,⟨(R u82 Z1011 82),Z2268,Z4023,(R u82 Z1011 82)⟩,⟨Z1274,Z2647,Z1274,Z1274⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1826 98),(R Z3017 u114 114),(R u65 Z233 65)⟩,⟨(R u109 Z653 109),Z2064,Z3670,(R u109 Z653 109)⟩,⟨(R Z1074 u81 81),(R u109 Z2356 109),Z4049,(R Z1074 u81 81)⟩,⟨(R (R Z1367 u59 59) u155 155),Z2732,(R (R Z1367 u59 59) u155 155),(R (R Z1367 u59 59) u155 155)⟩⟩,⟨⟨(R Z347 u79 79),(R u109 Z1893 109),(R (R Z3093 u59 59) u188 188),(R Z347 u79 79)⟩,⟨(R u96 Z819 96),(R u98 Z2160 98),Z3917,(R u96 Z819 96)⟩,⟨Z1167,(R u63 Z2390 63),Z4115,Z1167⟩,⟨(R u96 Z1439 96),(R Z2801 u114 114),(R u96 Z1439 96),(R u96 Z1439 96)⟩⟩,⟨⟨(R u65 Z446 65),(R Z1983 u167 167),(R (R Z3199 u30 30) u190 190),(R u65 Z446 65)⟩,⟨Z951,Z2223,Z3958,Z951⟩,⟨(R u96 Z1217 96),Z2488,Z4156,(R u96 Z1217 96)⟩,⟨(R u94 Z1535 94),Z2898,(R u94 Z1535 94),(R u94 Z1535 94)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
