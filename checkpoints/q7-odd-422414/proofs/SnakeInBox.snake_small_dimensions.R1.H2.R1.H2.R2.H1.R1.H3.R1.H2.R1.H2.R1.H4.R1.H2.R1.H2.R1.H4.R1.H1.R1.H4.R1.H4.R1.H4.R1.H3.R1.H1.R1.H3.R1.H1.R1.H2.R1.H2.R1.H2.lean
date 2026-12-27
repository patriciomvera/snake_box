import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2577435 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 15906250925) (lf 1089988771796639938) (lf 86871887822876)) (node (lf 3422740499) (lf 8929061900174174208146) (lf 66528037642281) (lf 117659421818926)) (node (lf 10404098780955983101962) (lf 106115288604825) (lf 1099011914909499570) (lf 136353267253326)) (node (lf 56628003282983) (lf 127007486189767) (lf 3227973) (lf 56628003282983))) (node (node (lf 4764917767) (lf 11812593830) (lf 118211661586583) (lf 136349911810076)) (node (lf 117108257235091) (lf 12685058197) (lf 59930565173323) (lf 128655075131446)) (node (lf 17044175241230) (lf 12550758555) (lf 8121032761) (lf 16643981413)) (node (lf 6715398561535624495238) (lf 7181295691) (lf 3178857) (lf 6715398561535624495238))) (node (node (lf 11476770955) (lf 97318524526737) (lf 671770) (lf 133051511095326)) (node (lf 47832446984199) (lf 100617327796375) (lf 7315742765) (lf 13087801408)) (node (lf 864778000343957648) (lf 35738222010417) (lf 3162371) (lf 864778000343957648)) (node (lf 12416524425) (lf 15906480269) (lf 95667175669776) (lf 12416524425))) (node (node (lf 17043571204103) (lf 8855234388183685070992) (lf 1941733) (lf 1335397)) (node (lf 118209782145159) (lf 35737953443865) (lf 132506990739632) (lf 15435874371)) (node (lf 368681) (lf 1459221260487196738) (lf 3162407) (lf 368681)) (node (lf 129204361715851) (lf 630801) (lf 10939990040) (lf 129204361715851)))) (node (node (node (lf 1597575) (lf 26941189349415) (lf 696403) (lf 100066027552796)) (node (lf 5570453523) (lf 7852171315) (lf 136905372803303) (lf 128654538260526)) (node (lf 102814874558611) (lf 7084382990303170461848) (lf 7852679253) (lf 128657222615126)) (node (lf 56628003266567) (lf 118211393151111) (lf 3162439) (lf 56628003266567))) (node (node (lf 13355901063) (lf 62125695688749) (lf 118211594469526) (lf 100066161770526)) (node (lf 17044108140563) (lf 1499191) (lf 59380809351242) (lf 12886425664)) (node (lf 10671579287) (lf 4362575917) (lf 16712106168) (lf 133056342933606)) (node (lf 3288670247) (lf 129206509478091) (lf 3309933) (lf 3288670247))) (node (node (lf 13624500363) (lf 132503030849705) (lf 14832795804) (lf 12214255651)) (node (lf 87421443301511) (lf 101167352037526) (lf 132507057873069) (lf 15369502784)) (node (lf 105563720712336) (lf 12953559225) (lf 3260675) (lf 105563720712336)) (node (lf 58827026571307) (lf 5302181903) (lf 13087408144) (lf 58827026571307))) (node (node (lf 43433863553039) (lf 63225610002451) (lf 57181517660198) (lf 15704809578)) (node (lf 7896026205551489900678) (lf 106115288719541) (lf 64329148555347) (lf 16107044931)) (node (lf 1384611) (lf 1745097) (lf 3326251) (lf 1384611)) (node (lf 3288703019) (lf 5839167571) (lf 105563317338136) (lf 3288703019)))) (node (node (node (lf 1335443) (lf 26391433527334) (lf 16443416787) (lf 13087506460)) (node (lf 10403111059) (lf 7852236853) (lf 136904835915945) (lf 12483739702)) (node (lf 711654513434574986) (lf 9150449853405433495704) (lf 136905641320629) (lf 15435874405)) (node (lf 96218610196615) (lf 8486430125394151096454) (lf 3342667) (lf 96218610196615))) (node (node (lf 900812294652502150) (lf 62125695688721) (lf 712729) (lf 13087522846)) (node (lf 47830836387863) (lf 30239992635415) (lf 15906726115) (lf 1523813)) (node (lf 12953313437) (lf 106115557187757) (lf 1990843) (lf 136355146301546)) (node (lf 7046832169) (lf 1679437) (lf 3252619) (lf 7046832169))) (node (node (lf 112709673787531) (lf 106114751766673) (lf 8634112179769926238370) (lf 12885426211)) (node (lf 118207768879239) (lf 66524279136309) (lf 1067481769849749676) (lf 133053792796736)) (node (lf 352291) (lf 581699) (lf 3350935) (lf 352291)) (node (lf 102816082665643) (lf 13893189830) (lf 126453501706256) (lf 102816082665643))) (node (node (lf 25840603750407) (lf 100617462112403) (lf 127558852821190) (lf 16241680498)) (node (lf 828746454143238280) (lf 106115288719513) (lf 63779392733234) (lf 16643981379)) (node (lf 1482921) (lf 1026937276964864194) (lf 3309875) (lf 1482921)) (node (lf 3288702989) (lf 5839151123) (lf 117657945423896) (lf 3288702989)))) (node (node (node (lf 1543626759) (lf 97318524510375) (lf 1761367) (lf 126454307012636)) (node (lf 14161240211) (lf 16443154611) (lf 8855486620552901755048) (lf 117659958689846)) (node (lf 32987295203340) (lf 12685107371) (lf 1103514964915290292) (lf 16107044965)) (node (lf 100617059360903) (lf 15638012041) (lf 3277139) (lf 100617059360903))) (node (node (lf 5033287691) (lf 62126769446953) (lf 991257) (lf 15369224222)) (node (lf 47832446984211) (lf 30239925518358) (lf 15772246187) (lf 16107651184)) (node (lf 10537345169) (lf 106115557073053) (lf 950380) (lf 10537345169)) (node (lf 11342766217) (lf 14832738507) (lf 85771570872336) (lf 11342766217))) (node (node (lf 112711552868493) (lf 132504104607913) (lf 893029) (lf 13825064995)) (node (lf 118209782145171) (lf 66524279136297) (lf 62129655578672) (lf 14362001475)) (node (lf 1400995) (lf 1630403) (lf 3195173) (lf 1400995)) (node (lf 129205167038635) (lf 647245) (lf 136349106503696) (lf 129205167038635))) (node (node (lf 81605370723237347941498886) (lf 133603213631667) (lf 1908841) (lf 105564793733166)) (node (lf 2080612379) (lf 136901614297241) (lf 16443662547) (lf 126457662455886)) (node (lf 1876149) (lf 56630687883271) (lf 3326269) (lf 1876149)) (node (lf 12684992683) (lf 133605092925651) (lf 128653061865496) (lf 12684992683))))) (node (node (node (node (lf 1138823) (lf 15906349229) (lf 1089987672217763986) (lf 10469269532)) (node (lf 5570224147) (lf 1482805) (lf 13282160193960349040680) (lf 11677769774)) (node (lf 87421711769747) (lf 136902151184553) (lf 2007157) (lf 14362124374)) (node (lf 56628540153895) (lf 113812943986823) (lf 3260741) (lf 56628540153895))) (node (node (lf 4765048839) (lf 11745444006) (lf 14430126278) (lf 10603487262)) (node (lf 99516339626131) (lf 16443220149) (lf 59930565173291) (lf 131953610063926)) (node (lf 2080587798) (lf 846779546229620890) (lf 66528238960696) (lf 16644874360)) (node (lf 8486285992611741450374) (lf 5302214667) (lf 3211625) (lf 8486285992611741450374))) (node (node (lf 13624254603) (lf 132503030849709) (lf 606234) (lf 136350046027806)) (node (lf 87421443301523) (lf 828762948696850582) (lf 7584194637) (lf 113262583201856)) (node (lf 86871888822416) (lf 4362567736) (lf 3187075) (lf 86871888822416)) (node (lf 15637881001) (lf 1695823) (lf 100065222246416) (lf 15637881001))) (node (node (lf 25839664226311) (lf 8855301943827363070096) (lf 2007269) (lf 15435874339)) (node (lf 7895918115861830975622) (lf 66524816023593) (lf 16175169712) (lf 15436636262)) (node (lf 434221) (lf 1679555) (lf 3162411) (lf 434221)) (node (lf 8633859947400709554314) (lf 925713) (lf 95667712540696) (lf 8633859947400709554314)))) (node (node (node (lf 1204363) (lf 26941189349391) (lf 958549) (lf 12483526684)) (node (lf 10134659219) (lf 4094107701) (lf 132506789404873) (lf 131953073193006)) (node (lf 102814874558603) (lf 9150449853405433594024) (lf 7852679221) (lf 131955757547606)) (node (lf 56628540137479) (lf 127007486173319) (lf 3211591) (lf 56628540137479))) (node (node (lf 13356032135) (lf 35737416622121) (lf 712789) (lf 12483543070)) (node (lf 47830433718291) (lf 31339772796967) (lf 59380809351210) (lf 1597626)) (node (lf 10671571094) (lf 4362575901) (lf 16712007864) (lf 136354877866086)) (node (lf 3825541159) (lf 113813212455051) (lf 3285391) (lf 3825541159))) (node (node (lf 909820593553113227) (lf 106114751783057) (lf 14832730268) (lf 12215148598)) (node (lf 100615985504407) (lf 100617260679318) (lf 132507057627309) (lf 126456722931776)) (node (lf 105563586494608) (lf 12953559217) (lf 3285391) (lf 105563586494608)) (node (lf 58827026554891) (lf 43435743043599) (lf 113259361976336) (lf 58827026554891))) (node (node (lf 25840603750411) (lf 11289650596080848748562) (lf 57181517430822) (lf 16107044899)) (node (lf 7896026205551422750854) (lf 101717107974297) (lf 64329148424243) (lf 16107724912)) (node (lf 1417379) (lf 1876169) (lf 3211569) (lf 1417379)) (node (lf 4094009387) (lf 63227757764691) (lf 10201096216) (lf 4094009387)))) (node (node (node (lf 1597587) (lf 26391433527310) (lf 16443482325) (lf 113260167282716)) (node (lf 12013723795) (lf 12416622771) (lf 136905372803273) (lf 105565330604086)) (node (lf 837755303000948874) (lf 9150449853405299277976) (lf 134706483601589) (lf 15436914790)) (node (lf 127005338443943) (lf 8486466154191170060422) (lf 3244369) (lf 127005338443943))) (node (node (lf 1138699) (lf 35737416605713) (lf 8120885273) (lf 113260301500446)) (node (lf 47832447000599) (lf 30790016974886) (lf 15906726059) (lf 1876154)) (node (lf 10671562897) (lf 106115557187741) (lf 1925307) (lf 133057014022256)) (node (lf 7046897705) (lf 630859) (lf 3187075) (lf 7046897705))) (node (node (lf 95118293049483) (lf 132504104607917) (lf 8929278099347788546210) (lf 12886237248)) (node (lf 118209782161559) (lf 35737953558569) (lf 1974385) (lf 136352327729216)) (node (lf 417827) (lf 614467) (lf 3244303) (lf 417827)) (node (lf 96218878664843) (lf 1695946) (lf 128652524994576) (lf 96218878664843))) (node (node (lf 43432789794823) (lf 133602945179827) (lf 127558852821158) (lf 16643981347)) (node (lf 1269787) (lf 136902151184567) (lf 63779392602162) (lf 16644595832)) (node (lf 1876137) (lf 1630279) (lf 3326259) (lf 1876137)) (node (lf 7315267629) (lf 63227757748243) (lf 10201374744) (lf 7315267629)))) (node (node (node (lf 2617368583) (lf 96768768688294) (lf 5839151175) (lf 128653330300956)) (node (lf 14161436819) (lf 12685090997) (lf 9150634525732254580904) (lf 12214640694)) (node (lf 8117414155484147122316) (lf 102816351084699) (lf 2039929) (lf 16108003440)) (node (lf 127005875364007) (lf 1663051) (lf 3211609) (lf 127005875364007))) (node (node (lf 2885902347) (lf 62126769446929) (lf 1549304248285167640) (lf 126454441230366)) (node (lf 30238650327047) (lf 101717107957927) (lf 1941613) (lf 16241868914)) (node (lf 12953297049) (lf 851282596235411612) (lf 7785513020) (lf 12953297049)) (node (lf 15637749927) (lf 15906480331) (lf 86871082516496) (lf 15637749927))) (node (node (lf 918820095555379338) (lf 132503030800529) (lf 958565) (lf 13825761358)) (node (lf 100615985488007) (lf 66524279136281) (lf 132507057856689) (lf 14362894422)) (node (lf 1466531) (lf 1663171) (lf 3260709) (lf 1466531)) (node (lf 129204227498123) (lf 925775) (lf 85772107743256) (lf 129204227498123))) (node (node (lf 96766755176584) (lf 133602945163411) (lf 66528037642343) (lf 11677491246)) (node (lf 1946378259) (lf 106115288703129) (lf 16443662515) (lf 128656685744206)) (node (lf 1026919682631073954) (lf 12027664488512300269574) (lf 3350935) (lf 1026919682631073954)) (node (lf 15906218155) (lf 118211795902611) (lf 131951596797976) (lf 15906218155))))) (node (node (node (node (lf 1204359) (lf 8707709976289488486540) (lf 1089988771729391762) (lf 10940022812)) (node (lf 3422773267) (lf 3825639475) (lf 13282196222757368004648) (lf 15369355310)) (node (lf 87421711769739) (lf 136902151184537) (lf 8121131123) (lf 15369683030)) (node (lf 30239724199943) (lf 127008023060679) (lf 3293509) (lf 30239724199943))) (node (node (lf 13355786375) (lf 1450033) (lf 14430126230) (lf 10940039198)) (node (lf 99516339658901) (lf 16443154581) (lf 59930564976683) (lf 133053121708086)) (node (lf 2080587790) (lf 1548349) (lf 16712106216) (lf 128658296356966)) (node (lf 8486322021408760414342) (lf 7181262859) (lf 3309929) (lf 8486322021408760414342))) (node (node (lf 11476885643) (lf 106114751783081) (lf 5503533082) (lf 11677319203)) (node (lf 100615582834835) (lf 101167352135846) (lf 7584194605) (lf 117660629778496)) (node (lf 105563720745112) (lf 4362567728) (lf 3195139) (lf 105563720745112)) (node (lf 15637749897) (lf 5302214727) (lf 12483428368) (lf 15637749897))) (node (node (lf 25840603766799) (lf 1466419) (lf 1892455) (lf 15436374118)) (node (lf 7896026205551489900690) (lf 66524816023577) (lf 16175136944) (lf 15704342595)) (node (lf 827445) (lf 1745091) (lf 3244331) (lf 827445)) (node (lf 8633913990596238000266) (lf 1513271052682756112) (lf 100065759117336) (lf 8633913990596238000266)))) (node (node (node (lf 1335435) (lf 26941189316623) (lf 696341) (lf 105563585773596)) (node (lf 12013707411) (lf 3825639445) (lf 132506789404841) (lf 133052584837166)) (node (lf 102815008776339) (lf 9150449853405433594008) (lf 112434528969722038816768052) (lf 133055269191766)) (node (lf 88859811120682653817520134) (lf 127008023044231) (lf 3342663) (lf 88859811120682653817520134))) (node (node (lf 84122371432583) (lf 35737416622097) (lf 8120885333) (lf 105563719991326)) (node (lf 17044108140551) (lf 31339772796951) (lf 59380809154602) (lf 13825949774)) (node (lf 10671595673) (lf 11658630518499183001628) (lf 136905574121656) (lf 131957099724906)) (node (lf 7046766631) (lf 129206509461643) (lf 3309941) (lf 7046766631))) (node (node (lf 86321394720907) (lf 132504104607919) (lf 63229100089443) (lf 1523747)) (node (lf 118208171548823) (lf 1515577) (lf 1080994218402152652) (lf 128655746220096)) (node (lf 1335331) (lf 12953526449) (lf 3293443) (lf 1335331)) (node (lf 10994466657705893576714) (lf 43435675926542) (lf 117657408552976) (lf 10994466657705893576714))) (node (node (lf 43432789794827) (lf 11289920812058490978322) (lf 56631426072614) (lf 16107462768)) (node (lf 1253401) (lf 136901614297269) (lf 63228563054643) (lf 16241279043)) (node (lf 1482915) (lf 1745101) (lf 3162419) (lf 1482915)) (node (lf 7315234859) (lf 7718215763) (lf 13087473688) (lf 7315234859)))) (node (node (node (lf 873787397950750854) (lf 26391433494542) (lf 16443416725) (lf 117658213859356)) (node (lf 14161207443) (lf 12685058227) (lf 136905372803241) (lf 13087719478)) (node (lf 1286173) (lf 103916399648939) (lf 136905641074869) (lf 15704342629)) (node (lf 100616656707719) (lf 15638012103) (lf 3260753) (lf 100616656707719))) (node (node (lf 1812062219) (lf 62126769446957) (lf 991317) (lf 117658348077086)) (node (lf 30238650327059) (lf 30790016974870) (lf 130307900137643) (lf 15436562534)) (node (lf 12953313433) (lf 103916399665309) (lf 16242262202) (lf 136355548954736)) (node (lf 11879653543) (lf 893005) (lf 3219847) (lf 11879653543))) (node (node (lf 112710479093899) (lf 132503030833297) (lf 827491) (lf 1597475)) (node (lf 100615985488019) (lf 35737953558553) (lf 7584194609) (lf 13825065027)) (node (lf 811043) (lf 680003) (lf 3244315) (lf 811043)) (node (lf 129204361732267) (lf 1695942) (lf 131951059927056) (lf 129204361732267))) (node (node (lf 43433863536647) (lf 102816485367955) (lf 127558852591782) (lf 16644333688)) (node (lf 17044376608787) (lf 101717107875993) (lf 63228495937586) (lf 117661569302606)) (node (lf 1482925) (lf 56630687948871) (lf 3211577) (lf 1482925)) (node (lf 7315365933) (lf 7718199315) (lf 15369175064) (lf 7315365933)))) (node (node (node (lf 4764852231) (lf 96768768688294) (lf 5839151127) (lf 131951865233436)) (node (lf 7748434236364146507923) (lf 12416622741) (lf 9150666052578913616040) (lf 15369420854)) (node (lf 1302559) (lf 12550824107) (lf 8121131113) (lf 16241279077)) (node (lf 127005338427527) (lf 5302231115) (lf 3318163) (lf 127005338427527))) (node (node (lf 5033385995) (lf 91882494582086001678942224) (lf 5570650139) (lf 128653464518686)) (node (lf 47830836371463) (lf 101717107957911) (lf 7584194667) (lf 16644522104)) (node (lf 12953297041) (lf 864795044384964764) (lf 950332) (lf 12953297041)) (node (lf 12416589993) (lf 13758980237) (lf 9663963152) (lf 12416589993))) (node (node (lf 918828892453707914) (lf 132504104607889) (lf 1876195) (lf 14362001443)) (node (lf 118208171532423) (lf 35737953542169) (lf 16175169768) (lf 1597541)) (node (lf 1859747) (lf 1728707) (lf 3309861) (lf 1859747)) (node (lf 102816082649227) (lf 647185) (lf 86871619387416) (lf 102816082649227))) (node (node (lf 1204243) (lf 6863008549520194945170) (lf 62129454243881) (lf 13087653934)) (node (lf 2080595987) (lf 136902151184565) (lf 16309313715) (lf 131955220676686)) (node (lf 1368103) (lf 12027736546106338197510) (lf 3178821) (lf 1368103)) (node (lf 12685025453) (lf 133604958691475) (lf 133051108442136) (lf 12685025453))))) (node (node (node (node (lf 1335431) (lf 1433647) (lf 1744981) (lf 95667980976156)) (node (lf 5570256915) (lf 4094074931) (lf 13282196226605860028456) (lf 126455514972206)) (node (lf 102815008792731) (lf 136901614182553) (lf 66528306159669) (lf 126458199326806)) (node (lf 56628540203047) (lf 127008023109831) (lf 3342661) (lf 56628540203047))) (node (node (lf 11208417415) (lf 35737416622125) (lf 14430027926) (lf 95668115193886)) (node (lf 1237015) (lf 9002857885867424759956) (lf 58830516477995) (lf 136351656640566)) (node (lf 2080555022) (lf 4362575925) (lf 136905574121656) (lf 131956831289446)) (node (lf 1384489) (lf 99740291179273090748661770) (lf 3342697) (lf 1384489))) (node (node (lf 13624369291) (lf 97318524493969) (lf 14832795852) (lf 11678277678)) (node (lf 118207768879251) (lf 101167352135830) (lf 110016382146554406048989228) (lf 12885729344)) (node (lf 105563720745104) (lf 4362534960) (lf 3227907) (lf 105563720745104)) (node (lf 1400875) (lf 5302214671) (lf 105562780467216) (lf 1400875))) (node (node (lf 43432789811215) (lf 63225610018867) (lf 57181517660230) (lf 15704342563)) (node (lf 7896026202252887867526) (lf 94300641405253634983526424) (lf 1990771) (lf 15705071722)) (node (lf 10773348927599370633250) (lf 1679561) (lf 3309867) (lf 10773348927599370633250)) (node (lf 1417261) (lf 1728595) (lf 12483493912) (lf 1417261)))) (node (node (node (lf 1597579) (lf 25841409253391) (lf 14832804051) (lf 10469531676)) (node (lf 14161191059) (lf 7852204085) (lf 136904835915977) (lf 136351119769646)) (node (lf 102815008776331) (lf 9150418326558640242840) (lf 136905641320661) (lf 136353804124246)) (node (lf 100617059377319) (lf 7896134315035445444742) (lf 3162443) (lf 100617059377319))) (node (node (lf 900812294115631238) (lf 62126769446959) (lf 991319) (lf 10603749406)) (node (lf 30238650343447) (lf 31339772698647) (lf 58830449360938) (lf 14362820694)) (node (lf 10671595665) (lf 106115557187765) (lf 1990891) (lf 133056611369066)) (node (lf 3825606697) (lf 1053954476615417994) (lf 3342709) (lf 3825606697))) (node (node (lf 95117487743115) (lf 132503030849681) (lf 106993846205060452603936802) (lf 1523875)) (node (lf 100615582834823) (lf 35737953558581) (lf 1080994218402152620) (lf 131954281152576)) (node (lf 319523) (lf 106115490054320) (lf 3326211) (lf 319523)) (node (lf 10994736873683535806474) (lf 13893189830) (lf 9664503824) (lf 10994736873683535806474))) (node (node (lf 43433863536651) (lf 102816619602099) (lf 128108608413863) (lf 16241279011)) (node (lf 3825410071) (lf 106115288719529) (lf 63779392733266) (lf 16241942642)) (node (lf 1417385) (lf 1876181) (lf 3277107) (lf 1417385)) (node (lf 4094042157) (lf 7718232147) (lf 113259898847256) (lf 4094042157)))) (node (node (node (lf 1105927) (lf 25841342136334) (lf 1098999269653364884) (lf 10469810204)) (node (lf 12013756563) (lf 12148170901) (lf 136904835670185) (lf 113261912113206)) (node (lf 32987295203348) (lf 12685107379) (lf 1117027414004498644) (lf 15705350250)) (node (lf 127005875314855) (lf 13490512009) (lf 3162451) (lf 127005875314855))) (node (node (lf 2885804043) (lf 35737416572945) (lf 696345) (lf 10604027934)) (node (lf 47830836371475) (lf 30790016876566) (lf 15772442795) (lf 15704997994)) (node (lf 12953313425) (lf 103916399599773) (lf 7852630077) (lf 136355683172466)) (node (lf 12416524455) (lf 630797) (lf 83572547584016) (lf 12416524455))) (node (node (lf 95118293082253) (lf 106114751733905) (lf 860261) (lf 1597603)) (node (lf 118208171532435) (lf 66524816023607) (lf 7584161841) (lf 13826023502)) (node (lf 1368227) (lf 811075) (lf 3178789) (lf 1368227)) (node (lf 102815948431499) (lf 13893189830) (lf 133050571571216) (lf 102815948431499))) (node (node (lf 43433863667727) (lf 102816619585683) (lf 127008761233574) (lf 12483674158)) (node (lf 17044376608779) (lf 136901614297257) (lf 16443662563) (lf 13825253454)) (node (lf 1876141) (lf 56630151012359) (lf 3277113) (lf 1876141)) (node (lf 11879686315) (lf 102158438002440724053245970) (lf 126454038577176) (lf 11879686315)))) (node (node (node (lf 2617434119) (lf 11812593834) (lf 47834259308566) (lf 133051376877596)) (node (lf 99516071190675) (lf 16443187381) (lf 1925227) (lf 126456051843126)) (node (lf 17044242358287) (lf 12550824091) (lf 8121131065) (lf 16242221170)) (node (lf 127005875298439) (lf 7181279307) (lf 3309923) (lf 127005875298439))) (node (node (lf 5033517067) (lf 106114751783085) (lf 671818) (lf 131951999451166)) (node (lf 47832447049751) (lf 101717107859607) (lf 7315742797) (lf 12885450816)) (node (lf 12953264273) (lf 1581121) (lf 884796) (lf 12953264273)) (node (lf 15637815465) (lf 15906611405) (lf 10939924496) (lf 15637815465))) (node (node (lf 17043571204107) (lf 7084346957107568115856) (lf 1908965) (lf 14362632278)) (node (lf 118209782210711) (lf 66524816023605) (lf 132506990739632) (lf 1876163)) (node (lf 335907) (lf 1859779) (lf 3326245) (lf 335907)) (node (lf 129205167055019) (lf 925773) (lf 10200834072) (lf 129205167055019))) (node (node (lf 1812127763) (lf 8929043885775664726162) (lf 66527500754985) (lf 113261375242286)) (node (lf 2080595979) (lf 136901614280857) (lf 16309182643) (lf 133054732320846)) (node (lf 30239724216359) (lf 118211393167559) (lf 3195205) (lf 30239724216359)) (node (lf 11879686285) (lf 133605092909203) (lf 136349643374616) (lf 11879686285))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ce6118823b0cf1 0x1ce42e0822f0b8d 0xd441ab84668e73 0x53c0aa84688e77) (w 0x1cfe1b984668e7b 0x11ec3a0c4390bed 0x1cd421c85fa8e87 0x1d063a0872a8e8b)) (q (w 0x1d1e39383e30ba1 0x1d2631f83e30b75 0x59c2c2859d0ab9 0x18d23a6c3610e97) (w 0x6ec24e474f825a 0x1d4e0ef82228ea3 0xd1a3aac1870421 0xdcc1eb4757845e))) (q (q (w 0x1d6e1b983d48eb3 0x4aa2b6c5b30ad9 0xb5c159475d81be 0xe54237849a8ebf) (w 0x1d8e05781268ec3 0x11ca3b2c48909bd 0x197c00a47678336 0x194c00a47698db6)) (q (w 0x193c00a476b8d82 0xe1c1e7464f8d56 0x1a5432580148edb 0x1a560e9821e8c97) (w 0x1b1434c82d70e1d 0x1dc60cd82ca8edf 0x1dce34c842f0d4d 0x15623bac1bb02f5)))) (q (q (q (w 0x1dde0b385750b6a 0x1a04197824502f5 0x7f435787050cbe 0x9b42a5856e8ef3) (w 0x197c0bd454b8ab6 0x15f41b0455b8e0a 0x59c2a8855e8cbf 0xd84146874a8aa3)) (q (w 0x118c2888774851b 0x157e0ab85290a56 0x1d2e0ab815b0595 0x10a23bac10f0255) (w 0x523bdc35906ba 0xd3a3bec10f021a 0xdfc1ea477f849a 0x1e0e276846c8f03))) (q (q (w 0x1e1638584890e0d 0xe4a3c3c3ef0c81 0x66c111439386b2 0x1e2e19583448f13) (w 0x1b423c3c5310f0d 0x1e3e298878d87de 0x11da3c8c32b0c35 0x11aa3c9c35906be)) (q (w 0x1ddc173479588f6 0x19f400a47778e42 0x1d2c00a46478c8e 0x196c00a474b8ef6) (w 0x113431e465b8dae 0x87a3ccc6410f2f 0xfec212479b83ba 0x68e0ab81a28f3b))))) (q (q (q (q (w 0x1e7e14c84fb0501 0x1e860c782450441 0x1e8e22f84630a4d 0x1e960628277058d) (w 0x1e9e340842f0d1d 0xc3618881710619 0xc3e0b78175061d 0x97a188c22d068d)) (q (w 0x1184268425f837a 0x1eae2d985408f53 0x1eb60b380010aae 0x190a3d7c1c90396) (w 0xc9429d47b18a0a 0x1ed609a85f08f67 0x1ede39882d70d99 0x15062a185410001))) (q (q (w 0x13ca2a1c02907a9 0x7dc0f247b98a0a 0xb5416b85fe8f77 0x1efe19d834e8f7b) (w 0x5bc0b887c184b2 0x1f160c3846c8f87 0x18b23e3c2d7068d 0xb5c37947c985ae)) (q (w 0x7f410f47cb8d82 0x6d410f41f983f2 0x1dbc16d87b48f9b 0xbbc1a747b58552) (w 0x15f42d985968f9f 0x1f4623c84668b2f 0x17522c7c5b30b1d 0x8bc3e9c68b045a)))) (q (q (q (w 0x1ce43e947d5840e 0x1f5e25e853e8fa7 0x4aa3ecc2db0da5 0x6dc16347db804e) (w 0x5d413147dd8346 0x138c0df849a8fbf 0x99416547e189ba 0x1f960b783128fc7)) (q (w 0x1494295829f0a31 0x1fa629886a88fcf 0x1b04329877d0d51 0x1b2c22686cc8ca7) (w 0x1fae23c852a8efb 0x149429481c30931 0x1fbe0db81a28fdb 0x523eec7dd0595))) (q (q (w 0x15f22f0c5ed0bc2 0x15f61b080010f56 0x1f9a0b4c1690029 0xb2a3d5c52508c6) (w 0x117422847f184f2 0x11241b6844a88a3 0x14940e185288893 0x152e2a581668897)) (q (w 0x15f23f9c271058d 0xd0a1cec39d0746 0xefc26843a38656 0x134612c84de877f) (w 0xc23fac4bd0951 0x704012c025072e 0x1fde24484e48383 0xfa61f883e90af9)))))) (q (q (q (q (q (w 0x1fe61d080f90885 0x88a3fdc3870851 0x11c1e947cd8f9a 0x153c2bd85908ffb) (w 0x11ca3ffc001074e 0x68a400c197091a 0xbd41644803836a 0x161c1b04805832a)) (q (w 0x108c01484248b0f 0x201c1c88422900f 0x202e1b984229013 0xb1416380270345) (w 0x203e05f8122901b 0xb12408c47b08cd 0x254163481385de 0x205e0cb8472902b))) (q (q (w 0x16041b048198922 0x11cc015838e8b03 0xe2c23b481b88e2 0x11c43a88476903b) (w 0x207e24485248ea3 0x12621d4c3a907a5 0x16141b048218376 0x11b40d684868b0b)) (q (w 0x165c1b041ad88ce 0x208e05f82b48b2f 0x1372412c3870845 0x19c09248278912) (w 0x20ae16a83469053 0x1142416c2f30a51 0x56c140445182ba 0x6860ab81a08503)))) (q (q (q (w 0x146228bc4630a2d 0x574229451988c6 0xe3e1ac838e88a7 0x100a13fc15b04fd) (w 0x5640f2440386ba 0x78e0ac81e283cb 0x1012200c35d0801 0x55c0d2440586ba)) (q (w 0x1d8622f8760834b 0x9f21c8c3590721 0xd6c1d7427d82b6 0x126622f8498875f) (w 0x133224ec45f0939 0x118426744cd88c2 0x126e22f849a899f 0x1f4a3cfc15b0f3d))) (q (q (w 0x5643dd47d3867e 0x120e22b84828f77 0x73a1d3c353074d 0x115c24241cf82a2) (w 0x121e22b8486890b 0x9b2286c45b0a19 0x54c135426d82a6 0x131e22c84c684d7)) (q (w 0x7321fbc35507ed 0x53c0c641cd82a2 0xdf61a8837c831b 0x113a1bdc35106f5) (w 0x31c3ce444f82aa 0x20160678804905f 0x1dda3dac7b50e1d 0xd4c3ff47778ce6))))) (q (q (q (q (w 0x1ebe0a887ae8fff 0xfa21cec3530739 0x153400043e986aa 0x153e2a780008a9b) (w 0x22a2c5450001 0x152400045478a8e 0x15262ab81668003 0x59a2abc55902cd)) (q (w 0x15fc1b041678aba 0xd862c183608ab3 0x15822aec5b30b11 0x16cc2b145618b66) (w 0x15162da85448ac7 0x15622abc5b50aad 0x16c42a345598b6a 0x15fe2d885808a8f))) (q (q (w 0x22c0c5ab0b29 0x16ac1b040018b56 0x15362ce854c86c3 0x15a22c1c59d0b09) (w 0x15ec2b945698af6 0x15e62bd85788ae7 0x522a7c57b0a9d 0x5b400a415782ae)) (q (w 0x5760ae801482db 0x520a6c14d0029 0x56c00a415982b2 0x5ae0b5801482b7) (w 0x522bdc6610029 0x199400a45858c4a 0x165633880148b13 0x522cec66d0029)))) (q (q (q (w 0x19d400a45ab8c0a 0x16ce33480148b63 0x5ea00ac5bf0029 0x340bd4007800e) (w 0x46008817a801b 0x113a0bdc65702f5 0x1142227c45506ae 0x1174229445186be)) (q (w 0x16d60dd876088a7 0x5320aec35f02b9 0x1b742bd414d8caa 0x5ee36f817a8af7) (w 0x16222c2c6310b09 0x1bbc2ca45898dc6 0x1676375859c8b2b 0x16c22d5c6110b55))) (q (q (w 0x1b9c2d945b18de6 0x562e480148b67 0xf32216c42d0b05 0x16fe222841f023e) (w 0x8040b7849b09c9 0x18163f085c98f52 0x148a312c5310ced 0x195e26c853b0682)) (q (w 0x1986006800702b5 0x1d32332c3a1087d 0x2543ee466988fe 0x15342b8466d800a) (w 0x19d607c880e8ce3 0x137427282010f51 0x2f405b854e8dbb 0xca42a846df824e))))))) (q (q (q (q (q (q (w 0x20c600281128ec3 0x1394419c2250689 0x34c21248358912 0x20e60da82c4906f) (w 0xe7241dc0d702b1 0x1104221883d87ea 0x21062998676907f 0x211625e88438d12)) (q (w 0x10fc27784a10a71 0xc1c983d48943 0x1414195853c908f 0x212e09186269093) (w 0x213626385830b51 0x168c241484f83ea 0x130c3a648518aae 0x9942784853898a))) (q (q (w 0x153c2c6837c90ab 0x21661f3842490af 0xb3442dc5030a51 0x217e179852a90bb) (w 0x19b2430c0f90881 0x165c1fb466d8136 0x218e06684248b2f 0x100a432c4bd0a71)) (q (w 0x219e2138423012a 0x48c0928019107d 0x4cc303862701f2 0x1a0c1ee85c10272) (w 0x122c23845c18c8a 0x181e039854e8917 0x10d421c85c10bc5 0x34c0d045c18d1e)))) (q (q (q (w 0x3f42cc83f6907f 0x218c22183610c4e 0xe8433283e707b2 0x1372313c67b0d06) (w 0x14bc3444869872a 0x1e9c21a842f0c4e 0x10e42f185c10d1a 0xab413545c18d1e)) (q (w 0x29c066884a8c4f 0x21ae2a885a69097 0x11ca436c50510c9 0x109a437c477072a) (w 0xa5413f4871871a 0x344063864690e7 0x21d604b82c68c8f 0xe7243bc0bd083d))) (q (q (w 0x147c29e4879817a 0xda41c2886690f7 0x9941f384f290fb 0x220613c82c490ff) (w 0xd3a441c0dd084d 0xac0d0488585e6 0xa02443c47308e2 0x222616582c90526)) (q (w 0x109a445c0db033e 0xb341a34385870a 0x223e2498370911b 0x1f9a448c0e110e1) (w 0x14a2249c3690926 0xc1429548938a32 0x225e2b481cc912b 0x22662a485630399))))) (q (q (q (q (w 0xb2a44dc44d09dd 0x11e4235489d84ee 0x22861768528913f 0x14aa451c0f30245) (w 0x5c428c48a585ee 0xf6c34548a78932 0xec25f857c9153 0x119c25784a906ee)) (q (w 0x22a42448687089a 0x19941f683f50886 0x1704322867b0d06 0x11e434483a10d1a) (w 0x12f426e868a8c8b 0x149428185390976 0x210432286890b82 0x19161f6883c8b83))) (q (q (w 0x48a33dc5111141 0xbe42944683815e 0x22861938342907b 0xd3a2e0c6250b81) (w 0xe6c3ac48a98662 0x22b61c384709157 0xdcc343844d08cd 0x22c61e7876d115f)) (q (w 0xf9c41288af0845 0x22be458839b087e 0x11e42e0867f1086 0x145429448438d1a) (w 0x8f42ab856a9163 0x15ae1c483d4847b 0x12ec26e88450d15 0x210c29285030a72)))) (q (q (q (w 0x197c2c783a69087 0x125424481a28b1f 0x17041e9867e908b 0x1a341f7843f0736) (w 0xf52421c8430d02 0x99c27848b3870e 0xdfc43348b58a16 0x191c2f148b786d2)) (q (w 0x20fa323c439084e 0x191c21385e30006 0x22b423b81bb0872 0x114c421868f070e) (w 0x170433f867d1082 0x286050809c8c8f 0x1e9a33ec5050a79 0x10a2323c8430c8e))) (q (q (w 0x11ec457483f87ce 0x1a1c2e0867f0d16 0x212c21248b98d1a 0x13bc25483e7087a) (w 0x22bc3f0851d0976 0x10e445b85e31172 0x11342e0867f0d0a 0x1e9c346868f0d0e)) (q (w 0x15642c5451d8d12 0x2104323851c8b83 0x8e42a8451d9086 0x60c23445e3846a) (w 0x2fc093447f88fe 0x19fe1cd83d28c8f 0xd3c23c822509b1 0x16b428646858a4e)))))) (q (q (q (q (q (w 0xa4420585ad8b06 0x1a261d683d28d0f 0x1e9e1ff80d90849 0x1a1e29f86870a71) (w 0x137228ec6250a39 0xffc21246258776 0x21060de84e487ff 0x1b722e4c3bb0b91)) (q (w 0x17243f046258c4a 0x1f861cd83d68b93 0x210e1ea83950db9 0x9aa425c3670a5e) (w 0x122445648af8ade 0x22ee0cf881c9173 0x22f604c80910ff5 0x22fe24883070a55))) (q (q (w 0x230613585730b0d 0x149a461c3030a55 0xc5c16248c58546 0x9c04a8156918f) (w 0x232e1c484269193 0x23362a48563039d 0x7c41db840d0519 0x45e08c8117035e)) (q (w 0x214a08cc2e50d4d 0xb7c45041f18902 0xd0c147853c851b 0x8ac2a4428f864e) (w 0x3fc2a643b7844e 0x8ac0b3440d81fa 0x71429548a1844e 0xd120e0c0250382)))) (q (q (q (w 0x3432548cf864a 0x2346003869d0022 0x87a469c24f043d 0x69411148d58486) (w 0x23660f088d78f9a 0x88a46dc02b0445 0x8823ddc2210f76 0x64c23948dd849e)) (q (w 0x238625984e291bf 0x12ec27148e3843a 0x43c086864a91cb 0x1a7634e88d091cf) (w 0x872468c1bb0349 0x3e409248e98326 0x23b60be821491d7 0x1f9e3f388a70fd9))) (q (q (w 0x109a453c29904fd 0x56a464c4231192 0x1143dd48ef8126 0x7ac3d648f18446) (w 0x23d60cd82c891e7 0x23de0ac81570445 0x23e61ac835b07ad 0xf4c1c3804911ad)) (q (w 0x6ec0d048fb87aa 0xf4a47ec47108ee 0xf8c2e648ff8776 0x17c406b85e09203) (w 0x24161c384769207 0x23f2483c4990a4d 0xa041634909870e 0x22240d18171036e))))) (q (q (q (q (w 0x6240c087ac836f 0x242e3d187228303 0x17061a885c106f5 0x117422f88ad0e25) (w 0x24361d583d2915b 0xd5e1ab84550f59 0x109a3d6c2531151 0xd24184490f872a)) (q (w 0x2446294844b0536 0x1cca489c5050a45 0x3543b4491587c6 0x71c025491781b6) (w 0xc00580e69233 0x247648b812a9237 0xb2416280db11dd 0x24861c183d4923f))) (q (q (w 0x1efa491c48908e5 0x68c0b8816f036a 0x1efe16382c501b6 0xeba3f1c17d0fc5) (w 0xe541c949258772 0x24a625e853a924f 0x13c2495c3210445 0x1dc2dd492d889a)) (q (w 0x1942e5492f80d2 0x49a497c92f0c66 0x5c4483493180ee 0x24ce11786c2920f) (w 0x24d636180770c59 0x24de0e6854d0acd 0x24e62eb824b0da1 0x1c7c00680070b29)))) (q (q (q (w 0x91411f80069277 0x91411f8660927b 0x34003864e927f 0x55c10e49418d66) (w 0x5ec006800702b2 0xc8c298827e9287 0x250e0088942928b 0x77400380110ed5)) (q (w 0x8724a3c6c903a2 0x43409549498632 0x21bc1c7494b8186 0x1b2c1ba86c4871f) (w 0x253e1b98476929b 0x254611181d50f75 0x254e1ee83e30df9 0x424aac1990445))) (q (q (w 0x10e42ed49578d66 0x243c24d49598c42 0x256e0158426921f 0xb2a4aec0df0e95) (w 0x256c3a5495f8332 0xc741654961821e 0x259606e812a92c7 0x259e1b684030849)) (q (w 0x1cba4b4c5050dfd 0x14cc0f1496b8a0a 0xc8c049894492db 0x25c6226869e92df) (w 0x18f24b9c2750645 0x6741104975897a 0x25e6013822092ef 0x14641b488210a55)))))))) (q (q (q (q (q (q (q (w 0x11ec26c497b8a52 0xa14040862692fb 0x25fe2ae85488c4f 0xe424c0c3a10885) (w 0x260e2018867000a 0x22a24c2c49108e5 0xbcc162498785e6 0x262e226846c9313)) (q (w 0x23224c6c3ef087d 0x80c271498f8056 0x264e21885fe9323 0x10e42f84995885e) (w 0x26661608222932f 0x26564ca89970e1d 0x265e2f784310de9 0x1da24cdc2990589))) (q (q (w 0x10c42fc474b8e96 0x267e21885fc933b 0xb2416280930501 0x268e21786349343) (w 0x26824d2c0d30c69 0x6ec11048c7918e 0x23da4d4c1bf134f 0x4343a549ab81ae)) (q (w 0x26b606f875d021e 0x210a4d7c92707a9 0xebc1e9484386ce 0x13924d9c3671363) (w 0x14ac4ca49b5892a 0x118c22f8524936f 0xe5e1cb802e88c7 0x26e612c82530d39)))) (q (q (q (w 0x26ee35183db0d2d 0x1a5a021c04300b9 0x1ac2a7405d80ee 0xd7c22949bd8b0e) (w 0xefe23083be88a7 0x245a410c45f1041 0x44330491781be 0x26fe0ea88d48cc3)) (q (w 0x25024afc0e112bd 0xdac249494192ae 0x24763ae891c8927 0x165a1abc15506ad) (w 0x14445459786aa 0x16b622d85ac9117 0x23ea2c7c3530b1d 0x54449b48fb8006))) (q (q (w 0x214e22c8852926f 0x6020f8c45703e1 0x115c3344181829e 0x39400280e88cd3) (w 0x3a60bd866081cb 0x19862a3855300f1 0x11a24abc1991111 0xc41849c1889a)) (q (w 0xac23788d09063 0x16e41ee86129387 0x2716174834e8b73 0x1fca4e3c3670f51) (w 0x5f411049c981aa 0x273623c84e49397 0x273e14080050345 0x137a4e8c295118e))))) (q (q (q (q (w 0x109a4e9c45f08c2 0x271c24d49d58722 0xf544d98392938f 0x276602483d293af) (w 0x12724edc4b708a5 0x121224ec47310de 0x1224293486f90d6 0x247c0cc815693bb)) (q (w 0x35406d88f693bf 0x278e13882c493c3 0x27962938299058d 0x279e394847b0e6d) (w 0x27a6392847b0e61 0x344f5c01111ed 0x8fc122817b127a 0x34008858893db))) (q (q (w 0x24f6122823f127a 0x1c00680110b61 0xba417989ef8e46 0x11da4f8c1bd047e) (w 0x35443a438f871e 0x277c4f0812b10eb 0x35409549f391f2 0x1da448b877a93eb)) (q (w 0xe8422249f78012 0x27ee282870c93f3 0x14024fec3a1095d 0x75410e45138a26) (w 0x28061cc803093ff 0x250a501c1bb1291 0x261a502c331065e 0x14cc2294a0784a6)))) (q (q (q (w 0x1f3e12c87ce9413 0x1772505c0d3058d 0xfbc27749a5934a 0x1c8c282871e941b) (w 0x16c4282893a941f 0x283c003800d0022 0x133402d8204941f 0x34008815c80b7)) (q (w 0x1272508c45d000e 0x9bc0744a138336 0x285e0088156942b 0x22a250cc17b001a) (w 0x104428c4a1b847e 0x287e2828732943b 0xfc510c1eb1131 0x1414353403f82a2))) (q (q (w 0xc0c122834e9447 0x289e2268810944b 0x153a514c47b0a45 0x153a515c0f701ea) (w 0x9bc1914a2d815a 0x95c50a4a2f866a 0xa41644a3184a2 0x220401382c69467)) (q (w 0x2854163488184f2 0x161a51ac027032a 0x282423b4a378bc6 0x28ee1ed863e9473) (w 0x28f613c826f0a31 0x221251fc10b145d 0x2441634a41918e 0x1772521c2770646)))))) (q (q (q (q (q (w 0x271c2724a4581a6 0x291e06c82c6938f 0x2852524c19b0589 0x292e16382c9032e) (w 0x29363cc847b08d1 0x23a2527c49510bd 0x12442954a51848a 0x10444034a538606)) (q (w 0x3744814a5590ce 0x36c2f049038832 0x442f04a5781aa 0x17d400385f5001a) (w 0x3400385b294b3 0x56252dc7170022 0x1a5a52ec011000e 0x221a52fc6f9030e))) (q (q (w 0x2bc2f84a618912 0x10e42f34a63817e 0x299e21c85fc94cb 0x179c534c4390d79) (w 0x263e004898e94d7 0x79410f4a6d8006 0x3e43054a6f8006 0x1794058869894e3)) (q (w 0x2bc2fb4a6394c6 0x1c2c44a73830e 0x29d6389800d0022 0x1caa49dc0111275) (w 0xada53bc6a7030e 0xdc4794a79817e 0xd1253dc2150422 0x3440ac4a7d845e)))) (q (q (q (w 0x1ce43674a7f818e 0x5d43f247398faa 0x1f9603286348fab 0xb223b0c3270ec1) (w 0x139c4d04a81819e 0x20760ce881c9507 0x844109801b0319 0x11cc4d4849c950b)) (q (w 0x2a264fd8522950f 0x2a12545c0870b2d 0x1f5a542c5490ac2 0x6641104a8d864a) (w 0xfde20483f6951f 0x49a4c2c1931309 0x90c2ad4a91814e 0x16bc2864a938492))) (q (q (w 0x2a5e09f85cc952b 0x14a254cc17d0435 0x150254dc51105fa 0x4dc4804a9d8176) (w 0x2a861ef8a36953f 0x1392551c48708d1 0x2d454e4aa584ba 0x113c28384f0953b)) (q (w 0x852227c59f02ce 0x1ac2a64507844a 0x121426c459f80e2 0x18d2242c1ef03ea) (w 0x4e42f84aa794c6 0x15642cd843a9553 0x1394265888e8877 0x66c110455989c6))))) (q (q (q (q (w 0x14a414c897a8b37 0x2aae22684f4911f 0x205a556c0c50ed1 0x113425748178386) (w 0x2ac62d38aa2955f 0x4b42f84ab38aa2 0x63c4d04ab58c2a 0x2ae633f84ac956f)) (q (w 0x9b255dc3ef0f71 0x8b43e34abd8ce2 0x2b0601e858e957f 0x2b0e21783dd0e01) (w 0x2b1634e84950d45 0xd461a88355083d 0x834563c2210a39 0x2af2564c22502fa))) (q (q (w 0xd1a55ec153010a 0x2b361698acb846e 0x49a567c32b0c25 0x2b46316851d126a) (w 0x1762569c22d0689 0xba561cac3085e 0xf6c2ea43998732 0x18fa56ac9530b96)) (q (w 0x10bc39a4ad787c6 0x124423a4ad987c6 0x2b6e2098a3c88eb 0x139256ec067024d) (w 0x87a56fc49504b6 0x2b8e0e88ae18482 0x179202ec05d0c51 0x17a208cc7bd0232)))) (q (q (q (w 0x17723dec7bd0fb2 0x1f6620c8a630166 0x882572c4890a55 0x91e1238ae7831e) (w 0x29760bd800d14b9 0x1102574ca2b0b0d 0x34088441d883a 0x61c10a41118022)) (q (w 0xecc03889bc95d7 0x110c47583f50812 0x1c344dec0f90882 0x95412d80e895db) (w 0x18844de873695df 0x2bc637887210ce6 0x1c5437286671379 0x48a579c72f0c36))) (q (q (w 0xf7c2be441d883a 0x61c1ba898a95eb 0x24ee38f893a95ef 0x170a57cc2af0429) (w 0xb1257dc5d905ae 0x1a42e34afd82ae 0xcac30e4aff8d86 0x2c0e07c861c9603)) (q (w 0x1d82476c8ed0591 0x29c4764b0585c6 0x15d417348ed824e 0x2c1e0cb89a08aeb) (w 0xd1c0be82cd0591 0x9945054b09842a 0xb5c1a14b0b859a 0x14f41da884e961b))))))) (q (q (q (q (q (q (w 0xd64238484f8a72 0x3f457a435f86be 0x110a238c42b083a 0x28544064af58766) (w 0x19745768614961f 0x2c02576c6d90e06 0x2bf2588c3430eae 0xecc5604afd82b6)) (q (w 0x2c4e11787c69583 0x40258aca3d0a51 0x842080c5470aaa 0x1914220455582fa) (w 0x144429446458886 0x1f442954b1785fe 0x1bec25e86fc8fa3 0x1a5c16b87009633))) (q (q (w 0x1c008859c9637 0x1ba43a64b1d801a 0x149a3a6c66b0e32 0xfac2be4b1f8a22) (w 0x2c8617c8ae487d7 0x1112591c20309bd 0x2972592c0ff074a 0x61c4e041f783ee)) (q (w 0x2ca621e84f4964f 0x1cc2595c1350c81 0x2cb6392872d1452 0x1ad435c8a290d79) (w 0x5c40ba8260965f 0x1ab403b862a84c3 0x2cce475860a9663 0x107259ac0690b99)))) (q (q (q (w 0x9740a14b3794e2 0x1c6c58e4b39869e 0x17bc21c8700963b 0x176421c85b69677) (w 0x2cfe59d83dd167b 0x217a5a0c0650b89 0xf6c3a24b43837e 0x2c6429f4b459676)) (q (w 0x1c3c4fd853c968f 0x2d2e48580e89693 0x50a5a6c9310d59 0x5c419d834f04ae) (w 0x7fc08d4b4f82de 0x50c19cc339069e 0x2d4e09e8b3e96a3 0x217a27cc4f91059))) (q (q (w 0x13e44c4842308de 0x2d5627d882c89f3 0x2c8c1a744f989f2 0x13fc2124b2384a6) (w 0x2d5e5aa880c89ff 0x2d3a5acc2591369 0x13fc1634b4f827a 0x94c4c8888496b7)) (q (w 0x81c27c8b5696bb 0x13e621886af14d2 0x29a25abc3e30bb1 0x1ea27cc4f905e6) (w 0x157c4094b5f809e 0x29a45aa82ef02de 0x167227cc53109f2 0x217a2afc65b07b6))))) (q (q (q (q (w 0xeb43b648138912 0x1abc5238b4d0c9e 0xbcc103880d0862 0x13e44c480270a6a) (w 0x1940934b4d814e 0x2d8614c882c96ab 0x13e45a680930502 0x3b44ca4a6994d2)) (q (w 0x9403d4b4d9166 0xbcc40989d096c7 0x94c5b080e893a3 0x1e8c10389d1110a) (w 0xb1a5b2c2f3058e 0x1aba5b3c2f316c2 0xa04237809b0852 0x2d944478b6710be))) (q (q (w 0xbcc16382c90f46 0x1bfc1ee85d696cb 0x2da60768b3e96cf 0x1abc5b5c387084d) (w 0x2dbe01583d496db 0x2da45b68b718346 0x10c427c8b65040e 0x10a25b4ca690592)) (q (w 0x1abc591809b0b6a 0x274c14a80e90502 0x2d945b4825d069e 0xb1c164843109f2) (w 0x26c212429594d2 0x1abc44482cb1647 0x2da621884f914d2 0x2cfc45988cb0345)))) (q (q (q (w 0xd241024b6d840e 0x3402781db0992 0x138a0edc25d13a6 0x76c0ab80110992) (w 0x274c3bd82e9033e 0x132400341db84ba 0x274c0ed81a309c6 0x1abc5b48b6d04ba)) (q (w 0x13e45348b65040e 0xa5417480ed0862 0xa5621c89ee83b7 0x2d1427c81db0a69) (w 0x10c427c8a6916ca 0x2d944ca8b6b01da 0x3b421884f914d2 0xac213899483b7))) (q (q (w 0x81c5b481db0346 0x10c427c8a6916ca 0x256c0d141db81da 0x1d42534c2070592) (w 0x11941c388ad10fa 0x21f621b85868ea3 0xac0db48ad87be 0x2c1a5b2c66d1112)) (q (w 0x19b42124b0782e2 0x49c05381b716d3 0x26dc42f85d900ca 0x81c4d081950376) (w 0x2d3c1778b0702e2 0x3b40ed843905de 0x204c5a641db89f2 0x1e8c5038b0e936f)))))) (q (q (q (q (q (w 0x24c43804b0f85e6 0x28545188986969b 0x114c3a889949463 0xda44494b4f8a66) (w 0x2034137885f0932 0x25ec520489385e6 0x5cc5b6c1711686 0x2d4c4ac4b7385de)) (q (w 0x3b459d807711d6 0x15f24dbc813136e 0xdcc1e683b3007a 0x2a40568125084e) (w 0x2cec5a68077014e 0x1bc40768995086e 0x2d3621c87210ce6 0x14cc45b85c907a5))) (q (q (w 0x2c3c4ca8723169a 0x13e40768207136e 0x1c2a4dbc43903b6 0x219a5bac99707b6) (w 0x344c4851508de 0x14a442f87a3142a 0x42c08d4b7785e6 0x7fc20984150286)) (q (w 0xcc44c3851904a2 0x3642af8b7702ea 0xbcc2948b751122 0x28f420a8b509123) (w 0x292c518831f15b6 0x1e8c2948891058e 0xf6c59d489185e6 0x13e407688910e6a)))) (q (q (q (w 0x26dc218843903b6 0x1c24432870a9123 0x20942088866930f 0x11bc1ea4825870e) (w 0x140c41289869463 0x2d3c17985290a66 0x76c27c80ed1122 0x1702412c9b70862)) (q (w 0x12ac107846d07be 0x1cc2448c44d097a 0x1c444889878a66 0x1cd439080a7024e) (w 0x11344c348918786 0xe243ee826509ea 0x2244212842707ce 0x26543a08737169a))) (q (q (w 0x81c4db88251126 0x10dc0ed84f901da 0x14fa412c4310872 0x2d3e19289b791ca) (w 0x20941778259069e 0x1c04504890496a3 0x294c4ca873507b6 0x262c4c34b75832e)) (q (w 0xb241b9817d130f 0x1cdc5a68891084e 0x2dd45b989950e82 0x10e441282ef16a2) (w 0x3b427c81db086e 0x1c50b41db8862 0x139227cc00d02f6 0x224612c8825891a))))) (q (q (q (q (w 0x14e250bc1db0c55 0x122431f84bd0a06 0x10e4321885f0a52 0x76c50b85330c7a) (w 0x2c3e5278b0e969b 0x6fc4c483171109 0x217c58788930376 0x14c45a684390c86)) (q (w 0x285e0ed8a17040e 0x285c17984390c85 0x285e2f381db83b6 0x2cca2aac5550589) (w 0x3143f94b33925e 0x34c27f8a0a8fe7 0x13fc59b86ae89ff 0x13fe0ed85e70276))) (q (q (w 0x2cdc57688b31665 0x76c2f3813f0276 0x10bc3574b3389fe 0x22125a6c6bd166f) (w 0x1cd25a8c2610546 0x4fc2f34b5796ae 0x94c5b08b4a96e7 0x293c40689d1110a)) (q (w 0x26824e8c51b0a5e 0x20b25bac7a312f6 0x27442978b7516a2 0x76c5b98b33040e) (w 0xac04d81b693a3 0x282c21384250592 0x1af421786af01a6 0x285c103852f16a3)))) (q (q (q (w 0x26824e8cb3313a2 0x25f24e7c80d139e 0x174c2ea8b77897a 0x2dee09d8a1696f3) (w 0x1ae45bec3e30b89 0x49c0328b7896ff 0xb24053885f0d7a 0x9640df81b50d6a)) (q (w 0x5bc19d834f044a 0x287c496433b82e2 0x25aa5bcc7330e5a 0x1414494496b897a) (w 0x20345b089ce9703 0x274459982070676 0x81c5a88b7b09fe 0x4fc27f8a171666))) (q (q (w 0x179a19dc62b142e 0xcee0ed833b05e2 0x14e227fc13f0b89 0x17ec4e8c4bd10b6) (w 0xcec29985f91026 0x17e250bc2f303b6 0x221419285330fae 0x2c3c44985fb1686)) (q (w 0x81c2ff8a170a62 0x2d5250bc33b03b6 0x4fc52585d9014e 0xbc448587ad1026) (w 0x1ccc4de861c9667 0x2194374866b0e32 0x4ec57985290a06 0x1ba619d853305e2))))))))) (q (q (q (q (q (q (q (q (w 0x2ccc374813f16ad 0x1ba619d8a170a62 0x224a599c5310675 0x81c3d18b0f16da) (w 0x2ccc578833b05e2 0x1ba63748a170276 0x16dc476c06511d9 0xccc1a7813d044a)) (q (w 0xc9459c85fa942f 0x17f4282867d10ca 0x14cc2fc8a170a62 0x285e0ed86e90676) (w 0x109c1c383dd0bdd 0x1944ca8127014e 0x76c374851b0b6e 0x2d464de85fc9673))) (q (q (w 0x2ce409e85db1666 0x76c2f585df0be6 0x17ec12984e49673 0x141429184790e86) (w 0xcec59c85310bfa 0xbbc52c82cd0dd2 0x1d0e0ed8a1705d2 0x5f41a7892f0a0d)) (q (w 0xb2418b813f070e 0x2bb40698a0b084e 0x4ec3748531085e 0x141e19d874305e2) (w 0x65e0cb81bf08e5 0xc5c0158803069d 0x34c50584270592 0x4ec103842f15da)))) (q (q (q (w 0x2ccc19d874305e2 0x1c2a283c6e90a0e 0x1ba621785cd07c6 0x204c06989a30c85) (w 0xbc43d686391496 0xf9c41b86348c73 0x190c3d884ef085e 0x18e431d8b0f0f32)) (q (w 0x14c432082070a66 0x141c19d81db0bba 0x4fc28385bb15ae 0x76e28381db0bba) (w 0xcee4ca80df16b5 0x2d2a283c81303b6 0x1efc139851b16ba 0x76c28382070262))) (q (q (w 0xc089891c8c73 0x76c31c833a8227 0xcec0b787c08677 0x141c09887bf04e6) (w 0x265219dc1db040e 0x2dac59f45079026 0x204c283863981be 0x1e7c416450783b6)) (q (w 0x293c4e7880d1392 0x141c19d81db040e 0x68c4e481128e87 0x37c1648419139e) (w 0x1d0c09887c3132a 0x141c19d81db040e 0x17ec218870a8227 0x141e4ce87088677))))) (q (q (q (q (w 0x1aba089c11316fd 0x18523a1c5e70862 0x247a3cfc5db0862 0x44a3d6cafd033e) (w 0x76c09a81db026e 0xbc41798a6a8227 0x204c58747bf8226 0x81c09a89950f83)) (q (w 0x18e43e1c1db0f7e 0x1efc0ed81350f82 0x7145004639840e 0x1ce610387389007) (w 0x295a41bc0cd1205 0xaa43ec49038196 0x247e00789f68fb3 0x26b2389c7131279))) (q (q (w 0xbb44f2493d8832 0x21be22b886e935b 0x288244cc1511131 0x116442649c982a2) (w 0x5860b08484909b 0x25ea242c1770ab1 0x1e8c44745598f46 0x247e009891e911f)) (q (w 0x18e24bdc2550909 0x4aa31cc1db026e 0x13924f2c2c7063e 0x2794177834d121e) (w 0x1f0431c87c301be 0x18e610381db0f7e 0x1f0648184311239 0x296c58e8a0f10c9)))) (q (q (q (w 0x36c06a81588f87 0x1cd45bc872693cb 0x2d0c0dd8a4093ef 0x265442f889302e2) (w 0x76c31c8531026a 0x2652449c7bf040e 0x12f42e94a01826a 0x285a510c4d9142f)) (q (w 0x4dc19d84d907c6 0x1efc31c8533026a 0xcbc0064a1783b6 0x285c11288a9110a) (w 0x114c40c84630f82 0x280442f84790a66 0x76c3df85311126 0xb1a3e0c1db0256))) (q (q (w 0x76c3e08129063e 0xbcc4ca47c18f7e 0x1f060ed81350f82 0x1d7440cc0df12c1) (w 0x37c16482c704ee 0x16c14a8a58910b 0x20644b382cb0636 0x37c3ae810f021a)) (q (w 0xbbc09a81370262 0xd24179834d05d2 0x1efc0ed88850a66 0x1efc29887c10c72) (w 0xa560fd8a5c80b7 0x27ba1a4c7870c55 0x24ea31cc331065e 0x1b623c3c331065e)))))) (q (q (q (q (q (w 0x91428e435186a2 0x1f060c788c68f7f 0x87a442c27702b5 0x2b642ec489383a2) (w 0x258612586e90e1e 0x25841a782f11329 0x22ba4b0c05b0a3a 0x10cc35748af8002)) (q (w 0x1ba24b3c6bd0bce 0x28064ca86e9827e 0x280439a87d70e61 0x1ba44b34a01864a) (w 0x258450085330d7a 0x25860fd821e8dd3 0xba427189d31286 0x14743e7877f049a))) (q (q (w 0x138a3e7c05b0dd2 0xd2c4db4967938e 0x1ba637487cf064a 0x1f3e27289a712cd) (w 0x17024d3c05b0a39 0x1742011c4690046 0x1f0a4dbc7270462 0xb1c164826f031e)) (q (w 0x224c3e149c79436 0x271c17482ef069a 0x1ba64d386e901be 0x18e23e1c3590845) (w 0x2ddc58e47c18f82 0x914112871314b6 0x18fc526863a8e27 0xcbc4518322938f)))) (q (q (q (w 0x29c0be8219138e 0x1c4c13782c7058a 0x283c49449c79436 0x231c0c78a5b163a) (w 0x271c1a78325065e 0x29c45149c79436 0x285431c82c70646 0x1f02500c723048a)) (q (w 0x71c500834f065e 0x190c22684bd0956 0x1cdc39a872b0e62 0x1ba44d38a1b138e) (w 0x1c4e11f87128dd3 0x283c291847b14e9 0x1c4c10f47c1963a 0xba417787c103a2))) (q (q (w 0x1c4e4d386e9059a 0x1c4c4f8889313dd 0x269c37482e905de 0x1aea174c5330a62) (w 0x16c33b46e98a0a 0x894546834e8e27 0xba435b84bd12fa 0xba435c82e90d6a)) (q (w 0xbc61788a6a8f83 0xba435e82e90f82 0x271e1258b7c8f83 0xd3c4f8c3250cf9) (w 0x1aec0898677138e 0x1f0429782e90d72 0x44c17482f08227 0xbc60b88ab68227))))) (q (q (q (q (w 0x1af23e0c8530a71 0x166a089c11305d2 0x114c4d38a13032e 0x1c4c174c1130a66) (w 0xbbe1778b06938f 0x284c22984b70f11 0x44c17482ef138e 0xba4298871285d3)) (q (w 0x13f4122849c85df 0x12de0cd82c50b36 0x66c25b834d0441 0x44e08982e905de) (w 0x24c2174c5310d79 0xc5c16342ef814e 0x138c4b087ce869b 0x12cc10f44b7849a))) (q (q (w 0x269c12684e3096e 0x269c126859b0226 0x20e440641138226 0x156c21789ee896f) (w 0x1cd4217870a89fb 0x13d43f1846c8e27 0x109421383e706e6 0x1f8e13b8a468f9f)) (q (w 0x1f0a41cc1d114b9 0x11343e7435d86ba 0x17f423d89128f87 0x258621c87410e8a) (w 0x271e03d804d0289 0x280613b80d90fb9 0x10e43a288650bf1 0x14c429989610a3e)))) (q (q (q (w 0x1fbc44e451f94d6 0xc8a3d2c0c50f4a 0x21fc3ee47ef864a 0x1b1428280d3084a) (w 0x34c3a5487f8da2 0x21fe217887e8e97 0x2586368886d0d99 0x1bb43948a3712f9)) (q (w 0x14144b583df0cde 0x195a4b5c43508b6 0x1c2423d8657897a 0x195c397497d8e0e) (w 0x21b4596465793ce 0x13cc1328a0b059a 0x34c21283e70cae 0x10bc146896b12fa))) (q (q (w 0x1f0e06987c28caf 0x44c299865712c1 0x1cb41f3889a8caf 0x1c4c29980d3084a) (w 0x195c3938a1f0e66 0x13ca32bc5310a3e 0x1ba435d8b2f1616 0x1abc069842507ce)) (q (w 0x26c44446e9885e 0x1ba428f49618596 0xf4c36146e98cae 0x1b3421f86650736) (w 0xb242f1888c92d7 0xf7c22a817d0b0e 0x1cec39e84670f2a 0x10d435a828d08f6))))))) (q (q (q (q (q (q (w 0x1abc069842706e6 0xf9c297896b085e 0x10bc35780d3084a 0x44c28f86570dd2) (w 0x23da28fc6570d72 0x4e4306465791f2 0x17745a885da8dd3 0x17ae2f985df0bd6)) (q (w 0x18ec30c89bd0e51 0x1cee33186e10e22 0x18d239ec0d31559 0x41c2d5496b95da) (w 0x4e42e8497d821a 0x279e09c85f6937b 0x285e21784250d5d 0x1cf6048873d0bc1))) (q (q (w 0x269251bc0d314d5 0x22724d2c0a70246 0x1d2c2f04a4181b2 0x5b407683128bc3) (w 0xd742f08afd02d2 0x27e4361474b8832 0xe6c48c4a4d8d9a 0x12f422687f50956)) (q (w 0x14cc5ab8731009a 0x14c439b878b0c42 0x1a3c39a822f0e56 0xb340e385549233) (w 0x29f419287570646 0x8bc48c85b104ee 0x1b4c35e87350d1e 0x1e2a2aac51f0226)))) (q (q (q (w 0x44c369879b044a 0x27ba48cc5550a3e 0xf8c2ec87cd15c6 0x24643108a3f03ba) (w 0x15540ee851f0e6a 0x14fc11c88529233 0x10fc204878b0656 0xf4c4f7839b0506)) (q (w 0x1c042ec8ae3048e 0x1bc433983db07c6 0x272429c1130da6 0xfbc1f3870f01b2) (w 0xe6c39b80a3087e 0x91c1e9853113de 0xf6c2ec870115c6 0x1cd4429862107c6))) (q (q (w 0x147c48c85b104ee 0x4e42ff45558aaa 0x216642c844090a7 0x155628f85550d79) (w 0x1c3c09180bd08e1 0x11c639086f10ce6 0x246609180a710b1 0x1cd4087864308e2)) (q (w 0x155401980f30a3e 0x216406f864288e3 0x11c435e4a579232 0x107438744718a3e) (w 0x3cc086864314ae 0x155428f84710b62 0x16c220ec51f0d7a 0x1b12238c10d021e))))) (q (q (q (q (w 0x32c4ca451f885e 0x52a52bc12b0aab 0x105408d4a598196 0x2ab652b89a2882b) (w 0x2756201836913a9 0x1e6421c8a450f9d 0x2ade31d85330c82 0x2ab62988aad0eba)) (q (w 0x2b5e0a9815509e9 0x13c41fa83b51181 0x27ec19384a10a72 0x1c3438186d91692) (w 0x1c1c3868709089a 0x147c460c42f086a 0x14c408982a90a3f 0x1f0c30f4aed8a66))) (q (q (w 0x246421c80f90bd6 0x47428e873b15e6 0x187c3e1861a8bd7 0x10e407c85db0c32) (w 0x2bb455685331232 0xf4c1bf85c88e77 0xb344764af387aa 0x17a2476c22d0622)) (q (w 0x2cea43fc43910fe 0x34c49885f515e6 0x2c2e22687cf014e 0x1c543728505109d) (w 0x10d421c84d31616 0x175c09c85fc9617 0x2c2c4de8740965b 0x10e443f88ed165a)))) (q (q (q (w 0x2ab420e81130a3a 0x17a24dec73b15da 0x1b2c36886cd0f86 0x2ab6121800c8f87) (w 0x17d4111821f031e 0x1f3455645f581a6 0x1094201836f0f36 0x2c20e84390bea)) (q (w 0x26f40ee8a3f15da 0xdbe29885330e76 0x21fa2faca010e95 0x1cee08982a91182) (w 0x1cea43fc3ef1555 0x26f22fac1130bea 0x14cc28f48c18a66 0x1b324dec2a90226))) (q (q (w 0x28fe36586d11316 0x28fc1a3822509c9 0x22740be842706e6 0x243c3f182cd01b2) (w 0x1d2c06c889d031e 0x44c4608533137a 0xdbe298836f083a 0x28dc0db48c1966e)) (q (w 0x243e1b7800b1182 0x87a4dec9d50849 0x14841a3822513b2 0xb8c56549d588d6) (w 0x5f44ea86b49557 0x1f0c4de888906e6 0x2c21c8a37084e 0x243c089836f166e)))))) (q (q (q (q (q (w 0x1a2451b89bc8f87 0xdbc3e1890f966e 0xf4c35647c38016 0xf9c21f86650736) (w 0x29945a680d3084a 0x2756297836f0d6e 0x92457347c38f86 0x1cec06c87ce955b)) (q (w 0x1ad435b844d0c9e 0x1cee1b787c30d76 0x28dc2138b65142d 0x1e9c3a54acb8d5e) (w 0x1cea576c42f0d5e 0x10bc565473b93aa 0x1cee39d852f06de 0x250412184c909c1))) (q (q (w 0x29ac4c582eb0d6e 0x16d41b986b50d76 0x2584523817d031e 0x36450b84270136) (w 0xdbc08988c10e96 0x2bb420e873b0f86 0xdbe1b781130f86 0x1386124818f0439)) (q (w 0x1ad239dc09b1029 0x19b40db47c3889a 0x20564a686c28cdb 0x10e44b589a50849) (w 0x43c085851d085e 0x17ac55b48c181e6 0x43c08588c1080a 0x17ae1b785f50016)))) (q (q (q (w 0x10bc50b8a370d5d 0x1abc51b866c8beb 0x17ae2f5842f0bea 0x10bc362878b0c29) (w 0x256442485e88beb 0x17d421280d30bfa 0x114085821f044a 0x10e42f5836f0226)) (q (w 0x147c39e84248bd7 0xdbc08982a90bd6 0x2ada28fc439085e 0x10142f0810f1232) (w 0x10bc21c851f0132 0x147e29a836f01e6 0x2c48745e18a66 0x1d2a28fc5e10a3e))) (q (q (w 0x1abc39e8a170132 0x44c28f842f0872 0x147e29885e106de 0x28dc42c45e1966e) (w 0x147c2f0836f01e6 0x18f44c0863286df 0x178622689fc8a3f 0xfaa2f5c75d14ad)) (q (w 0x10c442943eb87e6 0x26f21f9caf10e1e 0x2bca177c70105de 0x17641f982ef0d12) (w 0x190c391841d11da 0xdbc36985eb0b62 0xba41b7868f0226 0x28543f742ef86de))))) (q (q (q (q (w 0x1e6c1128243068a 0x2ab408986d30e46 0xbbc2d886bd03ba 0x1c3a177c36f083a) (w 0x1af450087a51326 0x21da1f9c36f05de 0x9ac2b7800106f2 0x13bc59284f50512)) (q (w 0xaa42998731089a 0x1af41f786f10ce6 0x17ac321872b0e1e 0xdbc39b82ef00fa) (w 0x19b63ad898a8beb 0x2274398868f82fa 0x17d435e80d90a66 0xdbc39582ef0e6e))) (q (q (w 0x16fc43c841e8beb 0x1c8e1f783750856 0x14cc19181d112cd 0xd1c19282250d7a) (w 0xb2c166818f0686 0x364212809b0e76 0x17d438087230e1e 0x1c84339841d0e6e)) (q (w 0x1b4c2f586430e56 0xfcc177807d0226 0xba61b782e906de 0x1eea177c1bd04c5) (w 0x6f441c43f38332 0x144a2fac2210446 0x32c189451384e6 0x55c0ad8afd0596)))) (q (q (q (w 0x1892189c16d02d2 0x18122e4c5c908be 0x2d7a302c6dd08be 0x14cc35746dd84aa) (w 0x117c23084dc8e47 0x1cf640b8b068e77 0x2a9a3a5c2250439 0x61c3af47a58fb2)) (q (w 0xffa3ecc6a30e4e 0x246c09543ff81ae 0x55c0b4849c8fdf 0x212619587d69073) (w 0x220a345c7d90d15 0x212438547d98712 0x26d2429c6150e12 0x29842448473036a))) (q (q (w 0x21e611d85c490ef 0x220e086810f0b39 0x1a4a460c1dd11ad 0x199431e47bd8f7a) (w 0x4bc2e248ed8c66 0x21e60978878921f 0x111e1b38369088d 0x85a43dc87b0685)) (q (w 0x4f42e1496b830e 0x229624a88a49327 0x269616c8183056d 0x18fa3f6c4630fd9) (w 0x1a400a497592ea 0x28061d087f493ab 0xd1a50bca3b0c65 0xcac3104a378232)))))))) (q (q (q (q (q (q (q (w 0x295e07c86829477 0x17fc31086430d4e 0x184c4308632954f 0x2ade58c853890c3) (w 0x170a565c07712d5 0x1a4a576c5d1030e 0x2bc649a86cb12d6 0x2502068c0d110e1)) (q (w 0x165a12dc25504b6 0xf9c21f4af3886a 0x1cb2585c425160f 0x64c23a4b2d87b6) (w 0xe340ce847688eb 0xf341d08b2c871b 0x42c084865a965b 0x2cde0ee81589667))) (q (q (w 0x29ce0c38a730c75 0x2ce639381870d45 0x1c9c3518acb0c7d 0x104e20987ec9597) (w 0x18f259dc13b0bcd 0x25a43804b438742 0x257c06c815892d3 0xbf44584b498596)) (q (w 0x298c3d286289697 0x28ce0158a328f4b 0x298e18182fd1285 0x2d4637a83ef10c1) (w 0x17325aaca710245 0x5f455147e58fca 0x2d6e14f830896af 0x8945b0c59b0a39)))) (q (q (q (w 0x14a25b2c34514fa 0x28e25b5c2ed1336 0x291a51cc19f0716 0x3643ce4b6d84e2) (w 0x3e409c861e8f3b 0x232e07088ca96f3 0x266e176899b13b9 0x23ca5bdc1ab0421)) (q (w 0x1fc01d801f0356 0x49c09282150426 0x8043fb48f38516 0x13243b24201904e) (w 0x21be0d9886e96fb 0xd12542cb7b1509 0xb22479c34711e6 0x109c29583951042))) (q (q (w 0x30c2ca439585f2 0xf3c37f48218192 0x217e42f811296f7 0x1d825c1c32b14f9) (w 0x2e161a383430352 0x1d4a5c3c1330bd1 0x66c23b4b898332 0x2e36495812a9717)) (q (w 0x37408688190591 0x2e3e1f784409033 0x1cc25c8c3ef0889 0x1c4f54b93889a) (w 0x26fe4df89eb801a 0xc1e18382ff14b9 0x1a4a5cac48906bd 0x1ef2059c5e90166))))) (q (q (q (q (w 0xd7436d41198232 0x260e4c184008f7b 0x12241afc35f1035 0x3c00980149037) (w 0x2e660328124972f 0x2e6e35a8aeb0d21 0x1b0a5cec3ef083d 0x7545704b1b9636)) (q (w 0x2e7e03b812495c3 0x107a5d0c3ef0cc9 0x2e8e22281210796 0x2c7a462c29b1189) (w 0xcc42ad4b1f85fa 0x2d6c2954ba5865e 0x3e40914b5b8a4a 0x4fc30a87a5174f))) (q (q (w 0x2ad25d4c635027a 0x1a041178b831056 0x2ad454f86c4956b 0x2ea44804ab58d32) (w 0xb545544ba9956a 0x1a643c583470c2a 0x2ea4362822f1553 0x26c13f4bab8d02)) (q (w 0x2eac3f288f2975b 0x18d45d486c5045e 0x1b6432e8703156a 0x2042a54ab58d02) (w 0x2eae143854a9753 0xb3439189d10e11 0xdcc4c549d18ede 0x2ec60ce8222975f)))) (q (q (q (w 0xadc09c812f0f49 0xe8c11d86150b9a 0x1a6436289d1068e 0x1e941f18a968477) (w 0x8ec34c82b7153e 0xd3c12589008f4b 0x1e941668709151a 0x1abc299823b156a)) (q (w 0x1c24436870e8477 0x1abc29887230e1a 0x74411f821c8f4b 0x140c34282fd0ab6) (w 0x12f43d28a2510ca 0x8ec0be86af156a 0x25223d2c7230e12 0x1e943bc823b02fa))) (q (q (w 0x1de63578ab5040e 0x17c416a8b851159 0x214c1f185cd0272 0x1a6436c865d0e06) (w 0x1de4362823b09a6 0x14cc384423b893e 0x8ee357823b0ef3 0x2a4c3d2c1930441)) (q (w 0x6c442848538ab6 0x1b14112882a90a3 0x214a456c2fd09ca 0x17c2429ca931126) (w 0x149c42982ff115a 0x214a456c70f0912 0x18941e94853853e 0x22b44298ae49203)))))) (q (q (q (q (q (w 0x1c2c38786990d5e 0x1f1c36248538476 0x1a6410f8225049a 0xd1a456c23b0e16) (w 0x89412686c50ede 0x274628d823b0e16 0x16d61ea85b50441 0x1dbe28d876f0a45)) (q (w 0xc643bf82cd0a45 0x274427284790ede 0x1abc42989fb115a 0xd3a429c23b0e16) (w 0x13940e181bb1292 0x146c0ef81d112ce 0x93410f41bb849a 0x1c2c35781bb115b))) (q (q (w 0x11e43b741bb8476 0x252611d870b09ca 0x1b144a482250f8d 0x6ee42986990376) (w 0x13c42d382ab1545 0xd1c1a282d30ec2 0x19743818709089a 0x252611285330e0e)) (q (w 0x113423c89cb08d1 0x77c38489d189ca 0x1b144a48a25843e 0x1c2c357870d0d32) (w 0x6ec42987070476 0x298c5d2834e9293 0x93438281d1136a 0x1c3c4a48705915a)))) (q (q (q (w 0x8ec38586af0376 0x1c2c38286ae8377 0x239425547058476 0x289435748ad889a) (w 0x2526383823b0e16 0x14dc254803f0955 0x11341a3834505a6 0x252411285330e12)) (q (w 0x142c38787050d8a 0x214c38381bb0a0a 0x1c3435786990e06 0x1c8c229403f840e) (w 0x97459a82128377 0x2a243874705844a 0xd3c16682fd10a7 0x1eca4a4c55b174a))) (q (q (w 0x70c387834f13f6 0x1ece23c8949092a 0x1d3a3b7c9fb0edd 0xb5403485f111e6) (w 0x1e2c1a385cd0c2a 0x17c627282251552 0x1d3e25d84db0f65 0x9a438783f50f71)) (q (w 0x61438387af14c2 0xa0c10a8aeb02fe 0x1c142e6855b00d2 0x894129825d04b2) (w 0x1c2c34c86d90e06 0x1a040dd870d0476 0x1e144294185807e 0xb341d084a9089a))))) (q (q (q (q (w 0x11e425d874f1152 0x1c2c0c284e509c6 0x1c8c384870d0476 0x1c3a0c2c6af0dea) (w 0x11e43b78b270f0a 0x1a04386823b0d32 0x61436285f1007e 0x1c0c37a87230e12)) (q (w 0x1c2c34c86d90cba 0x240401f86810476 0x1de424f823b0e16 0x11e43b741858d5e) (w 0x1c2c0c284890e1e 0x11e454441bb8476 0xd3c16684890e1e 0x1c2c0c2848d174a))) (q (q (w 0x49a12cc6af0476 0x1ed431a87e515f2 0x9744fd870f0a46 0x1a640dd8259044a) (w 0x1c3c23c803f0d02 0x8ec38581850912 0x1c3459387088377 0x11e40dd87070a66)) (q (w 0x1a0434c86af030a 0xe84256403f807e 0x49c05d8a2a830b 0x14c401f41bb824a) (w 0xbec3bf403f8d5e 0xcdc19a89428477 0x156e3c68a4c84b3 0x1a842f8c3ef13f1)))) (q (q (q (w 0x17c432046818d2e 0x1b2a2f8c6330c7a 0x10ac2c346999022 0x1c8e28285388e0b) (w 0x285458e829b058d 0xd323a7c18f0e36 0x1b3c1928343059a 0x1c2a1a6c74f0662)) (q (w 0x1cd42fd84330f9e 0x2c7416382ed05d6 0x1d3e399871b142a 0x99415d888f13ed) (w 0x11343a781d10646 0x14c429987330e5a 0xd340cd8727031e 0xdcc41f870a8577))) (q (q (w 0x1cb44c58b8f0882 0x3cc393817d0a66 0x14c40cd87330576 0xd1a1a6c2c90577) (w 0x1c6c2fa474f844a 0xaec1a6826f0beb 0xbac17a8b1c869b 0xaec1a682ca85eb)) (q (w 0xd360ee82228577 0x2d243b7c4330e15 0x1bac39a834d0446 0x17ec15d82bd057e) (w 0xbdc58e42f585ea 0x17d217ac2f505da 0xbd40ba82bb057e 0x17d6091863e85eb))))))) (q (q (q (q (q (q (w 0xb0419180f31106 0xaec4aa80a70446 0xb140cd836e8ef3 0xbd44aa8779062e) (w 0x1dbc2fd478d8e6a 0x23bc06780e10edf 0x1bac0ee8735058a 0x33e3c682bb05ea)) (q (w 0x167406287e30edd 0x77439a80cf0332 0x33e3c682bb05ea 0x1dbe1ba844d0fa1) (w 0xb1450a89a90a55 0x1c6c4aa802703a2 0x1e3606782f50576 0x1c9c281844d1419))) (q (q (w 0x23bc162819b0a52 0xbd415d86eb0f1a 0x1cb42988733019e 0x364070859c8dd7) (w 0x1e34375870a8f1b 0x14a215dc5330576 0xd3415d46eb8546 0x1ece3cd82ba8f1b)) (q (w 0x1ecc0fe86eb1639 0x1e340c780cf05ea 0x33e15d81dd0ef2 0xaee35e82d70d51) (w 0x23ea17ac98d0da1 0x8bc108477981be 0x1ece12488e88f1b 0x26ba3dac18f1409)))) (q (q (q (w 0x27cc00187fd0eba 0x35c5c647cf85da 0xf5425c892703ca 0x23e4468815907a6) (w 0x2e340f247d193b2 0xf542a184b91386 0x12e64ec87d107a6 0x88c3e8c9c307a9)) (q (w 0x5d424487cf0972 0x2fc459870c8973 0x1f8e09e861e8f9f 0x77c10f81b50ea5) (w 0x214e03b83cc907f 0x2c524a4c2d5056d 0x2556295849906d2 0x8744e1c24301d1))) (q (q (w 0x28f2270c26f09c2 0x14a413b815b06ca 0xc741114365857a 0x18ec3b7863c93e7) (w 0x24c43b7c6410c6a 0x1be443f86f493f3 0x289637f89fb8df6 0x16da3b7c76f0c65)) (q (w 0xf545124a4d8862 0x14cc229847713f2 0x86c18a834e944b 0x25d426c421b927e) (w 0xdd45ce43158c7e 0x10e1de8042927f 0x9944f98a250a39 0xa407082c1014e))))) (q (q (q (q (w 0x9e41b280db057a 0x142c1fa818086cb 0x1e6427884f508d2 0x190431b862f0a66) (w 0x79c0eb84e10a3a 0x11e424a863b01d2 0x9bc132852b15ca 0x1e8c1b280330582)) (q (w 0x1382317c279057a 0x24b430d44e183ba 0x18624f9c0f90c3e 0x27ce09189f301f2) (w 0x29c13285290a06 0x9e457285330c5e 0x105451e462f857a 0x2896294841595b6))) (q (q (w 0x231c3178a3d80a6 0x14ac24a80e9063e 0xaf43d1826f04f2 0x1e2a317c2c106ca) (w 0x29643174a61845a 0xd9416084e1161e 0x138615e8ae50f46 0x14e19b80530829)) (q (w 0x32c4018aef16bd 0x138413780e90006 0x1254074852900a6 0xaf43d1826f0a56) (w 0x10561b2862f021e 0x216c19d88650a0d 0x37c20a80cb057a 0x1b14424861489c3)))) (q (q (q (w 0x13ca317c7850e12 0x14cc270478587de 0x200e4f9863289c3 0x26661b281dd1331) (w 0x147252cc4110805 0x49431f4a899332 0x8160eb8204951b 0x104421181270edd)) (q (w 0x1341b8892f0a52 0x29c0858a2500aa 0x2a2427087a3001e 0xc24b84910722) (w 0xaf413c852b06ca 0x200c21189f8809b 0x1342948503143a 0x99424884970722))) (q (q (w 0x13841b28003014e 0x9bc15e852b1512 0xf6c581404d84f2 0x1541ed8a8c80ab) (w 0x140c50b8ab700ee 0x42c51e40558a52 0x9bc02680e900aa 0x1e8c270841506ca)) (q (w 0x1362998a89057a 0x1563678b010689 0x14a2208c9330df9 0xc5c026449794b2) (w 0x18fc53e862c809b 0x1dbe31686010656 0x24143b683ad08a5 0x86c0ed851c875b)))))) (q (q (q (q (q (w 0xd9400787a309c2 0x9dc13782bd0582 0x18ec3cc84f083b7 0x1e664f9821b8c82) (w 0x271a401c1270629 0x4e43cc490581a6 0x241407185290a06 0x17523ccc003014e)) (q (w 0x200c18a80651442 0x6fc0e287990e72 0x29c13b826512aa 0xaf4295847906ca) (w 0x9e427081db0a3a 0x1e6620a89990a66 0x107c03283ef0bad 0x1ce440187e5062a))) (q (q (w 0x153c0af82e6862b 0x11641b087050aee 0x107c26c83df010e 0x2c04038828b06a2) (w 0x200c0918345068e 0x14c3b7862f05ea 0x8142948407044a 0xe6c1d584cd06e2)) (q (w 0x3b418a804f0096 0xc7418f88c706e6 0xeb423b80e901c6 0x1e642328491091e) (w 0x146c154853308a6 0xc16080a704ee 0x10541b28033001e 0x14ac23c87a3009a)))) (q (q (q (w 0x147413782bd04f2 0x13627081db1332 0x223a027c4950a55 0xbdc45282c91496) (w 0x134137827901d2 0x38e47c86d680a7 0x1fd20afc7570be9 0x1d2c28e41db8736)) (q (w 0x744531834e840b 0x87a173c21f140a 0x4c441842f58632 0xc5606b803e8263) (w 0xd4647c868913c1 0x217c3f388b7135d 0xd8608980270336 0xb1c50d818f1429))) (q (q (w 0x13ec44743658592 0xb24163852911ea 0x250a1d6c11305e6 0x19ec0fc841595ce) (w 0x44c179834f0f46 0x14a41518b748923 0xbcc2cd834f0922 0x14541b044918226)) (q (w 0x1e8c0cd852916ea 0x2682266c11305e6 0x44c17984cd16d6 0x14a428889ec899b) (w 0xeb43568491099a 0x269c08982f30f46 0x12461798112875b 0x1dfc151c2a31059))))) (q (q (q (q (w 0x250a266c1130922 0x1dfc4e984cd03f2 0x1052248c24d0922 0x274c248817102de) (w 0xeb61d689a7049a 0xd84248c8650df5 0x140c50c8a9b0a2a 0xb140c785290332)) (q (w 0x14cc50d836500a6 0xbcc3d189a7019e 0xb221b0c3ad0226 0xbcc4c48365809a) (w 0x1dfc40984b6899b 0x293c50c832f138a 0x13345038053146a 0xd841d682f30f46))) (q (q (w 0x48c31643618226 0x21fc368415f82be 0xeb636686cb0d8a 0x1b34365892d0da1) (w 0x133609f85d6896f 0xbdc1b2c3650589 0x118414a44e1832a 0x13ee11786b8852b)) (q (w 0x1fca288c10f12f9 0x74c46a457785d6 0x17d61ae88c883a7 0x27aa317c35d1011) (w 0x115c428417b82f6 0x1dbe12487a48e97 0x1f9a1f5c35507d5 0x146c1b7479988c6)))) (q (q (q (w 0x24e0498b2286df 0xe523d1c0d916d1 0x1dc28e439581a6 0x1f96064812a8f4b) (w 0x18a23f3c1330b89 0x89c3a547c98f92 0x200e11282208fe7 0x202631087f90e61)) (q (w 0xd92409cabb0c85 0x276c23b482d82fa 0x217e1ed86b890a3 0xf6c06748c786c2) (w 0xd864638361134e 0x242c12687b50efd 0xbcc1b283610a36 0x44a3dac9a70226))) (q (q (w 0x2972463c36116ba 0x231c10f87a10546 0x9343bf851b1216 0xd843da805b0cee) (w 0xba02dc11305e6 0x2092017c0f1027e 0x23a2089c1a1036a 0x24c20d0c8df037e)) (q (w 0x10242cb42a3815e 0xd863e4864285e7 0x1cd215dc2bb0d21 0x19de35186cf05ae) (w 0x1bf23d0c13b0bf5 0x2723dac63f00ee 0xcac30547c9818e 0x231e12489c2904b)))))))))) (q (q (q (q (q (w 0x178c464c2e1068d 0x10ec2c1858702ce 0x13641ed8b188bc7 0x24161d9858e91d3) (w 0x11aa2aec55d0b41 0x4e4012490b86e6 0x2fc31d493380f6 0xf6c36149558d3e)) (q (w 0x26d24c4c6cf12fb 0x1f4c1a249998492 0xa3c0f985489343 0xd141a181af0a7e) (w 0x17741728642835f 0x270e06f8a44934f 0x3be1f780ef083d 0x1b3435087c70e61))) (q (q (w 0x1cb443f8726938b 0x119a4e3c70b0e66 0x16c30640238046 0x176c16d82e50c12) (w 0x27b6273849293d7 0x12a24f9c1d111a9 0x11a21d9c3b3076a 0x10920d5c1b30356)) (q (w 0x1f0c35b49f987f2 0x25c64b886a08f87 0x281e36984390bd1 0x121a50cc7fd0255) (w 0x25341e64a218b4e 0x159e2b381ce929b 0x253636683a11299 0x27f401d83770af9)))) (q (q (q (w 0xf341d983f507da 0xe84332844d1302 0x289623d8b268afb 0x2a020e2c1c50731) (w 0xe6c4c6439985f2 0xf5c02d86d1147b 0x3e437485e8948b 0xfbc20f84450162)) (q (w 0x1b1436883d30736 0x1b14522837300b6 0x10c42f446e980b6 0x1ba43168133148b) (w 0x16c3f4805b0d8a 0x1cfe23c873e8dd3 0x4aa527c05b0d51 0x14cc5274a8181b6))) (q (q (w 0x2a360798b8e9513 0x1943168a939502 0x16c29886d10d8a 0x14c454986d0952f) (w 0x2dc0904a9380b6 0x18b459288af010a 0x13bc1448a971526 0x1b2c22683ad07de)) (q (w 0x14c436884531176 0x194435f82a90a3a 0x293c2e3876b002e 0x2a2436686c50dd2) (w 0x1d6420f412180b6 0xe6c1d288af0102 0x114c45d86cb155e 0x194435f82a90da2))))) (q (q (q (w 0x16c36680170d8a 0x88c0e385310512 0x22ec1d646bf8332 0x16c35f853108a6) (w 0x22ec44d86ca875b 0x16c36686d108a6 0x14c436883ef075a 0x2a24090805b0d8a)) (q (w 0x48602d876b149e 0x175c1d6c06511e5 0xeb235fc6ed0c82 0xcac30c43ad845a) (w 0x1cbc424861e8dd3 0x226e28284f09093 0x126245dc5311471 0x14cc1d74a399242))) (q (q (w 0xd9c1c183cf149f 0x132c1d743838006 0x132e00183d309c6 0x132a547ca8f0a39) (w 0xbb429980070e9e 0x1409083830936 0x70c166845f0006 0x22ec0e18a391176)) (w 0x707 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(17,257522661701004388670296932428),(18,109412682498185),(23,495234353174107023802549567622),(31,14362787926),(33,111611974221965),(38,1121499123834839191),(39,136905372401833),(41,9187505472239016763564),(42,1080969474155085872),(45,1581239),(46,7600878300365559554063),(73,14429872275),(80,64383048328715367900954771),(89,7084369463005371957271),(103,1080966727188471920),(104,127008022667399),(113,1597518),(114,963870386419859607),(116,1026919683100868776),(119,517961790601502745),(128,163418362162067680691423887366),(136,68915413320611903885770907),(137,8892371075109162901638),(139,247607957346965717325430628378),(140,1116998272919207993),(144,7896138809285666750528),(152,869296993335468167),(166,80273610948643),(171,873790146729820294),(172,873792345753075846),(173,873796743799586950),(174,124804368777350),(175,72542633438201585554636822),(176,13282196227155414196269),(179,14905419600110310195234),(180,873791246241448070),(181,873793445264703622),(182,873797843311214726),(189,1026919682832433320),(192,2089335797133173826439968242941962),(194,59380809195562),(198,10847144912192706764806),(203,1040455771018895529),(208,1040455770481967273),(209,1035923583082487942),(210,1035927981128999046),(213,56631425966121),(214,108807751488354105841958982),(215,1747451635363708962),(219,599232499111764944048062873734),(221,123615100273530236058181646),(224,136902553567369),(226,128102769434758),(230,1342097980676988938),(231,1342130966025822218),(233,132502896615563),(237,111608014397538),(241,1053937981860438154),(242,1053944578930204810),(248,299615645683329272013247643682),(251,1026919682966642856),(252,12685009069),(256,136905372786861),(258,93469628833838),(269,73148646198826344638726174),(285,8892199941622327533721),(286,2271877479334687806636249575604240),(291,100617059377297),(300,68915745429563624255717533),(301,1085469776858718353),(303,7084382987553988771984),(304,1080963428250927248),(309,1378131176279400466),(310,1378164161628233746),(318,837769598330101906),(319,1089971177462849682),(320,1089973376486105234),(326,8120705077),(327,532533),(330,130304208887976),(337,355814610286403609),(349,1116998273187889209),(371,75264044855605821913292968),(372,1117019163707261062),(375,8855301948225745158288),(376,8929061902373466005673),(377,4206308056053085470738),(378,103916399624367),(387,9187505471138766872729),(390,1116998273120780440),(391,1116994424628682904),(392,35737886384145),(393,614076899472173896322188918918),(394,819742553490481238),(412,66498041350774506225090708),(413,131955757875312),(420,86867257745438),(422,102816082608267),(424,8670902060383414247575),(427,29922832695026112912244742),(430,1761475),(431,8560329705974331457736),(432,9150449851754554531870),(434,1121499123901980838),(439,126456119214201),(445,1468220762757849094),(446,1468229558850871302),(449,70427825131363636734255239),(450,127008023060630),(454,1040455773166362759),(455,8523413693231168536710),(456,1035941177416278150),(457,1035945575462789254),(458,9187559539076192723097),(459,896308694488260742),(460,1121496923670519943),(462,30226244899195717102485510),(465,4362534941),(467,12175328513094859710474),(468,15772278989),(470,30225580753343275612758033),(471,128656552321162),(473,7181451341),(475,117269494144196338226946082),(479,130307833176236),(500,30226355597675107625025542),(501,284756435391235138334423597062),(505,8633913996643820191879),(507,1522279351986053138),(511,133605092483219),(512,133055269994707),(513,133055135768722),(514,133055269986450),(518,14942159955973921529862),(520,8855365002462174257199),(521,9187559539076595622088),(522,8412539555311223431340),(526,1117024664419754118),(534,14942407690241069121602),(541,36271464324609369694552088),(547,1810633),(548,1810588),(549,16712106153),(551,67128468243458542767206983551720685602),(552,15705358563),(553,16242262243),(561,2040037),(568,9150427321111833264248),(570,1121523314097250473),(575,544992186337779753),(577,1621357445551800360),(578,9187564032778806100141),(579,1621361844068098088),(581,1085494518957547718),(584,1053955570287910990),(585,136905439977673),(587,1121529362283692178),(588,1080992019110232232),(589,1117020816129196200),(590,9150666051479267508390),(592,63779392806994),(603,73148646198845036336513074),(604,75264524651106718908276895),(611,13429734148749316948012),(613,8892384599652074627207),(614,1089977222964330512),(615,131957302050988),(616,1085497268139204777),(624,1121499123834757255),(636,1026919682631073959),(637,1080966169512779823),(638,1117010367413059752),(639,106115355582480),(643,128657222991978),(646,13724918087124272185396),(648,842260551895662620),(649,8966135550450710536373),(651,136355885498580),(652,134706416484532),(654,1425454),(655,1053955573105803290),(672,14351864145614343323654),(673,13892771975),(674,14499438098204019736582),(675,14647012050793696149510),(676,14315123789751604543522),(677,282280554021248159845097685010),(678,14942159955973048975366),(679,15089733908562725388294),(680,15089887040847405711394),(682,1117010367614279831),(683,14499591230488700059682),(684,75264561576132708304060583),(685,73148646090758643333464090),(686,2957639),(687,1080977170065604742),(688,3186983),(689,3186987),(691,1819512526527094794),(692,3350827),(693,14430101639),(694,3186995),(697,3350835),(698,118479157797546218477649944),(699,100617461899411),(700,3350845),(701,80273610948709),(702,284758551601791837139265404942),(703,1787984033285242946),(704,3285329),(705,1824012830304206914),(706,711649014735487006),(707,1837523629186318402),(708,1035908187906162790),(711,32040223946947669793529866),(714,1089951383434608754),(715,34458075595187426402336786),(717,127005875372207),(718,1080944184179867760),(719,122406174417886809864421391),(725,702641815480746012),(726,36272091640008665385680948),(728,1116972981198831736),(729,1053922586415644778),(730,1117020814585495727),(732,113260167823388),(735,3210102807430582288415),(736,30226318708691662163992582),(740,9150670556728431042760),(752,517972787932553258),(753,163354313495944835841295119923712524386338),(757,136351724069018),(760,73148646090739951635513370),(762,118210788909194),(770,9150670556728431050952),(771,1012658830855501810954313785354),(786,132506856521931),(787,168229104672791),(791,1035946125889749192),(796,9150454359204419666040),(802,4243201540348925132806),(803,47832447049742),(805,819735405792378934),(807,102264380407942),(809,864778550032515136),(811,932341339932147846),(813,927821796849270862),(815,1747451636638908482),(816,1582191371073917348503010435743750),(818,7181320271),(820,2454431560583041301546289728946210),(822,932308351965782054),(824,11326598117525976858630),(826,47832447049757),(827,9150666030035837517881),(829,136905506611381),(830,8121114684),(831,1695819),(832,70729761325732534994518042),(833,30238650351641),(834,75264635151416730911121516),(835,4427732047428152033346),(836,15772278923),(837,594280738807008908822534692914),(839,932336939805007975),(842,96768768712843),(844,69520318722563165909467200),(846,819754099772031030),(863,4908734356661654236933259088224290),(878,1085462627684016264),(879,123615875086320927760302090),(884,1035913683047817277),(885,136901882740917),(898,1837523629387644994),(905,136355549724784),(913,8121114732),(924,1080969473349263407),(925,1974501),(926,8929264587446643253417),(927,128106460143714),(928,136354878128230),(929,14362820760),(930,136355549216880),(931,131956831551590),(932,131951999713310),(933,33853797224860848480419874),(934,72539681625894415052931112),(935,11878801464),(936,74962330121229603585056975),(937,129205167055014),(938,463901001410535466),(939,62126769504303),(940,13893189703),(941,1695815),(942,118209782210714),(943,544971292731129894),(944,15089887047995372142626),(945,30238650343438),(946,1121528814205984944),(947,1044962122311065775),(948,963850593868234838),(949,864771402066083904),(950,127008023109834),(951,132506654728361),(952,1040432131183337622),(953,136353804632118),(954,102815008735371),(955,614054529363309102598229131288),(956,7933032293035911864459),(957,14430003350),(958,8634112159971199967296),(959,1085473625686343855),(960,14430101705),(961,4243215053349246623782),(962,63779392643122),(963,8929093430319905046642),(964,127005875364010),(965,4362469405),(966,508942495175229478),(967,864793938631483456),(968,1053928081825734717),(969,15503745190),(970,544997684231585830),(971,8633787858466026315806),(972,9187568551774012473544),(973,102816149790859),(974,118211795673235),(975,117658214400028),(976,1080970023978008600),(977,1035946124077547667),(978,95662813470735),(979,133605092679827),(980,130307833036972),(981,136905439903956),(982,69822624248208381566926986),(983,2170465435547780508135207559380998),(984,1116979576859156510),(985,1085494515534741673),(986,8855364983772758269967),(987,9150639008432972570679),(988,66528171671602),(989,1053944579131490442),(990,1597526),(991,106114751733806),(992,35063018111323560497971234),(993,1053968769125081187),(994,463924642386993199),(995,66524816007216),(996,64987511238522682488291475),(997,1116999922856960055),(998,11745444009),(999,73148535414754917602287639),(1000,128106997661863),(1001,1080959577744744497),(1002,1116998273120706712),(1003,7584178236),(1004,118211392823431),(1005,91819892490375),(1006,8486326530506415587462),(1007,8855301946026721869968),(1008,13893156939),(1009,1089977222427459612),(1010,87421510426759),(1011,102265252945936),(1012,16309026880),(1013,16711614569),(1014,1121530463741853896),(1015,7896026206101379940491),(1016,1094477526070509718),(1017,277330306866118619196358516770),(1018,62129588420682),(1019,136905372786864),(1020,58829173940253),(1021,1040449725517127830),(1022,13892804747),(1023,262466865186225991416331452422),(1024,1085494518957400233),(1025,11745411121),(1026,100616656593031),(1027,14430126215),(1028,9150638988642702975007),(1029,14430126151),(1030,8486331036855090659496),(1031,47832447049754),(1032,544997684231815238),(1033,9150296692528819617822),(1034,8486466157489234174016),(1035,1040455771153162409),(1036,64986662715332832934453383),(1037,75264524642109967228846280),(1038,1040455772629491847),(1039,136905574195431),(1040,8928940288138948984946),(1041,391843957598208031),(1042,102265050898493),(1043,136905372827879),(1044,43432789884945),(1045,35737819283481),(1046,1121499123901980711),(1047,118211795427475),(1048,102265051635847),(1049,11878801468),(1050,1121528813869080636),(1051,968361341193633816),(1052,614090803558139176332473483398),(1053,64986920911189875035816070),(1054,136905573720217),(1055,129205167055017),(1056,132506721919145),(1057,132506856317129),(1058,9187564044322335940742),(1059,1035945575932559499),(1060,8929278059757785980993),(1061,133606837706953),(1062,33853944816845430664478764),(1063,4280149086539709317186),(1064,1089998116705624230),(1065,355825057190502431),(1066,98414076256354),(1067,252563344687434976083396608006),(1068,14429634586),(1069,16711614581),(1070,16711065657),(1071,16107651151),(1072,927828395126571086),(1073,118211594150041),(1074,7785554027),(1075,133055337103558),(1076,132506990485703),(1077,13318999609771288756258),(1078,66528171925611),(1079,36271648864092855810228258),(1080,127008022642823),(1081,1089975025887764626),(1082,828762947421692051),(1083,9187564043226314096814),(1084,6862904954079951724593),(1085,8120705084),(1086,1837523628649365529),(1087,517972787932618802),(1088,1094477526137757831),(1089,8855279415932480438384),(1090,7158178974346951868550),(1091,8560329705972183711912),(1092,8929061901822569136274),(1093,8929264565456209174663),(1094,12415672368),(1095,75264561576132708304052391),(1096,132506654875817),(1097,102816149790893),(1098,136904768495769),(1099,1841997539315113994),(1100,30225064158939170161885194),(1101,66528171802674),(1102,842273746773524627),(1103,128100017422374),(1104,122105197422654854925770786),(1105,10402127894),(1106,136905372393641),(1107,1103514961828012178),(1108,869297544769175725),(1109,13892149319),(1110,8892123340291521175594),(1111,163424407602926079720237907974),(1112,136903493353653),(1113,15503909071),(1114,63228495716405),(1115,133055337062601),(1116,9187564043226314367183),(1117,1040445325926916231),(1118,1040449725315375251),(1119,136904701190297),(1120,8486344547104015343750),(1121,136904768495785),(1122,136904768463029),(1123,8892357563211104788655),(1124,35737349464089),(1125,118211393020039),(1126,262473513392650549699564290058),(1127,12684107824),(1128,1049465169229701254),(1129,132502896590993),(1130,132502896615594),(1131,1035927981598785670),(1132,8671005642625087791238),(1133,109413152407687),(1134,132502896558225),(1135,1044962122311000233),(1136,132506923172011),(1137,1085496714625147046),(1138,16174678125),(1139,6899902026121131114550),(1140,8855491110950671286320),(1141,2080612366),(1142,1053955573106229278),(1143,873796744135131270),(1144,1053944579131490459),(1145,247607957531392624566368198670),(1146,1040432681274695830),(1147,873794544776331398),(1148,1695939),(1149,968387731553378443),(1150,8523413684433464967302),(1151,15906496717),(1152,132506856521935),(1153,824246153117777944),(1154,3911160149773885464586),(1155,75264635363109004216041653),(1156,69823804979453883109982342),(1157,109408387129382),(1158,13893214347),(1159,102265252978704),(1160,1121530460318908568),(1161,66528171851832),(1162,133057014022161),(1163,824246153117778006),(1164,14428659738),(1165,963870386017198219),(1166,824246153319104598),(1167,107214665932886),(1168,13893181575),(1169,1121528813870399654),(1170,128657693171850),(1171,1049465171377447046),(1172,63779258589244),(1173,102816082608283),(1174,522480785875066930),(1175,927828394320977935),(1176,43433863667734),(1177,7342596867240332763276),(1178,7600923336362504347663),(1179,19948973322278186973741062),(1180,8929021365024385925136),(1181,1089970077414260850),(1182,968376736504078470),(1183,517970587835555862),(1184,102266662387880),(1185,8412526042313250930856),(1186,56826413423925238221193362),(1187,58035339234529919429312576),(1188,292764214899187734),(1189,102815008759955),(1190,70730646913605591789731854),(1191,127008760971335),(1192,837765749569536138),(1193,16107814929),(1194,8486322015906839584791),(1195,73146875099735434166681735),(1196,136349912072220),(1197,118208708395143),(1198,7932924197847889428614),(1199,968374537145409671),(1200,8929174493463661822102),(1201,842273747109200022),(1202,118208171556999),(1203,74962293200719305290121384),(1204,1117025762320228430),(1205,463901001343385614),(1206,842268799374024842),(1207,56826413423925238221193367),(1208,8634112154473641828406),(1209,6936818044362321772691),(1210,1080992564033462302),(1211,127005405601927),(1212,96768768532615),(1213,9187564032778806075537),(1214,113262583488576),(1215,12064621012759039246370),(1216,7181295642),(1217,8929260076152112398536),(1218,1121523315976298665),(1219,74960300438885760319930406),(1220,131955221332032),(1221,517972787932479526),(1222,7718232138),(1223,118208708296839),(1224,132503836164269),(1225,869294794177167376),(1226,16644751512),(1227,117661569843278),(1228,136905372328105),(1229,9187564043223428407462),(1230,128653061865559),(1231,133051108442199),(1232,1080959577744744508),(1233,117658348363806),(1234,544992183451983894),(1235,9150296712868308394014),(1236,15637799081),(1237,64986920929204273545298054),(1238,1121523862846480534),(1239,1049465171377512582),(1240,128656753655946),(1241,128656753631370),(1242,136905372336297),(1243,8855473062466562695215),(1244,8892199938323725557814),(1245,131955221250102),(1246,73148498557346151113310342),(1247,72846451628423431014703272),(1248,517972787999858726),(1249,968374535332282392),(1250,9150639008438073245744),(1251,73148867577809216658604082),(1252,30225396227355194209665034),(1253,11812593703),(1254,16174678121),(1255,599232499111769452597506064552),(1256,8892123373277406912615),(1257,16175112368),(1258,44131105699797614385815567),(1259,8634112172072002207878),(1260,13892935819),(1261,16242204843),(1262,1121530463808970936),(1263,58639691477383589835980938),(1264,7158160955549053804682),(1265,828762948898177171),(1266,7158160953350030549130),(1267,1035914235689615384),(1268,9150639029324163661929),(1269,702645112874147868),(1270,136905372541043),(1271,1116991675178483832),(1272,12684566643),(1273,132503701938349),(1274,100615985512595),(1275,74962330121231253120090162),(1276,133605092925590),(1277,70730646913613290787160114),(1278,58830449401898),(1279,1058442681200779430),(1280,62129588420687),(1281,8597034021494373867689),(1282,68915893012529460567990440),(1283,136352327991360),(1284,16242204859),(1285,968375087236792473),(1286,63779392733271),(1287,9150675030637351862389),(1288,124806650757288),(1289,74962256293718160435437736),(1290,8412557571359201657000),(1291,131955221053470),(1292,113810125013131),(1293,869297544769167533),(1294,134706416476340),(1295,1090003059340124272),(1296,1837534626181881896),(1297,1116992770998689846),(1298,36574249303445074409349167),(1299,4464630041924447559750),(1300,544999334170386488),(1301,123615100178952994481725446),(1302,1012654900665982928595003260938),(1303,6899906541816393212058),(1304,128108608479399),(1305,109413756493959),(1306,68915671629080378624761991),(1307,1116992773347090480),(1309,1116978477548445757),(1310,13624041559),(1311,73148646198845033249505318),(1312,968376736504135827),(1313,6936818046012461760659),(1314,105563317526592),(1315,968375087236792467),(1316,1040432681274720431),(1317,69823878640316744065187990),(1318,83572548100112),(1319,112163810664586),(1320,1040437628540108969),(1321,136904701386921),(1322,1103514964042760327),(1323,30238650376217),(1324,134706416476306),(1325,1053941280395296874),(1326,1026919682631098536),(1327,8486430115490425069607),(1328,35737282256913),(1329,75264044855604722401665196),(1330,12483494009),(1331,133051108499570),(1332,69521167556555820678430767),(1333,16644522136),(1334,14429773959),(1335,8633913992795529773191),(1336,102265050619931),(1337,69519064483545852848431127),(1338,1035926881885814886),(1339,9150620988537844391975),(1340,391843957598109727),(1341,136123914136696357036982884273683326713862),(1342,62126769537071),(1343,7932973744041330139274),(1344,100615985512583),(1345,6863017558368784269427),(1346,16949685328359529442341665865445228578),(1347,9150666051479267565734),(1348,15772082240),(1349,34458075595187426402336795),(1350,10402816087),(1351,100617126207534),(1352,10133692430),(1354,15053083660431359901748),(1356,96768768688167),(1357,136905506693301),(1358,117570471175457090184601610),(1360,279804675123336585552798818338),(1361,108807751488354105707266086),(1362,132506721984657),(1363,9150404802564007854200),(1365,66524815892497),(1366,132503433502889),(1368,123314861323729655803740198),(1369,19940691821695221934719340174572306466),(1372,113806702108714),(1374,34456821063449881121734662),(1375,544971292731105297),(1376,3911160149773885464603),(1377,136353267449943),(1378,75264229273503114548084790),(1379,11812519982),(1380,3288653839),(1381,594280738806936846278479700010),(1382,35737819226129),(1383,927827290380312637),(1384,7600923345164905742358),(1385,35738154819601),(1386,16107815056),(1387,7718191139),(1388,136355548684305),(1390,43432789852177),(1391,136905372278929),(1392,129204361732241),(1393,102816082665617),(1394,136905372786872),(1396,2028448957263792682316023868907526),(1397,463901001410535438),(1398,8486322008206566809616),(1399,8892357563211104788625),(1400,569514684835354546158457708586),(1401,36574212351398585620332562),(1402,630810),(1403,34760565381070958293868591),(1405,9150404794861318774800),(1406,7158165463545855164550),(1407,7600923328665922953231),(1408,1080949679992610877),(1409,1080949679992332315),(1410,123617129618057371784257570),(1411,1728586),(1412,6752183906659150979086),(1413,14429634634),(1414,66524816048183),(1416,1080949676838420527),(1417,544997681681326127),(1419,136905506594969),(1420,1080992567254687822),(1421,9150512907648506642489),(1422,1080962878159519856),(1423,1121529913448865973),(1424,1121528813870047385),(1426,58829375266827),(1427,4243233079294842822703),(1428,517967838250942491),(1429,1089977222964330526),(1430,1080992558731542542),(1431,9150666050926826913848),(1432,927843788423290895),(1433,7600900817820719300686),(1435,7158178969948368552070),(1436,8855473083357954695207),(1437,106115355615256),(1438,136349643571216),(1439,136353267515536),(1440,837748698682482703),(1441,1053929179525505054),(1442,136355549659288),(1443,1080992567254433852),(1444,532372856547274895651708911754),(1445,136903493427381),(1446,16644751546),(1447,16174784688),(1448,7896134291942814933070),(1449,1117005970238840984),(1450,102265050619926),(1451,108809485518330779562426408),(1452,136905372475561),(1453,9187523489386238115992),(1455,792728651904934024),(1456,127005875372078),(1457,7342596867239997218956),(1458,1040432126820360252),(1459,133054732566642),(1461,136901480063142),(1462,968375087236817043),(1463,13892903047),(1464,1035941725427007655),(1465,106115355516952),(1467,544997684500291632),(1468,8928913262140654346267),(1469,1089982173786554446),(1470,9187564045425672847533),(1471,16107651216),(1472,544998784414605372),(1473,62126769430557),(1475,864778549360853016),(1476,1058448729051619463),(1477,1040455772025577647),(1478,842269348727087254),(1479,7718232090),(1480,63227757674522),(1481,9150638968851158327395),(1482,136905372786883),(1483,107212048482320),(1484,25840603840529),(1485,8486340043495864393742),(1486,63227757641750),(1487,43433863667738),(1488,63229099958351),(1489,3210102807427696246806),(1491,2080612374),(1492,282280554021248159845097685015),(1493,282280554353289553171869614098),(1494,1089987120515678387),(1495,896279554946818086),(1496,127005338452103)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577435,get4 s2577435 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577435 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x265251ccb6f06c9 0x1c441d64805900a 0x1b862e886e10cc6 0x115438e8a0d0e05) (w 0x201424d470388b6 0xc45d8a391366 0x298430a43838706 0x14cc1c146158b9a)) (q (w 0x16c39c83468707 0xb3400180050242 0x8840e882ee900b 0x201428e81990446) (w 0x2ddc39742ef80b6 0x1dda402c7290e6e 0xa2c282832901de 0x3be15483450f0a))) (q (q (w 0x1c1c3878a270e11 0x9941a3880501de 0xdcc01481a70586 0x7441ea822504c6) (w 0x2e24067822106ca 0x48402d81990446 0x22ec2988003000a 0x41c30a40ef85de)) (q (w 0x19741d686351502 0x1409085cd0db2 0x3bc381851d0006 0x21fc2e942c38a62) (w 0x21fc31e45cd8ba2 0x199c47946158c76 0x173443f80650dca 0x2e422e6c6150dc2)))) (q (q (q (w 0x173454080f30cfe 0x4843e9851d0586 0x3bc3818003000a 0x187a161c5311176) (w 0x1afc54081071706 0x14744e382c30cde 0xc00281210fa6 0x14c445d80ef0e06)) (q (w 0xb1c01382c481df 0x3be17780ef04ca 0xb0e2ea80650c7d 0x293a077c53301dd) (w 0xc1e984dd0776 0x2852077c0ef0706 0x117c16482cb0386 0xe0e3e9834685df))) (q (q (w 0xd1c1668a3307a9 0xc0028121044a 0x185602183d28b9b 0x185402c85331361) (w 0xc09c85cd00f6 0x2654016c0ef005a 0x14cc57784ca80b3 0x28d4137888f0b9b)) (q (w 0x3bc4408365101a 0x271a137c05909c2 0x9e413287570a66 0x1409085cd0a3a) (w 0x1c16680ef0006 0x164270826f05da 0x138c26484ca84f3 0x36c16544c984aa))))) (q (q (q (q (w 0x214055817d02be 0x15b42d3826b1546 0xa1c22683b70aa2 0xd0c15489c70e5a) (w 0x1ccc39387030456 0xd1c117866b0e16 0x8bc2fd853300b6 0x9e42648531068e)) (q (w 0xb34176800703ce 0xc002812104de 0xb428e84e10a36 0x2822016c0ef00b2) (w 0x22ec01640ab8a62 0xb42318058805b 0xd94112888c805b 0x16401681990442))) (q (q (w 0xb600180050242 0xb44a88463000d 0x522003c1990006 0x1c0de824713be) (w 0xc002800900b6 0xb22003c1990442 0x1c0cc82ed0a86 0x67c5b881990732)) (q (w 0xb43a18399032a 0x1660028956800f 0xfca003c8cb000d 0xc46040ef8006) (w 0x744121821c8243 0x276402541498332 0x12e3fe83ab00a2 0x2a1a028c1710fbd)))) (q (q (q (w 0x70c24e415f833a 0xb8c3e0419588e6 0xa1c227419f85be 0x148c514848103e2) (w 0xcb20f8c4c50a0a 0x15e40f8819f0516 0x131426185870b06 0x180c30b867d0e46)) (q (w 0x10d428288650c1e 0x284449141f18c42 0x15ac484421d89f2 0x1254420852a84df) (w 0xa44b1888884f3 0x276c428838f000a 0xa45c6888a85bf 0xcb60cd8b8b071e))) (q (q (w 0xe3a1ccc5330d75 0x88c01481dd1076 0x130444c43f388ee 0x12061b786bc889f) (w 0x4aa262c34b1409 0x199a098c0dd0262 0x13260a8815513fa 0x274c262823b1285)) (q (w 0x87c18c877e8477 0x27cc272823b0386 0x132e2da8b3e8387 0x298a0e1c1c309ca) (w 0x131410f877f03a2 0x70e4e981c3136a 0x2a9c21c89130bf9 0x274c02d8a630a62)))))) (q (q (q (q (q (w 0x4fc09b813d08f2 0x224c27282cd0386 0x1dfc4d484c48387 0x70e4e984e50386) (w 0x138a2bccb4f0efd 0x274c531821f03f6 0x55425545798af2 0x14cc39745b582a2)) (q (w 0x1a345cc84cc8b9b 0x180e07c861e899b 0x133659584cd0276 0x17f402d87630d49) (w 0xf8c09b85d68c1f 0x133430786410c2b 0x1854399460f8e66 0x4f45d3861e8c2b))) (q (q (w 0x190403280af0bae 0x1a94346860f0c2a 0x183e26685fd00b6 0x16c3528a570fc5) (w 0x18562fe81370c82 0x11e410884a30045 0x61c27184dd044a 0x22e434387290976)) (q (w 0x14cc38684530e5e 0x1cdc1f0899f086e 0x1a9438e86ed14ce 0x175c1e185fd00b6) (w 0x1a34266860f0c2a 0x190409b8b6689bb 0x1a3426e86ff0546 0x13342fe805b0d4a)))) (q (q (q (w 0xc9c54a44cd8d76 0x138c25d87610a72 0xd0c21b82250456 0x1c743378a671056) (w 0x1a3416a87570e66 0x13762fe84cd0da2 0x7ac35d882d0f19 0xb3416e83df0bc6)) (q (w 0x1bb4337875714fa 0x1334368868d0e3a 0x178e21c8737086e 0x24c14c83650501) (w 0x2b9440685290346 0x187c02b807a8503 0x1b441a383a3044a 0xb34176893b099a))) (q (q (w 0x1ccc13c80310502 0x1cdc45b88cb0bc6 0x17f44cf84390e1a 0x21f202bc4dd0d4a) (w 0xd1c1a1822b0ec2 0x1c74376866f059a 0x178e26686d10d1a 0x7ac35d882d0421)) (q (w 0xf6443e460f8d1a 0x89c30783448c2b 0x183e26686d10d1a 0x154416e87610685) (w 0x1bb438e86150cde 0x1cdc1ec85e30c1e 0x1a9402b86ff14ce 0x133436885fd09ba))))) (q (q (q (q (w 0x137611588c880af 0x1b442fe868d00ae 0xf8443e4057899a 0x1a9439b860f0aa2) (w 0x20ac16682e505ba 0x1c74376866f0622 0x133436885d7045a 0xb9602b85fd0d1a)) (q (w 0xb9417083110bad 0x1b4434685fd00ae 0xb8609c8057899a 0x3f409180830889) (w 0xe6c5bc844285cb 0x180a222c05707a6 0x1bfc03b812505c2 0xeb2170c68d088a))) (q (q (w 0x1a3438e86ed0cde 0xb842eb84cd0da2 0x1116096861e85c3 0xb84320813300ad) (w 0x1b4419584448bc7 0xb843208057099a 0x178c56985d680af 0x15c26686d10d1a)) (q (w 0x45e08b834280af 0x374170c99f0e19 0x35c17044459042 0xb8641084450b2a) (w 0x24ec25c846f0935 0xf540e988430c4a 0x21220e9c05707a6 0xf8c2eb8939025e)))) (q (q (q (w 0x1f3429981d30e66 0x15c0ee821f069a 0xf6c39941d385c2 0x12e60e986ff088b) (w 0x77425c88d316cd 0x74e0e9805705c2 0x2c02b88fb01d5 0xc8a075c1d30006)) (q (w 0x16c16086d1119e 0x87c112822301d6 0x1904451805703ba 0x1112075c0a703a6) (w 0x1bfc56e85d711a6 0x74c32080a701d6 0x1b42075c05703ba 0xc8c1928787068a))) (q (q (w 0x8940da802711de 0x48c079821f0446 0x9e05380570dde 0x13920dac24d0385) (w 0x1842eb41c38432 0x165c4cf83e90272 0xe6c25f843f0812 0x1c7433783d31572)) (q (w 0x187c09380350e5e 0xbca170c12301f2 0x1cc1ec866507d2 0x1c7433782e10dfe) (w 0x48c09380350e5e 0x165403e8027038e 0x74c32080a701d6 0xf6c1278732804f))))))) (q (q (q (q (q (q (w 0x15c2a186ff16ce 0x14cc02b802712f2 0x9b40368670804f 0x1f3c15986ff050e) (w 0x49405d80b51592 0x3ae376866f0246 0x74e37680ff1579 0xb1a136c4c50d75)) (q (w 0x145420b42e185f2 0xfc405b8ba285e7 0x24e4126891487d3 0x1dc21f8c0570da2) (w 0x1d8458644458526 0xb24015836e8973 0x2952266c42711ea 0x1c140e2870d0712))) (q (q (w 0xb4c2fe876101e2 0xa9416386a51056 0x14a429583e10532 0x9242eb8b671276) (w 0x1bb4337824f0486 0xb341a280570e3a 0x71635d8027068e 0xf7c34384bd0b99)) (q (w 0x1aec38e86ed0e66 0x140c25d85388b2b 0xb340e2852909c6 0x71628d8595068e) (w 0x1f1c38684cd0d49 0x15c0e28737085e 0x1aec0138347059a 0xdcc1e28b7a804f)))) (q (q (q (w 0x1d6c23541c58736 0x2384256872e899b 0x12ec0e2821f038e 0x9c112805709c6) (w 0x16544e5846a8b2b 0x1fdc272872908f2 0x165602b8027044a 0x160a2cbc19b1139)) (q (w 0x8cc1f08167086a 0xdba119c28d1556 0x1ca22e6c1990336 0x2ec23581d301d6) (w 0x4bc11e86410362 0xd0c15b861f03de 0x1a9416b875f0746 0x81c110817d0b9a))) (q (q (w 0xa3402b84d3044a 0x165439b82330bae 0x19bc376871d004e 0x49401b893681d7) (w 0x2d429b81d3095a 0x148c3af82b70176 0x4bc0d881a90c82 0xd0c30f81ef047a)) (q (w 0xe6416b872f0746 0x81c38e86ed0cde 0x74e2eb828d00ae 0x74c35285cd0441) (w 0x1cdc11980eb038a 0x1bb433784d30b2a 0x9c11280570e3a 0x12b41cc872e81d7))))) (q (q (q (q (w 0xf4c10f839b038e 0x1ccc1ed84d50dfe 0x15c013822501d6 0x298c136877e804f) (w 0x2664271821f03f6 0x71602b871f01d7 0x6e409e804300f5 0xb9c35d404382de)) (q (w 0x1bfc1e982210086 0x175c0e2873307b6 0x1b441f880570e3e 0x3ac3994043804e) (w 0x15c38f804307c6 0x10e01386d107e2 0x9c368813f14cd 0x2d9c021c0430e6e))) (q (q (w 0x13943e8822081d7 0x175c1f1873302df 0xfc402d80eb0086 0x9e02b80270da2) (w 0x16c33c819b16d5 0x1d7456e862c8087 0x171c1e986c3071e 0x10c24e8057849e)) (q (w 0x1140248889014e 0x1eec0fb80030016 0x66c364873d0442 0x16c33c8a8908a6) (w 0x10cc2f44043863a 0xbb417586c50da6 0x1b040ee89471692 0x3143ea40eb80b6)))) (q (q (q (w 0x31602d81e502d6 0x314110804900ad 0x3ac05386c1032a 0x1dc45248029102e) (w 0x2a242298b8b0086 0x12602d86790336 0x1b2417681f70441 0x10c52488170336)) (q (w 0x16c33c8a8908a6 0x314022804880af 0xa440b80eb00ae 0x1b0402187711492) (w 0x2a242298b8b0336 0x19e43c4805b0cf2 0x9cc463404380b6 0x10a024ca490b36))) (q (q (w 0x9a021c05b0fd2 0x14c401340578a5e 0x3ae12684e4818b 0x5620cac44d1401) (w 0x27020dcc1050206 0x124c1b841c588f2 0xf5a0e9ca9b1696 0x22f41c385b1008e)) (q (w 0x88c0ee85b083df 0xdcc4c3423d9482 0x1cc2136c0990852 0x11c29983d7175e) (w 0x8f40be826d0b62 0x7bc3958531004e 0x235c1ea89b30726 0x24400580050a66)))))) (q (q (q (q (q (w 0x203c35341ef88ca 0x1cac45e87710e1e 0x25c086864303de 0x16c2048c0f30122) (w 0x9a0f7cbb10ffa 0x14c40be8373130e 0x1cac023822307ae 0x16c45b78222808f)) (q (w 0x11e0f78047047b 0x18e43698833043d 0x1f84257426d864a 0x11341b981ab1392) (w 0xcc29987311316 0xb341458a430b62 0x6643958347068a 0x88c3c4822502fa))) (q (q (w 0x1b4c1038721043e 0x9b4298802700b6 0x88c0be82b884e7 0xc8c13282730d4e) (w 0x2dbc46b426d84da 0x9b4048827303de 0x290c46b41ef8446 0xe4a136c465000a)) (q (w 0xf544d989ef16da 0x119413681f911ae 0x14cc00580050f9a 0x1c3c05f81ee84db) (w 0x1f341ea838704e7 0x1cac18b8a490d4e 0x1fec139431784da 0xc8c35388ef0136)))) (q (q (q (w 0x9b439583171486 0x2c00287cd0de6 0x8fc10f40058122 0x9dc13a89ef0616) (w 0xa6c0fc89ee8137 0x1f34002809b0646 0x29c0f740058122 0x1f3400286430256)) (q (w 0x11e02380058122 0x24600182e90241 0x29c05f87750c85 0x1c3c0cd86a703de) (w 0x2443e683d5070e 0x1411e8223008e 0x7342bf8564800b 0x110a023c3a1095e))) (q (q (w 0x19941f680470076 0x12bc25484bf0982 0x14cc398844d0742 0x1bc43958531004e) (w 0x1438082070e42 0x1b345c086ce8123 0x7365d0872c8137 0x14e20f7c9e90e59)) (q (w 0x3f41f4423d8986 0x9ce34c86ce84db 0x196a185c24313fd 0x1a452f431793aa) (w 0x1dc36b439395da 0xf7c57443998c62 0x17bc0578123086e 0x1bdc32c86fd0c26))))) (q (q (q (q (w 0x285c03b80710daa 0x4dc02e813d027e 0x14aa1f4c05b04ba 0xe4c37c83f1913e) (w 0x10c41f08ae50b82 0x18c2f786f7086e 0x4d417e805b0b96 0xfc42e84063925e)) (q (w 0x1a41e48ae50726 0x98417e805b00c6 0x9a031c3e9040e 0x139c28b43e98a02) (w 0x124e27385188853 0x9a229c4e708a5 0x139c13f44d589ee 0x100e273840284ff))) (q (q (w 0x9a1fcc3f9004d 0x139c20043fd87fa 0x101627384048803 0x9a27bc4e70a69) (w 0x9ec01345018a1e 0x143e27387aa84f7 0x219a28bc7f1004d 0x139c445451989ce)) (q (w 0x14c633d80268a5f 0x9a29ac4e7116d 0x139c0db45959096 0x166e2738888836f) (w 0x15622e5c4e70f31 0x139c50f455989ce 0x178e2738a0e8baf 0x273a2fec4e70ea1)))) (q (q (q (w 0x139c4fb460389ce 0xbc627382f08c1f 0x258230bc4e7147d 0x139c4de461f89ce) (w 0x1906273873c8c73 0x21ca289c513004d 0xffc013465d89ce 0x19be273896887ff)) (q (w 0x9a338c4e71305 0x139c45346799536 0x1a362738a1c8cf7 0x17c234ccb1f004d) (w 0x139c24b45f189ce 0x12de27384b6892f 0x296210dc4e70435 0x139c2ad46a589ce))) (q (q (w 0x1aee3d380268ab7 0x16235fc4e70e05 0x139c196405989ce 0xa062738280865b) (w 0x2eb2360c9f9004d 0x139c16f46d189ce 0x126024802685bf 0x171a013cb17004d)) (q (w 0x256c5c644e795f6 0x280c27246d581ba 0x1b6612689d3140a 0x9344e9889314c5) (w 0x1b643bf80eb0996 0x3ae1268137026a 0x23e409581211355 0x4dc56a44cb8daa)))))))) (q (q (q (q (q (q (q (w 0x132a075c0eb0db3 0x3ae02d80eb1166 0x14cc2d980f31301 0x1b5408786570cb6) (w 0x3ae07584cb821a 0x23da370c2d50685 0x4aa1aec6d506ba 0x132c1ae86d581ae)) (q (w 0x1bb616b891286bb 0x13e2377c95d0c95 0xb3419181f90dd6 0x281c15c82b704ca) (w 0x33405383450d92 0x132c07587cd0eea 0x88c0be879b044a 0x1a4a364c35d03ba))) (q (q (w 0x1d7407586c9068a 0xd743cd82250996 0x1de41ee86968d93 0xcac304812f0b86) (w 0x1b243ba80eb0d26 0xae41ae84cb0eba 0x1b24192832304ca 0x1dd4053822302fa)) (q (w 0x3ae265835d03ba 0x4aa1aec00311b1 0x66c16f4105820a 0x12ae22684aa85bf) (w 0x612265c6f90df6 0x12cc26581c70976 0x18ba364c4bb038e 0xdb41b386f18ce2)))) (q (q (q (w 0x1bfe25981fb0f52 0x1cc428183070a51 0x1c24283842f0a72 0x12ec0fd84610dfe) (w 0x1cc2364c4b30d92 0x114c43b86ff8e46 0x29c498863c8e07 0x114c1c782cb127a)) (q (w 0x1dc10b470d8df6 0x228238ec93d0c7a 0x206c3988211085a 0x1c340be871d0e12) (w 0x200436682950506 0xec428e870300b6 0x133c18e81dd06ce 0x12ec00184f70f52))) (q (q (w 0x1b2422981fb038e 0x1bec33386e50e2a 0x2d2416f442d8966 0x28c08d42df8336) (w 0x1b3416b85228dcb 0x11e43988505036a 0x133c22984731246 0x79418e82df0d42)) (q (w 0x1b9c21681fb03c6 0x1bfa381c4b30d92 0x133c38182190fee 0x7ec25d842d03c6) (w 0x1fda216c4b30d92 0x11ca37fc9230432 0x61435641c38386 0x10b40e384bb0e07))))) (q (q (q (q (w 0x2944998b3e8e1b 0x28ec29f471d8236 0x52a38fcad10e46 0x29c38f886316c6) (w 0x52e38e8403084a 0x94201c07b167d 0xa540a5834f05f6 0x11cc1c7848d09b6)) (q (w 0x12ec43b811311fa 0x2c00186c908a6 0x77418c8041008a 0x133c3d4836d077e) (w 0x960fd84b30e1a 0x29c065881b0e3d 0x11841758a4b1416 0xd9c0ee831d0976))) (q (q (w 0x200414a805b0f52 0x133c3648453004a 0x44e0fd84b30e1a 0x16c4ca893d0289) (w 0x206c1768280828b 0x44c0a2414b9002 0x9440082950296 0x7ec26787a906ce)) (q (w 0x1b24001870d03ba 0x100a089c4b308a6 0x14740be8211044a 0x29414e8031058a) (w 0xa540a581130236 0x133c1b380251002 0xc740ee83bf0f52 0x114020870d0632)))) (q (q (q (w 0x114c0fd81c70006 0x502012c6c90966 0xa9c045807b0256 0x25dc18e830d0062) (w 0x10619083190dca 0x1c8c33788090f61 0x12ec020894b0a72 0x1bfc1b6842906ce)) (q (w 0x564372831d05be 0xa541b184db12ee 0x114c0f181c3091a 0x1ea41e084cf0d92) (w 0x7941908319077e 0x1060fd84b3004a 0xb3448981850e01 0x71c25d8041069e))) (q (q (w 0x136c23c86ff085a 0x1b2422981e30386 0x940f28319099e 0x1ada012c1fb0966) (w 0x12cc0e384bb0e06 0x1ea2012c025018a 0x940fd84b311fe 0x1adc4c586b4804b)) (q (w 0x11623d89c08083 0x109203dc86f09b1 0x2c9c34840a58c3e 0x1a4a089c6b70d6a) (w 0x50636586cd164e 0x5163518b830c11 0x2baa0a5c8690915 0x8ac55941c380ca)))))) (q (q (q (q (q (w 0x796112876483c7 0x7ee3618aff1299 0xa061ed8437109d 0xb161b5845f06bd) (w 0x192a16fc40f0801 0x114a175c16d0f96 0x117416243638ea6 0xdae3fb8ad486cf)) (q (w 0x8721dfc0a71611 0x90c572881f053e 0xe8432d429f8492 0x3cc0868b910b66) (w 0x100e1b98b9c8783 0x28f41e9440f87aa 0x27942cb8b36885b 0x66c0168789069a))) (q (q (w 0x10b401f445d91f2 0x4d448d445d88ba 0x298a230c77508bf 0xfcc5c6448b88c6) (w 0x14cc2298009033a 0xf061e0812a87e7 0xf04094897301cd 0xd9c1c784f90432)) (q (w 0x91402d803f08c2 0x14cc1f98453026a 0x1b62073c45d0696 0x8ec4ca412988ba) (w 0x8840c981290fee 0xa4c1a740e781ce 0x4644a582ea8253 0x91633e86d28477)))) (q (q (q (w 0xc9417a8225068a 0x26e04d86d285d7 0x8843b78225068a 0x5ea17ac83f0326) (w 0x117417a8a11058a 0x67411d8342858b 0xd1411282210f36 0x192a122c2c5048a)) (q (w 0x1a9a162c17d056e 0xd7c23c8523056e 0xa9c281842906d2 0x252c13a808b061a) (w 0xf0411d80a7058a 0x5f42998453007e 0x4cc561423b833a 0x8ec3ba891b058b))) (q (q (w 0x10bc2d8423b807e 0xfc4ca894b0192 0x2b3a17ac22303ba 0x156c4e28b910742) (w 0xbd409580f3020e 0x8841128533007e 0x26a446f423b8476 0x114c122823b09fa)) (q (w 0x39c22e82eb0a66 0x265c332899c81cf 0x2b5211dc03f07de 0xbae11d82458266) (w 0x8ec17582ff15c9 0xbae4f6881a8477 0xb3429485030a79 0x5ea186c34305eb))))) (q (q (q (q (w 0xd9c22989850476 0x39e073853308ba 0x39c0cd83630659 0x12aa073c51d08ba) (w 0x7b40e7423b897a 0xd2e0708058865b 0x178a1b1c2f90a55 0x1cec38d886508c6)) (q (w 0x1acc06285330e2e 0x5ce0bc817702e6 0x70a0bbc22515d5 0x101406241798462) (w 0x1ae43ab86a88387 0xd9e3208a128463 0x29c0e1841f0d5d 0x108404a837307ce))) (q (q (w 0x2094354409587aa 0x18b41b087568387 0x10c448143618c7e 0xfce46b851c8783) (w 0x117635183e30b85 0x16242d981871315 0x11441f444618c96 0xe4c10943e980ae)) (q (w 0x5cc1b843938422 0x460b9801086e3 0x3a2006c1730019 0x5cc50a40e982e6) (w 0x12360b98a3488c7 0x442259c1731409 0x5cc52e411182e6 0x136e0b989be899f)))) (q (q (q (w 0x5ea183c173060d 0x5cc12c417b82e6 0x7de0b981f684b3 0xb9a029c17300a5) (w 0x5cc20a42e782e6 0x13e60b984f8882b 0x131210ec1730439 0x5cc0e944c582e6)) (q (w 0x1260b9804883a7 0x6920b9c173053d 0xa7e02d89b50fee 0xb9a27ec5030d09) (w 0x140c3a4844b0496 0x14cc0da89750a72 0x12341b242e78c56 0xd1a225c17505da))) (q (q (w 0xd4c21f448d855e 0x2df4245435386aa 0x23321aac24d15ca 0x200c1a3459783d6) (w 0x112c27084ce8bc7 0x1b407f81248897 0xd4c0548a2c80db 0x49c07e860689c3)) (q (w 0x185403684e10246 0x18b432886c70bd2 0x1df4257460786a6 0x156c362461f893e) (w 0x190628a83708ab7 0x1ace113822b0aa1 0x196c2c288f70f49 0x1c0e09f85fa8d93))))))) (q (q (q (q (q (q (w 0x2932050c3fb0141 0x2a82386c33b07c6 0x40c095471786a6 0x154238ec0d50e37) (w 0xd0c26e8227050e 0xb544158615056a 0x19dc1a144dd86a6 0x2c6c3ab471f94fa)) (q (w 0x1a6c47947298dfa 0x1dc10a814f091a 0x1ca2397c3531262 0x1cde19f873387b6) (w 0xd4c03a806f0a81 0x41c4c087908e77 0xc94191853301e6 0x2e7c01d8a9c8e7b))) (q (q (w 0x1cf431f475186a6 0x85c0e386b90ea2 0x20414383b70e76 0xadc15987c704ca) (w 0x1a8c59c87350cee 0x1ca439b87190cd6 0x2c0239bc33f0e3e 0x1c7c33b8383025e)) (q (w 0x49239dc207067e 0x2a742cf82170076 0xedc450873b06c2 0x1a2c15b8081050e) (w 0x81c59c871f0f8e 0x1cd4351866b0e32 0x1a2e1a9833f0cee 0x191c39dc8b3007d)))) (q (q (q (w 0x15223a8c6a30e7b 0xadc1598a9d050e 0x8ac3a8820d00d6 0x1c6438f87c7044e) (w 0x19dc39a86a30cd6 0xcfe1a9868b067e 0xd407e801d10ad 0xfbc0938123083e)) (q (w 0x6ac15a468b86a6 0x7b449b88990176 0x13ac21e84af0952 0xd4c07e80ff089a) (w 0x3ae075851c89d7 0x2a0a3a8c3dd1499 0x4fc56a476593c6 0x1dde12586ce8ee3))) (q (q (w 0x1cb23bcc5a70905 0x252c35c4787889a 0x1e9644186b88f33 0xcec35c810d0da9) (w 0xd4c3d747998f32 0x151e1a985468f4f 0x1532000c3530001 0xd4c2a7454d86a6)) (q (w 0x1b7e1a986de8a9f 0x160a2bfc3530afd 0xd4c32f458386a6 0x161e1a985868cbf) (w 0x15122a0c3530a81 0xd4c343454586a6 0x16b61a985ac8d0f 0x24da206c3530819))))) (q (q (q (q (w 0xd4c0c047a986a6 0x19a61a986688303 0x21323d5c3531455 0xd4c53d47af86a6) (w 0x167e1a9859e8f83 0x213a3e5c3531539 0xd4c55e47cd86a6 0x4061a981008f9f)) (q (w 0x21f23e8c35311e5 0xd4c0dd47d386a6 0x10ee1a9843a8377 0x1982382c3530e09) (w 0xd4c1d6466186a6 0x15f61a9857c875b 0x18520cfc353033d 0xd4c457461586a6))) (q (q (w 0x45e1a981168fab 0x11a119c3530465 0xd4c140404786a6 0x147459c82b68503) (w 0x16c4dc43538d46 0x1f8602d89928fbf 0x153a189c05b0625 0x16428e47e380e2)) (q (w 0x1fa6176852a80b3 0x1c923f8c0bf083d 0x262c2e844ad895a 0x1712401c5d315da) (w 0xae2402c51d1732 0x7b43d4480984d2 0x205e1d089fd0952 0x1fda40dc19b1335)))) (q (q (q (w 0xb8c2a4482182e6 0xa341a283470652 0xb240de817a85c7 0x15042a448258442) (w 0x1dde1278776905b 0x38a41dc1df11f9 0x247c41fc3ef0cca 0xd6e1ad876c9083)) (q (w 0xe643c9817d042d 0x210441f876906b6 0x3140e381d90b66 0xd645c5851d0c9e) (w 0x2e2c4b6815d02b2 0x193c0ac835902ba 0x1dec05382b886b7 0x1994257876909da))) (q (q (w 0x196c1d080c51742 0x11dc2d9817d11f2 0xd640ae81c71076 0xd6c325864f02b2) (w 0x14cc2f085b286b7 0x71c47c865b0c9e 0xd6e1ad858902b2 0x5623b6c0c50c9d)) (q (w 0x10ac1ce40e381c6 0xfbc13685bf02b3 0xd6c3b645bf86ea 0xcac08b834486b7) (w 0x1db60be898a822f 0xd6a1bac3750799 0x1dee5a4895f0026 0x23d241dc0d3134d)))))) (q (q (q (q (q (w 0x1d2c2914445888a 0x161c1d2854e8e97 0x2bd4221801907ea 0x3e447581230882) (w 0x1a6c2a786148033 0xa8c05680a90c92 0x1912054c06d1262 0xf32151c12500e6)) (q (w 0x197a41fc07306ee 0x1b43e58841886a 0x212e2cf81669093 0x162a29dc5030a75) (w 0x7c430e484d8a8a 0x1eee3dd851c83e3 0x88411181bd03ed 0x8942718738837b))) (q (q (w 0x2146469851c909f 0xfe41f4c50107d1 0x219e2a8858690af 0x20da434c24f0a39) (w 0x1f4241bc0a71292 0x6d428e486f845e 0x21ce07c8918836b 0x4d431e813b0c36)) (q (w 0x4ec33a861a90fb 0x16c350887d0e12 0x87a43ec1350c7a 0x15e237fc24d0dfe) (w 0x1bea2bcc731049a 0x15e4396888187b6 0x220e43e85f90872 0x29b446888c30349)))) (q (q (q (w 0xf8c2e9488980b6 0x2224110824b1117 0x15e439688831166 0x17e428384390e62) (w 0xdcc1f8457990fa 0x25415b8423059a 0x2b0421f43f1814e 0x10941f384411107)) (q (w 0x17e438a843707e2 0x1c940c383c310fa 0x1a842bc851d1166 0x141e43e850700b6) (w 0x174a2c7c0ff0b1d 0x2a431e83dd026e 0x1bec43e85f900b6 0x2a62bc851d0a0e))) (q (q (w 0x17e405484390e61 0x3f4091443990fa 0x6c00e898a8a0f 0xec01e84ae8037) (w 0x15e605f82b8807b 0x1472121c2430a39 0x52428e41d183a2 0x11d623a851c8293)) (q (w 0x1c020afc15f0a39 0x49243ec7311742 0x74330488f807a 0x22761e587f49127) (w 0x1472451c8d50a39 0xf8c33048a79332 0x22de05e854e915f 0x1a2c57a8705016e))))) (q (q (q (q (w 0x1a2a45dcb251173 0x22f631d866312aa 0x1c4c460c3db0e01 0x15042d04713885e) (w 0x231e1db82e29187 0x85a464cba10d41 0x1a2a467c151029e 0x2b5c34888d1817e)) (q (w 0x1a02469c03f07de 0x6f447a4681901e 0x236609c805091ab 0xf6c46fc42f0e01) (w 0x87e10f851c91c3 0x235227dc4fb0429 0x110a222c19b088a 0x29c22248d5878e))) (q (q (w 0x34c05248ef8246 0x66c35e8b4d14ca 0x1af44248690814b 0x1d2a424c3d90d62) (w 0x141414683470652 0x193415d86bd161a 0x134c23286a90d22 0x10d42c340a5814a)) (q (w 0x8ac43d87610e97 0x1af443dc3d90fa2 0x1dc46786a90d62 0x15c052c0a50a3a) (w 0x10bc579866491e7 0xf6435886bd0d6e 0x23bc42448f581fa 0x23cc26488f50246)))) (q (q (q (w 0x15c47a48ef814a 0x294477851d173e 0x7d43d740a58d5a 0x1c8c29e83b5086a) (w 0x127c26986bd0a0a 0x18414387ce83eb 0x49c09182b500be 0x22cc05243b58686)) (q (w 0xe9c17240a5969a 0x1ebe42f86ac874f 0x1eba42fc7cb0a91 0x22cc5a640a5814a) (w 0x10bc45986ae91df 0x1116222851c91e7 0x1362052c8ef0149 0x1f4a47fc45708b2))) (q (q (w 0xb761ec82dd0aa2 0x85a1b3c3670a39 0x21ba481c18d0076 0x2e2c28e491580ee) (w 0x10bc4708734923f 0x1d2e1ec874a91c3 0x1d960cd876515f9 0x19aa499c0bb024d)) (q (w 0x132a0a7c14f0f1a 0x2a6428e4937830a 0x24ee4bf837a9273 0x24f628284350f99) (w 0x141421a819f0a45 0x1af435c86b508f6 0x7d4052819f8c9a 0x12fc11983e483eb))))))))) (q (q (q (q (q (q (q (q (w 0x16043a582e30e46 0x8ce2b785730ada 0xca421a83b30cd1 0xb5c586856f8a46) (w 0x13c4044823304d6 0x141427784d3051a 0x1adc35a87c3033e 0x294358864d0d7a)) (q (w 0x14720cfc6a903ea 0x232c1b741f58446 0x8ce0c1875e8447 0xdc2070c0e106dd) (w 0x4e431045738f02 0x19a64f386188b03 0x15a077c0ef0a39 0x62c3e74943833e))) (q (q (w 0x203c53c882301fe 0x29435a86910576 0x88c3564947833e 0x255635e88f5129b) (w 0x1adc4aa89811299 0x67c4a180a50d7a 0x2eac15a4943969a 0x8cc2a4494d934a)) (q (w 0x253405d87cb0f9e 0xca448c80ff01fa 0x1a4415d828d161a 0x1ac432686bd0d6a) (w 0x67e0cf8943014a 0x1abc35e828d128d 0xb8a0cfc943033e 0x1ac2cf85411142)))) (q (q (q (w 0x93c2714233851a 0x67e0cf86a8849f 0xaee1a382cd0a55 0x67c24487f7044a) (w 0x2b940b9825e85c7 0x1ab20b9c2010fee 0x1f4212fc5c507ba 0xf6c3564943919e)) (q (w 0x8e611c8346928f 0x8e2171c2e30f5d 0x1cc499423985a6 0x2536583862e9267) (w 0x24fc09386af078e 0x101c00b839c92ab 0x109c58586710722 0x2f42df439d8c5e))) (q (q (w 0x2554053839d0d5e 0x1ab415189ed01fa 0xe76358864d0d6a 0x67a2dfc2ed16d9) (w 0x96c2714955873a 0x1a1c2e285310976 0x1ac435683dd07b2 0x67c17189550a36)) (q (w 0x91c0bd425b8f5e 0x94271424795c2 0x67c1ce87ae92ab 0x255e02b839d85c6) (w 0xfde20c83f7087d 0x16641fb87050d5d 0x1b449980010a9e 0x1adc1d082e507b2))))) (q (q (q (q (w 0x1ac432686ad0d22 0x96c4ab839d0003 0x207c346842484b7 0xbc617b82f0873b) (w 0xfde2ab87d30ae9 0x250412887f70f5d 0xf742e2867914a6 0x23d409145758d5a)) (q (w 0x16662ba86ad00ae 0x166432688490d59 0x2dca2bac57500b6 0x2b742a785c50c2a) (w 0x1b432686b10a0e 0xbc04784968b33 0xc14529842510e2 0x2bc35785e7070a))) (q (q (w 0x24cc2cc80a7017e 0x2102017c5750d5a 0x1b442485070a82 0x1af435683d91266) (w 0x16c01786b10c9a 0x23e02d8690805f 0x13fc2f3402f805e 0x46a1c2c0af07ba)) (q (w 0x14042944575877a 0x29c409d87428b33 0x23c35780bf0246 0x16b2017c02f1166) (w 0x4ec538408f8522 0x114c37f88768b5b 0x236c46b46ff80b6 0xf7c343484187ae)))) (q (q (q (w 0xf6c1f180789093 0x1e5203cc5470aa6 0x2ec0c58127003a 0x109434687ec8aa7) (w 0x18821b4c3691696 0x7e44f58a6f053e 0xb343bf813d027e 0x93446e817d056e)) (q (w 0x18864e582b8853f 0x12ba438c37b0081 0x13ac21e81630f52 0x21c415884f109ea) (w 0x15142c587af0786 0x1ac405f80bb016a 0xf434886b50c9a 0x22ba0b1c6b70f86))) (q (q (w 0x6c3d783c30a0e 0x1f0c01e8163024e 0x16c35b86b50c9a 0x58e10386b9005e) (w 0x1a4405785ad0bcd 0x154c343443d80b6 0x12f41f1866107be 0xd43d783c30a0e)) (q (w 0x1ac40b1843d024e 0x16c34886b50c9a 0x81c35c86b7005e 0x1ab441484fe82c7) (w 0x203c48c86ae887b 0x58e02d869102c6 0x2ec05a884d06f5 0x99c3d344eb817e)))))) (q (q (q (q (q (w 0xae4038854584d2 0x22542f3458b824e 0x1af411d858b015e 0x44c022847908fa) (w 0x1a440c386b70d62 0x16b601786b500b6 0x5e42e280af16e5 0x16c348802f0d6a)) (q (w 0x198635c81630a3a 0x1ac343c2850f9d 0x49c15c82b700e2 0x16b433087cf8246) (w 0x1ad40b1851d030e 0x1ae4017805b0d22 0xeec3ac846a82c7 0x1394271837108f2))) (q (q (w 0x2d045cd43bb8f02 0xbc02d822504ba 0x1abc36083ba8b5b 0x1aac05380bf0002) (w 0x1ad402d8691030e 0x1f3c0b185ad005e 0x16c34886b5030e 0x272c1dd45ad805e)) (q (w 0x2fc00086af0d82 0x1a4435a86ab014e 0x1474126802f00b6 0xada1ddc1630b5a) (w 0x5f403086618d0e 0xd414f82210b8a 0x48c093862101f2 0x16b428e824d0776)))) (q (q (q (w 0x1860b1805b0d22 0x2a9427580ff1009 0x16c348864d0786 0x1ab4598857c8443) (w 0x1934358811d0442 0x11e410381630d6e 0x1ad434881870082 0xbc030805b0226)) (q (w 0x147412689d08083 0x1adc35a80410443 0x106017806102c6 0x19423c8aa50b89) (w 0x884017805b0226 0x1ad40308041024e 0x1060b1802f0d6e 0x61c03886610571))) (q (q (w 0x15c0204061806a 0x7a42a6856682c7 0x47c4b58aeb0076 0x1e52110c0b50176) (w 0x14d42e5429f89d6 0x3fc14f43bb86d2 0x19341e183bb0d7a 0x1ae401781630d6a)) (q (w 0x1a4405f86af014e 0x159e35c894700b6 0x1af414f805f09fd 0x1ad432683c30776) (w 0x1abc05386b902c6 0x1a4405785e7017e 0xbc02d8567024a 0x2bc2f38567087a))))) (q (q (q (q (w 0x2cba14fc05b0d22 0x58c1dd86bd0a0a 0x2fc35780a7005e 0x16c348829f055e) (w 0x2cea14fc6b9128e 0x62c2a783df0fa6 0xbc35a864d0d62 0x2d521ddc05b0d22)) (q (w 0xda221ec29f0276 0xea42b9836987e2 0x10c416d86af0d7a 0xeec15b843d0bce) (w 0x1ae40b186910d6a 0x1042838b55006a 0x16c09381230d56 0x1ae44a3829f005e))) (q (q (w 0xa7e126816e82c7 0x1ffa1ddc05b02c6 0x49457a844300d6 0xf0c1dd851d0442) (w 0x10424f86b50c9a 0x1a4405a80bb005e 0xe14348404180b6 0x10602086ad00b6)) (q (w 0x2d5214fc05b053d 0x1ab456e85c5027a 0x13321c2c0410776 0x1942e28aa508f2) (w 0xe1428e81871662 0x1ad408e8041024e 0x58c02d8691005e 0x29ac44488e2805f)))) (q (q (q (w 0x1840934041849a 0x1dfc28e40618246 0x1ad449f86ac823b 0xe1633f844282c7) (w 0xeee57683e31671 0x11e41b98625079d 0x1f0c08986b50f8a 0xa0442e82b68227)) (q (w 0x1ab435a85e7030e 0x2e40ac42818d62 0x1ab40b1843f0182 0x24b205cc3ef15ae) (w 0x58e37c87010a0a 0x1d02017c02f0c55 0x4dc5bf43cf9166 0x4d4535443d805e))) (q (q (w 0x61c48544cd805e 0x35c28e8479084e 0x140c32780410a4a 0x10dc3e687d90d12) (w 0x1ac42f387430d6a 0x4d421e849f09a6 0x1472020c4cd005e 0x2d2c05384db0502)) (q (w 0x127c3de86f1084e 0xe445ac8419026a 0x13344f6802f0262 0x265a098c041087a) (w 0x4c435782818ea2 0xbc09b81350082 0x12c4413404180ae 0x12241aa8a53110e))))))) (q (q (q (q (q (q (w 0x10f402d8041099a 0x44c14f851c8083 0x44e020843d00b6 0x94c242827d10ad) (w 0x16c3a1894107fe 0x133447c8b590cf2 0xbc09a843d0226 0x4fc1ee85ba8227)) (q (w 0xbc09b825e8263 0xf3c4ca402f8226 0x1a64100821c8227 0x224426686ff0912) (w 0xbe020802f087a 0x20e2020c24b0a39 0x63c28e424b82ba 0x7860f0851c831f))) (q (q (w 0x14720eac1d50a39 0x66428e41df83be 0x6760ce851c8333 0x14720c8c1910a39) (w 0x93428e42498492 0x7760ee851c849b 0x14720cdc19b0a39 0x90428e41938326)) (q (w 0x86610c851c8483 0x147211fc23f0a39 0x81c0d142538f36 0x7e60fc851c8347) (w 0x6da13ec207110d 0x81c3ee41b7840e 0xd5647d851c853f 0x23f21ffc8f70a39)))) (q (q (q (w 0x81c484443d840e 0x13fe495851c899b 0x14722b3c9510a39 0x257c28e45ad8ea6) (w 0x19e650d851c8cc3 0x1472343c9df0a39 0x81c422469993c2 0x1d063c4851c8dff)) (q (w 0x14723a9c9a90a39 0x1d9c28e44b38966 0x1dfe103880c8ecf 0x9823c0cae30a39) (w 0x284c28e4261840e 0x180e10386028f13 0x21da3cdcaad0a39 0x261428e47cf840e))) (q (q (w 0xe361c6851c8fbb 0x14723bdc77b0a39 0x81c3d144db89b6 0x5ee0bd851c8f47) (w 0x1472245c48b0a39 0x33c28e425984b2 0x1ece3d9851c819f 0x1472402cbb10a39)) (q (w 0x105428e434d869a 0x2036524851c882b 0x26821a8c3510a39 0x68428e4827840e) (w 0x9be103826e8343 0xe0a3b7c76f0a39 0x131428e4383840e 0x20e646e851c898b))))) (q (q (q (q (w 0x1472090c1210a39 0x1428e40918122 0x126024851c800b 0x14720b7c16f0a39) (w 0x173428e430b8616 0x211659b851c8b9b 0x147242eca870a39 0x27cc28e481d903a)) (q (w 0x1a5634a851c90e3 0x14721aec35d0a39 0x23c428e46578cae 0xb9e173851c90ef) (w 0xd4a2f1c5e30a39 0x208428e4207840e 0x206e40d851c86a7 0x1472410c8250a39))) (q (q (w 0x294428e41bd837a 0x1dde3bb851c904b 0x1472310c6210a39 0xbc428e4247848e) (w 0x1d963b2851c85e3 0x1472420c8410a39 0x93c28e434b8696 0x16c0178690849f)) (q (w 0xbc0cf862a805f 0xf8c3f38a6a8a3b 0x179a444c6b9110f 0x2e1c2e347e78fce) (w 0x2226444851c912b 0x24f246bc02f0d51 0x15c01786c7093e 0x137a46dc88909a6)))) (q (q (q (w 0x6441eb849b096a 0x4ac0dc89210056 0x2b1c0be82b7014e 0xd0c11281c3043e) (w 0xb5c444802f0f8e 0x64628e88f911b6 0xd0c0dcc12f0385 0x64401783110b8a)) (q (w 0x64646d82d70a3a 0x1d2c25c8237121d 0x1ab43e383430386 0xb5c017864d0d62) (w 0x1af40c888db0a3a 0x8de0be81f48323 0xfbc20f801d115d 0x191c05f803501fa))) (q (q (w 0x193431586b9101e 0x76154803f0786 0x165a1ebc25b0c55 0x1ad45758755006e) (w 0x1154278449b8c9a 0x61c23444b588b6 0x8e4167849a89bf 0x1ae4118822f14fa)) (q (w 0x126e01786b10d52 0xea42b984070e2d 0x19341a18347064e 0xbc35486ab0d62) (w 0x2226203843a8b2f 0xb541ef83a90ae6 0x96c00e84190b2e 0x1aac358851b0c56)))))) (q (q (q (q (q (w 0x1ae40c8802f0d52 0xd1c43c860a803b 0x96e01786a90746 0xb542f3813316fd) (w 0x1aa435c801d04b6 0x127c24d401d805e 0x178a00ec057003a 0x4e41cb449b85aa)) (q (w 0xbfc063851901e2 0x28c24d85e7105e 0xd54185864f1282 0x2464538856b034a) (w 0xaa431588a711ae 0x2412063c01d0322 0x203c215843f01fe 0x31c078c03f07de))) (q (q (w 0x127c15486b10c56 0xea41b840c78786 0x15ac212864f07f6 0x61c355853507e2) (w 0x3c40c886890d6a 0xaa4358862b018e 0xc52063c3c3093e 0xe6c2a1816d131a)) (q (w 0x229c1e9812b09b6 0x1aac1ae838501e6 0x11ac23c850e81e3 0x1094327837307f6) (w 0x6963ec83f1084e 0xfbc5c7842b1105 0x1a240d2803f062b 0x1ac435a80f1030e)))) (q (q (q (w 0x741e1849f0552 0x31e02b80c70322 0x1aa2078c86902dd 0x31c0d2c02f07ae) (w 0x19c4370888886ab 0x27b4097862f0386 0x2e41ee803f0b8a 0xbc35886ad07b2)) (q (w 0xd5446b851b0552 0x15c00e8191018e 0x2e62178642803b 0x18aa063c42f0da5) (w 0x29600e802f014a 0x14f20c8c12d14d5 0x14140c883558386 0x2941aec02f0d7a))) (q (q (w 0xe161b9843c814b 0xb8a052c0a500ad 0xb8e00e802f1166 0x19021cbc22f09b1) (w 0xbfc2958529091e 0x10c42f388bf1282 0xaa435588b3007e 0xea43d7801d014a)) (q (w 0xb8c46943d78f5e 0xaa401786a90c56 0xb8e1e1801d08ca 0x29f40e183e3121d) (w 0xb8c01786a90d72 0x87417f8b5a85c7 0xbc244827915ca 0xf5c052801d0552))))) (q (q (q (q (w 0x2dfc120821e843b 0x804171821d03aa 0x1ebc10e801d014a 0x87400e80a50402) (w 0x19fc3fa401d80ae 0x1f0c35b86b9014b 0xe6c42087ae83ab 0x1ae411d87f5038e)) (q (w 0xaa435a87c30d6e 0xc9c4e44201803a 0x9063c38726843b 0x1b3c36181950d99) (w 0xf4435642e38d96 0x13ec1b9839b0796 0x1ae40c387c50fea 0x7435a87c30d6e))) (q (q (w 0x692100c8d70402 0xfa17fc2011166 0x6941e182ff11a2 0x18ac32684650552) (w 0xb543f342018402 0x1aa4100825b07c6 0x53a100c6b9005e 0xca403d425b82a2)) (q (w 0x18aa1e5c4bd05ff 0xf5e017819f110e 0x16bc432840b0a19 0x146c3eb83270ec2) (w 0x1aa4358864d07ae 0xbc3548239005e 0x80400e86b70d72 0x29f416782fe8403)))) (q (q (q (w 0xbfe589822f0eae 0xdc21ebc8770255 0x21ac24343818702 0x724113875487f7) (w 0x5be112816e8817 0x121e3698505096d 0xbc0cf835d0c55 0x17e02f888e86bb)) (q (w 0x15343e582690569 0x15242d38aa30316 0xc9c194876102ce 0x216c278448f8686) (w 0x2a8c00d88c28937 0x9a415682ab024e 0x17c24782cd0936 0x69407885c5159a))) (q (q (w 0x146c26982a90c56 0x1ac4326820106ba 0x1f0c01786a90d6e 0x22b2155c6b5003a) (w 0xd1c112821f038e 0x97c0b78344855b 0x179c099812d0386 0x1ad415582ad05aa)) (q (w 0xaa401786b70d52 0x78a0b7c201003a 0x78e1a18347064e 0xb3c155c2d31565) (w 0x1ad40c3840b03c6 0x1ac435b86a90f86 0x804269802f0c9a 0xd7428d816f003a)))))))) (q (q (q (q (q (q (q (w 0x6e60dc85c482df 0x6a40b3840d1231 0x208c15980bb007e 0x1ac432682a9056a) (w 0xd0c1948327068e 0x152a0d4c02f0d52 0xd7656683b5016a 0xd742e280f10001)) (q (w 0xd0c19383290352 0x193400e816f0552 0x80401786a90d62 0x6a612184848003) (w 0x229c0d480271281 0x1aa416a85e70b32 0x5bc00082cd0d56 0x6017819f0402))) (q (q (w 0x1af458681910385 0x87a0c8c02f0d52 0x9c2f3435d92aa 0x894121882b1282) (w 0x18ac0c888a706ba 0xbc354816f0002 0x25ec4a040018402 0xfc2f386c1004e)) (q (w 0x29c05f80af15be 0x67c1d680610b8a 0x19340b782010552 0xbc35486ab0d62) (w 0x2c32013c0010d6a 0x1aa435e8abf0372 0x8ac5d44061805e 0xd1c15982b7064e)))) (q (q (q (w 0x102c17a81b98686 0x1aa435a81870d6e 0x5bc32686b1005e 0x4013862b00c2) (w 0x227c3124061803a 0xbd61ea83d306e6 0xbd43568069121d 0x1840e183411736)) (q (w 0x80415480270c56 0x5bc35881870372 0x1aa435a80010816 0x193400e86b7005e) (w 0x9e0c8851c8003 0x802030c7610ef1 0x5be000802706a6 0x8041a382250fed))) (q (q (w 0x64646b80270002 0x64416684d513b9 0x8040b787cf08a6 0x7401382a90002) (w 0x5740ab89228003 0x9e0008690803b 0x2a3c2b380511041 0x4bc08186570332)) (q (w 0x1072028c12b005e 0xd4409580511062 0x67c3158689004e 0x3bc20e4051805e) (w 0x190a028c051004e 0x144017819f11e6 0x5be217803e82bb 0x435381919166))))) (q (q (q (q (w 0x67c1a88444833f 0x1dca0aec05102ba 0x57422983670bfa 0x1a9a0aec0510002) (w 0x67e000805111e6 0x66c3a089d90f75 0x57402b819f0373 0x291c3a1405180a2)) (q (w 0x91c2bb82ed04e2 0x1a240038b7f0c9e 0x1fd20aec02700a2 0x7520cfc6cd0efa) (w 0x67c36741d582ba 0x1ae425e8848833f 0x1052100c6b10d6e 0xf8c2e342478d2a))) (q (q (w 0x146c0ae820084e3 0x1d920aec05103aa 0x2b1c0f081f705da 0x66c3c982f10e82) (w 0x1440ae8027000e 0x6e60ae80270372 0x21941ef842b011d 0x146c35b86b90fae)) (q (w 0x6e402b88b30d5e 0x1b32028c15d00a2 0x23e1a280551252 0x5764f688b106e1) (w 0xea40dcc4db05da 0x9c02886ab05e2 0x23e40dc41d58a3a 0x75427b41b98752)))) (q (q (q (w 0x1bbc04c842483ab 0x1ff40008b4d1196 0x9c0ea83510256 0x6e427b41d589ee) (w 0x9c02881d505e2 0x3412182468373 0xffa0eac0510f36 0x78647c89d70d76)) (q (w 0x420fbc3fd07d1 0x9ec0fb81a9114e 0x75432785310026 0x6e428e80070a62) (w 0xdc20fbc02700a2 0xeac2ca80950a26 0x7543fe83d30256 0x15c077845103c2))) (q (q (w 0x6e40fb88f900a2 0x15541eb40ef804e 0x66c02b88b30a3a 0x75601380ef0372) (w 0x1240ea881b0379 0x9c077819b0372 0x25c0db404980a2 0x14606f875d053e)) (q (w 0x25e06a827b053d 0x2c22077c481004d 0x15ac5a641b7845a 0x1f3a077c8ef01de) (w 0x102432f41b988a6 0xe6c03e843f0a82 0x193434483d30c9e 0xf7c038806b0d62)))))) (q (q (q (q (q (w 0x1aa435c862b10de 0x1c017864d0d62 0x75602480ef004e 0xf7c0b385090b05) (w 0xa2c0d581c90a72 0x8c411d84bd14fa 0x1adc35c86b50f86 0x754017825b0d62)) (q (w 0x8020f0c8d70092 0x7840ea80ef0a36 0x7de14583ca83c3 0x22e4100c11f0d15) (w 0x8bc0fb87568463 0x146c35b86b916ca 0x124077825b08ca 0x9c0ea81e111ae))) (q (q (w 0xf54025838083ab 0x24c14f41e1801e 0x1aba049c00701b2 0x1a243278093085a) (w 0x3bc0248027000e 0x102428484a08127 0xecc1f285930afe 0x1ac435b87c3075a)) (q (w 0x134c02483c30c9a 0x24e04988d703aa 0x1d0a06cc4891201 0x24c45980271642) (w 0x15c049c0ef03aa 0xfe415e84248487 0x1404493852910ae 0x17144a0897b07aa)))) (q (q (q (w 0x1c48083ad092a 0x1aa4358864d0a62 0x75402488f9005e 0x90c04980ef004e) (w 0x90c02b80d88487 0x18ac04980ef03aa 0x70c0978b7e8127 0x1674166875683ab)) (q (w 0xf8c44a42438f5a 0x21d44fa42478862 0x24c0ea8a7c84f7 0x1ae4017804911ae) (w 0xaf6260874c83ab 0x1c02488b300a1 0x146077809300ae 0x127c1e186b10629))) (q (q (w 0x9c02b80510d5e 0x2864377405189ee 0xc5600380df0d76 0x165400388470c9d) (w 0x7540138051062a 0x25c00080ef0126 0x9c00380930092 0x1d0a000c05101de)) (q (w 0xbc41a81c3025a 0x75400088b30126 0x72000c8d701de 0x40d2401d972a) (w 0x14600086ac8093 0x37c2cd819b0c71 0x251a049c0010696 0x196a04bc6b90002))))) (q (q (q (q (w 0x36c02c40ef927e 0x18e4015859a80b3 0x406f87a3084e 0x7562e68838834b) (w 0x13e17c804f14d1 0x284218ac5dd1386 0x66c17884530616 0x122401387671036)) (q (w 0xf742e142f1812e 0xf742e9430b8d2e 0x412f434b8df6 0x1240998a6a84bf) (w 0xf742e3425f84be 0x401783518d86 0xe060ab859a86cf 0x24c08281031239))) (q (q (w 0x124013841901be 0x1a6438d83808207 0x166024802700b2 0xe062f7893f0bed) (w 0x41405383a98862 0x4b408186af00b2 0x97c02482f10002 0x37c082895c80b3)) (q (w 0x1d4402841038e3a 0x4b408186af025e 0x6da081c049004e 0xd9c0288a4d00d2) (w 0x4bc09681a50d5e 0x9c081852f01b6 0xd52028c04900b2 0x9c017883d0a06)))) (q (q (q (w 0x4aa02cc25f00a2 0x37c04984250132 0x16402480270e86 0x1dfc14c860280b3) (w 0x1a604b88a50a52 0x69403482f90e85 0x124013825f00b2 0x37c4d6839c80b3)) (q (w 0x16401380970912 0x792013c04904be 0x13dc17583450962 0x401788d70386) (w 0x14402c8027012e 0xf64545402784be 0x10fc22184370862 0x4b435b83a10bce))) (q (q (w 0x15c00086b10d5a 0x97a000c049004e 0x40e188d7061a 0x14cc000c6ab005e) (w 0x187c4558272804f 0xbe36686d30efa 0x244a024c23b0e55 0x1a8439881ef0f6e)) (q (w 0x15e1ed86f880a3 0xf1c0dd40598476 0x18fc120874b095e 0x1a8c33587190dfa) (w 0x12439a405980b2 0x23a40be82048093 0x1a602b847b008a 0x14e4049c4350579))))))) (q (q (q (q (q (w 0x175c1ec847f04ce 0x1bf439382410c1e 0x2034c0690d46 0xcbc000409784ea) (w 0x40e19a80008133 0x2082c1d90001 0xc7c00041a583be 0x43e0878000836f)) (q (w 0x20ddc31b0001 0x41c000410b8216 0x70e1908000820f 0x2086c10d0001) (w 0x42400041d98666 0x77e19180008213 0x2062c0c50001 0x74400041e58632))) (q (q (w 0x7760ee800083a3 0x20f7c3310001 0x9dc0004205863a 0x75e0eb800084bf) (w 0x2139c3370001 0x1e3c000425384a6 0x9de28b800084eb 0x215ec8a90001)) (q (w 0x13fc00042f191ce 0xc664a58000861b 0x218dc96f0001 0x16b4000431d928a) (w 0xc8633c8000863f 0x2191c4630001 0x12cc000432f945e 0x2ae05580008663)))) (q (q (q (w 0x2199c7810001 0x11c400043358eea 0xd562888000866f 0x21b3cb330001) (w 0x96400043b59032 0x33e067800084b3 0x2029c0530001 0xd94000434d869a)) (q (w 0x136026800086cb 0x21e5c4c50001 0xbbc00041b5836a 0x486090800085df) (w 0x2016c02d0001 0x24400041498292 0x1600280008123 0x21ebc8450001))) (q (q (w 0x3ac00043e590e2 0x39e073800081d7 0x21f4c8850001 0x25c427a40018896) (w 0xfe605a80810106 0x1c6436781170c39 0x24e415c43fd8cd6 0x15ac0164415817e)) (q (w 0xbdc0c78364883b 0x25c451184ee831f 0x10de1268966885b 0x16c2222cb930e55) (w 0x263c563444b86de 0x44e11d811288a3 0x118e5c08b0d0d45 0x11c6022875f0d3d))))) (q (q (w 0xbee17d8301099d 0xbec089c1130e89 0xf8404942fb838e 0x1754255898b0306) (w 0xdcc43687270d46 0x1efc26783d50506 0x12417d834f0082 0x9c0e381d10872)) (w 0x127 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1121496924073320583),(2,1117006518450847790),(3,136903090692231),(6,98967590600843),(8,98967590600851),(10,657604719695413264),(12,34760565367558507124219933),(13,517972787932028935),(14,9187564043220945027206),(17,257522661701004388670296932428),(18,1941675),(19,235),(22,117661637206151),(23,5030631863655118129751266712617002),(30,58830448975883),(31,14362787926),(32,106114751537198),(33,127005874454574),(34,4464630041924447559718),(35,2170465445220367800806288788914186),(36,74962256289156282127835178),(37,113813211979915),(38,136901480046743),(39,616566985831221806749401137199),(40,614090803668837654076144377962),(41,136901480046764),(42,1080969474155085872),(43,126457662546022),(44,326709956828441928862146342263840596901917),(45,1581239),(46,7600878300365559554063),(47,481939038278918155),(48,277330306866276252330947313698),(49,75263233198863280224198671),(52,337599989572097865170811969588930473189422),(54,5301854219),(60,34153851657700339406159878),(61,2434168959531839468935591106019362),(71,72544183117881144699748400),(72,1117019162834567214),(73,41210936217152255564649738971254775854),(74,14161666199),(75,12148170899),(76,12953559221),(77,74962256307210263055564860),(80,64987621918987124745617555),(82,113807037653090),(84,136904902713450),(85,227),(89,7084369463005371957271),(92,136350045757470),(98,114),(99,136352327458880),(103,131953677172782),(104,127008022667399),(108,1121528814071767247),(112,1035946124077359225),(113,770195809891303502),(114,963870386419859607),(115,8523359626942741372974),(116,98968060395688),(117,14429708334),(119,510075427069897517146051371030),(120,1085481321864765486),(128,10276976397484404739489798),(129,12685058205),(130,15772000427),(131,10671595675),(132,10537361555),(133,10537361547),(134,10671579283),(135,10671579275),(136,6641602578040927518875),(137,74962256185591082884358186),(139,450395699146891290),(140,1116998272919207993),(142,1085473625686343726),(144,126456052146222),(148,869298094323687600),(152,869281599769403422),(160,579425458704555252495883436079),(162,8855256896279035691055),(164,1085468127121170478),(165,1085497268072366281),(166,80273610948643),(167,1080899647851282467),(171,873790146729820294),(172,30226355579660159359795206),(173,873796743799586950),(174,75264524520495183090327667),(175,9150666051479267237934),(176,13282196227155414196269),(177,74961887246185667563733042),(179,14905419600110310195234),(180,873791246241448070),(181,873793445264703622),(182,873797843311214726),(183,14362787961),(185,1121528813870121104),(187,797193762584780814),(188,4169428061659701960721),(189,98967590600750),(192,255045873156951779398740230154),(194,59380809195562),(198,10847144912192706764806),(199,136901479964718),(200,127007486034041),(201,127004935774254),(202,517976086736068687),(203,1040455771018895529),(204,100616522227758),(205,127005875298350),(206,127004801294382),(207,72544183289037721682133056),(208,1040455770146414638),(209,1035920284480225327),(210,15771983918),(212,9187564032778806075438),(213,56631425966121),(214,108807751488354105841958982),(215,1747451635363708962),(218,16174817326),(219,1466523),(220,75264524655623512741797935),(221,12013887643),(222,101716906524718),(224,136902553567369),(225,1400987),(226,1049401942277414950),(230,8855491060922824974415),(231,1342130966025822218),(232,11611234350),(233,9187564028380759728309),(234,1085468125242007598),(235,11611234443),(236,12953559197),(237,111608014397538),(238,11476754478),(239,103366039781530),(240,1040448076047851659),(241,163354147403327258089700504103057004740642),(242,1548459),(247,12953559213),(248,1117024659453141020),(250,11409866798),(251,2434168959229608050065679237644322),(252,12684992558),(253,579425459516320120464042623023),(256,284757039854122404560928727055),(258,1466539),(259,72544035498868365467181078),(268,97318256042030),(269,70730646661362233630933022),(270,30225543841840180532412426),(271,11812552750),(272,262474420197709230964178378775),(273,1035946125688234105),(280,2332729674414311891464032861937674),(281,2454419169696487913172680986189830),(283,11408883751),(284,62126769496105),(285,517976086736068650),(286,7785553997),(287,106114751766574),(288,8855491124144945102947),(289,39881525590541969188679276429589356591),(290,131955221061785),(291,864778547213557824),(292,132503030800430),(293,74962256293700565766062214),(294,132504104607790),(295,132506990026798),(297,11812298798),(300,851277097871843374),(301,131945757794339),(303,12282388627),(304,1080963428250681391),(309,1378131176279400466),(310,47834057662483),(311,8523413693780991590447),(312,105562780868672),(313,12684992669),(314,105558955417664),(315,100616455241842),(316,16712081577),(317,101167351980179),(318,8560329705972183662639),(319,819754100241612915),(320,963883580156674135),(326,8120705077),(327,532533),(330,130304208887976),(335,8486326530504804843567),(337,4243201540348925173786),(341,1338197175528056898270826566541764325722603554),(342,72842023864860150312927278),(349,136904767447088),(350,106115221553325),(353,8855148803294063091727),(354,1117005967957106775),(366,247611886540346902858967564313),(367,121510397894771),(368,1121496924475826326),(369,72544183289045423431245888),(370,4966309907),(371,1121502420690911262),(372,1117019163707261062),(373,75264524642109967228846195),(375,1049439330035351702),(376,819742553758810166),(377,9187469457737460916372),(378,1085496166949117990),(383,34156139360236095259664418),(387,1121498023584948377),(389,113261912653878),(390,11141341230),(391,1116994424628682904),(392,35737886384145),(393,74960558977053760920043654),(394,5050916747929369040893835982651416),(395,62265066808017147323080719),(396,10671562899),(397,6936795525814429106327),(398,6936795525814429106322),(399,15771942958),(400,106115221528622),(401,100617327837352),(406,1342132619454013450),(407,824258249020907674),(408,869298643743866926),(409,11611021358),(410,10671538315),(411,1116980129165262968),(412,66498041350774506225090708),(413,131955757875312),(415,614090802672497257325397401631),(420,86867257745438),(421,128656686055530),(422,11141210158),(424,113262583742528),(425,136905372786734),(426,87421577379868),(427,29922832695026112912244742),(429,94018043199622),(430,16174678062),(431,8560329705974331457736),(432,74962256118053584033407006),(433,136904768413849),(434,136901547188390),(435,927827845304074318),(436,338961118958614844525422850023400189386790),(437,1121523314634129552),(439,126456119214201),(440,116561924391106),(442,463918595677175822),(445,1468220762757849094),(446,1468229558850871302),(448,69520835371009916998451222),(449,1080943079768653871),(450,8523413675634149875759),(454,1040455773166034990),(455,8523413693231168536710),(456,1035941177416278150),(457,69520835506133846121111594),(458,9187559539076192723097),(459,508966138500620335),(460,927848736225615887),(462,75264524642103917632733299),(465,4362534941),(467,99740291179273087795486730),(468,8486430099000234008598),(470,3689641574558494613521),(471,128656552321162),(473,7181451341),(474,7932928714642528886919),(475,117269494144196338226946082),(477,8855473083360102178855),(479,6751801091344908345358),(480,824246153117778007),(485,106115557031982),(487,1117010918980649062),(491,873792345753042990),(498,16174653486),(500,873798945037435014),(501,284756435391235138334423597062),(504,75263565303290504138907686),(505,1035927981262946350),(507,67793061921794127269365814051618488354),(508,70730646769448069294645267),(509,297139463225707119624679915554),(510,1080969474155085850),(511,873778601320824878),(512,117661972979827),(513,109409125195798),(514,117661905338483),(517,3948067138273282482221),(518,1823976542863319046),(519,113807171706902),(520,8855365002462174257199),(521,9187559539076595622088),(522,53199008347872152441438239),(526,13893034119),(532,136355885252723),(534,74962034928261482473472054),(539,614091105900292558282523213870),(540,15705055338),(541,4427668984937667199000),(542,8523413684433464639535),(546,9150639029324633497699),(547,1810633),(548,1810588),(549,9150620989089345781894),(551,269903271019470618472619507722),(552,968370686170030126),(553,15705333875),(558,131953610326070),(559,7896075758342000271499),(560,4746653354684074017435684610555951),(561,72542264336719364770766908),(568,4665404855588433379373002936172582),(570,1121523314097201198),(575,544992186337779753),(577,1621357445551800360),(579,74962034928266980031463474),(581,9187347845152077348910),(582,292764215570391063),(584,1053955570287910990),(585,134704402956403),(587,1121512318041210995),(588,1080992019110232232),(590,9150666051479267508390),(592,63779392806994),(597,517973337956999210),(598,8634112113790838980650),(602,7718346802),(603,70730646814484620961644594),(604,123617129618057371381465122),(611,13429734148749316948012),(612,15704121379),(613,70730646877534465519370282),(614,69823804979453883109654575),(615,98967590625448),(616,1085497268139204777),(622,247611886540337897308577538070),(623,468430992672481327),(624,15089589791725851959306),(627,9150449851753615007760),(629,23576673167860408946712586),(636,98967590600871),(638,75262753561001010880454764),(643,2080555027),(652,118211728687219),(655,1053955573105803290),(666,118211393167475),(669,16442556476),(672,1751918947952836614),(673,13892771975),(674,2332742053813524032056022133964806),(675,1787947744971800582),(678,1823976541990764550),(679,1841990940500246534),(680,15089887040847405711394),(681,4464621029224144429063),(683,14499591230488700059682),(684,75264487744095128156168307),(685,70730056581766438481035290),(686,2957639),(687,1080977170065604742),(688,3186983),(689,3186987),(692,3350827),(694,3186995),(695,20106926460711178034220321159265026082),(698,66498484158208914511577236),(700,391843407506751519),(701,80273610948709),(702,34760565381078105119277070),(704,1116976829959176220),(706,711649014735487006),(707,224307083640908),(708,1035908187906162790),(709,19109822904840388723010964683852341270),(711,262473514573395310948596834331),(718,1080944184179867760),(719,14942074387581001416719),(725,702641815480746012),(729,1053922586415644778),(730,7248633891),(732,113260167823388),(735,1121514516997644435),(736,30226318708691662163992582),(740,9150670556728431042760),(741,9187559539075991535731),(747,1080930438875078768),(752,517972787932553258),(757,136351724069018),(760,70729761217646143937429530),(762,118210788909194),(766,74962256293718162583183475),(770,9150670556728431050952),(771,864778000074924096),(775,74962256307231153776885810),(778,224307083599897),(779,70730646814484068185931814),(784,792663774342791190),(787,168229104672791),(791,1035946125889749192),(796,69521167655616869062197363),(802,4243201540348925132806),(803,47832447049742),(805,819735405792378934),(809,864778550032515136),(813,927821796849270862),(814,851280397144834163),(815,213311967363148),(816,968374537145081902),(818,7181320271),(820,1035907635733561368),(822,932308351965782054),(823,1117005965138223182),(826,47832447049757),(827,9150666030035837517881),(829,1103481976277581939),(830,8121114684),(831,1695819),(832,70729761325732534994329626),(833,30238650351641),(834,75264635151416730911121516),(835,58639691477374792870477870),(837,34760380841567676338003990),(838,134704335847539),(839,932336939805007975),(844,7158160946752423804974),(846,819754099772031030),(850,134704335569011),(857,123616354697173141394153506),(863,14362239077),(868,62266837758503016538882063),(872,950359589014364275),(874,118208171557011),(876,131955221340319),(878,1085462627684016264),(879,15089828484155772616714),(880,35738154885145),(882,66497856869814173953056908),(884,1035913683047817277),(885,136901882740917),(886,544998783810281527),(887,7932816104309470052406),(888,8486470664388337008755),(895,9187564044321865908271),(897,1080970023172702232),(898,224307083665484),(902,1080981568514818135),(905,1117024663346200663),(907,34155844131266122412859426),(910,100615985537171),(911,74962256118053577792389167),(913,8121114732),(916,614090802635648843658031538223),(919,6714970662938188570655),(921,614090802635648843660380348463),(923,74962256289203565623779375),(924,1080969473349263407),(925,127007486034006),(926,8523328107235927908366),(927,128106460143714),(928,127005875322926),(930,136355549216880),(931,131956831551590),(932,131951999713310),(933,224308493058127),(935,11878801464),(937,15637749806),(938,463901001410535466),(939,62126769504303),(940,13893189703),(941,1695815),(942,118209782210714),(943,544971292731129894),(944,15089887047995372142626),(945,30238650343438),(948,963850593868234838),(949,864771402066083904),(950,752164366870962246),(951,132506654679086),(952,131955221340313),(953,136353804632118),(955,797216856154308654),(957,64986515114352048893673518),(958,8634112159971199967296),(959,8486331036855090610223),(961,4243215053349246623782),(962,63779392643122),(964,74962256293718160435380270),(965,4362469405),(966,508942495175229478),(968,1053928081825734717),(970,544997684231585830),(971,8633787858466026315806),(972,131952066846832),(974,118211795673235),(975,117658214400028),(976,1080970023978008600),(977,1035946124077326383),(978,1080951332146298992),(979,264949393471234821048244518918),(980,1697298636805591089158),(981,15089589791726120427526),(984,1116979576859156510),(985,1085494515199189038),(986,8855364983772758269967),(988,66528171671602),(990,1597526),(992,16616587303057544092882480982233595910),(994,463924642386993199),(995,66524816007216),(996,64987511238522682488291475),(997,14351814606019314769930),(998,522479136540491860),(999,9187564043226314096687),(1000,30225543783293934528356366),(1001,224307083575321),(1002,16322417255883433553510406),(1003,7584178236),(1004,118211392823431),(1005,91819892490375),(1006,1121523315976249390),(1007,1085473625149415478),(1008,106113408614416),(1009,123614399202678192780468234),(1010,87421510426759),(1012,136904768413877),(1013,16711614569),(1014,1121530463741853896),(1015,7896026206101379940491),(1016,391858252256043039),(1017,277330306866118619196358516770),(1018,62129588420682),(1020,58829173940253),(1021,1040449725517127830),(1022,13892804747),(1023,262466865186225991416331452422),(1024,1085494518957400233),(1025,579425458335449234233570484240),(1026,127005002620974),(1027,14430126215),(1028,517944196267687955),(1029,14430126151),(1030,1040432681274720302),(1031,47832447049754),(1032,544997684231815238),(1033,9150296692528819617822),(1034,8486466157489234174016),(1035,32342381592339438033256454),(1038,1040455772629164078),(1039,136905574195431),(1042,1040437628204556334),(1043,1080943079768686639),(1044,43432789884945),(1045,35737819283481),(1046,247603725516224686323537100806),(1049,11878801468),(1051,64985629549021172175659046),(1053,614083246000572885404416942110),(1054,136905573720217),(1055,463914197294768135),(1057,132506856317129),(1059,1035945575932559499),(1061,2028369720335754596056372753874959),(1062,1472695771055865862),(1063,1062955074839781423),(1064,132502560841774),(1065,355825057190502431),(1066,98414076256354),(1068,14429634586),(1070,9150666051479267491886),(1071,2028377149487147582856308617043978),(1072,927828395126571086),(1073,118211594150041),(1074,7785554027),(1075,30226244885672274507923490),(1076,132503030603822),(1078,66528171925611),(1079,34155844045687832680062990),(1081,14428659741),(1085,299611715567430715717649162254),(1086,9150639016130493964375),(1087,517972787932618802),(1088,128656685801578),(1093,128652525052010),(1094,12415672368),(1096,132506654875817),(1097,193140106259071069617402273802),(1099,1841997539315113994),(1100,30225064158939170161885194),(1101,66528171802674),(1102,4169446099699859251215),(1104,122105197422654854925770786),(1105,132502762373166),(1109,13892149319),(1113,15503909071),(1114,63228495716405),(1115,123615874942204089880166410),(1116,2332729674414311891464032862027786),(1117,19109822909805750771538337534348353562),(1118,69519949954315977711345742),(1120,136353267253361),(1122,136904768463029),(1123,117270269065080568012988450),(1124,8633895944856009302070),(1125,118211393020039),(1126,262473513392650549699564290058),(1127,3154403342),(1130,5301813263),(1132,8855301946026721779865),(1135,136353266982990),(1136,136355549659223),(1138,16174678125),(1140,8855491110950671286320),(1141,2080612366),(1142,1053955573106229278),(1148,1695939),(1151,7584129072),(1152,132506856521935),(1153,5963280979563838061115823297224710),(1155,75264635363109004216041653),(1158,13893214347),(1160,1121530460318908568),(1161,66528171851832),(1162,34155844108748123940339743),(1163,824246153117778006),(1164,14428659738),(1165,963870386017198219),(1167,1040455772025577518),(1169,1121528813870399654),(1170,128657693171850),(1175,927828394320977935),(1176,43433863667734),(1177,43434400538631),(1178,7600923336362504347663),(1179,70730646877534465519607850),(1181,2028453909628597282157116004777990),(1182,544998784347488356),(1183,517970587835555862),(1185,3689641575109122842638),(1188,292764214899187734),(1190,1035946125621264458),(1191,127008760971335),(1193,16107814929),(1194,16174678187),(1196,136349912072220),(1198,7932924197847889428614),(1202,118208171556999),(1205,463901001343385614),(1208,8634112154473641828406),(1210,1080992564033462302),(1213,9187564032778806075537),(1214,113262583488576),(1216,7181295642),(1220,131955221332032),(1221,517972787932479526),(1224,132503836164269),(1226,16644751512),(1233,117658348363806),(1239,1049465171377512582),(1242,136905372336297),(1243,8855473062466562695215),(1245,131955221250102),(1248,517972787999858726),(1254,16174678121),(1259,8634112172072002207878),(1260,13892935819),(1266,7158160953350030549130),(1270,136905372541043),(1272,12684566643),(1277,70730646913613290787160114),(1280,62129588420687),(1283,136352327991360),(1291,131955221053470),(1296,1837534626181881896),(1297,1116992770998689846),(1298,36574249303445074409349167),(1300,544999334170386488),(1304,128108608479399),(1307,1116992773347090480),(1314,105563317526592),(1321,136904701386921),(1325,1053941280395296874),(1327,8486430115490425069607),(1337,69519064483545852848431127),(1338,1035926881885814886),(1339,9150620988537844391975),(1340,391843957598109727),(1342,62126769537071),(1343,7932973744041330139274),(1344,100615985512583),(1346,16949685328359529442341665865445228578),(1350,10402816087),(1352,10133692430),(1361,108807751488354105707266086),(1362,132506721984657),(1363,9150404802564007854200),(1365,66524815892497),(1368,123314861323729655803740198),(1369,19940691821695221934719340174572306466),(1372,113806702108714),(1377,136353267449943),(1378,75264229273503114548084790),(1379,11812519982),(1381,594280738806936846278479700010),(1383,927827290380312637),(1386,16107815056),(1387,7718191139),(1388,136355548684305),(1391,136905372278929),(1397,463901001410535438),(1400,569514684835354546158457708586),(1402,630810),(1403,34760565381070958293868591),(1409,1080949679992332315),(1410,123617129618057371784257570),(1412,6752183906659150979086),(1413,14429634634),(1414,66524816048183),(1416,1080949676838420527),(1417,544997681681326127),(1420,1080992567254687822),(1421,9150512907648506642489),(1422,1080962878159519856),(1424,1121528813870047385),(1426,58829375266827),(1427,4243233079294842822703),(1428,517967838250942491),(1430,1080992558731542542),(1436,8855473083357954695207),(1438,136349643571216),(1439,136353267515536),(1441,1053929179525505054),(1442,136355549659288),(1443,1080992567254433852),(1448,7896134291942814933070),(1449,1117005970238840984),(1451,108809485518330779562426408),(1452,136905372475561),(1453,9187523489386238115992),(1455,792728651904934024),(1456,127005875372078),(1472,544998784414605372),(1473,62126769430557),(1479,7718232090),(1480,63227757674522),(1482,136905372786883),(1483,107212048482320),(1487,43433863667738),(1488,63229099958351),(1491,2080612374)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577435 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x183c12082670add 0x1c9c35185d70cee 0x60e02884630cd6 0x60a17dc23b0d3d) (w 0x144017804910da 0x9c0e381e50126 0x7c409d8b528127 0x10e4024802700b2)) (q (w 0x12f40c14059804e 0x14449b804905c6 0x71c04980590603 0xc940ef4059804e) (w 0x175c307853d04ca 0x244013843910da 0x99411b84708127 0x118c0c1832503be))) (q (q (w 0x8de01380510122 0xbc0cf84a50e45 0x24c0288091046e 0x9c034402f804e) (w 0x9c034c4390122 0xf6c0b14093805e 0x60c19281df04ca 0x144171809108c6)) (q (w 0x1640178093004e 0x1661ed86f6805f 0x2192017c02f0189 0x246401f40938f62) (w 0xba11bc093085e 0x10242e044638386 0x13bc158846d0176 0x9040918af5101e)))) (q (q (q (w 0x18fc35185d70c1e 0x10e443687190e4e 0x9c00283c301e6 0x1b3a158c02f08c6) (w 0xac402882370306 0x1401780f3004e 0x1a5a0c1c0c508c6 0x1bf211bc69f0bc2)) (q (w 0x1a2158c7270bc2 0x1a60c1802708c6 0x102631487c70c59 0x1ea40f481eb0689) (w 0x49405d803707f2 0x26ec18082e30246 0x3cc0138069142e 0xbe0628183005e))) (q (q (w 0x103a034cb91007d 0x2bd43824183817e 0x2dc05e86490a9e 0x48c40781250072) (w 0x1a635f803f00d2 0x8ec3eb81eb0f51 0xf9c21f8ad70ffe 0x29c05d83df084a)) (q (w 0x3fc07e83c3024e 0x10fc3c182b883d3 0xf4c03c839b0316 0xfcc0e3823b0cce) (w 0x47c1ea83730712 0x3fc07e802703d2 0x14e428187ec80f3 0x2920c5c725097a))))) (q (q (q (q (w 0x62c03c86a112e2 0x6b203cc535004e 0x1f2c27580a58b42 0x15041b980a48317) (w 0x62c093801b07aa 0x1c9c35182410e5a 0x3fc03c866b0e32 0x9c1e1851b01fa)) (q (w 0x15b432f40799232 0x10ac144826b073e 0x25c443f87f509de 0x60c07e86a30d42) (w 0x1afc03488bd07de 0x9c1e18079007e 0x1e5c33f84a880d3 0x9c31d863d12ea))) (q (q (w 0xbe062802f00d2 0x1cb2034cb190995 0x1e603483db0562 0x2264011c47d0045) (w 0x11340f582910a12 0x2c6437d8b470a72 0x1641ed83df0df2 0x205a052c0ff004e)) (q (w 0x90437e872d1266 0x246407e80ff014a 0x224a0c1c0270832 0x3fc21f841f078e) (w 0xfbc05f864701fa 0x5440c1803f0d02 0x9c4dd895300f2 0xbe01780c5142e)))) (q (q (q (w 0x139203cc0f31231 0x60e12684370ea6 0x10d426084bf10cd 0x121c255847f04ce) (w 0x194436586cd0efa 0x11e448941ad8d8e 0xb5c3e3822509ca 0x1c8c02f844e83d3)) (q (w 0x171c0d6847f04ce 0x1b2c366877d090e 0x17e07881e90d8e 0x1cc40e3867f095d) (w 0x60c02f8005088a 0x12e4316405f87ca 0x11fc21a8587035b 0x1e5c29c84bf036a))) (q (q (w 0x18ec321863d0f62 0xbc02f86230c6e 0x2aac2a8405f804e 0x130421a8587051a) (w 0x60c39183e10d26 0x1a6c35086a70b86 0xf94078805f0c92 0x17e0628027005e)) (q (w 0x26d424583310239 0x1cfc480411d849a 0x1b2c3be828987aa 0x116c22c85388523) (w 0xfbc1f6843a8563 0xebc21f83b105c7 0xac4180c3d30736 0x4841ae82251056)))))) (q (q (q (q (q (w 0x17c08e82910a36 0xa4601783e5004e 0xd14194876107ed 0x6ac147835d044a) (w 0x170c34982ad07c2 0x1a6c34f86a112e2 0x146c07882910c92 0xf94013805f023a)) (q (w 0x153a02fc0c5005e 0x24cc036829184d2 0x1b1c32884870e96 0xcc636986930d86) (w 0x24cc03683f5102d 0x1cc4222835d8cca 0x225a0f4c1e90e02 0x1b43a5853d03d6))) (q (q (w 0x1a9c34b8a23046e 0xcc40f4869b0d42 0x6b20c1c3e50306 0x1e5c0da874b08fe) (w 0x18dc31d86430c66 0xbc0c186290c46 0x60e062802700be 0x1b0c3be835d0d99)) (q (w 0x27b420386f0835b 0x31428d803f0876 0x6c2a741b58dee 0x191c382803d01fa) (w 0xecc16a81b50d02 0x1bdc37d844d055a 0x4740d686f90cb2 0x131a0dac0c507ca)))) (q (q (q (w 0xfb419485390cca 0x16a42c381af0a12 0x3f4206854f0a82 0xf6449982b10546) (w 0x6b40da84c900da 0xf9408e80c509a6 0x12a4147844e81fb 0xab41d0806d0356)) (q (w 0x25c434b8693046e 0x3f434d869f0d42 0x3f61f2811d018a 0x23b41ec82d505c5) (w 0x18f4319862d055a 0x3f431486370c76 0xf9408e80c50a36 0x9c02f802f0306))) (q (q (w 0x10741b78004805f 0x1dec1b9876c80bf 0x1cc40dd83d513ae 0xdbc17481dd0e56) (w 0x17e013841d00be 0x38421340fd805e 0xf6c38986f481c3 0x1134408837301c2)) (q (w 0x23040678057019e 0x3860678881019e 0x199208ec42f0de9 0xb942a7858707da) (w 0xe8426483d900da 0x47635f834b023a 0x198422882490645 0x268a001c1490006))))) (q (q (q (q (w 0x75400b8003023a 0x4240b6411d86de 0x71c04841498216 0x1cac38087310bc2) (w 0x9c01780e1023a 0xd12048c0c501fa 0x161c38b847d0ec2 0x10fc0be83ed08d6)) (q (w 0xbb41cd837306ca 0xf7c0bd83d307aa 0x1b34445828f0666 0x63c33387250e2a) (w 0x38602d8027019e 0x5ec176868f06c9 0x8a07ec18f0666 0xe7c2e3821d0a12))) (q (q (w 0x8ec3eb8865074a 0x8e22687f507c6 0x3f401183e30b9d 0x3f61e1805b0832) (w 0x1ff40ef89af1189 0x5ec4eb832303ba 0x476003818f0666 0x71c19280f303bd)) (q (w 0x1f5c132844102f7 0x8c43f83ef0476 0xf0c07e86bf023a 0x38402d8027019e) (w 0x1c5c03d83468047 0x219414783290a12 0x1c4436584bd0fae 0x16c07080230cc6)))) (q (q (q (w 0x87a011c0cf0a36 0x386434824f004a 0x119c1f684e90f99 0x11e41cd8373087e) (w 0x134c48083d307aa 0x6a400840fd8e2a 0x4760c785bf0f3a 0x13e4176890d02b9)) (q (w 0x60e0c781f51146 0x9c01180fd0e49 0xa2207ec02f0122 0x60c2c4418f889a) (w 0x9c0c7811d07ae 0x63a0c1c023000e 0x1b7a0d4c023004e 0x2e3c3828b25023e))) (q (q (w 0xf841f7868b035b 0x18ec33185d10e0e 0x3841e186bf0352 0x24407e81830046) (w 0x41eb4023805e 0x29448c400183a2 0x1134500841900d2 0x15e50b80571102)) (q (w 0x9945a3817b171d 0xf6c37a89fb00d2 0x9c01180cf00ae 0xafc0de4057805e) (w 0x18bc0008497065e 0x3e4309811d084e 0x27b41c8891901e6 0x4742d940a58006))))))) (q (q (q (q (q (q (w 0x33e2e9886904a6 0xe84226883f102d 0x33c1d0894c81c3 0x27b401380a507ba) (w 0xfb402340038006 0x147c33281ed0076 0x2d0c2f083d90952 0x18ec31e86330f2e)) (q (w 0x140c41e40478c6e 0x10c41f785ef09de 0x1be437d86f5089a 0x9b445b8704814b) (w 0x1b43928709127e 0x3f65d08706819f 0x33c1d082e501c2 0x294264806d07b2))) (q (q (w 0x9c02380030d7e 0x8c017809100ae 0xc340954003818a 0xf544eb802b0052) (w 0xc07580270242 0xbe09b8b3e8047 0xfbc332893d0e61 0x237c47084d3008f)) (q (w 0x3ac01386bf007e 0x8e06280030046 0x196a02bc1331329 0x43408780f31302) (w 0x17e02f80c48123 0x1bd2070ca8105d1 0x4765c787091302 0x36c0cc8277063e)))) (q (q (q (w 0x3cc087810d0896 0xc02f80eb01c2 0xa44eb40238046 0x484095802707aa) (w 0x4ac001405f81d6 0x3be077858881c3 0xe0406183d707e5 0xfc21880e1014e)) (q (w 0x314001805f01d6 0x29c1d480c48187 0x17c06187e50256 0x17e00180eb007e) (w 0x30e05380c90751 0x3cc064cb8f007d 0x31400180eb00be 0x38615f852a80bf))) (q (q (w 0x4ac34c834d135e 0x3ac02f8023000e 0x279409541218006 0x9ec343417b83ba) (w 0xd0c52286c48307 0xc940c182cd05f2 0x16c07583e903be 0x205430b419982f6)) (q (w 0x77c0be8325068a 0x94c02681f5044a 0x6a6075805b066a 0x5ec0d48a810331) (w 0x17c01380c50242 0x275a090c0030046 0x87a0bdc0eb000e 0x6a61a38199844a))))) (q (q (q (q (w 0x3ac013817b0ab6 0xb3408780f300b6 0x4340c18001018a 0x8c02f8121021e) (w 0x8ec31e40018006 0x28421440038c76 0xb341928097054e 0xd142678a7f013e)) (q (w 0x8941248a37068e 0x9fa011c1dd03a2 0x18ca02fc65d0252 0x27e31d863d0bc2) (w 0x612050c4090c85 0x48631e863312ea 0x4a635082fb0d45 0x1a82001c0030c7d))) (q (q (w 0x2e04351417b846e 0x186a0c1c6a70d42 0x17ba0d7cb0310ca 0x1b0a0dacacf0dc2) (w 0x86a0ddc6cd1302 0x3bc48b41d58f62 0x1fc206dc0a701b6 0xfc3b980ef87de)) (q (w 0xfc05c875b03d3 0x401384530bfa 0xf5a10dc0c503db 0x4013845302be) (w 0x86c3b88b4482bf 0x8de42e8000843b 0x1d7c14181530e2d 0x8dc0be819309f2)))) (q (q (q (w 0x114c0008059086a 0x153c3a540598f8e 0x1c6437e806d1266 0x1cd202cc0590cd6) (w 0x4844dd80591182 0x86c0e881c71312 0x8740af807d004e 0x7bc27c4059818a)) (q (w 0x6641a2406d8132 0x9cc08184f882bf 0x1b40af809a8207 0x31419281a1093a) (w 0x9c02c81df0156 0x1b610280598002 0x26e01f842f0009 0x401384530bfa))) (q (q (w 0x10456a419380da 0xc3a10dc05f0083 0x25c00883210ee2 0x209402c81930436) (w 0x19da02cc06d0002 0x26241a38b1b07b6 0x64c03680590332 0x9344aa4059818a)) (q (w 0x28c4563406d80b2 0x51a0ccc4e50327 0xebc1de83b90dca 0x1b40ee81e507a6) (w 0x7443b784cf01e2 0x694229881d07ae 0x1a5a078c00100b2 0xf9c3e4421b9192)))))) (q (q (q (q (q (w 0x1b0c1d08607087e 0x8c271421d8d9a 0x114c000838d07ae 0x28c10e8023834a) (w 0x3c43b784cf00da 0xf5c02c802503a2 0x6942298001071a 0x183407c81ba843b)) (q (w 0x9401142378c5a 0x3c402c821d046e 0x1822011c1a500da 0x18a435086970ff2) (w 0x1b345d086c2843b 0xfc10d86ed0493 0xfc1af847910fa 0x4012814b0046))) (q (q (w 0x1b40d2845300b2 0x1b4a011c20501e2 0xf2c19289f102be 0x7d2012c0010f66) (w 0x2e9c306406d8206 0x16401281de81e3 0x93410f40258046 0x2081c02300b2)) (q (w 0xb5c0d4414b9166 0x57e42883510616 0x57c38083dd0bb1 0x8c081814b10a2) (w 0x2fc078405980b2 0xb5c15a40f18d26 0x924409821b017e 0x16401f809b10fa)))) (q (q (q (w 0x8c01282650206 0x70c011c0c5004e 0x424085824a804b 0x1e2c0dd40598002) (w 0x894020805903e2 0x1a0401f838d043e 0x9401180f30002 0x147c01381ed08a6)) (q (w 0x8c079802703da 0x166012821e8083 0x401281910009 0x1cc44c08700800b) (w 0x26e10e81bb0f8e 0x424085880507fd 0x164112824d0136 0x40208027000a))) (q (q (w 0x314012802301e6 0x1e240cb8b60800b 0x8e00080050156 0xe3c166874f0331) (w 0xbbc014880d0ef6 0x2004239891f0646 0x6940e881dd08a6 0x14011819b0086)) (q (w 0x400287410002 0xbf41a74005818a 0x14ac1838b5a8047 0x133c0f280230326) (w 0x400281d10fba 0x1002012c1a508a6 0x25c153809d0a2a 0xa415285288053))))) (q (q (q (q (w 0x114c3ee84cf084e 0x140f281d1034a 0x11bc29540418002 0x400280410087) (w 0x16609c836a8083 0x59c0b08235011d 0x1cc2a7854d0b4e 0xb4c02c8b0316a2)) (q (w 0x54c01a82b70d7e 0x86c3108123024e 0xfc07282490242 0x71c28d84650a32) (w 0x794011807d0506 0x145428180a7004a 0x69422987dd099e 0x10c00281d10002))) (q (q (w 0x25c020808b054e 0x114c3ee84cf03ca 0x69400281d10002 0x29e410d404182fa) (w 0x11bc5ad40438242 0xc1c021803f0bea 0x71c0be8041059a 0x133c0f2802303ba)) (q (w 0x40d284530fba 0x2b1c012800503a2 0x4ec46c402587ae 0xa6051802901ca) (w 0xf4c16f8575075d 0xa418380e5013a 0xa60f280970146 0x10628180f9035d)))) (q (q (q (w 0x1802021c0c90a52 0x166173862d0f16 0xb3417e834701e1 0x1f7426780590086) (w 0xfc0e881a508a6 0x133c1eb81dd0052 0x114c11281d10fba 0x9400288b3034a)) (q (w 0xb4c3bb40298002 0x2b540b3811f056a 0xa8c206866509da 0x6142608933165a) (w 0x1cb437e83a1095e 0x26ec474866b0e32 0x69411281c70242 0x11dc23c83730052))) (q (q (w 0xa0c012821908e6 0x69422987dd099e 0x960e88001000a 0xdcc09080ef0435) (w 0x20741c68477007e 0x114c0e38001033a 0x960e18025034a 0x7e458e87d714b5)) (q (w 0x684013831d064a 0xa600080250156 0x19ec021c2930a51 0x2ac0d0806d03be) (w 0x77c33d852880b3 0x105a039c09905fa 0xa5c20b408b8542 0x1454224808b03be)))))))) (q (q (q (q (q (q (q (w 0x164039826303c2 0xa40ba816d04a6 0x2ac0d088b3080a 0xa60128001000a) (w 0x77c18d86d10ff5 0xe1c23a801104e6 0x1ce20a845c80b3 0x7fc08d892507a5)) (q (w 0x994199874900e6 0x114c0d0806d03be 0x77c046803f004e 0x114c0d0801100da) (w 0x40028059004e 0x166014800b004a 0xccc10f823f028d 0x9422981a10022))) (q (q (w 0xa402c80270002 0x1b614d86ea80b3 0xa402c809703be 0x1daa014c025000a) (w 0x76412c800d1066 0x16618e832504e6 0x402039c5790435 0x17c415c803b0182)) (q (w 0x1cc31186290242 0x109401f838f02fa 0x77c18d82650da2 0x16403e801104e6) (w 0x45401384530342 0x16601480250002 0x22e0f7800d07fd 0x22e04581f90679)))) (q (q (q (w 0x4604581f90021 0x77c18d86d10849 0x114c0d080590022 0x22e01380250002) (w 0x68402c801103bd 0x94000802708a6 0x17c401d87a88023 0x1cc03e80c10242)) (q (w 0x44132827f0572 0xe3c0be84f903ce 0x68410e808b007e 0x402c802708a6) (w 0x10a008c029004a 0x4403681df0532 0x322008c025000a 0x4407980011166))) (q (q (w 0xe844a783cc8053 0xd9c0ab85b30d92 0xee00081090216 0x20a425e85bd00f5) (w 0xd1c5678791059e 0x8fc02a8237068a 0x79c10f8333044a 0xec088821d0a3e)) (q (w 0x119401384530342 0xa407980010a36 0xee00280250022 0x10e4078079007d) (w 0x9c079821d0a3e 0x44014803b0292 0x3140008025100a 0x46000800506a6))))) (q (q (q (q (w 0x66c1b282ed0379 0x1600080050022 0x4609581f90635 0x40e8880502d5) (w 0x44002810d021e 0x3ac073817503a2 0x460628001000a 0x3ac07381d10e81)) (q (w 0x3140008011000a 0x4fc08984388003 0x21b41614005838e 0x10e41dd8049042e) (w 0x71c0008027000a 0x1c9425e8936800b 0x1a4565807712d6 0x9c09480030023))) (q (q (w 0x1600281c70002 0x14d448c80410fd9 0xfc33a879e804b 0x4a409f813d004a) (w 0xb0c11d89b6804b 0x2a41dd82170422 0x40e38003004a 0xc0088027000a)) (q (w 0x40e380270252 0x463eb8438800b 0x190c39581790bb1 0x76409f8aa6804b) (w 0x10e2014c3250cfa 0x4f409f8aa710da 0xa40ef82650c1e 0xee33e80248053)))) (q (q (q (w 0xec31f82c311d5 0xc940ec818303e2 0x1e14212803e8077 0x14140128a228083) (w 0x994368860f0082 0xa401d81df0636 0x960008027000a 0x1c0a008c3250021)) (q (w 0x18fc3518b030d06 0xd3a014c1d90022 0xad201dc30304ae 0x62020c2b314e6) (w 0x12f443285b50a12 0x10431486090d46 0x94415e82cd0152 0x12d409e803b01d2))) (q (q (w 0xa40ef813f04ca 0x23ac30e4019804e 0x764008863f0586 0xd3c0df852a8023) (w 0x124c29340298606 0xce422384130932 0xb34020845c8077 0x219201dc13b0076)) (q (w 0xc1405484bd09fa 0x1a8c0bb87268083 0xc1402082bd0586 0xa4074803b0286) (w 0x77c18e8265011a 0x9401380190022 0x1cda002c001000a 0xd5a008c6cf067e)))))) (q (q (q (q (q (w 0x28a416884eb0a0e 0x1ac23487950452 0x61c3aa85050aa6 0x1a4c328896b08f6) (w 0xe9a00cc6cb0da6 0x14142c8859f047a 0x29dc2a8816700d6 0xca419388ff0426)) (q (w 0x1c7c12d822f0f1a 0x1cdc57840198032 0xa619f86ce804b 0xd8401283c30032) (w 0x127c08284cf034e 0x660e380050002 0xa4589823b0d95 0x1240018129004a))) (q (q (w 0x400c800380a2 0x49200cc1c7000a 0x1b32012c1270442 0x1b2c3698693144a) (w 0xee0d983968053 0x10600080270051 0xc25e803b0f4d 0x1c403e802700a2)) (q (w 0xa2c47f87d1063a 0x1d5c117825b064a 0x41b080410e3e 0xd840088019000a) (w 0x13aa008c001000a 0x11f40e5858b032a 0x5040c3823b1316 0x1b2c32886c70d9a)))) (q (q (q (w 0xee0fb87248033 0x1f040e3807d0639 0x1c401d81870eaa 0x23fc3e88325059e) (w 0x29f43ab825b0472 0x172020c019045e 0x1fd4107898b1156 0x25c409486a110de)) (q (w 0x192434d869f0d26 0xf4431940418082 0x1fd41b983c50736 0x18f40c387971316) (w 0x9c020863b0c52 0xb3c15940418a36 0xaac0f1404984ce 0x156120872d0816))) (q (q (w 0x2ce43678049004e 0x19ac38c86a30e4e 0x146c00280010082 0xde42a240058022) (w 0x8ec4c5847d0572 0x1b1c3668141030e 0x115c3d340118d96 0xfe405d822b1382)) (q (w 0x1240938aeb004a 0x8244a1404182a2 0x233c0124059841e 0xedc3e582b6804b) (w 0x1bdc32c80490f8e 0x1ac03b89351636 0x2c3403085228093 0xb44159406185ae))))) (q (q (q (q (w 0x115c0b3406984ce 0x1134593854d08fe 0xfe405d81cb0392 0x49c467896b004a) (w 0x212a036c18700d2 0x12ac10881f30cb2 0x1134134847f0f4e 0xbd437d81630dee)) (q (w 0x1a4036807100ee 0x2ac2039c001030e 0x2ec0d881cb0a9e 0x49c575896b07f2) (w 0x1762045c18708d2 0x11e40458065154a 0x19cc222873108d2 0x4269818700e6))) (q (q (w 0x120c20685a480e7 0x14140bf82af0a46 0x6c4291408d8176 0x85410b87a705b2) (w 0x2ec046c08d00d2 0x198c093812507f2 0x23e28287250e22 0x1be442185c907a5)) (q (w 0x1cc395808f00ee 0x185a039c4d30002 0x115c291408f89d6 0x23c16b82330137) (w 0x1c4282818707f2 0x23e036806b00ee 0x27616b875b0c2d 0xadc1598153011d)))) (q (q (q (w 0x61c0368049013a 0x1dc1ea8700811f 0x1cc43e2808b06e6 0x134c0478673088a) (w 0x1f1c1158060811f 0x1c4439586cb0a0a 0x134c039808f0cc6 0xe441640738002)) (q (w 0x12ac257801b0982 0x148415b403992d6 0x9a401c87a70042 0x11fc3e284f100d2) (w 0x18f43cb8187164e 0x18dc31d87b10c86 0x1a600080730c46 0x1ce3ea82870cf9))) (q (q (w 0x844c5408f8112 0x49401e808f0312 0x1ca047c4f1024e 0x224047807100d6) (w 0x1a9c51186a109e2 0x1a7c314842d12e2 0x401380690c92 0x6cc53c4073800a)) (q (w 0x1f142348aa306f6 0x2b7c2e8409d830e 0x113404540a380ca 0xbd2012c8cf004a) (w 0xe2045c001030e 0xa140d580398f4e 0x48c15b82b9010a 0x1bdc32c844d0316))))))) (q (q (q (q (q (q (w 0x1dc035808b0df6 0x134c0c3802500e2 0x1ba2045c0010a36 0xeb41a185d10272) (w 0x11e416683050282 0x109434685250a52 0x29c057803f0bee 0x198c00081270c8e)) (q (w 0xeba072c08b0e22 0x80c14a831d0016 0x25ec1e984e306da 0x1be42e88a7504aa) (w 0x39403b80650146 0xfea005c0010116 0x2bac4b581b10392 0x18ec0c7863c8117))) (q (q (w 0x28c1e486328147 0x2c9c3e288b50116 0x18dc31d863d0f2e 0x4013800b0c46) (w 0x14039851b09a6 0x12ec192853a8017 0xc0c268834f0a5a 0xa1c29e40e58fbe)) (q (w 0x79c0c0850b09e2 0x1f4434940e78d36 0x2b144da80e5044a 0x1a6c32484d30d3a) (w 0x6c42a78a2081cb 0x262c4e082150042 0x3a407380e481d3 0x49c09283f9007a)))) (q (q (q (w 0x1a7c324851b09a6 0x172072c6a112e2 0x1a8407280e7831e 0x2c34f8629004e) (w 0x16002800100e6 0x17fa005c23b0871 0x98421c813f008a 0x25c15c805f015e)) (q (w 0x2c0e381df04ca 0xe2005c1870132 0x1b423f826900e2 0x1cd4120872d0c1e) (w 0xa0c005866b0e32 0x1c9c43687248017 0x18a005c00b0e56 0x61c575898b0eb6))) (q (q (w 0xe604c8023044a 0xd407a87e30fa5 0x186434183df0ec6 0x198c38887270bee) (w 0x4fc09e80a90072 0x264005802304c2 0x2454275858a8017 0x72c0a8801908fa)) (q (w 0x61c4c58b2708ae 0x1b419f8048806b 0xc01a87350d9e 0x2332001c18700a2) (w 0x23fc0f5803500d6 0x96c169878d0082 0x641178a7d0eae 0x1543674019830e))))) (q (q (q (q (w 0x146c00c866b0e32 0xe14181870006 0x29f43ab82d70075 0x198c39386cb045e) (w 0x13d2001c00b0006 0x1e9c13482b90106 0x8bc3c68aeb0036 0x11f432180390c5a)) (q (w 0x1e5c0c38b27008a 0x18dc31d863f0c7a 0x288a001c2830006 0xa6414984f10a52) (w 0x4a40e381df04ca 0x262a005c9710132 0x1fd402c839b0eb2 0x1a4c437805d0252))) (q (q (w 0x1a8c4b886a10016 0x192434d869f0c52 0x1400080270006 0x2e05a88088007) (w 0x217a00cc0990045 0x49c0e481cb02fe 0x62011c213042a 0xb54334403584ba)) (q (w 0xd436583470f16 0x401180650ba2 0x8e38886630506 0x17dc07b81390c31) (w 0x49c09280af0f96 0x2c2cf40398cc6 0xedc2e88039041a 0x6436583ad1142)))) (q (q (q (w 0xa0c0348023044a 0x198c0008003000a 0x9c392863b0e22 0x7ac1a286cc8047) (w 0x11342e981cf006a 0x15942c685a7013a 0x1dc03285470a9e 0x61c269800b00e2)) (q (w 0xde01b81510a36 0x24bc01a82bb0c59 0x18f459384790146 0x143aa8aeb006e) (w 0x9c03480010046 0x63c36640358006 0x27342344037926a 0xdc115822706ae))) (q (q (w 0x2c012807100d6 0x8940c384d30506 0x8ac1138ab28017 0x188c31b87970c5a) (w 0xd411280190016 0x1414180690a36 0x61c013800309a6 0x602005c0010046)) (q (w 0x49c0e581c907f2 0x1a82011c213042a 0x89c0c0402581ce 0x146c00c80e90d26) (w 0x1a6c32484d30506 0x288c0474035844a 0xf401a86a7085a 0x49c092802307f2)))))) (q (q (q (q (q (w 0x1a6c3248283004a 0x1a844b886290d3e 0x400180270016 0x14140304003800a) (w 0xb3c15787c0800b 0xdcc213400b8472 0xc07980428047 0x13c413487a6804b)) (q (w 0x25ac045850508fe 0x18f201acb27116a 0x2baa01cc1870cda 0x18f4593863f09ae) (w 0x4012863b004e 0x18ec01380388083 0xd201cc001004a 0x18dc31184d30792))) (q (q (w 0x40c3898b06ee 0x18fc44e8040806b 0x1e5c01c8633006a 0x61c013863d1316) (w 0x9600080250c76 0xd60a8814f0ca1 0x83c1cd875908d9 0x25c435181290fea)) (q (w 0x1a5c14486a10d3e 0x18a434f8b9f024a 0x9c079802512e2 0x29f2001c0010006) (w 0x1bf420887570016 0xfc45986f70d86 0x1c4091880f016a 0x1cea005c03500ee)))) (q (q (q (w 0x8343e34025901e 0x1dc36187010092 0x10624682148073 0xb5c282809b0009) (w 0x28411580048087 0x190c31b86230c5a 0x10cc09885dc800b 0xf6c36740498c6a)) (q (w 0xdcc1d0885280a3 0x104117872d084e 0x1e845814055814e 0x49402a805107b6) (w 0x49c0578647007e 0x2182028c001004e 0x1b0c212813b07ce 0x1bdc37e85ef10de))) (q (q (w 0x29c057803f00a2 0x40938647119e 0x1eac1ef87d280a3 0x4f42f786130d06) (w 0x2c6417f8935027e 0x1dc3da86f70cb2 0x1194028892f00e2 0x14601380010006)) (q (w 0x1b3436385050119 0x2ec05a88cf0da6 0x1661d1858080ab 0xabc02ec7a7042d) (w 0x17fc2ec8059059e 0x2bc05a87310e42 0x104115822d0176 0x8ac0218001024e))))) (q (q (q (q (w 0x233c09384650082 0xe8458540418002 0x10402a84390087 0x4943e784d308ca) (w 0xfc09380a70002 0x1c02020c4530c8e 0x1bdc37d866f011a 0x233c05a80bb0082)) (q (w 0x134c2328127024a 0x10600084530f9e 0x1c04309887302dd 0x24bc03b8039027a) (w 0xc02887cf0082 0xe6013800108a6 0x3441c24041942e 0x2d0c16d83cd0bba))) (q (q (w 0x12413e84790a46 0x143d886431122 0x119402084d30f9e 0x9c00084530006) (w 0x14e2024c0390c66 0x143d8825d11ca 0x24bc02084d30f9e 0x9c22980390092)) (q (w 0x1600184650002 0xfa01cc0031166 0x47c01a80390d16 0xf0c23280010016) (w 0x2e00180050e7a 0x213201cc4030879 0x106c283837d15ae 0x2ae2020c03f03d2)))) (q (q (q (w 0x12625e84d90416 0x11e4024866b0d15 0xf0c2328a5304fa 0xf0c23280408093) (w 0x10e4024807100d6 0x22cc01f8025023e 0x2c39e802708a6 0x2e0008003000a)) (q (w 0xfc05f83c30081 0x1194093807100d6 0xfc05f800b0f9e 0x14013845304de) (w 0x1a12005c0010006 0x140c2ee8325060a 0x24c43284310fae 0x18fc4ba82ff0c5a))) (q (q (w 0x9bc31a862308ca 0x18f4001800508a6 0x96000800b004e 0x18d401287cf0171) (w 0x2c013845304de 0x160018001000a 0x2e397828d0d65 0x1a4c10e83dd0fc1)) (q (w 0x1a6c324874b0016 0x114c3e786290d4e 0x401389bb0d2e 0x10fa005c0050006) (w 0xf7c5c7842b0b1e 0xf0c34d862907de 0xc00588b3007e 0x6b2012c49f000a))))))))) (q (q (q (q (q (q (q (q (w 0x11941f7868b07be 0xf0c34d86490c52 0x1a84459803f0d46 0xc00586a3004a) (w 0x6e43b94025800a 0x2c4598025004e 0xe0008003000a 0x1603b83bf1261)) (q (w 0x1d843e9400b845e 0x2c02d8988804b 0x1d5c0fb8a7c8083 0x1b0c20886fb0093) (w 0x16c23280410cb2 0x146c01380010006 0x219428485868083 0x11341ef81ab0ec2))) (q (q (w 0x196437d875714fa 0x262400586f90dee 0x4001805b0082 0x19bc2484041804e) (w 0x10402d89890016 0x2e01380010006 0xbe41b1846f06c9 0x1c643e985fb084e)) (q (w 0x10406985fa8083 0x1d841ec87190fa6 0x1bf433587190686 0x402d86cf0456) (w 0x34c23784268083 0xb742fd405186c6 0x104166836500a2 0x1c6400082270456)))) (q (q (q (w 0x16c36786fd0cd6 0x1b3c38c80011286 0x734385404180b6 0x13843e940518dfa) (w 0x49c5cf85fb007a 0x104120839507b2 0x1bf433587190002 0x21ec39a40418e5a)) (q (w 0x1bf436780510082 0x2c38c866b0f6a 0x9c000800300b6 0x1065488b088017) (w 0x122028c08f09dd 0x2c50b40498a36 0x14ac15f839c8017 0x122449182eb0fd2))) (q (q (w 0x2c001802708a6 0xd9417c860680ab 0x1fc01e80e902fa 0x1b2c3be8931173e) (w 0x1b0c49a86510d9a 0x33a02cc51b00b6 0x941a1405f87b2 0x3f2012c3d905ba)) (q (w 0x1c9401285f7009e 0x89c49880a70e22 0x9c46780050456 0x942fc406180ee) (w 0x78c01e8180804b 0x1fc012844d064e 0xd0c467822b044e 0xf405687d480c7))))) (q (q (q (q (w 0x59438a84b50be6 0x3a2032c07f08aa 0xb3401e836502fa 0x1940128063089a) (w 0x24c403f851b0552 0x141158227173e 0x17a012c077119e 0x5f425a852b038a)) (q (w 0xbe4170836504ca 0x233c0308025009e 0x9c2698931014e 0x63402e402580ee) (w 0x13e11583b70ac2 0x262c551855d06f5 0x1762268071041a 0x604165850b10a9))) (q (q (w 0x1fc01e80e902fa 0x1740938125014e 0x17622682270456 0x155c1b285a316ad) (w 0xca419382cd0356 0x17e28d8345068e 0x17c02e84190149 0x1bdc32c86fb089a)) (q (w 0x134c02c80250df2 0x402a80270a36 0x240a012c00b0006 0x22841db854d0ac2) (w 0x10a02cc8cf0456 0x16c3668931014e 0x18412486c480c3 0x10c398406180b6)))) (q (q (q (w 0x148c1a0867c8087 0x18e282828d0fe6 0x214c10b84a709e1 0x15b4010801f04d6) (w 0x10a010c3b7009e 0x29c23284d300c6 0x1403b88cf1262 0x1c3a021c001004e)) (q (w 0x14021806310fa 0x134c01388cf00c2 0xc0058465004a 0x85a002c00100ee) (w 0x233c0104043839e 0x2143dc402180ee 0x49c0388233010e 0x128c39140618246))) (q (q (w 0x9ac00f84f1042e 0x15b408f807f009e 0x20c279401f876e 0x167c09240658102) (w 0x18403288a1003e 0x1a60388232803f 0x184032801f0fa2 0x401386fb051a)) (q (w 0x196437b84650552 0x1c04282805b0d86 0x160018005004a 0x9c366877d00a1) (w 0x194436586d30a0a 0xc02d82a9126a 0x1b601280050002 0xedc0c085630085)))))) (q (q (q (q (q (w 0x3fc46787d1044e 0x184032828d024a 0x13c431383428087 0x153428583270ae2) (w 0x89c07481890302 0x1cac22287d1007a 0x1dc46787210e62 0x1ce4988b9f00fe)) (q (w 0x1c4439280210fa1 0x2e7c03f8077119e 0x113402840219262 0x10e28288cf0086) (w 0x270401e81890fa9 0x115c22a8715096a 0x141414680210086 0x2e7c467807f00e6))) (q (q (w 0x1a2010c0771262 0x19bc021806100ca 0x1be437b86590e02 0x1403680270042) (w 0xc1548001004a 0xd1a002c00b09a6 0x1d2c0318345160a 0x134c23280550c86)) (q (w 0x18b431b86230016 0x14319800300b6 0x15f431e40218002 0x8431d86370c46) (w 0x9600280270c66 0x12ac16685370685 0x2a8c0be820906ca 0x146c28585570b46)))) (q (q (q (w 0xf602f822b044e 0x17c012820b013d 0x2c26980270f2e 0x16c31686370c46) (w 0x8431d80010006 0x15b4463400b800a 0x754277808904d6 0x9c3cb8505051a)) (q (w 0x8431d800b0c86 0x1431186370c5a 0xc02d82a90002 0x11641cb8718800b) (w 0xf7c382400b88ae 0x1b1c32880ff0dbe 0x22cc362805b024a 0x80445d402180b6))) (q (q (w 0x1b1c32883c304ea 0x16c45986c508ca 0x16c3668021004b 0xa7c1328b288043) (w 0x10e0938125014e 0x10c10787590c2d 0x1b2c3be839b0476 0x43678021033e)) (q (w 0x8602d86cd000e 0x49c0588b210bd1 0x16c45980250d8a 0x79c2858180804b) (w 0x3a41328053096e 0x29c03f80ff053e 0x194428d8127024a 0x16c36586cd0d8e))))) (q (q (q (q (w 0x134c01286cb006e 0x16c00086cd0042 0xc0028027000e 0x22cc05e870a8043) (w 0x21bc232828f009e 0x49c092807f0016 0xaa4020886f0e5a 0x4005805b006a)) (q (w 0xcb42b48704804b 0x1c2403d8a850986 0x8bc14581f70652 0x2c28d875714fa) (w 0x8c438540378002 0x9403588b3006e 0xaa400080350016 0x36423283c300b6))) (q (q (w 0x840018005004e 0xa7c01e8854804b 0x29c39687270482 0x16c01a812710de) (w 0x5c42ac40438016 0x1d5c16683650346 0x12fc1f540518002 0x82c02e84ef0956)) (q (w 0x1c9c120805f007a 0x1ac03880510e5a 0x401a800b0086 0x1c28d83c300b6) (w 0x17dc02e85f88087 0x22842a680bd015a 0xb3417c8343064e 0x68c25a803306ca)))) (q (q (q (w 0xa7c4da826507d2 0x104053807f044a 0x40938125119e 0x12b2020c4d30a36) (w 0x82c271846b0976 0xb341a38225041a 0x1bfc1b9839b06ca 0x24041ea83d308f2)) (q (w 0x8401280430082 0x1400383c30002 0x14aa010c0270006 0x1b12012c3650dfe) (w 0x1941194041818e 0x1c4387850500c2 0x49402c87d08087 0x18405b80bd0466))) (q (q (w 0x16c0204051851a 0x13c3e840419166 0xa3c05b80bd023e 0x2c94339868b1172) (w 0x4398870f07de 0x1f42027c6bf08ca 0x1443848043003e 0x226a00fc505051a)) (q (w 0x7a021c15302aa 0x10402780430d7e 0xf0c15480011166 0x84001802708ca) (w 0x1e4174401f800a 0x14010801f1196 0x2a3417440418006 0x104016836f0e1e))))))) (q (q (q (q (q (q (w 0x840028003003e 0x8bc3118048803f 0x18fc049805b0c5a 0x1194000801f0c7a) (w 0x12010c003004e 0x140c25040419166 0x18d40108349103e 0x7c013863d0082)) (q (w 0x7c02086350172 0x72400d893a8043 0x8bc236878d042a 0xd9441d82c88037) (w 0x188c20c801b02fa 0xb3402d862d0c6e 0x14a43d8401b8356 0x18d41f784ef0a06))) (q (q (w 0x29f4166828b0036 0x18b41e1863f0eae 0x8431d879700b6 0x400f80270c7a) (w 0x3200dc003000a 0xbb42dd803116be 0x89411680ed05ee 0x27b418a80250b0a)) (q (w 0x18dc311800700be 0x134c31d805b0c5a 0x88c32140318f46 0xc631d87970062) (w 0x18b431b86230079 0xfbc27787b100b6 0x6c26980310c6a 0x18f4010863b0f2e)))) (q (q (q (w 0xc002801f004e 0x4cc3f740038002 0x16745c185aa800b 0x7e1ed8ace8037) (w 0x6d416a83db0bf5 0x4cc4c48b111376 0x2b54001812f0002 0xff400f8a7c8043)) (q (w 0x7e07981071312 0xc600082430ed5 0xc09980370675 0x262456a80330552) (w 0xd42328031004e 0x400180210eba 0xb34588897c8063 0x1e6406a871d058e))) (q (q (w 0x2a04018403784be 0x840018001006e 0x15640b8877e8063 0x4ac166804d06ca) (w 0x262456a812f1622 0x400180210062 0x7e0018001003e 0x9c05384530071)) (q (w 0x4459803f0256 0xfa018c003003e 0x11da01bc3190e1a 0xc41c587db0156) (w 0x202a018c01f0006 0x4ac0138617012a 0xe63658693030e 0xb542fd8b830bb5))))) (q (q (q (q (w 0xeec108403d9622 0x4cc01e81448083 0x56c0ef403d825e 0x19ec483404381c6) (w 0x102024c1df063a 0xc941668049038e 0xf439c88270706 0xc00080390a6a)) (q (w 0x9c201ec031003e 0x106367876b000a 0x6e09780050035 0x113422e87eb09bd) (w 0x246c09686e90f22 0xb34021812b004e 0x6c4138383064a 0xc000803d0082))) (q (q (w 0x6e018801f0786 0x4cc01380b30021 0x463cc869304e2 0x1e441e9844d03b5) (w 0xdc3cc8a7d025e 0x8bc3ab80270076 0xfc01a801114fa 0x7c28d80010daa)) (q (w 0xc00d87990062 0x6e2a1812a8023 0x4600f80030022 0x2e3c1f6882b0875) (w 0x15ec2208af5045e 0x3cc17886530f4a 0x322018c10d021e 0x3cc00f803b8fb2)))) (q (q (q (w 0xc28d80110062 0x91c36740118002 0x71c0ef40318d8a 0x4ac0be82c10f1a) (w 0x1d5c19282cd06ca 0xcea01ec00114fa 0xc401e812b0196 0xc600880030eba)) (q (w 0x257401ecb8f0ed1 0xc4079810f021a 0xc00f8011000e 0x114c2668028800f) (w 0x840038001004e 0x1c369816f0d9e 0x13343ab82068023 0x29c06684530232))) (q (q (w 0xc000812b004e 0x7e0088021000e 0x1ce41a38ad909cd 0xda014c03f000a) (w 0x1e641178a370266 0x1c7c19280290086 0xc0008011003e 0x6c01083c3000e)) (q (w 0x1912008c0030042 0x1ca4005859d002e 0x2e01a89890e66 0xbc43d28b130ca5) (w 0x434005803b066e 0x400880f3021e 0x17aa005c0070006 0x46001800b000e)))))) (q (q (q (q (q (w 0x265200fc88d0769 0x4117801f048a 0x2c087810d0626 0x1c00180111312) (w 0x1c643358644803f 0x5c079801f0dfa 0x44087810d0626 0x107400180070016)) (q (w 0x44087810d0626 0x1e00380030016 0x162431c8187106d 0x2e00e86ef0ed6) (w 0x1852008c7cf0001 0x17a415c83770522 0x1b2c3be81870f8a 0x194436386930d86))) (q (q (w 0x198c26e85f6802f 0x25242f7401f8e22 0x17842fc402194be 0x7c0c382b705aa) (w 0x77a00fc17b0042 0x125c48883090526 0x27b431782790d4a 0x9c00b801f038e)) (q (w 0x18e405380cd0066 0x2c01384530022 0x2e00380030002 0x16240138af714b5) (w 0x5a40b5865b0c96 0x5e000801d02da 0x1e2c29f84bb109d 0x16da00ec5b90656)))) (q (q (q (w 0x4b400fc5ef07ba 0xfc0fd8431003a 0x5c002802702e6 0xc000800b007e) (w 0x56421f4005800e 0x17942f780c107de 0x4421883a90bbe 0xfc35f802708a6)) (q (w 0x1403e83190daa 0x281a002c0070006 0x2cfc09789590746 0x1994366400b8232) (w 0x218c00e83e70d86 0x4005812d0266 0x2e01380050006 0xfc35f804711bd))) (q (q (w 0x1c26980270016 0xb144ca4005800a 0x30c095400b807e 0xfc22980070022) (w 0xc002802712ca 0x1400189650016 0x143ae8002800b 0x77c0fe89908017)) (q (w 0x13406d800d03ae 0xbb417b812b01aa 0xc00082eb004a 0x1c002802708a6) (w 0x7436240178016 0x15c59f8ac3025a 0xc000800b002e 0x1600180051502))))) (q (q (q (q (w 0x340ae829d05e5 0x181456f81c10dba 0x1184025844906e2 0xdcc1bf842101ae) (w 0x4bc09983d50256 0x422984cd0006 0x19ec4ec81de8017 0xd1416683250a52)) (q (w 0x1184401822d0622 0x422984cd06e6 0xe4211800301ae 0x422984cd0016) (w 0x2540018027000e 0xc4459e4017800a 0x33400b81190072 0xc22984cd0016))) (q (q (w 0x1401380070002 0x5e01184608017 0x2e001800b0255 0x29c01f840f0009) (w 0x6c001812b0016 0x245a005c0050006 0x38200dc0030782 0x211a00ec9230912)) (q (w 0x6c4ca801d1086 0x1c00180df0196 0x2c002802708a6 0x45a002c0030256) (w 0xd54329857b029a 0x1e086810f01e6 0x1c22083e7100d 0x1407980c901e6)))) (q (q (q (w 0x6dc16540078006 0x43c37784270056 0xc06f810d0552 0x474005c007000a) (w 0x6e00280f3004e 0x2c003802d0079 0x3cc087810d0036 0xc72002c003000a)) (q (w 0x1e02d817503de 0x2e00286d90005 0x16c0058011005d 0xc09a802708a6) (w 0x4dc0014011800a 0x196c1ee80148037 0xe4c1128018802b 0x16c0e381d7099e))) (q (q (w 0xbf424b862e8033 0x5400c8007001a 0x2c09b89ed16b2 0x400180050022) (w 0xc09a8137167e 0x2e00186d5000a 0x6c2188135003d 0x16c005803f0006)) (q (w 0x2594001400b800a 0x4d4140400b8016 0xc005803f026e 0x10e2005c00500b6) (w 0x2c0028091004e 0x37442c40118006 0x44001800b01e6 0x44013811c8023)))))))) (q (q (q (q (w 0x172a005c00b01e6 0xeec29a874706d2 0x1762008c05b08ba 0xf3c3a283e3008a) (w 0x16c21c83bb0022 0x16c0008453099a 0x259409b8027026a 0x4600180050016)) (q (w 0x341e983ab03a5 0x16240c383f0801b 0x259422984cd002e 0x2764003800c802b) (w 0x1c00a864a800f 0x16c00189650002 0x44005802716b2 0x63c1e74007800a))) (q (q (w 0x4d421c8011000e 0xc002800b004e 0x110a003c0030daa 0x43c07984611156) (w 0x1f64229826f021a 0xc0008007004e 0x6005800500b6 0x1e02d845f0255)) (q (w 0x1afc21784310601 0x1c013805b007e 0xc002800b0002 0x16c000803f151a) (w 0x24000c0c5000a 0x161ac80008007 0x2003c00f0001 0x195400040098026)))) (q (q (q (w 0xc004835a8017 0x1c2af400d800e 0x2e5a007c0090006 0x29c213401190a2) (w 0x1436d8631024e 0x19c00840058002 0xc000800f0dae 0xe640024011801a)) (q (w 0x2e8406240138002 0x9c37386d7002b 0x12009c0130002 0x431880130022) (w 0x1b5c01386e7002a 0x1ef400040058002 0x2e5421786f28023 0xe8400883750dc6))) (w 0x3c01386e70dae 0x118002 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,194),(1,135),(2,1687710),(3,139),(4,147),(5,35),(6,171),(7,1966286),(8,1687566),(344,101),(395,62265066808017147323080719),(679,1841990940500246534),(778,224307083599897),(1064,132502560841774),(1130,5301813263),(1148,1695939),(1483,107212048482320)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577435 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (w 0x185446a80fb0a9d 0x4cc09785ed0c22 0xac400580050dae 0xc5c03780750002) (w 0xc00386d70022 0x2e5a002c0010012 0x3c002885107ba 0xc00680010dae)) (w 0x111f2 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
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
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h29 h31 h45 h48 h55 h59 h62 h71 h80 h109 h112 h125
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u46 := (R u62 (R u48 (R u45 Z2332 45) 48) 62)
  have u61 := (R u125 Z3124 125)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u64 := (R u63 (R u62 (R u48 Z3267 48) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u45 Z2385 45) 48) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have u44 := (R (R (R u48 (R (R (R Z2458 u16 16) u46 46) u47 47) 48) u64 64) u176 176)
  have u40 := (R (R (R u48 (R (R (R Z2459 u16 16) u46 46) u47 47) 48) u64 64) u176 176)
  have u36 := (R u44 (R u40 (R u34 Z1810 34) 40) 44)
  have u104 := (R u40 Z2011 40)
  have u108 := (R u44 Z2223 44)
  have good : Claims4 f s2577435 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1115 82),(R Z2111 u109 109),Z3940⟩,⟨(R u1 Z420 1),Z1286,Z2665,Z4023⟩,⟨(R Z639 u29 29),Z1437,(R Z2962 u123 123),Z4112⟩,⟨Z924,Z1778,Z3635,Z924⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R Z1180 u71 71) u95 95) u119 119),Z2211,Z3959⟩,⟨Z489,(R u82 Z1331 82),Z2706,Z4045⟩,⟨(R (R (R Z746 u16 16) u47 47) u143 143),(R u125 Z1493 125),(R u44 Z3091 44),Z4149⟩,⟨Z964,(R u45 Z1866 45),Z3793,Z964⟩⟩,⟨⟨(R u65 Z226 65),Z1211,(R (R (R (R (R u45 Z2299 45) u46 46) u47 47) u61 61) u173 173),Z3978⟩,⟨Z532,Z1381,(R u62 Z2762 62),Z4066⟩,⟨(R u80 Z824 80),Z1617,Z3317,(R u80 Z824 80)⟩,⟨(R u82 Z1010 82),(R u98 Z1950 98),Z3900,(R u82 Z1010 82)⟩⟩,⟨⟨Z305,Z1231,(R u98 (R u82 Z2586 82) 98),Z4003⟩,⟨Z558,Z1411,(R (R Z2908 u104 104) u119 119),Z4091⟩,⟨(R u18 Z890 18),(R (R u34 (R Z1729 u2 2) 34) u36 36),Z3498,(R u18 Z890 18)⟩,⟨Z1065,(R u48 (R u40 Z2026 40) 48),Z3921,Z1065⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1130,(R u44 (R u34 Z2119 34) 44),Z3944⟩,⟨(R u1 Z426 1),(R u18 Z1297 18),Z2678,Z4029⟩,⟨Z650,Z1441,(R u62 Z2971 62),Z4119⟩,⟨Z936,Z1790,Z3642,Z936⟩⟩,⟨⟨(R u65 Z129 65),Z1186,(R (R Z2222 u111 111) u123 123),Z3964⟩,⟨Z513,Z1341,(R (R (R Z2721 u55 55) u61 61) u181 181),(R Z4050 u29 29)⟩,⟨(R u80 Z751 80),(R u62 Z1515 62),(R (R (R Z3120 u108 108) u123 123) u128 128),Z4155⟩,⟨(R u18 Z971 18),Z1881,Z3816,(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z239 65),Z1215,(R (R (R Z2378 u109 109) u112 112) u126 126),Z3983⟩,⟨Z543,(R (R Z1392 u95 95) u123 123),Z2783,Z4072⟩,⟨(R (R u80 Z828 80) u112 112),(R u80 Z1644 80),Z3323,(R (R u80 Z828 80) u112 112)⟩,⟨Z1027,(R u40 Z1965 40),Z3905,Z1027⟩⟩,⟨⟨Z310,Z1251,(R (R (R Z2616 u55 55) u59 59) u179 179),Z4008⟩,⟨Z563,Z1421,Z2920,Z4095⟩,⟨(R u82 Z901 82),(R u98 Z1736 98),Z3525,(R u82 Z901 82)⟩,⟨(R u18 Z1077 18),(R u45 Z2065 45),Z3925,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1151 u31 31) u55 55) u151 151),(R u98 Z2151 98),Z3948⟩,⟨(R u65 Z443 65),(R u18 Z1306 18),Z2682,(R Z4034 u29 29)⟩,⟨(R Z666 u109 109),Z1445,Z2995,Z4141⟩,⟨Z949,Z1795,Z3670,Z949⟩⟩,⟨⟨(R Z191 u66 66),Z1192,(R u48 (R u44 Z2230 44) 48),Z3968⟩,⟨Z519,Z1355,(R u125 Z2731 125),(R Z4057 u29 29)⟩,⟨(R u80 Z806 80),Z1528,(R u127 (R u125 Z3163 125) 127),Z4160⟩,⟨(R u18 Z983 18),Z1905,Z3854,(R u18 Z983 18)⟩⟩,⟨⟨Z277,Z1222,Z2537,Z3987⟩,⟨Z547,Z1398,(R Z2804 u126 126),Z4076⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R u1 Z1663 1) 34),Z3328,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1051,(R (R (R Z2006 u71 71) u104 104) u111 111),Z3912,Z1051⟩⟩,⟨⟨Z317,Z1264,(R (R Z2641 u119 119) u123 123),Z4012⟩,⟨(R Z615 u108 108),Z1426,(R (R (R Z2934 u59 59) u61 61) u185 185),Z4099⟩,⟨(R u82 Z907 82),(R u98 (R Z1745 u66 66) 98),Z3560,(R u82 Z907 82)⟩,⟨(R u18 Z1088 18),(R u45 Z2077 45),Z3929,(R u18 Z1088 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1156,Z2170,Z3955⟩,⟨(R u65 Z450 65),(R u82 Z1323 82),Z2696,Z4039⟩,⟨(R (R (R Z695 u16 16) u46 46) u142 142),(R u125 Z1482 125),(R Z3016 u126 126),Z4145⟩,⟨Z960,(R u98 Z1841 98),Z3703,Z960⟩⟩,⟨⟨(R u1 Z207 1),Z1200,(R u48 (R u44 Z2242 44) 48),Z3974⟩,⟨Z528,(R (R (R Z1367 u31 31) u59 59) u155 155),(R u125 Z2746 125),(R Z4061 u29 29)⟩,⟨(R u80 Z814 80),Z1540,(R (R (R u62 (R (R Z3198 u46 46) u61 61) 62) u64 64) u190 190),(R u80 Z814 80)⟩,⟨(R u82 Z999 82),(R u98 Z1936 98),Z3896,(R u82 Z999 82)⟩⟩,⟨⟨Z289,Z1226,(R u34 (R u18 Z2560 18) 34),Z3993⟩,⟨Z554,Z1403,(R (R (R Z2881 u55 55) u64 64) u184 184),Z4081⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 (R u65 Z1689 65) 98),Z3489,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1058,(R u48 (R u40 Z2013 40) 48),Z3916,Z1058⟩⟩,⟨⟨Z323,Z1274,Z2647,Z4019⟩,⟨(R u45 Z622 45),Z1430,(R u125 Z2944 125),Z4108⟩,⟨(R u82 Z914 82),Z1766,Z3604,(R u82 Z914 82)⟩,⟨(R u82 Z1107 82),Z2093,Z3935,(R u82 Z1107 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1120 82),(R Z2115 u109 109),Z3941⟩,⟨(R u1 Z421 1),Z1288,(R Z2670 u36 36),Z4026⟩,⟨Z645,Z1438,Z2965,Z4116⟩,⟨Z926,Z1779,Z3637,Z926⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3961⟩,⟨Z491,(R u82 Z1332 82),Z2707,Z4046⟩,⟨(R (R (R (R Z747 u16 16) u31 31) u47 47) u143 143),(R Z1494 u95 95),(R (R (R Z3093 u59 59) u64 64) u188 188),Z4150⟩,⟨Z966,(R u45 Z1867 45),Z3794,Z966⟩⟩,⟨⟨(R u65 Z227 65),Z1212,(R (R (R (R (R u45 Z2300 45) u46 46) u47 47) u61 61) u173 173),Z3979⟩,⟨Z539,(R Z1388 u95 95),(R u62 Z2767 62),Z4067⟩,⟨(R (R u80 Z825 80) u112 112),(R (R (R (R Z1629 u16 16) u31 31) u64 64) u160 160),Z3318,(R (R u80 Z825 80) u112 112)⟩,⟨(R u82 Z1011 82),Z1958,Z3901,(R u82 Z1011 82)⟩⟩,⟨⟨Z306,Z1234,(R u98 (R u82 Z2587 82) 98),Z4005⟩,⟨Z560,Z1412,(R (R (R Z2909 u104 104) u119 119) u128 128),Z4092⟩,⟨(R u18 Z894 18),(R u98 Z1731 98),Z3517,(R u18 Z894 18)⟩,⟨Z1072,(R u48 (R u40 Z2031 40) 48),Z3922,Z1072⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1132,(R u44 (R u34 Z2131 34) 44),(R Z3945 u29 29)⟩,⟨(R u65 Z434 65),(R u18 Z1299 18),Z2679,Z4030⟩,⟨Z652,Z1442,(R u62 Z2972 62),Z4120⟩,⟨Z937,Z1791,Z3644,Z937⟩⟩,⟨⟨(R u65 Z130 65),Z1187,(R u48 (R u44 Z2224 44) 48),(R Z3965 u29 29)⟩,⟨Z516,Z1343,(R (R (R Z2722 u55 55) u61 61) u181 181),(R Z4052 u29 29)⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R u62 Z1516 62),(R (R (R Z3122 u108 108) u123 123) u128 128),Z4156⟩,⟨(R u18 Z972 18),Z1882,Z3823,(R u18 Z972 18)⟩⟩,⟨⟨(R Z244 u71 71),Z1216,(R (R (R Z2379 u109 109) u112 112) u126 126),Z3984⟩,⟨Z544,(R (R Z1393 u95 95) u123 123),Z2795,Z4073⟩,⟨(R (R u80 Z829 80) u112 112),(R u80 Z1646 80),Z3324,(R (R u80 Z829 80) u112 112)⟩,⟨Z1039,Z1971,Z3906,Z1039⟩⟩,⟨⟨Z314,(R Z1256 u29 29),(R (R (R Z2619 u55 55) u59 59) u179 179),Z4009⟩,⟨Z564,Z1423,Z2922,Z4096⟩,⟨(R u82 Z902 82),(R u98 Z1737 98),Z3546,(R u82 Z902 82)⟩,⟨(R u18 Z1081 18),Z2067,Z3926,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z1153 u31 31) u55 55) u151 151),(R u98 Z2160 98),Z3949⟩,⟨(R u65 Z446 65),(R u82 Z1316 82),Z2690,Z4035⟩,⟨(R Z669 u109 109),Z1446,Z3001,Z4142⟩,⟨Z950,Z1796,Z3691,Z950⟩⟩,⟨⟨Z194,Z1196,(R u44 Z2233 44),Z3969⟩,⟨Z522,(R (R (R Z1363 u31 31) u59 59) u155 155),(R u125 Z2735 125),(R Z4058 u29 29)⟩,⟨(R u80 Z808 80),Z1529,(R u127 (R u125 Z3165 125) 127),Z4162⟩,⟨(R u18 Z985 18),(R u40 (R u34 Z1906 34) 40),Z3866,(R u18 Z985 18)⟩⟩,⟨⟨Z281,Z1223,Z2539,Z3988⟩,⟨Z548,Z1399,Z2859,Z4077⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 (R u1 Z1666 1) 34),Z3385,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1052,(R (R (R (R Z2008 u71 71) u104 104) u111 111) u119 119),Z3913,Z1052⟩⟩,⟨⟨Z318,Z1265,(R (R Z2642 u119 119) u123 123),Z4013⟩,⟨Z618,Z1427,(R (R (R Z2935 u59 59) u61 61) u185 185),Z4100⟩,⟨(R u82 Z909 82),Z1746,Z3561,(R u82 Z909 82)⟩,⟨(R u18 Z1089 18),Z2080,Z3932,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1176 u71 71) u95 95),(R u44 Z2172 44),Z3956⟩,⟨(R u65 Z452 65),(R u82 Z1325 82),Z2697,Z4042⟩,⟨Z722,Z1490,Z3071,Z4146⟩,⟨Z961,Z1852,Z3726,Z961⟩⟩,⟨⟨(R u1 Z211 1),Z1202,(R u44 (R Z2247 u36 36) 44),Z3975⟩,⟨Z529,Z1369,Z2753,(R Z4062 u29 29)⟩,⟨(R u80 Z815 80),(R Z1551 u126 126),(R (R (R u62 (R Z3199 u61 61) 62) u64 64) u190 190),(R u80 Z815 80)⟩,⟨(R u82 Z1000 82),(R u98 Z1937 98),Z3897,(R u82 Z1000 82)⟩⟩,⟨⟨(R Z295 u66 66),Z1227,(R u34 (R u18 Z2561 18) 34),Z3994⟩,⟨Z555,Z1404,Z2898,Z4082⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 (R u65 Z1692 65) 98),Z3493,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1059,(R u48 (R u40 Z2019 40) 48),Z3918,Z1059⟩⟩,⟨⟨(R (R Z402 u71 71) u104 104),Z1277,Z2652,Z4020⟩,⟨(R u45 Z625 45),Z1432,(R u125 Z2945 125),Z4109⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z1768 u36 36),Z3613,(R u82 (R Z916 u66 66) 82)⟩,⟨(R u82 Z1109 82),Z2094,Z3936,(R u82 Z1109 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1126,(R Z2116 u109 109),Z3942⟩,⟨(R u1 Z423 1),(R u18 Z1290 18),(R Z2671 u36 36),Z4027⟩,⟨Z646,Z1439,(R u62 Z2966 62),Z4117⟩,⟨Z934,Z1780,Z3639,Z934⟩⟩,⟨⟨(R u65 Z118 65),Z1182,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3962⟩,⟨Z497,(R u82 Z1334 82),Z2710,Z4047⟩,⟨(R (R (R (R Z748 u16 16) u31 31) u47 47) u143 143),Z1500,(R (R (R Z3118 u108 108) u123 123) u128 128),Z4153⟩,⟨Z967,(R u45 Z1872 45),Z3799,Z967⟩⟩,⟨⟨(R u65 Z237 65),Z1213,(R (R (R (R u45 Z2302 45) u47 47) u61 61) u173 173),Z3981⟩,⟨Z541,(R (R Z1389 u95 95) u123 123),(R u62 Z2768 62),Z4068⟩,⟨(R (R u80 Z826 80) u112 112),(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),Z3319,(R (R u80 Z826 80) u112 112)⟩,⟨(R u82 Z1012 82),(R u40 Z1959 40),(R Z3902 u29 29),(R u82 Z1012 82)⟩⟩,⟨⟨Z308,Z1235,Z2594,Z4006⟩,⟨Z561,Z1413,(R (R (R Z2910 u104 104) u119 119) u128 128),Z4093⟩,⟨(R u18 Z898 18),(R u98 Z1732 98),Z3521,(R u18 Z898 18)⟩,⟨Z1074,(R u40 (R Z2034 u36 36) 40),Z3923,Z1074⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1135,(R u44 (R u34 Z2132 34) 44),Z3946⟩,⟨(R u65 Z440 65),(R u18 Z1302 18),Z2680,Z4031⟩,⟨Z656,Z1443,Z2989,Z4121⟩,⟨Z941,Z1792,Z3651,Z941⟩⟩,⟨⟨Z172,Z1190,(R u44 Z2226 44),Z3966⟩,⟨Z517,Z1344,(R (R (R Z2724 u55 55) u61 61) u181 181),(R Z4053 u29 29)⟩,⟨(R u80 Z804 80),(R Z1521 u29 29),(R (R Z3123 u108 108) u128 128),Z4158⟩,⟨(R u18 Z974 18),Z1894,Z3848,(R u18 Z974 18)⟩⟩,⟨⟨Z275,Z1217,Z2499,(R Z3985 u29 29)⟩,⟨Z545,Z1394,(R Z2800 u126 126),Z4074⟩,⟨Z830,(R u80 Z1649 80),Z3325,Z830⟩,⟨(R Z1044 u29 29),(R (R (R Z1984 u47 47) u55 55) u167 167),Z3907,(R Z1044 u29 29)⟩⟩,⟨⟨Z315,(R Z1260 u29 29),(R (R (R Z2620 u55 55) u59 59) u179 179),Z4010⟩,⟨Z565,Z1424,Z2932,Z4097⟩,⟨(R u82 Z903 82),(R u98 Z1739 98),Z3553,(R u82 Z903 82)⟩,⟨(R u18 Z1083 18),(R u45 Z2070 45),Z3927,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R (R Z1154 u31 31) u55 55) u151 151),(R u98 Z2163 98),Z3950⟩,⟨(R u65 Z447 65),(R u82 Z1319 82),Z2691,Z4037⟩,⟨Z671,Z1478,Z3007,Z4143⟩,⟨Z951,(R u98 Z1828 98),Z3692,Z951⟩⟩,⟨⟨(R u1 Z205 1),Z1197,(R u48 (R u44 Z2235 44) 48),Z3970⟩,⟨Z524,(R (R (R Z1364 u31 31) u59 59) u155 155),Z2736,(R Z4059 u29 29)⟩,⟨(R u80 Z809 80),Z1532,(R (R u125 (R Z3175 u109 109) 125) u126 126),Z4163⟩,⟨(R u82 Z997 82),(R u40 (R u34 Z1917 34) 40),Z3868,(R u82 Z997 82)⟩⟩,⟨⟨Z282,Z1224,(R u34 (R u18 Z2551 18) 34),Z3990⟩,⟨Z550,Z1400,(R u40 Z2875 40),Z4079⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 (R u1 Z1668 1) 34),Z3445,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1053,(R (R (R (R Z2009 u71 71) u104 104) u111 111) u119 119),Z3914,Z1053⟩⟩,⟨⟨Z319,Z1267,(R (R Z2645 u119 119) u123 123),Z4014⟩,⟨Z619,Z1428,(R (R (R Z2938 u59 59) u61 61) u185 185),Z4103⟩,⟨(R u82 Z910 82),Z1763,Z3582,(R u82 Z910 82)⟩,⟨(R u18 Z1094 18),(R u45 Z2083 45),Z3933,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1177 u95 95) u119 119),(R u44 Z2174 44),Z3957⟩,⟨Z455,(R u82 Z1328 82),Z2699,Z4043⟩,⟨Z724,(R u125 Z1491 125),(R u44 Z3085 44),Z4147⟩,⟨Z962,(R u45 Z1854 45),Z3756,Z962⟩⟩,⟨⟨(R u1 Z212 1),Z1205,(R u45 Z2294 45),Z3976⟩,⟨Z530,Z1370,(R u62 Z2755 62),(R Z4063 u29 29)⟩,⟨(R u80 Z817 80),(R Z1552 u126 126),(R (R (R u62 (R (R Z3200 u46 46) u61 61) 62) u64 64) u190 190),(R u80 Z817 80)⟩,⟨(R u82 Z1007 82),(R u98 Z1938 98),Z3898,(R u82 Z1007 82)⟩⟩,⟨⟨(R Z298 u66 66),Z1228,(R u98 (R u82 Z2577 82) 98),Z3995⟩,⟨Z556,Z1406,(R (R (R Z2906 u104 104) u119 119) u128 128),Z4089⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 (R u65 Z1694 65) 98),Z3495,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1063,(R u48 (R u40 Z2020 40) 48),Z3919,Z1063⟩⟩,⟨⟨Z406,Z1282,Z2654,Z4021⟩,⟨(R u45 Z631 45),Z1433,(R u125 Z2956 125),Z4110⟩,⟨Z917,(R Z1769 u36 36),Z3632,Z917⟩,⟨(R u82 Z1113 82),Z2100,Z3937,(R u82 Z1113 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1129,Z2117,Z3943⟩,⟨(R u1 Z424 1),(R u18 Z1293 18),(R Z2673 u36 36),Z4028⟩,⟨Z647,Z1440,Z2969,Z4118⟩,⟨Z935,Z1789,Z3641,Z935⟩⟩,⟨⟨(R u65 Z128 65),Z1184,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3963⟩,⟨Z512,Z1337,Z2719,Z4048⟩,⟨(R (R (R (R Z749 u16 16) u31 31) u47 47) u143 143),(R u62 Z1513 62),(R (R Z3119 u123 123) u128 128),Z4154⟩,⟨Z970,Z1875,Z3800,Z970⟩⟩,⟨⟨(R u65 Z238 65),Z1214,(R (R (R Z2376 u109 109) u112 112) u126 126),Z3982⟩,⟨Z542,(R (R Z1390 u95 95) u123 123),Z2776,Z4071⟩,⟨(R (R u80 Z827 80) u112 112),(R (R (R (R Z1631 u16 16) u31 31) u64 64) u160 160),Z3321,(R (R u80 Z827 80) u112 112)⟩,⟨Z1023,(R u40 Z1962 40),Z3903,Z1023⟩⟩,⟨⟨Z309,Z1239,(R (R (R Z2615 u55 55) u59 59) u179 179),Z4007⟩,⟨Z562,Z1418,Z2912,Z4094⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1735 98),Z3524,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1076,Z2064,(R Z3924 u29 29),Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1141,(R u98 Z2148 98),Z3947⟩,⟨(R u65 Z441 65),(R u18 Z1303 18),Z2681,Z4032⟩,⟨Z658,Z1444,Z2994,Z4122⟩,⟨Z948,Z1794,Z3661,Z948⟩⟩,⟨⟨(R Z190 u66 66),Z1191,(R u48 (R u44 Z2229 44) 48),Z3967⟩,⟨Z518,Z1349,(R (R (R Z2726 u55 55) u61 61) u181 181),(R Z4054 u29 29)⟩,⟨(R u80 Z805 80),Z1527,(R u127 (R u125 Z3161 125) 127),Z4159⟩,⟨(R u18 Z981 18),(R Z1903 u109 109),Z3849,(R u18 Z981 18)⟩⟩,⟨⟨Z276,Z1218,Z2511,(R Z3986 u29 29)⟩,⟨Z546,Z1395,(R Z2801 u126 126),Z4075⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1654 u95 95) u128 128),Z3327,(R u18 (R u1 Z833 1) 18)⟩,⟨(R Z1048 u29 29),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3910,(R Z1048 u29 29)⟩⟩,⟨⟨Z316,Z1262,Z2630,Z4011⟩,⟨(R u44 Z575 44),Z1425,(R (R (R Z2933 u59 59) u61 61) u185 185),Z4098⟩,⟨(R u82 Z906 82),(R u98 Z1742 98),Z3559,(R u82 Z906 82)⟩,⟨(R u18 Z1087 18),(R u45 Z2076 45),Z3928,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z1155 u31 31) u55 55) u151 151),(R Z2166 u108 108),Z3953⟩,⟨(R u65 Z449 65),(R u82 Z1322 82),Z2693,Z4038⟩,⟨(R (R (R Z694 u16 16) u46 46) u142 142),(R u125 Z1480 125),(R Z3012 u126 126),Z4144⟩,⟨Z952,(R u98 Z1829 98),Z3697,Z952⟩⟩,⟨⟨(R u1 Z206 1),Z1199,(R u48 (R u44 Z2236 44) 48),Z3973⟩,⟨Z525,(R (R (R Z1366 u31 31) u59 59) u155 155),(R u125 Z2744 125),(R Z4060 u29 29)⟩,⟨(R u80 Z811 80),Z1534,(R u62 Z3195 62),Z4165⟩,⟨(R u82 Z998 82),(R u40 (R u34 Z1918 34) 40),Z3895,(R u82 Z998 82)⟩⟩,⟨⟨Z287,Z1225,(R u34 (R u18 Z2557 18) 34),Z3992⟩,⟨Z551,Z1401,(R u40 Z2878 40),Z4080⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 (R u1 Z1669 1) 34),Z3488,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1057,(R (R (R Z2010 u71 71) u111 111) u119 119),Z3915,Z1057⟩⟩,⟨⟨Z320,Z1273,(R (R Z2646 u119 119) u123 123),(R Z4018 u29 29)⟩,⟨Z620,Z1429,(R u125 Z2943 125),Z4106⟩,⟨(R u82 Z912 82),Z1765,Z3585,(R u82 Z912 82)⟩,⟨(R u82 Z1103 82),Z2088,Z3934,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z1179 u71 71) u95 95) u119 119),(R (R (R Z2196 u47 47) u59 59) u171 171),Z3958⟩,⟨Z488,(R u82 Z1329 82),Z2700,Z4044⟩,⟨Z735,(R u125 Z1492 125),(R u44 Z3087 44),Z4148⟩,⟨Z963,(R u45 Z1860 45),Z3773,Z963⟩⟩,⟨⟨(R u1 Z213 1),Z1210,(R (R (R (R (R u45 Z2297 45) u46 46) u47 47) u61 61) u173 173),Z3977⟩,⟨Z531,Z1375,(R u62 Z2761 62),Z4065⟩,⟨(R u80 Z820 80),Z1606,(R (R (R u62 (R (R Z3201 u46 46) u61 61) 62) u64 64) u190 190),(R u80 Z820 80)⟩,⟨(R u82 Z1009 82),(R u98 Z1948 98),Z3899,(R u82 Z1009 82)⟩⟩,⟨⟨Z302,Z1229,(R u98 (R u82 Z2583 82) 98),Z3996⟩,⟨Z557,Z1407,(R (R Z2907 u119 119) u128 128),Z4090⟩,⟨(R u18 Z885 18),(R u98 (R u65 Z1695 65) 98),Z3496,(R u18 Z885 18)⟩,⟨Z1064,(R u48 (R u40 Z2025 40) 48),Z3920,Z1064⟩⟩,⟨⟨(R u1 Z417 1),Z1285,Z2656,Z4022⟩,⟨(R u45 Z633 45),Z1436,(R u125 Z2957 125),Z4111⟩,⟨Z922,Z1777,Z3633,Z922⟩,⟨(R u82 Z1114 82),Z2106,Z3938,(R u82 Z1114 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
