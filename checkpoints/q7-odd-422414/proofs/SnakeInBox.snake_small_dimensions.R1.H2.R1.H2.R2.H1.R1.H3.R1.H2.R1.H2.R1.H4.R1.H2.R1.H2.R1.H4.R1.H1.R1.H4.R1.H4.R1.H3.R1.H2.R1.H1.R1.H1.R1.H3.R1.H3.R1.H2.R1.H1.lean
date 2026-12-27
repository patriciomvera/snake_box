import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2577808 : Store4 := (node (node (node (node (node (lf 155659) (lf 279253966913945638) (lf 106994141370980030466244642) (lf 1876131)) (node (lf 14161436819) (lf 106115557073053) (lf 132507057856689) (lf 1597518)) (node (lf 1368227) (lf 129207314768011) (lf 1056881) (lf 133057014022256)) (node (lf 15906349229) (lf 66526426882121) (lf 100065759117336) (lf 15906349229))) (node (node (lf 10134610055) (lf 66524816023607) (lf 495453140528185382) (lf 123156980039726)) (node (lf 118207768879239) (lf 576496490592567352) (lf 16309313747) (lf 14630469710)) (node (lf 56628540153895) (lf 4058707078566841466894) (lf 3326245) (lf 56628540153895)) (node (lf 26941189365777) (lf 136904298930329) (lf 95667980976156) (lf 26941189365777))) (node (node (lf 13624270987) (lf 106115288604825) (lf 130307900334251) (lf 12214640694)) (node (lf 102814874558611) (lf 1646787) (lf 1990839) (lf 133055269191766)) (node (lf 12416524455) (lf 1080978823225868432) (lf 3318163) (lf 12416524455)) (node (lf 132504104607917) (lf 6241869853) (lf 1335326) (lf 132504104607917))) (node (node (lf 95667176464522) (lf 103366643826842) (lf 1080994217999302828) (lf 133053390143546)) (node (lf 8117414155484147122316) (lf 7047028807) (lf 8657936445) (lf 835685)) (node (lf 129205167055019) (lf 14295916693) (lf 102264245534736) (lf 129205167055019)) (node (lf 133603213631667) (lf 6376087583) (lf 16241279006) (lf 133603213631667)))) (node (node (node (lf 1335431) (lf 101717107957927) (lf 860261) (lf 16107462768)) (node (lf 954848893111279762) (lf 4362592315) (lf 132506990739632) (lf 15033172035)) (node (lf 10773348927599370633250) (lf 7315628109) (lf 8658034785) (lf 10773348927599370633250)) (node (lf 4058562945784431853582) (lf 53332287234073) (lf 10201186328) (lf 4058562945784431853582))) (node (node (lf 13356032135) (lf 66524279119897) (lf 62129454243881) (lf 128654538260526)) (node (lf 963870386017198226) (lf 12953559217) (lf 1099011914909499570) (lf 835662)) (node (lf 96218610196615) (lf 44535523123217) (lf 3277107) (lf 96218610196615)) (node (lf 62125695672337) (lf 423388948615282714) (lf 13087506460) (lf 62125695672337))) (node (node (lf 15944059559947) (lf 9150449853405299277976) (lf 129758144315562) (lf 131953610063926)) (node (lf 120409073885339) (lf 1745101) (lf 576527280542384216) (lf 14630568026)) (node (lf 15637881001) (lf 50033618214931) (lf 3309929) (lf 15637881001)) (node (lf 132504104607889) (lf 6241755165) (lf 12885426206) (lf 132504104607889))) (node (node (lf 360314359609655304) (lf 4362575931) (lf 7584210991) (lf 12885540928)) (node (lf 15100780697) (lf 15638077641) (lf 70376529690684) (lf 16108003440)) (node (lf 8633859947400709554314) (lf 9003002018649834406036) (lf 117657408552976) (lf 8633859947400709554314)) (node (lf 1482805) (lf 1843297) (lf 12214255651) (lf 1482805)))) (node (node (node (lf 1597579) (lf 12282388647) (lf 1941733) (lf 100067235512366)) (node (lf 47830836387863) (lf 4228341815) (lf 1990771) (lf 15705071722)) (node (lf 1482921) (lf 13758980237) (lf 3162371) (lf 1482921)) (node (lf 97318524510351) (lf 123709622509769) (lf 15369175064) (lf 97318524510351))) (node (node (lf 900812294115631238) (lf 106115288719541) (lf 136905372803273) (lf 102266795671606)) (node (lf 396347555212066824) (lf 614467) (lf 8121131061) (lf 16643981390)) (node (lf 783718705347707014) (lf 62127843418129) (lf 3195205) (lf 783718705347707014)) (node (lf 97318524526737) (lf 121510733373595) (lf 123155772080156) (lf 97318524526737))) (node (node (lf 1171471) (lf 279256166205571098) (lf 7584194637) (lf 13087752250)) (node (lf 981870491076804746) (lf 56630151028807) (lf 16712114409) (lf 136354072559706)) (node (lf 58827831894059) (lf 120410953392339) (lf 3252619) (lf 58827831894059)) (node (lf 32439284441139) (lf 123709890928797) (lf 14362001438) (lf 32439284441139))) (node (node (lf 5570453523) (lf 4094009373) (lf 7449927727) (lf 12885729344)) (node (lf 15101075609) (lf 8560262142083443769480) (lf 1056879) (lf 16644874360)) (node (lf 7315234859) (lf 423386749323493398) (lf 9664512016) (lf 7315234859)) (node (lf 12148170901) (lf 576514084792107088) (lf 12886237248) (lf 12148170901)))) (node (node (node (lf 1105927) (lf 35737953558581) (lf 56631493189671) (lf 13087653934)) (node (lf 47832447049751) (lf 4228309023) (lf 63779392733234) (lf 16241942642)) (node (lf 1876149) (lf 61028331806791) (lf 3195173) (lf 1876149)) (node (lf 96768768688270) (lf 123709622493337) (lf 133051108442136) (lf 96768768688270))) (node (node (lf 5033517067) (lf 136902151184567) (lf 1925227) (lf 12214452278)) (node (lf 32437673631771) (lf 1663171) (lf 2040051) (lf 15369683030)) (node (lf 7046766631) (lf 132505178579089) (lf 3342661) (lf 7046766631)) (node (lf 132503030849705) (lf 120410617757850) (lf 131951865233436) (lf 132503030849705))) (node (node (lf 43433863667727) (lf 103916399583387) (lf 132507057873069) (lf 123157785346106)) (node (lf 270231922305826828) (lf 56630151012359) (lf 8658002029) (lf 128657893703776)) (node (lf 102816082665643) (lf 1744981) (lf 9663922192) (lf 102816082665643)) (node (lf 92487031319405306755432466) (lf 6510338127) (lf 1875998) (lf 92487031319405306755432466))) (node (node (lf 12013723795) (lf 106115557187741) (lf 4722875450107926216752) (lf 131954281152576)) (node (lf 319523) (lf 50033081278475) (lf 909375) (lf 16643981414)) (node (lf 12684992683) (lf 1777753) (lf 85772107743256) (lf 12684992683)) (node (lf 12685058197) (lf 15101272273) (lf 14362001443) (lf 12685058197))))) (node (node (node (node (lf 9518817198302440800262) (lf 279253966913945622) (lf 1053967672365564066) (lf 1335398)) (node (lf 1220629) (lf 864795044787683500) (lf 132507057660081) (lf 14362001475)) (node (lf 1400995) (lf 981896882577490058) (lf 1056865) (lf 136355548954736)) (node (lf 1433647) (lf 48934106505241) (lf 102264782405656) (lf 1433647))) (node (node (lf 11208351879) (lf 31339772715033) (lf 495452590436827174) (lf 11677769774)) (node (lf 118209782145171) (lf 576496490592567344) (lf 16309313715) (lf 15033172046)) (node (lf 56628540203047) (lf 4058707078016750108686) (lf 3244331) (lf 56628540203047)) (node (lf 26941189333009) (lf 136903761928345) (lf 100066027552796) (lf 26941189333009))) (node (node (lf 11476885643) (lf 136902151184553) (lf 130307900137643) (lf 15369420854)) (node (lf 120407060603027) (lf 1679555) (lf 1761463) (lf 136353804124246)) (node (lf 15637749927) (lf 1728595) (lf 3162467) (lf 15637749927)) (node (lf 132503030833297) (lf 6510321741) (lf 11677319198) (lf 132503030833297))) (node (node (lf 95667176464518) (lf 103366643761306) (lf 7584211051) (lf 136351925076026)) (node (lf 34636696870935) (lf 5973352521) (lf 7852499005) (lf 1876070)) (node (lf 129204361715851) (lf 16443449557) (lf 105562780467216) (lf 129204361715851)) (node (lf 133603213598867) (lf 6376054863) (lf 16643981342) (lf 133603213598867)))) (node (node (node (lf 1597575) (lf 12416639155) (lf 893029) (lf 16241680498)) (node (lf 954862087250813074) (lf 4362592311) (lf 132506990543024) (lf 15033983072)) (node (lf 1384611) (lf 14027432139) (lf 8658034753) (lf 1384611)) (node (lf 4058562945784431820814) (lf 66526963769369) (lf 117657945423896) (lf 4058562945784431820814))) (node (node (lf 7305658333200028598407) (lf 66524816023593) (lf 66528037642281) (lf 131953073193006)) (node (lf 963870386017198214) (lf 12953526449) (lf 2007157) (lf 15704342606)) (node (lf 100616656707719) (lf 62128917192783) (lf 3309885) (lf 100616656707719)) (node (lf 62126769446929) (lf 423388948615217178) (lf 10469621788) (lf 62126769446929))) (node (node (lf 24740957921293) (lf 1531963) (lf 129207784521898) (lf 133053121708086)) (node (lf 120409073868947) (lf 1876173) (lf 576527280542384184) (lf 128657491050586)) (node (lf 8560118009301034123400) (lf 63227757748243) (lf 3342697) (lf 8560118009301034123400)) (node (lf 8855234388183685070992) (lf 123709890978005) (lf 548894) (lf 8855234388183685070992))) (node (node (lf 11879456911) (lf 4094124061) (lf 7449960551) (lf 117660629778496)) (node (lf 12953297041) (lf 14027399305) (lf 70376529559612) (lf 16241279077)) (node (lf 8633913990596238000266) (lf 1761367) (lf 119856431841296) (lf 8633913990596238000266)) (node (lf 3825639475) (lf 576514084926357592) (lf 12215148598) (lf 3825639475)))) (node (node (node (lf 1335443) (lf 12282290327) (lf 2007269) (lf 102266258800686)) (node (lf 47832447000599) (lf 4228341807) (lf 64329148555315) (lf 16107044931)) (node (lf 1876137) (lf 14832771277) (lf 3285391) (lf 1876137)) (node (lf 97318524477583) (lf 136904298930391) (lf 10201382936) (lf 97318524477583))) (node (node (lf 900812294652559497) (lf 101717107974297) (lf 136905372803241) (lf 105565330604086)) (node (lf 7969822186296669536392) (lf 680003) (lf 136905641074869) (lf 119861129461846)) (node (lf 819747502366670982) (lf 62127843385361) (lf 3227973) (lf 819747502366670982)) (node (lf 132503030849709) (lf 120960977617098) (lf 15369207836) (lf 132503030849709))) (node (node (lf 25840603766799) (lf 279255615845777434) (lf 7584194605) (lf 12482887738)) (node (lf 1286173) (lf 56630687899719) (lf 16712016089) (lf 15033213024)) (node (lf 90067113590792198824411146) (lf 133605361377491) (lf 3187075) (lf 90067113590792198824411146)) (node (lf 32439284424723) (lf 995415378645057692) (lf 14630469662) (lf 32439284424723))) (node (node (lf 10134659219) (lf 95507501207548606221221916) (lf 7449731119) (lf 15369502784)) (node (lf 15101075601) (lf 1663051) (lf 1056863) (lf 15704342630)) (node (lf 4094042157) (lf 423386199232135190) (lf 131951059927056) (lf 4094042157)) (node (lf 16443154611) (lf 123709890961617) (lf 1597603) (lf 16443154611)))) (node (node (node (lf 9597689991) (lf 31339772813337) (lf 61029808136231) (lf 11677581358)) (node (lf 100615582834835) (lf 4228243487) (lf 63779392602162) (lf 16643981379)) (node (lf 1026919682631073954) (lf 61028197556295) (lf 3227941) (lf 1026919682631073954)) (node (lf 96768768655502) (lf 136903762026649) (lf 136349643374616) (lf 96768768655502))) (node (node (lf 13624254603) (lf 101717107875993) (lf 495455339820105770) (lf 117659958689846)) (node (lf 50029859676187) (lf 1728707) (lf 2040023) (lf 14362132566)) (node (lf 3825606697) (lf 132506252353737) (lf 3162443) (lf 3825606697)) (node (lf 106114751783057) (lf 1810525) (lf 133051376877596) (lf 106114751783057))) (node (node (lf 96216999387275) (lf 102816351084699) (lf 132507057627309) (lf 15369453626)) (node (lf 414364153013288980) (lf 117661167575234) (lf 8658002013) (lf 131956428636256)) (node (lf 129204361732267) (lf 5973385299) (lf 10939924496) (lf 129204361732267)) (node (lf 102816619602099) (lf 6510338079) (lf 835614) (lf 102816619602099))) (node (node (lf 14161207443) (lf 103916399665309) (lf 4722875450107926020144) (lf 133053792796736)) (node (lf 352291) (lf 58829174300683) (lf 778303) (lf 131957099724906)) (node (lf 15906218155) (lf 48934106603545) (lf 10200793112) (lf 15906218155)) (node (lf 16443220149) (lf 123709823844560) (lf 14362632278) (lf 16443220149))))) (node (node (node (node (lf 1138823) (lf 279253966913847318) (lf 1089996469384528034) (lf 15704809578)) (node (lf 15944596496403) (lf 851282596235411612) (lf 132506789224625) (lf 14362894422)) (node (lf 1466531) (lf 1053954476615417994) (lf 1056833) (lf 136355683172466)) (node (lf 61026184060967) (lf 66526426882073) (lf 105563317338136) (lf 61026184060967))) (node (node (lf 13355835527) (lf 66524279136281) (lf 1908841) (lf 15369355310)) (node (lf 819738705199775878) (lf 576496490592534576) (lf 16309182643) (lf 827470)) (node (lf 56628003266567) (lf 1712209) (lf 3326251) (lf 56628003266567)) (node (lf 35737416622097) (lf 1794139) (lf 102265050841116) (lf 35737416622097))) (node (node (lf 13624369291) (lf 136902151184537) (lf 129758144512202) (lf 12214648886)) (node (lf 102814874558603) (lf 1679561) (lf 136355683942582) (lf 123159932829786)) (node (lf 12416589993) (lf 50033618231379) (lf 3342691) (lf 12416589993)) (node (lf 132504104607913) (lf 6510321693) (lf 12214255646) (lf 132504104607913))) (node (node (lf 1187857) (lf 102816283967642) (lf 7584211047) (lf 12885450816)) (node (lf 10537345169) (lf 14027399367) (lf 7315628093) (lf 15705350250)) (node (lf 129205167022219) (lf 14564368533) (lf 13087408144) (lf 129205167022219)) (node (lf 8929043885775664726162) (lf 6376054815) (lf 11677319203) (lf 8929043885775664726162)))) (node (node (node (lf 1204363) (lf 101717107859607) (lf 1876195) (lf 16643981347)) (node (lf 1237015) (lf 4362592303) (lf 132506722107568) (lf 1876163)) (node (lf 1482915) (lf 14832738507) (lf 8657969249) (lf 1482915)) (node (lf 4058562945234340462606) (lf 66526426767385) (lf 119856968712216) (lf 4058562945234340462606))) (node (node (lf 22541666230281) (lf 66524816023577) (lf 108807751456828358694338600) (lf 133052584837166)) (node (lf 1253401) (lf 106115490054320) (lf 8121131123) (lf 16107044942)) (node (lf 100617059360903) (lf 53331750412305) (lf 3350935) (lf 100617059360903)) (node (lf 91882494582086001678942224) (lf 423388398255423514) (lf 117658213859356) (lf 91882494582086001678942224))) (node (node (lf 42333143965709) (lf 279256166205636650) (lf 1941613) (lf 136351656640566)) (node (lf 120409073868939) (lf 1026937276964864194) (lf 576527280542253112) (lf 131956025983066)) (node (lf 1400875) (lf 63228026183699) (lf 3244397) (lf 1400875)) (node (lf 8855301943827363070096) (lf 123709890977997) (lf 1597470) (lf 8855301943827363070096))) (node (node (lf 14026940559) (lf 4362575901) (lf 7449960527) (lf 119859653066816)) (node (lf 15101075613) (lf 15638143177) (lf 70375992688700) (lf 16242221170)) (node (lf 3288703019) (lf 423386749323591750) (lf 123154966773776) (lf 3288703019)) (node (lf 12416622771) (lf 576514084926357584) (lf 12483584058) (lf 12416622771)))) (node (node (node (lf 1597587) (lf 828762948696850582) (lf 57731273482311) (lf 105564793733166)) (node (lf 47830836371475) (lf 4228341791) (lf 63228563054643) (lf 16107724912)) (node (lf 1482925) (lf 15906513101) (lf 3350935) (lf 1482925)) (node (lf 792729753094504590) (lf 123709622509721) (lf 128653061865496) (lf 792729753094504590))) (node (node (lf 2885902347) (lf 106115288719529) (lf 132506789159081) (lf 12214362166)) (node (lf 1269787) (lf 811075) (lf 1117027414004498644) (lf 123159664394326)) (node (lf 1384489) (lf 62128917192721) (lf 3260741) (lf 1384489)) (node (lf 106114751783081) (lf 120960977617050) (lf 10469818396) (lf 106114751783081))) (node (node (lf 43432789811215) (lf 103916399648939) (lf 110016382146554406048989228) (lf 117660227125306)) (node (lf 51131384569877) (lf 56630687948871) (lf 16712016057) (lf 15369764960)) (node (lf 90068884478223274941366282) (lf 120410953375891) (lf 3219847) (lf 90068884478223274941366282)) (node (lf 63225878470707) (lf 6510338139) (lf 15033171998) (lf 63225878470707))) (node (node (lf 12013707411) (lf 106115557187765) (lf 1974385) (lf 12885737536)) (node (lf 105563586494608) (lf 50033081294923) (lf 1056831) (lf 16107044966)) (node (lf 7315267629) (lf 14564384979) (lf 133050571571216) (lf 7315267629)) (node (lf 12685090997) (lf 15101305049) (lf 639011) (lf 12685090997)))) (node (node (node (lf 11208302727) (lf 35737953558569) (lf 495453140528414790) (lf 117659421818926)) (node (lf 118207768879251) (lf 1581121) (lf 63228495937586) (lf 16644595832)) (node (lf 1368103) (lf 4058707078566841499718) (lf 3260709) (lf 1368103)) (node (lf 96218677297294) (lf 136904298930377) (lf 10469228572) (lf 96218677297294))) (node (node (lf 10403045515) (lf 106115288703129) (lf 495455339819909162) (lf 119858981978166)) (node (lf 50031738724379) (lf 1859779) (lf 2039991) (lf 128657222615126)) (node (lf 7046897705) (lf 132506252353681) (lf 3244363) (lf 7046897705)) (node (lf 132504104607919) (lf 6510321755) (lf 136349911810076) (lf 132504104607919))) (node (node (lf 96216999387271) (lf 846779546229620890) (lf 1080994218402152620) (lf 12483084346)) (node (lf 414364153013288972) (lf 109964519030918) (lf 8658001981) (lf 133055940280416)) (node (lf 129205167038635) (lf 14832804051) (lf 95667175669776) (lf 129205167038635)) (node (lf 133603213615283) (lf 6376087639) (lf 15704342558) (lf 133603213615283))) (node (node (lf 12013756563) (lf 103916399599773) (lf 4722875450107657584688) (lf 136352327729216)) (node (lf 417827) (lf 99740291233316286277107722) (lf 70376126922814) (lf 133056611369066)) (node (lf 12685025453) (lf 66526963769431) (lf 10939990040) (lf 12685025453)) (node (lf 9002857885867424759956) (lf 1859683) (lf 14631067738) (lf 9002857885867424759956))))) (node (node (node (node (lf 1204359) (lf 279253416822489110) (lf 827491) (lf 16107044899)) (node (lf 29139004497941) (lf 864795044384964764) (lf 132506990739664) (lf 14631329882)) (node (lf 1859747) (lf 5436448843) (lf 8658034801) (lf 1859747)) (node (lf 4058562945784431853606) (lf 53332287332377) (lf 13087473688) (lf 4058562945784431853606))) (node (node (lf 11208417415) (lf 66524816023605) (lf 66528037642343) (lf 11677777966)) (node (lf 963853893275631750) (lf 12953559225) (lf 133605898215603) (lf 1876046)) (node (lf 100617059377319) (lf 44535523155985) (lf 3211569) (lf 100617059377319)) (node (lf 62125695688721) (lf 423388948615282762) (lf 105563585773596) (lf 62125695688721))) (node (node (lf 13624500363) (lf 9150418326558640242840) (lf 129758144512170) (lf 128655075131446)) (node (lf 120407060603019) (lf 1745097) (lf 2039929) (lf 15369715802)) (node (lf 15637815465) (lf 63228026216531) (lf 3211625) (lf 15637815465)) (node (lf 132503030800529) (lf 6241820701) (lf 12482723870) (lf 132503030800529))) (node (node (lf 360297316978098184) (lf 1548349) (lf 7584211023) (lf 13087801408)) (node (lf 12953297049) (lf 14564335817) (lf 70376529690716) (lf 16107044965)) (node (lf 6862972516324592599178) (lf 16443482325) (lf 9664315408) (lf 6862972516324592599178)) (node (lf 8929061900174174208146) (lf 6375989279) (lf 11678277678) (lf 8929061900174174208146)))) (node (node (node (lf 1335435) (lf 12416639143) (lf 1908965) (lf 16644333688)) (node (lf 30238650343447) (lf 4362592287) (lf 1085497268139327664) (lf 1597542)) (node (lf 1417385) (lf 15906480331) (lf 8657838145) (lf 1417385)) (node (lf 97318524510375) (lf 123709622509781) (lf 123155503644696) (lf 97318524510375))) (node (node (lf 40133852274697) (lf 66524279021593) (lf 108807751488355205353373736) (lf 136351119769646)) (node (lf 396347555212083220) (lf 581699) (lf 8121131093) (lf 16241279054)) (node (lf 819750800968704162) (lf 62127843434513) (lf 3178821) (lf 819750800968704162)) (node (lf 106114751783085) (lf 121510733439179) (lf 119857237147676) (lf 106114751783085))) (node (node (lf 918828891648401546) (lf 279256166205636634) (lf 7584194667) (lf 105565599039546)) (node (lf 837755303000948874) (lf 47834058006599) (lf 576527279736946744) (lf 133055537627226)) (node (lf 58827026571307) (lf 102158438020455122562727954) (lf 3285391) (lf 58827026571307)) (node (lf 1466419) (lf 123709890977949) (lf 639006) (lf 1466419))) (node (node (lf 3422724115) (lf 4094074909) (lf 7449927759) (lf 123158187999296)) (node (lf 12953264273) (lf 15638012041) (lf 63778922922044) (lf 16643981413)) (node (lf 4094009387) (lf 423386749323591702) (lf 15369109520) (lf 4094009387)) (node (lf 12685058227) (lf 576514084926324816) (lf 12885426211) (lf 12685058227)))) (node (node (node (lf 873787397950750854) (lf 1515577) (lf 61029942616135) (lf 11677491246)) (node (lf 47830836371463) (lf 4228309039) (lf 63779392733266) (lf 16241279043)) (node (lf 1876141) (lf 15906611405) (lf 3178789) (lf 1876141)) (node (lf 96768768688294) (lf 136904298930389) (lf 131951596797976) (lf 96768768688294))) (node (node (lf 5033385995) (lf 106115288719513) (lf 1117020815994978472) (lf 13087719478)) (node (lf 17044376608787) (lf 1630403) (lf 1103514964915290292) (lf 14362124374)) (node (lf 3825541159) (lf 132506252353741) (lf 3293509) (lf 3825541159)) (node (lf 97318524493969) (lf 120960977551514) (lf 128653330300956) (lf 97318524493969))) (node (node (lf 43433863553039) (lf 103916399648923) (lf 132507057873101) (lf 119859250413626)) (node (lf 51131384569869) (lf 47834057990151) (lf 1121530463204868280) (lf 15033221216)) (node (lf 90068884532266470469812234) (lf 8929188018558074372242) (lf 85771570872336) (lf 90068884532266470469812234)) (node (lf 63225610002451) (lf 6510338135) (lf 827422) (lf 63225610002451))) (node (node (lf 10403111059) (lf 106115557187757) (lf 4722875450107926216784) (lf 128655746220096)) (node (lf 123155772539024) (lf 58829979639883) (lf 909407) (lf 16241279078)) (node (lf 11879686315) (lf 972895731106496662) (lf 136349106503696) (lf 11879686315)) (node (lf 16443187381) (lf 15101305041) (lf 1335374) (lf 16443187381)))) (node (node (node (lf 13355786375) (lf 35737953558553) (lf 495453140528414758) (lf 119858445107246)) (node (lf 100615582834823) (lf 35738222010417) (lf 16443662547) (lf 14362001486)) (node (lf 56628003282983) (lf 4058707078566841499662) (lf 3309861) (lf 56628003282983)) (node (lf 1450033) (lf 123709622395033) (lf 10940022812) (lf 1450033))) (node (node (lf 11476787339) (lf 136902151184565) (lf 495454789460115498) (lf 123157516910646)) (node (lf 50031738740763) (lf 11953940565911115726914) (lf 1990871) (lf 131955757547606)) (node (lf 11879653543) (lf 1008921229187940496) (lf 3277139) (lf 11879653543)) (node (lf 132503030849681) (lf 53332555816989) (lf 286750) (lf 132503030849681))) (node (node (lf 79174434898054) (lf 103366643826858) (lf 1067481769849749676) (lf 131953878499386)) (node (lf 14832607389) (lf 1646665) (lf 8657936477) (lf 136354475212896)) (node (lf 102816082649227) (lf 16443416787) (lf 100065222246416) (lf 102816082649227)) (node (lf 102816619585683) (lf 6376087631) (lf 16107044894) (lf 102816619585683))) (node (node (lf 14161240211) (lf 106115557138589) (lf 132507057856721) (lf 639043)) (node (lf 811043) (lf 129207314784459) (lf 1056889) (lf 136355146301546)) (node (lf 15906250925) (lf 53332287348761) (lf 95667712540696) (lf 15906250925)) (node (lf 1499191) (lf 63229100089443) (lf 15033720928) (lf 1499191))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c1e23284670d51 0x11a637a84690c4d 0x11a423284710c55 0x1c260d282a488d3) (w 0x1c2e36b84270dbd 0x1c0c36d838b0b2d 0x1bd419a85708e1b 0x1c4623284fc8e1f)) (q (w 0x61a389c1610339 0xc941f747158246 0x1c660f0825e8e2f 0xfba38dc4250991) (w 0xa642e4471d866a 0x11ac37a471f8c66 0xdf41f7472188c6 0x4140f180168e47))) (q (q (w 0x1c9e21384208e4b 0x1122394c427099d 0x1164395c1990082 0xa82396c15b0366) (w 0x17ec00b472f84d2 0xa2415147318d0a 0x1cd61ed83ec8e67 0x5a148c2910b8d)) (q (w 0x17b432b80c3018e 0x17f400b40c38ca2 0x30406280c78d0e 0x5a061c0c30192) (w 0x5a2f8c6670be2 0x5a2fec5ff0d16 0x14e22f6c6510bda 0x17fe29082bf0a2a)))) (q (q (q (w 0x1a7a328c2170409 0x33a343c5cf07ca 0x174239bc011002a 0x1a1e34383e707c6) (w 0xeca300c601002d 0x81a39cc2b90576 0xa542e4473b83aa 0x17ac00b473d8512)) (q (w 0x88436145eb8c6e 0x193239fc66b0c76 0x1d0631f863b06fa 0x18fc33782210dbd) (w 0x9d40da811a8e87 0x195435c85fb0c3a 0x144c294474582fa 0x46a0ecc51d03b2))) (q (q (w 0xafa289c6b90bf6 0x1454290451d8a5e 0xa2c2e245158212 0xab40bb825e8a43) (w 0x57c2fe452984ee 0x5840cb45fb8c42 0x1d260b084488e8f 0xfb23a5c1bd0559)) (q (w 0x13fc33e474d87ae 0xd1c1d4474f8a0a 0x140c27f86de8ea3 0x1d5628085968ea7) (w 0x18723abc3210c35 0x18723acc5c307ca 0xa54309475b86e2 0xa4c2e346138b86))))) (q (q (q (q (w 0x170a3aec6130536 0x173a3afc61b07ce 0x170a3b0c5db08de 0x18523b1c5c9051a) (w 0x1d8e3b1828f0536 0x1d962ed87270bbd 0x1d9e2f183e70d61 0x176c2ef84650ec9)) (q (w 0x179c30c80168ecb 0x1da61b8866a8bcf 0x1dae34f846f0d75 0x17de34085f7002d) (w 0x1db62f083ff0bb9 0x178a3b7c3ff0db1 0xa6c0c547658eca 0x4c608081308ee3))) (q (q (w 0x122c24482e9086d 0x11ac23286fa8ee7 0x49c0da819a8eeb 0x176c05c85b48eef) (w 0x76c12f47798cba 0x12323bec2750ef7 0x18ba176c2e705da 0x1b123bfc61d06fa)) (q (w 0x13323c0c5b10782 0x24c1024783895a 0x1e1e13682a08f0b 0x1e26135815104a1) (w 0x1e2e0878115048d 0x1c2627d84f30e11 0x1e3617983430771 0x93a3c7c3850999)))) (q (q (q (w 0xffc24c479183aa 0x17541f386a28f27 0x122418a845e8f2b 0x1e5e0898149091a) (w 0x113c3ccc42708ed 0x4be0a0812e8f37 0x1e7631e81230d91 0x13323cfc343092d)) (q (w 0x113c27347a18716 0x1e7e3cf83b88f47 0x1e541ed83d90b9d 0x1e56208845e87b7) (w 0x1e9635d84bf0ded 0x1e6e27b84f30f35 0x14423d3c4fb0401 0xc28b85118aa6))) (q (q (w 0x109426545178212 0x1eae25685e28f53 0x1eb637c84bb0d75 0x1ebe25c84bb0d81) (w 0x1ebc38284bf0d85 0x1ece0e782148f63 0x11ea3dac1cf040d 0x8943d047b7866a)) (q (w 0x1ee625684ea8f43 0x80a3ddc44f09d9 0x8842cd47bd839e 0xa1415647bf843e) (w 0x1f060878111038a 0x1f0e33181510c5d 0x1f1630882210c29 0x6323e3c1230409)))))) (q (q (q (q (q (w 0x103420247c98246 0xf1427347cb820e 0x10c022844a8f9b 0x1f4622684e88f9f) (w 0x122424582e9067d 0xfc020844a867f 0x1f5611082a48fa7 0x8023ebc1610331)) (q (w 0x12ec31d47d983aa 0x12e420247db897a 0x1f7e26084048fbb 0x1f8627d84f70f91) (w 0x80a0c5c1230315 0x75410147e3811e 0x1f9e0de85de8fcb 0x1fa61bb808d0409))) (q (q (w 0x6623f5c0cb0769 0x6623f6c17902fa 0xd7c1ab47ef827e 0x1fce11a82ac8fe3) (w 0x1eb63d683ff0f61 0xa8a1f8c33507e1 0xaec1dc47f584ce 0x154c29d47f78572)) (q (w 0x1fe621284ce8a77 0x11ea3fdc111050d 0xe1426747fd833e 0x200627987288fff) (w 0x19f2401c14d0879 0xf9c2e44805844a 0x2026227847a900f 0xeca405c3cd0599)))) (q (q (q (w 0x9ac2d3480d879a 0x204621384ca901f 0x10da403c8070cd1 0x204e243848b028e) (w 0xe461c783910599 0xed21cec39d0599 0xed240ac2650102 0x1134273430d861a)) (q (w 0x202a40cc487102f 0x109c23c480b8796 0x161c2be80169037 0xc288852e8afb) (w 0x74c28b4003857e 0x42c00b41d183a2 0x74e19d82cc8217 0x98a288c1e104c9))) (q (q (w 0x17fc084452f84ee 0x18741ee861e8bff 0x113c1e084ec903b 0x100e2068402903f) (w 0x422410c325063d 0xeec1f541d983b2 0xc3618683b89047 0x209614a8269049d)) (q (w 0x1012413c50309f9 0xbe40014405897e 0x2e4128482985ea 0xecc02283049057) (w 0x14143c3482d876a 0x20be28582a08f0f 0x122222fc31708bd 0xcac18f4831838a))))) (q (q (q (q (w 0xd14001483388ce 0xe6416640038692 0xe5c1ce4345873e 0x74e19b81d28693) (w 0xe7617b80bb0755 0x1234243817f08bd 0x20d617b843e873f 0x20de0f981fb04bd)) (q (w 0x133a41cc32d07dd 0x20f6213883b8716 0x13f23f7c7ef0339 0x24c1b8483f88e6) (w 0x210e04c83709083 0xfaa422c38b07d5 0xb541b84847877a 0x212e1e283ea9093))) (q (q (w 0x107229cc539057d 0xa643f1484d884e 0x184414c85c28fc7 0x1304428c4fd109f) (w 0x2156237861a90a7 0x189a429c62710a6 0x209242ac4fd10aa 0xe4c1fd4825817e)) (q (w 0x2166048837090af 0x1d7414c81e10c21 0x217616a836c90b7 0xfea42fc3c507d9) (w 0xafa430c317062a 0x3c42bf45338a66 0x1f1630887c5044a 0xafa406c2ff1019)))) (q (q (q (w 0x141c26445378a6e 0x4e42174863884e 0xc7a09cc41d0846 0x154190486580aa) (w 0x21a606683b890cf 0x1322435c2d50839 0x1d8a436c427070a 0x216c2e1486f81e2)) (q (w 0x21c613382ac90b7 0x21ce1d982f30639 0x132a43ac27904c1 0x1d6442947c58f8a) (w 0x12e431784ff097e 0x21de05d83a890a7 0x1f2a43cc21f0549 0x41c20147cb857a))) (q (q (w 0x79e08281e68807 0x12da25ac4130969 0xadc16d44138826 0x79608281e485b7) (w 0x5aa0b3c10302cd 0x40c0b4416b8206 0xc0e15c830282d3 0x4ca1abc2bb06ad)) (q (w 0xadc16e41338202 0xb7615c8304856f 0x1172182c41108c1 0x103c21b445d8822) (w 0x4be080812e886f 0x1f7215dc2bb0fe1 0x41c3ef4461820e 0x10160838404896f))))))) (q (q (q (q (q (q (w 0xbf20aac0fb02a9 0x3ec0ab42fd8562 0x10b6204842c82af 0x1152217c409085d) (w 0xacc1a744558816 0x54e07d8152869f 0x1e82200c0ff0801 0x143438e47a18a12)) (q (w 0x80e14c82028e3b 0x20aa158c2b11051 0x143c1f547dd852a 0x1fc61ea88468fbf) (w 0xea2001c2b30005 0xf9c43342b387aa 0x20a6284883c87ab 0x1da2415c37f1081))) (q (q (w 0x1d7c3ab4769900e 0x1d6e3ac875a8eaf 0x4221f8c50d07e1 0x146c08445198a32) (w 0x42628f81088a37 0xafa28fc531057d 0x154c2a142bf8a6a 0x14662aa85188a63)) (q (w 0x146a28fc5550a3d 0x1544299451b8aa2 0xafe2a782be8a67 0x149229ac5410a6d) (w 0x40400b45258a5a 0x43608680168203 0x5a083c107002d 0x41400b41038206)))) (q (q (q (w 0x14b62e08016820b 0x5a29bc603002d 0x182400b45418c16 0x153e2cf80168a87) (w 0x5a2a8c60f002d 0x156c00b45538c0a 0x26004811a802f 0x46a007c00f0235)) (q (w 0x17cc08d40138026 0x101c15a84008237 0x10063468600856b 0x1182201c2bd0805) (w 0xaf425b4407857a 0x101615e840488c3 0x46a083c2bd020d 0x1734296411b8d1a))) (q (q (w 0x14b63478536896f 0x150a29bc6990a81 0x16a42a745418d2a 0x153e34e85508a87) (w 0x5a2a8c6910aa5 0xa4c3c440178aca 0x154e1ec88328527 0x210a2aac5030fe1)) (q (w 0x10dc246455b87ca 0x15963ca817f021e 0x24082459f9026 0x11ac27e45a9801e) (w 0x5a602181688b83 0x1cca2f9c0d104c1 0xbdc1d6460184d2 0x181627f862e8c07))))) (q (q (q (q (w 0x1e52304c0990405 0x182e243848d02fe 0x21921cec3c10739 0x242f3460f865e) (w 0x21c22f3c00f0026 0xc2c1d9468d842e 0xeac1a682b08d1f 0x132a1a6c3df0752)) (q (w 0x130c4284691844a 0x170c05d87510c3a 0x130c3e247338b42 0x18ac2138733103a) (w 0x187c1e883bb08d2 0x214c31684ad0796 0x189c30c8625059a 0xeec40b881288d3))) (q (q (w 0x1894429862d095a 0x11a631783f708d2 0x18741a388770b85 0x1cce2d083bb0976) (w 0xb341e5861f07a2 0x214c31686190c4a 0x12ec40e43d188d2 0x189416683cb07a2)) (q (w 0x179a1e8c4690c32 0x11a6312823f0486 0x1e26276844d0915 0x21aa3e2c0bd0751) (w 0x116424547f188d6 0xdba234c4690556 0x15fc2e183850122 0x10ae21585fe902f)))) (q (q (q (w 0x205a40ec17b0609 0x40240bc34710de 0x119c27e48338046 0x210629a8548907b) (w 0xac2421c85d0c4d 0xc6c1b98097012a 0x168405d84fd075a 0xe042bf80e90b86)) (q (w 0x25e2f28623070a 0x210a158c2d50c4d 0x186c1a38817012e 0x2154261884e812f) (w 0xb341ac80970c3a 0x214c31686190c4a 0xc6e1a3885c812f 0x218a04bc0970c5d))) (q (q (w 0xd0c1b64381895a 0x18741c282d510e6 0x21bc192857f0986 0x189c27c83fb0c36) (w 0x212430d43ad909e 0x18742bf85c30122 0xeb41bc838f0732 0x186431282cd0c4e)) (q (w 0x25c30f862f07a2 0x113c274409790aa 0x25e3af8096871f 0xe6623682f70639) (w 0xeb622984510bfd 0x25c1e8c4bd109d 0x1164244445190aa 0x114425d87588bff)))))) (q (q (q (q (q (w 0xf041d44097812e 0x3b43b144518176 0x179e31285e68eb3 0x126222ac54d08a9) (w 0xba4244454d87fa 0x72424642e98916 0x115c17f8444902f 0x1e8e25687a29087)) (q (w 0x211e0668301076d 0x792428c32b07dd 0x994131885d83de 0xedc03f835690cb) (w 0xf3417f880d10cf 0x57418248718592 0xeda439c44b088a 0x3403f887785ba))) (q (q (w 0xc7a43dc82d06ae 0xc5c40e487d85ee 0x55240ec4450896 0xfb20aac51b0a46) (w 0x2104216487f8656 0x210611c82ac885b 0x2561a5809506e5 0xd2e1d1839b0599)) (q (w 0xeca1cdc457090d 0x1f40f243a390ce 0xe8a433c25f04c6 0x7ec20948818976) (w 0xb1c16480969107 0xe6e0e9839a910b 0xab2189c3130599 0x1464293488784ee)))) (q (q (q (w 0xcd41f641ad835a 0x222625584d68a4f 0x1592445c1c50bcd 0x9922b2c813061e) (w 0x1c742ae481383c6 0x223e1a3836e911b 0x2443ad48918122 0xe4c1e683a29127)) (q (w 0x140c31048958692 0xefe1df83aa912f 0xde41c9831b0c39 0x18bc429862d0c4e) (w 0x1cca44cc85509fe 0x185444c83fb01da 0x18bc429862d0a0a 0x187c30d885509fe))) (q (q (w 0xd32399c855112e 0x2ec1ea82d905a2 0x3b42e185a10782 0x185427885e50c46) (w 0x18b431388550a0a 0xcf41ac88530aba 0x18ac399832503a6 0x187c31286190a02)) (q (w 0xb6642a88970c36 0x1f8a1a6c2d507a9 0x704445473383aa 0x222e281885490a7) (w 0x170c04882b10eb5 0xe4c1d0861d0afe 0xac61bc84ff0c5e 0x1d6e30e88930b85))))) (q (q (q (q (w 0x186c44582b10c41 0x88c10142b190aa 0x9c409c8515092a 0x14e427783730a8e) (w 0x12ac0f483270a3e 0x135c2f3875706f6 0x11340e280910eb6 0x184416a846908b2)) (q (w 0xe7c243848d0c3a 0x18b425d84bd0c4e 0x179430b86230c4a 0x10c416f83bb09e2) (w 0x13fc31785010c56 0x170c02a80f10afe 0x1854079855d0c36 0x215428186210a0a))) (q (q (w 0x168427f862f0972 0xf2c1e783cd059a 0x1864281862107f6 0xac416c88550c4a) (w 0x186c16a87568407 0x15425d861d0c4e 0x18ac19e855d0b86 0x13c428185010c42)) (q (w 0x80c192861b10aa 0x217a101c8550c0a 0x9e43ae42b1866a 0x11a642585a085b3) (w 0x13aa2f2c85b0c59 0x13d423d4605878a 0x3ac446461589f2 0x11a610184f508d2)))) (q (q (q (w 0x107a30bc3c509d9 0x13d43c1462387fa 0x1d5e27a87b88c4b 0xeb23adc14d0875) (w 0x13a1d6c4b1095e 0x149c2ae43118622 0x80c27a83ea8963 0xf4410145278c42)) (q (w 0x15fc07784b087a3 0x13d41e8862f0716 0x188431585270406 0x18bc1c5846887a3) (w 0x170c14c8611097a 0xf142d080e70afe 0x1884315820307a2 0x11a611b884e87a3))) (q (q (w 0x98a258c823076d 0xf143ef452782be 0x208e116864c8fbf 0x193242ac16104c9) (w 0x118c404485b8716 0xdfc1eb83ee88c7 0x98c0f7826490bf 0x4c00785ea9117)) (q (w 0x11bc322488d8c86 0x225e0de81969127 0x18e2446c0091119 0x1740cd48999126) (w 0x22760b082629137 0x5843a484830331 0x1fbc099819c913f 0xedc03f83b28fdf)))))))) (q (q (q (q (q (q (q (w 0xe5c1cd834880ff 0x228e0ee825e9143 0x112c223830f0605 0x2236321888c914b) (w 0xe2c1bf87db0c99 0x22a60a18132914f 0x22ae13b82751119 0x22b6131807d04bd)) (q (w 0x22be324832f0abd 0x792458c44d0875 0x6cc3b948b383e6 0x7bc14348b5821e) (w 0xc4a45cc17d116f 0xc4e1dc83b706ba 0x219245dc1a90211 0x12b43d048bd82be))) (q (q (w 0x40c080819c8f43 0x99413a81e4917f 0xc5c18248c184c6 0x230e39f82a4862f) (w 0x47e092811f0a2d 0x1082092c1a70ac1 0x70444341a78246 0x231e227843c918b)) (q (w 0x1e3621f878d0939 0x10f2464c1810609 0xe1443148cb85e6 0x233e09186d6919b) (w 0x79a468c3ff0875 0x12c28b48d383de 0x10c4243404b8092 0x111c187844a8a2f)))) (q (q (q (w 0x15c02c855891ab 0x173c029856691af 0xa5c2e248d791ae 0x233c31f48d98536) (w 0x236e04c836e919f 0x194c2e780b90b55 0x237e22c844691bb 0x98a470c50108ed)) (q (w 0x232646a84471192 0x17921dfc4fb077d 0x130431645e58536 0x3c004853691c7) (w 0x6bc00448e58dda 0x6bc2d448e7836a 0x5e40b548e9836a 0x17b2475c2ad032e))) (q (q (w 0x23b632d800f0012 0xeaa148c2910b89 0x65a1d5c2f709f6 0x3c00481030202) (w 0x176400748ef8236 0x23ce2ec800891e3 0x23cc478840111dd 0x4a200c88d0532)) (q (w 0x223414c84010bb2 0xf445684b68803 0x23c60cc81970046 0x23ce27d84f507d9) (w 0x564478c8f104c5 0x65c01e883291eb 0x18dc0ac88338332 0xd1c15946378532))))) (q (q (q (q (w 0x56445686368567 0x9dc0ac88f504c6 0x90411e82370802 0x8dc46c8468847b) (w 0xa54318423d847a 0x8f4120c2910532 0x4c476423d846e 0x11a617b83be8803)) (q (w 0x8f231bc8d9109d 0x22b4419423d8556 0x23b600988ee909f 0x564427c84f04c5) (w 0x17342ec88ed11df 0x1c7c147852091ef 0x2400784b68a43 0xcbc231471f8bb2))) (q (q (w 0x1764009871e88c7 0x23e6105825e8e3f 0x1c7c2e3817702fa 0x23f627a87ba91f7) (w 0x23ec47fc20f032d 0x23ee2e3871f02b2 0x23ea480c4f50995 0x8ec11987630e7a)) (q (w 0x17c247dc23d0a42 0x57c00489038026 0x2042482c67302b2 0x241447c490789ea) (w 0x193c3b182330476 0x23ec14785210e7a 0x3c4814909847a 0x20ca481c6730012)))) (q (q (q (w 0x13d4231490b8366 0x65c104825c88c7 0x24240be88fe921b 0xa3c32789051206) (w 0x1484119823b11f6 0x8ce11e873d0ec6 0x1e5211dc3c50ead 0x8f6244848d062a)) (q (w 0xfb218ac3bd11f9 0x23f61e288fb865a 0x82c223818104bd 0x1d5a484c15d08c2) (w 0x153422347578782 0x19d416a866a921f 0x244e23088a49223 0x65a48ac1f504bd))) (q (q (w 0x98a0a0c1450282 0x245248bc1590fda 0x11643b9491583da 0x74c2464919822e) (w 0x13ec27a88389237 0x18842ae861b1073 0x186e414865e8abb 0xb72414c5351175)) (q (w 0x22186c3b9061a 0x211245dc23f0486 0xf142d74845878a 0x12b42ba491d877a) (w 0x248625686ce923f 0x1892491c4f50999 0x79413246258716 0x18ec14b861c924b)))))) (q (q (q (q (q (w 0x24a625c81e4924f 0x1912495c2d50c71 0xbd4001492d87fe 0xa6425b400385f2) (w 0xa6444642f58bd6 0x58445242f98e3e 0x24c60b0844a925f 0x18fa3c0c91d0f01)) (q (w 0x177a499c5d50532 0x248a49ac6490532 0x17841c589378f56 0x13d427449398bc6) (w 0x1ffc2e8493b889e 0x13d442247ff897e 0x58411e484589f6 0xcbc2e7493d832e))) (q (q (w 0x1c7c094889a927f 0x17340ac815f0206 0x17402d81009137 0x173444d8199032e) (w 0x4a402e81949137 0x9c0cd4941836e 0x6cc38f49438042 0x5fc47a49458372)) (q (w 0x176423049478302 0x252e0ad88de9293 0xfea24dc49b0bc1 0x1db424c494d83a6) (w 0x143e2878878929f 0x76c0f6874b0c6d 0x254625485e090f3 0x178a4a9c0c90769)))) (q (q (q (w 0x8bc2e28955897a 0x35401680b10446 0xccc0178068805b 0x15ec01685150a72) (w 0x35c138826f01e2 0x172c2df83c9078e 0xb61bc85df0bae 0x1a628185050cdd)) (q (w 0x160a058c77f0c41 0x187206ac663070a 0x12f4261862f070a 0x174206bc6110afe) (w 0x184612083338986 0x1dfe32683850b01 0xa5430883850bc5 0x184614a857b0496))) (q (q (w 0x92c30884bd0481 0xdf41c2858e8c23 0x166c1bf86de92af 0xe2c2c5495792ae) (w 0xb241a049598d6a 0xc2c43d4341858e 0x1b0a43dc3f70746 0x65a4acc95712b2)) (q (w 0xc941fd403f807e 0x178c1be85d092b7 0x17544aec4bd0986 0x1724148861101e2) (w 0xa261258289052a 0x39c2ac82b10b39 0x58c395429181de 0xfe01f819a8563))))) (q (q (q (q (w 0x18460e281c10e3d 0x1c7a395c33d11ad 0x66a4afc243047e 0x8f24b0c1470286) (w 0xa642ee49638866 0x23b40ac890c92cb 0x243615682350462 0x259e31d828b0cd5)) (q (w 0x25a61dd83b50f01 0x102415782cf0859 0xb3e0a68448855f 0x9ac204c0b9049d) (w 0x25ae25581fc885b 0x1182203c40d080d 0x10342024461881a 0x220e1b38882880b))) (q (q (w 0x117a01dc03b0621 0xa409943118822 0x1806282860088bf 0x1ee22d4c0130b51) (w 0x14043dd47b989fe 0x236e1f288da8f77 0x1142447c3dd111d 0xf7c1ce445187c2)) (q (w 0xc6e1ef831a873b 0xf4204ac3e50129 0x45c48443d187b6 0x21fe286887e9213) (w 0x20aa4b6c7391059 0xf743a8482b87ae 0xc4e3fb83128ea3 0x258a48cc10f1231)))) (q (q (q (w 0xb54157496f821e 0x25c627f84fc855f 0xe9a4b9c3e70c1d 0x140c30243dd87ba) (w 0xeb620583ac92eb 0x47a448c3e11121 0xf9442c40f981f2 0xf9628483ee823f)) (q (w 0x2122284c28b0a1d 0xe5c44a450f87c6 0xa462868290872f 0x186030800500c5) (w 0x18e05480070155 0x111422380470605 0x2ae08d85a88153 0x1e8a1ecc3d910fd))) (q (q (w 0x45c45a450d8a0e 0x1e8e00688bc8b53 0x20d242cc1ef10f1 0x119c4b9483588da) (w 0x21fe3a083e490f3 0x100244ac4a30f95 0x1c06744018cb6 0x119442640cf800a)) (q (w 0x21361e087b88cb7 0x22ba3c5c78b0559 0x902457c1bb037a 0x13d442548b58496) (w 0xcb42d548bd89f6 0x5ec0b549738aae 0x25e6221804712ef 0x25da4bdc2891179))))))) (q (q (q (q (q (q (w 0xab24bbc197007e 0x8402f497d8462 0xab414281ef042a 0x8d411888ec92ff) (w 0x66c01f897e9303 0xb16162879492ff 0xc0a4c1c26b0f71 0x5ec3b949858616)) (q (w 0x26261de82b2930f 0x1dca4c5c4250479 0x45c0bd87ed1082 0x179a4c6c7770332) (w 0x12224c7c2350462 0x1dca4c8c40f0822 0x1184107894b12ee 0x26563fc84889327))) (q (q (w 0x176411a89931301 0x22d439e875d052a 0x6042d449938496 0x26660938772932f) (w 0x266e01f805f0335 0x8410a84c111a5 0x26764cd88d3800e 0x122c4cc819b00da)) (q (w 0x1eac274499f8bb2 0x99c27a84c10bc2 0x264c156899f089a 0xa5445a873d0eba) (w 0xb1421b49938496 0x22d425e8992858b 0x181627a8604886f 0x20ca4c9c4bd1169)))) (q (q (q (w 0x1ca42ed499f8086 0xa5427a85df0bc6 0x1ca64c984370512 0xab40cd88d300bd) (w 0x22d401f824b0e7a 0x173c42885d49343 0x13d42ef89a101e6 0x10dc144829509f6)) (q (w 0x85c39448518e7a 0x13ec424472990a2 0x175407985589093 0x1c9a428c32b065e) (w 0x12b44ba472789f2 0x1d9616a876492eb 0x1c9e14a87270bc5 0x11dc23c83311051))) (q (q (w 0x13d443184af075a 0x1c9c169842709f2 0x474144822f0452 0x177c2eb85bf0b96) (w 0x176c4c985e3086e 0x1564078857b0e52 0x133c14a873d01e6 0x178c213828909ea)) (q (w 0x10dc2ef85db1326 0x1c742ac4229852a 0x17544bd859d01d6 0x1cf414484fb0452) (w 0xccc14a84370bbe 0x1eea114c295116a 0x92c3ae422f8782 0x59a114c2290663))))) (q (q (q (q (w 0x11e2238445008e 0x218a0b3c4bd0cf9 0x176c14484378f56 0x12f42f184c10bc2) (w 0x1262144c295116a 0x235418244af8f56 0x4c45f4727888e 0x46c473800f0e53)) (q (w 0x153a414c1af036a 0x1bc4004800f0026 0x25ee25686c0916b 0x1cf24c9c4c30cd5) (w 0x8a419882890fce 0x8d447b4229852a 0x171c0de8231054e 0x95410a42898452))) (q (q (w 0x9d44768127032e 0x2644144874b110e 0xa2611485c7037a 0xa5600380f300bd) (w 0x15ea198c4f50f11 0x24cc02f80ef108a 0x16741448007052a 0x178c01f819b04f2)) (q (w 0x221c476893d0866 0x8a42e3874b04ea 0x23f239ec1bd1322 0x17823c4c4fb09ea) (w 0x89448087ab0ffe 0x1e2449980f10af6 0x1cf444d85590b9e 0x24f421284330bc6)))) (q (q (q (w 0x167414485c509ea 0x9d444388ed04f2 0x264411485c70e96 0x22541324289837a) (w 0x1e263e9873d807a 0x5840cc806d00be 0x4a4246823d037a 0x9d447682890286)) (q (w 0x6f44c8874b110e 0x23c2144c2290b8e 0xe2c49147e782c2 0x56448582628fff) (w 0x1dca422c00b000e 0xb140de88959322 0x1f9c11e814911e3 0x171c15388f512be))) (q (q (w 0xa243f3c1bd0452 0x24cc25f89388513 0x25842f18295044a 0x9940b0823d12de) (w 0x1c7c006807700f2 0x1d2c0de888704ea 0x18c2bd85c50fce 0x23d611485c70512)) (q (w 0x156449988fd0b9d 0x13d4052889b01e2 0x9e42ce827509f6 0xa244a187e70e96) (w 0x226e0de82290b8e 0x181425587ab12a1 0x584499896f0806 0x1ec47a826501e2)))))) (q (q (q (q (q (w 0xa2444d807700f2 0x221c13a871f04ce 0x1d2c13c859d037a 0x100e11485c70fce) (w 0x17542f087ab0c09 0x12dc21982950982 0x1ddc093803f127a 0x1c7c2ce89430806)) (q (w 0x221c133827504f2 0x171c14487e70e96 0x13b2144c1bd0452 0xcc2201c44d09ea) (w 0xa5407b896900da 0x9d413c80130eee 0x2644486826704ee 0x1002198c00d037a))) (q (q (w 0x9fc14088eb024e 0x26523f3c229054e 0x198c10b820d12ee 0x13d43f388410e96) (w 0x19541bf800d037a 0x8a404d85830146 0x21060ad81968fcf 0x6f44c88981041a)) (q (w 0x100402f87769137 0x226c3a5827f0502 0x6f44a180eb0fce 0x1dc03d8331001a) (w 0x16923f3c2290136 0x19641bf87e7117a 0x28c19885830caa 0x8a404d807700f6)))) (q (q (q (w 0x56c44d897e8147 0x6f4245819712ee 0x7ec3a547e78426 0x26343bb89810802) (w 0xfe40e9805f06d2 0x6f44c8822907ee 0x3b407987e701e6 0x250c04d83310146)) (q (w 0x1dc0068015037a 0x2582039c07300f6 0x343a588ab052a 0xa5615382608147) (w 0xa640de848d0146 0x191a051c2410512 0x66431e816110fa 0x18e402f87eb00aa))) (q (q (w 0x157c051832507ee 0xa6427d84f901e6 0x340de89430512 0x90403d807900ee) (w 0x2ec23440a380e6 0xcc41dc863c8663 0x18e40b0864705ba 0x3dc19c806d0332)) (q (w 0x90403d8077001a 0xcc614c863f0b46 0x5844b7887f0c99 0x2743a588ab04ca) (w 0x13ec19283310466 0x90403c8077037a 0xa6403980a30c7e 0x1d0445e43318512))))) (q (q (q (q (w 0x2743a588ab0866 0x22f219cc63f0466 0x1d2c455843310b6 0xce42c0829506d3) (w 0x28c31f8331091a 0x6f414482990b46 0x1cc120807900ee 0x1dc039824110ea)) (q (w 0x5642f6407380f2 0x26041068197007e 0x6f44a189910452 0x1d2c25e899680f3) (w 0x22f2051c07300f2 0x84c01f420d86fa 0x6f44a182290bda 0x1cd42fd429580e6))) (q (q (w 0x31c19280f10782 0x130c3fb859f014e 0x150c21a84330586 0x24f412c81610216) (w 0x23b40938197007e 0x28c14a827504f2 0x60c27a80790e96 0x1cc0de89431322)) (q (w 0xf1439a40798512 0x157c31f85a3065a 0x3bc07880e70c72 0x250c0398079014a) (w 0xa2414c81bd09ea 0x13d447d863880e7 0x39c2d183c509f6 0x3bc2af80f10c7e)))) (q (q (q (w 0xeaa03cc2890532 0xb74189863d0176 0x2644201848b066e 0x28e14c86390c8e) (w 0xedc16e830b0ac9 0x28c1dd83c10c7a 0x25bc2d180f7086a 0xa9c13c82590296)) (q (w 0x58403c899104ce 0xa640de8241032e 0x52449e40a38512 0x6c02e80a30e96) (w 0x6f408781290336 0x20ea051c0050482 0x21843ca40a589ea 0x133c4c883790ee6))) (q (q (w 0x24f421280a51266 0x160427a819702c2 0x211445d864d042e 0x1d2c03c81bd1322) (w 0xa6412080a31156 0x23c411e42958512 0x8c0cc8161037a 0x264442288bb052a)) (q (w 0x28c455874b037a 0x28e14482990482 0x6f413c87970e95 0x4ca14ac24102b2) (w 0x3cc02f819b12c2 0x1932198c0a3037a 0x524009823f1076 0x109414c84f5042e))))))))) (q (q (q (q (q (q (q (q (w 0x2644198863f06d2 0x1e42c08241037a 0xa642d180a305ea 0x5640de823d0512) (w 0x292198c24102be 0x85c11f864d1316 0xa543a5863f0026 0xbd4198827901da)) (q (w 0x6f44c8815f02b2 0xa6403c85810482 0x98a03cc0a30512 0x1232052c241007a) (w 0x50c11e42959152 0xa6405288ab04ee 0x6640cb82410512 0xa52052c1bd00f2))) (q (q (w 0x664052805f00da 0x28c0de8079032e 0x22b40a188aa80f3 0x16c03682f5091a) (w 0x65c05182890532 0x90403c81610332 0x1e240cc40a5837a 0x90403c8161037a)) (q (w 0x5840cc80a500be 0x6f412080a300f2 0x28e01e805e80f3 0x1d2c052c20904bd) (w 0xa260de8079032e 0xa5613b827511d9 0x26440cb81270512 0x852144c079037a)))) (q (q (q (w 0x1d2c12a8295024e 0x264414481591302 0x1ce03c8073037a 0x198c4cc84ad0fa1) (w 0x13d426084bd0cc2 0x8a403c81bd1322 0x83c3a5826700e6 0x22f432c428980f2)) (q (w 0x3cc06a83318b4a 0x17c32a80ef01d6 0x8a43a588d30986 0xa240de803f0336) (w 0x261a039c07900e6 0x26440398981046a 0x6f4144819700f2 0x179a039c079097a))) (q (q (w 0x18da144c6110536 0x98219cc073097a 0x9d408a877d02d2 0xace05d82b282d3) (w 0x1c03b81310429 0x257441c85ce8263 0xda614d85590baa 0x21bc1b480b10ab9)) (q (w 0x130c15681c90672 0x18dc3ae82750462 0xbcc410436980e6 0x235c1d983fb0b9e) (w 0xf2c1b183ab8536 0x13d425a82bb110a 0xeaa15dc4fb09f2 0x22141e5836506c2))))) (q (q (q (q (w 0x3dc15d81fd0112 0x13ec27c84f50192 0x130415681c90672 0x9d413081310986) (w 0x444118875d10b2 0xaee1b480730c6e 0x174c2ea89890ba1 0x262430e43638bc2)) (q (w 0xa6c316861f0c42 0xaec068875906c6 0x98405a80430262 0x216426084c30efa) (w 0x1d7408882750462 0xab2098c0730c6e 0x12b4491821710a6 0x15fc31786210716))) (q (q (w 0x85c49142bb8c5a 0x175415687ab0716 0x18442f0857b0bc6 0xce403982bb0536) (w 0x7143f942bb8262 0x7040e2828886c7 0x1882144c13100e6 0x1c7a1b4c5a10476)) (q (w 0x18dc4c783ab8536 0xfea201c13100e6 0x116c1e9809705da 0x3b444281d30916) (w 0xa6c30c811709ea 0xf4e3fc848c85db 0x18841c5871709ea 0x85c27d84f505da)))) (q (q (q (w 0x8cc14d857f0c5e 0x100c144833900e6 0x116e08b877285db 0x7842f087ab09cd) (w 0x11340bd83c104be 0x13d4076859d08b6 0xa9c14486370eba 0x174c19c80730806)) (q (w 0x130415d42ed85da 0xa9c17680730c6e 0xeac2f342bb8466 0x1d7415d888705db) (w 0xaee144813100e6 0x187c2d0875711c5 0x13aa1d5c29b0c5e 0xf0426085e10f56))) (q (q (w 0xb641d585d30b3a 0xaec11a82ad04ce 0xce4039863709ea 0xcdc4b642bb8512) (w 0x175424b83430916 0x13ac22683bb078a 0x176c3d5876d09d2 0xce427a859d0bc2)) (q (w 0xab416c82670576 0x2c21d5c0730512 0x1324058c0d710de 0x12b4261823d084a) (w 0xeac14d862f0c5a 0xce431b81ff09ea 0x1cc144875d110e 0x1cac30285d48757)))))) (q (q (q (q (q (w 0x13e42e782d50642 0xa6c2e8832509f6 0x167413386370986 0x116e03982d90536) (w 0x11a62ed829b0c4d 0x17843d5845b0559 0x116e14483390536 0xdf42bd886f0ba9)) (q (w 0x1c6c2464497870a 0x1eac24b846908b6 0xa6c2f185e10ba2 0x130c144833909ea) (w 0x246a22dc0730c6e 0x21c44428097086a 0x188204bc6190226 0x18b425680970c0a))) (q (q (w 0x130c22d862f0b42 0xce431b84f50756 0xab416c82670576 0x18dc26080730512) (w 0x1d7444382ed00e6 0x25e144813100e6 0x12ba098c7ab0999 0x73c0f085e10eda)) (q (w 0x45c3b9817b04be 0x100c23483391232 0xa2404b82a7046a 0xa6c039875d0c6e) (w 0x45c14487728577 0x18dc04b82350806 0x11a2144c33900e6 0x73c2f284ad0f26)))) (q (q (q (w 0x5ec22c825f0c52 0xaec2e1862f0512 0x25c15382350806 0x1cc3ae86370672) (w 0x132c1c6842a80e7 0x212204bc4f5099a 0x2c44314289870a 0x18bc0ff862b0986)) (q (w 0x1d42058c63708d2 0x2c215dc0bb0782 0x2c60398637097a 0x130431784ad0c59) (w 0x2c631b80b1097a 0xb6637884ad0dd9 0x4c2a784ad11c9 0xbb616c8009001e))) (q (q (w 0x23fa052c0a50329 0xbb419cc1af02b2 0x8c411c82350982 0xce405843ab8162) (w 0x1ba440886e28163 0x241c2a0433989ea 0x3c009854f0a5a 0xce437844038012)) (q (w 0x8c410b80730806 0x2c41d582350472 0x3c00981068163 0x97a11cc40d0012) (w 0x76c0554339829a 0x100e0d788868757 0x1bf2215c4ad0e01 0x63c156445b8f76))))) (q (q (q (q (w 0x191a234c2750efa 0xa642d144af92ca 0x1edc2ac455d8b3a 0x1cc49a84f909ea) (w 0x1484076893301d6 0xa643db855e8acb 0x3ac07689330aca 0x5cc22982710aba)) (q (w 0x1cc49a84f909ea 0x7a40f241738a42 0x984040835304e6 0x14d406489530a56) (w 0xef41e1863b0c7a 0xdfc1c483870776 0x13ec27a871d07da 0x190431a82670452))) (q (q (w 0xa742af8581066a 0x3ac0b98073126a 0x1574076893301ce 0x23ca138c2410a42) (w 0x9c414c8559066a 0x1574076893301d6 0x9ce2908073126a 0x1d404582c905b9)) (q (w 0xedc01d80e103e2 0x9840af816102b2 0xef42e980c904c6 0x9c414c82730776) (w 0x3ac07380ed1266 0x90431b85210aba 0xa6431e403b84ce 0x53446540758ba6)))) (q (q (q (w 0x90427c8263076e 0x73c252849a8117 0x11ea0f8c34309c6 0x13d40cf8271927e) (w 0x1564039893509f2 0x178a139c52101e6 0x24d410b88bb012e 0xf24137817300e6)) (q (w 0x172c2ec84e3078e 0x3c42bd85d70b7e 0x148401d83c51266 0xd4c13982ac86a7) (w 0x18dc0f8825f02b2 0x33406582f50a42 0xf1449984af0116 0x90413383bb09ca))) (q (q (w 0x7c601d83c100ea 0x9ce27284f91005 0xfec1a9c30b05b9 0x213c1dd819f005a) (w 0x7c41d982f304e6 0x3cc03986370ab2 0x22c06687390a42 0x13941e28933095e)) (q (w 0x1d412082670776 0x213a016c03b0782 0x24b424c41f18e72 0x7c447481dd0c96) (w 0x1ce4257825f039e 0x7c614c86430196 0x7f2139c4f91195 0x12d21c3c36106be))))))) (q (q (q (q (q (q (w 0x2240fe849f1102 0x239c13983b3070e 0x190c07880d30556 0x1932044c14d0532) (w 0xab410b88bb012e 0x7c40ac825b0112 0x17a432085810c86 0xbd401682990c6a)) (q (w 0x18dc04580cd0196 0x5cc1338073126a 0xf1c1e483bb04de 0x148407884e509c6) (w 0x90425783c100ea 0xb601d83c51266 0x112c182840510e1 0x1782044c1610e92))) (q (q (w 0x243c325408b921e 0xc14045c08b0532 0xbe40ee808905fe 0x20cc0e781af036a) (w 0x58412f88ad04c6 0x24cc03a8739005a 0xeec1e283c109c6 0x148403982410c6e)) (q (w 0x1932016c03b04ce 0x1782044c64b095a 0x22414c80978f56 0x774203808b0113) (w 0xc1417c84470117 0xbfc41981af036a 0x148412080730c6e 0x9c20b9c1cf0572)))) (q (q (q (w 0x156422784f909ea 0x14840798073126a 0x183c31c41f1895e 0x13e40f882990abe) (w 0x24d417980f309f6 0x18e20f8c52100e6 0x21442e7426f915e 0x24d431b826f0532)) (q (w 0x7c2137c52100e6 0x5cc48a82ad033e 0x99c12f88ad04c6 0x213a0f8c5210482) (w 0x7c416e82cb11d2 0x22b413180cd02e6 0x99c31b824104be 0xab20b9c2b90a42))) (q (q (w 0x12ba0f8c243036a 0x9c60a68161118e 0x90431b84f902e6 0xbcc2908073126a) (w 0x98c02280d082e7 0x5cc1388273915a 0x1cc49a863709f2 0x148401d80d304ce)) (q (w 0x173a01dc2f30482 0x18ea069c6390532 0xa642af41738efe 0x1cc49a8851065e) (w 0x13d427342718a42 0x1d2425742dd805a 0x21aa182c44d089e 0x13e42e885db0eda))))) (q (q (q (q (w 0x13d43fe82ac870f 0x24d4182838989f2 0x18dc133803b00e6 0x148412080f304e2) (w 0x97c45689288787 0x8fc17c815908a7 0x18dc13381f10786 0xf0e06985210482)) (q (w 0x126e2ed82990c89 0x24d401d830505b9 0x1484120863700e6 0x1744049828885bb) (w 0xa262bd85c50bc6 0xa6424fc7990c99 0x22425f849b0512 0x13d4069827105ba))) (q (q (w 0xc1407880f309f2 0x148403989350076 0xee1e182410c6e 0x24d216ec161109d) (w 0xb4290807307b2 0xb6069803b1266 0x32c49983bf00e9 0xbd440980f3016a)) (q (w 0xac409487cb00be 0xbe42ae8199032e 0x9dc13a82790552 0xbcc0b084470a42) (w 0xee31b82410e92 0x213c0e7808b11d1 0x103401d825f115a 0x5843a484470572)))) (q (q (q (w 0x18dc226844f095e 0x148403989350482 0x67c13786148077 0xec2908073126a) (w 0xae416188728117 0x3cc499426f857a 0xc7c2a9827184e2 0x1cc49a84fb09f2)) (q (w 0xcac13842f58a42 0x9c62908073126a 0x8c079873d00bd 0x9dc3938199032e) (w 0x90431b826f109e 0x24ca17cc52100e6 0x9e42ae82f90c2e 0xec01684f5109e))) (q (q (w 0x1484039863704de 0x192a045c08b0482 0x12bc3b683ff0532 0x1cc117893485f3) (w 0x148404584af005a 0x1604453871c845f 0x159449982990abe 0x24d427d80e701da)) (q (w 0x6ec0cf803b00e6 0x1eea182c5210c6e 0x24d404584af005a 0x1d21dfc52100e6) (w 0x98c49980c9062a 0x24d4120827901da 0x12bc016852100e6 0x21c02543158116)))))) (q (q (q (q (q (w 0x21606e80db010a 0x148403987bb1269 0x11da043c4af005a 0x1cc49a84f909ea) (w 0x34c138803b0a42 0x24c15783708787 0x10a42f188570ba2 0x24d427d83c3084e)) (q (w 0xeec2e280d300e6 0x3c42bd83c70792 0x15741df83c51266 0xde42ed8521062a) (w 0xeec1e2893307f6 0xabe18a855d077e 0x126c14484b910f5 0x1ce407880d30116))) (q (q (w 0xd0411780750776 0xf1449980f3055e 0x1cc18a855d077e 0x894480422f8a42) (w 0x24d404485e3084e 0x2262e2852100e6 0x8bc25f84bb0936 0xf1449980f10af6)) (q (w 0x148418a855d077e 0xbec0a9843a845f 0x11dc17a81a9082a 0x8a427c84f508f6) (w 0x1484039893511b2 0xb4429c852504e2 0x190404584af0076 0x34c079855f00aa)))) (q (q (q (w 0x157424d83c70792 0xa6431a8521062a 0x13ec27c8321045e 0x3cc2af805504e2) (w 0x8bc14c852101a6 0x148403989350f76 0x22e04584af005a 0x22c49983c507b1)) (q (w 0x24d406983150aba 0x21a045c52100e6 0x18dc120808b02c2 0xcd445383ee810f) (w 0x3ac073855f0b02 0x13d404383c50aba 0x1484039893509f6 0x157c19780d2810f))) (q (q (w 0x1484039893501e6 0x10ea043c0871266 0xec27c849b05f2 0x18dc0b084af029a) (w 0x126a069c08b0482 0x13d406984b9093e 0xec039893509f2 0x24ca043c521010e)) (q (w 0x24d427d80f10522 0x21c14c852100e6 0xdc02480dc81a7 0x178c4af82ac806f) (w 0x1564499871d0716 0x9e407580ed060a 0x1484039893509f6 0x90431b808b02b2))))) (q (q (q (q (w 0xe22024c0870532 0xd4c1db40dd864a 0x24d44af80dd04b2 0x5840af803b00e6) (w 0xa6431b808b02b2 0x14841fd8241010e 0x126c25f808881bb 0x3742f183850ba2)) (q (w 0x226043829906f2 0x176406e84b9072d 0x37639c80870532 0x89426784270935) (w 0x1d404480dd0bc6 0xeec1e283c11266 0x157421e87bb05e6 0x24d427c84f50092))) (q (q (w 0xec016852100e6 0x22c0b084af029a 0x21c14c86370482 0xb4069857a805b) (w 0x25a016c0870532 0x21a201dc4c1097a 0x24ec2ee40498602 0xeac13e826280eb)) (q (w 0x76c12e408784ca 0x30412e408984f6 0x4b425b408b84f2 0x251c4a48446812f) (w 0x34e11485c702c2 0x171c0b485290e3d 0x25143b140dd8452 0xf425b415380e6)))) (q (q (q (w 0x8be01080770353 0x11740b084610e4d 0x148408782290b8e 0x10ea120c7630372) (w 0x177422784f90eda 0x178c10b893684e3 0x178c1c284c10bc2 0x1744119857b097a)) (q (w 0x1222144c5210986 0x133c21385df1162 0x1d8c3a385dd0eda 0x13d411a8149028a) (w 0x85c11485c709f2 0xe1426085db041e 0x8cc2bd84c30ba2 0x57413842918bc6))) (q (q (w 0x1cc11885df0e3e 0x13042ed82910512 0xa260a682290b8e 0xa4611a81410ec5) (w 0xa4438f82770491 0x82c144825f122a 0x8a42e3802d097a 0xe14199420b8466)) (q (w 0x4425b42498af6 0x25140cb42898016 0x22606280888523 0x177203ac72700e9) (w 0x12f401642af88c6 0x130442685e085a3 0x304065859d0ba6 0x178c456826504ce)))))))) (q (q (q (q (q (q (q (w 0x171c01681df05a2 0x25c3b142f58452 0x8a42e38279018a 0x9dc3934097805a) (w 0x4ac3b180dd00e6 0x174c06684b7025a 0xb442f1820b109a 0x13042f0846104ce)) (q (w 0x99404b859d005a 0x25e17a82290b8e 0x177a06ec0210351 0x1d8c039827700ea) (w 0x85401d80dd033a 0xb41058461012e 0x171c132826705ea 0x16c2ac40758452))) (q (q (w 0x25e0cf81ab032a 0x176414388e9032d 0xb40ed82f50512 0x177206ec2290b8e) (w 0x1854226844f0892 0x10402d8559065e 0xaba020c5cf012e 0x11842ac88c90356)) (q (w 0x172402084b71282 0x95c08780dd04f2 0x1d40ed82910bbe 0x173c11485c7005a) (w 0x5f40cb404185ea 0x1d42ec80410756 0x10611485c7005a 0x1c4c2ed87930bb9)))) (q (q (q (w 0x17843d581cf0082 0x171c016807503c2 0x253a020c2d10452 0x49c1d585db01a6) (w 0xb442ec87ab0082 0x1d40f085e1039e 0x10611485c7005a 0x8a42e3854d1191)) (q (w 0x17843d5876300e6 0xe3c2ee409785a2 0x1cc3d585df012e 0x95c2f080410ec6) (w 0x13d403a81cf03c2 0xb4401682290b8e 0x24ec2ef404184ce 0x1d6256826700e6))) (q (q (w 0x213a04bc4ad1275 0xa2411485c7128a 0xbd403987630082 0x8a43bd85c681bb) (w 0x37606e8041005a 0x8a42e3804104bd 0x1c644a785e08257 0x8a42e3802d0082)) (q (w 0x111a0cac12b039e 0xab20d4c72702fe 0x6540d480410416 0x10438c87cb0b92) (w 0x37411485c7005a 0x111c120883281bb 0xb42ec80d30756 0x171c13182f50512))))) (q (q (q (q (w 0x253c3b180410452 0x4ac0e780dd053a 0x10438c85e10f96 0x176c11485c7005a) (w 0xb4438c85e10f56 0x8a42e3802d0082 0x53413885de8083 0x10411485c702c2)) (q (w 0x6c0a540d38bb6 0x12dc06981530336 0x76c0ef83ab0422 0x564016820b0bb2) (w 0x8a42e3804102be 0x66c117821481bb 0x82c38f8153024e 0x171c0208159005a))) (q (q (w 0x20c4b5412b8452 0x8b41c280af099a 0x854046809f0af6 0xb410584f5025a) (w 0x8f2041c7630b92 0x12dc03b8215031e 0xb4105812b0106 0x1040b0815f02b2)) (q (w 0x1d8c11485c704c2 0x12f42f180dd01a6 0x1d8c01684c30ba2 0x10941c385ce8107) (w 0x58401684c30106 0x10411485c70ec6 0x8b41c281308107 0x12f404f85e30af6)))) (q (q (q (w 0x4b426182150ba2 0x1724016820b09ea 0x20c12a85e10ec6 0x2be11485c70082) (w 0x8b41c2803b1245 0x12dc2e4809b0af6 0x171c3b1815f015e 0x12f42f180410452)) (q (w 0xb1411e403b805a 0x9c42ef8999015f 0x5342ec8127031e 0x8a42e3816102b2) (w 0x37601684bd0082 0x82c06e803b0429 0x1d8c0418255005a 0x176c02082290b8e))) (q (q (w 0x130401684c30ba2 0x1304016403b805a 0x17443b285ce8107 0x1cc01684c30bb6) (w 0x376168811d0076 0x26c095c24910c5 0x176c01d80730bbe 0xb425e87ab0bc6)) (q (w 0x12dc04f812a8263 0x1cc2ef87ab0262 0xec10a80830bc2 0x37425e85e30bb6) (w 0x34a041c02d0416 0x20c0f0803b00e6 0x34e11485c7005a 0x178c2e88497086d)))))) (q (q (q (q (q (w 0x34c25e84c30bb6 0x171c04181e10bc2 0x1cc2ef802d0452 0x1d42f040838076) (w 0xec01682610982 0x20c0b285dd0086 0x10e02082290b8e 0x177c0a682710bb5)) (q (w 0x20c0b2803b00e6 0x171c020802d03c2 0xb44aa80430452 0x10644785d28077) (w 0x20ca021c7d300bd 0xb542e740758196 0x34e25684e88107 0x37644183f509ad))) (q (q (w 0x8e2095c2250f09 0x15ea098c9150282 0x15f20a0c58907ce 0x242c8800f0026) (w 0x242a841538b22 0x6563728013001e 0x40a0d5c1591159 0x17da0f0c0130012)) (q (w 0x1a9c009800f0012 0x71409481968417 0x1aa409186388423 0x8be1148250845b) (w 0x16ba120c6130405 0xffc3f842498172 0xa26029877084e3 0x922148c31b0d89)))) (q (q (q (w 0x48c3ec4249817e 0x5340cb42af852e 0x23c2c542c5823a 0x54432342d18132) (w 0x242fe42f58c62 0x1f6217cc00f0026 0x5ac0cc42fb8452 0x1672182c0050046)) (q (w 0x173a05ec0bd017e 0x18ea18ac3df07c2 0xcce16885810122 0x14b217cc6d505f1) (w 0x1b8c00780130012 0xd4e09187708683 0x158432e85c700a6 0x193409186f8870f))) (q (q (w 0xe5e1ed84fc8713 0xc8a1dfc3e70645 0xf0e23882d500b2 0x61a1f0c229049d) (w 0x2840814187829a 0x1643b8409d813a 0xa3c01d40a188e6 0x103614d803a851f)) (q (w 0x105616a846f0641 0x1f92214c32f1011 0x10de114863b0666 0x13f221ec0530ba1) (w 0x604427445d8ed6 0x11de180844a88c7 0x1cc223dc73f0541 0x12e423d44978182))))) (q (q (q (q (w 0x126e11484fc88f7 0x8a4361873f105d 0xa8224fc66b04d2 0x129613485050452) (w 0x127a22ac51b08a9 0xcf4245449f8972 0x3a607485ac895f 0x12d60dc81b30a25)) (q (w 0x133622b82ff0891 0x138e2828229072d 0x162c1f080b901d1 0x9a4252821f09c6) (w 0x18ec36081d50ba2 0x1954335849f0ed6 0x127e23586ba81d3 0x124411489710f61))) (q (q (w 0x139607685ac89c7 0x1dac27144e78172 0x4841d645258caa 0x132c1028479071a) (w 0x6f435f84271002 0x8a42fc8683033e 0x8121c6c4f30c76 0xccc1c68251058a)) (q (w 0x1aec3d880f10b16 0x8a429283db09ce 0x1dac24885d10c76 0x1952128c65501d2) (w 0x3b41ed438d89c6 0x94413585ad071a 0x94607486550ed6 0x162c1c680f107b5)))) (q (q (q (w 0x9443b587b1044a 0x94624880e90c76 0x6f435f84650d75 0x39c20485ac871b) (w 0xb1410343ad8452 0x8a41d68333049a 0x93a1d6c63b03aa 0xe341d6424f89ce)) (q (w 0x10da1d6c6c10caa 0x1b0415680e7042e 0x9ac2d6838d0caa 0xe3632a83ad04ce) (w 0xeb61ed88270d69 0x8a412784098452 0x18ec2e8838d03aa 0xeb2127c6550d82))) (q (q (w 0x93c13585ad01da 0x19542e88229071a 0xe5a127c0e904a2 0x127c35e42518a02) (w 0xe5e114842c871b 0x7b60f781ed0e95 0x7be17782eb0919 0x4ca175c4910f49)) (q (w 0x6640cb82ef8046 0x10b601188a8875b 0x1e4221bc4311235 0xb8421744798452) (w 0x1aea170c41f0846 0x93c211c61d08e2 0x936114824c885f 0x102432a449f83aa))))))) (q (q (q (q (q (q (w 0x2e423c4409885e 0x132e272842f84d6 0x1b0c34384ff0935 0x12e432a824f0846) (w 0x18ec26586c0849f 0x1954204824f0ba2 0xccc2e840e981d2 0x5dc0bf8448849f)) (q (w 0x5fe25e80e882ef 0x1172204c2290e21 0x19ac32a85050452 0x10d416644238d0e) (w 0x132e25685ba88bb 0x138e39087750de5 0xdf4358832d0e99 0x155436844e587d6))) (q (q (w 0x14962e086f889cf 0x1f52294c1590479 0x5844b741a5834a 0x98c45b82648a57) (w 0xa543a5453982c2 0xfac1be85768a9b 0x25cc39144e589ca 0x139627283c50b7a)) (q (w 0x1aa22a9c2750235 0x11ce239855d88e2 0xfac19a837d0e05 0x140436d456587da) (w 0x13f441f855c8b23 0x5640d881988b3f 0x1efc41185808363 0x1efc40285848b43)))) (q (q (q (w 0xccc049857a8b47 0x57446f45bf86d6 0x46c00781e08b83 0x4c00780d083c3) (w 0x172e238818a8b87 0x70e0e181c70155 0x71e33480570ac5 0x15aa2ebc3bd0d99)) (q (w 0x170c132456b877a 0xb540d345c383c2 0x6160c28204834f 0x34224bc0c5092d) (w 0x170a068c005000e 0x1f0c37f45c38156 0x4400a852c8bcb 0x18e411086b08bd3))) (q (q (w 0x2400985428c1f 0x4c2a04611801e 0x8f22a0c00f0012 0x97a309c4890302) (w 0x212c4b946158f6a 0x4540e5461787de 0x49432f46198222 0x187e03983d0824b)) (q (w 0x42a310c2f310f1 0x80a085c2b90602 0x24063461f8c3e 0x3da063c013001e) (w 0x1502321c2ad0392 0xe2c35845418dd2 0x1b1c063438b8b12 0xbe0178066818f))))) (q (q (q (q (w 0x16e2033c3c50b79 0x1c742eb43c5878a 0xcac386456b8ad6 0xfa41f583ed0716) (w 0x1b0c4bd84ea8657 0x10342ae84fc8717 0xfb4206883e87db 0xa0413f80c687db)) (q (w 0xee4253881c818f 0x7144b7455d876e 0x191e4b888b48baf 0x1b0a1b3c3670825) (w 0x15da325c4c3097a 0xfac196806701d6 0x5a2341c6b107de 0x247c431416983b6))) (q (q (w 0x1b162bb870f0ae6 0x8ba0b2c1650895 0x1974379877902a2 0x198c30d865c8d8f) (w 0x1ba603383ea8c37 0x1c36381871d0aed 0xf122d9c5b30c21 0xfac1f786c5066a)) (q (w 0xdf412886be878b 0x94626383e9078a 0x6a21e2c2750559 0xe8a0aec88702ba) (w 0xbfe16482ff103a 0x16e21f4c49b0801 0xfbc4258557066a 0x158438e865e8803)))) (q (q (q (w 0x150c4ba854e8aaf 0x186c2c146118a6e 0x198431286628c37 0x1ffa387c2290b06) (w 0x1c5e0a988b505da 0x14dc2be86250a9d 0x1e603c86368afb 0x94a2dfc1ff0b7d)) (q (w 0xf8c20a42538452 0xe661ef8398882b 0x234a165c2cb0735 0xf8c1e1439b8046) (w 0xf7e28187cc8787 0x2c21f1c5071035 0x102c22a40b1881a 0xb1e16384368817))) (q (q (w 0x172a0d2c28d0349 0x11bc0d3428d852e 0xa2e14587d4834f 0x15920e8c0fd03a1) (w 0xf9c41e440d87ae 0xf5e1eb84e4886f 0xb2a03cc0790a41 0x8a43f242c38586)) (q (w 0xf8e23283e28597 0x692160c2c1058d 0x8c423441a58a16 0xa2e285828a858f) (w 0x2aa17fc84305fd 0x1df4223825f0822 0x16cc22783de88ab 0xf7e0ca854105da)))))) (q (q (q (q (w 0x21da234c3350d89 0xc341ab835d0592 0x1afc215878e86bb 0x782272c5970e06) (w 0xa44351450782f6 0x20e04185da8523 0xf8a02bc0570829 0x213436643e3889e)) (q (w 0x77c045450b8b72 0x9fc14088b48117 0x9dc13a88b48acb 0x189611886468b97) (w 0x105231bc7370fed 0x6043934647865e 0x1af41c285948d8b 0x18a41f186268b2b))) (q (q (w 0x67c0da862b0c5e 0x1b7414886d68c53 0x25a419582918d6a 0x2564053807b061a) (w 0x26c30885fc8657 0x8544a1832b0bfb 0x5ac12a827904b2 0xf44093803f032e)) (q (w 0x18a41568267021e 0xe02195c23507da 0x18ac317862701ae 0x207c36740d78c5a) (w 0x109c26484cb095a 0x142e28587008993 0x1bdc2da884d0d91 0x16dc42686ca8c23)))) (q (q (w 0x21342c646cb8dfa 0x13241c285790b32 0x132628586110d96 0x1aec285c44f11a1) (w 0x138c36086bf0d7a 0x1ee422d87008c23 0x184426487eb0776 0x1bfc28586f888b7)) (q (w 0x1ec22d87050e06 0x95410a8943014e 0x35c0938197029a 0xcac07880ed050a) (w 0x138c31482ad04ce 0x43c08883ed03fe 0xd7846a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2028466291749516073564784185065478),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(22,1491007),(23,2951807828311362617356),(27,3394538712521905414155),(29,516126),(31,96768768655499),(32,8043298378478862450710),(33,1058470166910853254),(35,8707921672960638042284),(36,1058466323049701515),(37,16616688715103144019930474951534026758),(43,3800421136337515962385),(48,11678122127),(49,117659959230615),(51,1116978477548707933),(52,15033958529),(57,16174817343),(58,66195846802871445708161179),(60,16174727231),(63,120960977551507),(65,5839052830),(66,136128234229114510654125435729395507666950),(67,68915671624569631903293594),(68,6899906541816393212043),(69,7121285486198928941203),(74,517961790601289747),(75,4464630041924447232060),(78,7932973744041330139274),(80,355810761995763743),(81,85221816000646),(82,465521978879489530049099808910),(84,1062978719844090060),(85,1026919683100868776),(87,74962293214232303195488424),(88,869297544836341823),(94,85768014356507),(97,707150362641645626),(99,8043649714780571410522),(103,102265051635847),(104,119857237680263),(105,576527280475308092),(106,9150422813659485626426),(107,41210976806738424677766360754228822110),(110,75264561540101164989128888),(116,117660227911766),(124,2089335797133173826439968242941962),(128,873790146729820294),(129,873792345753075846),(130,873796743799586950),(131,124804368777350),(132,14905419600110310195234),(133,8670956114573656211590),(134,873797843311214726),(141,107214464712872),(143,396364600662286361),(146,8855274904080005603375),(149,4464503913093844484121),(151,101717040808103),(152,8375664084311025746090),(153,100066833784966),(156,7301964596778011540718563023716422),(160,10201325592),(169,810742502202212376),(170,2150183021712667094620374800023562),(171,10994736881380184383498),(174,72544220164512025180307629),(178,1058470170803527819),(179,105565398171712),(180,8633945524040772264110),(181,1053944578930204810),(185,9150548930945954291766),(187,129206173704365),(191,136903560478806),(194,33549979142802918573727766),(195,6309281903255759478822),(197,33249260347934903160397838),(202,1053941280395296874),(210,544971292731105297),(211,3837386685927263756335),(212,1080993118353236138),(213,846779546028318867),(214,2271877479334687806636249575604240),(216,842269349196734606),(225,8892357563211104788625),(227,864770297587687439),(232,2028404386284037923462673126735878),(233,8892357587952331268290),(236,2312442300355490579888528234397714),(240,1026919682631098536),(242,1089971177462849682),(243,1089973376486105234),(246,1085473625216540847),(247,132504641470601),(248,1121502422705234089),(257,95663820357678),(261,98967590600782),(262,544988887064764445),(264,8892199934474763706503),(276,516155),(278,100060793004071),(279,32989308600346),(281,12416393279),(284,124806650757288),(285,4464630033125401395229),(286,1085496168627437740),(288,102266259095598),(292,981870484633411611),(294,32989308665898),(295,963870386016665623),(296,329433212360163916108500661181794837315646),(297,32438948806682),(311,131957167513787),(312,4243233079294843084879),(313,8043694750228364476572),(324,4058499894839288782865),(325,66524816007216),(326,463901001410535438),(327,532543),(328,8929233057853083484248),(329,481917598876016666),(330,68915893012529460567990440),(343,4243215040154167599151),(344,1062978716488294539),(345,34760196396652087761690653),(346,194621209395299),(347,13423403142),(349,517963990765395997),(351,14794739153262386675778),(352,9187564041576979701936),(353,8892389116998885998797),(354,96768767647783),(355,7121285486199667286183),(357,517946396499173398),(359,129758144315435),(360,963853886832238615),(364,136355684065397),(365,14362935495),(366,8670843516337842946223),(368,891353100192628361903986769958),(372,132506990485680),(373,16308289622),(374,9150675030637351862389),(375,100066833784975),(378,8633913996085943459883),(380,1008905284121591904),(381,517946396499173414),(382,12175328519691929477130),(383,8929282601847367581901),(385,119860459298954),(386,70729023428980979902242951),(390,1053962723422060682),(392,130307833176236),(393,8412701700842472407194),(394,778331),(395,131957301944492),(397,4243215057748501389391),(408,8264979100320383098938),(409,963870386016215063),(412,103366643826731),(415,8892393616199057277072),(416,98967590600806),(418,8412728726838417309849),(420,9187505493132019597506),(421,9187505488733100589209),(422,33249260460538639820251153),(423,12470512453668838203410),(425,33249260316405857410867214),(427,1089988771796639890),(430,73148646149317537614151818),(433,1085473625686335657),(435,134706416558260),(436,554649731628932749302346252334),(448,544998784414572632),(451,56220363769801333514043439),(452,1116992771199459367),(453,74962330004079379430948924),(454,128657222656086),(455,576524531562012732),(456,8412728726839155589314),(459,32438948716573),(460,481935193277063238),(461,6973707030560253272199),(462,481935193209561117),(463,8892384613399460028624),(465,8929215044004330766538),(469,8412557571359201657000),(470,819751900950118568),(479,4058639521273291726862),(481,3800421135787424604191),(482,869297544769216688),(488,1080987068824666158),(489,72845455270019982231797816),(490,4058644027621698166801),(491,9150287701275235328087),(492,62128917282895),(493,1835103),(494,414381199336292426),(495,5030636817228811453038718249828449),(496,32989308665882),(497,544997684500291632),(498,544988887534731344),(500,56221692214658295537713246),(502,8590704687),(504,508960090381549585),(512,72541305209617469458333784),(513,869297544769167533),(514,1859799),(515,2040035),(516,576522881623375931),(517,277331515939561726010775109666),(518,74962255829776474208657425),(521,134706416484532),(522,463918595744325646),(529,117660630597718),(532,38689795687283580134096913),(533,1090003059340124272),(534,128105319817359),(535,517946396431867933),(539,576522880012501023),(542,963817602411536399),(552,50033282244637),(553,9187325328253854843050),(554,4766925864093507155963178103685288),(558,72846377841457033391915177),(559,109413622153383),(560,1859767),(561,71636012991137276994363562),(564,614091408352721037270878715985),(569,909359),(571,1058470171944239243),(572,517946946456313882),(573,4929155430059324588629905216356412),(587,7896048723000072126550),(589,70376126922811),(591,517946946456313898),(594,4362559544),(599,1085497267669303441),(600,66196141802131443843579992),(602,8892294512816187367510),(603,80273610948638),(613,1089956879851757596),(614,1085496717511073962),(625,16108044399),(626,614091408353036310687351963704),(627,1117012562409168984),(643,1067478468093370536),(644,436884901674221593),(646,544998784414605404),(647,463919145969901590),(648,1094477526070542490),(649,963869287847886934),(650,15089887040847405711394),(651,1121528814205796553),(652,14499591230488700059682),(653,14647165183078376472610),(654,14315123807345938333762),(655,14499591248083033849922),(656,12886392895),(658,9150161587290120110142),(659,846779546028163211),(660,72846414752945833545949355),(661,75264524443924093216317609),(662,80273610948710),(663,869297544030929050),(664,3187043),(665,14647165200672710262850),(666,14942313105852063088706),(667,1089951383434608754),(668,71031476294353117611524250),(669,3187019),(672,1080962878159519856),(673,702641815480746012),(678,596756014828556813113423683752),(679,1116972981198831736),(680,1053922586415644778),(681,7195099487391207227560),(682,6510305368),(683,72542412014244849399824442),(685,396364600662482975),(686,73451099037210425460940954),(690,9150454359203144507512),(693,72543592605865566811168856),(702,5030636790629196605387823689228344),(712,131956428775520),(714,8634040080387332194393),(719,70375052918831),(720,1116992773347090489),(721,1116998270905163831),(724,1117025214578155693),(729,810742502202245148),(735,83568722632727),(736,1085496717980688557),(737,68916815340722098231640220),(741,9150454359204419666040),(747,1121528814071455913),(754,9150639005139001606187),(755,810743601982406702),(756,13087326310),(757,819735405792378934),(758,837749804301860922),(760,864771402066083904),(761,65893393987040002136227978),(763,80273610948686),(765,67706745750898610778406958),(766,41210976767108927476431631305810165820),(767,1085496718383251629),(768,4362559536),(769,3948026620172099510298),(770,522470887317274653),(772,391843957598208031),(773,1085496168627699916),(775,1116992768381034553),(777,1085496168627544240),(778,56826413369817163788238870),(779,5756032739718975963224),(780,1080963428250927248),(781,74962256091015489501216824),(783,1008912431080783918),(784,914292852065034257),(785,1022377595532795942),(786,5030515482480349862144108674138174),(795,120409610993820),(801,72846045642424524179996824),(803,4169428079254035374094),(805,12281905238),(808,833200019615301654),(813,544997684231815238),(833,74960521835846190230126680),(835,1753183),(838,106114683740217),(839,990912328639324365),(840,4722911482203211227161),(866,8855504637700055998634),(867,8633913981795513630767),(884,74959156776784735723307096),(899,925807),(900,427877702486581265),(901,1117015860474355808),(902,74962255901846712965906520),(903,74962329877991784339464248),(904,576522881623375934),(905,1058448728514674830),(906,33249260347934903160397866),(907,5030636799092636708499945234620472),(908,1094478076094898346),(910,508960090515767313),(911,98967590600734),(914,8965991420966902775942),(915,1080993118353195178),(916,4624869764775942602002249773301894),(917,1085491219280551951),(918,1085496714558021771),(919,576496490592559160),(921,4243016880121228550169),(924,14765744323),(925,4243030392569378160662),(927,9150548936445525671993),(929,9150593972441799458873),(930,64684652643872754857623598),(931,1058448728581857446),(933,1085473625686343855),(935,16644571265),(937,16644833409),(938,131951596937240),(941,770176016668516450),(943,11677720622),(944,909342),(945,12886327359),(947,16643981407),(948,7896071203059352993814),(949,14362206294),(951,8634085096041432768608),(952,4058499894839288782862),(955,869295345141883022),(956,102265051201563),(960,123159933321309),(961,576527280475144248),(963,35738289111069),(965,74960522106096258035064984),(966,542264285094298315371699388458),(969,522480785875066930),(973,4464621031426389434448),(974,981884780365078567),(975,8080583716079693357154),(976,544998783340437529),(977,8929066404873044705419),(978,7651246166),(979,427872754617172006),(980,1049409090042626104),(982,65977879126102),(983,16711041110),(984,8053997654),(985,828762947891413043),(990,806178421918326806),(992,8892199940523017183388),(994,3468402267056396263453),(995,3800308533151081553942),(996,33249260347934903093248014),(997,1982691),(999,129207784136843),(1001,129207784038539),(1003,1058448728581857422),(1005,16710811702),(1006,270248416054075421),(1007,436900846807556125),(1008,3800457151388492054542),(1009,252231819058208793),(1012,534855084482612822847412166694),(1013,990912328639144083),(1014,103915594293390),(1015,819751350858530950),(1018,851250702679785520),(1021,864795043848069276),(1023,4464634536725028732953),(1027,12885680192),(1029,8412728729038447247554),(1030,1058469622188753101),(1031,864776894657568827),(1032,4722911482203815600184),(1034,8117553783566343815315),(1035,1085495067505336465),(1036,8892375592999354007644),(1038,1080993118353596618),(1042,409863304178450463),(1044,8412584591307564245134),(1045,436896997308817433),(1046,8634067138824709439682),(1047,544971293200973880),(1048,1085497268139204777),(1049,7158129430352400441490),(1050,481939042305957930),(1051,134702725243050),(1056,1058442681200779430),(1057,1085496717980950733),(1059,1058466873409495179),(1061,576514084926324765),(1062,544998782937825309),(1063,7158183480145401471146),(1066,1058448728716075162),(1067,1121520017039089872),(1070,1089975025887764626),(1071,576514084456497177),(1074,8929066404872709161106),(1075,8929070911221921120426),(1078,38690090862213657396961305),(1079,123706736320575),(1092,1121523865061097589),(1093,102816485294234),(1094,819754099772031030),(1095,517963990832963606),(1096,4243161012903637934105),(1097,100063007858742),(1098,1117025214578163880),(1099,1085473624813813926),(1100,12214722614),(1102,1058449279075868826),(1103,72846451542859436610936974),(1104,616566986015765833424005963970),(1105,1094478076094881962),(1106,1058470171877130378),(1110,103366643761299),(1113,1103514961828012178),(1114,1116991675178483832),(1116,864795044317896860),(1117,9187505475537685807239),(1119,7158124910807975280774),(1120,73147133372170714242826386),(1121,5030567478077582940749641472786480),(1122,1085473625619234989),(1124,8855495625550381531290),(1126,4464634545523806363673),(1127,1008906378531954727),(1130,129207784546474),(1131,9664061455),(1133,396364601467789343),(1134,102265051004955),(1135,1085496717980573866),(1136,508967238281003088),(1139,8412584591307564245127),(1142,8412526042313250930856),(1143,7158183480145401471149),(1148,846779546699489450),(1152,544999333566079032),(1153,864790096045736000),(1154,58035339234529919429312576),(1156,1058448729185902765),(1160,963875878675734592),(1161,8670996655217579475082),(1162,102816753819818),(1163,842269349196808334),(1164,1117025214511055021),(1165,72846340947976033335263408),(1166,119857237205085),(1167,1089950282781990928),(1168,1089990964712218714),(1169,544999332492337208),(1170,73146911988722732079726738),(1171,963870387493060671),(1173,819711762869313590),(1175,8670987648018593210506),(1176,1058470170803527855),(1182,72846340763301508094984358),(1185,96768768532615),(1189,1085496717980590253),(1190,72846193360509896266252482),(1193,990912328639144093),(1195,1117015863091470423),(1196,1117015867252736089),(1197,123709823844433),(1200,128104850071694),(1201,9187564044872226013353),(1203,963875885588070463),(1204,1008921775722152029),(1206,1053963273782313164),(1207,1121528814071316649),(1208,66527836225598),(1211,8744810635517526139046),(1212,130305752514731),(1214,869298094457921712),(1217,544998783004925981),(1218,119860794843274),(1224,16175112368),(1225,105565397893184),(1229,792729752825888902),(1230,3833835984402119874921965525532815),(1231,7158129430351393734795)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577808,get4 s2577808 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577808 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21bc2bf88cd0c4d 0xf44317861d095a 0x6d4316862b0406 0x3ac02f432b87da) (w 0xfc0b082850736 0xf44093819b032e 0x8d4156810f0222 0x1326093874688b7)) (q (w 0x189c2bf84ad10d9 0x18b4315862f0c3a 0x3c407682850992 0x43c08883ed08b6) (w 0x8d419582ad01ae 0x8d60ef810481af 0x85c17c87170c49 0xf7e0d783de8657))) (q (q (w 0x116e10a809b0be5 0xeac0ed83df0da9 0x57c22d43df835e 0x143436c445b831e) (w 0x97a285c6dd0db6 0x15da1efc3df08b6 0x103636f86c3081a 0x195c32a82b30cc1)) (q (w 0xec1ef86590b4a 0x142a159c7810452 0x3dc20682b304a2 0x6ec15584e30f02) (w 0x1bb43c986e28567 0xb660e783ab05b2 0x1b6c36c83e30dad 0xf7c2b583ea87bf)))) (q (q (q (w 0x1b7a22dc959033e 0x39c4ac845b0e1a 0xa42159c1bb0566 0x8dc4ac878107d6) (w 0x247c1f8842a8523 0x1ffc0a943f19246 0x15ac1f8415385da 0x1b6c1c086d687e3)) (q (w 0xfc44b8442b8dba 0x1b7a1f8c4e30856 0xa4407583f109ce 0xab410b823712b2) (w 0xfb41e880d70566 0xeac16c86e48523 0x155c06482610567 0xf7c07b84fd0452))) (q (q (w 0x6bc0cf84e312b2 0x6ec20042d98376 0x23821f8c0e7055a 0x15a42278427066a) (w 0xdf435f86bd0d76 0xab40dd84e307e2 0x17ec04f8214866b 0x98412f82c70196)) (q (w 0x1b5417c86590756 0xf4415681af066a 0x8a412883de858f 0x35c16c80e7058e) (w 0x6ec0cf829109c6 0x9461f683d1055a 0x19c38e80e712ad 0x1b0c3818577081a))))) (q (q (q (q (w 0xab40dd82510dbe 0x54a128c3ed07a2 0x186c064826302b2 0x138c07b89710452) (w 0x1742be42c7842e 0x5640d580a500b6 0x8dc11882170656 0x13f411b82170e1e)) (q (w 0xaac11884e3058e 0x1c2c48040a5846e 0x1b7436d84ad12e2 0x29610b84e3014a) (w 0xfbc03380eb08d1 0x29436f870307d6 0xa44128823712b2 0x2961f683d101ae))) (q (q (w 0x19620d5c16108a9 0x8a432f85610e3a 0x19541be865884a3 0x1ab2128c22904a2) (w 0xa4638386f508de 0x94612882c789fa 0x198c38184090df1 0x6bc0dd81ab04a2)) (q (w 0x213a128c7cb055a 0x1962137c16104de 0x1c3a16cc2f91212 0x8a416c81531212) (w 0xb1c11b8231042e 0xf4405280d704a2 0x1a0c36f415387da 0x94411b895902a6)))) (q (q (q (w 0x2941f683d101ae 0x54e25688cc814b 0x18bc30e86270afe 0x1aa2128c62d0c56) (w 0x138c1f185710852 0xcae28786ac85b3 0x23416c86f50d7e 0x1bec1c086f285b3)) (q (w 0x164a16cc2d90dfa 0xf8c35d433587c6 0x165a19ac335070a 0xcd41efc6bf070a) (w 0x63c10a82d90b2a 0x100c0cf82b304be 0xfb412880b1055a 0xb6627184fc8567))) (q (q (w 0xcd635d83850b25 0x3cc06b82b305b1 0x97a159c0a501e2 0x1bc420183ab0eb6) (w 0x2c427e42d9889e 0x1bfc37c83ff05b2 0x94415987050e06 0x29407880d707da)) (q (w 0x3541c0425189c6 0x1954330865f0cba 0x138c4b8822901ab 0xb6624d86628567) (w 0x3c427182510566 0x5740e54251814a 0x57420181aa82bb 0x9ba058c0b1055a)))))) (q (q (q (q (q (w 0x80a0aec1ab035e 0x1972058c15d0162 0x1954330865f02a6 0x1aa20a9c6630b06) (w 0x57638885db086e 0x165c2ef80910655 0x8a40ae86f50d7e 0x15e44c1859882bb)) (q (w 0x16b4135838a8357 0xfec1dd81ab070a 0x1194213847d064a 0x57419a83df06f2) (w 0x1c1c4b8415d82a6 0x85c27281530452 0x5760ae819f055a 0x57438187110df1))) (q (q (w 0x94405881530452 0x3b406b83ed0f96 0x29605280f301e2 0x16cc176860509f9) (w 0x9e413a827705f2 0x8342d240b184ce 0x13f411486550cb2 0xa041f4415d89c6)) (q (w 0x138c058815d04fe 0x1b7c03384ec82bb 0x1c0c37f844f0aca 0x16920aec26702ba) (w 0x2c433086590476 0x2c6133822909f2 0x6ae13b81610e4d 0xb1a058c0b1058d)))) (q (q (q (w 0x39c0a9c1530452 0xf6435840b18162 0x1b7c2b2870300ce 0x1f2c0ae81ab0162) (w 0x29406b83ed07a2 0xbb41c7854080cf 0x99c13a8277032a 0x2c424d80d48163)) (q (w 0x172c16c40b189c6 0x179a058c4e30162 0x54c13a82770356 0x19c07887cb0162) (w 0x19e1f680d7014a 0x23b40d8806d07a5 0x6f410b82311322 0xfb430f80f70c86))) (q (q (w 0x2964ac806706c6 0x294058c6e90dbd 0x1d2c30f40a592b2 0x22442e640d5846e) (w 0x30c24b86990b0e 0x824045825d1066 0x5ec0cb80a5025a 0x8c444a899111da)) (q (w 0x92c30f874b037a 0x19c06a895906c6 0x11ac37b408b87da 0x2964b887830dfa) (w 0x1cc05285250dfd 0x22544c888ed08b2 0x1d2c0de82170462 0x25641b1808b0482))))) (q (q (q (q (w 0x22e1f6806701aa 0x18bc31683690405 0x1ec4b484ec814b 0x122c10a844d014e) (w 0x1b402e825504b2 0xa540938777032e 0xfb4052899101ee 0xaa4153826700ce)) (q (w 0x17f2052c08b04f2 0xfc12a82151286 0x264414a8127032e 0xaa415382670c3e) (w 0x19c1f680a504f2 0x2bc44a40a58116 0x2be1148330814f 0x30e36b846f0d45))) (q (q (w 0x34e30b80d30db9 0x35642584cb09d1 0x2bc06a80c309f9 0x99c44a80b1089a) (w 0x2943e089590552 0x2be033808b054e 0x23b4093899d0eed 0x2bc075827f0502)) (q (w 0x29412082a91322 0x19c04582a707da 0x99c06980b0815f 0x150a058c895089a) (w 0x26c25b85ed0fba 0xfc10a814d0736 0x26e13381970336 0x2ca018c1ef0061)))) (q (q (q (w 0x26c09680310426 0x7b40fc80b106f2 0x1f0444a8181050a 0x90405780ef01ce) (w 0x22c15382a9014a 0x23e2018c06707da 0x1d2c4be88ed02b2 0x22e0de899106c6)) (q (w 0x95410a894300bd 0x49c3bb8197007e 0x3cc04582a7052a 0x16a2045c1bd1322) (w 0x23b4107819702f6 0x26441b1874b12fa 0xfb40398203037a 0x26740cd409b80ce))) (q (q (w 0x13a41e084ca814b 0x2be274892109da 0xeec256807f0a6d 0x198a058c4ed09d2) (w 0x34e2de85e30fba 0x110c06980b1015d 0x1cc101814d02c6 0x662057c44d07da)) (q (w 0x29409680af0086 0x1f2c44a8181014e 0x26c13382a70f82 0x1cc10181bd0116) (w 0x19c01880ed01e6 0x1b22018c4c107da 0x1de41494067877a 0x1ce379865d0b6a))))))) (q (q (q (q (q (q (w 0xc2045c46d0d51 0x9f412e40318986 0x9840ef81028137 0x58c23b40a584c6) (w 0x5840ef8264815f 0x19b430186688163 0xae408240d38cee 0x2c40b082650896)) (q (w 0x14b4235855081ab 0x6e4093819681af 0x29629380a482a7 0x576235846f0d55) (w 0x22e0ae808b0de5 0x57632e846f0ca5 0x1a820b1c9110cd1 0x16aa0cac6c908de))) (q (q (w 0x1a820d5c5b508de 0x6c618a85d307ce 0x1a9a0e5c1f50429 0x1aa20f7c5d907ce) (w 0x1ab2104c5db07ce 0x17da106c5df07ce 0x256a109c4b707ce 0xf9c357423786f2)) (q (w 0x17741f386aa8477 0x8ee11d85e08483 0x196a128c79b0481 0xc3c1d1425587fe) (w 0x1044243425d8592 0x2374149427d881e 0x1a1a140c5ab0ca6 0xd543f542938986)))) (q (q (q (w 0x4400a82128567 0x194c1f385c6858f 0x159c1f3855885b3 0x25b418083b285db) (w 0x17141f38638861f 0x2c16342938526 0x8ec2798782858f 0xe540a0822506f2)) (q (w 0xf6c42b876707f6 0x20b218ac2930d0e 0x3c4403432b8d1e 0xf6c11282210282) (w 0x74c10643318526 0xc94195825106a2 0xb1c0f783db062a 0x1a1c10484bb0ece))) (q (q (w 0xe441ba880c84a3 0x84c03b8376862b 0x201a03bc687056e 0x92c06780ed0e5e) (w 0x33e1ed84fb09e6 0x22109c7a70525 0x97c13a82a70296 0xa400f8213039e)) (q (w 0x201c3f4833103de 0x1d43af81230e12 0x11fc24184590886 0xcc4149868709f6) (w 0xb1c1ed833d05da 0x1d7c39587e0803f 0x7c223814d02c2 0xcec03b80cf05b2))))) (q (q (q (q (w 0xcc41fd82090526 0x203418783b3076a 0x2044106401f87b6 0x824279801f0053) (w 0xa200fc4ad0662 0x12b400f835103a6 0xb1c0f7868709e6 0xf6c19883fb0412)) (q (w 0x12ec3b38251062a 0x7bc11d82c7080a 0x12fc0d883db0d0e 0x16fc127401f8d0e) (w 0x33e25d876680ef 0x13cc40c414b8662 0x13cc3d4801f0776 0x12b41048029095a))) (q (q (w 0x33c0a5823b09e6 0x1a440a04029897e 0xebc1808377013a 0x113c120881d088e) (w 0x12b421388e1089a 0x101425d87670412 0x74c166820d05ca 0x7bc11d8293058e)) (q (w 0xf2c1e684f709e6 0xf6c01483f3064a 0x6c434384bf003e 0xa61c28588803f) (w 0xa9204ec3550619 0x7c27e40cf8b42 0x52e2d186328283 0x6c627f85010e05)))) (q (q (q (w 0x126a0f7c01f07d5 0x11bc33a4209803e 0x141433c420d8cd2 0x7c1d442138a02) (w 0x906282866c8477 0x93e2d584510b9d 0xbdc2db84510bb9 0x94600f83a7049e)) (q (w 0x31406081031065 0xade28186a28527 0x213a163c15f0205 0xb66150819f04ce) (w 0x1922172c01f0b3d 0x1642176c6f50246 0xb64152430f8a06 0xb6600f836c854b))) (q (q (w 0xdc2195c01f07dd 0x7c1b94331803e 0xd4600f836e866b 0xc8218fc01f063d) (w 0x7c18e4321803e 0xc8e00f8322863b 0x80a1aac01f12e1 0x7c3ef4203803e)) (q (w 0xdb600f87c486d3 0xc21b7c01f07c9 0x7c0694031803e 0x7e00f84b081a7) (w 0x1bda1b8c46b0281 0x166404886af0a1e 0x141433d85e101e2 0xdd616a86f686e7)))))) (q (q (q (q (q (w 0xe7415a81390ded 0x1bac263847509e2 0x10e430543778d5e 0x202c1e682fd0862) (w 0x1b3c1a783b30002 0x14fc298853b06ee 0x147c15f851d0a8e 0xc841798343064e)) (q (w 0xdec1ba8323066a 0x1a6437684f10706 0x15d402a86970dd6 0x166404886af01e6) (w 0x141433d85e101e2 0x16ea000c7af06e6 0x141433d800101da 0x1bdc20a87b08003))) (q (q (w 0x419286af098e 0xafc02a85e0857f 0x1abc000833d0aea 0xafe32882ac8003) (w 0x1de19980770b89 0x18ca1a7c5050cd5 0x14142c243738a0a 0xdde282867486eb)) (q (w 0x19ca1c0c3870c61 0x141433343838a0a 0x24e04983308717 0x19a20e3c505038d) (w 0xd0c19a438f8a0a 0x11640bb848a872b 0xe8e28285c882ef 0x1cac08e819b0405)))) (q (q (q (w 0x13c420a842100a2 0xe9e16a832509ea 0xbc2000c4b90001 0x19721d4c0250036) (w 0x1aaa1d7c5b504d6 0x105428942818502 0xc941a0820b07a3 0x25341fd84b311ae)) (q (w 0xf4e0e081c50e72 0xeba1ecc8d70829 0x13c427781890672 0xe407c433989ea) (w 0x2540c483c302de 0x48c31a864109de 0xb5427a84f10ee2 0x2540c585c4812b))) (q (q (w 0x173a04ac4f509e2 0x174207cc22d0ee2 0x3e404a863b06a6 0x113427888d70672) (w 0x104c24381e903e6 0xf4c1dd83cb07ee 0x424884d70956 0xab40cf80f301da)) (q (w 0x12ec27a874b0406 0x235c1a94095897a 0x542e685e90bd6 0xfec405800b0022) (w 0x80c04a8431090a 0xab43a580f3033e 0x25625e84f509e2 0x122c31b81810aa5))))) (q (q (q (q (w 0x3741fb880b0866 0x5be15482c101da 0x62e46283d10681 0xf64322877908f1) (w 0x235c07c80e90702 0xbcc18f433989e2 0x10cc26b835f0766 0x3e419c82750316)) (q (w 0x12f425d826709e2 0x13c418f418b91ae 0x14d4025802e8673 0x21410383c903ae) (w 0x684102821b0212 0x17d42d585670b12 0x48c19c86a50cfe 0x18e2017c8d709ea))) (q (q (w 0x1f6c2af85c5069a 0x12ec03b84f1005e 0xc7c354402f897a 0xbcc0858019005e) (w 0xed41d987eb016a 0x10cc4b784d706be 0x235c1ac84f1026a 0x82c1a68016805f)) (q (w 0xd0438f8513001e 0x231401780090026 0x1b1a00bc4bb09e2 0x1094017c281074e) (w 0x5e40c088df0912 0x101c00b80e9050a 0x12f425d82a904ce 0x25341fd83250316)))) (q (q (q (w 0x3cc248816f0e72 0x404a80ed01e2 0x11fc023802e802f 0x9d426b80e9084a) (w 0x60c00b81150966 0xaa40768267080e 0x1ce44a684bd0976 0x124404a816f07f6)) (q (w 0x96432e40178002 0xc4c05a883308f2 0x15418f82f300fe 0x1aa42b885db0c8a) (w 0xc9439c826709e2 0x135c21283a6805f 0x6643f681e10966 0x3a43e0841500a2))) (q (q (w 0xc9439c894d01da 0x13d400b8203005e 0xb04248816f07f6 0x25407982a90976) (w 0x17a017c001097a 0x24f43eb88470252 0x100c14a843312de 0x237423c86528097)) (q (w 0x80c025802f0c72 0x99c25e84f5002e 0x5bc15480f301da 0x5e0008491012a) (w 0x121c39c825d0691 0x5c26983f907ea 0x5e25d80010922 0x13d41a087c71119)))))))) (q (q (q (q (q (q (q (w 0x1dc11f8243042e 0xbe25e82450976 0x1164140841500e5 0x1224076872b005e) (w 0x1354155848d064a 0x12e25d84bd01d2 0x1ce44b82ef0331 0x22b412f80cd0209)) (q (w 0xbc025802b0a5e 0x1cc1018061025e 0xfdc28382db0e72 0xb0424684890066) (w 0x3cc15382ab00c6 0x90c25d84bd09ea 0x5c26a823f048a 0x80c02b86a6802f))) (q (q (w 0x7240de83250ade 0x1b8c4c8827d0d72 0x5e27a84bb002e 0x266a015c2d50125) (w 0x1354244402f8266 0x5e40bd82ad0067 0xc1445d854c8097 0x4cc01181990096)) (q (w 0x153202bc96f1322 0x12c476816b047e 0x25bc02b803f032e 0x11fc054403f9322) (w 0x924117404b866e 0x174c05e822e80af 0x2ec11d405780ae 0x195c2e385a5068e)))) (q (q (q (w 0x12c1fd83bb00ae 0x425d84d301d2 0x228426b404b829a 0xbc005804b00af) (w 0x3cc3e0828503f6 0x26443a5826701da 0x5c01f81610f96 0x23b2017c0010922)) (q (w 0x24ba025c243047e 0x8c09987c10fa6 0xbc07681970332 0xfc3e589910096) (w 0xbe0008491002e 0x1860cb842d0331 0xbc22c815b0912 0xd1c127402f807e))) (q (q (w 0x18f201fc69f0d42 0x18e36486b3034e 0xd1c2d6839d0d79 0xf041b6407384a2) (w 0x174c2ce85c7068e 0x11e425e863c80ff 0x1fc12485af04d6 0x25600b80ed0002)) (q (w 0xfc16a84510b69 0xcd401fc34706d6 0x400b807f068e 0x25432b412f81da) (w 0x11442bc4095802e 0x2541a3812f0122 0x407880ed00fe 0x8b203fc17f002e))))) (q (q (q (q (w 0x13d4278818d0642 0x1fe25d807e812b 0x1aea031c07300c5 0x1ce2e8863b06a6) (w 0x1043b8888f0f39 0x15a2020c4f100e6 0xfc364412f887a 0x6341168095082a)) (q (w 0x176a01fc4f509e2 0x13c401f85c50f92 0x34492403f89ea 0xfc0a688a50f9e) (w 0x25bc24688d7064a 0x9d44c885c30866 0x5c07980ed0552 0x4248807f097a))) (q (q (w 0xbdc1ee403f880e 0x18c2e985dd068e 0x109424283fb0776 0x3e4020837909ae) (w 0x9cc0f9844b11ae 0x3b4278825f10ce 0x12f403b801701e6 0x12ec07880010922)) (q (w 0x10603f82ad033e 0x235c27a84f10311 0xab40cf8041029a 0x1fc46280f3007e) (w 0x1254170403f880e 0x146422882070a8e 0x6340b681a30436 0x4bc0918073040a)))) (q (q (q (w 0x162c2e8863b0d76 0x1adc35985ad0ad2 0x131c278803f0bf2 0x5c23a80f301da) (w 0x3c400084bd00ee 0x5e27a82030976 0x219c4c885070911 0x8fc15582a709aa)) (q (w 0x1fc25e80170486 0xba00bc0010922 0x5e25e8017037a 0x8fc017c5010a81) (w 0xaec35f403f8486 0x140436685b90bbe 0x1d440a88c08083 0xeb40a180dd0e72))) (q (q (w 0x3b401f8041055a 0x219a031c197002e 0x18e031811504ee 0x10ec17984d90f3d) (w 0x1bd41ff84f1087e 0x96402085010df6 0x5840ac803f055a 0x5c0768063029a)) (q (w 0xfc2808700807f 0x1c0201fc4b9002e 0x1e32020c5010082 0x136c042406389e2) (w 0x88c00c849909ba 0x1bec304810507fe 0x6a40e780b5019a 0x181c12f88ad04c6)))))) (q (q (q (q (q (w 0x140434a86e70d26 0x73c12d806280e7 0x88c1024063829a 0x137c27080850242) (w 0x32c45f80190876 0xffc0318261016a 0x6440b0815f0df6 0x1afc37a8073029a)) (q (w 0x192434a85970ae6 0x16e42ef86930dce 0x140402087010c0e 0x3b427a84f1080e) (w 0x3c403b801701e6 0xfe01f84b90552 0xb3a020c0c9010d 0x12f4018406385e6))) (q (q (w 0x1fe006899e80e7 0x21619a80e301a5 0xb5421c83a50b92 0x34e3238678812b) (w 0xcc206ec1630661 0xcbc2b140e3870a 0x13240a981b70cf2 0xc8417b867702c2)) (q (w 0x8a432784f90646 0x21207cc5210ec6 0x244407c80510e26 0x19ac1a383a50b92) (w 0x1d8c09384c10cf6 0x19a4114864f0a42 0x77c12d835c810b 0x16141c2876881f3)))) (q (q (q (w 0x2343358521013e 0x32c03d830c8243 0x1ec09085f080f7 0x3e410a84bd0cfa) (w 0x13040af86691222 0x193c2908763024e 0x216042866d0452 0x12f433a82550cf9)) (q (w 0x54c33c86691222 0x130433d8677010a 0xc82042c5210ec6 0x19a44888563065e) (w 0x54c02881b70cf2 0x2140b087130992 0x49c114864f09f2 0x148426185210ec6))) (q (q (w 0x31404d8902810b 0x226114864f0112 0x99c066884d0cd9 0x169c12f82650cfa) (w 0x8a43278089097a 0x12741a389928113 0x19b4225867707fe 0x1f2c33a80cd008a)) (q (w 0x57c33d8089039e 0x2143b182290c9e 0x12b40b340458a42 0xac433b83ff0932) (w 0x21c05288b90302 0x19d40028667008a 0x19ec04483ab039e 0x19cc290876302be))))) (q (q (q (q (w 0x1304114864f010a 0xd1c04a40458a42 0x130c497866b0cee 0x8a432786750f96) (w 0xe9402285210ec6 0x21e29084c10cf6 0x1740d980d30ac5 0x24140ce819700a2)) (q (w 0x77c1d581050cd6 0x19cc10a84c303b6 0x193c02280850cce 0x14843b186750452) (w 0x29c04b86788113 0x63c13386770cfa 0x29405884bd02b2 0x17c40ef80cb04ca))) (q (q (w 0x199c33d8089025a 0x21c3368045010a 0x14843b182290c9e 0x1ea042c5210982) (w 0x19f203dc0cb0162 0x161425e816301c6 0x19ac03d85f1013e 0x19b4042808d0986)) (q (w 0x8a43278045010e 0x11633485210ec6 0x172403dc09101b9 0x161425e867d070a) (w 0x1484261866b0466 0x5843f74045808a 0x21e25f866a810b 0x22622384591191)))) (q (q (q (w 0xe841ba850500f5 0xde43a78393069e 0x15a03dc3a300d2 0x236088814506ce) (w 0x193a04ac0990745 0x25419a40978a0a 0xb5404dc4bd06e6 0x9041a3838f06ee)) (q (w 0x1d3c1098001069e 0xb541ca409f80d2 0xdcc04a838f06ee 0x2961a7874f097a) (w 0x2941dc80b504a5 0x7543e5844b029a 0x27c25e8373012e 0x84c03480010922))) (q (q (w 0x117c17840a58e9e 0xe8a058c133003a 0x13d410181230142 0x292050c19f06ee) (w 0x2840ce87130886 0x12f404683730162 0x202c21885170582 0xfec1c7838b013e)) (q (w 0x1a400084910706 0x2363a7821300f6 0x9c4050c5050ced 0xe3c1a7839f084a) (w 0x41c183fb06ee 0x1d3c109807b00d2 0xea4035805e814b 0x202c3e984310582))))))) (q (q (q (q (q (q (w 0x1f2c052808d013e 0x12441c1838b07f6 0x1a43a782130002 0x10541bb406b80f6) (w 0x144192838f069e 0x12cc02b407b80d6 0x6740dc848503c2 0x48c101819b1296)) (q (w 0xb2c1038217023a 0x1ac0e984f503aa 0xddc03d83830716 0x84c00084910f96) (w 0x1d3c25e8373012a 0x80a046c34f00d2 0xc740e382f3113e 0xd3c27a84f1082a))) (q (q (w 0x84c19e8325071e 0xddc046809700d2 0xdda03dc07b00d6 0xe3c1a7808d85aa) (w 0x24394407b80f6 0xe64120400f801e 0x25b41a1809a812b 0xcdc1a7874f1016)) (q (w 0x1ac1c1838b0676 0x25403d80690426 0x2840358325071e 0xe3c1a7808d00f6) (w 0x1ae27883d480d3 0x1a63a784bb00d1 0x111a03dc91510cd 0x16840a5408d880e)))) (q (q (q (w 0x25e16a806a812b 0x2a204dc28f0089 0x23ba04fc4450616 0x58415240a18366) (w 0x2a63078668814b 0x2c6034809b0281 0x19aa062c19f032d 0x6bc42740d39186)) (q (w 0x144a06ec15904ee 0x792071c27504ee 0x10dc34f40f98102 0x18ec2e885010532) (w 0x1224231823c820b 0x19ac39f87868243 0x131c2624127898e 0xd2c284858a8267))) (q (q (w 0x120402b84d70d6a 0x23542238915106e 0x12d40cf86b90d0a 0x50e1c6814080af) (w 0x1afc0a1816100ad 0x1dac18f40578d86 0x112c19282f30d3e 0x6644b7848d00a2)) (q (w 0x1afc0a2c3ad00c2 0x5840a1414b820a 0x19ac02b814b02bf 0x3a431d806912ce) (w 0x15e09986c3020a 0x25bc02580e30559 0x6f435c816102b2 0x1b0c02b81bd028a))))) (q (q (q (q (w 0x41435f80e90266 0x88441740578f96 0x3940d285688267 0x516238814081cb) (w 0x15c30e89270d76 0x1b0c00b86b480af 0x52e03484ff0a06 0x15e08286bf00ae)) (q (w 0x52c0a0416788f6 0x11c40b5c1050d7e 0x1820bfc6bb02df 0x52c125874502be) (w 0x5fc10181050d7e 0x52c0a1415f81d2 0x59a0a1c1050d7e 0x99c08286bf0296))) (q (q (w 0x1afc03c815f0cd6 0x5840534079820a 0x213c0a4804b02bf 0x249c0de874b0142) (w 0x1afc35c868512ce 0x28603c80e9020a 0x3942d64127824e 0x396335863b024e)) (q (w 0xccc06781850281 0x41435f814b0c76 0x174439f866b0142 0x50a072c6c301ca) (w 0x3a4342884f02c2 0x5ba093c0a100f2 0x1aec093861d0142 0x50e25c8056824f)))) (q (q (q (w 0x1e940b3c4710e29 0x144c0ee825f029a 0x18ec07281c102df 0x41435f80570922) (w 0x67c050807901d2 0x1e60a18127028e 0x1e410181bd01a5 0x284093819f0286)) (q (w 0x1e608286bf0296 0x19ac25c828b0d85 0x41435f863b037a 0x5ba050c19f00ae) (w 0x18ec0e281c101c6 0x41435f80570922 0x1874493819f01d2 0x5340b340d38142))) (q (q (w 0x15a071c19f04be 0x1fd407140e585d6 0x19ac0cf86bf0296 0x34c49380e9020a) (w 0x28430e863b01ca 0x70c097828c81a7 0x187407280d303ba 0x1ae431d819f0142)) (q (w 0x3a408286bf00ae 0x11c414b816a8143 0x34e02b82eb0c76 0x1232071c5290241) (w 0x38c0b0819900da 0x1afc050868500f2 0x3a4069861d020a 0x66403f805e81cb)))))) (q (q (q (q (q (w 0x1c9425187d280ff 0x8c072807f10aa 0x38c0b081970332 0x1afc342805700f2) (w 0x34c30e80a1020a 0x13fc2f1405781d2 0x28627f864c80f3 0x202a069c46f0281)) (q (w 0xad420e40e38676 0x3a630c82ac81cb 0x41627a80730135 0xc42090c09b0545) (w 0x135415641278302 0x24e1c28092825f 0xcd20a1c37d03dd 0x438241478132))) (q (q (w 0x52e28084ff0e02 0x1c4a0b5c2990075 0x4fe0b08199027e 0x4fc02d87cb125d) (w 0x5be0d980aa80b7 0x5fe0ed8153032e 0x111a0c2c76f0dad 0x22c0a0418b82c2)) (q (w 0x26c039802c831f 0x6760a0802d89ea 0x1ca0d2c4ff1169 0x13fc35840738ea6) (w 0x70e25e8031034f 0x67c0a688d70311 0x62610182ad04be 0x246a0e3c25900e9)))) (q (q (q (w 0x10cc24641d788ba 0x786208850683b7 0x1a20f2c2c90585 0xa5c0b34017802e) (w 0x7be25e845282cf 0x8120f9c29b0319 0x46c007420b8532 0xfe01f8068801f)) (q (w 0xa8a08dc0fb02a9 0x2220aac29d00d2 0x12fc02b408982c2 0x8a616a81468427) (w 0xc2116c7dd00f1 0x5ec44a423389fe 0x10d4247423b91f2 0x9062e58127038a))) (q (q (w 0x69446281c10475 0x38c0b4824106c6 0xf341e586f1059a 0xc40d882330d3a) (w 0x9ac11640e380e6 0x16f407186630bca 0x1cc01883cf0466 0x65c107874a81c7)) (q (w 0xba4053817b024e 0xf2c34e880b03ae 0x38c0de8991079a 0x13fc03980310362) (w 0x8c40c440a78062 0xd8c0b083ab116a 0xdc1cb82670cc6 0xbf424a81770896))))) (q (q (q (q (w 0xcd4191813905e6 0x14d429985490a7a 0x25c08f832706f6 0x1e42bb80550122) (w 0xb7c07880f30b36 0x192c40581d305aa 0x1a7437785bd0df2 0x1f2c11986f10d36)) (q (w 0x29c21c84c10296 0xf2c1e781b108ea 0x13c41d281c30776 0xde039803109ea) (w 0xb5404b8237023d 0xdc0e186f90c96 0xc403c80f10b36 0x13fc03980f30aee))) (q (q (w 0xe1418d40378062 0x13042f084c30ba2 0x174c2ed85e30386 0x1cc078857b006e) (w 0x24627f86d080ab 0x52a04bc4ff0aed 0x16f436184c10576 0xdc04880ed09fe)) (q (w 0x15403980310986 0xde27f86628063 0x16e2018c4bd0061 0x1f4c09f40558a02) (w 0x26142244073925e 0x56c39681b30916 0x6a40cc40a788b2 0x49e0ad83ac81c7)))) (q (q (q (w 0x17a09cc08f0415 0x1752006c007001a 0x9b42d2415b8a06 0xef4350416984d2) (w 0x5be0dc816e82ef 0x5ee358846f0df1 0x176a0c4c4910f95 0x15a0e1c6450132)) (q (w 0x76a0e9c4230062 0x24ac0e141db8372 0x20c1a882d911b6 0x5b408d41c385b2) (w 0x5b61f0824d006a 0x162201dc03b01a5 0x2f42d2420f88de 0x2ee12486570176))) (q (q (w 0x2f6165868d08f1 0xe42116c01700a9 0xae422541e583ca 0x294118c161057a) (w 0x8ce18a83fa814b 0x4de09e8137083d 0x4f60a184b90cf9 0x114034820d0281)) (q (w 0x8ee2608632846f 0x11403481450405 0xc19a41458cea 0x26420a83230652) (w 0x8340b184c10c66 0x51402e85630cd2 0x17bc33880510cd6 0x19b42e486750032))))))))) (q (q (q (q (q (q (q (q (w 0x10540434003897e 0xecc1dd813c8033 0x51c11d408780d2 0xbcc0438343027b) (w 0x158c02e82030786 0x1140288019065a 0x19a433a866b0b92 0x6600184bf02c6)) (q (w 0x19ac2e4855b0475 0x14c40724045897e 0x202c178851d084a 0xecc192830705c6) (w 0xd6c1df82f3082a 0x10e424880510686 0x199433886670ce6 0x19ac10685c90036))) (q (q (w 0x1141bc866f0cea 0x19a425f81630032 0x58c09e80250006 0xe25f866b0b92) (w 0x228a00cc72510a9 0xc4058402584ea 0x21e1be836e808b 0x39610a84c103cd)) (q (w 0x4b40ac81b3032d 0x5163628446827b 0x13fc2d880010b79 0xb5402b40018a06) (w 0x38c01287ca828f 0x5843eb81bd1052 0x43c0ac83ac81c7 0x79e112813882b3)))) (q (q (q (w 0x8ee091805303e5 0x5840a281a904dd 0x140c0a586dc8353 0x18e031831e8297) (w 0x9e01380210e25 0x7320a5c14b0339 0x7360be811104ea 0x2152120c46f0d5d)) (q (w 0x9040a54245839e 0x1204030414b8dee 0x92625f814a8483 0x6f4309878b0479) (w 0xd542cd423d8062 0x83c261858102d6 0x52a125c4bb0b26 0x83c2c9424f8972))) (q (q (w 0x946281858e841f 0x18520fec23f03f9 0x48c23881f3029a 0x13fc00b86fe84ab) (w 0x140428186d90df6 0x976281865884b7 0x1a72130c25b02a2 0x44c0d2426b89fe)) (q (w 0x1ef412f426f8232 0x9ce280857284e3 0x1a401885010c91 0xa0628182f884fb) (w 0x7bc034823f01d1 0x1b9a074c14d0306 0x14042ef41ef8a02 0xa2e047824a850b))))) (q (q (q (q (w 0xffc127428d80ee 0x86c28a854b05c2 0x165c17686f5040a 0x53c07d84f10a02) (w 0x13d409a81ef098e 0xbc13e8285051a 0x3cc074827504ee 0xc4187825b01e2)) (q (w 0xe1a017c1b100d2 0xbd413080f3024a 0x1a401884f1005e 0x1972017c25b02a2) (w 0x179411282050246 0x98407880170b06 0x5440c1806909ea 0xe22074c02f04b6))) (q (q (w 0x9e407b801709fe 0x1f8c10281cf04be 0x3a4017814d0062 0x2b427a806500d2) (w 0xf1c1698534824b 0x36406d8335009a 0x1bc05b80710f62 0xab4103826703b2)) (q (w 0x22d40e283890df2 0x5340188491004a 0x3a446284f502a2 0x53c07d8109005e) (w 0x1d4c07685bd04b6 0xffc170404d80d2 0xc427883890df2 0x11d4026814b00d2)))) (q (q (q (w 0x152c0178217044a 0x96c0a7821b0a2a 0x13607d81250446 0x48c037c5030dad) (w 0x9e4156819f0ee2 0x85c026801701ee 0x3a401784f1024a 0x2b4029806500d2)) (q (w 0x5c2818688809b 0x1c427f869a80e3 0x140c3694071805e 0x13fc3778017015b) (w 0x136038802f009a 0xc427a88cf0409 0x7ac28c407180d2 0x4dc17082070a8e))) (q (q (w 0x52c36b8185119e 0x13d427880710972 0x96c0a780fb0062 0x5c05684c708ea) (w 0x1c62818069005e 0x3c4056c4ff0b35 0x92a05bc0690ea6 0x1c405b40d981e2)) (q (w 0x140c2b6404d809a 0x9d415681c900e3 0x258a05bc02f00d2 0x231405b8281038a) (w 0x3a4026875300d2 0xa9c13840b7805e 0x1a427a80b7042e 0xa0205bc14d01d2)))))) (q (q (q (q (q (w 0x5c04b40db84ea 0x1a402680b701e6 0x5c050404d805e 0x18fa05bc0690062) (w 0xc405b80e98a06 0x12ec3a940b780d2 0x26402b808f01b2 0xc401780b7009a)) (q (w 0x5c03c404d80d2 0x36a017c04d005e 0x56a05bc06904ee 0x3a2017c02f009a) (w 0x56a026c0690062 0x81a06cc04d0132 0x2e412940db89ea 0x13d4278818c81d3))) (q (q (w 0x42628086f481ef 0x28603480310141 0x49603485d70ea5 0x1d4c017849f049d) (w 0x2dc12e8267009a 0x59c0374137824a 0x1d4c11f82ad033e 0x1340178069026e)) (q (w 0xa040e0812e829f 0x4dc03487530866 0x1ec12e412f829e 0x122410b81e1055e) (w 0x49414081c1055a 0x4bc25c806f0296 0x1a40188137029e 0x1e2092c753009a)))) (q (q (q (w 0x5c05080970476 0x4be092802f09e2 0x5c09bc4ff0df1 0x1a2097c125025e) (w 0x494097814f81e6 0xbe01780f6824b 0x131207bc4ff0dfd 0x3c4123412f8922)) (q (w 0x5460348031055a 0x59e13980530509 0x59c01781230211 0x9f4034830f01e6) (w 0x140432f402f824a 0x61600b8754824b 0x754092814504a9 0x152c17083fd056a))) (q (q (w 0x8140f585150a8a 0x68c0d0814d040e 0x14043b881f30c0e 0xa14084808f0246) (w 0x13c40f7827302ce 0x614017843909ea 0x1a40798017098e 0x25a084c01704fa)) (q (w 0x13c40cf81c90512 0x84a0a2c1b100d2 0x7540e8814b05ae 0x1ac18f803902ae) (w 0xc42788325034e 0x3cc04b80a10872 0x1a201cc06900f2 0x107c09b4157878a))))) (q (q (q (q (w 0x55c01b81d5056a 0x151401c848d084a 0x1bbc28d85150a46 0x81410b82250d36) (w 0x6840f980fb040e 0x14c04781450346 0x3cc04b80790512 0x13c40d880a1015a)) (q (w 0xbc21c806909ea 0x12ba07dc1e90212 0x4da0a2c0690392 0x3ec08480a10246) (w 0x1a40e0891881f7 0x6c401780fb034a 0x18c0f940fb8212 0x235c09b83250246))) (q (q (w 0x13c40a2848b034e 0x1a40d881c5005e 0x424050807901f6 0x13141dd823280c7) (w 0x112c24884ef0606 0xff415a84930f9e 0x1f0401c82e104ca 0x3b429185450a96)) (q (w 0x5340e7851b0a2a 0x1a6c377860d0342 0x7cc10382170436 0x48c09c81e70512) (w 0x10e401884f1026e 0x11d409a811304d6 0x115c22680fb00d2 0x13d401781b100c6)))) (q (q (q (w 0x2b40508079011e 0x42413380970212 0x53c04b807900a6 0x48c15f40398212) (w 0x13d4050808f026e 0x714056803900f2 0x4240d880fb00d2 0xe407880688073)) (q (w 0x14e08b826e8073 0x16601c8059056d 0x17fa031c5030d15 0xada047c0690382) (w 0xe41928059082a 0x1a4018805702b6 0x16601c806f0072 0x1a4121823f0501))) (q (q (w 0x1c4144815a81f7 0x13c4156819f0392 0x23c07d806f0246 0x1a4026802f09a2) (w 0x16424640718072 0x1c40fd8281038a 0xbc01c84d1011e 0x97202cc4bb00d2)) (q (w 0x13409184f50e76 0xbfc04f848680e3 0x73c0fe409f88ae 0xb3406c836501b6) (w 0xa0417380b70232 0x60c4188487008e 0x135c026806f0246 0x101c04f803100ae))))))) (q (q (q (q (q (q (w 0x16407d84bb0972 0xbc01c806900c6 0x94401582b6808f 0x27c02384110696) (w 0x12ec25c840700ae 0xbc01884d706f2 0x16407d806f00c6 0xae01c8069009a)) (q (w 0x232023c03900e1 0x55c0cf8481030e 0x52c02b80d9008e 0x10cc14084b90976) (w 0x3ec03781230056 0xbc01884f509e2 0xae01c8069009a 0xbc156817911bd))) (q (q (w 0x188c034802b0382 0x48c047842509e2 0x134017802b00de 0x13c431140478072) (w 0x97417d814a80b3 0x85c02c85c10972 0x10940378123008e 0xbc026802b011e)) (q (w 0x1d4c01c830f0072 0xa2c168402b8072 0x1ac0a38136805f 0x12340a58325097e) (w 0x1f0410b81490596 0xbc01b803101da 0x6f43a980f10142 0x13d401582030362)))) (q (q (q (w 0x3cc04b81a700d2 0xe603c80690ea6 0x8c03f8245040d 0x24f43eb8161023a) (w 0xbc087826b047a 0x6c40de80f100f2 0x28427a802b0406 0x1d4c034803901e6)) (q (w 0x89416a87ac808f 0x13c4102841f0842 0x3c403c802f015a 0x4dc21280a10ea6) (w 0x6f4030816101ee 0xac10180690062 0x6c4023803909ea 0x24440583b680b3))) (q (q (w 0x13c421f883505e6 0x14e029826b0ea6 0x122c0488311076d 0xc8c19282f305ee) (w 0x164029841900d6 0x25c03c810f09e2 0x4dc21a875301e6 0x9640a6896100a2)) (q (w 0x58407b81490e96 0xc40d881bd00c2 0xac101804700d2 0xe60d3803909ea) (w 0x542023c14d0759 0x6f43a981a50302 0x13d401582030362 0x2028c03900d2))))) (q (q (q (q (w 0x8bc12680b903aa 0x1d4c03480ed0362 0x9d401b80470142 0x6c40de803104ce) (w 0x1a401c802b0406 0x8a402b400189ea 0x12a41a184bf026e 0x25dc16584410296)) (q (w 0x7dc0f68031006e 0x81408e81a7032e 0x144000874b042e 0x6c40de80a1005e) (w 0x1a427a802b0406 0x81408e819702be 0x454000874b042e 0x80c0d881bd00a2))) (q (q (w 0xbc03480390056 0x2252000c4f50142 0x6c40de80010072 0x1a427a802b0406) (w 0x1e4034875301e2 0xa1400b815a8003 0x101c02140378002 0xeb4246896f00da)) (q (w 0x8c000803100c2 0x80c0de8199032e 0xe603484f50056 0xc3a01fc4bb007d) (w 0x10e034803901da 0x152023c4b90001 0x11c0a58043085e 0xde01c827d006e)))) (q (q (q (w 0xdc01fc03f0249 0x1a418780010062 0xe427a802b0406 0x5340ea80e8806f) (w 0x12e40a5803f006e 0xa14076822d0062 0xac1018001061e 0xe613e806909ea)) (q (w 0x6f401b852b016d 0x13d4015820300d2 0x97201fc001002e 0x11c0a5803f093e) (w 0x13401b814d04ce 0x5e0008039002e 0x7c411f81e10065 0x5c3a581bd006e))) (q (q (w 0x13d401582030072 0x504000c00100d2 0xae151867c802f 0x1444326816b002d) (w 0x314090403382f6 0x2174018812d0cfa 0x4003803304ce 0x5ec0a0403784c6)) (q (w 0xe6326816b0002 0xde01b854f03be 0xcc01b81050f45 0xce132817b002e) (w 0xde35884670161 0x7a427681750359 0xa8c09d82870782 0x1b440538267054a)))))) (q (q (q (q (q (w 0x1c0c0df807505ba 0x1bbc33e809b006e 0x1940c1869d0c1a 0xde00085bd02c2) (w 0x1b7c25f89590aa9 0x172c079805b01de 0x6ec03a82dd0da2 0xde0b0869d006e)) (q (w 0x24c2019c1610065 0x5fc3e587030c42 0x178c2bb80390e32 0xb742a7819300ba) (w 0x1a74378825700fa 0x5843588033007a 0x734473802a8073 0x17c0068833033e))) (q (q (w 0xcc01e869d0de2 0x58401c825f04ce 0x30401b403f8002 0xf401f805d0a9e) (w 0xa4c01b403d8066 0xcc34e805d037e 0x6f40154037807a 0xdc0068833033e)) (q (w 0x97c133869d007a 0x401981610072 0xc4326402b805a 0x1be2019c16b0136) (w 0xac37f800106e2 0x8640b6402b8066 0x2102019c13b03aa 0x410440378366)))) (q (q (q (w 0xf600082e48073 0x52a01fc4c10295 0x129c0a5404383ba 0x136250814a808f) (w 0xcaa028c4a30295 0x426740538002 0x166248835680ab 0x13aa02dc00109d1)) (q (w 0x78c0a540638002 0x1a600082a080cb 0xf5a035c4910f45 0x15740a5406f8002) (w 0x1e624882fe80e3 0x67200fc001003d 0x4067407d8002 0x246288814a811f))) (q (q (w 0x22ca03dc49100f5 0x442f40978922 0x27e00080d28137 0x2192050c0010285) (w 0x40c740a78922 0x29600080a4815b 0x52a000c0010075 0x640a54025804a)) (q (w 0xee24880f88033 0x5a001c0030295 0xc9402940b18522 0x2de11882dc80a7) (w 0x1a9a05cc169101d 0x44c08b834108de 0x5e01680170232 0x193a062c3cf12a5))))) (q (q (q (q (w 0xd1205cc0b902d2 0x5c00940cf802e 0x2600b80088027 0x2aa069c0170695) (w 0x5c47340ab802e 0x36e00b891281b3 0xeaa074c01711d9 0x5c00740ef802e)) (q (w 0x12e00b804a801f 0x75a020c0170081 0x5c0bf40f3802e 0x3e600b81e481ef) (w 0x38a07dc01702dd 0x32c0804017802e 0x4b4057823101aa 0x38e0e5825e81ab))) (q (q (w 0x4fc48b888b001d 0x43c093400f82c2 0x416256805a8203 0x27a084c1890351) (w 0xb4058409f805a 0x37e06f82868163 0x1f2087c21f0e65 0xb4099411389c6)) (q (w 0x45e0d78100822b 0x1a208cc02d02a9 0xb41004069805a 0x48e016882e8243) (w 0x4aa092c02d0405 0xb40474127805a 0x2b601680ac811f 0xf2052c02d0149)))) (q (q (q (w 0x67c08c402d805a 0x4ae0ae807c807b 0x4ce0028461125d 0x5ec091c2690245) (w 0x85c11b807d02ba 0x12f4018811101ca 0x5ec134810481cb 0x113403e820d02ba)) (q (w 0x64405880e5112a 0x1401884bd01b6 0x84099812d000e 0x11bc46e40db807e) (w 0x85c3d940e58ef2 0x2e4082c06907c2 0x2e60ae803101ca 0x38414181f50735))) (q (q (w 0x2d41da805906c2 0x2e41e78269020a 0xdc027807d02ba 0x1406d818900f2) (w 0x4b426180b1046e 0x17401f80070042 0x38c00440058062 0x4b409e815301ee)) (q (w 0x24084803e8013 0x1600281610042 0x8dc03e860102b9 0x1c4c0cd819f0062) (w 0xf82002c12d000a 0x1622004c24d006a 0x40a010c6b1044a 0xd6296809f0d02)))))))) (q (q (q (q (q (q (w 0xde0bb846f00cd 0x65c10b811d0241 0x94c133814d055a 0x2da027c1d508f2) (w 0x6fc092405984f2 0x26c18c811e80bb 0x1e60d9812480cf 0x49a04dc0dd0249)) (q (w 0x3c09240b78836 0x2960528124801f 0xca05cc031022d 0xd42254033853e) (w 0x56201ac0150572 0x45444c40db8366 0x1f406ec20d02f6 0x2ce06780b281c3))) (q (q (w 0x1262071c17b00f9 0x5d420580fd01fe 0x180402d80630612 0x9a4256843908ea) (w 0x38c11582270256 0x2b4071812b0246 0x2a2031c2370162 0xfc25282211126)) (q (w 0x4ac03e806302f6 0xe6106803880c7 0x1ac2031c063046d 0x1e842c640298052) (w 0x6f402740a98da2 0x394073820e809f 0x84402f819881fb 0x9fc00f80e912f2)))) (q (q (q (w 0x12c0e9874b06fe 0x3f43d0817b0976 0x2e40de80e5067e 0x6240578843016a) (w 0x14c0ed401f8162 0x1d2c0e980c706fe 0x1634054804b0976 0x2e40de80bb01ce)) (q (w 0x3ac072404b817e 0x2b4058804b003e 0x2dc415401f80fa 0x5ec1bf80670d52) (w 0x93c12481d301fa 0x2c200fc07d003e 0x18200fc01f009e 0x122c24683b312f2))) (q (q (w 0x70c19283bb0686 0x5ec1be80870142 0x74c12781bd0062 0xdc050404b8492) (w 0x9240e9804b02f6 0x2c400f807d049e 0x191404f8638803f 0x7e00f8031006f)) (q (w 0x7c03e84730249 0x12e061807c803f 0x1da00fc12b003e 0x7c018824901e2) (w 0xc40178036809f 0x3b4072405381e2 0x2f444c4067803e 0x11cc09281bd00ce))))) (q (q (q (q (w 0xc4095805300fa 0x24a029c01f0162 0x840148055082e 0x860bd86a90b12) (w 0xebc09382c5045d 0x494010846f0b26 0x143a010c17b08e6 0x84322863902e6)) (q (w 0x92412781d301da 0x11cc0338125037a 0x14c027812b00fa 0x2c400f803101e2) (w 0x2c0088034803f 0x225c0924021857a 0x173c00085da8053 0x5840924001803e))) (q (q (w 0xd60968124803f 0x492027c1290249 0x6e40924053832e 0x19e0de812480ab) (w 0x492043c1b50249 0x1ac092409f836e 0x2a606c812480d7 0x49205ac8330249)) (q (w 0x1c4c09240b7925e 0x2ee09881248173 0x49203ac0750249 0x2bc09240bd82a6) (w 0x1860308124815f 0x49205fc89d0249 0x22409240c790aa 0x1fe03f81248113)))) (q (q (q (w 0x49206cc18b0249 0xeb409240e585ba 0x3a60e3812481cf 0x492075c0f70249) (w 0x3ec092407380e6 0x6600c812481db 0x492078c1a90249 0x14e40924017802e)) (q (w 0x9e013812481ef 0x49207dc2410249 0xb1c092402b8056 0x36e06d812481fb) (w 0x49206ac0d50249 0x4040924085810a 0x16002812481ff 0x15a02cc0590249))) (q (q (w 0x403140a18142 0x16c07d888880c7 0x53408d8171088e 0x34c21c8009049a) (w 0x210c0ff86a50b12 0x9a40ea80210312 0xb2c10c821d042e 0x1b8401986008013)) (q (w 0x43c21c800908de 0x12ec02b80990596 0x1f4106876103fe 0x2c403180010256) (w 0x600080388013 0x1f43b088250329 0x2409581d50002 0x2b40168063049e)))))) (q (q (q (q (q (w 0x18c03e84bd1132 0x40c480f08003 0x31c18080708013 0x14c03a804f0032) (w 0x26c0128239010e 0x8dc00080f1003e 0xf407440258012 0x14412f826504ce)) (q (w 0x9400f800901e2 0x9608980098002 0x994035803b0619 0x2019c0011116) (w 0x9ec00040398086 0x7e00f80008077 0x201ec0cd0001 0x32400040438196))) (q (q (w 0x18e060800080b7 0x2038c25f0001 0x194000408784ca 0x26641b800080cb) (w 0x204dc7eb0001 0x2dc000406b80d6 0x2e605c8000816f 0x2060c9150001)) (q (w 0x12400040c981de 0x2ee05d80008093 0x203ac0750001 0x24400040cb82ca) (w 0x1ee03d80008123 0x205fc0bf0001 0x22400040c7818e 0x10602080008113)))) (q (q (q (w 0x2066c0d90001 0xacc00040d981ca 0x3a6074800081cb 0x2075c0eb0001) (w 0x1cc00040a7814e 0x296052800080e7 0x200cc0190001 0x5c00040ef81e2)) (q (w 0x3c607b8000802f 0x2013c0270001 0xac00040f79116 0x3f607e80008057) (w 0x206dc0db0001 0x35400040c5818a 0x40611a800081ab 0x2042c0850001))) (q (q (w 0x164000400f801e 0x16600f80ac8003 0x99c074806701c1 0x37a070c071010e) (w 0x20404d806d102e 0x2fc05380f7001a 0x9b406e400d801e 0x19c03e820d0356)) (q (w 0x384006805b00ea 0x36c0c480cd01f6 0x19ba040c059004a 0x15c0378743014a) (w 0x3a4033805d0492 0x1be038808700b6 0x42c024804d0195 0x14c05a804f0032))))) (q (q (q (w 0xe403280ed0156 0x9406d808100de 0x31a01cc0ad00b2 0x58a027c01f001a) (w 0x34c03b83310232 0x26406084d706f2 0x7c02b8267050e 0x8341b481aa80cb)) (q (w 0x135c1bc807d0186 0x19403d8071012e 0x10c03a819f00ce 0x23407d804f00b6) (w 0x12ec06d801f099a 0x2b401c8025049e 0x3ac0c480d48073 0x13e00f80c70122))) (q (q (w 0x43401380350429 0x32403882870182 0xf4021807500f2 0x7c05e8041009e) (w 0x22c02240318062 0x9601c80250062 0xd60c480ef0225 0x29201cc05101dd)) (q (w 0x1f3c05b40418442 0x13c03580b6809f 0x247405040658312 0x5c00082490056) (w 0xc06500ce 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,614091105937132003235084378158),(1,8670834484396086411328),(2,1058469619772219438),(4,1080993117883613230),(6,328071252490222161479583707369408606134318),(7,129202952192046),(9,98967590600851),(11,129205569437742),(12,71031549932690281230909486),(15,15771983918),(16,1925315),(18,123160000741422),(19,129202750808110),(20,1085473624478236718),(22,47),(23,83566574952471),(24,8892389109849979805742),(25,70730240941108692509417518),(26,16107069486),(27,1490998),(28,1080993115198603310),(29,12685058205),(30,14698111115),(31,1499250),(32,1058412437248073774),(33,14698111123),(34,1499246),(35,124808731189362),(36,129207314825355),(37,1835104),(38,15235440754),(39,1058470171877007406),(40,15235178610),(41,96768433111086),(42,132503030800430),(43,14362787926),(44,1400878),(45,14698127515),(46,132503030603822),(48,1049438780548005934),(49,10537361555),(50,1058465771414249518),(51,132504104607790),(52,4362567736),(53,819739803905843246),(56,12617924778),(57,1058470171877122094),(58,8080547699380926505006),(62,110),(63,58639396270920619204329518),(65,5839052830),(66,1058445977520750638),(67,11946770586),(68,1058470168857100334),(69,1917039),(71,1116992773347090480),(72,100616723710066),(73,544983388365709337),(74,1116998272919207993),(78,8634062633022300250250),(79,97318121644078),(81,85221816000646),(83,819748601005752435),(84,869293696008380462),(86,234),(87,1058470171943985198),(88,240),(89,557134680053386916845965181064),(90,7158129427602614665262),(91,1058470171876868142),(92,129203757498414),(93,1022418831782789166),(95,129205233991726),(98,123709756686493),(99,129204562903086),(102,129758144512046),(103,1013429226861772953),(104,119857237680263),(107,1053922586415644783),(108,1058452577677869102),(109,132503366377518),(113,2031736),(114,120960977658003),(115,819751900614557742),(118,1085466478256726062),(119,131957167767598),(120,8670834500340414627886),(121,72846082621489861283414185),(123,12148097178),(124,72846451646454874437771458),(125,8892398124745010528302),(126,873792345753042990),(127,1058445979802771502),(128,873798945037435014),(131,124804368777350),(137,1966314),(151,136353804632179),(196,1859699),(261,252231818252902422),(283,1572928),(284,124806650757288),(292,1761394),(295,2039922),(395,131957301944492),(560,1859767),(614,1085496717511073962),(1001,129207784038539),(1021,864795043848069276),(1130,129207784546474)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577808 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0xdc0718041046d 0x1fc06340018002 0x8c039806d00a2 0x5c03080e7091a) (w 0x19400f80670052 0x9400080b0802f 0x94032824f0096 0x1f4c0074001815a)) (q (w 0x940c480b7009e 0x60568001007e 0x3f2012c0650159 0x3ca014c01f013a) (w 0x17c1e58317013e 0x33404480e50026 0x29c07b800f11aa 0x4bc03580290066))) (q (q (w 0x29a009c1890002 0x1e009800700b2 0x4e024804d015d 0x3c407780470189) (w 0x14c054817d01da 0x3dc00980190046 0x7c00780c7017e 0x1e00380ad0002)) (q (w 0xe40434013804a 0x66089801300b2 0x39c02880730159 0x3dc043801901da) (w 0x1e003801300b2 0x120c09780f907f5 0x1d41d880ef01f6 0x624000844b019a)))) (q (q (q (w 0x940038059015a 0x2e404780028027 0x254017820b023a 0x39c03187fa8007) (w 0x7c07f80d9016a 0xfec06780f48033 0x112c06683b10906 0x17403384cd00b6)) (q (w 0x2e2011c01f00ea 0x18ca00dc01b003a 0xe04a800300d2 0x178c04180930af5) (w 0x6c05980030b8a 0x1c401381f904ce 0x2ec02881070472 0x67c03380550046))) (q (q (w 0xf40218075099a 0x15c06d801f000e 0x4c00080b10492 0x34405180848007) (w 0x17402a82390076 0x5c028801900e2 0x2c406d8003009e 0x2b40098007003e)) (q (w 0x33407d800c8007 0x36c0c4801f018e 0x2b2003c035015a 0x400380b10046) (w 0xc12780250312 0x4040c487d28007 0x1400780c70122 0x600f80030002))))) (q (q (w 0x24002c461009d 0x12003c0010006 0xc00080070062 0x22c02280028003) (w 0x2c000c02d0002 0x1600880008007 0x2003c0150001 0x35c03e40018042)) (q (w 0x1c0008003000a 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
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
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  intro h61 h62 h79 h80 h95 h103 h115 h123 h125 h126 h128 h143
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u59 := (R u123 Z3018 123)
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
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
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
  have good : Claims4 f s2577808 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z1363 u59 59) u155 155),Z2513,Z4004⟩,⟨(R u65 Z452 65),Z1540,Z2898,(R Z4080 u103 103)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1898,(R u63 (R u62 Z3266 62) 63),Z4162⟩,⟨(R u82 Z1120 82),Z2231,Z3923,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z125 65),Z1401,(R (R Z2619 u59 59) u179 179),Z4025⟩,⟨Z547,(R (R Z1629 u16 16) u160 160),(R u123 Z2952 123),(R Z4104 u103 103)⟩,⟨Z926,(R Z1983 u167 167),Z3496,Z926⟩,⟨Z1185,Z2268,Z3943,Z1185⟩⟩,⟨⟨(R u65 Z233 65),Z1437,Z2733,Z4042⟩,⟨Z650,(R u98 Z1730 98),(R u127 (R u123 Z3057 123) 127),Z4121⟩,⟨(R u82 Z998 82),(R Z2060 u103 103),Z3756,(R u82 Z998 82)⟩,⟨Z1223,(R u62 Z2339 62),(R Z3962 u79 79),Z1223⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R (R Z1496 u95 95) u125 125),(R Z2805 u126 126),Z4062⟩,⟨Z722,(R u34 Z1802 34),(R u62 Z3192 62),(R Z4141 u115 115)⟩,⟨Z1064,(R u98 Z2152 98),Z3902,Z1064⟩,⟨Z1274,(R u63 Z2398 63),(R Z3978 u79 79),Z1274⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1369,(R u34 (R u18 Z2557 18) 34),Z4010⟩,⟨(R Z507 u66 66),(R u63 Z1557 63),(R (R Z2907 u119 119) u128 128),Z4085⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1922 34),(R u63 Z3270 63),(R u18 (R Z900 u2 2) 18)⟩,⟨(R Z1153 u151 151),Z2241,(R Z3928 u103 103),(R Z1153 u151 151)⟩⟩,⟨⟨(R u65 Z130 65),Z1410,Z2654,Z4029⟩,⟨(R Z561 u79 79),(R u80 Z1646 80),(R Z2963 u125 125),(R (R Z4108 u103 103) u115 115)⟩,⟨Z949,Z2018,Z3559,Z949⟩,⟨Z1198,(R (R Z2299 u61 61) u173 173),Z3948,Z1198⟩⟩,⟨⟨Z249,Z1446,(R (R Z2750 u119 119) u125 125),Z4046⟩,⟨Z654,(R u98 Z1739 98),(R (R Z3092 u59 59) u188 188),(R Z4127 u115 115)⟩,⟨(R u82 Z1011 82),Z2077,Z3799,(R u82 Z1011 82)⟩,⟨Z1228,(R u62 Z2349 62),(R Z3966 u79 79),Z1228⟩⟩,⟨⟨(R (R Z379 u16 16) u136 136),(R u62 Z1504 62),(R u63 Z2815 63),(R Z4067 u103 103)⟩,⟨(R u80 Z816 80),(R u98 Z1837 98),(R (R u62 (R Z3199 u61 61) 62) u190 190),Z4146⟩,⟨Z1072,Z2166,Z3907,Z1072⟩,⟨Z1288,Z2435,Z3983,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u123 Z1382 123),(R u98 (R u82 Z2586 82) 98),Z4017⟩,⟨Z519,(R u63 Z1566 63),Z2912,Z4094⟩,⟨(R u82 Z907 82),(R u98 Z1938 98),Z3317,(R u82 Z907 82)⟩,⟨Z1158,Z2254,Z3933,Z1158⟩⟩,⟨⟨(R Z190 u66 66),Z1421,Z2690,Z4034⟩,⟨(R (R Z591 u16 16) u140 140),(R u34 (R u1 Z1666 1) 34),(R u62 Z2978 62),(R Z4112 u103 103)⟩,⟨(R Z966 u115 115),Z2027,Z3633,(R Z966 u115 115)⟩,⟨Z1211,Z2311,Z3952,Z1211⟩⟩,⟨⟨Z300,(R (R Z1471 u61 61) u157 157),(R u62 Z2767 62),Z4052⟩,⟨(R Z666 u79 79),Z1752,(R u123 Z3099 123),Z4131⟩,⟨Z1038,Z2091,Z3854,Z1038⟩,⟨Z1236,Z2368,(R Z3970 u79 79),Z1236⟩⟩,⟨⟨(R u1 Z426 1),(R u62 Z1520 62),(R u63 Z2824 63),Z4071⟩,⟨(R u80 Z822 80),Z1850,(R u63 Z3234 63),Z4150⟩,⟨(R u18 Z1083 18),(R (R Z2195 u59 59) u171 171),(R Z3912 u115 115),(R u18 Z1083 18)⟩,⟨(R u82 Z1322 82),(R (R Z2461 u16 16) u176 176),Z3988,(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨Z88,Z1395,Z2610,Z4021⟩,⟨Z531,(R u63 Z1572 63),(R (R (R Z2934 u59 59) u61 61) u185 185),Z4098⟩,⟨(R u82 Z914 82),Z1964,Z3489,(R u82 Z914 82)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2262,Z3937,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z213 1),Z1427,Z2700,(R Z4038 u103 103)⟩,⟨Z621,(R u98 (R u65 Z1692 65) 98),(R u127 (R u123 Z3045 123) 127),Z4117⟩,⟨(R u18 Z974 18),Z2053,Z3641,(R u18 Z974 18)⟩,⟨Z1215,(R (R Z2328 u111 111) u125 125),Z3957,Z1215⟩⟩,⟨⟨Z320,Z1481,Z2783,Z4056⟩,⟨(R (R Z692 u16 16) u142 142),Z1765,(R u62 Z3188 62),Z4136⟩,⟨Z1051,Z2117,(R Z3897 u79 79),Z1051⟩,⟨Z1260,(R u63 Z2390 63),(R Z3974 u79 79),Z1260⟩⟩,⟨⟨(R u65 Z446 65),Z1529,(R Z2881 u184 184),Z4075⟩,⟨(R u18 (R u1 Z833 1) 18),Z1867,(R u63 Z3245 63),(R Z4156 u115 115)⟩,⟨(R u82 Z1107 82),Z2223,Z3918,(R u82 Z1107 82)⟩,⟨(R u82 Z1331 82),(R u80 Z2479 80),Z3995,(R u82 Z1331 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1364 u59 59) u155 155),(R Z2537 u115 115),(R Z4006 u115 115)⟩,⟨Z459,(R Z1548 u126 126),Z2901,Z4081⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1900 u103 103),(R u63 (R u62 Z3267 62) 63),Z4163⟩,⟨Z1129,Z2232,Z3924,Z1129⟩⟩,⟨⟨(R u65 Z126 65),Z1402,(R (R Z2620 u59 59) u179 179),Z4026⟩,⟨Z554,(R (R Z1630 u16 16) u160 160),(R u123 Z2953 123),(R Z4105 u103 103)⟩,⟨Z935,(R Z1984 u167 167),Z3521,Z935⟩,⟨Z1188,Z2269,Z3944,Z1188⟩⟩,⟨⟨(R u65 Z237 65),Z1438,Z2736,Z4043⟩,⟨Z651,(R u98 Z1731 98),(R u127 (R u123 Z3063 123) 127),Z4122⟩,⟨(R u82 Z1000 82),Z2064,Z3765,(R u82 Z1000 82)⟩,⟨Z1224,(R u62 Z2343 62),(R Z3963 u79 79),Z1224⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R (R Z1497 u95 95) u125 125),(R u63 Z2808 63),Z4063⟩,⟨Z736,(R u34 Z1810 34),(R u62 Z3196 62),(R Z4142 u115 115)⟩,⟨Z1065,(R u98 Z2157 98),Z3903,Z1065⟩,⟨Z1280,(R u63 Z2399 63),(R Z3979 u79 79),Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u123 Z1371 123),(R u34 (R u18 Z2560 18) 34),Z4012⟩,⟨(R Z509 u66 66),(R u63 Z1560 63),(R (R Z2909 u119 119) u128 128),Z4086⟩,⟨(R u82 Z901 82),(R u98 Z1932 98),(R u63 Z3271 63),(R u82 Z901 82)⟩,⟨(R Z1154 u151 151),Z2242,Z3929,(R Z1154 u151 151)⟩⟩,⟨⟨Z139,Z1412,Z2665,Z4030⟩,⟨(R Z563 u79 79),(R u80 Z1649 80),Z2965,(R Z4109 u103 103)⟩,⟨Z951,Z2019,Z3603,Z951⟩,⟨Z1202,(R (R Z2300 u61 61) u173 173),(R Z3949 u103 103),Z1202⟩⟩,⟨⟨Z261,Z1447,(R (R Z2752 u119 119) u125 125),Z4047⟩,⟨Z663,(R u98 Z1740 98),(R (R Z3093 u59 59) u188 188),Z4128⟩,⟨Z1021,Z2080,Z3800,Z1021⟩,⟨Z1231,Z2356,(R Z3967 u79 79),Z1231⟩⟩,⟨⟨(R u80 Z387 80),(R u62 Z1510 62),(R u63 Z2817 63),Z4068⟩,⟨(R u80 Z817 80),(R u98 Z1838 98),(R (R u62 (R Z3200 u61 61) 62) u190 190),Z4147⟩,⟨Z1074,Z2170,Z3908,Z1074⟩,⟨(R u18 Z1290 18),(R (R Z2458 u16 16) u176 176),Z3984,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u123 Z1387 123),(R u98 (R u82 Z2587 82) 98),Z4018⟩,⟨Z522,(R u63 Z1568 63),Z2921,Z4095⟩,⟨(R u82 Z909 82),(R u98 Z1942 98),Z3324,(R u82 Z909 82)⟩,⟨Z1161,Z2255,(R Z3934 u115 115),Z1161⟩⟩,⟨⟨(R Z193 u66 66),Z1423,Z2691,Z4035⟩,⟨Z615,(R u34 (R u1 Z1668 1) 34),Z3007,Z4114⟩,⟨(R Z967 u115 115),Z2030,Z3635,(R Z967 u115 115)⟩,⟨Z1212,(R (R Z2323 u111 111) u125 125),Z3954,Z1212⟩⟩,⟨⟨Z308,(R (R Z1473 u61 61) u157 157),(R u62 Z2768 62),(R Z4053 u103 103)⟩,⟨Z671,Z1754,(R u123 Z3105 123),Z4133⟩,⟨Z1044,Z2102,Z3866,Z1044⟩,⟨Z1247,(R Z2380 u126 126),(R Z3971 u79 79),Z1247⟩⟩,⟨⟨(R u65 Z434 65),Z1521,(R u63 Z2826 63),Z4072⟩,⟨(R u80 Z823 80),Z1852,(R u63 Z3235 63),(R Z4153 u115 115)⟩,⟨(R u18 Z1087 18),(R (R Z2196 u59 59) u171 171),Z3914,(R u18 Z1087 18)⟩,⟨(R u82 Z1323 82),Z2472,Z3992,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1397,Z2613,(R Z4022 u103 103)⟩,⟨Z541,(R u63 Z1573 63),(R (R (R Z2935 u59 59) u61 61) u185 185),Z4099⟩,⟨(R u82 (R Z916 u66 66) 82),Z1970,Z3491,(R u82 (R Z916 u66 66) 82)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2265,Z3938,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z227 65),Z1428,(R (R Z2722 u61 61) u181 181),Z4039⟩,⟨Z622,(R u98 (R u65 Z1694 65) 98),(R u127 (R u123 Z3050 123) 127),(R Z4118 u115 115)⟩,⟨(R u18 Z981 18),Z2054,Z3661,(R u18 Z981 18)⟩,⟨Z1216,Z2329,Z3958,Z1216⟩⟩,⟨⟨Z329,Z1490,Z2795,Z4058⟩,⟨(R (R Z694 u16 16) u142 142),(R (R Z1793 u103 103) u115 115),(R u62 Z3189 62),Z4137⟩,⟨Z1053,(R u34 Z2119 34),Z3899,Z1053⟩,⟨Z1262,(R u63 Z2392 63),(R (R Z3975 u79 79) u115 115),Z1262⟩⟩,⟨⟨(R u65 Z447 65),Z1532,(R Z2883 u184 184),Z4076⟩,⟨(R u18 (R u1 Z836 1) 18),Z1868,(R u63 Z3246 63),Z4158⟩,⟨(R u82 Z1109 82),Z2227,(R Z3919 u79 79),(R u82 Z1109 82)⟩,⟨(R u82 Z1332 82),(R (R Z2482 u111 111) u128 128),Z3996,(R u82 Z1332 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1366 u59 59) u155 155),(R Z2538 u115 115),Z4008⟩,⟨Z460,(R Z1551 u126 126),Z2904,Z4082⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1901 u103 103),(R u63 (R u62 Z3268 62) 63),Z4165⟩,⟨Z1136,Z2233,Z3925,Z1136⟩⟩,⟨⟨(R u65 Z127 65),Z1404,Z2647,Z4027⟩,⟨(R Z559 u79 79),(R (R Z1631 u16 16) u160 160),(R u123 Z2954 123),(R Z4106 u103 103)⟩,⟨Z936,Z2011,Z3525,Z936⟩,⟨Z1190,Z2276,Z3945,Z1190⟩⟩,⟨⟨(R u65 Z238 65),Z1439,(R (R Z2747 u119 119) u125 125),(R Z4044 u115 115)⟩,⟨Z652,(R u98 Z1735 98),(R u123 (R Z3068 u115 115) 123),Z4124⟩,⟨(R u82 Z1007 82),Z2065,Z3774,(R u82 Z1007 82)⟩,⟨Z1226,(R u62 Z2345 62),(R Z3964 u79 79),Z1226⟩⟩,⟨⟨Z353,(R (R Z1499 u95 95) u125 125),(R u63 Z2811 63),Z4065⟩,⟨(R u80 Z814 80),(R u98 Z1826 98),(R u62 Z3197 62),Z4144⟩,⟨Z1069,(R u98 Z2158 98),Z3905,Z1069⟩,⟨Z1285,(R u63 Z2401 63),Z3981,Z1285⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1375,(R u98 (R u82 Z2577 82) 98),Z4013⟩,⟨Z512,(R u63 Z1562 63),(R (R Z2910 u119 119) u128 128),Z4090⟩,⟨(R u82 Z903 82),(R u98 Z1936 98),(R u63 Z3272 63),(R u82 Z903 82)⟩,⟨(R Z1155 u151 151),Z2243,Z3930,(R Z1155 u151 151)⟩⟩,⟨⟨Z158,Z1413,Z2671,Z4031⟩,⟨Z565,(R (R Z1654 u95 95) u128 128),(R u62 Z2966 62),(R Z4110 u103 103)⟩,⟨Z960,Z2020,Z3613,Z960⟩,⟨Z1205,(R (R Z2302 u61 61) u173 173),Z3950,Z1205⟩⟩,⟨⟨Z262,(R (R Z1469 u61 61) u157 157),Z2753,Z4048⟩,⟨Z664,(R u98 (R Z1745 u66 66) 98),(R (R Z3094 u59 59) u188 188),Z4129⟩,⟨Z1023,Z2083,Z3813,Z1023⟩,⟨Z1234,Z2357,(R Z3968 u79 79),Z1234⟩⟩,⟨⟨(R u80 Z388 80),(R u62 Z1516 62),(R u63 Z2820 63),Z4069⟩,⟨(R u80 Z819 80),(R u98 Z1839 98),(R (R u62 (R Z3201 u61 61) 62) u190 190),Z4148⟩,⟨(R u18 Z1077 18),(R (R Z2191 u59 59) u171 171),Z3909,(R u18 Z1077 18)⟩,⟨(R u82 Z1316 82),(R (R Z2459 u16 16) u176 176),Z3986,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1388 u95 95),Z2597,Z4019⟩,⟨Z525,(R u63 Z1569 63),Z2932,Z4096⟩,⟨(R u82 Z910 82),(R u98 Z1943 98),Z3328,(R u82 Z910 82)⟩,⟨(R Z1176 u95 95),Z2256,Z3935,(R Z1176 u95 95)⟩⟩,⟨⟨(R u1 Z211 1),Z1425,Z2692,Z4036⟩,⟨Z618,(R u34 (R u1 Z1669 1) 34),(R Z3012 u126 126),Z4115⟩,⟨Z970,Z2031,Z3637,Z970⟩,⟨Z1213,(R (R Z2325 u111 111) u125 125),(R Z3955 u115 115),Z1213⟩⟩,⟨⟨Z309,Z1478,Z2776,Z4054⟩,⟨Z690,Z1763,(R u123 Z3106 123),Z4134⟩,⟨Z1046,Z2103,Z3868,Z1046⟩,⟨Z1248,(R u63 Z2385 63),(R Z3972 u79 79),Z1248⟩⟩,⟨⟨(R u65 Z440 65),Z1527,Z2859,(R Z4073 u115 115)⟩,⟨(R u80 (R Z824 u79 79) 80),Z1854,(R u63 Z3236 63),(R Z4154 u115 115)⟩,⟨(R u18 Z1089 18),(R u123 Z2199 123),Z3915,(R u18 Z1089 18)⟩,⟨(R u82 Z1325 82),(R u80 Z2474 80),(R Z3993 u103 103),(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1399,(R (R Z2615 u59 59) u179 179),Z4023⟩,⟨Z542,Z1606,(R (R (R Z2938 u59 59) u61 61) u185 185),Z4100⟩,⟨Z917,(R Z1979 u167 167),Z3493,Z917⟩,⟨(R (R Z1181 u95 95) u119 119),Z2266,(R Z3940 u79 79),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z231 65),Z1432,(R (R Z2724 u61 61) u181 181),Z4040⟩,⟨Z628,(R u98 (R u65 Z1695 65) 98),(R u127 (R u123 Z3051 123) 127),Z4119⟩,⟨(R u18 Z985 18),Z2057,Z3665,(R u18 Z985 18)⟩,⟨Z1217,(R u62 Z2332 62),Z3959,Z1217⟩⟩,⟨⟨Z332,(R Z1494 u95 95),(R Z2801 u126 126),(R Z4059 u115 115)⟩,⟨(R (R Z695 u16 16) u142 142),(R (R Z1795 u103 103) u115 115),(R u62 Z3190 62),Z4138⟩,⟨Z1058,(R u98 Z2148 98),Z3900,Z1058⟩,⟨Z1268,(R u63 Z2394 63),(R Z3976 u79 79),Z1268⟩⟩,⟨⟨(R u65 Z449 65),Z1534,(R Z2884 u184 184),Z4077⟩,⟨(R u18 (R u1 Z838 1) 18),Z1877,(R (R u63 (R (R Z3247 u59 59) u61 61) 63) u191 191),Z4159⟩,⟨(R u82 Z1113 82),Z2229,Z3921,(R u82 Z1113 82)⟩,⟨Z1337,Z2488,Z3998,Z1337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1367 u59 59) u155 155),(R u34 (R u18 Z2551 18) 34),Z4009⟩,⟨Z471,(R Z1552 u126 126),(R (R Z2906 u119 119) u128 128),Z4084⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1906 34),(R u63 Z3269 63),(R u82 (R u65 Z866 65) 82)⟩,⟨(R Z1151 u151 151),Z2236,Z3927,(R Z1151 u151 151)⟩⟩,⟨⟨(R u65 Z128 65),Z1407,Z2652,(R Z4028 u115 115)⟩,⟨(R Z560 u79 79),(R u80 Z1644 80),Z2958,(R Z4107 u103 103)⟩,⟨Z948,Z2015,Z3546,Z948⟩,⟨Z1192,(R (R Z2297 u61 61) u173 173),Z3946,Z1192⟩⟩,⟨⟨(R u65 Z239 65),Z1444,(R (R Z2748 u119 119) u125 125),Z4045⟩,⟨Z653,(R u98 Z1736 98),Z3071,Z4126⟩,⟨(R u82 Z1009 82),Z2076,Z3794,(R u82 Z1009 82)⟩,⟨Z1227,(R u62 Z2348 62),(R Z3965 u79 79),Z1227⟩⟩,⟨⟨(R (R Z375 u16 16) u136 136),Z1500,(R u63 Z2814 63),Z4066⟩,⟨(R u80 Z815 80),(R u98 Z1836 98),(R (R u62 (R Z3198 u61 61) 62) u190 190),Z4145⟩,⟨Z1070,(R u98 Z2160 98),(R Z3906 u103 103),Z1070⟩,⟨Z1286,(R u63 Z2402 63),Z3982,Z1286⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u123 Z1376 123),(R u98 (R u82 Z2583 82) 98),Z4014⟩,⟨Z518,(R u63 Z1563 63),(R Z2911 u128 128),(R Z4092 u115 115)⟩,⟨(R u82 Z906 82),(R u98 Z1937 98),(R u63 Z3274 63),(R u82 Z906 82)⟩,⟨Z1156,Z2250,Z3931,Z1156⟩⟩,⟨⟨Z159,Z1414,Z2673,Z4032⟩,⟨(R (R Z588 u16 16) u140 140),(R u34 (R u1 Z1663 1) 34),(R u62 Z2977 62),(R Z4111 u103 103)⟩,⟨(R Z965 u115 115),Z2021,Z3632,(R Z965 u115 115)⟩,⟨Z1210,Z2307,Z3951,Z1210⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1470 u61 61) u157 157),(R u62 Z2755 62),Z4050⟩,⟨(R Z665 u79 79),Z1751,(R (R Z3096 u59 59) u188 188),Z4130⟩,⟨Z1027,Z2089,Z3823,Z1027⟩,⟨Z1235,Z2359,(R (R Z3969 u79 79) u103 103),Z1235⟩⟩,⟨⟨(R u1 Z414 1),(R u62 Z1519 62),(R u63 Z2823 63),Z4070⟩,⟨(R u80 Z820 80),(R u98 Z1841 98),(R (R u62 (R Z3202 u61 61) 62) u190 190),Z4149⟩,⟨(R u18 Z1081 18),(R (R Z2193 u59 59) u171 171),Z3911,(R u18 Z1081 18)⟩,⟨(R u82 Z1319 82),(R (R Z2460 u16 16) u176 176),Z3987,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1394,Z2600,Z4020⟩,⟨Z530,(R u63 Z1571 63),(R (R (R Z2933 u59 59) u61 61) u185 185),Z4097⟩,⟨(R u82 Z912 82),(R u98 Z1948 98),Z3488,(R u82 Z912 82)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2261,Z3936,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z212 1),Z1426,(R Z2697 u115 115),Z4037⟩,⟨Z619,(R u98 (R u65 Z1689 65) 98),(R Z3016 u126 126),Z4116⟩,⟨(R u18 Z972 18),Z2051,Z3639,(R u18 Z972 18)⟩,⟨Z1214,(R (R Z2326 u111 111) u125 125),Z3956,Z1214⟩⟩,⟨⟨Z310,Z1479,Z2782,Z4055⟩,⟨Z691,Z1764,(R Z3123 u128 128),(R Z4135 u115 115)⟩,⟨Z1048,Z2114,Z3896,Z1048⟩,⟨Z1251,(R u63 Z2388 63),(R Z3973 u79 79),Z1251⟩⟩,⟨⟨(R u65 Z443 65),Z1528,(R Z2880 u184 184),Z4074⟩,⟨(R u80 (R Z825 u79 79) 80),Z1866,(R u63 Z3244 63),(R Z4155 u115 115)⟩,⟨(R u82 Z1103 82),(R Z2218 u111 111),Z3916,(R u82 Z1103 82)⟩,⟨(R u82 Z1329 82),(R u80 Z2476 80),(R Z3994 u103 103),(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1400,(R (R Z2616 u59 59) u179 179),Z4024⟩,⟨Z546,Z1617,(R u123 Z2941 123),(R Z4103 u103 103)⟩,⟨Z924,(R Z1982 u167 167),Z3495,Z924⟩,⟨Z1182,Z2267,Z3942,Z1182⟩⟩,⟨⟨(R u65 Z232 65),Z1433,(R (R Z2726 u61 61) u181 181),Z4041⟩,⟨Z634,(R u34 (R Z1729 u2 2) 34),(R u127 (R u123 Z3056 123) 127),Z4120⟩,⟨(R u82 Z997 82),(R Z2059 u103 103),Z3703,(R u82 Z997 82)⟩,⟨Z1218,Z2333,(R Z3961 u79 79),Z1218⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R (R Z1495 u95 95) u125 125),(R Z2804 u126 126),Z4061⟩,⟨(R u80 Z713 80),Z1799,(R u62 Z3191 62),Z4139⟩,⟨Z1063,(R u98 Z2151 98),Z3901,Z1063⟩,⟨Z1273,(R u63 Z2396 63),(R Z3977 u79 79),Z1273⟩⟩,⟨⟨(R u65 Z450 65),Z1538,Z2897,(R Z4079 u103 103)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1886,(R u63 (R u62 Z3265 62) 63),Z4160⟩,⟨(R u82 Z1115 82),Z2230,Z3922,(R u82 Z1115 82)⟩,⟨Z1341,Z2499,Z4000,Z1341⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
