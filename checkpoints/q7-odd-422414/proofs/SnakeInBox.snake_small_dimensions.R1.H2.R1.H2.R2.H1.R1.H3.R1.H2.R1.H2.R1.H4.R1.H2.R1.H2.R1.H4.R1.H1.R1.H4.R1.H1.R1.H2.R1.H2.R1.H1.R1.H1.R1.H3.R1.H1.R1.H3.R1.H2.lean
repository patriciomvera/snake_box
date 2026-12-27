import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 827459) (lf 155655) (lf 155655)) (lf 15772016811) (lf 114912858284177) (lf 3440927)) (node (lf 3422740499) (lf 7852171315) (lf 103972048106303450790821912) (lf 3342675)) (node (lf 12550643867) (lf 102816283967642) (lf 1612345848116297798) (lf 9664200720)) (node (lf 319523) (lf 14564270279) (lf 2007157) (lf 12482723875))) (node (node (node (lf 1269901) (lf 119861129461846) (lf 1269901) (lf 1269901)) (lf 12684992653) (lf 133055269994707) (lf 3309867)) (node (lf 17044108140551) (lf 31339772698647) (lf 120410684874907) (lf 3162467)) (node (lf 85837127663781805736280084) (lf 35738222010417) (lf 66528037642281) (lf 102264782405656)) (node (lf 30239724216359) (lf 13893214411) (lf 876635) (lf 117659421818926))) (node (node (node (lf 1171471) (lf 15436914790) (lf 1171471) (lf 1171471)) (lf 1450033) (lf 14295916693) (lf 3211577)) (node (lf 100066162573463) (lf 66524279136309) (lf 121510733389981) (lf 3342701)) (node (lf 720663361889681550) (lf 1745101) (lf 129758144512202) (lf 100066027552796)) (node (lf 1384489) (lf 7315628109) (lf 3195139) (lf 15369420854))) (node (node (node (lf 13892837519) (lf 16241279088) (lf 13892837519) (lf 13892837519)) (lf 1466419) (lf 118211661586583) (lf 3342661)) (node (lf 7969822190145161576596) (lf 1531963) (lf 106994141370980030466244642) (lf 3449251)) (node (lf 35736342732825) (lf 127008023109831) (lf 1657386792527724592) (lf 100066161770526)) (node (lf 12416524425) (lf 936862535504150670) (lf 3326221) (lf 133053390143546)))) (node (node (node (node (lf 1006706695) (lf 917571) (lf 1006706695) (lf 1006706695)) (lf 4094009387) (lf 114912656949392) (lf 3178789)) (node (lf 5570453523) (lf 4094074901) (lf 119311240331416) (lf 3490135)) (node (lf 14698143899) (lf 35738222026781) (lf 128108608643271) (lf 119856431841296)) (node (lf 434211) (lf 15638077641) (lf 13724904574675183108148) (lf 14362001443))) (node (node (node (lf 1400975) (lf 128657222615126) (lf 1400975) (lf 1400975)) (lf 1360113478899417126) (lf 5973385299) (lf 3457327)) (node (lf 30238650327059) (lf 1396146124410372118) (lf 120410617757850) (lf 3342691)) (node (lf 6936696433977169445004) (lf 1441187618644951072) (lf 128108608430249) (lf 117657945423896)) (node (lf 56628003266567) (lf 129207314800843) (lf 2007277) (lf 126455514972206))) (node (node (node (lf 25840603750407) (lf 1876080) (lf 25840603750407) (lf 25840603750407)) (lf 62125695688745) (lf 14832803989) (lf 3375425)) (node (lf 1253401) (lf 66524279136297) (lf 995415378645057692) (lf 3457393)) (node (lf 87971601760398) (lf 47834058006599) (lf 129207784521898) (lf 113260167282716)) (node (lf 3825606697) (lf 15906480331) (lf 3318163) (lf 133053121708086))) (node (node (lf 44532435656719) (lf 63225610002451) (lf 118211594469526) (lf 3342663)) (node (lf 1269787) (lf 3959840811) (lf 133056612303075) (lf 3187075)) (node (lf 4362346525) (lf 1646665) (lf 7852679251) (lf 113260301500446)) (node (lf 32438747504683) (lf 1712209) (lf 3522833) (lf 14362001472)))) (node (node (node (node (lf 4764852231) (lf 119860592590926) (lf 4764852231) (lf 4764852231)) (lf 7315267629) (lf 63228026216531) (lf 3309861)) (node (lf 10182981059645284720658) (lf 12685058227) (lf 51133398212635) (lf 3244381)) (node (lf 33537051025429) (lf 103916399665309) (lf 127558852821158) (lf 9664593936)) (node (lf 1417385) (lf 15638012041) (lf 66527500640313) (lf 917539))) (node (node (node (lf 1663147) (lf 14630559834) (lf 1663147) (lf 1663147)) (lf 97318524510351) (lf 7852466261) (lf 3277107)) (node (lf 47830836371463) (lf 100617327796375) (lf 6241869853) (lf 3506535)) (node (lf 8117414155484147122316) (lf 811075) (lf 7315742795) (lf 126454038577176)) (node (lf 100617059377319) (lf 1053962173398221003) (lf 1941693) (lf 11677925422))) (node (node (node (lf 9961593097067841052678) (lf 1876088) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 35737416605713) (lf 48934106488855) (lf 3506497)) (node (lf 48932092846089) (lf 66524816023593) (lf 193520221225040) (lf 3359091)) (node (lf 35736342749213) (lf 56630151012359) (lf 13429720636300764741676) (lf 15369207836)) (node (lf 7046766601) (lf 8707854109071898132620) (lf 3482023) (lf 113262180548666))) (node (node (lf 7674566190327676371080) (lf 133603213615283) (lf 5973401673) (lf 3342667)) (node (lf 50031738724379) (lf 103916399648939) (lf 893029) (lf 3416479)) (node (lf 4362346513) (lf 4899528713) (lf 134706483716307) (lf 15369224222)) (node (lf 102816082665643) (lf 7583965263) (lf 3375385) (lf 15435874368)))) (node (node (node (node (lf 9740205152083657170950) (lf 128656685744206) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 12684992683) (lf 133605092925651) (lf 3309863)) (node (lf 116560313385109) (lf 12416622741) (lf 6107521051) (lf 3473761)) (node (lf 51131384569883) (lf 12685107357) (lf 1908841) (lf 86871619387416)) (node (lf 1876141) (lf 58829979639883) (lf 1693419987324829752) (lf 102266258800686))) (node (node (node (lf 1207006484530167821) (lf 14630649946) (lf 1207006484530167821) (lf 1207006484530167821)) (lf 792729753094504590) (lf 7852433429) (lf 3424567)) (node (lf 100615985504407) (lf 101167352037526) (lf 12839352759550854397980) (lf 3342697)) (node (lf 1288047087694594062) (lf 11953940565911115726914) (lf 7181262891) (lf 10201530392)) (node (lf 100067236446375) (lf 7315497035) (lf 15906611389) (lf 113261912113206))) (node (node (node (lf 96217938927759) (lf 15436021862) (lf 96217938927759) (lf 96217938927759)) (lf 62126769446929) (lf 1540279456911376406) (lf 3195205)) (node (lf 101715631349897) (lf 101717107974297) (lf 1859683) (lf 3342709)) (node (lf 2214846489) (lf 98531217821732469624815622) (lf 1067481769849749676) (lf 133051376877596)) (node (lf 15637749927) (lf 1504246261309030414) (lf 3211529) (lf 15369453626))) (node (node (lf 1543675923) (lf 133053390684339) (lf 66526426882073) (lf 3490127)) (node (lf 10404369013426366930962) (lf 103366643826858) (lf 1941733) (lf 86871082516496)) (node (lf 88521223381137) (lf 7047159881) (lf 134156727894226) (lf 133051511095326)) (node (lf 129205167038635) (lf 7583965257) (lf 3244315) (lf 983104))))) (node (node (node (node (node (lf 548871) (lf 1876035) (lf 548871) (lf 548871)) (lf 15772115115) (lf 941365585509941392) (lf 3473695)) (node (lf 5570224147) (lf 4094107701) (lf 119311441764505) (lf 3359063)) (node (lf 14698127515) (lf 1548349) (lf 1612345848116297766) (lf 9664225296)) (node (lf 352291) (lf 15638012103) (lf 66528306159701) (lf 524323))) (node (node (node (lf 1400973) (lf 14362124374) (lf 1400973) (lf 1400973)) (lf 15906218125) (lf 133055538430163) (lf 3326251)) (node (lf 30238650343447) (lf 1396146674501828646) (lf 120960977617098) (lf 3228003)) (node (lf 85837127663781805736280076) (lf 1441187618913452080) (lf 108807456308923179341512744) (lf 10201071640)) (node (lf 56628003282983) (lf 129207314784459) (lf 876603) (lf 119858445107246))) (node (node (node (lf 25840603766799) (lf 15704342629) (lf 25840603766799) (lf 25840603766799)) (lf 35737416622125) (lf 14832836821) (lf 3359035)) (node (lf 117658348617879) (lf 35737953558569) (lf 14832853149) (lf 3285391)) (node (lf 720663361889681550) (lf 1876181) (lf 129758144512170) (lf 102265050841116)) (node (lf 3288670247) (lf 6241755149) (lf 3227907) (lf 126456051843126))) (node (node (node (lf 13892968591) (lf 983152) (lf 13892968591) (lf 13892968591)) (lf 32439284441139) (lf 118761685926086) (lf 3162439)) (node (lf 7969822186296669536392) (lf 4094124083) (lf 133606435250403) (lf 3473785)) (node (lf 2214830105) (lf 117661570236615) (lf 1657386792259289136) (lf 102265185058846)) (node (lf 15637881001) (lf 114363102478478) (lf 3211535) (lf 12483231802)))) (node (node (node (node (lf 2617319431) (lf 16241279043) (lf 2617319431) (lf 2617319431)) (lf 7315234859) (lf 1728595) (lf 3195173)) (node (lf 1220629) (lf 7852236853) (lf 1794139) (lf 3539287)) (node (lf 120409073901723) (lf 35738221977629) (lf 128108608643239) (lf 9664503824)) (node (lf 434217) (lf 14027399305) (lf 16443662549) (lf 14630469667))) (node (node (node (lf 1663119) (lf 14362214486) (lf 1663119) (lf 1663119)) (lf 1360113478899417102) (lf 6241820755) (lf 3506479)) (node (lf 47830836371475) (lf 101717107957927) (lf 1810525) (lf 3359079)) (node (lf 8117288054694580748428) (lf 581699) (lf 128108407095464) (lf 119856968712216)) (node (lf 88858040197222780681601030) (lf 14698537163) (lf 2007261) (lf 128654538260526))) (node (node (node (lf 43432789794823) (lf 16241279077) (lf 43432789794823) (lf 43432789794823)) (lf 35737416622097) (lf 9003002018649834406036) (lf 3408193)) (node (lf 31338296188951) (lf 66524279136281) (lf 6241853521) (lf 3482023)) (node (lf 87421510402190) (lf 56630151028807) (lf 1941613) (lf 117658213859356)) (node (lf 3288670217) (lf 14832771277) (lf 3326211) (lf 12214796342))) (node (node (lf 82209907429036952849072140) (lf 92487031319405306755432466) (lf 1777753) (lf 3162443)) (node (lf 17044376608787) (lf 3959840795) (lf 1876069) (lf 3219847)) (node (lf 35736342700049) (lf 5436416071) (lf 7852679219) (lf 117658348077086)) (node (lf 58827026571307) (lf 5436465229) (lf 3293461) (lf 14630469696)))) (node (node (node (node (lf 2617434119) (lf 13825253454) (lf 2617434119) (lf 2617434119)) (lf 7315365933) (lf 50033618214931) (lf 3326245)) (node (lf 10182981059645553156114) (lf 12148170901) (lf 6241869851) (lf 3318163)) (node (lf 51129237069845) (lf 12685107381) (lf 1044962122311188646) (lf 133050571571216)) (node (lf 1482921) (lf 8560262142083443769480) (lf 1693419988130267224) (lf 16241279011))) (node (node (node (lf 909820593553129612) (lf 15369715802) (lf 909820593553129612) (lf 909820593553129612)) (lf 97318524477583) (lf 5973385237) (lf 3309875)) (node (lf 47832447049751) (lf 101167352135846) (lf 51133398229021) (lf 3539303)) (node (lf 1302559) (lf 598083) (lf 7315742763) (lf 128653061865496)) (node (lf 127005338443943) (lf 1679437) (lf 1810621) (lf 102266795671606))) (node (node (node (lf 10671497359) (lf 128658296356966) (lf 10671497359) (lf 10671497359)) (lf 62126769446957) (lf 1540279456911474758) (lf 3522881)) (node (lf 84628054252200188107210772) (lf 66524816023577) (lf 193520221224992) (lf 3178869)) (node (lf 2214846493) (lf 56630687883271) (lf 15906726093) (lf 126454307012636)) (node (lf 11879653543) (lf 1695823) (lf 3514795) (lf 117660227125306))) (node (node (lf 7674638247921714299016) (lf 133603213631667) (lf 8120901719) (lf 3359055)) (node (lf 32437673615379) (lf 103916399648923) (lf 958565) (lf 3383707)) (node (lf 88521357631641) (lf 5973352521) (lf 134706483716275) (lf 126454441230366)) (node (lf 11745468587) (lf 5436465169) (lf 3424537) (lf 15704342592)))) (node (node (node (node (lf 92919001391241) (lf 13825343566) (lf 92919001391241) (lf 92919001391241)) (lf 15906218155) (lf 133605361361107) (lf 3326247)) (node (lf 116560313417877) (lf 12685058197) (lf 12765561280206010400794) (lf 3490145)) (node (lf 51131384569877) (lf 12685058205) (lf 66528037642343) (lf 10200834072)) (node (lf 1876149) (lf 12175328519691929477186) (lf 942187) (lf 11677466670))) (node (node (node (lf 10537279629) (lf 133055537627226) (lf 10537279629) (lf 10537279629)) (lf 96768768688270) (lf 14564368595) (lf 3473719)) (node (lf 118208171548823) (lf 100617260679318) (lf 14832853205) (lf 3178861)) (node (lf 1288047087694561294) (lf 1679561) (lf 130307900334283) (lf 86871887822876)) (node (lf 126455515512999) (lf 6241787981) (lf 134156258083004) (lf 117659958689846))) (node (node (node (lf 113810124972175) (lf 15704391786) (lf 113810124972175) (lf 113810124972175)) (lf 97318524526737) (lf 1540278906820018198) (lf 3227973)) (node (lf 119309428072601) (lf 101717107875993) (lf 63229100089443) (lf 3252619)) (node (lf 35736342749201) (lf 118211393167559) (lf 62129454063665) (lf 10469965852)) (node (lf 12416589993) (lf 1504245711217672206) (lf 3227913) (lf 126456320278586))) (node (node (lf 1812111379) (lf 1482805) (lf 8120901717) (lf 3539279)) (node (lf 10671595675) (lf 103366643826842) (lf 2007269) (lf 95667175669776)) (node (lf 88521290514584) (lf 5973286921) (lf 134156727894194) (lf 10604183582)) (node (lf 15772000427) (lf 7583965201) (lf 3391773) (lf 13825065027))))) (node (node (node (node (node (lf 548883) (lf 15435874371) (lf 548883) (lf 548883)) (lf 1417261) (lf 114912791199888) (lf 3490079)) (node (lf 3422773267) (lf 3825639445) (lf 119311441666201) (lf 3424599)) (node (lf 120409073885339) (lf 35738222026805) (lf 1612345848116068390) (lf 113259361976336)) (node (lf 417827) (lf 13490512009) (lf 66528306159669) (lf 548899))) (node (node (node (lf 1663117) (lf 15369683030) (lf 1663117) (lf 1663117)) (lf 1433647) (lf 133055538446547) (lf 3359023)) (node (lf 47830836387863) (lf 1396146674501828630) (lf 120960977617050) (lf 3260771)) (node (lf 103914386186389) (lf 1441187618913452064) (lf 108807751456828358694338600) (lf 10201096216)) (node (lf 30239724199943) (lf 14698520779) (lf 745531) (lf 11677769774))) (node (node (node (lf 43432789811215) (lf 15705350250) (lf 43432789811215) (lf 43432789811215)) (lf 62125695688749) (lf 16443449557) (lf 3277117)) (node (lf 117659959230615) (lf 35737953558553) (lf 14832803997) (lf 3375473)) (node (lf 87971601793174) (lf 125358554317000) (lf 129758144315562) (lf 10469507100)) (node (lf 3825541159) (lf 14027432139) (lf 3285391) (lf 128655075131446))) (node (node (node (lf 113811198828687) (lf 16241328242) (lf 113811198828687) (lf 113811198828687)) (lf 32439284424723) (lf 118761685926038) (lf 3211591)) (node (lf 7969822190145161576584) (lf 4094124075) (lf 128658297356515) (lf 3506553)) (node (lf 35736342732817) (lf 126457663258823) (lf 1990771) (lf 10603724830)) (node (lf 15637749897) (lf 114363102445710) (lf 3457297) (lf 548928)))) (node (node (node (node (lf 1543626759) (lf 983107) (lf 1543626759) (lf 1543626759)) (lf 4094042157) (lf 50033618231379) (lf 3227941)) (node (lf 29139004497941) (lf 7852171285) (lf 6241869907) (lf 3211609)) (node (lf 14698373275) (lf 35738221912093) (lf 127008828350631) (lf 126453501706256)) (node (lf 434221) (lf 15638143177) (lf 16443662517) (lf 1876003))) (node (node (node (lf 1400987) (lf 133055269191766) (lf 1400987) (lf 1400987)) (lf 1360113478899384334) (lf 7852433491) (lf 3522863)) (node (lf 47832446984211) (lf 101717107957911) (lf 6241869909) (lf 3424615)) (node (lf 8117414157133615939732) (lf 614467) (lf 1925227) (lf 10201374744)) (node (lf 88859811084653856798556166) (lf 15772278987) (lf 2007229) (lf 11677859886))) (node (node (node (lf 43433863536647) (lf 16242221170) (lf 43433863536647) (lf 43433863536647)) (lf 62126769446959) (lf 1761367) (lf 3440961)) (node (lf 48930482233367) (lf 35737953542169) (lf 6241853473) (lf 3506545)) (node (lf 1318945) (lf 56630687899719) (lf 62129722712141) (lf 119857237147676)) (node (lf 7046832169) (lf 15906513101) (lf 3350935) (lf 12482773050))) (node (node (lf 82209907429036952849072136) (lf 102816619602099) (lf 5973401685) (lf 3244363)) (node (lf 32437673631771) (lf 3959775259) (lf 827491) (lf 3244411)) (node (lf 2214797329) (lf 5973286983) (lf 7718330451) (lf 119857371365406)) (node (lf 58827831894059) (lf 62127843434573) (lf 3326229) (lf 827456)))) (node (node (node (node (lf 4764917767) (lf 15369617486) (lf 4764917767) (lf 4764917767)) (lf 7315234829) (lf 102158438020455122562727954) (lf 3162407)) (node (lf 99516339658901) (lf 16443154611) (lf 6107586635) (lf 3375457)) (node (lf 33537051025421) (lf 103916399599773) (lf 127558852591782) (lf 9664659472)) (node (lf 1876137) (lf 1663051) (lf 1693419988130267192) (lf 983075))) (node (node (node (lf 1155085) (lf 126458467762266) (lf 1155085) (lf 1155085)) (lf 792729753094504590) (lf 7852499029) (lf 3326259)) (node (lf 47832446984199) (lf 101167352135830) (lf 6241820701) (lf 3211625)) (node (lf 17044242358287) (lf 630851) (lf 7181459531) (lf 10201464856)) (node (lf 127005875314855) (lf 5436448843) (lf 16443613373) (lf 12214337590))) (node (node (node (lf 11745239183) (lf 15435956326) (lf 11745239183) (lf 11745239183)) (lf 35737416572945) (lf 12617969311018801217558) (lf 3547567)) (node (lf 84628054252200188107210760) (lf 94298575369917379513745432) (lf 193520221159456) (lf 3277173)) (node (lf 18144022437905) (lf 98530627489893313900199942) (lf 15906726061) (lf 128653330300956)) (node (lf 12416524455) (lf 1504246261309063238) (lf 3547567) (lf 119859250413626))) (node (node (lf 7674638256168252850312) (lf 102266796671155) (lf 5973401625) (lf 3440975)) (node (lf 50029859659795) (lf 103916399583387) (lf 1876195) (lf 83572547584016)) (node (lf 88521357631633) (lf 7047094345) (lf 134706483585203) (lf 128653464518686)) (node (lf 129204361732267) (lf 62127843434513) (lf 3490073) (lf 917568)))) (node (node (node (node (lf 110511187435657) (lf 133054732320846) (lf 110511187435657) (lf 110511187435657)) (lf 12685025453) (lf 133605361377491) (lf 3162411)) (node (lf 1237015) (lf 16443220149) (lf 121510733439179) (lf 3514795)) (node (lf 51131384569869) (lf 12684992669) (lf 62129454243913) (lf 95667712540696)) (node (lf 125356406571176) (lf 120410416455883) (lf 942171) (lf 11677491246))) (node (node (node (lf 13758603405) (lf 14630715482) (lf 13758603405) (lf 13758603405)) (lf 96768768655502) (lf 14832804051) (lf 3506487)) (node (lf 118209782161559) (lf 1515577) (lf 121510733455517) (lf 3244397)) (node (lf 1288046537603203086) (lf 1745097) (lf 130307900334251) (lf 10469269532)) (node (lf 126456052383911) (lf 7315529805) (lf 3162371) (lf 119858981978166))) (node (node (node (lf 113811198713999) (lf 133056611369066) (lf 113811198713999) (lf 113811198713999)) (lf 97318524493969) (lf 119311441748167) (lf 3260741)) (node (lf 6789122479188201341064) (lf 101717040857256) (lf 106993846205060452603936802) (lf 3375481)) (node (lf 2214846481) (lf 127007486189767) (lf 1657386792527921232) (lf 10603487262)) (node (lf 11879653513) (lf 114912858300615) (lf 3326217) (lf 128655343566906))) (node (node (lf 3422724115) (lf 3825639475) (lf 8120901705) (lf 3211601)) (node (lf 102815008792731) (lf 103366643761306) (lf 1892455) (lf 100065222246416)) (node (lf 88521290514576) (lf 7047028745) (lf 134156727763122) (lf 11677319203)) (node (lf 12550791339) (lf 101553901283135817486237712) (lf 3359007) (lf 14362001475))))) (node (node (node (node (node (lf 1161964990027153414) (lf 15704342595) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 3288703019) (lf 114912791167120) (lf 3522847)) (node (lf 5570256915) (lf 7852204085) (lf 119311374647496) (lf 3473751)) (node (lf 12550660251) (lf 35738222026797) (lf 1612345298024710182) (lf 117657408552976)) (node (lf 811043) (lf 14564335817) (lf 66528305913909) (lf 13825064995))) (node (node (node (lf 1269903) (lf 126458199326806) (lf 1269903) (lf 1269903)) (lf 26941189316623) (lf 1744981) (lf 3440943)) (node (lf 47832447000599) (lf 1396146674501730326) (lf 120960977551514) (lf 3309923)) (node (lf 121508719730837) (lf 1441187618913386528) (lf 108807751488355205353373736) (lf 113259898847256)) (node (lf 56628540203047) (lf 15772262603) (lf 1702423338423107642) (lf 15369355310))) (node (node (node (lf 43433863553039) (lf 917605) (lf 43433863553039) (lf 43433863553039)) (lf 35737416622121) (lf 16443482325) (lf 3350935)) (node (lf 117659959279767) (lf 66524816023607) (lf 14832738461) (lf 3441009)) (node (lf 87971601793166) (lf 1630279) (lf 1062978719843958954) (lf 10469531676)) (node (lf 2751782921) (lf 14832738507) (lf 3293443) (lf 12214730806))) (node (node (lf 1187857) (lf 63225878470707) (lf 118761685827734) (lf 3293511)) (node (lf 7969822190145161560200) (lf 4094124059) (lf 133056343867619) (lf 3539321)) (node (lf 2214830097) (lf 126458200129735) (lf 7852679267) (lf 10603749406)) (node (lf 1400875) (lf 113813011087502) (lf 3490065) (lf 13825065024)))) (node (node (node (node (lf 2617368583) (lf 117661569302606) (lf 2617368583) (lf 2617368583)) (lf 3288702989) (lf 47834460741651) (lf 3260709)) (node (lf 46731190542357) (lf 12416622771) (lf 6241869899) (lf 3539291)) (node (lf 1286173) (lf 11658617006051033448476) (lf 127558852821190) (lf 128652524994576)) (node (lf 10773348927599370633250) (lf 14564270217) (lf 1103514964915290292) (lf 15704342563))) (node (node (node (lf 1663131) (lf 14362280022) (lf 1663131) (lf 1663131)) (lf 1360112928808026126) (lf 6241853525) (lf 3162419)) (node (lf 30238650327047) (lf 101717107859607) (lf 6241869901) (lf 3457383)) (node (lf 8117414157133615939724) (lf 680003) (lf 7315742819) (lf 15369175064)) (node (lf 88859811120682653817520134) (lf 15772377291) (lf 1941725) (lf 133052584837166))) (node (node (node (lf 43433863667727) (lf 983141) (lf 43433863667727) (lf 43433863667727)) (lf 62125695688721) (lf 48934106587207) (lf 3473729)) (node (lf 48929945346057) (lf 66524816023605) (lf 5973352481) (lf 3539313)) (node (lf 18144022470681) (lf 56630687948871) (lf 62129722712109) (lf 10469810204)) (node (lf 7046897705) (lf 15906611405) (lf 3449251) (lf 12482797626))) (node (node (lf 6493974569610265067656) (lf 133602945179827) (lf 66526426882133) (lf 3293515)) (node (lf 50029859676187) (lf 11584825526706189451290) (lf 860261) (lf 3342715)) (node (lf 4362346521) (lf 7047028807) (lf 13651113095330339110962) (lf 10604027934)) (node (lf 10994736881380184383522) (lf 5436465225) (lf 3211543) (lf 1876032)))) (node (node (node (node (lf 4765048839) (lf 126457662455886) (lf 4765048839) (lf 4765048839)) (lf 11879686315) (lf 120410953392339) (lf 3211559)) (node (lf 117108525703317) (lf 12685090997) (lf 6107586587) (lf 3440993)) (node (lf 51129237069837) (lf 12685107373) (lf 127008761233574) (lf 85772107743256)) (node (lf 1482925) (lf 50033081294923) (lf 1693419988130136120) (lf 100067235512366))) (node (node (node (lf 42333143965709) (lf 128657491050586) (lf 42333143965709) (lf 42333143965709)) (lf 96768768688294) (lf 6241820693) (lf 3359031)) (node (lf 84023517546404981246148614) (lf 828762948696850582) (lf 6241755165) (lf 3228009)) (node (lf 1288047087694594070) (lf 696397) (lf 7181459499) (lf 133051108442136)) (node (lf 127005875364007) (lf 6241755211) (lf 16443482301) (lf 12214362166))) (node (node (node (lf 13892722831) (lf 133056342933606) (lf 13892722831) (lf 13892722831)) (lf 62126769446953) (lf 1540279456911474710) (lf 3178821)) (node (lf 119307280507029) (lf 94300641405253634983526424) (lf 193519952724000) (lf 3309941)) (node (lf 35736342749209) (lf 98531217785703672605851654) (lf 15906480301) (lf 10469900316)) (node (lf 11342766217) (lf 1504246261309063182) (lf 3383707) (lf 12483076154))) (node (node (lf 7674638256168252833928) (lf 133053122248883) (lf 66526426882121) (lf 3457359)) (node (lf 50031738740763) (lf 102816351084699) (lf 1908965) (lf 85771570872336)) (node (lf 88521357598865) (lf 5436416009) (lf 133605898215603) (lf 10604118046)) (node (lf 12550774955) (lf 7583965261) (lf 3522841) (lf 16241279040)))) (node (node (node (node (lf 110512261243017) (lf 13825409102) (lf 110512261243017) (lf 110512261243017)) (lf 15906250925) (lf 119861130461395) (lf 3244331)) (node (lf 17044108140563) (lf 1499191) (lf 121510733439131) (lf 3539297)) (node (lf 85835946946058649289785356) (lf 851282596235411612) (lf 66528037642313) (lf 100065759117336)) (node (lf 1368103) (lf 129206509478091) (lf 942139) (lf 113261375242286))) (node (node (node (lf 95118293082253) (lf 15435874405) (lf 95118293082253) (lf 95118293082253)) (lf 96218677297294) (lf 16443416787) (lf 3522871)) (node (lf 118209782210711) (lf 35737953558581) (lf 14832853197) (lf 3309933)) (node (lf 88521357615255) (lf 1876169) (lf 129207851638955) (lf 95667980976156)) (node (lf 126456052433063) (lf 5436448781) (lf 3187075) (lf 12214640694))) (node (node (node (lf 11745353871) (lf 15704457322) (lf 11745353871) (lf 11745353871)) (lf 97318323159184) (lf 119311441649815) (lf 3293509)) (node (lf 7969714099905612644488) (lf 101716906541208) (lf 106994141352965631956762658) (lf 3424633)) (node (lf 4362346527) (lf 127008023060679) (lf 1657386792527921200) (lf 95668115193886)) (node (lf 15637815465) (lf 114363102478534) (lf 3244301) (lf 12483166266))) (node (node (lf 1812127763) (lf 4094074931) (lf 8120901657) (lf 3162451)) (node (lf 120407194837147) (lf 846779546229620890) (lf 57731273252903) (lf 102264245534736)) (node (lf 88521156264080) (lf 14027399367) (lf 133605831098546) (lf 12214255651)) (node (lf 129205167055019) (lf 114912858316945) (lf 3408159) (lf 14630469699))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1542433c41d08c5 0x9643cd486989e2 0x934380486b849e 0x1542436c86b0df6) (w 0x21be2ae85630422 0x21ba438c3f107a9 0x1402437c55d09e2 0x1192439c32b0662)) (q (w 0x20ac05e82b50aea 0x11ac23987350f8e 0x164c15e82d3058e 0x160443187f50b2a) (w 0x6040c3850290eb 0x21e61c3834490ef 0x21ee1f383e5073e 0x21f61f3837f07c5))) (q (q (w 0x158a43fc3470a01 0x140442a888190da 0x8aa441c6c90d5e 0x1ea438688858086) (w 0x189435585010ee6 0x21b42b186c50bae 0x220c2e886e310ea 0x221e37986aa90eb)) (q (w 0x222e28388898c92 0x57c0d3824b0652 0x1ddc3d687110b22 0x223643188550f8e) (w 0x1924447c6f30bf9 0xca4449c1371123 0x1dcc3ed815f01ee 0x22562c8851b106a)))) (q (q (q (w 0x8a435686e10c4d 0x1f2c3d881a70a0e 0x2234436889510b2 0xf8c1f483ff10ea) (w 0x2ec01482010406 0x79c1b08347017a 0x16ac25184d90a8a 0x15042b88465013a)) (q (w 0x162c1ad8345073e 0x21d623585a909f6 0x51c09883ff02fd 0x8c060809907c6) (w 0x1cc2446c029005a 0x225e28d889588fe 0xc9a44cc6f30c91 0x3dc18481371122))) (q (q (w 0x1dec3f1875b02be 0x226e4368897107a 0x2276431847f0e69 0xf8c09883ff1135) (w 0xa401682030046 0x151444680bf0132 0x26644e809d073e 0x1f8c0af80f7026d)) (q (w 0x1cc244dc83d0ef6 0x1aac44d847f0a02 0x174436286030bae 0x227443688830ac6) (w 0xa41f183e90406 0x2fc4464883813a 0x226e01483e2911b 0x136404c888307fe))))) (q (q (q (q (w 0xe7c2a2888d0a82 0x220e1ff83e28133 0x1754329488d80ba 0x180244fc3290ca7) (w 0x2162450c6ad0dc2 0x174c3284895912a 0x262451c6050652 0x119425188750402)) (q (w 0xe7c2a285410ae2 0xd1c1b0835b068a 0x16b42d585a909f6 0x266235858d0b16) (w 0x1b7a43ac0e905f5 0x229e32688a58dc2 0x1b8436348a98b2a 0xeb42a048ab8dbe))) (q (q (w 0x118c457c571115b 0x2662d4846b0132 0x15c423183870911 0x162c2d4854107be) (w 0x22ce271850e9163 0x1512458c3ad1161 0xd141cf88b58052 0x21ee231848510f6)) (q (w 0x21ea45bc4850689 0x162c2d484fb115e 0x22be379862490f7 0x1a5a45cc88f0db9) (w 0x22f636f88bb8dc2 0x23062cb88bf89ae 0x158a461c15f09ad 0x1dcc37c851b04b2)))) (q (q (q (w 0x231634b86c71186 0x22c2463c51b0b25 0x223c34a487b90f6 0x230c464c13b1163) (w 0x174126875e9197 0x1b1c46288c30ac6 0x231c36f85cf0d2e 0x1bcc36e48c58a36)) (q (w 0x233e3798694919b 0x1404468c8870db9 0x190a469c51b118e 0xfec38646438de6) (w 0xfec37c48d590aa 0x16943f148d78eee 0x234e46988d9907a 0x63c32f86930c21))) (q (q (w 0x1f7a46ec33911b7 0x234c46fc8390b4a 0x16943ed48d38b02 0xd1c46988e1906a) (w 0x16a42a084d906c2 0xd141cf85ab0946 0x1aba469c4fb06b6 0x80c46948e38ba2)) (q (w 0xd6c1a2839f0a8a 0x15042b885a909f6 0x21ec1ad8345073e 0x162c2d484fb0132) (w 0x21ee2d488ac8133 0x107a44cc8990c49 0x233431b48ad8b16 0x4dc07b87d291a7)))))) (q (q (q (q (q (w 0x173c2a286010406 0x1dac356815f075a 0x67c04e80b90a06 0xaf439482b3056a) (w 0x146c463859508fe 0x14fc01483e691cb 0xbe42d287d28a7f 0x1aac28083470a7e)) (q (w 0x136447286dd0bae 0xea4251453f8a36 0x1f4c0ff82f891cb 0x140c0d385a50f42) (w 0x165436e85d70d56 0x14fc3dd48e7858e 0x146c472882111ce 0x138c2b88573104e))) (q (q (w 0x20bc415887b09b2 0x16b42d585810132 0xaf415a40998b52 0x15ce0ec852a8a7f) (w 0x145c28783df0712 0xb417d487b86c2 0x16943ee88e785f2 0x2312474c0990b5a)) (q (w 0xe1c24480bb07d2 0x11a41f383df08d6 0x2f43e248c588c6 0x11fc16384650e66) (w 0x146c463859508d6 0x1dd40af84d291d7 0xce402d847b095a 0xfec1fc83e30e1e)))) (q (q (q (w 0x195c35d886f07d2 0x140427086a10b7e 0x173c35586970d8e 0x23ac36e86df0bae) (w 0xd1c1ad83450766 0x16044748575118a 0x201c3c7858b0aca 0x214c42f851b1086)) (q (w 0x216c27d882910f6 0x107425146bb8132 0x16ac35d883710df 0x21e235dc0991052) (w 0x23161f2887b878a 0xd12474c4630056 0x13ec474835b0742 0x1aec04c88290b16))) (q (q (w 0x23b637986c491d7 0xbec477c5a50fb9 0x10742ba8837005e 0x20a42d686bb11d6) (w 0x5c446546bb8132 0xffc05d870f0eea 0xfa41c383450912 0x23a41f383df0082)) (q (w 0x118c234846b013a 0x1aec272857106c2 0x162c27d80991052 0x6dc11687aa8133) (w 0x14643e28515033e 0x165c2c98853058e 0x173c31286df118e 0x135c34a86970bae))))) (q (q (q (q (w 0xd1235dc17104b2 0x1c3c465c3ff0802 0xf7c02083e90d76 0x1aee2c084fb07ce) (w 0x18440ce8205031d 0x197c15c85c9036a 0xb3c28f83390f8a 0x214c0e782bd058e)) (q (w 0x165c2c9840d013a 0x1b7c2298459118e 0x1a5c2eb85cf0d06 0x1c3c0b884d70d2a) (w 0xdfc1a283b307fe 0x1e3c2c084fb07d2 0xd1c2398843100e 0xd741e883448b93))) (q (q (w 0x231c0358853006a 0x173c2e886df0bca 0x96426b86970d32 0xd62c084fb02e2) (w 0x1a0c09c849708a5 0x230c34a85d70bfa 0x1c3c02d877502be 0x1041a38473006a)) (q (w 0xfec02b870e806b 0x1aec2e483e3006a 0x16ac2d484a3106e 0x11cc42d858d0b16) (w 0x23ba01ac09910be 0xbc018883705fa 0xd62d680350756 0xfa42eb869509ad)))) (q (q (q (w 0x1dd41f1868302be 0xd1c084802708a6 0x107c1d586bb094e 0x217c23980350816) (w 0x11342c585ab10b6 0x21f41b340358132 0xa427185c987ce 0x11341d685450a82)) (q (w 0x1aee2ea86068bfb 0x1af236fc3a9083d 0x154430686bd8db6 0x1af432d48e9831e) (w 0x179a2a8c3390aa2 0x1af636685e78d3a 0x8a2475c1ff047d 0x9cc15a48ef834e))) (q (q (w 0x128c2b8854091e3 0x23ce2d585a90752 0xbe247ac8af0d89 0x17f404c48f784e6) (w 0xca201ac0350b52 0x12c43ab4099849a 0x1b2c30145fd9072 0xd1c1f348f98c52)) (q (w 0x23f6184875691f7 0x114a47fc34707c9 0x240624683e5068e 0x1f32481c09d0569) (w 0xeb42a282030b4a 0xd43f988f30fd6 0x168c3ea40358b52 0x23141f348f38b42))))))) (q (q (q (q (q (q (w 0x241601384a6918b 0x24261d5890787ce 0x6d428a81e30565 0x220628d88809217) (w 0x135c2c8c5910ac5 0x192434a86c50652 0x20841b08834921b 0x18be374862e921f)) (q (w 0xa8a488c0bf0295 0x14842af4913858e 0xe1c23349158492 0x23b4355491786fe) (w 0x151248dc55d1233 0x4e248ec23b0056 0xc0c43a491f91f2 0x192430183250272))) (q (q (w 0x189431485d70ba2 0x564051813a8c4b 0x248e14782749243 0x144243dc43b10f5) (w 0x224409d4925836e 0xc643e64927864e 0x24ae18c82fa9253 0x1d7c3d080bb0289)) (q (w 0x2e405d87ba925b 0x17c3cb492f828a 0x24ce34e869a9263 0x24de26a89358ca2) (w 0x19e233bc6cb0ced 0x24e631586798d3a 0x135231cc5cf0c71 0x40c3ea493b9162)))) (q (q (q (w 0x24dc193493d8202 0x24fe2e68660926f 0x129a4a0c36107bd 0x22da4a1c4bf073a) (w 0x18440848b78906 0x18a62e88628928b 0x18da4a3c64f045a 0x229c2cb49498de6)) (q (w 0x25364a486489297 0x174c31e494f854e 0x254e30282a712a3 0x18044aac6e10d09) (w 0x1a0a4acc45912af 0x257636e895b8de6 0x1b3a4afc6390c01 0xaa24b0c5630baa))) (q (q (w 0x18b24b1c60512a2 0x255433a45d58baa 0x1eec163882e92cb 0x6dc15d49678fd2) (w 0x25ae25f834492d3 0x25b63dd84730f95 0x18124b7c95b0d29 0x1bac30545d38ba6)) (q (w 0x51a4b8c18f0c82 0x25d6083897380c2 0x183c13585c50c61 0x25de412819c8b8b) (w 0x184a4bcc6570671 0x236a2e6c18f0b9a 0x8fa142c339050a 0xbe41558613804e))))) (q (q (q (q (w 0x129a46dc1f105fa 0x17c0a3497b8756 0x25fe08682fc92fb 0x13d44c0c4fb0af5) (w 0x8b445786949307 0x261e49a8326930b 0x52a4c4c0610fcd 0x2636083898b80be)) (q (w 0x52a4c7c1ff0a89 0x138c2a1499180ca 0x26564a383269327 0x1a544cbc6f30ce5) (w 0x266e1ad83e49333 0x180a4cec6ad0a09 0x173c4ce499f8cee 0x267647186868b9f))) (q (q (w 0xa6c22481270135 0xf9401583de824f 0x26864ac813a8537 0x23cc3ee85a5106d) (w 0x269637086749347 0x14524d3c3ab0945 0x6dc11f49a9836e 0x1f6c18487529357)) (q (w 0x1d6418487e0935b 0x26c60fe823e935f 0x4ea4d9c51b0a09 0x25c416b49b59146) (w 0x25c6149809a85af 0x26de27a84fb0af1 0x18c4dcc1fd0475 0x8b447c813a9377)))) (q (q (q (w 0x26fe2e886c8937b 0x2706017854509d1 0x270e3d084730f61 0x271619e83410811) (w 0x271e2ae88ab0b31 0x1ba4e4c24b0651 0x1b424e5c0230052 0x5cc0a246d18de6)) (q (w 0x69c41a49cd8176 0x105c1a249cf8f7a 0x274e13082f893a3 0x1b742cc49d583ce) (w 0x27661f483e493af 0x276e147829705f5 0x18244eec6e90b79 0x16524efc18f000e))) (q (q (w 0x160c2cb49e18a32 0x1d8c02d86fe93c7 0x11fc2cb49e58fa2 0x27a6324832693cf) (w 0x27ae42f82c70fe5 0x27b61158899064d 0x16f62df85bd000d 0x16fe2eb86370549)) (q (w 0x175e15388d30b31 0x1ce2469c3030649 0x1e6a4f7c2c5058e 0x12924f8c797058e) (w 0xc418049f38216 0x27de165859693eb 0x52a4f3c2cb13cd 0x69c28349f9813a)))))) (q (q (q (q (q (w 0x139e27a84e693f7 0x15224fec5d10c75 0xf9a4ffc02d005e 0xac2a44a018752) (w 0x25344894a038052 0xca2503c329140b 0x93c2b14a09858e 0x146c2cc4a0b87f6)) (q (w 0x23b64768672941b 0x17443274a0f8ac6 0x28460ff823a8ba3 0xca42e8c5d10d91) (w 0x285616387649427 0x128c4b5c4bb12d5 0x2866222858e942f 0xc9450dc94d0549))) (q (q (w 0x86410e823a943b 0x28860e9823a943f 0x25aa4fec9fd0d5d 0x23d41154a238802) (w 0x19fe374867e91eb 0x12a2335c6e90cd5 0x14642cc4a258752 0x28a646982fa944f)) (q (w 0x28ae3d6824b0e21 0x28aa516c225049a 0x256c3624a2b90da 0x28c616587f8945f) (w 0x12a2519c35b08cd 0x1b843564a35883a 0x28e61b083e6946f 0x119451dc4430689)))) (q (q (q (w 0x19ca51ec3cb122e 0x65c12f48cd919a 0x21ee43d8466947f 0x165a520c19105bd) (w 0x25243624a4388f2 0x291e100823e948b 0x18b247ac8f50ac1 0x7540dd462d92c2)) (q (w 0xaec524c2b512c3 0x293636385629497 0xce400389dd0cad 0x293e029814693bb) (w 0xaea528c4d90af5 0x9cc1804a5384e6 0x139627a84e494ab 0x134a52bc38106c5))) (q (q (w 0xfec26b4987930e 0x296e34e86cc94b3 0x129a52ec41d08c9 0x15e252fc4bf0746) (w 0xea41ef4a61888e 0x299623a84d294c7 0x299e234838108c9 0x1e5c534c0430df9)) (q (w 0x17162e2818e94d7 0x20e2536c2810ad6 0x167c2d28861083a 0x4dc4ab845694df) (w 0x29ce45884d294e3 0x3a42558a75826e 0x29de20e8a350946 0x29e625483c70949))))) (q (q (q (q (w 0x145253dc2730afd 0x128a53ec38906fe 0x4ea53fc4a5005e 0x163a540c2a512be) (w 0xc92541c2950aea 0x42c17d494b9296 0xf5c4cc84d0950b 0x25bc26b4a8787e2)) (q (w 0x2772545c4591513 0x672546c413081a 0x135a0f9c1b303e6 0x3b409b4a8f9162) (w 0x11fc45f85989523 0xd8423448bf8a36 0x2a5601a857c9527 0xf8a510ca21047d))) (q (q (w 0x1e6254bc02f004e 0x16842d28a9504e6 0x2a6e2a985409533 0x5dc0a44a9d873e) (w 0x1a6a550c05b153f 0x29644408a5b94b6 0x1e6c37d83fb02e2 0x51c01785c89547)) (q (w 0x220a552c05b02ee 0x9cc2bd4aa7873a 0x16c07e81469553 0x2aae0a6815f0ebe) (w 0x502556c2610af9 0xf520a0c05302ee 0x1a22557c4d71332 0x1604556495192a2)))) (q (q (q (w 0xbf2556c597054a 0x146c3d64ab18606 0x2ad64af82a49567 0x1a1634288bb09a5) (w 0x1a0c09b849708ad 0x1a5432a86f30c0e 0x22ee05986078d3e 0x157255bca8f026d)) (q (w 0x256409b4ab987e2 0x3ec39f49598166 0x5640b18abb8ebe 0x2ace5598500957b) (w 0x80c52a4abf8d62 0x2b0e2c585789583 0xfbc26b4ac589c6 0x2b260e981ba958f))) (q (q (w 0x1402565c1530e7d 0x2b0a566c6a709c2 0x16943cc453b8a76 0x12c418c873e959f) (w 0x2b4e16d82b895a3 0x157256ac8bb09a5 0x198419c4ad794b6 0x534070871c8cc3)) (q (w 0x2b2c09b4ad98196 0x1c72565c0e9020a 0x9cc5674adb817a 0x2b7e2c5857d15bb) (w 0x146c28088d10b31 0x18da570c7a90f5a 0xd1c5704637919e 0xf9a467c2cb08d2)))))))) (q (q (q (q (q (q (q (w 0x117c0608ae380c2 0x11ac241871d119e 0x162c2bc84d90f2e 0xd1c4f88ae088bf) (w 0x10409d48cf88c6 0x15741f484cf07c6 0x1aac30286f30d8a 0x146c55f85010d3a)) (q (w 0x1d7c3d4854b0f5a 0x233c23f871d0176 0x118c2328347013a 0x162c2bc84d908be) (w 0x117e3d18adf0f62 0x135a302c91b0a01 0x15c37d815d1176 0x102245dc3e90ebe))) (q (q (w 0x1e843cb88bb00b6 0xd042be8add1386 0xd9c1ef83e70b16 0x271a22fc7a308be) (w 0xb2c3d6851b07e2 0x2b7438e854b0f2e 0x1114241857d0f62 0x22ee3d4846308d6)) (q (w 0x1812467c14d0289 0x1a22302c51b07e2 0x18143d646898d3a 0xd3c2c5857909b2) (w 0x22ec3d887a10a96 0x1e8c22f879f06ca 0x12ec251445f8f52 0xeb41b2445f88be)))) (q (q (q (w 0x14ec22f48bb88c6 0x14ee0a6814688bf 0xf7a31fc6550c7d 0x296c268491b87d2) (w 0x23b42ae49c78aba 0x2b761f88abf90e2 0x118a22fcac508bd 0x16c3af4ac586ca)) (q (w 0xd9c1ef4adf8df6 0x1354458813895cb 0x1bec07b83fb02ba 0x10403080570ebe) (w 0x1582573c79907c6 0x154c1a24ae987e2 0x117e3d3845f15d7 0x114a576c15f0ebd))) (q (q (w 0xd3c2ae8aef945e 0x27456c4af187e2 0x166422b84d7057a 0x1b2c37186870d32) (w 0x2b941f4855d0d92 0x1e844e18af10f3e 0xd1420c84410876 0x1eb43d8851b0aa6)) (q (w 0x117c205854b0f4e 0xeb43cf4ad98f52 0x1ec44e1851b15e2 0x1e84205854b0f5a) (w 0x1e9c1e483450832 0x2b6656c87a908be 0x195a572c0b3026d 0x195e19c86a10dd2))))) (q (q (q (q (w 0x162432f86930dad 0x146c2804af38672 0x2bde0ed82b895eb 0x2be634b895508ad) (w 0xce257dc1b50a21 0x80c13a465b8cb6 0x1e9c5754afd836a 0x143c1d6836295ff)) (q (w 0x64410d852b0a92 0x144413781b89603 0x1442581c52b033a 0x2bf60c984e315fa) (w 0x1bcc1f4869509a1 0x114c101868315ce 0x2bf40ec8517068e 0x15243d687a71606))) (q (q (w 0xd8c2874ae789c6 0xfc44e38519160b 0xeb45734b078f3e 0x1eb4205854b160e) (w 0x10fc2bd89c30f42 0x117c57f84191602 0x2b9e3d38ad909c6 0x4ac34a814d09ad)) (q (w 0xb401186f307d2 0x114c014868307c6 0x2bf40ec8517068e 0x2c0c1d684e30a92) (w 0x1a1c2294afd89c6 0x145c36483470d96 0x146429581d90aba 0x2bf43cf83f1160a)))) (q (q (q (w 0x2c0457384b10e7e 0x10f43d089c30af6 0x2bfc20c8441087e 0x117c205854b0f4e) (w 0x1b263d68ad909c6 0x15ce28785730a2d 0x15241e7802d094d 0x138c20d83450792)) (q (w 0x2b6422f86c90f46 0xe8c50b445f8f4e 0x14743498acc8d93 0x340038a8d0b8e) (w 0xf6422984590826 0x1bcc35886730d06 0x134434d86950d3a 0x1342339c3f1069e))) (q (q (w 0xce2341c45912de 0x13642bc465f8cbe 0x24fc30d469b8b02 0x80c567493f8672) (w 0x123c4384acd8a8a 0x1b8434a867509a2 0xfc435586ad0de6 0x29361088a4c95b3)) (q (w 0x1ea428d8ad90a01 0x230c3cd4ae78f5a 0x80c2a24afd8d2a 0x117c1d38acc95ff) (w 0x1b243d187a7068a 0x1542364c7a7068a 0x11f423d8b018422 0x1b1457e855d0ac6)))))) (q (q (q (q (q (w 0x2bf628d87a50f3a 0xc92581c8bd0b25 0x5c456f4b0793e2 0x2aec4964adf82be) (w 0x11340a6815f02d2 0x2c264cc84d49577 0x2c360228b0b87ae 0x1cfa587c48f07ad)) (q (w 0x4342544aab9556 0x2c4e05982a49623 0x233643888cd118d 0x112a583cb070f35) (w 0x2a8438e4b15812e 0xfec065809d0df6 0x1a1c26884d308b2 0x1abc37986cb0d2a))) (q (q (w 0x146c57085010d56 0x2b52065c7a90f5a 0xd3c57346ab82be 0x2a643cb46af8f52) (w 0x22fa355c79b0d56 0x1c741f482d302de 0x16c552834707ca 0x1e84355875f0196)) (q (w 0x1ea43d68aa30f36 0x16ec5688ace8197 0x1abc3cf80cb0956 0x117c2bc84d91386) (w 0x1502065c7a10f62 0x1abe2a186ab8062 0x32e364858b0195 0x2b6a379cab30f51)))) (q (q (q (w 0x2a663cd89f105a6 0x32c22f88bb1599 0x166445383249177 0xc0c169816f1543) (w 0x110c45b85bb0e3a 0x1e6c28d88bb08d6 0x1e9c065858b0f5a 0x1ec4364834108be)) (q (w 0x5a455740cb8f52 0x4941a783f10e7e 0x16ec3cd83950f3e 0x112c25184a511ca) (w 0x1ea422f87ad0976 0x32c3d187a11386 0x496364858b0d92 0x21c4356c9a50d59))) (q (q (w 0x26963d686f31177 0x13641ca879f069e 0x110c2bc84a311ca 0x1ea43d08125088a) (w 0x32c3d187b10d92 0x2a8e1d784a2824b 0x1e8c0928ac50886 0x2392092c6c90196)) (q (w 0x1e8c36481250976 0xd3c43840cb8196 0x1b261b08462824b 0x1aae4c984e30d55) (w 0x114a065c45f0196 0xd1c1ec4aa592ba 0x2b3616283289567 0x2b562a2802f0601))))) (q (q (q (q (w 0x15622c7c4fb0b1d 0x13dc295455989f2 0x286627d8a188a57 0x148a541c4fb1505) (w 0x13cc2c4452389de 0xd6619583588b13 0x7ba1cdc32d0735 0x13bc29241ef8306)) (q (w 0x149e27785268a4b 0x6aa135c18504d5 0xcbc20a41ab8302 0x6be0c081ae882b) (w 0xd5a0d6c1810359 0xcac1aa43578656 0x137e0c384de86ab 0x138226ec18709b9))) (q (q (w 0x17c52344e1830e 0x29b62798a6c948f 0x1a546c32f1519 0x172c00345c78b8e) (w 0x17062e080068b97 0x63a003c5c3000d 0x182c0c745c38c12 0x182e306818e8c13)) (q (w 0x63a306c60f031d 0x196419c418f8c22 0xce632e83388c1f 0x169a308c6ed0b4d) (w 0x1bc42fd45a78dde 0x17ce37085f28bf7 0x17d22f2c6cb0bc9 0x19542f445f58d3a)))) (q (q (q (w 0x17de32a85f68bd3 0x198a32ac6e90d41 0x1ba430a46598dd2 0x1876374861c8c2b) (w 0x18222e0c6eb0b81 0x1bac30746098dd6 0x197636d86a28c1f 0x1ada2edc6db0bb5)) (q (w 0x1b6c00346638db6 0x182e36d860a800f 0x1a9232dc6db0cb5 0x1b0c306469d8d86) (w 0xce636183388c1b 0x199a2f5c6930bd5 0x1a4c33746678d26 0x171e34985c68cdf))) (q (q (w 0x177232fc6930cbd 0x191c2f045dd8c8e 0x17b632385ec8bc3 0x188a30dc6470c35) (w 0x191c31a46238c8e 0x172e32385ca8c6b 0x137226fc33109bd 0xcc427044dd8662)) (q (w 0x137e27684de89c3 0x138226ec4ed09b9 0x13d427444e189da 0x191e21f8a8289d3) (w 0x2702349c18514d9 0x11bc32f46a1805a 0x2a9446346a388ee 0x1ade18483248d4b))))))) (q (q (q (q (q (q (w 0x1582361c653064d 0x1b6e19386cb8ba2 0xae2319c5c70c65 0xe9425346e1833e) (w 0x1bae0778ae48dd3 0x15fa376c43d14c1 0x4e2377c57b087e 0x27061ed86f1933e)) (q (w 0xbea530c1390ebd 0xd1c2b94a6d81fa 0x2a964df85609507 0x172c3544adb87ea) (w 0xca4453859895c3 0x2c5e205857c95cf 0x2c6628c819f0a29 0x1bc41eb4b1b868e))) (q (q (w 0x29461308a508de3 0x1d7a58ec40b08ad 0x15cc3d44b1f826e 0x182435a85229643) (w 0x2c9608584a69647 0x1e9c1a3834f1641 0x2c9e01784a49643 0x1292594c41714fd)) (q (w 0x3a42534b2b81d2 0xca42e88562965b 0x2cc63d3819c965f 0x264a599c169130d) (w 0x114a59ac45f0406 0x441ac4b3792de 0xfc41eb887106b3 0x2cee0cf85109673)))) (q (q (q (w 0x73c2914b3d8a32 0x131426383448a47 0x2d06329867a967f 0x2c562c584191629) (w 0x1c725a1c16f0649 0x108c2314abb9576 0x2aee0b78aba968b 0xd661eb835907a9)) (q (w 0x150255dcabb0f35 0xa1c2c44b4789c6 0x10642bc4b498b32 0x2d242c94b4b8b16) (w 0x2d362c6857a9693 0xedc1ea4b4f84de 0x342e54b518776 0x20c20a4b5387b2))) (q (q (w 0x1a025aac45308b2 0x1164041841516a6 0x106c065408388a6 0x165a5abc7a7068a) (w 0x129a291c5930a46 0x1e6a5acc1470056 0x1a4425c4b5b82d2 0xe6c1ea44b98cb6)) (q (w 0x27405d8b1e8cb7 0x158c1e08b008d23 0x1eb4580c51b0aba 0x1ec43ce87a50a5a) (w 0x2d7620e8a7e963f 0x1bea35cc5cd0d71 0x534011802900e2 0xdfc26884d307e6))))) (q (q (q (q (w 0x255422f8697070a 0x12742298b470a92 0x2d7e1a384e30816 0x2d86192893509a5) (w 0xd7c459838d08c5 0xd7c4b54b638196 0x2d9e0818a3496cb 0x129a5b4c0bd14b9)) (q (w 0x2db60868b6b875e 0x2db45b7c5af0a89 0x80c5b9c3af16e3 0x1e642cd87ab16eb) (w 0x38a5bbc7af0b3e 0xe541eb4b7992e2 0x42c0a584a70082 0x2dee04e80b30ebe))) (q (q (w 0x12940858acb0ebd 0x256c5bd84570816 0x1a7c34a86bb132e 0xd1c28c88b29597) (w 0x256c4df84530aba 0x2daa5bdc6950d32 0xebc5a34b7d8212 0x1d7c4618b7b0a96)) (q (w 0x1eb44e187a116fa 0xfc43cd8aa30816 0x1442551cb770f5a 0x15e25bfc5170706) (w 0x271a5c0c4e30b56 0x152c28c87ad07e2 0x12745af8b471166 0x1e8455184ab1702)))) (q (q (q (w 0x129a551cb771386 0x2d7e139810d13ea 0x42c0a380530df5 0x135c3af814d02e2) (w 0x2d7c3cb8acb1186 0x1e843d6879b07e2 0x1eac2d187991386 0x2b92565cb771546)) (q (w 0x42c3af815314e6 0xc417e4a7381d2 0x9cc3cb8a730952 0x1e842d585b30afa) (w 0x168c3cc8b771386 0x2b2c261873f0956 0xbea539caa30f56 0x2e161398b838b66))) (q (q (w 0xca257ccaf909a5 0x5dc3cd89f11456 0x1c743af8145029a 0x115c04e80a70166) (w 0x1a7c34a865312b6 0x1e5c3d683f109a2 0x29cc205849f170a 0x168c3cc8acb0956)) (q (w 0x1e843d88aa30f56 0x2332539cb771386 0xe543d689a50d36 0x1ea41a787a90946) (w 0x1e844e18b7714e6 0x10b4463469b8f62 0x256c452808308a6 0x134434a8697132e)))))) (q (q (q (q (q (w 0xbea466c34f07e2 0xc245994aa3820a 0x12ac46687ac9597 0x1df43ce869b1667) (w 0x159424589c30f62 0x1e8453987a916ee 0xe5409287ac8d37 0x19bc32d4b85894e)) (q (w 0x23342708b510d4e 0x1e743d686f307e2 0x19dc2b2848b0efa 0x102c229868711c6) (w 0x2e12337c7a9069e 0x1e6408686870cee 0x102c229866f0b46 0x2ddc3d887a9069e))) (q (q (w 0x1e8453989c30d36 0x159453987a91666 0x1df43ce848b16ee 0x19be4e187a10f62) (w 0x138c2bc85a90d5d 0x134445e8b488d37 0x10362ce848d081a 0x1a5c2dd8ad109a1)) (q (w 0x2bc44aa85810a96 0x1b4c20684530d4a 0x2b6428084e10caa 0x1a6c3d4834f0a36) (w 0x16943cc87ad07e2 0x16843d5859d0f5e 0x123c268440d8f46 0x255433b869707aa)))) (q (q (q (w 0x107a34dc4530d0e 0x1ebc2718b21067a 0x1a6c2d087ab0b3a 0x103420587ad07e2) (w 0x270c33787a30f62 0xd3c3d446a58f42 0x1eb41f8869b0d4a 0x1e843d8840d0816)) (q (w 0x103633787a31386 0x1ea433983970249 0x134434a89971702 0x1e743d287ad07e2) (w 0x1ebc4e187a10efa 0x1e8c2d087ab0b3a 0x19ce20684ab0cde 0x1ea4355854b16f5))) (q (q (w 0xfc4268869b069e 0x1e84339840b0f5a 0x1eac2ce87af1386 0x12ac33787a30b42) (w 0x274234440d881a 0x18540d5466f868e 0x1a6e14882768ce7 0x233618086a585fa)) (q (w 0x166c3cc8b6d0f55 0x10345ae87af0b3e 0x21a419b8b4894e7 0xa1c2e686c10db2) (w 0x231c2cc82110392 0x1a5c4df88a50ac6 0x146c26889c70d32 0x1b0649d81368423))))) (q (q (q (q (w 0x2ec3af80ed02a6 0x11fc232871d013a 0x1eb41f8821108d6 0x2e0426187a90e7e) (w 0x168c3d787ab083a 0x12ac3be87a50b3e 0x1e5c16582a495a3 0x15f256cc26104e6)) (q (w 0x18fc56c8b218b56 0x274268871d0d3e 0x118c234846b090a 0x269256cc3f10956) (w 0x8444e385310a5e 0x146c1f8877d0f4a 0x1eaa599c7ad0f52 0xebc4d28abf0a5e))) (q (q (w 0x146c0868a35072a 0x2b641a3835f0f52 0x10743d683f112d6 0x29cc568879916ee) (w 0x29ce20687b10f4e 0x1b1c36b88a51691 0x12bc2568b010cbe 0x195a568c51b0422)) (q (w 0x181455f84e1072e 0x269255fc3f10a36 0x1abc2a284d9072a 0xd1c1018abf0a96) (w 0x2b44235847b08c6 0xda43d487ad07e2 0x1e743d280cb16c6 0x1ebc3d587a30efa)))) (q (q (q (w 0xe9e1d38afe934b 0x1bcc4348a371499 0x117c1d38344949b 0x10344d284190f4e) (w 0x1ebc2d087ab0f62 0x1e8c2d287990b3a 0x9c42bd43a794e6 0x15545988ad98b1a)) (q (w 0xd7c45986af0a52 0x13343484b3189c6 0xc6409744cd8926 0x1cfc37d81010076) (w 0x13540a68b5b02ba 0x1b3435d8933099a 0x1e642a5855d0d9e 0x133605d875f0b4a))) (q (q (w 0x2b5656a85770d5d 0x1e642338203099a 0x1ebc2d087ab0b4a 0x1c7423587a30b3a) (w 0x80c56a44cd88fe 0x13341a38abf0a96 0x1ea428d8ad108f6 0xfc41d383691662)) (q (w 0x1e743d289a50f5a 0x1e6420687b10efa 0x1eac2ce87af0b4a 0xe9e53987a30b42) (w 0x3bc0a9888f0d21 0x1c7405d875f15fa 0x11ac23f873f08ce 0xd1410883b3098e))))))))) (q (q (q (q (q (q (q (q (w 0x32c59a84190f52 0x1ec43be87a50f4e 0x1eb425587af0f56 0x269608082fc899b) (w 0x132418c8ad18406 0x133456ac33b067a 0x2932266c7ab0f46 0x197c35386bf09c2)) (q (w 0x11f423d83b3157e 0x1ea459983450a36 0x1e9c0658b350832 0x1e643d8879d0f4a) (w 0x1ebc2d087ab0b4a 0x2b543d683f10b3a 0x1eb41f884cd068e 0x16843d585a50f32))) (q (q (w 0x103453987a30b3a 0x143a1d3c3a70956 0x2d12206c519068e 0xaca266c33d06be) (w 0x12f41a24a4d84e6 0x5b437d44c18982 0x24b40a3871d00a6 0x25e2496c14d0ebe)) (q (w 0x1582539c65b0cd6 0x5d45ac48ed91da 0x6e42884abf81fe 0xae4147827895ab) (w 0x1045594afd8576 0xbf2598c14b08ce 0x2cac5724b338b72 0x110c1e588789657)))) (q (q (q (w 0x2cd621084a290f3 0x2d1603680cf0275 0x6b254dc3a31535 0x9dc17c4b518c2e) (w 0x5640528a8a96b3 0x2dde2e5867096c7 0x13525bdc01b01c9 0x28c09b4b8194b6)) (q (w 0xf3c1e484a2970b 0x2e261e58344970f 0xbea596c4ab1659 0x42c17e4b8b84e6) (w 0x195e32b84e0971b 0xcdc2078b770735 0xf640418453001a 0x1a544cb895b10e2))) (q (q (w 0x2dde1f884d10d06 0x1cfc3af8105028d 0x2e3e0a6816902be 0x170a5c8c41f0af1) (w 0x2e562708b938caa 0x24b25cbc3610a1d 0x2392496c159157a 0x11344964abd8876)) (q (w 0x1040308a60925b 0x3a40848a609733 0x104229840b0952 0x29861ef83e3068e) (w 0xd844a0802b07c9 0x2e7607d81469737 0x5a40af873f0ebe 0x2e3a5cfc14d15be))))) (q (q (q (q (w 0xa7417d4adf95be 0x2e3e0748b98853b 0xd5a5d0ca5b0ac1 0x2e8e22b8453002a) (w 0x2e961d6889b0a91 0x1e8a55ec4431579 0x129a5d3c7af0b3a 0x22d25d4c3a9171e)) (q (w 0x1a7c35d8ba90b5e 0xfa451c8abb09aa 0xe9c3cf83a91282 0x2aec5c04ba9974e) (w 0x1ea43d6851b0aba 0x15045d283e90a96 0x2e9c1d48ba909ce 0x2ea61d3879f0f62))) (q (q (w 0xea45d5ca97094d 0xf7c1ae896b175b 0x1e9c2ce87a30752 0x2ebe1d3879f0f5e) (w 0x3a42298b9911f5 0xea447284a70816 0x16bc45a887c91f7 0x1e6c5cf88fb12d6)) (q (w 0xea434f86bb0f4e 0x1a544ad859d0f46 0xe9c3cf83e909a2 0x22d63d087af175e) (w 0xea42a085af1759 0x1eb428d89c6973f 0x15042a58b9f07d2 0x139c2ce87a30752)))) (q (q (q (w 0x2ea44e188b50f52 0x1ec43d783a70f3e 0x271e1c68572916b 0xf7a45ec8bd09a5) (w 0x183c3324b9f8756 0x2ebe2cd87aa9753 0x132245ac7af116a 0x95c2e64bb1867a)) (q (w 0x2cc09d4bb384a6 0x32e1ad80ca976b 0x28ea576caed0f35 0x24b453b4bb7878e) (w 0x2fc38e83ab0ebe 0x2741d3879f017a 0x2e7c1f484d0925b 0x15cc1c48ba494ef))) (q (q (w 0xd843d384e31166 0x2aee55d84d29773 0x18fc45289f11559 0x29dc3cb869f0d2e) (w 0x1074549809d125a 0x2ee43d585a10f46 0x1e7c45a87b106c2 0x2a0c229492d874e)) (q (w 0x15e45c8840b067a 0x1e9c34a895b006a 0x122c3d083a70f3e 0x2e9253bc4e30a5a) (w 0x138c53b84d107d2 0x1eaa53bc3a70f3e 0x29de53b8a838b42 0xd74459838907bd)))))) (q (q (q (q (q (w 0x138c1d48a9b16ae 0x1aec1d58a60955b 0x1e6c56f895b0d3e 0x1eac34a85a30f32) (w 0x29861d3879f155a 0x27c44898b190b31 0x1e6c13082730f2e 0x261c08a873e9633)) (q (w 0x1bec43684c300d6 0x2e3c02b8b99094e 0x1e6c56f83e70082 0x21b44f88328822b) (w 0xfa41d5811495bf 0x1a7c2f486bb14c2 0x2ab43d585a30f32 0x269a08ac3a70f3e))) (q (q (w 0xd74229896b0816 0x1a544ad8115068e 0x4561d3879f0f4e 0x1bec02b83ab07c5) (w 0x2d5e26883e907f6 0x1e8453b87a3022a 0x1eb41d3879f125a 0x2a644784115916a)) (q (w 0x16643cc82bd13e2 0x23c634b88a50b4a 0x1eb43d4851b1576 0xd1c48d8210925b) (w 0x1394379852d0752 0x231c2c0857909b2 0x1a5434b8887114a 0x1eb42b2877d0f4a)))) (q (q (q (w 0x25ac5ae46f38f52 0xfa45cf891b86b6 0x10743d386f309a2 0xe9c3cf892d0f46) (w 0x2a5404e8b1c925b 0xaf44f88273056a 0x16842d285990f32 0x1a5434b895b114a)) (q (w 0x2aaa53bc3a70f3e 0x2a56567879b02d2 0x134c26883fb0df6 0x146c1d3879f14ee) (w 0x24b43d087ad0f52 0x170c15086729533 0x14bc2a781c90a06 0x1e94108855d0ac6))) (q (q (w 0x1bea108c51b0efa 0xfec1f282a180ae 0xd1c1a9821107d2 0x166422b8453050e) (w 0x26fc452840b118e 0x1a5c379895b110e 0xe9c3cf86950d32 0x1eb43d4851b0aca)) (q (w 0x1eb41d3879f16ae 0x2a643d1892d0f42 0x45645a87b1022a 0x15c108c3ad07c5) (w 0xfa41fd86fb06a7 0x32e06584628ce7 0x2a0a379c40106a5 0x219c3d1877d9772))))) (q (q (q (q (w 0x1e7c23589c306c2 0xe7c441492d874e 0x1bcc02b83451107 0x5c45c046f38f4e) (w 0x1e6c37986fb1102 0x1e7c06584190ce6 0x5c1aa40cb874e 0x246c43346738a06)) (q (w 0x16843d146f38f4e 0x1ea406587ab0de6 0x11ac3d889c3125a 0xe9c3cf87ad022a) (w 0x227c34f40cb916a 0xcec1a08486822b 0xf9c0178146890f 0x22d61ad829a8de7))) (q (q (w 0x15f248dc29104e9 0xc0c583492d8b02 0x2aae32f86d69533 0x157455dca5b09ad) (w 0x27661a389d8959f 0x1a5435d895b11f5 0x2eb41f484d70d3e 0xe9c3cf80cb0956)) (q (w 0x132c23e8b0091f7 0x271e4e3850e960f 0xf9a581cb0309ad 0xea44834b1d804e) (w 0x1e7c1b080cb0956 0x2c744a14907874e 0xe245948345073a 0x241c2748b971736)))) (q (q (q (w 0x32c25587a706c2 0x241e1d3879f174e 0x1e845d389c311f5 0x23ee3d78baf120e) (w 0x150426b854b15ad 0x2ebc5d683a907d2 0x1e7c3d887ad0a36 0x2e9c06584ab074e)) (q (w 0x1ebc47d87a909ce 0x2b5e1e68344920f 0x1a42339c6730a01 0x1b3c07489170d76) (w 0x2a6c58f84a7068a 0x12ac3d38bad0752 0x1c745d783a70f3e 0x270c23e847f1652))) (q (q (w 0x2e9c3d784ab0f62 0x132c47d84e70f52 0x132e0658907085e 0x138436288870ce5) (w 0x146c23e8473160e 0xe9c3be879e8ce7 0x2d1a348c7a30996 0xcf422f871d875a)) (q (w 0x14b427180351722 0xe9c3cf86911506 0x21fa01ac7a30996 0x15c2d083e509c2) (w 0x1b5c5a486dd110e 0x1bec4bc865f0caa 0x135c52c83e907f2 0x1e7c3ce87a511e2))))))) (q (q (q (q (q (q (w 0x12bc2658565074e 0x146c06587a3095a 0x1ec43d680350f52 0x19642d0867288bf) (w 0x12bc23e89790caa 0x15c4804655895a 0x1b5c5a486dd12b6 0xfa41fc86fb0cbe)) (q (w 0x1e8453b84d714b2 0x1ea428d865508be 0x12b43d887ad006a 0x1e743d287a3095e) (w 0x159406583a70f3e 0x10744d340358996 0xd426580cb0956 0x250a22fc3a70f3e))) (q (q (w 0x29641504655952e 0xd141ae83e514c2 0x117c3d087a70caa 0xe9c3cf80350996) (w 0xa8420d89a68543 0x132c3d680cb0956 0x19561d3879f006a 0xf342dd8b5f1531)) (q (w 0x2ab43d585a30f32 0x15f41ee8b18879b 0x100456f46738946 0x19cc20d834516be) (w 0x22942d18799079a 0x1a7c34b86530c7e 0x1e9c32a83e909ae 0x1ec43d580cb0956)))) (q (q (q (w 0x132c55687ad0f36 0xf361d3879f006a 0x165c3cc8b5f13e1 0x135c34b88a50b46) (w 0x16042c582a107d2 0x12ac3d887ad079a 0x132c55687ab0196 0x270c1d3879f006a)) (q (w 0x296c2b142a188be 0x19561fd8a59079b 0x21f2339c6fb10da 0x15c55383450756) (w 0x19cc4d387a70836 0x12ac3d887ad0a36 0x1e7c01a84cb0196 0x270c15087a9074e))) (q (q (w 0x104422b403588be 0x1bec0b8879a8543 0x1e7c54a803488bf 0x1e8c01a845f074e) (w 0x1cfc55f8aec874f 0x12ac01a83a716b6 0xd601a845f0196 0x32e20e835b08c5)) (q (w 0x29621d3c0a31501 0x52222fc3fb1742 0x138c2b944cb8172 0x159c29784e08ce7) (w 0x1bee1f887c68d23 0x1df63d985a50f79 0x1f223ccc1070212 0x115c2cd87bb083a))))) (q (q (q (q (w 0x1bec26b869512b6 0x52c3e287b9013a 0x102c01583af0756 0x1e6425584a5094e) (w 0x1e9e2d982fc8f4b 0x28d425287a98062 0x1ea425447ab883a 0x1eec22b840b094a)) (q (w 0x168c3e487b30f56 0x80c17e47a98b36 0x1f242cf87b30b66 0x102c22b87bb083a) (w 0x1f141d784a9094e 0x1e640a5809d0f52 0x1e94269869512b6 0xc0c17e87b28f53))) (q (q (w 0x92c115832705ca 0x14c49880290dfa 0x194c2ea87a90082 0x1e643d284d30d3e) (w 0x12c418c87408f4b 0x1e5c498823a8f53 0x1f123d5c241049a 0x1ea44c3487f8b42)) (q (w 0x80c3d582fd0606 0x16842d287c50f66 0x1e643d287bd0f8e 0x1ea610085448f4b) (w 0x1eae169811509ad 0x1ee2478c2d30f95 0x10cc14246fb8df6 0x4840e4820f077e)))) (q (q (q (w 0x14c5ce420f8246 0x1bf43a08761050b 0x5340b8816902be 0x11344b687a491f7) (w 0x93c3e3490191f6 0x240648087b4920f 0x2cc44d3c0bb0e3d 0x1e944cb846b08fe)) (q (w 0x23ec3e587c7121a 0x241c01389010f76 0x1bf403087b907e6 0xc0247dc7b500a6) (w 0x23ec498490183fe 0x25b423f89a691f7 0x138c2a449078f96 0x269e10183009263))) (q (q (w 0x5340a589070f49 0x1ed447d8799028e 0x11fc1698b608f33 0x23ee44c822a8f4b) (w 0x170a483c0f30b95 0x8ea4e1c243048e 0x3d42e349f180ba 0x29de2588aca94c3)) (q (w 0xb3618282cd0649 0x2a0e1218247031d 0x12a2446c39f1119 0xa441804a958216) (w 0x672556c2fd1533 0xb442e64abf8f82 0x2bb608282fc95bf 0x1116222843b0af1)))))) (q (q (q (q (q (w 0x1d02583c31905f9 0x7fc17e4b1982a6 0x2c7e2718444963b 0x8fa594c06307cd) (w 0x230a5abca21037a 0x2944d04b5b92de 0x2d760d985109343 0x275a5afc4ab09a5)) (q (w 0x26641eb49d792b6 0x2aae5558b4896c3 0x2b9a5a4c05d0479 0x1412573c24d0a36) (w 0x146c468c59911a2 0x2e3e0d982369703 0xd125c8c0ef0271 0x2e6e4a18b9986ba))) (q (q (w 0x2e7e14086d70b11 0xfb41ea83b90ab9 0x221c36286b10cf2 0xfb60b3873a8773) (w 0xbf25d3c96b0949 0x24642814bad8b6e 0x14640cf85d6975f 0x8b25dcc50f0a2e)) (q (w 0xe045d3462d8c5a 0x2e9a5ddc46908ca 0x16ac2524bbd882e 0xc025e0c57d177f) (w 0xbf25e1c23f0562 0x253c1944bc583fa 0x129c21e8b88929f 0x2f1e1bf8b898952)))) (q (q (q (w 0x15fc2bc829504e9 0x2f2e016823e9793 0xd9243dc87b07c9 0x2f3623484650702) (w 0x15fa5e7c41d0afd 0xa5620e8579052a 0x15fa5e8c20913bd 0xa5620e829504ea)) (q (w 0xae25e9c1fd1199 0x146c41c4bd5836e 0x253e162894e97af 0x6e2379c0610de5) (w 0x2f66287851703b2 0x1caa5edc24d1071 0x5941934bdd82de 0xe3428a4bdf8612))) (q (q (w 0x2f8e1b0851697c3 0x2f1e1f38bc707c5 0xd125f2c109028d 0xd845ec4be786be) (w 0x75413c82b497d3 0x2fae57e81bb0326 0x170a5f6c24f0dfd 0x2ea41aa4bef8c3a)) (q (w 0x99c1514ba98656 0x13dc5cb884084cf 0x9345664bf189ea 0x28e443d8a92959b) (w 0x2264114487b86c2 0x2fce1b085149133 0x2fd632489490545 0x2fde01885b3094d))))) (q (q (q (q (w 0xac01487a7094d 0x2fe61af84668f4f 0x129a45ac9171169 0x129a48bc0ff0986) (w 0x2fee5888421087a 0x10f42104bfd8756 0xd1420d8ba697ff 0x300e020814a9803)) (q (w 0x1522602c38106cd 0x1be2603c5430792 0x1c12604c047009e 0x302e60487690086) (w 0x2b3a606c3f50ac5 0x2d8426b4acf87e2 0x2cc22b4b6187e2 0x1d940ae8700981f))) (q (q (w 0x1ddc07687569823 0x2cc5404c138fbe 0x305e1f883d6982b 0x1d922e7c5cf0ce9) (w 0x21c260cc7e7009e 0x150c1ca854b11da 0x1402476c3f10a92 0x256c44384530ada)) (q (w 0x21340ce456d869e 0x30763ec819c9837 0xbf260fc0270475 0x307c17e4c21820e) (w 0x309610e88da9847 0x309e24f843d0845 0x236a614c7710339 0x1fbc0ce48db862e)))) (q (q (q (w 0x30b645e85969857 0x75414782ab05b9 0x30be5bf83628557 0x1fa2618c4e30a2d) (w 0x1442619c7f1069e 0xa5c17c4c3589c6 0x76c0ea8236986f 0x30ee44385029873)) (q (w 0xb7261ec31716b1 0xa3c13b42dd83aa 0x31062aa8542987f 0x287c17e4c4383ea) (w 0xa3c61b4c4583e2 0x76c0ea8234986f 0xfcc1fd881a988f 0x312e23f87e29893))) (q (q (w 0x31363ad847f0e2d 0x313e41e847f0e55 0x1fd2628c99707ad 0xa417e4c5387e2) (w 0x315e083814718ab 0x1ee262cc2770601 0x1a141504c5b869e 0x1a160158a348543)) (q (w 0x144262ec31305f1 0x7fc2a44c5f8a32 0xcfc27b8b0498c3 0x318e0608464960b) (w 0x31960fe80550475 0x129a633cbf50645 0x62634c3af0206 0x101a005c37b0016)))))))) (q (q (q (q (q (q (q (w 0x100a202c4050676 0xfc426a44038682 0x31ae28d855e880f 0x25941ea4c6d849a) (w 0xc64576496588a6 0x1de42ce876c95db 0x31c608284a498df 0x31ce1c683811165)) (q (w 0x31d61cf8553168d 0x152410185a50ec5 0x138c20d876d075a 0xd7463a83451586) (w 0x107a561c4e30ee2 0x24e41164c75875e 0x31d42d4857898ef 0xc42a1833d06be))) (q (q (w 0x2d2c1b14c7589c6 0xc46038c75068a 0x31d656184e30ee2 0x1dc457584e31695) (w 0x2b0c1b18c75168e 0x302c120807298f3 0xf62605c22f0452 0x1cc37c8c0907e6)) (q (w 0x30a45a78ad49813 0x18ac33c8c0903a6 0x804011875f1816 0x86c3b483471406) (w 0x31d42a481e7168e 0x2b0c1c2838306fe 0x138c63c8b7f033e 0x2f645a78c288047)))) (q (q (q (w 0x145c0ec820103f6 0x7ee01188b309c6 0x1db23afc22517b1 0x1d8c1d78ac38b4a) (w 0x30a42c6857b04e2 0x22cc28b81d90aaa 0x7ec2a185490046 0xea41f1402389c6)) (q (w 0x1f8c23c872083f7 0x1f2c23c871e8b1b 0xe261c4852a9813 0x302e23984750e71) (w 0x1c6263ac47f0e51 0x31d44174c7988fe 0x11d44074c759816 0xe0c5624c7b8e4e))) (q (q (w 0xa411b4c7d88c6 0x320613c82b298ff 0x2472641c4730ff1 0x31fc11e491d8402) (w 0x3216011877898ff 0x321e0ef81d90479 0x2e12644c1071221 0x17c4dc4b85829e)) (q (w 0x322e1a78a8a9373 0x32360af81710df1 0x13c53583ff0f71 0x13c3dc43ff8f2e) (w 0xc240b4893694d7 0x30466468c10926f 0x2e7a005c1c70015 0x13d435041c78ad6))))) (q (q (q (q (w 0x2c562418b148d43 0x2c525b1c47516c5 0x5bc3d244c5898a 0x2c5610d85588f4b) (w 0x12924fcc04113f1 0xd8c4594b9f8956 0x32361d48bc686c7 0x119a647c0170355)) (q (w 0x58c3a2436586ca 0x324e0168c1e9923 0x32562888b7f0a55 0x1ba264bc3f11915) (w 0x139a374cc0112d6 0x2e40a24c998aee 0x327630b81aa9937 0x2a32292c6b90a49))) (q (q (w 0x146c42f434d869a 0x10141c946b990a6 0x327e428819c951b 0x1722617cc2f0a2d) (w 0x15dc2544ca1875a 0x7fc6114ca389d2 0x22f645e8598994b 0xad2653c43f08c9)) (q (w 0x1af40364ca9817a 0x32ae27a819c8d7b 0x1912656c26d0339 0xbc17e46458c1a) (w 0x302660487ba995f 0x15e2658c51b0b29 0x3ac2e54cb3883a 0x32de08284a6996b)))) (q (q (q (w 0x139a65cc3af1621 0x9746564cbb9356 0x32fe5d98660997b 0x119423483811475) (w 0x330e01389aa9983 0xbe41808027143d 0x331e50188ea998b 0x3272664c24f0df1)) (q (w 0x77c64a4c9d8c12 0x33360db82b29997 0x32b25cfc40b173d 0x333e15a82b9036a) (w 0x1da2668c1b5185d 0xd3c0414cd3869e 0x11e405385d68107 0x30e46554cd58596))) (q (q (w 0xc4c17d4cd7986e 0xa7614e8aa899b3 0x336e01680311469 0x67266ec8450339) (w 0x69c3dc4cdf902a 0x3b43a64ce1902e 0x11c40e4ce381ee 0x167c2cd87dc99cb)) (q (w 0x2cc051872899cf 0x3c407b873a99d3 0x1c7c05287ba81e3 0x28c3984ce999d2) (w 0x672676c1a719d7 0x24e41eb4cef9082 0x69c42c49398456 0x10745dd4cf18f96)))))) (q (q (q (q (q (w 0x33ce1dd89dc9777 0x5c1b580870856 0x116422b84d309ae 0x1f5c3c087d308e6) (w 0xe344334cf58f9e 0xe1c43343838706 0xeac63e437f86fe 0x2edc37688670a12)) (q (w 0x29e451a8383068a 0x23221c1c41d094a 0xa9a1c6c407009e 0x16bc25145098166) (w 0x107466d83af0a8a 0x16bc01685448ddb 0x2ede1d784a30952 0x9c2a285af094d))) (q (q (w 0xc0263ec3af0052 0x43410185491932 0x284c6364c999622 0x159c2814a13849a) (w 0x229451b8cf78b2a 0x140c2c08a5099f3 0x18e451b85951226 0x7e46204a51914a)) (q (w 0x27f64fe85029883 0xc9267dc24d064d 0xaa267ec2c502ae 0x13c4de426584ca) (w 0x92c02189b499ff 0x340e31a86d89a03 0x3416516886d0fe9 0x23da683c2730af9)))) (q (q (q (w 0x2b3229ecaa90a7a 0xf62566c2c51436 0x65c5204d09869e 0x342e59c880e9483) (w 0x1ca44178c750f55 0x20ac63687e88f57 0x343e1d4880e9a1b 0x344605c80530291)) (q (w 0xa9a5a1c2d31685 0x192413589490102 0xc8a633c32318ce 0x195a453c599114e) (w 0x16542b1856707ee 0x193432788a5137e 0x195e23e847b0646 0x7fc270859f0fa5))) (q (q (w 0x152c32f85430d4e 0x26fc2b1855f07ee 0x136441187fd0c9e 0x3ec4974d139052) (w 0x5a4497c76b0e96 0x3456193814d02be 0x31d432b82c71a26 0x208c3fe847b08fa)) (q (w 0x345e415882f0a36 0x15042bc84270dbd 0x152c4168aab101e 0x159c1fc83f707e2) (w 0x231c2b1855f0b02 0x193432788a5137e 0x20a426c88230ffa 0x109e417882b0a36))))) (q (q (q (q (w 0xb1c16987291a2a 0x20ac28d8d17114e 0x1645ce46df905e 0x5a43b587070e96) (w 0x2e760a6815f02e2 0x2e5268ac1ff15d9 0x15225cac59f060e 0x2e543e981ff195e)) (q (w 0x2e7419482d1059e 0x208c23d847d1a26 0xc0c41484d90f12 0x20ac417851b0dbe) (w 0xbe42aa8cbc9a27 0x1f4c0ff85431846 0xb444b382cf172a 0x2e7432a83290e0e))) (q (q (w 0x1b7c1818d13084e 0x13643c488251046 0x20bc415851b1052 0x1dac68887068dbf) (w 0x1ca465ec15f02e2 0x259c1698d13829a 0x229a68bc323064e 0x167441046578cae)) (q (w 0x1a9c1d484e1114f 0x152c32f880f0a82 0x158c63683f707e2 0x20a426c88230ffa) (w 0x346623e847b0a36 0x346265ec14d1979 0x109e3278427137e 0xb4c3948cbd064e)))) (q (q (q (w 0x208c3fe865712ce 0x1e84417882b0a36 0x109c4174d198dbe 0x3457044279056) (w 0x244c15384e10102 0x175431f8cf9045a 0x360d386cf0d8e 0x31b4570c54b0d5d)) (q (w 0x32f43dd800d19f3 0x109c194816f0e52 0x20a426c87890ffa 0x1e84417882b0a36) (w 0x2db4410400d8dbe 0x16a4554882d0b3a 0x109e3e986af0b5e 0xb444b382cf172a))) (q (q (w 0x1e244118d19001a 0x36414882f09b2 0x1b7e1fb8b0109a9 0x2e5623d847d0cc2) (w 0x138435386df0cbd 0x165423d847d0ace 0x22944df89330b32 0xc94326864f0ca2)) (q (w 0x16c461146df8a36 0x1b7a65ec1ff0a86 0x1aa42e682cf060a 0x32f43e9859f09c2) (w 0x94c12b87a1173a 0x1ff40068241049a 0x20bc26c87891046 0x363f4882b1052))))))) (q (q (q (q (q (q (w 0xca4267c4cf0b31 0x34665d986d88dbf 0x165423d828b0b12 0x1daa68dc3250b32) (w 0xc0c0a6815f18ae 0x239a68ec3230652 0x2aa41398d1f8b5a 0x3472691c9671a43)) (q (w 0x203a692c55f0ba2 0x346a693cab91376 0x1b3c3638653114a 0x1e845ce8d279a4e) (w 0x348c6928241049a 0x1fa42d1852f0fa6 0x13643c488230a36 0x3426d882d105e))) (q (q (w 0x1d2c07e8a4e801b 0x57c0b4876b09b7 0x20aa694c325029a 0x42c20f400d801a) (w 0x9744bb4d2b85f6 0x5bc6894d2d84b6 0x34be1d785489a27 0x2b1a698c1ef0451)) (q (w 0x136c3834ac788fa 0x57c0b881690ed6 0x6dc63f44db829a 0x24940db8cca9a67) (w 0x3c0d749259a66 0x2492665c2290456 0x34d6006882709b2 0x2d342e6820512ed)))) (q (q (q (w 0x6cc489826104c6 0x14642908511033e 0x1ff42cf8657105a 0x209c26c87891046) (w 0x1aa43dd882f1056 0x19244a4800d09ba 0x2e7469a89670652 0x11ec1338588840b)) (q (w 0x32542cc8595033e 0xc142e681c10a42 0x25244528205060e 0x208c19486490c9a) (w 0x20ac41384d90f12 0x259c3dd8b9d105e 0x1a7436a86a91a6a 0x6b2102c00d09ba))) (q (q (w 0x244c15282678026 0x98c19286491292 0x81412b8bb3060a 0x208c26e86a90c36) (w 0x20bc415800d0f12 0x259c3dd8b9d044a 0x8163e985a31a6a 0x79c2a488ed1a1d)) (q (w 0x143c0cf83470452 0x3441384d90a22 0x82c43442639056 0x332c0f485cc8d3b) (w 0x195c16782c705a2 0x169441082630a32 0x1e2441187fd115e 0x1e8412687d3105e))))) (q (q (q (q (w 0x186c414882b040a 0x21a600684dd0d52 0x345a476c92f0e51 0x93441788690c92) (w 0x21a641582050f42 0x192436286df0ac5 0x8a431388af114a 0x148464a819f05ca)) (q (w 0xc142e681c105a2 0x13743548869060e 0x209c26c87891046 0x9343e9882f001a) (w 0x168c41582050f42 0x16c465742058fa6 0x7fc2a4854310d3 0x16a429e492f89b2))) (q (q (w 0x319c2a187bb0b62 0x16740c681e7105a 0x67c4108d310452 0x195c28c851104c6) (w 0x209c26c88230ffa 0x18d431182e1105e 0x22bc00684dd0d52 0x814414892f0f42)) (q (w 0x70464a42639056 0x188c69885cd033e 0xa2c4f085108a7b 0x188c698853d033e) (w 0x349459e82288a7b 0x98c29e82130412 0x208c194864d114a 0x20bc41384d90f12)))) (q (q (q (w 0x137435484db05c2 0x20a449787a1001a 0x98e457882b040a 0x16740f38d2f1041) (w 0xb1c168882d1996 0x136445782631a46 0x1374354861b105e 0x20a449787a1001a)) (q (w 0x2e944074263840a 0x243426ec3e907e2 0x20ac26c82630a7b 0x20a410284db105e) (w 0x93465e87a084c7 0x136441482630482 0x3312131c2051056 0x244c311c97704c2))) (q (q (w 0x14440cf81b303e6 0x34944a48ad90a32 0x166c2978649105a 0x24943dd89670652) (w 0x3441384d9104a 0x98c10284db105e 0x317c69246359056 0x20b41148d23033e)) (q (w 0x22bc2cd852f0a6e 0x814006882709b2 0x18d43d0882b04c6 0x348c2cd882c8a6f) (w 0x14dc3248d1d0c6b 0x14de131820509b2 0x2ce40f989f1101d 0x209428c851f0a22)))))) (q (q (q (q (w 0x20ac006882709b2 0x1a9c3338d27105e 0x14d441684df15b2 0x208c4cb859b0a5e) (w 0x98c26d882f0f12 0x259c12c87070482 0x14dc12687a1124a 0x3441382051056)) (q (w 0x7cc28844df89b2 0x20b468d8ad90a32 0x34a41818c230b36 0x259c26f86490dba) (w 0x9643d08707124a 0x98c29b8241049a 0x2094411820509b6 0x3441384d90f12))) (q (q (w 0x23b2006c82f1056 0x5340af816902de 0xc1c1828ade840b 0x98e12683270132) (w 0x137e2888c871929 0x14be16482c10b99 0x144428c8ae10abd 0x14de027876a8a6b)) (q (w 0x3312006c00d0fd1 0x11ec25c465783fa 0x101c26b83090782 0x194c499834b064e) (w 0x265c36786cd10e2 0x203c1f8890d0ac6 0x1f4c2d288210752 0x150c2a081ff072a)))) (w 0x146c41187fd0a96 0x6a7973a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1787965338231652358),(5,1188999232510689289),(6,14362107990),(17,1094503917570736158),(26,1425454),(65,3813882065134531181969828853543102339344777250),(76,11806425149669892284448),(101,8966104026902922125513),(120,711654509138894875),(138,1589806406348177440),(146,12322934004626561294410),(147,14832607381),(160,716157013416132753),(199,14905419600110310195234),(213,10846928735012546469894),(214,10847144907794660253702),(215,10847144912192706764806),(227,222109201236019),(247,1342130966965354539),(249,8523422681736645271719),(253,1058466322915647630),(258,963817603619799073),(263,212523165492200682788326650029407069528578917757329434),(264,129206576603278),(305,67963271955192637887850520033454473248),(306,11437247068317056942099),(307,10847144907794660253719),(309,11289920815357093109778),(322,87971601817745),(330,8966135553749580988598),(333,13960339654),(334,73450582312183786861117594),(336,34760011924706101771370518),(341,12416606375),(358,11806208973589042167833),(363,2434136757675242939008448914014232),(366,101717040857255),(412,14794739153262386675778),(422,2089335804690251633263741172465670),(425,129206576603281),(426,12027664488512367419398),(427,12027736546106405347334),(428,827042477460455760500823244872),(433,73450914556265487358607560),(434,8486475169637231820950),(447,1094495120404390089),(449,8966167083895043580058),(452,15638077608),(454,34155548960833047976206358),(461,1486246157188956235),(467,16926990841650492131713038),(476,13245271208861257801798),(486,1589832797848731696),(502,711654505246343185),(511,63173938059685388611739663),(513,959381633421082768),(514,14027440272),(515,1585329197416046624),(518,127008760471623),(522,12470512453668838203410),(531,8670987645819300790330),(546,133605831155925),(559,4169450597799847788561),(579,14564376781),(604,247616118703174372530829410332),(608,1026942225773822109),(610,1094492921246490777),(613,824246703410585742),(614,8929264583050610270409),(615,13872496536164535566369),(621,963873130366378017),(622,8670987645814603169873),(623,1040455770481934478),(624,194621209395299),(626,15705358563),(627,16242229475),(628,16242262243),(644,11437373169657520111647),(657,931039717331005828323848421448),(658,2434149150677748454006948261855266),(659,13282196226605859799080),(661,15638003880),(663,123617129618052973334986786),(666,111229846414716297439748144),(667,7895918079573114609679),(669,87421510336545),(670,68460008708793605350057978002707709984),(671,100617260548153),(680,269902968788159846498022473772),(684,130307833036972),(694,124825834094778407486939215),(697,1040456873416392902),(708,1675403390463148084),(710,837753099548024890),(711,134706416484532),(712,111225640025567413313937456),(723,1837531327244222522),(734,1751936541212688390),(735,1860017436120989718),(736,1769950939722170374),(737,14315123789751604543522),(738,2312442300355490579888528234397714),(739,1823994135250616326),(740,1035945575932575886),(741,1842008533760098310),(742,15089887040847405711394),(743,1508763056686546982),(744,3023169),(745,3514655),(746,3547439),(747,36573843362457421347078166),(749,3252489),(750,3350793),(752,3350797),(754,3481873),(755,3514641),(756,3547409),(757,3318037),(758,3350805),(761,3449113),(762,3514649),(763,3547417),(765,3416349),(766,119857237327965),(770,36574175493948582075686982),(771,106691061284777037918363670),(772,14499591230488700059682),(773,14647165183078376472610),(774,14794739135668052885538),(775,14499591248083033849922),(776,1783488131715776570),(777,96218677297307),(778,3186983),(781,3350823),(782,3186987),(785,529894860737825831510734454835),(786,750248187656341085507639566350),(788,3481903),(790,34155991687194967395319822),(791,3186995),(793,1382641371768307718),(794,8338892194448493166649),(795,2892087),(796,3449143),(799,3547447),(801,3383611),(802,11695686131284848214050),(803,16443400371),(809,3547457),(810,4169432583401338306577),(811,102816284008621),(812,3187015),(813,827043686533867342118183862342),(814,3252579),(815,14942313105852063088706),(816,15052993570294320398402),(817,3252585),(819,3318087),(821,3187019),(823,118211593429015),(825,8966176092744169619654),(827,3481935),(828,3514703),(831,3187027),(833,3394597274163891191830),(834,1094495120403939471),(836,3514711),(840,194621410746467),(841,4316799350066922192914),(845,133053592027315),(846,1639370194860736555),(848,133056746512539),(849,122408203798455938494070850),(850,8929066404873313271962),(851,319902979937432050298364515808422404825136),(853,133606502392039),(854,2941263),(855,15839617250),(859,11806208973589243494429),(860,1053968764226060393),(861,3547423),(862,111526358554691710335696904),(864,3394561215127013769238),(865,1950094376806252576),(868,1040450275608510671),(869,1445717610041311280),(872,3383667),(877,34156139261156903793066016),(879,931027628072755621791659393072),(880,101167351906343),(884,1094500068475076762),(885,86441553801710807428620317),(886,133606435152087),(887,133605831123122),(888,24181431311140196295327758),(889,113812742340767),(893,113261912137782),(910,1094504467595583695),(943,1040455772025569327),(958,119859251167286),(972,12215115830),(978,544986136809275417),(979,120409073860751),(980,129758144315567),(981,64683139546934621331914784),(1075,1094495120471548102),(1076,130305752522922),(1077,95665095319569),(1078,95667176218673),(1079,1094495670428688586),(1080,1504264403250921542),(1081,196819561537603),(1082,103366643826715),(1083,196819561537571),(1084,125359158403281),(1085,8523422700980246069390),(1086,113813011112078),(1087,128655075008566),(1088,111227595520068409375907920),(1089,1058459725644046478),(1090,11142049619144025038865),(1091,3383655),(1092,2941249),(1093,1445712111812001830),(1094,1058459725644292241),(1095,3383583),(1096,2629919),(1097,1445673074652561430),(1098,126454038577241),(1099,8486186887577791701081),(1100,1445681871819456550),(1101,114363102478507),(1102,10201464921),(1103,1950094376537817120),(1104,2941215),(1105,1292568830941724704),(1106,3449209),(1107,119861129666646),(1108,1445722008624889912),(1109,3088753),(1110,1103515514000031955),(1111,3383599),(1112,2892063),(1113,1094503917638443206),(1114,118211393167510),(1115,1026940026482163865),(1116,3088671),(1117,1616854393935183942),(1118,4464580490782398939168),(1119,36574175471417936736157721),(1120,4464634531778367258656),(1121,1585315452715278367),(1122,8412692695292820635790),(1123,13872496542763753201752),(1124,1589788262728384526),(1125,1026937277300465809),(1126,1089973926376063130),(1127,87421510402081),(1128,36573843430029008950460454),(1129,1441255788969918496),(1130,126453501706321),(1131,86871082934302),(1132,14631256184),(1133,842274847426207917),(1134,2028448957264014187371642338213922),(1135,14631256176),(1136,126458468450406),(1137,3481959),(1138,1058466873409683663),(1139,12617998514),(1140,269902968788123804504984715298),(1141,1058448728514674830),(1143,11142297321521979711530),(1144,819690870134980633),(1145,14631256171),(1146,34156139261147557071765518),(1147,1094478076094898346),(1148,2482463),(1149,1445681871819456526),(1150,702623118883528763),(1151,114363101986887),(1152,1058448728716075162),(1153,101167352135703),(1154,120960977551503),(1155,123615100291544634567647238),(1156,120960977592518),(1157,1040440377856114857),(1158,124523824041323385426673696),(1159,8043712770668483002454),(1160,968374535870169230),(1161,11437526296992653131814),(1162,13577348635934796931113),(1163,120410080534685),(1164,3023207),(1165,103916332564659),(1166,129758144102575),(1167,1364608281359892494),(1168,1288059732078305294),(1169,102266998014131),(1170,127008761110703),(1171,19647258394216945615552526),(1172,103914385440826),(1173,102816283861146),(1174,133604757094517),(1176,1094503917571096746),(1177,3514721),(1178,2892097),(1179,3394561233270834855965),(1180,24181431311148993462222862),(1181,157786093256736),(1182,86322065391674),(1183,10884029409635961733186),(1184,1040449725382910154),(1185,120410416455834),(1186,981872139538481230),(1187,1445681871819423758),(1188,3383607),(1189,36574286084320138514333728),(1190,2629943),(1191,19647073926779507122053142),(1192,2810167),(1193,1292563883072208918),(1194,3449175),(1195,2810143),(1196,26599578080272879938953242),(1197,3383639),(1198,3088727),(1199,2547999),(1200,126456253759655),(1201,1292563332980850710),(1202,26599578134329822517215302),(1203,117659958689849),(1204,1040432131183337622),(1205,125359158419656),(1206,117659958714422),(1207,2892119),(1208,116560246309013),(1209,113810192195738),(1210,113812004143263),(1211,963869287847886934),(1212,14315123807345938333762),(1213,120960977592474),(1214,96218006151322),(1215,120409141239978),(1216,133606032556210),(1217,16309330098),(1218,1589797059895279630),(1219,3394597262067920928800),(1220,87420771614784),(1221,96217939001494),(1222,102816082550934),(1223,1062978718233223343),(1224,932341340804694166),(1225,1094504467595583658),(1226,19647258394225192422604814),(1227,3383631),(1228,2892111),(1229,968388282987126926),(1230,2941271),(1231,2744607),(1232,26599578080260235488075790),(1233,15705260218),(1234,103366643761309),(1235,129205167079578),(1236,1044962120432017583),(1237,1040432130981970062),(1238,8486340029205837258813),(1239,8929061886975671803965),(1240,102816082608270),(1241,13208413754460270542886),(1242,19647110820264355939139598),(1243,16309330130),(1244,102816149790879),(1245,113812004274351),(1246,14508844000472858901004302),(1247,3481969),(1248,23879015370781403396653070),(1249,117269494144196338226946082),(1250,14295900304),(1251,1040456873416532166),(1252,11806208971939372072977),(1253,792727553399988360),(1254,968361341596418201),(1255,8486484158686758821927),(1256,8412701704141611303112),(1257,103366643761203),(1258,103366642786347),(1259,1544801199621603384),(1260,113808983597127),(1261,102816753819802),(1262,247613398103517356855681761286),(1263,247607957051759260403119570950),(1265,13872496542212319518776),(1266,6862832853051513225232),(1267,1693419988129865753),(1268,1855518784631472160),(1269,128649974456375),(1270,19647258394225192691040270),(1271,83567246254135),(1273,990912328639144095),(1274,111612981035162),(1275,13872496542762075086873),(1276,87421509361679),(1277,13208332681418425950255),(1278,1400676665629884454),(1279,15772434587),(1280,1058466322848465038),(1281,15772434575),(1282,11843354666614263267366),(1283,299601136617913825975664427040),(1284,11806461178466844147744),(1285,1657386792259018769),(1286,13872496541113814548536),(1287,1508768004556062768),(1288,1058448728581857422),(1289,299615645646426766220542205984),(1290,711635265403674654),(1291,1026941125658230984),(1292,134706416525492),(1293,1445686270402904086),(1294,19647258430258388293386262),(1295,103915594293390),(1296,96218677321870),(1297,8412710713539755106449),(1298,1058466323049865370),(1299,1693481561116835896),(1300,96720965453179301778620448),(1301,95667175825457),(1302,79169199677487),(1303,3023191),(1304,35188197744665),(1305,972895730905194646),(1306,1094495120404332698),(1307,3449191),(1308,1040449725315760270),(1309,1026942225639637192),(1310,8412710711340798976150),(1311,99517681959056),(1312,12416557208),(1313,13872496542762007986201),(1314,3023159),(1315,129204361674911),(1316,8486326530506415726742),(1317,1035928531555958934),(1318,1094477526137757862),(1319,87971601793169),(1320,8539496118570289373311757392994342),(1321,1094477526070509718),(1322,1094477526070542490),(1323,119311374598343),(1324,1585329197147226129),(1325,3023201),(1326,1094495120471548054),(1327,129207314784410),(1328,122407096840658888262115334),(1329,1058466322915647686),(1330,1585317652208025625),(1331,118211594494102),(1332,6715263390866586460175),(1333,7600878243190485016591),(1334,846779546229530781),(1335,118211660873787),(1336,26599578134303431016529942),(1337,454634856505781752285016908601761049657410),(1338,3394597243924032733206),(1339,3357703773920434716701),(1340,120410617782426),(1341,1094498968359362743),(1342,127007620407462),(1343,14765744338),(1344,16926990841650492131688462),(1345,122105197422654854925770786),(1346,986391685037965471),(1347,4169378540207890579470),(1348,188572150399008),(1349,3247018814125625311254),(1350,70125667458940372104904840),(1351,157785824821280),(1352,10551803340134145040406),(1353,1040449725517127830),(1354,986403780672577695),(1355,13960339611),(1356,851283146058317978),(1357,129207784661197),(1358,129207784562893),(1359,716156463458951310),(1360,36573843362462369485094944),(1361,986391685037965469),(1362,1914091971287842864),(1363,986402131606118542),(1364,1099011914909311159),(1365,62476170255734852596722090179832643650),(1366,102816485294234),(1367,3246987288378746650656),(1368,102815746965565),(1369,1504311682318065678),(1370,1292563883072307222),(1371,3246987262537337356310),(1372,1657386792527921231),(1373,202865801560096),(1374,1058466323519676623),(1375,819754099772031030),(1376,1094503914618151066),(1377,119857371111454),(1378,8486475169637500305608),(1379,1585333594590093344),(1380,126455716888743),(1381,3394597262067853819933),(1382,279794095952431733781381193750),(1383,4169450606598625550368),(1384,129205234262173),(1385,824251651682672790),(1386,8560329705972183711912),(1387,1067478470241165512),(1388,133605830910133),(1389,15680241428789941633041),(1390,4169450606598021529670),(1392,15772434541),(1393,113813011087519),(1394,10551929453568162258970),(1395,299615645461891771489036132384),(1396,1657386792527716400),(1397,1067482319605629128),(1398,120409073991837),(1399,1661876646850478150),(1400,279807093713012223592475803727),(1401,289712427268365160154757873716),(1402,13208413754460270772294),(1403,824256049930616982),(1404,3394597274164025098262),(1405,1044962122311065769),(1406,1089973376687325334),(1407,129758144315579),(1408,500915750973232424705161973518060919259202),(1409,4464634540574997348384),(1410,1040457423172321486),(1411,102815746990234),(1412,184174372323360),(1413,3394561240968422752270),(1414,27808245686013319186735121),(1415,12322843926036474355726),(1416,120410617757883),(1417,11437373169657520209951),(1418,130307833036971),(1419,134156727500883),(1420,819740897712545823),(1421,127000640020519),(1422,1058449279075868826),(1423,1094503917571219669),(1424,133605495554226),(1425,2271889873848535090615370251567138),(1426,990912328102273183),(1427,120960977617099),(1428,113813011087535),(1429,708168201471936029885886365727),(1430,120410079993883),(1431,34155991687204313848217632),(1432,827009236169709322316370542671),(1433,1067474620272427162),(1434,8929215044004330766538),(1435,1589819052812550214),(1437,127558852821031),(1439,125359158263965),(1440,2744641),(1441,1441218405574606873),(1442,47525417885100442990887960881211252750),(1443,1094504467595583690),(1444,932341891634348177),(1445,133605831139541),(1446,133605830860978),(1447,133605830877365),(1448,14462706746241732370438),(1449,8296332496021207130562548075782162),(1450,846853145309220565352855535686),(1451,1035927981598785678),(1452,8929070911221921120426),(1453,1544783056068943903),(1454,1044962122311000233),(1455,193528878268448),(1456,4169360520861242884110),(1457,391857152744218649),(1458,8523422704279586791623),(1459,1094495120404332701),(1460,8966104026902921928857),(1461,129207382007962),(1462,129207382007995),(1463,129207448977578),(1464,1058466322512830634),(1465,129207314636970),(1466,15772377275),(1467,155187536811551627434387122315335140130850),(1468,534854176828931903333271257224),(1469,65288783422205408773849233),(1470,129207382007967),(1471,127008761258150),(1472,36574175471422335722389542),(1473,121508585685146),(1474,10551785325185745502233),(1475,130306826453197),(1476,8412701700842472407194),(1477,1094478076094898330),(1478,986391685037899935),(1479,1040428282691272873),(1480,10551947455322220896270),(1481,13097638680886774136866),(1482,555401974442485474633341563492020441858080),(1483,1044962122311327951),(1484,8523422699330979070151),(1485,69823878784447326914666650),(1486,963866533296611361),(1487,120406858768467),(1488,1589832798117167152),(1489,846849518089030855946956030024),(1490,129207784571087),(1491,1026941125658214554),(1492,247614002861602096447494873094),(1493,990912328505090250),(1494,1103503417291391130),(1495,1661885444017373222),(1496,995415378108162204),(1497,123616834470152191827386402),(1498,10551929453568162258958),(1499,15772377298),(1500,571996609764109550677930729494),(1501,8966144560948835467414),(1502,8412701704141745488026),(1503,134704872964250),(1504,1094495120068591770),(1505,56524034363538295227605134),(1506,103366643802266),(1507,8412701699742960402574),(1508,1094498968359354550),(1509,96218408771726),(1510,1035946125889749142),(1511,1094498968963571890),(1512,2028404386888390116774549011972102),(1513,1089973926376104090),(1514,1040432681274695830),(1515,981851246267523162),(1516,1040455772025569454),(1517,981834201152495663),(1518,981868287690809377),(1519,11806208973588706598929),(1520,1040450824424702118),(1521,1040455773166624934),(1522,120407261962382),(1523,8523422700980582056135),(1524,8523413693780991590574),(1525,8929260061856581927062),(1526,6862837375892594237487),(1527,11031603344631304355874),(1528,125908511481958),(1529,1044962121573064870),(1530,1445686270402904102),(1531,120409208217754),(1532,1040450275608436886),(1533,8929210537655118815386),(1534,8929210537655454359706),(1535,133055739773139),(1536,8966144560948097646746),(1537,87421510402063),(1538,126458401571015),(1539,129207784546474),(1540,963870386016690230),(1541,10201276503),(1542,13577312602188029493265),(1543,12617969311018801094687),(1544,10604380193),(1545,837756402579406875),(1546,26296202859679909463449614),(1547,1504264403250921486),(1548,927828388952268815),(1549,1089970077414260850),(1550,837768498281513018),(1551,96768768688283),(1552,103366643761311),(1553,846779546095444138),(1554,6899915550115629490349),(1555,133055739748507),(1556,810742502202261534),(1557,98967590600768),(1558,4464634533977927385120),(1559,1040455773099507878),(1560,1094503917571063974),(1561,1035945567341568064),(1562,1094503917638443174),(1563,102816753819818),(1564,101716571013289),(1565,1860043827621675046),(1566,8929066404873380405418),(1567,133053323591859),(1568,129207784399021),(1569,129207784300717),(1570,842269349196808334),(1571,833262149740863630),(1572,13825089553),(1573,102260554547225),(1574,85772108242972),(1575,119856968712281),(1576,1860030631871332366),(1577,5436465216),(1578,103366643630223),(1579,103366643679391),(1580,8929066404873380380826),(1581,7600878270131204579382),(1582,102816485359786),(1584,1058470170803527855),(1585,7969961829223346978968),(1586,102816149790865),(1588,129207382007965),(1589,13577348635934797389872),(1590,111225640025577860217970735),(1591,133055537987614),(1592,990912328639144093),(1593,1094503917571219657),(1594,14362542169),(1595,1508732266602610702),(1596,711652312129151006),(1597,963883580156223566),(1598,15772377231),(1599,11812593830),(1600,8929061902373466046630),(1601,5973401664),(1602,1058472916629209118),(1603,128104850071694),(1604,968376736504078478),(1605,31133086873890827477975062),(1606,8670996655768945770638),(1607,10847005300604660940839),(1608,85766202204185),(1609,11812593819),(1610,127008760987814),(1611,34155954829757059619356694),(1612,1058472370967756987),(1613,824246703410593945),(1614,2028374673607142817089751238328326),(1615,98967590600824),(1616,1058472370632253582),(1617,8634098664021563957402),(1618,1058449279075877039),(1619,1103500670391722134),(1620,968375087236792473),(1621,124806650757288),(1622,8412557571359201657000),(1623,111613048217770),(1624,13872496542763753201720),(1625,1099011914909573335),(1626,123615100178952994481725446),(1627,990912328102273181),(1628,129207314825403),(1629,8929246549407895470222),(1631,18777373889419200718953653516160606242),(1632,8412710711340798935190),(1633,1040432130981970075),(1635,1058470169796796582),(1636,5829819707764255350814),(1637,747804643539490373091471999016),(1638,1040432681274720431),(1639,69823878640316744065187990),(1640,8523413693231168676009),(1641,7600770183740147687454),(1642,4464580488031405129753),(1643,8375664084311025746090),(1644,102816485359770),(1645,133605361377451),(1646,1053941280395296874),(1647,927840490828922958),(1648,8486430115490425069607),(1649,981870484633411611),(1650,8929151935873978343439),(1651,15704998003),(1652,963870386016215063),(1653,8486186877128538316823),(1654,69518842685763405895426071),(1655,1035926881885814886),(1656,1035927977906790439),(1657,2028471242602905031868469318139910),(1658,58492968928515303608180634584447410198),(1659,931039112868091513011654033446),(1660,911194901644415560790718292015),(1661,11806425149670160719904),(1662,11806208974138932191257),(1663,23878056036510077672480790),(1664,19647110815760756311769105),(1665,3055923),(1666,95667175694383),(1667,1099011913835569335),(1668,12322888959833724805134),(1669,6775132009210403906441484098420808),(1670,111229071156004367213707311),(1672,824246703410585745),(1673,963870931343122465),(1674,1058466321506099357),(1676,112736502093620529255030818),(1677,4192975678860301862589501662301318392869830688),(1678,96721961617854295345397808),(1679,16443203762),(1680,133605830910135),(1681,8966135550998922051641),(1682,4340898678912289572202364105326640),(1684,792346309573728111392989872184),(1685,64685353719232801715667103),(1686,7896017208799139078230),(1687,129207784661162),(1688,747805852612901954708832616486),(1689,127005875372207)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4dc663830719e9 0x2e430b876b0c12 0xae439481ab013a 0xb4c1688017033e) (w 0x2bd42818283057a 0x221c49983270652 0x1b3432986bb12b6 0x1a9c2af86cf0d8a)) (q (w 0x89400687891046 0x2e74417851b053e 0x22a2476c925104e 0x348c5548d1d0b02) (w 0x168c2cd87d3105a 0x209c28d88ed1052 0x22a63f4882f124a 0xfc4438840d0ac5))) (q (q (w 0x209c41083a9101e 0xe543e986a70b4a 0x152c2a1854103fe 0x193c4df8649132e) (w 0x10364148b9d0652 0x9842ce86ef1059 0x7ec15183451042 0x2a7402e819f06ba)) (q (w 0x203c38385110a1e 0xfa41f883fb104e 0x157c2b085190a36 0x25244128829081a) (w 0xca432789bf0c92 0x34b44dd440d973a 0xfc41fd880f0e0e 0x7cc31182a28d4f)))) (q (q (q (w 0x209c288819f0366 0x1a9c2b185190a36 0x166c3e9882d15b2 0x25244df840d0b46) (w 0x2e7419486490c9e 0x22a43dd882f12ce 0x209a0f9c7e9104a 0x21c429a856309fe)) (q (w 0x8a4407819f07e2 0x15040f383950752 0x10364cb88af0a86 0x9bc29a81b512ed) (w 0x16a4686857b104e 0x20b4206854b0aaa 0x20bc2d2859f1042 0x2aa44568a7a8c47))) (q (q (w 0x1034410859d105a 0x10363d086230fa6 0x2084116804103f5 0x14d4407859d033e) (w 0x209c1f483f1105a 0x16a468685611552 0x188c3e9840d0a96 0x814193864f137e)) (q (w 0x22bc41787a1053e 0x152c26e8560881b 0x137632789bf0d5e 0x1fa420689670646) (w 0x4dc3b5440d83e6 0x1ca404e80b90a6b 0x26415e82d30572 0x8a4367819f0ca6))))) (q (q (q (q (w 0x20bc17382e50c46 0xa7c10288af111e 0xd12213c7a1084e 0x106c413862396fe) (w 0x244c2bc819f034e 0x154c2d48821105a 0x1abc2d2859f05c6 0x20bc3d088250fa6)) (q (w 0x16a426e8d1c8b53 0x103421387bb12ce 0x10360f987e91292 0x14f2213c5a51041) (w 0x1376417829f040a 0x74c0eb805b00e9 0xfc42888ad5101e 0x1584413851907d2))) (q (q (w 0x20bc3d08d0d0abe 0x57c383876b15c2 0x259c04c814d02e2 0x103432486c509ba) (w 0x20a40f987a10fd2 0x67c04e8a52881b 0x79c3b58229026e 0xbec17c8d2b01d2)) (q (w 0x29ec139841b0b5a 0x1f4c41688211552 0x223c2d1859b0b42 0x185466544dd915e) (w 0x81426e453d8b86 0xd1226ec7a1053e 0x15e43838aa70836 0x21c42c083fb101e)))) (q (q (q (w 0x14641a385950ac6 0x1042888b7f0a2e 0x14cc114822b033e 0x166c41688250a62) (w 0x1ba228bc5a11042 0x143c407835d152e 0x158428c83e907e2 0x1e8441285171a4a)) (q (w 0x20b42d08821105e 0x26fc32688a50b36 0x168c3e98d1d0c9e 0x146c0d385028a2f) (w 0x259c28b85a9904e 0x265c44384dd0f76 0x1e843f4800d115e 0x1376206882f03e6))) (q (q (w 0x2642d186350fa5 0x1f4a28bc649040a 0xb1c68e86358b46 0x103426e86490a2e) (w 0x1fa40f987a1105e 0x103603188ea83e7 0xfa41f88a63101d 0xb441838c9c89bb)) (q (w 0x194c1948327059e 0x5c26e85630d9e 0x146c57a8503068e 0x208441684e3104e) (w 0x1e2441185a50b3e 0x145e3d08b9d001a 0x15540ef8cad05f1 0xd1c4c789a90b62)))))) (q (q (q (q (q (w 0xfc460b83d9072a 0x103411b8041101e 0x7fc41281b71356 0x67c66b8a4c881b) (w 0x146c47b8503062e 0x7fc206882709ce 0xa7c41785170fa6 0x20a44438997001a)) (q (w 0x174383440d8f42 0x145e1f483fb07ca 0x203c383805d03f5 0x1a9e1f483f107f6) (w 0x138c2b1851b104d 0x167c410882d0d4e 0xea468548a98b4a 0x25e44c78659072a))) (q (q (w 0x12dc25a851f0a96 0x1d2c2b1856109aa 0x13f44108d150d4e 0x1ff441684e70b3a) (w 0x20bc45487d31046 0x22b61f88ba89153 0x5c218847d07ee 0x140c2ca85990ac6)) (q (w 0x138c413851b15ea 0x22944df89331152 0xca4326864f0ca2 0x10344178967173a) (w 0x1fa400688230f42 0x20a4443899703e6 0x1c1c02b81fa881b 0xfa41f883fb101e)))) (q (q (q (w 0x16a627185a89153 0x186c35f869d1995 0x11ec1e086610cbe 0x135c26a85210a3e) (w 0x26fc49985630ac2 0x25fa34ec64f0ca2 0xc9c18186bf8406 0x1f4c41088a90d3a)) (q (w 0x139c2cf859d09fa 0x20a441187fd105a 0x1a7614f8205105e 0xae41aa80b90a6d) (w 0xaf4334847d0456 0xca413184d705ca 0x1b343298933064e 0x13743d585630d9e))) (q (q (w 0x1e2441185a51042 0xd1c14f8205105e 0x67418b88e684c7 0x2b9c63a82d905b6) (w 0x1f4c1398a4d057a 0x140c00b819f04c6 0x138c413851b15ea 0x209414f82050d3a)) (q (w 0x20a444388af001a 0x12ac5b64205905e 0x208441484d504c7 0x194449988a909b6) (w 0x16743e988211a3a 0x16a4414882d0b3e 0x20bc10287bb12ce 0x7cc3f4800d081a))))) (q (q (q (q (w 0x25da102c829110e 0x103616c82db11b6 0x103452081fd19ad 0x139427481b7149a) (w 0x24fc665440d83e6 0x14cc290851f08f6 0x15842b184d70a9a 0x193c32889bf1266)) (q (w 0x14de18188e689bb 0x208c3fe84dd064e 0x136c41784e509fa 0x168c3e98273053e) (w 0xf9226ec52d09d2 0x143411685a98082 0x42c29a469d833e 0x15c43e453581d2))) (q (q (w 0x14d44a18c010756 0x1c1c34e8a53013a 0xfa41f883fb101e 0x209420687a109ba) (w 0x139427488af111e 0x168441081f30a5a 0x8142d187d309b6 0x18c4d8440d8fd2)) (q (w 0x1374286890889bb 0x25e432c8359101e 0x14c428f847b0956 0x158c26b84d50a9a) (w 0x13f441187fd0ac2 0x168c3e9852d09ca 0x137229ac5a11042 0xfc440785170a1a)))) (q (q (q (w 0x20bc29684e50a6a 0x1ba228bc5a30fa6 0xd64407835d021a 0x25e40cf86590a2a) (w 0x146428f847b0452 0x135c2a685310a66 0x208c3fe85610ac6 0x139427e84e9104a)) (q (w 0x168c3e9882f0a5a 0x145c3d085a11042 0xeac02b8bc68a2f 0xfec4078707021a) (w 0x26fc499851707e2 0x259c194864f0ca2 0x1f4c41084db081a 0x1fa441285a30b42))) (q (q (w 0x7cc1028997115e 0xc9c18388e8840b 0x259c16782d11a26 0x158c2af83f70dbe) (w 0x20b427188270a36 0x1fa43c488230b3e 0x1b74362864903e6 0x1036414882f040a)) (q (w 0xfec40783530e0d 0x136c48683e907e2 0x1fa4417840d0fa6 0x18d4206c829040a) (w 0x14d613988e68a2f 0x347419389670606 0x19243f4851709b6 0x103429684e9040a))))))) (q (q (q (q (q (q (w 0x1640a341f383e6 0x2bd46478502840b 0x2d24407440d8a36 0x2bd4281834b033e) (w 0x6b21a5c51b001a 0x154226dc5c30c2a 0x80411d45178782 0x20a431aca030aa3)) (q (w 0x9043f4824d0f42 0x11ec28b469d83e6 0x166430d8b948dbf 0x22944df8933081a) (w 0x19343278651110e 0x103230dc51b0c92 0x1b742e188870c2a 0x186c1928d1b060a))) (q (q (w 0x146c12b824d04a6 0x1b145ca84d68c37 0x103435888871266 0xb3c5d985c30c2a) (w 0x95c12682530c36 0x157436f84d4881b 0x26fc499834b0b32 0x193c3288887114a)) (q (w 0x208c3fe86490c9a 0x167c416461b8a36 0x109a3d5c4e30dbf 0x90430d84278d4e) (w 0x20bc12c870704a6 0x7cc12687a1173a 0x1a743d588270fd2 0xfc41aa46a79052)))) (q (q (q (w 0x140c1a584d7002e 0x24cc3348b9515ea 0x1b945d98887137e 0x346c18286dd0dc6) (w 0x208c3fe86a7064a 0x1c1c120800d0f12 0x9343d08b9d04b2 0x20bc28d87e903e6)) (q (w 0x1a743d588270b3e 0x109c20640179052 0x209c2cf8017058e 0x208c3fe869d0f56) (w 0x20bc414800d0f12 0x7cc12687a1173a 0x186c694400d8fd2 0x6c41f8882712ce))) (q (q (w 0x1744bb880f0366 0x8ec18183170626 0x1f4c0ff8c23046e 0x9044178b9d001a) (w 0x1c1c12687a104a6 0x20a43f481f304b2 0x31943e9400d8b46 0x9343d08241001a)) (q (w 0x1fa40f982590e0e 0x5e031823a801b 0xe5460b41f38402 0x10361d78c988697) (w 0x1512006c00d1055 0x1bbc20f4427873e 0x1a54203461b8afe 0x2bc2de469d911e))))) (q (q (q (q (w 0x1c1e1fb8cbe8d4f 0x1e2644782eb026d 0x20a230ac6150b85 0xfc445f47a18b46) (w 0x141c1b785268f57 0x3cc2de45278a06 0x1a9e05486a681e7 0x171a3ddc6d50b11)) (q (w 0x7a411448238092 0x138c2c5862283d3 0x2096674876a8c47 0x30ba454c8f90455) (w 0xb45e348db89c6 0x1202476c5491406 0x1512240c60f0d1a 0x2bea346c217043e))) (q (q (w 0x138c5a7492f83c6 0x188e2a98622927f 0x16542cc84310b11 0xa4414b82b292cf) (w 0x26a60d88c8092ff 0x27860cf809d0571 0x1d024f8c02b0d19 0x18cc1354a41858e)) (q (w 0x28261258a088c67 0xbf434f83030d85 0x232426b46c389ae 0x26960fe89a49193) (w 0x3e600385f901f1 0x17e609d88f9045d 0x23e6195832f08b5 0x89c553c23d0069)))) (q (q (q (w 0x2b7e1208041033e 0x18ce0c280850c65 0xb0c570c2550651 0x2cc55a8ae495f7) (w 0xc3e322830e956b 0x2882322c48d14e1 0x10c4934b3980c6 0x2d2600d80e2967b)) (q (w 0xd2423883ef1515 0x2cf61258b3c972b 0x312438283f10e21 0x29d60778a74973b) (w 0xa925d4c04914c1 0x29c50e4c018c6e 0x29ac3b04c49858a 0x27bc478871e94d7))) (q (q (w 0x27bc518872291e3 0x28c63c580f893df 0x113467480a70e31 0x319e027813a98bf) (w 0x2172213c553084d 0x1a52647c59d0b42 0xc340c74c3b9876 0x26419382d1059e)) (q (w 0xa043194c99849a 0x29d62588a74993b 0x207265ec9b71099 0x206265fc8190b36) (w 0x27b2662c8110b42 0x1bf2665c24b008e 0x92c67ac715058e 0x180a685c327064a)))))) (q (q (q (q (q (w 0x9345744d0d954a 0x343e1d7854495d3 0x344e3f380470e01 0x217a68ac59b1089) (w 0x2ae268bc8650b36 0x306252dc40714b6 0xf342034d1b849a 0x12ac09843cd87e2)) (q (w 0x1d5c07788389a3b 0x349649a80989a47 0x197c5414d27880e 0x34a633d8b0e9507) (w 0x1982695c54b1a19 0x201a696c4b7096a 0x173269ac7ff0b42 0x34de19286610616))) (q (q (w 0x342269cc5cb1a59 0x1a4a63bc1a718ee 0x71416b4d3b8112 0xca4116830b061a) (w 0xb5e3158651064e 0x230a640c1b51901 0x13bc2c94d3d87d2 0x176c2ef459389e6)) (q (w 0x177e15e82b88bb7 0x34fe1168329033e 0x350641080b30f79 0x19126a1c94d0a11) (w 0xc342e146458926 0x57c6a183289a8b 0x181c32284d29a87 0x20dc2cd883a8c0f)))) (q (q (q (w 0x229c4164645991e 0xfe01f812e914f 0x351e0ce8cad19b1 0xfa6a4c0f70f65) (w 0xc6c096403f863a 0x75c15c412d812a 0x35360af86069a97 0xc3a5bdc2db16f5)) (q (w 0x17bc05b4d4f8516 0x17be4998b5e816f 0x1c26a8c27f0c65 0x67c6174d538076) (w 0x355e20387c69aab 0xf5a6acc59b0ef1 0x5c437b4d5b8a72 0x27544894d5d82d2))) (q (q (w 0x265c4ad808293ab 0xb1c23985989abf 0x216c2d088389ac3 0xc541888c289ac7) (w 0x2906520875a9acb 0x359e3dc82c7103d 0x35a655f82c7193d 0xc6e18e831b1839)) (q (w 0x237218ec0fb0281 0x23763c888471012 0x256c6af842b08a5 0x146c5bb85630d8a) (w 0x2dde1a7847307e2 0x3926b5c1d70375 0x75c0724d4b9a96 0x115c1a684589adb))))) (q (q (q (q (w 0x35be0a98744869b 0x1f326b8c4b10e89 0x85c0ce4d738b3e 0x1da468487729aeb) (w 0x30742d18cdc9aef 0x1f842d1885c9af3 0x166c4144d7b99ce 0x168c40c4d7d905a)) (q (w 0x32c442f4d7f8fa2 0x1f8a6c0c85310b6 0x360e3ed87df1962 0x3616258893b1721) (w 0x361e3f185a310bd 0x36263ba85a30ec5 0x362e0a9815d0ded 0x363642f85a11079))) (q (q (w 0x214c6c7c5a11069 0x265c6ad822a9b23 0x356e34f86950baa 0x265c09c8d770ed5) (w 0x364e34f86950d76 0x1f12664ccc90eed 0x216a6cac7b30b46 0x32a26cbc7df03da)) (q (w 0x1be25bcc0bd16f2 0x1d8a1f6cd8b07da 0x1f7a6c5c7d1009e 0x167c3bc4bed97da) (w 0x366e0a98a909b33 0x23d2561cac30ec5 0x1dea47ac1e70a96 0x1ddc3b5877316ee)))) (q (q (q (w 0x2dde3b4875d0ece 0x367639a816f0fe9 0x367e2ce85a50fc1 0x36860af81590e45) (w 0x367c3ea859f1075 0x57c0b787189b3f 0x1cac2d287209b47 0x20ac6a688389b4b)) (q (w 0x1cac2ce87369a9b 0x29423a86069b4f 0x2d7e34a8b5e8c0f 0x21526d4c8490339) (w 0x11fc40f4dab869e 0x35643ba4dad8e4e 0x146c11385049ab3 0x1dcc6bb8b77069e))) (q (q (w 0x265c44387790046 0x1a546c485a30b3e 0x1da43bb83f109ae 0x8e3b5877b0ec6) (w 0x2d12282c8330339 0x12e25a2c6bb0bd2 0x2e7426b4b778b42 0x36be28d87f09aef)) (q (w 0x2272625cc4b0e41 0x134c26a8dad07e2 0x5740b687189b63 0x1be40ac86f49b67) (w 0x11c3844db39b66 0x93c1164db59022 0x36de41c87091b6a 0x36e642d85a30fbd)))))))) (q (q (q (q (q (q (q (w 0x2686027834f1341 0x36ee3ed85a310a5 0x12ac09b88b11b61 0x22c625484a301d2) (w 0x11a26dec3c70065 0x271c2334dbf8a1a 0x2a4c1b08bf10aee 0x13c5b04dc189fa)) (q (w 0x13341d5894096c3 0x2e5c4e385730712 0xe2627e836117e2 0x2322266c1931901) (w 0x13dc287457387e2 0x1a541f98c508a1f 0x2fc61b084669193 0x1f4a628c2030a91))) (q (q (w 0x29d441a47a18f42 0x16944084c818ea6 0x29bc3ef4dc38fa2 0x23161b088c49b8b) (w 0x371e41d8a750eb1 0x286650c8ca70b1d 0xfc426b856d0d29 0x329e07787d48adb)) (q (w 0x1952505c51b1415 0x167441c4dc9849e 0x14426e6c8611b97 0x8aa6e7c1b503be) (w 0x1d440ce491f923e 0x1c8423a87d29ba3 0x37560298be49ba7 0x107408489b71775)))) (q (q (q (w 0x33966728712936f 0x34126ebc0610295 0x13dc1c14d05844a 0x317e14f8c5e8707) (w 0xa1218dc3190635 0x9b414e428582ea 0x14962778524853b 0x188a28bc4f10a2d)) (q (w 0x1ffc518462389f6 0x2cf60ad8b3c9463 0x2d12680c15b1a01 0x164c555415582aa) (w 0x2d1627185789557 0x361253ac15314e9 0xac5fd4d8582a6 0x100e19e84029bb3))) (q (q (w 0x376e38484b10ded 0x195210dc21b0339 0x1bfc12786558a36 0x37763ef87db0fc6) (w 0x2802669ccd30ee5 0x167c37f4ddf868e 0x378e472881c9bc3 0x1cdc6f2c59f0e41)) (q (w 0x1ccc2d187209bcf 0x1bfc2d287089bd3 0x365c127870e9bd7 0x74c0ce41ed83da) (w 0x37be1fa8d089bdb 0x1cca47cc8f90ff9 0x32526f8c82908f2 0x11cc3e94df3836e))))) (q (q (q (q (w 0x22f645e87e28fa7 0x37d623f83fb0de9 0xe224d4c1931351 0x7665cb8be303b2) (w 0xe264bb8473193d 0x306a5cbcd990ec5 0x280260ecc1d0b3e 0x195437c4d998082)) (q (w 0x167c3ef46558ef6 0x20aa6fcc8611bef 0x1f8a6fdc86308e6 0x37fe4328dfd8b3e) (w 0x37fc23986df0fa5 0x380664b87d08dbf 0x38042d18c971031 0x38063e987e2992f))) (q (q (w 0x374c6c385a31be1 0x380e0ae8a589ba7 0x22c2702c34715e9 0x28d2458c41d075e) (w 0x152c48e4e07875e 0x8ec60f8684923b 0x1542a84e0999b6 0x38361698ae69c17)) (q (w 0x36866d08da30ec9 0x8ba0b6c16d0e01 0x166268dc2291a36 0x194c45280991b5e) (w 0x383e26b869f0d2e 0x53402f8107028d 0x5bc3904e119b42 0x29245294e138f9a)))) (q (q (q (w 0x17c0a44a4984e6 0x326a70ac14d0172 0x57c3ab877701fa 0x16454f4e1782d2) (w 0x386602b8ca0953f 0x386e30d85b7094d 0xc0427280311552 0x351a70ecac105f6)) (q (w 0xa8270fc2fd062e 0x7f418042a18962 0x388e18c89a49c43 0x6740d88c471499) (w 0xc041898317004e 0x389613981fd11ee 0xebc713c59b0fe5 0x1fdc15087eb17f6))) (q (q (w 0x9cc70e4e298fd2 0xa143a28e291c3b 0x38ae04e8107017e 0xf82716c2031c4d) (w 0x129c230896b0802 0x1fca200c3ab0952 0x1f9c2cd838d04c6 0x1002131c765006a)) (q (w 0x1fbc131840180ae 0x16743f54263813a 0x372438082631c5f 0x1faa131c0350a36) (w 0xc043f98cdb0b42 0x98c3fb82731582 0x1d1453a87ea84c7 0x98c718c101021a)))))) (q (q (q (q (q (w 0x274391847f0186 0x37243808e2b0eca 0x1c8c23f87f10a36 0x2ccc2a24263806a) (w 0x1fcc7168b6d075e 0x1fdc2ce859b0fd6 0x38ba599c2631492 0x1fdc5998e2b821a)) (q (w 0x315a131c2631492 0x36843a28b338632 0x1c8c131814d02c6 0x1fa4598898884c7) (w 0x1b142358473132e 0x1c041fd8a0b1b92 0x2e464d814b02ee 0x38ce3f8851b020e))) (q (q (w 0xc6471acad11c4d 0x38743fb8e290e8a 0x38c604e80bd1c62 0x1f9c02b8ca11c4d) (w 0x372438087e90ada 0x38de3fb87f10a36 0x129c45b812701c5 0x1fca093c3ab1286)) (q (w 0x166c1ca854b0a8a 0x49c3f38b61159e 0xbf470f82db0036 0x38dc2ce87eb1c5a) (w 0x37243808e310fde 0x29243fb87f10a36 0xd471987651c62 0x38c452487f71c56)))) (q (q (q (w 0x38b601a8e330eca 0x13541e181170971 0x24cc09c806b0b3a 0x1b3c36686bb0bd2) (w 0x1c0402183fb1416 0x1fb43f2803510da 0x38be71787f69c63 0x351a5a4c2db1691)) (q (w 0x2de26a3ce1f03ee 0xb6c00d8b7b02f2 0x38c471784171a8e 0x119452487f71c56) (w 0x11ec23e87e9017a 0x1d94716846b08e6 0x1fc43f780351c66 0x9cc71a87f696f7))) (q (q (w 0x54c3a2831905f6 0x387e0a68c9b0eca 0x1d940a981010e89 0x98c5bd8e1f020e) (w 0x372416986f484c7 0x383a5bdc51b15ce 0x2dec39888d505a6 0x1c9c5fe872a9c3f)) (q (w 0x1ca439b856d0542 0x146c57382d30e2e 0x2fec1d588168adb 0xa84707883507e2) (w 0x215c413875305a6 0xa1470e856d0e62 0xa8604e80bf1c3e 0xa840a580531c3d))))) (q (q (q (q (w 0x3402150c263006a 0x1cc4386877305a6 0x223c09d456d96f6 0xfc4027890d0e53) (w 0x24ac38b4e2b849a 0x1cac6d38a7504e6 0x1c6471587270802 0x27457382d30e5e)) (q (w 0xec0458d1c9257 0x320406984d30632 0x194420085f31266 0x38ac04c88170c9a) (w 0x2104398877305a6 0x274061856d1256 0x24ae2a585ba8117 0x1cca68ec59b0e65))) (q (q (w 0x261c2cd84ab16da 0x80c68e4e2d849a 0x369c716830305fa 0x347657382d30e6e) (w 0x205c2cd8ba510a5 0xb4c70783e907e2 0x139c68e873110ae 0xd4150808b1492)) (q (w 0x29d4395408b84c6 0x1dca150c7190e2e 0xa841698ae71902 0x20d42ce88568543) (w 0x369c1698ae71903 0x434150809d1492 0x22c01a81070202 0x1684399408b84c6)))) (q (q (q (w 0x11fc6278da71582 0x243402187288543 0x11fc1268df50dea 0x1cbc20082a08e53) (w 0x1c643948e2b1b5a 0x27423f8c75017e 0x223c18189e88543 0xb409b8da711ee)) (q (w 0x1c6415080e9021a 0x11fc126809d017e 0x2c1c0bf42a198ea 0x52c0a280530052) (w 0xd6c4a1834493d3 0xf644cb890c960f 0x37d61f8804f1a3b 0x369c20b8b071b5a))) (q (q (w 0x1cbc12689e90e32 0x119c1a3846508fe 0x369a4f4c46b18ea 0xa8452489e9021a) (w 0x98c01a808b08fe 0x368459987168117 0x22c0a6816902de 0x2e74361408b84c6)) (q (w 0x27b2150c0610052 0xc0417d81e70606 0x52c0bb82a08d87 0xd412680b91936) (w 0xbf410186448543 0x2042583ce1d13d3 0x167432280411942 0x371c5838303124e))))))) (q (q (q (q (q (q (w 0x38746378e2b049a 0x27404582a1017a 0x1912583c03504c6 0x3874583831915a2) (w 0x2aba583c08b017a 0x32fc1f88e2d869e 0xe541d783ab1afa 0x38745838e3197f6)) (q (w 0x2c1a719c08b017a 0x1dcc715881717fa 0x27405e8e1d1c66 0x98c04582a1006a) (w 0x193c4df8cf88543 0x27a418183270c8a 0x139c01a8c81049a 0x129c2f7862a960f))) (q (q (w 0x17be0f380310452 0x129c5bc83a5116d 0x261c5e684ab082e 0xbf45768303024e) (w 0x6ec6b581950bde 0xaf471882b9033e 0x2c1c01a824d15ce 0x98c04582a11492)) (q (w 0x17be37085ee97fb 0x166c2558b6d10a5 0x17bc17e8303130e 0x210442b8d4705b6) (w 0xa845248b0717fa 0x22c01a8263049a 0x16745d288108543 0x371c55b83e90c8a)))) (q (q (q (w 0x17be2738c6f1c56 0x4dc26b83f10ed1 0x1924328888f1266 0xc0c27283271942) (w 0x17bc13988f70c36 0x17be126809d017a 0xbc08685490c89 0x17bc524802d09ce)) (q (w 0x4040868027005a 0x22c1318035020e 0x197a150c2a101d2 0x231c64c84d3086a) (w 0xfe445286490d2a 0x2adc300888f07ee 0x2f400645ef826e 0x20742ce88108dc3))) (q (q (w 0xfa41f88ba5160f 0x193c28d89bf0ac6 0xc0c1938c810c8a 0x1b8452484e713d2) (w 0x22c01a8263049a 0x203a4f4c2a108e6 0x1dac5fd8e2b0756 0x27405e80b91c3a)) (q (w 0x1e9e3d3814a97fb 0x213264cc5df0131 0x7c5bc4cf99a2a 0x33e46a3896b05b6) (w 0x2c4425384170986 0x7e018820317f6 0x34565fd83af1af9 0xb6c6a58b4902f9))))) (q (q (q (q (w 0x13e46878cf89693 0x105c4b88b491a8e 0xc045768d1508ca 0x2ff452487a7003e) (w 0x22c131803513d2 0x7e150847308d6 0x152c0dd85df1425 0x191c22085bb1692)) (q (w 0x11941798423184e 0x292464088a71496 0x41c080810d0dc2 0x11ac239801f006a) (w 0x7e04582630542 0xbec10182731ab1 0x326c39d831905fa 0x57c0b4814d0116))) (q (q (w 0x1cea045c263003e 0x22c0ddc1070202 0x98c00f816902be 0x22e2cd885a803f) (w 0x20e4131cbfb075e 0xa8670e88610b3a 0x1d5c18c8ad11ac5 0xc3a2efc83914ea)) (q (w 0x2d0c269828d0236 0x192434a859701a6 0x223c12188a50be6 0x13c09d89b50c02) (w 0x1c442ef84011036 0xa8405f87771a02 0x1e441708035013a 0x21246a381c1108e)))) (q (q (q (w 0x80c04542a185a6 0x12ac5b6885a8bbf 0xbf418187a50b36 0x29244308dcb0bbe) (w 0x1fd444e87350542 0x98c6a642a1803e 0x37ec70e877710c2 0x1fd404e80bd0172)) (q (w 0x98e13188608dc3 0x2de445b8a5f0115 0x2bb40938bcd082e 0x35ac43085df05fa) (w 0xb6c52482630572 0x29246e688491a8e 0x49e00f82a10dc2 0x37ea131c899064d))) (q (q (w 0x27453a889d017a 0x1d5c41c8dcd1492 0x41c080810d0eee 0x3672093c01f024e) (w 0x1fd4093814d1c2e 0x30cc545401f803e 0x1fcc65087e707e2 0x372438080530b46)) (q (w 0xd43f887cd0a36 0x49e05f800d013a 0xa8657382d31b49 0x1f6c41a8a770ea5) (w 0x215a2efc24d0542 0x12ac5b546e18b3e 0x1c8438b8acb1bd2 0x1e9e1268ae705a6)))))) (q (q (q (q (q (w 0x2b2c2558b6b1b75 0x177c3d387db0ea6 0x49c1268e1f050a 0x7c01a80bf18ea) (w 0x1f9c60c8572824f 0x1c042d287eb0802 0x1d9428d847f1b92 0x1fbc3f887cd0e46)) (q (w 0x16946274573813a 0xa8647082a11896 0x1c642008e2b0e4d 0x15b457382d30e5e) (w 0x10046d645df813a 0x1cbc38c87291c56 0x205a394c09d08fe 0x21043b984011c56))) (q (q (w 0xa84394856d0bbe 0xd409380c30ae6 0x1d12093c09d003e 0x102c2618a7101da) (w 0x1fcc1d784a9094e 0x1d942d287eb0b46 0x268a150c4730f9a 0x38ac6e18deb1c32)) (q (w 0x238428d8dc91586 0x38646c4440188e6 0x1bda011c6550046 0x129c25584c31596) (w 0x15b637f87050756 0x129c20584ab15f1 0x11cc64b45738952 0x15cc1d783ab1b76)))) (q (q (q (w 0x3423982a10802 0x27409380b9017a 0x1faa093c01f006a 0x10063e682a18b4a) (w 0x177e5bd847f1b49 0x1cc426b82d31a49 0x32622efc5df112a 0xd444086cf0ca6)) (q (w 0x1d4c25889368cab 0x5cc32a87db106a 0x22bc116819f0bbe 0x10401a8401121a) (w 0x26b419345df90da 0x194c4df88810fe2 0x12ac26a869f0d32 0x2e742ef8917094e))) (q (q (w 0x14c030802b10da 0x158a2efc1450296 0xd4c6e146559576 0x268c32a83e907e2) (w 0x146c1268dc91bd6 0xfec1a98dea8e53 0x2baa3d3c9a307d2 0x2bd426c854109f2)) (q (w 0xd6c3d3890d110e 0x21064d18347075a 0x10644208df51b85 0x119c1a38d9f1586) (w 0x11ac239800d08ca 0x238444cc24d0e52 0x49c2ef80350802 0x3b46c948a7803e))))) (q (q (q (q (w 0x1f9c269874507e2 0x386425584c31832 0x1fdc1d78bbb094e 0x1c042d1859f0fe6) (w 0x25c63b287ef1b92 0x2eec4f4c59f0fed 0x146c4b88473001a 0x25c63f787f10f9a)) (q (w 0x28d42698b370019 0x35ec20584ab068e 0xd4c25484a707c2 0x1d22509c3ab00ae) (w 0x129c25584c31596 0x1f442d18819075e 0xfa41f8856d1426 0x146c1268dc90caa))) (q (q (w 0x119420e8bea8adb 0x11ac239800d1427 0x261a2b6c0350ada 0x292625584c3135a) (w 0xe541d58b61102d 0x29d61268a49094e 0x34232841d0dc1 0x1dcc53a846b08e6)) (q (w 0x229c4b8856d0fb6 0x7c01a81270bbe 0x326c52786f4824f 0x57c0b78ac30adb) (w 0x177e0a6840102e2 0x293c370c16d0e45 0x1fca453c14d1936 0x129c1d789718b46)))) (q (q (q (w 0x1d940a987450986 0x229e2ef87cd114e 0x130c25383af1b11 0x57c0b7856d0e76) (w 0x177c453816902e2 0x49e00f8127029a 0xfa41f883530fcd 0x190404f82d48adb)) (q (w 0x63c30481391046 0xa1c12482450d76 0x383c32a8ab70d3e 0x1c042b684d71606) (w 0x1e0c3f687e51b92 0x1c8a124c7f10a36 0x11cc23f800d16d2 0x4243b2824908d6))) (q (q (w 0x167c3f587f30fee 0xd414f85a50b46 0x32124c7cd01d2 0xa1e235847308ca) (w 0x1d1405c81630e45 0x9c0a680fb0292 0x1d1408182a082c7 0x1f340b1876502a6)) (q (w 0x35bc3b242498492 0x2e740238d1c8543 0x21040bb8dc31bd6 0x119c0a48419068e) (w 0x369405e889908ca 0x11ac239847f001a 0x9346cf88e10e52 0x1c642f7871685ab))))))))) (q (q (q (q (q (q (q (q (w 0xb4c396871b0e4a 0x2d7c251456d95ce 0x29c409b840b111e 0x15b405e800d0046) (w 0x8e245824d013a 0x1c142d181fb0e1d 0x35ac039456d9bba 0x15dc15b45df9592)) (q (w 0x207425585490946 0x168c2cf8acb1032 0x177c1f187d10e92 0xfa41f880230ada) (w 0x2b9c6e48655057a 0xbc12680e90a36 0x40c084802d0042 0x7c124802705aa))) (q (q (w 0x205a011c127006a 0x223c6508139009e 0x128c42b8649083a 0x26b4524859f064e) (w 0x8c3ed8dbb0ee6 0x424017824d01d2 0x92401382d50206 0x8e0938035003e)) (q (w 0x22c420e80cb142d 0x1cbc38c8de71bd2 0x284c15bc09d017a 0x11ac239847f001a) (w 0x9c16a81090046 0x49c1248035005e 0x2e438b4023803e 0x40c39d42d581f6)))) (q (q (q (w 0x9c16a81488adb 0xb542b68ac285ab 0x5a40af816f05ab 0x49c1248023029a) (w 0xd3c40d4023803e 0x256c51684531c32 0x134c3ab86951596 0x37ec20584ab0986)) (q (w 0x28d425484a7001a 0x20e442d8861075e 0xd42d285a30b3e 0x215400f87df0fea) (w 0x328440d41278046 0x128c09c8a6f009e 0x261c32484ab111e 0x216c2d28839064e))) (q (q (w 0x371450b42498b46 0x21240fd8ca106fe 0x168c42d85a51072 0x15b63ef859f10c2) (w 0x134c1f584b51505 0x20243c882491186 0x223c34a8309108e 0x2f32124c04f0272)) (q (w 0x37ec15b85df9b8a 0x2b1c167824908d6 0x192434a83251686 0x206c0278139111e) (w 0x1ddc3ab83090ada 0x169441c81090206 0x49c074802f004e 0x8c3ef87f5006a))))) (q (q (q (q (w 0xa143bb401f803e 0x5c40af87570e22 0x8c3fa801f02d2 0x388c7148744803f) (w 0xebc2b940239c3a 0x168c3f587f3024f 0x1fa401187cd0b4a 0x17c0a5809d1222)) (q (w 0x9260fe8bc28047 0x328416987ab1b85 0xade4d188e11b4a 0xebc1d58c971b75) (w 0x92400682b70ae6 0x27405c8c750046 0x7c02f814b1222 0x6c46638e268047))) (q (q (w 0x9cc2738c2b0fee 0x351a124c1fd0602 0x331c2a181b109f2 0x90463f42b783fa) (w 0x7f417e8303064e 0x129c015823e8bdf 0x24cc20384ab0c83 0x2ce465f85ef0ca2)) (q (w 0x33e43228d470362 0x9cc2738249056e 0xbf41808313062e 0x34644b3424983fa) (w 0x165419283290516 0x2bf415c8565057a 0x26cc57a819f09da 0x2dba276c51b10ee)))) (q (q (q (w 0x17be1d784a70402 0x16942d187eb0fe6 0x1e9c6e1471b8f9a 0x90448e472987e2) (w 0x26fc396c5630aba 0x146c39484d70d32 0x325a397c9a311c2 0x1e9e2b983af0756)) (q (w 0x31aa420c5ef1b11 0x6ac12985030d22 0xb3c2e186170d52 0x16f42e085cb05a2) (w 0x21dc2c988c70b32 0x221c4df88a510e6 0x146c34a86990d2e 0xebc1d58d7e8357))) (q (q (w 0x134c1f884ab094e 0x2ac0d5469189ae 0x1e9e34887a70162 0x21ce6f386ed1bd1) (w 0x35ec4268a5f116d 0x11a4281841d0ace 0xae41a3819f08ce 0x3443980bd09da)) (q (w 0x166415e82d30f4e 0x89414f851b118e 0x1a54443869f0ca6 0x1a463488697114a) (w 0x210434885ef1b75 0x13b2348c71b0e5e 0x1b1c3298887114a 0xd1c39686cf0d8a)))))) (q (q (q (q (q (w 0x369428d80bd08ce 0x13b64d188e10e52 0x35ec394c2011a5d 0x2f4143841d09ce) (w 0x11fc00684ed10e6 0x1c6c348846b08e6 0x8e00f80230492 0xfa41f88a97102d)) (q (w 0xa1e20c857c8493 0x389432284e70a91 0x1a46016802f021a 0x102c2398af10fcd) (w 0x1bb45db87e90b92 0x1fcc3fb85450a96 0x16942d1859f0fd6 0xbc3f786910f9a))) (q (q (w 0x1cb628d802d004e 0x20cc2a48aa9191d 0x43434884f509f6 0x32348c02d005e) (w 0x11ac239847f09da 0x96c6bb44ed8e5e 0x2c40558d790356 0x36246bd8c97169e)) (q (w 0x6ae112829f09ca 0x152c26c8baf0abd 0x6c40d585450a92 0x8fc2e48241033e) (w 0x6ae28d800d183e 0xfa44d988871219 0xbc1f38a97068e 0xac45e6472f804e)))) (q (q (q (w 0x13946bd841d179e 0x152437684e68f4f 0x9040cf872f0f4e 0x9c0178c1f047e) (w 0x1a4439684ed005a 0x6aa397c023003e 0x424397800d08e6 0x9c017872d09da)) (q (w 0x7c0118691005a 0x26b412086da8357 0x15140818c1f0a96 0x1fc46dd88e10492) (w 0xbc01686910356 0x1fda011c01f0046 0x1f420d5c7f30b36 0x35c43f542498b3e))) (q (q (w 0x5a40af873a89db 0x385471182a18542 0x57c3b4472d9c22 0x130c252472f8fce) (w 0x1fc40af87728f4f 0x21de08082a090e7 0x1c5a44cce111c2a 0x58c07d816902de)) (q (w 0x58e0a6897d1c2a 0x1c6c0af88411585 0x57c200471b8e5a 0x226408182d50e5b) (w 0x32438d810f029a 0x8c0b18da10542 0x1a3412f4163803e 0x1c6e2d2883885ab))))) (q (q (q (q (w 0x22a420c01d00e1 0x9cc2738861056e 0x216a045c1fd0602 0x16942d188390bde) (w 0x58c00f808b0fbe 0xc9c1a7888a8117 0x206c0cf84d90612 0x15243ab882b0482)) (q (w 0x1bb460f856d047e 0xbc013802d0206 0x21842d2883910aa 0x1f7c2d1885b0b3e) (w 0x1fd400f808b0d22 0x38543bb408b82c6 0x1fd40458d9d02be 0x351a00fc01f02c6))) (q (q (w 0x4c2045c2350362 0x17c48841318526 0x1f8c70e886482c7 0x217a11ac5a50b3a) (w 0x21945fd859b075e 0xade11a883d1c3a 0x1c5443683fb126d 0x1fe46508e1900c6)) (q (w 0x1c5470587b08adb 0x24dc1208259049a 0x1d6c2b6881f07e2 0xebc25384ab0986) (w 0x20f415b87e31b0e 0x7c43187f9046a 0x1f8c5608864846b 0x20f46c685a50b3a)))) (q (q (q (w 0x166c206885e856f 0x15b61d58a3510ca 0xbf413982031a2d 0x166c43245ef85f6) (w 0x2db4252885f083a 0x1540fe808a8d23 0x96412687150f62 0x1a7c32983270482)) (q (w 0xc0c34884ab080e 0x21442b6881f0bde 0x381c6ff408b856e 0x8d415b808b1b0e) (w 0x22e00f87f910c6 0x307a11ac5b10a89 0x8d417c42b78482 0x9cc6c6802f005a))) (q (q (w 0x22c41e859d10ca 0x15b6045810d003e 0x13c684867905ad 0x222419342d7849a) (w 0x13640cf82410a0e 0x1ec42a4823f0476 0xfc41a78b6305ae 0xa7c4178ca1103e)) (q (w 0xb5e42c884f0f2a 0x7ec04e80bd1161 0x128c19d837f1982 0xc2416b841d142e) (w 0x424081877b0eb6 0x21440178027005a 0x169441e87f910c6 0x15b43f18d871bfe))))))) (q (q (q (q (q (q (w 0x1dea045c01f0116 0x57c3ad8715050a 0x1fe4045816902e2 0x5cc64d401f803e) (w 0xcf421d83648117 0xc444d42d78846 0x1ce00d80728847 0x2b8216bc2d71799)) (q (w 0xc45fd443b85a2 0xebc5fd456d971a 0x1a4661987e68bdf 0x1ec6399859b0e6d) (w 0x222642b859b10a5 0x222e01780270b91 0x1bd60b8816f0de9 0x1c02396c72d1585))) (q (q (w 0x22666ae874502ce 0x226e3b8815f0fdd 0x15b45c680291221 0x229e08589108adb) (w 0xa1a458c1091bad 0x4345fd42878b16 0x25f6084897a923b 0x26b61d2810d094d)) (q (w 0x251a509c3ab1755 0x271a524c099049a 0x184108450f8a1e 0x133649784cc938f) (w 0x209252fc3ab1239 0x69c489482598be 0x52a537c7c710aa 0x29bc3d64a75818a)))) (q (q (q (w 0x29be5f388668f5b 0xc8a53bc1fd16ad 0x280c0a345d18ba2 0x13d427c85409507) (w 0x39414c809a9577 0x27bc3da4ae181be 0x56c0a886f695d7 0x1db42d0877495e3)) (q (w 0x2cde05f836495f3 0x1faa5a1c15f0fe5 0x5c43824b4982be 0x5c43f54b5f8fce) (w 0x5c43874b638e12 0x2d265a4876c96d3 0x1d325b5cb430ee9 0x1d925b7c76d02a2))) (q (q (w 0x53e3a28723029e 0x1faa5bcc1570e2d 0x5bc3994b7b97ba 0xc7437f4bab8fe6) (w 0x1f3470981710176 0x2ebe1658bb8863b 0x2f0e67e80a31125 0x11c464c8c909a9)) (q (w 0x5445bc4bdd87e6 0x20441f8883896f3 0x1da40ad870497d7 0x13dc56a4bfb8fce) (w 0x1d325fec4f5032a 0x268a613c7eb02d2 0x254c09b4c3385c2 0x32062d786aa98bf))))) (q (q (q (q (w 0x138c1e78b4b0991 0xcec5d843cf8d56 0x24cc20388389763 0xc2416383250ca2) (w 0x20f43f5874d0f7a 0x12ac59b85a51022 0x2cde61983cf1762 0xfc4360809d06c9)) (q (w 0x20443b68ce31072 0xf3c5d88b370b4a 0x1f9a1b2cc330956 0xa146f54b3798a6) (w 0x20e428d83cd04b2 0x10042d28dc3107a 0xb842558c8111c2 0x1dda1b2c3651866))) (q (q (w 0x170a647c76907e2 0x3cc1928c97859e 0x119c04e86c105ce 0x136457a834706a2) (w 0x94c2ae854b0d5e 0x194c44389bf04ae 0x1a7c34a8699079a 0x20e41f884070a36)) (q (w 0x20f43f588350eda 0x1ffc418878b1022 0xd9464084ab0b4a 0x169461340f39866) (w 0x934191435181e6 0x2d8c1428b4886cb 0x3ce07983510b4a 0x21121a8c6f50dc1)))) (q (q (q (w 0x5a43ab46e18b42 0x23f647e87f496c7 0x1ef405e8bd50045 0x194c19282bd058e) (w 0x134c126869f006a 0x20e40b483091596 0x169441e87eb0e9a 0x11ac2558bb10912)) (q (w 0x268a244c0f30886 0xb4c45f883518e6 0x22dc1f88b7b0e56 0x20f43f58839167e) (w 0x131c2d288331022 0x3ce07982e10912 0x1cea244c8f10651 0x53c5bc871902c2))) (q (q (w 0x1c340d386fc829f 0x2c361f98b0c9597 0x1f340af831d0ec5 0x2cfe07e89cc863b) (w 0x308a586c15d1619 0x2de619282410606 0x2b12528c2c714a1 0x1f1a221c43d0886)) (q (w 0x34da562c855034e 0x95c23d847d0ca6 0xf3445e869f04a6 0xecc3ef851b080e) (w 0x1f5c3e887810956 0x1d0c0b487e30f9e 0xece07983cf0fb6 0xf3c1d984430991)))))) (q (q (q (q (q (w 0x1f3416389a31762 0xece07987e30f66 0xc9445ecd4f1b05 0x94c12b8653114a) (w 0x101c1e6869f0d2e 0x1f6c18e87df0a36 0x1f443c084ab1902 0x1f3416389a30fae)) (q (w 0x43c07987e30f66 0x1b8441940f38766 0xece4a98c66863b 0x1932370c5a10fe5) (w 0x349c42d49538be6 0x26e2619c2c70b42 0x26e632983290482 0x168442d84070d3e))) (q (q (w 0xb1c2558c33006a 0x16840b487549867 0x26e43d14c339866 0x5a426a8d270d3e) (w 0x30cc3a6883907e2 0x26e62558d8d058e 0x26e4619c6e10fd5 0x170a4dcc0f3198a)) (q (w 0xc9412982570616 0x1a7c32986a70652 0x3bc1f884070d82 0x210c3aa877510b6) (w 0x363416385a10f1e 0x1b8669a82a10dc2 0xc0c64cc1fd1845 0x331e19483250482)))) (q (q (q (w 0x101c3d1869f0ca6 0x1fac41c82c71a4e 0x331437082a1107a 0x1b8607984ab1372) (w 0x1b843d1c87f0f79 0x1d540b487f28dc3 0x264528864c90ff 0x205c28d87b919c2)) (q (w 0xfd4023862c9373 0x33f63fa87011a0a 0x343e39d81650df1 0x207c6b389b91035) (w 0x2de65bc83289373 0x2bfa68ac51b0799 0x2ec422184c9078e 0x3cc37085af079e))) (q (q (w 0xb1c6938d62879f 0x26e44d2879e8887 0x214c45f87328dc3 0x20d445f872a8f3f) (w 0x358c1f8879f0b42 0x110a3cfc9ef1b1a 0x13c4c249b98956 0x33c43bd824d080e)) (q (w 0x57c57c49ef90c6 0x2ec60af877a95ff 0x331268bc15f0ec1 0x269401a8d8d0886) (w 0x16bc35583190956 0xf3c07986ab0f46 0x26e44f744438b5e 0x1e7c59f89a5006a))))) (q (q (q (q (w 0xf3c18c84430dc2 0x2b443d184ab01e6 0x110e1e780f30632 0x53462b8ad115fd) (w 0xf3c07983190886 0x1aae26c8c3a8887 0x1fac2d08ad10fe5 0xf3c07983190886)) (q (w 0x1ccc2d0872a81e7 0x9cc2d988e6879f 0x7a221c0f31346 0x3ce22180f31902) (w 0x343a221c89119f5 0x8ec01a46e195e2 0x33a441287608f3f 0x26e64ab845a904b))) (q (q (w 0x209c3b98c150f85 0x2bc6022813a93df 0x158c2b082130a49 0x2a7e54f803495ff) (w 0x249a61dc03b0255 0x512640c04504b2 0x135a674c149004e 0x34cc01a4d0f926a)) (q (w 0x34761938cfb0482 0xf92692c8910271 0xf042b04d2f80ae 0xfdc34a86c509aa) (w 0x34de02783d89a6b 0x305a6a5c3fb00d9 0x3b409c4d4d933e 0x26a60ed89a89a9f)))) (q (q (q (w 0x2a3a454c8a90275 0x8a26b7cc6707e2 0x1ec4ee4d71838a 0x254c0694437886e) (w 0x7145e849538132 0x8b4115807f0026 0x1aec2ea813b0272 0x4c2e54bd18506)) (q (w 0x319c09c822d00fe 0x35de027888f115e 0x14f2292c1cf0a49 0x2f441934d719ae2) (w 0x4da5e8c6530652 0x360e04f80d300f6 0x34fe32985d51a7d 0x245a6c9c5191ac1))) (q (q (w 0xa143894d9d875e 0x5a40b887790eb2 0x21e40734dc582be 0x37143fb412b8256) (w 0x269e08389a69b8b 0x4ea687c3f11a1d 0x37263458dc78d76 0x24cc26b83e9152d)) (q (w 0x1cdc16980990ca2 0x37140a5814902ee 0xfdc5794dcb80b6 0x134c28f8435051a) (w 0x24cc2cc859709ae 0x254c3268651114a 0x367a146c2d30132 0x5dc0a38dd5020e)))))))) (q (q (q (q (q (q (w 0x372c04e828d0e6e 0x16c6e2880b1096 0x5dc6884dcb8f5e 0xb1c16987c90e6e) (w 0x135c34f86530132 0x37146e5881d07e2 0x33a26e5c7af10ca 0x1cdc674c0bb02ee)) (q (w 0x372c239847f105a 0x129c41d4dcb90ca 0x79c48f80e90932 0x3714298885d0a8a) (w 0x169a6e6c54b072a 0x4e429c849905da 0x175435d8d770456 0x37342b086cf0d8a))) (q (q (w 0xf5c6e287931016 0x135c4cc83d88a73 0xc0c495499987e2 0x194c4df832715d2) (w 0x93426b869f0d32 0x340c135492b87e2 0x9344304d038b12 0x180431c85089aef)) (q (w 0xe1c1c08a629b9b 0x221612788849bbb 0x213460d8cad18b9 0x379e4ad845698bb) (w 0x1fe26fac6dd0816 0x381e2b18dff8a36 0x351a707c5b31789 0x27c411f4e11804e)))) (q (q (q (w 0x7f41588cad046e 0x38565ea801e93e3 0x67270bc1b7003d 0x135a70cca21188a) (w 0x314e4ad869518a6 0x2a2a70cc1fd1c31 0x232270ec34707d2 0x26e409e48c987e6)) (q (w 0x389e4a884589c3f 0x1ed2714c22d0069 0x2baa715c723014e 0xc462c4aeb91e2) (w 0x38c60838d4698b3 0x253a719c4ab09a9 0x2f0a71ac0a302ae 0x9345974bc382ae))) (q (q (w 0x38e66b387e69c6f 0x2e8a71dc2590ac1 0xc4c0ce4e3d8cd2 0x71401b88e89c7f) (w 0x1ac2b08283061a 0x1b1404c8327045a 0x265c32985d50bd2 0x4e201bc1650cf6)) (q (w 0x156c26b41c59146 0x192434a85990652 0x228e300888f114a 0x390610681c3061d) (w 0x29d204dc4490135 0x14cc4424e438052 0x23ea723c5611c8b 0x23ee1268099009e))))) (q (q (q (q (w 0x104559cab30a29 0x6cc5c7823f03be 0x392e0de82369c93 0xf8c1f2839d1731) (w 0xfec26a439d9196 0x393613f85c49733 0x135a727c1ff16f1 0x7345914e5187e2)) (q (w 0x4ec0578cb49647 0x17746964e538272 0x10f424f841e8bbb 0x57437987609cab) (w 0x2c643b04e57829a 0x1bf4465805b097a 0x29f225ec7c11cae 0x1a7c2ea822d033e))) (q (q (w 0x12f43e3824f09aa 0x1bf45c484a70956 0x18c02b80270f2e 0x1041ef83e90f82) (w 0x2ed46c444bd87ce 0x2fb23cbc62b0ba6 0x7b6116822f03da 0x1e5c0a680e51b65)) (q (w 0x6e40ea830103da 0x31c1c58a7d033e 0x2e246518035001a 0x2f6443c8931146a) (w 0x18402b8027097a 0x1041ef8bfd0052 0x2bd43f8438b87ce 0x1f2c50687c2897b)))) (q (q (q (w 0x10b42b485888f2f 0x9da58cc6d908a6 0x2d4c3384b89883a 0x114c19b840f0cb6) (w 0x168c4cb895b1abe 0xd3c26b86950b4a 0x83414489de881f 0x360c06981cb0012)) (q (w 0x72e09d80d50652 0xc941288255192d 0x30e47084251864e 0x7f470a8849047e) (w 0x72c19242899c2e 0x311c01383008397 0xa241568bed83fa 0x15412f4c479b52))) (q (q (w 0x30da64bcc7f047e 0xc92623cc4703fa 0x195c6234d5f9126 0x311e1598289055a) (w 0x9c4248a1f1c7d 0x311e1808c470362 0x1fd43bb815b124d 0x154120805f0e22)) (q (w 0xac411f82370082 0xa2404e8303188e 0x184e1588612988f 0xa2462382f905fa) (w 0x2dbc3f5428983fa 0x1f8c16387cc988f 0x1fe40a8875a9c23 0x20e407b87de9c7f)))))) (q (q (q (q (q (w 0x219416380989caf 0x1a9272cc7c90fee 0x8a2352c9a70406 0xe1c2044e5b849a) (w 0x367c0fd8d7a870f 0x116c214841483f7 0xb94477440988b2 0x397632985d5064e)) (q (w 0x274059887b1059 0x8042a44e5f909a 0xb9c4f64e61875a 0x34941934e63923e) (w 0x398c17282ed1ccb 0x343409c4e67809e 0x399a686c04307f6 0xea44764e69849a))) (q (q (w 0x4e4172844291db 0x34b2735c24d1cc6 0x115a736c3d906da 0x130c65b4e6f9512) (w 0x1914738c031196f 0x40418c8ad105fa 0x31a62618c6895a3 0x2b465688d9f1af6)) (q (w 0x1412739c3a910f9 0x135273acc1b0b3a 0x79c49c4b0f961e 0x101c5e8869e9273) (w 0x305a73bc04f049a 0x1aec4cb81390932 0x2184203869f0d2a 0x39e6583804f0b3a)))) (q (q (q (w 0x13c5e8867b0a71 0x3714425880b0f26 0x8ec0e988ea8a73 0x16c42a14e7b83fe) (w 0xc5c0ce8b8f09ce 0x19140ff884d194a 0x2b443ac4e7d9b3e 0x1c4c1fd8d851cff)) (q (w 0x20ec60d825d10c2 0x87c35082fc9d03 0x39f474083171886 0x39f66cf864503fe) (w 0x3a412082c70389 0xbf465288650f92 0x64c0cb831318ba 0x367c32281ff1cfa))) (q (q (w 0xb1c5034e7d82be 0x1f24740c261140f 0xc4c62e82f910ca 0x90473d815f032e) (w 0x23ac0cf81ff0476 0x367c3228e7d0082 0x310c65d8c3c98bb 0x10473d8c5d033a)) (q (w 0x19140ff884d1cfa 0x38c461e4c5d9b3e 0x30f60ff884d0322 0x367c322805f1cf5) (w 0x367c61e8e749977 0xc4c6104c3d8c8a 0x31743bc8cbb187a 0x30f63228d9f03fe))))) (q (q (q (q (w 0x80c6cf4c5d9b96 0x31743894cbb8c8a 0xc0c6104c5d87f6 0x35dc34f8653064e) (w 0x367c3bc8c3d006a 0x31743bc4e319976 0x3f417e4c5d90c2 0x317426a4e7d8632)) (q (w 0x1d6425881691c62 0x367c3bc8cbb1cfa 0x15844304c5d9076 0x367c65785450a96) (w 0x26fc19383030c8a 0x135434f86990ca6 0x30f401a84b11aee 0x32be62e815f1076))) (q (q (w 0xefc219807913b9 0x4dc09181210092 0xdcc44785fb1722 0xc9c4c386490c96) (w 0x1e607784b102be 0x1e41818a9705f9 0x12c473c8caf07d2 0x212c40587931b3e)) (q (w 0x30f401a8d771076 0x80c73f8c5d02be 0x1e671786451b3e 0x1d32090cdcb0ef1) (w 0x56c0b2876d1cfa 0x59608382048247 0x167409187091692 0x367c32281ff00f2)))) (q (w 0x39ea1dfce2f029a 0x9c58e443380aa 0xe544eec98f0b62 0xfc44868997182e) (w 0x367c32283bf1c5e 0x1e42ce883d1072 0xc3d8082 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1787965338231652358),(5,1188999232510689289),(6,1753174),(11,113811266068650),(15,1884343),(17,1035928527730253856),(26,1425454),(27,3735528645998027023593271840337698645522653198),(31,8117346603139205382289),(57,62870636635067122243977356),(60,16242131058),(65,3813882065134531181969828853543102339344777250),(69,824246153520562329),(76,11806425149669892284448),(77,121508115742869),(91,118477903405421912725274630),(101,8966104026902922125513),(120,711654509138894875),(121,1094496220117393614),(124,222849156487367541195838472198),(138,1589806406348177440),(144,73146432206707341709025310),(145,65893357016942276432371729),(146,12322934004626561294410),(147,71032472269866475763007510),(149,37887237359087562859652910133361606792),(150,8117382631936224346265),(152,66497856869826268782346380),(160,716157013416132753),(167,86871888822305),(170,1072082975572320985181528924174),(177,968374536943952026),(178,842269348324434065),(182,79169132437529),(199,14905419600110310195234),(213,16242262080),(214,10847144907794660253702),(215,10847144912192706764806),(221,102814739316764),(226,19647110820264355939172366),(227,222109201236019),(229,29233222134314316329596799643072931738253860741142),(236,1089998118585032911),(244,11142099159290017587238),(246,91282533294879697443012622),(247,1342130966965354539),(249,129206509240495),(253,1089985472926007438),(258,788217906391629969),(263,212523165492200682788326650029407069528578917757329434),(264,129206576603278),(269,1067478468093370536),(282,129206173802666),(292,113262180851790),(296,7870367244415686452791706793541649),(305,19647258394225192691089440),(306,11437247068317056942099),(307,10847144907794660253719),(309,11289920815357093109778),(322,10671595665),(323,133605092925618),(324,102816619552880),(326,164715609380834051186761317707991983792150),(330,8966135553749580988598),(333,13960339654),(334,8966135536155247419546),(336,10604478497),(341,12416606375),(347,96218677207089),(358,11806208973589042167833),(362,1058456974986117264),(363,8929260079450915717270),(366,101717040857255),(391,247606446115881701997610811420),(397,103915124400186),(398,15705350362),(412,14794739153262386675778),(421,1504313883555913742),(422,56826586155609843855182518111602655238),(424,10201727009),(425,129206576603281),(426,12027664488512367419398),(427,12027736546106405347334),(428,827042477460455760500823244872),(433,73450914556265487358607560),(434,11806425149670160793647),(447,1094495120404390089),(449,1094502817254269082),(451,119311039037584),(452,963869287847886937),(453,4929197528786737898674918973161646),(454,34155548960833047976206358),(461,1486246157188956235),(462,69823878784447326914224270),(467,16926990841650492131713038),(473,195611453197918226425913270294),(476,13245271208861257801798),(479,133055538126881),(486,4169432585602442068000),(487,128657491427352),(502,86871888756769),(511,63173938059685388611739663),(512,14631256128),(513,117112015798416),(514,14027440272),(515,1585329197416046624),(516,846853145309220564801958363154),(518,129208053096635),(519,155185874911461141000776386106220859359255),(522,12470512453668838203410),(529,13960339627),(531,129206509478058),(537,1058448728514699409),(539,2028471240184721324206693776793606),(541,11806461178465904492561),(545,10588940040805330313248),(546,133605831155925),(559,4169450597799847788561),(576,2434136767347830231678982132613144),(579,14564376781),(580,11806735945873540644896),(604,247616118703174372530829410332),(606,108207346902780901425987648),(608,1026942225773822109),(610,1094492921246490777),(613,824246703410585742),(614,8929264587446643253417),(615,13872496536164535566369),(621,2069053383298060412922936460328966),(622,113812004266150),(623,1040455770481934478),(624,194621209395299),(626,15705358563),(627,16242229475),(628,16242262243),(630,119857237172288),(642,981883686357368922),(644,11437373169657520111647),(647,127008761389254),(651,32947139713123221101887532),(657,931039717331005828323848421448),(658,297137347494716231541116469282),(659,891425031574052344718489354278),(661,15638003880),(663,123617129618052973334986786),(666,133603280773303),(667,12550815805),(668,40213609284890992586139119821389160479),(669,87421510336545),(670,411078048925814595148352666896638757109794),(671,100617260548153),(680,129204428857486),(684,130307833036972),(694,73148092607368896418406554),(697,66196141802109452939427862),(708,1675403390463148084),(710,837753099548024890),(711,134706416484532),(712,111225640025567413313937456),(713,206716307021912),(723,1837531327244222522),(724,114363102445583),(734,1751936541212688390),(735,1860017436120989718),(736,1769950939722170374),(737,14315123789751604543522),(738,2312442300355490579888528234397714),(739,1823994135250616326),(740,1035945575932575886),(741,1842008533760098310),(742,15089887040847405711394),(743,1508763056686546982),(744,1661864000654606384),(745,3514655),(746,3547439),(747,36573843362457421347078166),(749,2203913),(750,9777224770160922476573),(751,8486470661088459538544),(752,3350797),(754,3481873),(755,3514641),(756,3547409),(757,3318037),(758,3350805),(759,8929282597998741119130),(761,3449113),(762,3514649),(763,3547417),(764,14206428078128464511811598),(765,3416349),(766,119857237327965),(770,36574175493948582075686982),(771,409875396994261017),(772,14499591230488700059682),(773,14647165183078376472610),(774,14794739135668052885538),(775,14499591248083033849922),(776,1783488131715776570),(777,6752314571529672417431),(778,10884029392041627942946),(781,1094498968896454834),(782,3186987),(785,9039999101135031689382),(786,750248187656341085507639566350),(788,3481903),(790,34155991687194967395319822),(791,3186995),(793,34456821090472030252523526),(794,129207784308911),(795,2892087),(796,3449143),(799,3547447),(800,8117553776969274146970),(801,3383611),(802,16242262234),(803,16443400371),(809,3547457),(810,4169432583403485921312),(811,102816284008621),(812,3187015),(813,827043686533867342118183862342),(814,3252579),(815,14942313105852063088706),(816,15052993570294320398402),(817,3252585),(819,3318087),(821,3187019),(823,118211593429015),(825,8966176092744169619654),(827,3481935),(828,3514703),(831,3187027),(833,3394597274163891191830),(834,1094495120403939471),(836,3514711),(838,129206173704365),(840,1035945575864393792),(841,4316799350066922192914),(845,133053592027315),(846,1292595221636964384),(848,133056746512539),(849,122408203798455938494070850),(850,8929282580404407361690),(851,14351864157160289329175),(853,1589895470011703334),(854,2941263),(855,15839617250),(859,11806208973589243494429),(860,1053968764226060393),(861,3547423),(862,111526358554691710335696904),(863,129207314645179),(864,3394561215127013769238),(865,463043377573595008880301309966),(868,1040450275608510671),(869,1445717610041311280),(872,3383667),(877,34156139261156903793066016),(879,133055269781593),(880,711654512695713825),(884,1094500068475076762),(885,86441553801710807428620317),(886,133606435152087),(887,133605831123122),(888,24181431311140196295327758),(889,113812742340767),(890,83572547919905),(893,113261912137782),(899,18777373889420711876228171802628988962),(909,14630649915),(910,1094504467595583695),(916,129207784661167),(918,119859250970657),(919,113260301500449),(943,1040455772025569327),(958,119859251167286),(964,15237276345301798739990),(971,113647513365766309310562358),(972,12215115830),(975,96768432914478),(976,128657223270486),(977,128657491673142),(978,544986136809275417),(979,120410617389210),(980,129758144315567),(981,36574175471417386980343833),(982,767592344306962147308412084274),(984,133056611680280),(989,1801504180029521972),(1001,963872582959571002),(1041,122406174417886809864421391),(1042,963870386419859479),(1056,62871558931738411075223692),(1075,1094495120471548102),(1076,130305752522922),(1077,95665095319569),(1078,95667176218673),(1079,1094495670428688586),(1080,1504264403250921542),(1081,126454441230369),(1082,103366643826715),(1083,102814941667361),(1084,125359158403281),(1085,8523422700980246069390),(1086,113813011112078),(1087,128653330300961),(1088,111227595520068409375907920),(1089,1058459725644046478),(1090,11142342353119804121105),(1091,3383655),(1092,133056612319334),(1093,126458200187035),(1094,1058459725644292241),(1095,3383583),(1096,2629919),(1097,1445673074652561430),(1098,126454038577241),(1099,8486186887577791701081),(1100,10470162465),(1101,15369224225),(1102,10201464921),(1103,1950094376537817120),(1104,2941215),(1105,86744892178370621763682336),(1106,3449209),(1107,8080642281021287686286),(1108,14508844018487257410486286),(1109,3088753),(1110,2292159899215500373513285772304390),(1111,3383599),(1112,120410416078998),(1113,1094503917638443206),(1114,118211393167510),(1115,1026940026482163865),(1116,3088671),(1117,1616854393935183942),(1118,511822898926746058105587992600947309428764),(1119,36574175471417936736157721),(1120,4464634531778367258656),(1121,1585315452715278367),(1122,69823878775441777262977166),(1123,13872496542763753201752),(1124,3394556734617197617166),(1125,1026937277300465809),(1126,1089973926376063130),(1127,87421510402081),(1128,36573843430029008950460454),(1129,1441255788969918496),(1130,126453501706321),(1131,86871082934302),(1132,14631256184),(1133,8966176092743230144678),(1134,33853022344527157685223464),(1135,14631256176),(1136,126458468450406),(1137,3481959),(1138,1058466873409683663),(1139,12617998514),(1140,269902968788123804504984715298),(1141,1058448728514674830),(1142,1058471271926030543),(1143,11142297321521979711530),(1144,100065759207481),(1145,14631256171),(1146,71635164107590728847581198),(1147,1094478076094898346),(1148,188030850195478),(1149,279798327561762288056119066655),(1150,85769423659067),(1151,114363101986887),(1152,1058448728716075162),(1153,101167352135703),(1154,120960977551503),(1155,123615100291544634567647238),(1156,120960977592518),(1157,1040440377856114857),(1158,124523824041323385426673696),(1159,8043712770668483002454),(1160,968374535870169230),(1161,11437526296992653131814),(1162,13577348635934796931113),(1163,120410080534685),(1164,3023207),(1165,103916332564659),(1166,1089991520709853371),(1167,14508844018487257410519054),(1168,1288059732078305294),(1169,102266998014131),(1170,127008761110703),(1171,19647258394216945615552526),(1172,103914385440826),(1173,604181234260704899616020488224),(1174,133604757094517),(1175,1040455771153162409),(1176,1094503917571096746),(1177,3514721),(1178,2892097),(1179,3394561233270834855965),(1180,51684530623402246461054990),(1181,157786093256736),(1182,86322065391674),(1183,1094503917570941109),(1184,1040449725382910154),(1185,120410416455834),(1186,981872139538481230),(1187,1445681871819423758),(1188,3383607),(1189,36574286084320138514333728),(1190,2629943),(1191,19647073926779507122053142),(1192,2810167),(1193,2292130182306663800595177550299156),(1194,3449175),(1195,2810143),(1196,26599578080272879938953242),(1197,3383639),(1198,3088727),(1199,2547999),(1200,126456253759655),(1201,1292563332980850710),(1202,26599578134329822517215302),(1203,113652751966364216383176756),(1204,1040432131183337622),(1205,125359158419656),(1206,117659958714422),(1207,2892119),(1208,15703998523),(1209,113810192195738),(1210,113812004143263),(1211,963869287847886934),(1212,14315123807345938333762),(1213,120960977592474),(1214,120960977592479),(1215,103916131229862),(1216,133606032556210),(1217,16309330098),(1218,1589797059895279630),(1219,3394597262067920928800),(1220,87420771614784),(1221,96217939001494),(1222,102816082550934),(1223,1062978718233223343),(1224,932341340804694166),(1225,1094504467595583658),(1226,19647258394225192422604814),(1227,3383631),(1228,4169360520860974448654),(1229,968388282987126926),(1230,2941271),(1231,2744607),(1232,255042247670909137507758366745),(1233,15705260218),(1234,103366643802269),(1235,129205167079583),(1236,8929061901823307538601),(1237,1040432130981970062),(1238,120960977576123),(1239,8929061886975671803965),(1240,102816082608270),(1241,13208413754460270542886),(1242,19647110820264355939139598),(1243,1094495120403980438),(1244,1292580927314640918),(1245,113812004274351),(1246,14508844000472858901004302),(1247,3481969),(1248,23879015370781403396653070),(1249,117269494144196338226946082),(1250,14295900304),(1251,129206576603295),(1252,11806208971939372072977),(1253,792727553399988360),(1254,968361341596418201),(1255,8486484158686758821927),(1256,8412701704141611303112),(1257,103366643761203),(1258,767579650770084912868771586086),(1259,1544801199621603384),(1260,113808983597127),(1261,102816753819802),(1262,1058456975657263247),(1263,247607957051759260403119570950),(1264,101167350997015),(1265,13872496542212319518776),(1266,6862832853051513225232),(1267,1693419988129865753),(1268,16240869435),(1269,128649974456375),(1270,19647258394225192691040270),(1271,4665484102188652763256395961466894),(1272,581900734135753303782763856023),(1273,990912328639144095),(1274,111612981035162),(1275,13872496542762075086873),(1276,87421509361679),(1277,13208332681418425950255),(1278,1400676665629884454),(1279,15772434587),(1280,1058466322848465038),(1281,15772434575),(1282,11843354666614263267366),(1283,36572404367797585294180384),(1284,96718529974000387191210001),(1285,13577348635934461386769),(1286,13872496541113814548536),(1287,1508768004556062768),(1288,1058448728581857422),(1289,120960977600719),(1290,711635265403674654),(1291,1026941125658230984),(1292,1103514964042612886),(1293,1445686270402904086),(1294,19647258430258388293386262),(1295,103915594293390),(1296,96218677321870),(1297,8412710713539755106449),(1298,1058466323049865370),(1299,1693481561116835896),(1300,96720965453179301778620448),(1301,95667175825457),(1302,79169199677487),(1303,3023191),(1304,65889777844154731103141894),(1305,972895730905194646),(1306,1094495120404332698),(1307,3449191),(1308,1040449725315760270),(1309,1026942225639637192),(1310,8412710711340798976150),(1311,99517681959056),(1312,819740898450939932),(1313,13872496542762007986201),(1314,3023159),(1315,129204361674911),(1316,34154552733070276633559054),(1317,1035928531555958934),(1318,1094477526137757862),(1319,87971601793169),(1320,1042418959786412277015595376678),(1321,1094477526070509718),(1322,1094477526070542490),(1323,119311374598343),(1324,1585329197147226129),(1325,4169450606598893985824),(1326,1094495120471548054),(1327,1089991520709894331),(1328,122407096840658888262115334),(1329,1058466322915647686),(1330,1585317652208025625),(1331,118211594494102),(1332,6715263390866586460175),(1333,7600878300365559554063),(1334,846779546229530781),(1335,601708682971479263127449272524),(1336,26599578134303431016529942),(1337,454634856505781752285016908601761049657410),(1338,7896026206101379940494),(1339,1035930730847658126),(1340,120410617782426),(1341,1094498968359362743),(1342,127007620407462),(1343,14765744338),(1344,16926990841650492131688462),(1345,1058470167984726170),(1346,986391685037965471),(1347,4169378540207890579470),(1348,188572150399008),(1349,3247018814125625311254),(1350,70125667458940372104904840),(1351,157785824821280),(1352,10551803340134145040406),(1353,1040449725517127830),(1354,986403780672577695),(1355,13960339611),(1356,851283146058317978),(1357,129207784661197),(1358,129207784562893),(1359,716156463458951214),(1360,36573843362462369485094944),(1361,986391685037965469),(1362,1914091971287842864),(1363,96768164479022),(1364,1099011914909311159),(1365,7626485626920758319577906935300162),(1366,102816485294234),(1367,3246987288378746650656),(1368,102815746965565),(1369,100953866267494516076961806),(1370,26296202859679909463449626),(1371,3246987262537337356310),(1372,1657386792527921231),(1373,15772459210),(1374,1058466323519676623),(1375,819754099772031030),(1376,1094503914618151066),(1377,119859250970654),(1378,1035927977369919527),(1379,1585333594590093344),(1380,126455716888743),(1381,8486322008206566809616),(1382,279794095952431733781381193750),(1383,4169450606598625550368),(1384,1982621),(1385,824251651682672790),(1386,8560329705972183711912),(1387,1067478470241165512),(1388,133605830910133),(1389,15680241428789941633041),(1390,4169450606598021529670),(1391,3288653839),(1392,65289816399338940839149704),(1393,113813011087519),(1394,10551929453568162258970),(1395,299615645461891771489036132384),(1396,13577312604387052888111),(1397,12215058489),(1398,120409073991837),(1399,1661876646850478150),(1400,10551893412126692392977),(1401,289712427268365160154757873716),(1402,13208413754460270772294),(1403,824256049930616982),(1404,128657491476510),(1405,11806208971389213605905),(1406,1089973376687325334),(1407,500915584819723041118006952914951292125218),(1408,500915750973232424705161973518060919259202),(1409,4464634540574997348384),(1410,1040457423172321486),(1411,133055538380878),(1412,184174372323360),(1413,3394561240968422752270),(1414,414374601393692689),(1415,106397794961000157212311566),(1416,120410617757883),(1417,11437373169657520209951),(1418,130307833036971),(1419,134156727500883),(1420,123323051700608133906350132),(1421,127000640020519),(1422,1058449279075868826),(1423,1094503917571219669),(1424,133605495554226),(1425,2271889873848535090615370587144226),(1426,990912328102273183),(1427,120960977617099),(1428,113813011087535),(1429,708168201471936029885886365727),(1430,120410079993883),(1431,34155991687204313848217632),(1432,827009236169709322316370542671),(1433,102815075917981),(1434,8929215044004330766538),(1435,13825089600),(1436,113811198918825),(1437,127558852821031),(1438,2398346971400487747601),(1439,968376734893449369),(1440,2744641),(1441,128649974259743),(1442,1099011915513651410),(1443,1094504467595583690),(1444,119857371365409),(1445,133605831139541),(1446,133605830860978),(1447,133605830877365),(1448,14462706746241732370438),(1449,8296332496021207130562548075782162),(1450,846853145309220565352855535686),(1451,1035927981598785678),(1452,8929070911221921120426),(1453,1544783056068943903),(1454,1044962122311000233),(1455,113259361976353),(1456,34155401386895302713409567),(1457,85769423691809),(1458,8523422704279586791623),(1459,1094495120404332701),(1460,1053921484755968033),(1461,128653464518689),(1462,129207382007995),(1463,8043492070646436339745),(1464,1058466322512830634),(1465,129207314636970),(1466,15772377275),(1467,264949394984034486422730194972),(1468,96720965439677298989531168),(1469,119856968712225),(1470,129207382007967),(1471,127008761258150),(1472,36574175471422335722389542),(1473,121508585685146),(1474,10551785325185745502233),(1475,130306826453197),(1476,8080642294215360282803),(1477,1094478076094898330),(1478,986391685037899935),(1479,1040428282691272873),(1480,10551947455322220896270),(1481,13097638680886774136866),(1482,391856603189739542),(1483,133053390503966),(1484,1585329197415661585),(1485,69823878784447326914666650),(1486,13825605713),(1487,120406858768467),(1488,1589832798117167152),(1489,846849518089030855946956030024),(1490,129207784571087),(1491,1026941125658214554),(1492,1002758937318736161087940681743),(1493,128653061865505),(1494,1103503417291391130),(1495,571996609764109550677863374870),(1496,86869472190497),(1497,123616834470152191827386402),(1498,10551929453568162258958),(1499,15772377298),(1500,571996609764109550677930729494),(1501,8966144560948835467414),(1502,8412701704141745488026),(1503,134704872964250),(1504,1094495120068591770),(1505,2398346975798534291481),(1506,103366643802266),(1507,8412701699742960402574),(1508,1094498968359354550),(1509,96218408771726),(1510,1035946125889749142),(1511,1094498968963571890),(1512,71946493676246668789299004826024402958),(1513,1089973926376104090),(1514,1040432681274695830),(1515,981851246267523162),(1516,1040455772025569454),(1517,981834201152495663),(1518,3394556734618204373009),(1519,11806208973588706598929),(1520,1040450824424702118),(1521,1040455773166624934),(1522,120407261962382),(1523,8523422700980582056135),(1524,8523413693780991590574),(1525,119860592590929),(1526,842274847090663593),(1527,11031603344631304355874),(1528,1040450275608486038),(1529,1044962121573064870),(1530,1445686270402904102),(1531,120409208217754),(1532,1040450275608436886),(1533,927828394321231905),(1534,127008962429102),(1535,133055739773139),(1536,1589801458478759958),(1537,87421510402063),(1538,126458401571015),(1539,129207784546474),(1540,963870386016690230),(1541,10201276503),(1542,13577312602188029493265),(1543,12617969311018801094687),(1544,10604380193),(1545,837756402579406875),(1546,26296202859679909463449614),(1547,1504264403250921486),(1548,927828388952268815),(1549,1089970077414260850),(1550,1089973376486047912),(1551,96768768688283),(1552,103366643761311),(1553,846779546095444138),(1554,6899915550115629490349),(1555,119857237147681),(1556,810742502202261534),(1557,98967590600768),(1558,4464634533977927385120),(1559,1040455773099507878),(1560,1094503917571063974),(1561,15705260096),(1562,1094503917638443174),(1563,102816753819818),(1564,101716571013289),(1565,8117288054694580748433),(1566,8929206012611054395440),(1567,133053323591859),(1568,129207784399021),(1569,129207784300717),(1570,842269349196808334),(1571,981871590655082529),(1572,26296534923593984359268377),(1573,102264782659642),(1574,85772108242972),(1575,119856968712281),(1576,129207784521915),(1577,1544783056001826848),(1578,103366643630223),(1579,103366643679391),(1580,8929138465216331677850),(1581,7600878270131204579382),(1583,16926990787607296603275286),(1584,1058470170803527855),(1585,7969961829223346978968),(1586,102816149790865),(1587,10551893420373096783894),(1588,15772377245),(1589,13577348635934797389872),(1590,111225640025577860217970735),(1591,133055537987614),(1592,990912328639144093),(1593,1094503917571219657),(1594,14362542169),(1595,255041945181199821217651351566),(1596,711652312129151006),(1597,963883580156223566),(1598,15772377231),(1599,11812593830),(1600,279798327561780294207553060881),(1601,5973401664),(1602,1058472916629209118),(1603,128104850071694),(1604,968376736504078478),(1605,31133086873890827477975062),(1606,8670996655768945770638),(1607,113260301525022),(1608,85766202204185),(1609,11812593819),(1610,127008760987814),(1611,788224504199708838),(1612,103366643810479),(1613,824246703410593945),(1614,35365286378646173804355590),(1615,98967590600824),(1616,1058472370632253582),(1617,8634098664021563957402),(1618,1058449279075877039),(1619,8043618117555973234715),(1620,968375087236792473),(1621,124806650757288),(1622,8412557571359201657000),(1624,13872496542763753201720),(1625,1099011914909573335),(1626,123615100178952994481725446),(1627,120410080764061),(1628,129207314825403),(1630,15369650290),(1631,133056612122702),(1632,8412710711340798935190),(1633,1040432130981970075),(1634,128657491869774),(1635,11806758476516061282336),(1636,711647909250457630),(1637,23878683284360327426474001),(1638,1040432681274720431),(1639,69823878640316744065187990),(1640,8523413693231168676009),(1641,8486430102296889712670),(1642,4464580488031405129753),(1643,8375664084311025746090),(1644,102816485359770),(1645,133605361377451),(1646,1053941280395296874),(1647,927840490828922958),(1648,8486430115490425069607),(1649,981870484633411611),(1650,8929151952371149299727),(1651,15704998003),(1652,118208171548817),(1653,8486186877128538316823),(1654,69518842685763405895426071),(1655,1035926881885814886),(1656,1035927977906790439),(1657,2028471242602905031868469318139910),(1658,819734301381173264),(1659,931039112868091513011654033446),(1660,16242262245),(1661,11806425149670160719904),(1662,5313130711024602046502),(1663,23878056036510077672480790),(1664,2398328957001978265617),(1665,35365286459710967164330002),(1666,9664077871),(1667,1099011913835569335),(1668,12322888959833724805134),(1669,96720780832567248749453344),(1670,279807091646724654967789142033),(1671,1445717608699125792),(1672,824246703410585745),(1673,927820692370874383),(1674,36574175471424535349559328),(1675,819741997962543137),(1676,112736502093620529255030818),(1677,91281500151093737711550502),(1678,96722588789153246367678496),(1679,16443203762),(1680,133605830910135),(1681,981870488190181403),(1682,1445673074652561422),(1683,34155548960842945191600160),(1684,15938405764483546472462),(1685,1292663392767180848),(1686,15052993575241854238749),(1687,114363102445713),(1688,747805852612901954708832616486),(1689,127005875372207),(1690,1855545174051389472),(1691,12322785372643577421855),(1692,247616118039010497991362625542),(1693,4316911943906366947368),(1694,1585381973705629727),(1695,1072111387911702669827462397966),(1696,8043744286519219970071),(1697,26296534905579585715617823),(1698,960671696029296936800586317853),(1699,1026923531659968666),(1700,6863008500583537827867),(1701,82211124914145817679478792),(1702,1292595220764508174),(1703,10551803340134145040398),(1704,34456821103986127669518342),(1705,7674566196924947480712),(1706,1040455773099507751),(1707,12987327533606542688288),(1708,133056611729438),(1709,106691651544554202632413198),(1710,85771571175457),(1711,19647258430245742634549270),(1712,13872496536164938293303),(1713,15705260144),(1714,6973711525362110013470),(1715,927841584031473721),(1716,6715425585332478287929),(1717,126455515504777),(1718,65288783422209257534333078),(1719,34155401386880458299793430),(1720,411078048925822023393198867443441444667426),(1721,12483190848),(1722,1026919682966642856),(1724,1053944579467083944),(1725,16242262202),(1726,133056612188246),(1727,128656686399566),(1728,13873005512194010202168),(1729,708186330525489717430808944659),(1730,409871548636438542),(1731,15704998008),(1732,128655343992862),(1733,7600896314764337471503),(1734,15705260152),(1735,126458467803238),(1736,128658297274470),(1737,13873000948669052624951),(1738,128655344189494),(1739,1053944574902657067),(1740,1058466322848464911),(1741,1288061931101593622),(1742,129207314407581),(1743,16242131130),(1744,10604445729),(1745,86871619674145),(1746,119859250921496),(1747,133055537938456),(1748,98967590600816),(1749,1035889492785487943),(1750,113259898937422),(1751,1035894442332856384),(1752,1585380328733376544),(1753,86871620321313),(1754,8043708236831480209423),(1755,91281943089141334170525734),(1756,15704998000),(1757,128658297012326),(1758,8154384211972057055372),(1759,8523418197380820164758),(1760,8966158069548157657238),(1761,119860593377358),(1762,16241279009),(1763,1950076232918024206),(1764,1544752266454679566),(1766,10588822942266880737311),(1767,1040455771018895529),(1768,810742502202245148),(1769,1053959973032362073),(1770,120407261962385),(1771,113810125045910),(1772,8929210537654111912079),(1773,981870490338172944),(1774,1058466323519627465),(1775,1058466322848006215),(1776,102264246001680),(1777,73148683047312037197529166),(1778,102264782872600),(1779,1860035030454779926),(1780,128655343943704),(1781,119859250855952),(1782,1026919682966651047),(1783,100949475365900790123339790),(1784,8634040080387332194393),(1785,1040455771018879144),(1786,1697973063901700118),(1787,12483190896),(1788,16241868912),(1789,14362214489),(1790,12483231859),(1791,62129454243904),(1792,117660227149882),(1793,1585329197147217937),(1794,13208765039629923311714),(1795,13577312601638340919344),(1796,1094495120404119727),(1797,129204428857489),(1798,299615645461891771488432029721),(1799,121508585660570),(1800,102258474164279),(1801,102264782405665),(1802,101167352111254),(1803,12282355879),(1804,8412557569709665632398),(1805,606664069832270126123268325530),(1806,7711635287520789659670),(1807,26297162157915291007500302),(1808,102816284008602),(1809,12550791325),(1810,1094500066327453871),(1811,1400667868462891030),(1812,1360182748199043086),(1813,819738700904136727),(1814,31133086873890827478319136),(1815,16242131008),(1817,193528878202912),(1818,2398324453952576544793),(1819,34155991687204313848209440),(1820,113261912113209),(1821,13577312604387119996945),(1822,1010262438977979510750339252296),(1823,85769960300575),(1824,247606446115881704746322771996),(1825,7896026212698785267864),(1826,91278068836016347458822161),(1827,7464674484083645453358037196857361),(1828,100953829121806994521063503),(1829,8486322025807343861928),(1830,2312442301262406305528384630046738),(1831,96722736381154319414001696),(1832,1585329197147611168),(1833,8296213649545309759541139105619982),(1834,121510397894811),(1835,981886980864598043),(1836,96722994613019821327376416),(1837,11142342363015744405542),(1838,1072087206259336866963938205728),(1839,599232802117798418224710410263),(1840,129207784562863),(1841,160950038534037874867708354574),(1842,19647258394216945615585294),(1843,23878683279857277890461727),(1844,34155069282443334821085215),(1845,279794096099992167325771186190),(1846,67797402357454447842278630089992413198),(1847,3247018815225808027670),(1848,120409074000029),(1849,1058466322848489614),(1850,1089990968672092328),(1851,18777373909227147820519006505472884767),(1853,1058448728514699406),(1854,102815747006621),(1855,16241279004),(1856,54103894832584708849975328)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30f661e8063160d 0x367c18983171ce9 0x1ef43098e1498bb 0xbe413082ab140e) (w 0x23ac0cf8c5d163a 0x38bc0ff8c3d1cf6 0x20f46cf8645077e 0x3172155c0790b3a)) (q (w 0x96465287090866 0x38bc41c82ab0482 0x191403c859d1b3e 0xefe0ab83a68557) (w 0xfd42a586cf0ac1 0x233c38485451a7e 0x41c10180530056 0xd4322824d128a))) (q (q (w 0x367c71780410556 0x167441c80790b3a 0x10ce61f82ad00f2 0x6bc0f7820b18d9) (w 0x8ac2e386190c42 0x1b3c050809f115e 0x292469f89b50c92 0x20f441c824d0132)) (q (w 0x1e2c3ff852d0382 0xb7c0ab829f057a 0x167417086451b4e 0x104155803500f2) (w 0xab46cf828f1c5e 0x27e2198c6f187e 0x3a45a48d250131 0x39d40fc82fd1072)))) (q (q (q (w 0x31bc04f82db18ba 0xaf41478c3f0866 0x1e42ce86451b3e 0x38bc02082ab006a) (w 0x249c4f08994813f 0xc645b78839049a 0x167401382fd0606 0x104155803500f2)) (q (w 0x31bc04f8d9f1c5e 0x27e6cf86450406 0xc9c41c8adb0c9d 0xc0c091824b0a96) (w 0xac17e87090a8a 0x367c4a2810700a6 0xd403c859d0c8a 0x80c04f8e2f0556))) (q (q (w 0xefa04fc6451b3e 0xe3c51d40a1858a 0xbf206ec0dd01c2 0x367c34d8123804e) (w 0x29c566409f813e 0x367c101809e83f3 0x16745a4409f8c8a 0x79c48f42ad80f2)) (q (w 0xe3e36182f901d2 0x31bc04f80411b3e 0xaac01a8e2f049a 0x3a436143bf855a) (w 0x33ec324888f0272 0x93415683bf0606 0x10415580351b3e 0x20e4637809f1c5e))))) (q (q (q (q (w 0x4e2156c0790b3a 0xe3c07483030886 0x2a1c7c24d0d86 0x135426b83710bba) (w 0x24cc11683d900da 0x194445789970bca 0xdc61f986490c9e 0x1914156809f134d)) (q (w 0xc64536409f9b3e 0x152c2b08838855b 0x19141eb83950a8a 0x19121dfc0790b3a) (w 0x115a219cd9f134e 0xb4c23c8a430ad2 0x1a6c4888821107a 0xbcc04f814b013a))) (q (q (w 0x1934452864912b6 0xc0c6d38b7b064e 0xaac01a843317b6 0x367c71780790b3a) (w 0x52c05c86a48887 0x191421982f30886 0x3082219cd9f013e 0xb6428244438406)) (q (w 0x10cc22145dd85b6 0xefa219cd9f0c8a 0xfc45e8867b0d9e 0x1e2c3ff8831009e) (w 0xaac01a80790b3a 0xefe717843318de 0x26f22f2c04f07b5 0x26441c469b8086)))) (q (q (q (w 0x167471782ab006a 0x25243248b4900f2 0xd40d38433054e 0x1ef471782c70556) (w 0x2722352c0790b3a 0x233e1258043128e 0x119c41c846b15cd 0x1a9404e8d411692)) (q (w 0xaac01a883d058e 0x1ef4717843318de 0x165a352c0790b3a 0x251658984730ad6) (w 0xfa41f883e5160d 0x67c72d4947813e 0x145c28c820b0a2a 0x15842b1842f08fa))) (q (q (w 0x24cc4a384d51186 0x193c32888af137e 0x2d2416380990c92 0x16743ff852d107a) (w 0x19142198c6f00f2 0xaac01a8e2f049a 0x16743de86a5106a 0xd2457f46a580f2)) (q (w 0x167435288388693 0x2d2444f46a580f2 0xd1c16389b30d66 0xd40d3824d0d4a) (w 0x38bc41c84330556 0x20f403c859d0f7a 0x227e03c859d106a 0x243c58383f11a6d)))))) (q (q (q (q (q (w 0x25244cb88a5128a 0xb1c19486490c9a 0x10cc637883d1692 0x93435283470f7a) (w 0x38bc03c859d1072 0x227c27e82ab006a 0x227e36785628d4b 0x93402783f117a2)) (q (w 0x24cc0898a649393 0x1944024807b1462 0xca44da8953026e 0x9340ab82d31146) (w 0xd4c583407b88ea 0x380c1f483f10e12 0x19145e8869f1186 0x31bc3c587ff1062))) (q (q (w 0xd47178839049a 0x11cc2198b490556 0x44e03c859d107a 0x15142aa85dd199d) (w 0x19146cf8203075a 0x1e42ce86a51066 0xaac01a804f160e 0x1a9400f843318de)) (q (w 0x84470e83e68bbb 0x19142ee809d075a 0x20f42398b49013e 0x13c58380790b3a) (w 0x31bc15580350226 0x29403d41138866 0x367c17081131b4e 0x10cc63782ab006a)))) (q (q (q (w 0x167441e88391c5e 0x243c583407b80f2 0x24cc46183f1128e 0x11fc70683290ca2) (w 0x93441e8c6f05a6 0xaac01a8e2f1072 0x1e42ce84331692 0x21ec011411380f6)) (q (w 0x12ac17885ba8423 0x2ba473b83bf0a96 0x1b3c50c8211160e 0x17741c78bd104da) (w 0x20840898da7017a 0x20f41268b4900f6 0x31bc71786a51072 0xaac01a809f0866))) (q (q (w 0x20cc41887ff0f16 0x1e66cf80790b3a 0x101c09c83951659 0x19ec34f888f182e) (w 0x13c1f88d3f121a 0xd7c011407b849a 0x12fc4b588b708ce 0x2db43e84023817a)) (q (w 0x1ec40e8cbf0b3e 0x1e40068023017a 0x86c6118d7a813f 0x287c2dd8555043e) (w 0xb6c16c8a19033a 0x1f32089c0bd1c2a 0x6ac3fb859f16da 0x2db45cb421180f2))))) (q (q (q (q (w 0xd4108809f1ab2 0x3403c80230226 0x27e0ff80348047 0x1dc42a18c1d00f6) (w 0x13e467c87ef102a 0x66c27a81950332 0x249400f411380f2 0x32fc03d80350423)) (q (w 0x2f463e84e90356 0x3562155c079001a 0x8c03c82ab18fa 0x8e00680bd0226) (w 0x44e120824d154d 0x256c31f86dd1289 0x12ac61642ab8d16 0x303c2058569094a))) (q (q (w 0x228c57280e90556 0x1b9c67b42ab88e6 0x26e45da43bf8d66 0x56c64044338166) (w 0x319c4cf85e48ad3 0x30440808c3a8bbb 0x1dca352c14d0542 0x3a4558490f809e)) (q (w 0x251e086897a928b 0x1dda4a9c1ff0a85 0x194c35d8099026e 0x28661fa83d893c3) (w 0x67250fc3750a49 0x11624edc1d513b6 0x26ac4454a31814e 0x2a5c1804a3b805a)))) (q (q (q (w 0xc5c0ce44238846 0x75440a8535052e 0xc5c1898cde94db 0xd2553c1b50a6a) (w 0x192467d8327056e 0x1da40a88137111e 0x3a408081070e92 0x2743f382730602)) (q (w 0x272c0a38bfa856f 0x98c56dc14d0052 0xd46b58ac9049a 0xadc0f382f503fa) (w 0x67c3f3881b0606 0x2a9c1398a6d056a 0x252a536c27311ce 0x29844084aa788f2))) (q (q (w 0x1da4061813719b6 0x298604e87870ff6 0x2fc407847908b1 0x6bc1a3861914c2) (w 0x13f4485888f12b6 0x139432489ed001e 0x348467d824d04c6 0x2fb41018adb006a)) (q (w 0x76c0f08727103e 0x86466f81c105b6 0xa5c15b81e705ea 0x293404e88e70606) (w 0x206c3f38a6d14a6 0x11520d7c273053e 0x16b4683840b1512 0x139451c800d1816))))))) (q (q (q (q (q (q (w 0xade29a809d1a42 0x32ac295851106cd 0x30a22ac2db017a 0x139451c82b70a76) (w 0x21f41a384551a42 0x80c014803107ce 0x108c1f482f50432 0x14d44bf8a4d04e6)) (q (w 0x1d1425886c08a77 0xada407c7650fd6 0x152c2a2831708aa 0x21f44bf824d0ac2) (w 0x27843678347005e 0x14d4080810d101e 0xd4083809d01d2 0x9cc1808027047e))) (q (q (w 0x1dda15bca4d057a 0x203c15b83251126 0xbc01383e70542 0x3a40808107021a) (w 0x293415e853b0602 0x108c1f485350606 0x135215bc09d04e6 0x324c01a8cfb0bfa)) (q (w 0x19241f483270482 0x12c426a44558d2a 0xd229dc6511266 0xc9c67d82411926) (w 0x1ddc0dd876d0a76 0xa8422a888f026e 0x3a41f485350606 0x6ee08681070202)))) (q (q (q (w 0x4340dd82a1101d 0xfa40748101020e 0x6ee04e82730846 0x1724272846114f5) (w 0x13ec0ce445587ce 0x143414ec57b053a 0xc41f38455036a 0x295456082190052)) (q (w 0x14d413982b70376 0xade65589808377 0x9cc52a821913b6 0x15ea22ac29703aa) (w 0x203e139853b8b5a 0x1434655865712c1 0xbc01383e7101e 0xad40ea829708aa))) (q (q (w 0x9cc29a81bb0576 0x2e2a0d7c1af0377 0x9cc15a82bb08aa 0x278409b876488ab) (w 0x326c399480f8d76 0x5340a881610eea 0x231e23988c69127 0xe3a485c5b505f1)) (q (w 0x14cc1144961809e 0x14444df819f0ac2 0x195426b85190d32 0x26060838b3092ff) (w 0x2f45f88cbf0046 0x11fc2398737001a 0x22bc4cb897f08d6 0x371442e84e9121a))))) (q (q (q (q (w 0x8e6bd8861049a 0x13a452f81d9003d 0x276e3228d7b12ff 0x218400f83f10045) (w 0x8e4ed8cbf10ca 0x22224edcbf50131 0x64c0cf81a7192a 0x13a41308277140e)) (q (w 0x2986477888893c3 0x934636853311dd 0x29ee0ec8a5e94db 0x25ac5d389ad13a1) (w 0x48467249d186be 0x89408686c3009e 0x29ec65f824d13c2 0x193c4df8a6d1112))) (q (q (w 0x371472c8649115e 0x218401187c910ca 0x13a43228d7b10ba 0x43470740238fee) (w 0x7f46a381b10c82 0x19140868cf917a6 0x8e6bd8023006a 0x135a090c47309a5)) (q (w 0x13c5e8485d88e6 0x216c6878d1c94db 0xc0c6be8473003e 0x1d544498cbf10be) (w 0x434011859b0632 0x29ee6bd81ab0c8a 0x2fc28c89c91ab1 0x333c0da885b0a2a)))) (q (q (q (w 0x210c67c801f13a2 0xc5c66e88070f1e 0xc643aa88930626 0x191408680230b36) (w 0x32fc53d8d7b0356 0x16cc4a34893806a 0x224e3228d7b1126 0x35ec3228a5f14f5)) (q (w 0x272619e8bbc928f 0x7a4e8c4ab0f49 0x35642f283470a26 0xac1d58c89197e) (w 0x13a44a384a7072a 0x265c0ea81e3006a 0x1d540b083250c92 0x1ec44e882bd0632))) (q (q (w 0xc5c66e889305b6 0xc0c0d5885f0626 0x35ec08680230b36 0x43432047b18c8a) (w 0x6ac18189d103fa 0xc5c66e81b110be 0x1ec43228d7b0626 0x2b4a320c0230b36)) (q (w 0x6c43208733017a 0x166c18b8cdd0f62 0x251c6bd83130046 0x42c62c8b248363) (w 0x35ec08686448c83 0x1ec462c84a68f63 0x191418981b10b66 0x76453041b19af6)))))) (q (q (q (q (q (w 0x343248819115e 0x2d0c155809911f6 0x190416381e71ab2 0x191427487c516b2) (w 0x93442f81b11af6 0x166c42d81ab006a 0x27463342ab8046 0x223c486407b80f6)) (q (w 0x1ee12683f100f6 0x2d0c03d897f1031 0x6ac42f8d7b0c8a 0x1906011859b10b6) (w 0x35645c680311649 0x191401a82ab0c82 0x1562155c1b11af6 0x7c432385bb0792))) (q (q (w 0xbf417d84a5094e 0x35ec32282ab021a 0x7f45ac42ab8362 0x13a410881b11af6) (w 0xf26085856c8423 0x6c46bd86411ab2 0x156610880350c8a 0x23bc0cf8b7f1111)) (q (w 0x26432488af0452 0x1f145ac82c703ce 0x84401a824d0ab2 0x25ac261875502d2) (w 0x33e432284e90556 0x216c0d581b11af6 0x846011859b10be 0x5340af8c571ab1)))) (q (q (q (w 0xaae0d581b11af6 0x35ec12689e111cd 0x1f1442f885b0362 0x22b22acc0230b36) (w 0x16641de850106e6 0x159c2c18b2f1ac2 0x22246c0851b18d6 0xa940cf8013192a)) (q (w 0x216c42184e9140e 0x229432488871292 0xca432789bf0c9a 0x8c2cd885f058e) (w 0x140413088e68a03 0x1f140c981b11af6 0x8e0d580230b36 0x6c401182411931))) (q (q (w 0xaac2ac80351af6 0x239a011c1ab0422 0x35ec108802304da 0x46c19240238362) (w 0x14d401141ab81a6 0x37c422b41b18626 0x3bc09b42119052 0x336c64488370eea)) (q (w 0x1924447895b0422 0xc643aa8161064a 0x293415e82db0e66 0x337418181b510be) (w 0xbd422a809d0432 0x7c20587f30046 0x341a155c0290362 0xaae01182ab0b5a))))) (q (q (q (q (w 0x223c09b81070ee9 0x58404e83250c92 0xb6c0ea873314a6 0x8c52a80e9057a) (w 0x14ee272853a8a03 0x1d542808a4d036a 0xc5c18c87f319ba 0xc0c0d880230556)) (q (w 0x17e20d8c0230a6a 0x351a155c151009e 0x8c29a82f509ea 0x29340da829d036a) (w 0x8c29a821905ea 0x14d44888e1a853b 0xaac0d745018af6 0x129c3a687eb0eda))) (q (q (w 0x15ec28083190b6e 0xc401a829d09ca 0x79c17a81fd0052 0x2740cf81b10b42) (w 0x8c52682b50a6a 0x1bc05e817a853b 0x2cf427287090c36 0xd40e981d7036a)) (q (w 0xc5c712819d0fd6 0x843b688330626 0x41c49e810d004e 0x14d4181829d14aa) (w 0x8c52682b5013a 0x860d885a105c2 0x1db43f58c471abd 0x24f40868303053b)))) (q (q (q (w 0x295407482e1020e 0x6c42d0802311ee 0xaae04e8021057a 0xaaa10dc4f90435) (w 0x272c384450183fa 0x1fac68081db03c2 0x30c66d876d0a0a 0x16840bd8501006a)) (q (w 0xa5c04e82bd0362 0xc6415582190042 0x672061c0230a6a 0x386c2bd417b856e) (w 0x20f40b08aa683c3 0x1d3441083cf0fd6 0x16042b885b713e6 0xade18c83030046))) (q (q (w 0xc9423c8de70c91 0xf3c3f5883d02c2 0x32280c74d1042 0x1566324895b08ae) (w 0x156419285730fd1 0x14040a3814d18ea 0x78415b8d070816 0x30c05f80290062)) (q (w 0xaf40d885a10632 0xb6c17a8303013a 0x14d414b821902f6 0x30e01080230556) (w 0x7860278625045d 0x8c061810d08a9 0x30dc18b85048433 0x7840d7429791ee)))))))) (q (q (q (q (q (q (q (w 0x1db40cf82bd006a 0x294c0ea829703ce 0x1fac01180c30042 0x78610c81b10b42) (w 0x6dc0bd84e51699 0x30c52981d503e2 0x7820bdc0210046 0x5ec3b687eb02be)) (q (w 0x294c0ea8219052e 0x6c42d080210186 0xb414b417b8046 0x11540ea817b0216) (w 0x168401080c314a6 0x1f32010c0230362 0x37d452140c392e2 0xa320bdc5810afe))) (q (q (w 0x1f3c3eb87df02de 0x216c5d5828c8363 0x6c42d18843100e 0x2742b281b7006a) (w 0x37a406180bf1ba6 0xacc6c382b50172 0x15ea0f0c0210046 0x784272817b82f6)) (q (w 0x37a46c38dd305a6 0x27405f80b9001a 0x8401180c3056a 0x534524885a83c3) (w 0x52c0a285a30082 0x6dc01a81090362 0x75416f8b4d09ca 0x30c2b2819f055e)))) (q (q (q (w 0xaf401080231346 0x2c8a0d8c0c903c2 0x7c621c85891a32 0xca406982cd060e) (w 0x1f743c78bab064a 0x32406180230aca 0xa2c0f8421986d2 0xc9419480d3041a)) (q (w 0x5ac52786fe83e3 0x168c3c081f1029a 0x165c2c985990432 0x256c32985f70dba) (w 0x30c01185650d16 0x5ae1b489a30212 0x5ac22b840b1781 0xaf427a81090dd2))) (q (q (w 0xaec05f800d03c2 0x8401189a30362 0x340bd84e509fa 0x8c0d882bb017e) (w 0x5fa0b5c1e1057a 0x5140158053122e 0x844d181090296 0x2fc6e9816a82f7)) (q (w 0x84064817b013a 0x5ee239800c82d7 0x2e44d18023136e 0x10746df84e48363) (w 0x4245df41f1979e 0x844d180230afa 0xd460181ec8433 0x13940db81090282))))) (q (q (q (q (w 0x1b742cb85810af6 0xaf4345895b0baa 0xaec0d8819f03c2 0x268c0b58de90172) (w 0x2a320f6c0230042 0x16ac2bd42978a16 0x36406d84a7052e 0x375c0a086e90056)) (q (w 0xaec084814b028a 0x22c46bf40d98172 0xd1c06c8dbb069e 0x86420581ed08a6) (w 0x6640d881f1001a 0x2e416c82bb1af2 0x268c0b58de905b6 0x361c0f080210046))) (q (q (w 0x1f3c07c40d98042 0xb9c00481110f02 0x4ec6c180d501a6 0x194c35d85f7064a) (w 0x55c53884570d16 0x1e0407c4141814a 0x34c17380090222 0x4dc09d8d8301aa)) (q (w 0x252c37386bb0bee 0x15f42c08d870b2e 0x2940a0840b065e 0x55c4d1848b0046) (w 0x29601080d91b12 0x13941af896b14fd 0x2f3c20e886709ea 0x844d180230223)))) (q (q (q (w 0x374c16980a48283 0x30c6c38de90f42 0x2646dc40a58042 0xca41208d33006a) (w 0x16042cb86e70ca6 0x504272857d08d6 0xb4c0528bcf083a 0x8c6c380c302ae)) (q (w 0x37a406c8d891346 0x106c2be40a58042 0x9346cb416b8b16 0xf9a0d8c22f045a) (w 0x1040278d7f0756 0x1e9c15041e19346 0x4f409d840b01d2 0x18ac4aa85d308ae))) (q (q (w 0x5ec0f081b10c4e 0x67c286809d0f42 0x362415982b51952 0x2940618d8701b2) (w 0x333401a80211346 0x57c06141b189ca 0x1bfc2d1870e83c3 0x11ac0a0817a83db)) (q (w 0xe4a0a0c0211b0e 0x142c00e807701b6 0xd1c4b482bb1456 0x115c2298223013a) (w 0x10742b887a10b76 0x13d41a28a7f0816 0xc0c61684ab09ca 0x256c46083e91296)))))) (q (q (q (q (q (w 0x194c19482410dba 0x7840a085970dce 0x30c16d82d91af2 0x361c011816b057a) (w 0x362405281b11346 0x285a03bc02101b2 0x155c2dd8571074a 0x12ac18180770676)) (q (w 0x78427a8c2d1296 0x30c16d82d91af2 0x361c01181b1057a 0x268c06c8d89014a) (w 0xf4203bc1410042 0x24cc26b83e9074a 0xc0c11083250ca2 0x35e40f085570b76))) (q (q (w 0xaf406182db05b2 0x3646c480a50362 0x268c03b85810282 0x24246bf40a58042) (w 0xaec01a850d00f6 0x361c06181e112d2 0x13946dc80d91b12 0x35fa03dc0211346)) (q (w 0x256c50986951ca2 0x274157845714fa 0x13d4052834500f6 0x50406c8d8903c2) (w 0x15f420e87a10816 0x6c46dc80770b02 0x8c4d1816b09ca 0x26401a407b8042)))) (q (q (q (w 0x1a7c04e865312d2 0x395424e84d30ae6 0x1e846dc807b0956 0x1dc2c0857d083a) (w 0xaf406181e109ca 0x3646c480230362 0x1de0a080211346 0x36e203dc969003d)) (q (w 0x36e2052c6951ca2 0x3a4253839516c2 0x268c052888f0272 0x361c0bd85ab009e) (w 0x268c03b8bcf0af6 0x8406c8d890046 0x1ee04e807b006a 0x230406dc3e91425))) (q (q (w 0x5ec2c08903057a 0x361c2bd807b1afe 0x8c4d18077179e 0x14fc616407b8042) (w 0x2740bd807b0956 0x844d18bcf1b0e 0x8c03b857b0b02 0x2e6c2d4813a80f7)) (q (w 0x29c434580e90d76 0x268c0bd801f08ae 0x2920a0c7a11b0e 0x35fc0bd845712b6) (w 0x2963d08d870282 0x5063d0817b1cdd 0x362403d80a507d2 0x2f3c0b58d8701b2))))) (q (q (q (q (w 0x15ec27d80211346 0x8c03b857f0816 0x8406c8d8903c2 0x36246ea81ec8043) (w 0x268c06181e102e2 0x168c3aa4077829a 0xc64551407b8e86 0xc040148146814b)) (q (w 0x53405282a10216 0x168443f40d980ee 0x16845b5416b984e 0x5ac15681b19692) (w 0x17ba03bc0d900ee 0x5dc0b240d98216 0x7860ad88ce82cb 0x2c8a10cc3431391))) (q (q (w 0xbdc309422189de 0xa5e0138a3a8447 0x3862155c1590c0d 0x5840d542af820e) (w 0x6ae0af8e7682c3 0xdc215bc24f1a19 0x11fc14642cd808e 0xb660868dd8851b)) (q (w 0xb32157c05f055d 0x92c73242cd82ce 0x34ec2cb42df8086 0x24b452142f788ae) (w 0x8c10887330816 0x32721a1c85f089a 0x14245898597001e 0x10e403e8d0286e3)))) (q (q (q (w 0x27dc06982a50502 0x17dc23c80a70596 0x256c36e868b0c7e 0xe960838e208727) (w 0x1234372893314c9 0xb2c1c982110686 0x8c2b285a11b1a 0x29c170844d00ee)) (q (w 0x8461e780210f46 0x17dc499816114c9 0x165c37386e50ca6 0x30cc205857d0b02) (w 0x11e4165839308ae 0x1dc01185651b1a 0x843d180a705c2 0x844156874d079e))) (q (q (w 0x42c721830082c3 0x586226802102c2 0x42c1808bf71509 0xd0e08383008423) (w 0x256c2c08b1708ad 0xb1c23986491296 0x2740bb8d8d1a16 0xa4619814b028e)) (q (w 0x1dc011830305ea 0xd401082110f46 0xbea0b0c161074a 0x214a0b0c161020e) (w 0x5841a142118b42 0x63c3e7865e82c3 0x9fc1dd843506ea 0x16640c081c305c6))))))) (q (q (q (q (q (q (w 0xa9426985930b2e 0x18fc34a86dd054e 0x50422b868b12b6 0x5061068473089a) (w 0x277a17ac78113bd 0xbd617a85a30f1e 0x91c1a1ca9f03d9 0xac0a1425584aa)) (q (w 0x1ec0818173122e 0x1f5a1d2c9a30616 0xca21e8c8430b46 0x1a2c32983250282) (w 0x50623982c708ae 0x201c280c5a30f9d 0xeec21a8af28a0b 0x165c26984d706d6))) (q (q (w 0x256c452893308a6 0x11cc324864d0ca2 0x83412a82f48a17 0x159428583250652) (w 0x95628283d10046 0x134c26b836b19e5 0x161c4ad893308a6 0xc944a586490ca2)) (q (w 0x37a412a8189074a 0x27405380ad016a 0x14141e8840b0282 0x29fa0c4c473058e) (w 0x15f42c08c2d0956 0x1dc01184730312 0x36546c382c71346 0x584061802102c2)))) (q (q (q (w 0x1dc205814082c3 0x36540b08d890166 0x5ea0a0c0c30042 0x9fc4ef4189889a) (w 0x70c04380110302 0xa946078459041a 0xca45728bb5054e 0x194c35d863f12b6)) (q (w 0x252c2cb86e70dba 0x5042be85810312 0xf4403b8023058e 0x362405980c30a0a) (w 0x361c0108d9502c2 0xc5c1898caa810f 0x1c5446584228283 0xe3c0278043103e))) (q (q (w 0x434710425590a2 0x218c12a82f5806a 0x5843bd808700ee 0x8c6c6841b0ff2) (w 0x16dc01482fe84ab 0x4341d584a7178e 0x194c0748a28871f 0x303c059868b14e2)) (q (w 0x1f1c4b087b8874b 0x2cc6e44423874a 0x108c3da8c19181e 0x14fe2d58a7e8847) (w 0x353409d45579b1a 0x155e2ab857c8ab3 0x1d8212ac02304aa 0x9fc1104567942a))))) (q (q (q (q (w 0x16542cb832506f2 0x90c12688a50c92 0x3054300888f0302 0x13c63383b3136a) (w 0x14fc2be456d8166 0x24d4090453f8046 0x39545c180868b0f 0x6b22d4c53f089a)) (q (w 0x142422d8619069e 0x25244ad85c70316 0x19240c280850c66 0xbec1818325143a) (w 0x2ed4572804b01d2 0x21605982e118ce 0x1dc010842305e9 0x102c1e9808702c2))) (q (q (w 0x1134010896d0a7e 0x108e2398254830b 0x2ed41b883a50fc9 0x256c35d863f0dba) (w 0x108c6078a710d16 0x8c2b281850166 0x95404382e100ee 0xbd20c2c53f0816)) (q (w 0xfc446085811256 0x61423987650eee 0x954043816100ee 0x258417a41858b52) (w 0x21c0b085670f8e 0x9540c282c700ee 0x314c60745a98042 0x159c2d487b508e6)))) (q (q (q (w 0x8429f840b030a 0x61612a816100ee 0x1fd229fc40b14fd 0x303c4ad86951c06) (w 0x1c0401087b50a7e 0x2c822d4c25508e6 0x1a544ad8c0f0816 0x11cc2d484ab0242)) (q (w 0x1ed412a80770046 0x10447f45a98042 0x1aec4ad8bb508b2 0x232c239869f0d2a) (w 0x1dc25584bb0242 0x1ed405987ef04aa 0x16a40c287e70042 0x25ea29fc53f0b53))) (q (q (w 0x2cc03b8a7101d2 0x1f9c2d480210f6a 0x954239853f030a 0xd5e27f83568a7f) (w 0xd5e1ab808908b5 0x206c20588a31655 0x843dc8d67074a 0x61412a808700ee)) (q (w 0x2b922d4c4230a7e 0x160407485971172 0xe94205857d094a 0x95404380770046) (w 0x38f21d2c4230a7e 0x16641858bb30a3e 0x256c45283250652 0x1a7c34a86970ca6)))))) (q (q (q (q (q (w 0x139427e80db1186 0x29fc205838f0af6 0x1dfc3df87c70e82 0x95403b8021074a) (w 0x16a4211853f030a 0x21c05280231306 0x14dc67d82f4871f 0x1dc34f86530f8e)) (q (w 0x8412a82c7010e 0xbd406d84d685eb 0x108c29f8077071e 0xc2c6a240db8b52) (w 0x2ac21d85bd04a2 0x15c09d86fd0162 0x1dfc3db887d0082 0x127459042518f7e))) (q (q (w 0x1a7c32986bb04a2 0x1ee43a0896b0242 0x1dc01080230f82 0x12ac29f818504aa) (w 0x15ca128c0db0986 0x16042be8e55093a 0x113403b80230b2e 0x94416380b301b6)) (q (w 0x354206dc2550a7e 0x2c4c47c84590022 0x256c1928bb515ca 0x1b7432986bb0c7e) (w 0x8c2b280db0dce 0x21c170844d00ee 0x14fc12882c70166 0x3c31940db84aa)))) (q (q (q (w 0x2b942848b130616 0x1aec31f8325176a 0x41ab42518ca6 0x1b64317896704d6) (w 0x63c2e685c30cce 0xca40e1827f061a 0x19242848b13064a 0x2cc300888f0c72)) (q (w 0x11cc06d42f5858e 0x281419240db84aa 0x2e8c185828109fe 0x1b5c2058b550b12) (w 0x12e42be86590cfe 0xdd42c089790cbe 0x16642cb83bb086a 0x1a7c373812109ae))) (q (q (w 0x1dc01185650d16 0x1d943b081850916 0x36c2b3876f0ece 0x954239802102c2) (w 0x19f457d83fc86af 0x34b43078bb30b9a 0x1dda1c7c4b50776 0x48426b838f07f2)) (q (w 0x11cc3b787670eba 0x13fc3498912871f 0xdbc22b8ba3015a 0x15f43348b190816) (w 0x165c0e685810b9a 0x1a5c4ad88a50b32 0x8c185838f0d2a 0x1d743b0808705c2))))) (q (q (q (q (w 0x18fc23981850ede 0x194c1928329041a 0x36c2b3876506ae 0x1dc010816104aa) (w 0x58406d80a50e76 0x70c17b40db810e 0xca423b830d030b 0x1b9c32482f5064a)) (q (w 0x2ad462f888f0d16 0xb1c07786eb04a2 0x9fc72043578166 0x223c32483250652) (w 0x2cc55a8c5f15ca 0x1d5413fc31910ea 0x8c2b2835706df 0xb1c04382e100ee))) (q (q (w 0x95461980210f46 0x1e3c0b080db15f2 0xd5e2d088071086 0x21c170807706dd) (w 0x2be412a8c33058e 0x8406d87a302c2 0xdbe2d088430f1e 0x12cc1cb84130935)) (q (w 0xbdc31886a304d6 0xc340e1860d031e 0x192419283290616 0x223c345868f0dce) (w 0x1bac1288ab518be 0x201c1ab836f01de 0x15942d0878f1086 0x21c17080770046)))) (q (q (q (w 0x2cc12a8c33058e 0x36c3d1816115f2 0x15b40d643578042 0x4044845b069e) (w 0x185c237858904d6 0x182417b86d90c62 0xca40e185cd0c1a 0xc2c186888f0c92)) (q (w 0xa7455a8c5f15ca 0x43c418878b0166 0x1ffc12886e70d16 0x2b7c284436f858e) (w 0x2cc23982f6871f 0x1ffc12886e70d16 0x8c2b282e1058e 0x12c18589de872f))) (q (q (w 0xb1c1cb8a81143a 0x20c43ff878b0166 0x30cc12b8d62872f 0x12c5da43a581b6) (w 0x28743248633111e 0x2cc0c6830d064a 0x214227840887fb 0x223c4a4868106e2)) (q (w 0xca40258649196a 0x1b9c34580b3136a 0x3ac17082c704a2 0x2141d28396810b) (w 0x15941b780eb07fa 0x21c17080770046 0x30cc01087a3058e 0x1e2c0b08af904aa))))))))) (q (q (q (q (q (q (q (q (w 0x21606d83570ffe 0x21413fc27f0e99 0xb1c04382e100ee 0x58457c82551866) (w 0x20c43c580210f46 0x9fa042c0db06ae 0xb1c04382e100ee 0x58457c82551866)) (q (w 0x20c43c580210f46 0xdc213fc0db06ae 0xc94324894908e6 0x94437382fb0606) (w 0xb1c1ab87ff04fe 0x30cc01087a304aa 0xb840b080db15f2 0x8c2b28077010e))) (q (q (w 0xc3417b436f81d2 0xe943248477064a 0x26d460a888f05ea 0x1e2c059836f176a) (w 0x1b9c34580851062 0xd5c3ff827f04a2 0x843d18255058e 0x58406d8af91866)) (q (w 0x159403b808705c2 0x61419442f78046 0x223c17a864908ee 0x2ad462f8ae5061a) (w 0x1a2c37382f7053a 0x21413f810f04a2 0xd5c3c587ff1062 0x30cc1638af90166)))) (q (q (q (w 0xb8412a80db0f46 0x15940108161010e 0x134a042c0770046 0x173436c8589086a) (w 0x1b742cc8597039a 0xca401185650d2a 0x239c4d1408780ee 0x13f42728bcf01b7)) (q (w 0x185c1518227035a 0x342b286090b8a 0x363a0b0c023010a 0x8c2728853179e) (w 0x8f20c2c085001a 0x91c01a8d6303e2 0x2bc020816104ae 0x4dc09c809d0152))) (q (q (w 0x904043888f1292 0xca4181830b061a 0x2140068077064a 0x1ffc69c40878046) (w 0x33142698ac70962 0x15ec20e84e510f6 0x2bc02085810afa 0x4e42cb809d0152)) (q (w 0x223c4528933026e 0x21c324864d0ca2 0x214006898300ee 0x4345dd40878046) (w 0x4dc0f8c09d02c3 0x20c412ac6bb044f 0x1f5c2c985a10dce 0x260c03b80871086))))) (q (q (q (q (w 0x21e0118085001a 0x268c4a5841d1259 0x3403b82e10612 0x1b9a13fc023010a) (w 0x15f42c0859704aa 0x21c3d987a3083a 0x344c1807704fe 0x21e0118021010a)) (q (w 0x8c04281110019 0x26400081ac8223 0x182411085c50c2e 0xde40e6830b061a) (w 0xa94192832909de 0x229431c86490b2a 0x4dc62f8601111e 0x119c28689b084ab))) (q (q (w 0x6746438b5c853b 0xd414e8b4d0cae 0x10443d8cc5009e 0x1dc09b8139013a) (w 0x8c08889a31306 0xa8a14ec085001a 0x1714304809916a2 0x13bc1bc81cd0442)) (q (w 0x9542ca80a9015e 0xc94186830b0652 0x244c054826a839b 0x18bc30681c318be) (w 0x10c42c486d30daa 0xc2c18681cd09e6 0x18e432483250652 0xa74300888f114a)))) (q (q (q (w 0x1dc011856509fa 0x268c17080210f46 0x736043846b0222 0x9562ca851b1ac5) (w 0x952135c5371345 0x9ac192864d114a 0x15ec2c0818500ee 0x11ac088802309ca)) (q (w 0x1e02043c1cd010e 0x168c04e878b02c2 0x1dfc3c78c5f0b42 0x260c03b80870302) (w 0x8c0108085001a 0x22dc4b589ac810f 0x36543d18111090a 0x344c18aeb058e))) (q (q (w 0x5860118021010a 0x430b880f0359 0xa940e185c50c12 0x1dbc3ae863f054e) (w 0x1594542876103e2 0x1f42e2400189fa 0xa946f481c301a6 0x26dc04e80bb054e)) (q (w 0x36541e88d890f02 0x17dc31f83290002 0xc0c185830d0ca6 0x9fc2cb894b0dce) (w 0x15f4272846b0b02 0x159420e8bcf0222 0x214006898300ee 0x58404380230042)))))) (q (q (q (q (q (w 0x61668f857c8003 0x33141e7847f1255 0xa40a583e70176 0xabc18089f5006a) (w 0x6142b88d63020e 0x344d180771306 0x26020d6c023010a 0xd8422e8cc507e2)) (q (w 0x19244cb81ad08c2 0xc0c18985b3064a 0x13946b1818501b6 0x340b0802300ee) (w 0x268a0c2c9a3010a 0x614011857b1a3e 0x584043800115f2 0x1d542d0874c8003))) (q (q (w 0x6b64d182ad010f 0x4240e6c7a700f5 0x16044a58303150a 0x1074088857d08d6) (w 0x2140068077035a 0x29fa0d6c1610046 0x107403d81f18986 0x9560118085001a)) (q (w 0x95405282270e75 0x16042cb86e70d76 0x1074088857d08d6 0x214006898300ee) (w 0x40d681610046 0xc6408082fa82c3 0x40b080871346 0xbea0b0cc330003)))) (q (q (q (w 0x15f42d68161021a 0x8c042800d083a 0x600080c302c2 0x214006841d0aad) (w 0x46c681618046 0x21f456b83e28003 0x25840c28af8835b 0x16b46b18d8d0af6)) (q (w 0x36c619802300ee 0x61601a8cc51346 0xc40c28a390a75 0x8c042800d0052) (w 0x4074830101b6 0x39b420340db9346 0x19244cb83f11ca2 0x36a0c2c6511266))) (q (q (w 0x407489a31c42 0x58403b8c2c81b7 0x3a425284ab08d6 0x15f42c081110002) (w 0x21400680db083a 0x29e445b8aeb0046 0x3a406d841d0222 0x21400689830002)) (q (w 0x268a000c0230042 0x329a010c02104e6 0x173c684407799c6 0xf141d840db869e) (w 0x5865018e7a8223 0x89e39580a30f79 0x95639082d30fc5 0x9ae5ae81df171d))))) (q (q (q (q (w 0x1da440880f70fa1 0x7d60fa8e4a84ff 0x18ca14ec1d315ed 0x4bc15042ad84fa) (w 0x2ec43fc42f5829a 0xbee2b3877a85ef 0x218a1abce110f65 0xdbe3e387f5058e)) (q (w 0x1fe439187ab0fe9 0x4e21b8c7e70fe2 0x36b47064397951e 0x205c40d8727103e) (w 0x1ddc027881a874b 0xf1616587aa8763 0x36421e8c34f08a5 0xff60cf81a717c6))) (q (q (w 0x273a204c09d1439 0x2872108c1a70422 0x30cc0b58423858e 0x1e8c13083030632) (w 0x268c03c800104e6 0x113e62b8af88863 0x265c1948d37029a 0x2ba436786c50ca6)) (q (w 0x9344d185bb0a96 0x1db222ec3f11866 0x265c2588d371662 0x5ac04386491a4e) (w 0xc0c17983190646 0x119c2ba834708ba 0x9cc3d182c708ca 0x36344d180790002)))) (q (q (q (w 0x358c1f88c33049a 0x5340af844e85e7 0xa944a4890d089f 0xfc4179809d0862) (w 0x9cc3d182c704c2 0x36344d180790002 0xbce6b18c33049a 0x10c6619844f1345)) (q (w 0x113e27285770d91 0x268c0b583190861 0x331422783fc82d7 0x358c13082f313b6) (w 0x9cc3d18c33058e 0x268c000816b1b1a 0x18c11f42f380f2 0x117626e89a28863))) (q (q (w 0x11be194854b0d95 0x13bc3ff8e530309 0x19245978d85111e 0x2de457c82410082) (w 0xabc63f8087047e 0x33141f88e2303fa 0xc740cf818108ba 0x1e8c61982c71ac6)) (q (w 0x9c40b58d8d04e6 0xd403c89a30002 0x1924663418585e6 0xd40c289131292) (w 0x3634163816b05e6 0x9cc3d182611866 0x6164d180790002 0x363450382411375))))))) (q (q (q (q (q (q (w 0x1e8c1308c3302d6 0x3cc4d1800104e6 0x18dc26a42f380f2 0xa6c04e83e90552) (w 0x9841a2835b116a 0x12ac18e82730f46 0x614079844f1696 0x1e44d1800102d6)) (q (w 0x2e4412587088537 0x18f431485d3045a 0xaf407044778c76 0x11dc15482a3013a) (w 0x2be40be80a1079e 0x26c020806100ae 0xf1c26383e3010e 0x30cc0b5829b0796))) (q (q (w 0x9cc3d1827104c2 0x1e407989a30002 0x26e0c282f3006a 0x67c1fe845d0069) (w 0x614079844f0136 0x1e400082730f46 0x2742df409b9346 0x15dc04c8a930c92)) (q (w 0x36341fe82c709ca 0x98422e80351ac6 0x30cc0cf82730f46 0x1e44d1800102d6) (w 0x4c28d84da81c3 0x16640e182530516 0x2641948325054a 0x194c31f88a509e6)))) (q (q (q (w 0xb1c34f86971182 0x358c6c683f11ca2 0x30cc0b580e1198a 0x413987a304c2) (w 0x26c23589a300f2 0x8443d140e18302 0x268c03c800104e6 0x135c2ad8598830b)) (q (w 0x18f44a489330dba 0x36344898a07058e 0x384619816b1ac6 0x9cc3d1809b08d6) (w 0x44d1807904c2 0x129c5ff84a88137 0x4ec695854481c3 0x3044594802910d6))) (q (q (w 0xfa446587650e02 0xf9c1ef80411312 0x118c20c87f50fde 0x70e3f38467013a) (w 0x8462a0821b0a91 0x86e1ec86ad1365 0x1dca14dcdab1035 0x1f22179c7c30166)) (q (w 0x30721e3c7b30b3e 0xf2e0cd81950332 0x1f621fec9e90f99 0x2d9a227c8330b4a) (w 0xfc43ef445d875e 0x126e0ac89a088ef 0x29ca259c3af10dd 0x131e1ea83b7065a))))) (q (q (q (q (w 0x136e200816f1b49 0x215226ec50b0649 0xbca279c81b18ee 0x115c2298c0f18b6) (w 0x207a179c45319a6 0x15841f8881718d6 0x39444b783d089ff 0x14de1008c968a17)) (q (w 0x2bd229dca510d8d 0x83a29fcc6b1232 0x974614420f86e6 0xc640a7437384b6) (w 0x64c1b98c648aaf 0xa846b289a486e7 0x283c684437386e6 0x30243cb455b8a36))) (q (q (w 0x1fd470387f08acf 0x15c60c28a068adb 0x37e072829901bd 0x1f5407780f10e85) (w 0x98400040f199c6 0x1d2418487e68533 0x164e6a487bc8b13 0x16a61a386730d21)) (q (w 0x4f22d5c5d10ac1 0x1aec4aa845b092e 0x15822d6c67b0cea 0x83c26945bf849a) (w 0xc9c19284d5041f 0x223c2fd86490d2a 0x3ca2e3c3090bfe 0x7a42e145cd946a)))) (q (q (q (w 0x7a615f82c31386 0x2132c0ad04c9 0x145a2e7c02304e2 0x1af42b145d186f2) (w 0x1aa1bdc37906f6 0x179c4998b99022e 0x120c23245ef87f6 0x5a439144658832)) (q (w 0x37741a244838e2e 0xddc21b4607957a 0x184e54b8dd68c1b 0xf2230bc5651199) (w 0x2fc22a8b250b66 0x351a1e4c9110056 0x375c1e482d7036a 0xb5e05f84550fde))) (q (q (w 0xc5c65682db02fd 0x2e3417087ef1252 0xaec15c80531c5e 0x11540a2891105ae) (w 0x5fe4888029017e 0x59c4358d5b09a9 0x14c38042bb844a 0x12ac3a287f50576)) (q (w 0x1045928917166e 0xe643f5839507a6 0x1fe215dc52d0186 0x2ed444786950242) (w 0x30cc015890485af 0x1d9415082d685b7 0x262415d8bdc85af 0x14c01a87011132)))))) (q (q (q (q (q (w 0x12ac26182d700be 0x28d43da87e905b6 0x40618c3304e6 0x9c01580410fe6) (w 0xb5e08485cc8577 0xb5c34880291261 0x245c44c42d787a6 0xf644cb869509aa)) (q (w 0xfcc255804105ae 0x130c44c42d78e02 0x1c0416b83951192 0x129c02984ab0082) (w 0xb5e08489890056 0x341434c89bf0ad9 0xea425384ab09aa 0x114a16dca6307d2))) (q (q (w 0x353c30089551906 0x10cc3da81af0f9a 0xfb401a82db068e 0x1041e9805700c6) (w 0x1d1427e82d70eca 0xac254840b18d2 0x19dc1da8d0885b7 0x353c4e086030736)) (q (w 0x172c33882a101da 0x3b470f80ab0162 0x1d9424587830fca 0xa8421943998e8a) (w 0xe643e68a550f6a 0x102c16d87e70d22 0x104014802b0952 0x113416b87650a5a)))) (q (q (q (w 0xb5e0138c6909fa 0xb5c3f884e31405 0x1fa4013868485af 0x15c68242d785ae) (w 0x1f9c59b83d885b7 0x175433c822d05b6 0x136428386b30d62 0x69c50187f10082)) (q (w 0x2c721ccc7f10f6a 0xe6401a898f0b62 0xac4ee43998056 0xe621dac2d70802) (w 0x1f340e181af068e 0xadc22f80f708d6 0xb5c3f587f51a0a 0x304438083b5006a))) (q (q (w 0xac01385450a96 0x15c1e987650052 0x150447a854881ef 0x642ed80388387) (w 0xdec06883c3023a 0x3461048d4b00d6 0x1be41728c210dfd 0x344385870317a2)) (q (w 0xc9c26b84d50606 0x17a432981830652 0x68c0d486cd1266 0x10436785d5045a) (w 0x39f407f8dea81a3 0x35746088acb0116 0x8b406881710dea 0x34602086cf0baa))))) (q (q (q (q (w 0xd8408ec3ad1651 0x2c7c63983448347 0x92c0218bd0856f 0xed623984528733) (w 0xf0e38880430eed 0xf26413885d10b1 0x1dda010c02100f1 0x1f3c5e8445f82be)) (q (w 0x8ac17381830fae 0x1aec09c85d5130e 0xb7a2b6c4d30d3e 0x39aa2e6c2ed05ca) (w 0x15b47008dfb05da 0x1ddc06888808c33 0x18643bd877311ae 0xd40208a2b03ce))) (q (q (w 0x1f8c731877a81a3 0x8ac31589330242 0x1f8c2e6877a8c33 0xb943b145cd8e2a) (w 0x173423989870ada 0x6646bc456d8c32 0x93432a45cd832a 0x1e4554844e8c37)) (q (w 0x1e42d98b6c8c4b 0x8c35f81bb0046 0x7a0ddc1bb00f2 0x2fc4070462f89c6) (w 0xeac7398ddd004e 0x18de4ad84528c63 0xd42df86df15dd 0x152c6fc800d068e)))) (q (q (q (w 0xfa443d8a011356 0x284c01680270d42 0x285c4b5840b094e 0xff447684e70c62) (w 0xeac0dd80230796 0x19064988ca08c63 0x232c1cb804303d9 0x544509817b07d2)) (q (w 0x30c6c38d8900f6 0xb401380350c82 0xa5c20d80e90206 0x25f443784a3094e) (w 0x320f6c3ab0376 0x370401a8a2b0ada 0x2ca4020805700c2 0x5a400f835d10fa))) (q (q (w 0x30c4b584c300f6 0x12ac1d581bb0002 0x18622b6c63103da 0x130c16d86e101a2) (w 0x18402b80410956 0x3460068063006a 0x138c01382d71776 0x127c51e42db91da)) (q (w 0xb6c64683e31942 0x7b42b688ed09c6 0xb6e31883ab0376 0x66427c85411af1) (w 0xb6c0cd84f5032a 0x369216dc1bb0756 0x114c0f2847901c6 0x6d4497895b186a)))))))) (q (q (q (w 0x3284362840b0882 0x11142b08579001a 0xfa41a3858b1696 0x9345d283e7035a) (w 0x84401a854b11be 0x2d3c7308a030a82 0x6ec227840111b2 0xb6c01083ad00f2)) (q (w 0xb6c01080790c5e 0x8461d687a881c7 0x157c16dca2f08b5 0xd42bc824d0816) (w 0xd1c3118519001a 0x30c461a8be31a66 0x24fc0ce81b51b9e 0x1004071809d09c6))) (q (w 0x15542a58079089e 0x7c0dd802111be 0x110438e801e8883 0x342010c0790042) (w 0x39cc6ee82d70196 0x2aec47684e312d6 0x2aec0dd81ed0752 0x68c0210752)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1917106),(3,1787965338231652358),(5,1188999232510689289),(6,1753174),(11,113811266068650),(15,1884343),(16,14631428279),(17,1982698),(26,1425454),(27,3735528645998027023593271840337698645522653198),(31,8117346603139205382289),(57,62870636635067122243977356),(59,8043618171432042995739),(60,1982682),(61,128655343976476),(65,3813882065134531181969828853543102339344777250),(66,15704932439),(67,128657491460124),(69,824246153520562329),(76,11806425149669892284448),(77,15705260247),(79,129205167022126),(80,2398324455051618361358),(82,120409074057373),(91,118477903405421912725274630),(97,15704997952),(101,8966104026902922125513),(104,133606435053751),(108,8929282597998741119135),(109,31435871731116696058249230),(110,564567458592767445992035500180),(111,7969808679346279465096),(112,1089991520709853338),(113,13893034134),(120,8043618172539943247899),(121,1094496220117393614),(123,601709891971067834701324607552),(124,222849156487367541195838472198),(136,1053962173599563979),(137,747675611052908593),(138,1589806406348177440),(142,129206509420719),(144,1585333595462623264),(145,103366643761295),(146,12322934004626561294410),(147,71032472269866475763007510),(149,37887237359087562859652910133361606792),(150,8117382631936224346265),(152,66497856869826268782346380),(160,124807254859944),(167,86871888822305),(170,1072082975572320985181528924174),(176,1058470169796796585),(177,968374536943952026),(178,842269348257276049),(181,15705260065),(182,79169132437529),(189,14362288217),(191,7932942225441410990144),(194,1053968771272007719),(196,8120901719),(199,14905419600110310195234),(209,1058472920455176367),(213,2292159901028704567934449036312607),(214,8744783628215493673102),(215,133603213631566),(216,128657491476513),(221,13893066935),(225,581900130225930512271197724686),(226,19647110820264355939172366),(227,222109201236019),(229,29233222134314316329596799643072931738253860741142),(230,8634062630275668721692),(236,1089998118585032911),(240,2398328957002448101393),(244,64473683330876377718920003313610309666),(246,8966144561498860150967),(247,1342130966965354539),(248,14698561693),(249,129206509240495),(250,71032878224385271357874344),(252,279800745413397015364444094489),(253,1089985472926007438),(258,788217906391629969),(263,32156202863226290082332680426602597528595008299034),(264,129758144356527),(268,120410953392282),(269,299615645461855750389538013198),(272,277330306866150144393750085666),(273,6899906540717217112215),(275,8043600154838469697559),(282,129206173802666),(292,113262180851790),(296,589388002770738417019819339684221330645021),(298,837753097937174585),(305,19647258394225192691089440),(306,11437373171306787553299),(307,10847144907794660253719),(309,1040455770481967273),(319,8043708259925788049435),(322,10671595665),(323,133605092925618),(324,102816619552880),(326,20106885910746343327347697176067383318),(330,8966135553749580988598),(331,963884131993116827),(332,1916979),(333,1035941171509780551),(334,100617193595030),(336,10604478497),(341,50033617788953),(342,34456821090474779031592966),(343,1026923531458699423),(347,8966176092744169758924),(349,133606367420480),(358,6510901094658763405947325932306449),(362,1058456974986117264),(363,1094503916765306944),(364,1089991520709730447),(365,1661876096759021590),(366,101717040857255),(367,19647258389713345988214801),(377,846820507706706249576388157522),(378,8117414156033902870561),(379,10604183585),(381,100066161795102),(391,247606446115881701997610811420),(397,103915124400186),(398,15705350362),(412,14794739153262386675778),(417,70729023352407690131652624),(420,33615875857147258226051416261281351975910085296162),(421,1504313883555913742),(422,56826586155609843855182518111602655238),(424,10201727009),(425,129206576603281),(426,12027664488512367419398),(427,102266795671609),(428,827042477460455760500823244872),(433,73450914556265487358607560),(434,11806425149670160793647),(439,12214730809),(440,8486430098996811202592),(441,6899870500373311791134),(445,279801350429790208583092281358),(447,1094495120404390089),(449,1094502817254269082),(451,119311039037584),(452,963869287847886937),(453,4929197528786737898674918973161646),(454,34155548960833047976206358),(455,93694961005834405492809743),(457,849263441162063704976221536281),(459,3246987262537337356302),(460,8782530966338704681682979587874833),(461,1486246157188956235),(462,69823878784447326914224270),(466,69520835370989574557130784),(467,16926990841650492131713038),(472,927828392173494287),(473,195611453197918226425913270294),(474,1540297598853333062),(476,13245271208861257801798),(479,130568453148416927244681254),(481,711647913478316047),(482,36574175471417386913234969),(483,133053390700598),(484,12987543773460409483296),(485,16242221242),(486,4169432585602442068000),(487,128657491427352),(488,12618036865563303231567),(502,86871888756769),(510,16241868864),(511,63173938059685388611739663),(512,14631256128),(513,117112015798416),(514,14027440272),(515,1585329197416046624),(516,45639348037428601246072864),(518,129208053096635),(519,155185874911461141000776386106220859359255),(522,12470512453668838203410),(529,36572404390318332344270870),(531,129206509478058),(536,113811198918822),(537,26297162157928485549760526),(539,2028471240184721324206693776793606),(541,11806461178465904492561),(545,129205234262175),(551,15369715898),(554,1094477526070411414),(558,1094503916765896861),(559,86868935319585),(562,1094492921246458006),(567,71633024136651145036038176),(571,102260017848378),(576,2434136767347830231678982132613144),(577,85772107784216),(579,14564376781),(580,11806735945873540644896),(589,31133086873890275574669337),(601,1094503916833038551),(604,247616118703174372530829410332),(606,108207346902780901425987648),(608,1026942225773822109),(610,1094492921246490777),(611,55497419007054343473973257905663180870),(613,824246703410585742),(614,8929264587446643253417),(615,13872496536164535566369),(621,119859250921505),(622,164715609117130538084879452894735014199328),(623,1040455770481934478),(624,194621209395299),(626,15705358563),(627,16242229475),(628,16242262243),(630,119857237172288),(633,4665464273989202817177778569732110),(639,13577839579421807050800),(640,12483125315),(642,15704997955),(644,11437373169657520111647),(645,34155954829757059821068320),(647,127008761389254),(651,32947139713123221101887532),(657,931039717331005828323848421448),(658,297137347494716231541116469282),(659,891425031574052344718489354278),(661,15638003880),(663,123617129618052973334986786),(666,133603280773303),(667,1058442131243597990),(668,40213609284890992586139119821389160479),(669,913673195700732728426086457382),(670,411078048925814595148352666896638757109794),(671,36574175493948582075613232),(680,129204428857486),(683,851283144514666529),(684,34155069322960886986620942),(685,299615645461887276137289482254),(691,931000430673260010152024014902),(692,34155069282443883503075345),(696,38884584370696058699427461822308278304),(697,66196141802109452939427862),(707,1445722007014137888),(708,927827290380279867),(710,837753099548024890),(711,134706416484532),(712,111225640025567413313937456),(713,8043618185727237677083),(723,1837531327244222522),(724,601709891897276354259921199168),(725,34156139261156903793131568),(726,101250895091998261088796686),(734,1751936541212688390),(735,13577312604387119996975),(736,1769950939722170374),(737,14315123789751604543522),(738,2312442300355490579888528234397714),(739,47688082817545139010342545629609435162),(740,1035945575932575886),(741,1842008533760098310),(742,128658229903540),(743,15705006261),(744,269902968972667826779395211308),(745,3514655),(746,3547439),(747,36573843362457421347078166),(749,2203913),(750,23879015370789649801011222),(751,8486470661088459538544),(752,3350797),(754,12322780866295170981919),(755,3514641),(756,3547409),(757,3318037),(758,3350805),(759,1062186707632291951346557526030),(761,3449113),(762,3514649),(763,3547417),(764,14206428078128464511811598),(765,3416349),(766,119857237327965),(770,36574175493948582075686982),(771,8670996655769617293516),(772,14499591230488700059682),(773,14647165183078376472610),(774,16617236411973846406574652797659193350),(775,14499591248083033849922),(776,1783488131715776570),(777,114363102126230),(778,10884029392041627942946),(779,842273197286178931),(781,34155991723241357808361504),(782,3186987),(785,9039999101135031689382),(786,1099004218328170679),(788,3481903),(790,34155991687194967395319822),(793,34456821090472030252523526),(794,129207784308911),(795,1860035030454779974),(796,3449143),(799,3547447),(801,3383611),(809,3547457),(810,4169432583403485921312),(812,3187015),(813,827043686533867342118183862342),(814,3252579),(816,15052993570294320398402),(817,3252585),(821,3187019),(823,118211593429015),(827,3481935),(828,3514703),(833,3394597274163891191830),(836,3514711),(838,129206173704365),(840,1035945575864393792),(845,14508844000472858901004305),(846,1292595221636964384),(848,133056746512539),(850,990894732963119137),(851,14351864157160289329175),(853,1589895470011703334),(855,15839617250),(859,11806208973589243494429),(860,1053968764226060393),(861,3547423),(864,3394561215127013769238),(865,463043377573595008880301309966),(868,1040450275608510671),(872,3383667),(877,34156139261156903793066016),(879,133055269781593),(884,1094500068475076762),(886,133606435152087),(887,133605831123122),(888,24181431311140196295327758),(889,113812742340767),(890,83572547919905),(893,113261912137782),(899,18777373889420711876228171802628988962),(909,14630649915),(916,129207784661167),(918,119859250970657),(919,113260301500449),(943,1040455772025569327),(958,119859251167286),(964,15237276345301798739990),(971,113647513365766309310562358),(972,12215115830),(975,96768432914478),(977,128657491673142),(978,544986136809275417),(979,120410617389210),(982,767592344306962147308412084274),(989,1801504180029521972),(1001,963872582959571002),(1041,122406174417886809864421391),(1042,963870386419859479),(1056,62871558931738411075223692),(1070,1585333595127021600),(1075,1094495120471548102),(1076,130305752522922),(1078,95667176218673),(1079,1094495670428688586),(1080,1504264403250921542),(1081,126454441230369),(1083,102814941667361),(1084,125359158403281),(1085,8523422700980246069390),(1086,113813011112078),(1089,1058459725644046478),(1090,11142342353119804121105),(1091,3383655),(1093,126458200187035),(1094,1058459725644292241),(1095,3383583),(1096,2629919),(1098,126454038577241),(1099,8486186887577791701081),(1100,10470162465),(1101,15369224225),(1102,10201464921),(1103,1945617168411000880),(1104,2941215),(1105,86744892178370621763682336),(1106,3449209),(1107,8080642281021287686286),(1108,14508844018487257410486286),(1109,3088753),(1111,3383599),(1113,1094503917638443206),(1115,1026940026482163865),(1117,1616854393935183942),(1118,511822898926746058105587992600947309428764),(1119,36574175471417936736157721),(1120,4464634531778367258656),(1122,69823878775441777262977166),(1123,13872496542763753201751),(1125,1026937277300465809),(1128,36573843430029008950460454),(1129,1441255788969918496),(1130,126453501706321),(1131,86871082934302),(1132,14631256184),(1133,8966176092743230144678),(1134,33853022344527157685223464),(1135,14631256176),(1136,126458468450406),(1137,3481959),(1138,1058466873409683663),(1139,12617998514),(1140,269902968788123804504984715298),(1141,1058448728514674830),(1142,1058471271926030543),(1143,11142297321521979711530),(1144,100065759207481),(1145,14631256171),(1147,1094478076094898346),(1148,188030850195478),(1150,85769423659067),(1152,1058448728716075162),(1155,123615100291544634567647238),(1157,1103512213384478890),(1158,124523824041323385426673696),(1159,8486213898727913283599),(1160,968374535870169230),(1161,11437526296992653131814),(1162,13577348635934796931113),(1163,120410080534685),(1165,103916332564659),(1166,1089991520709853371),(1167,14508844018487257410519054),(1168,1288059732078305294),(1169,102266998014131),(1170,127008761110703),(1171,19647258394216945615552526),(1176,1094503917571096746),(1177,3514721),(1178,2892097),(1179,3394561233270834855965),(1180,51684530623402246461054990),(1181,157786093256736),(1183,1094503917570941109),(1184,1040449725382910154),(1185,120410416455834),(1186,102815746203675),(1188,3383607),(1189,36574286084320138514333728),(1190,2629943),(1191,19647073926779507122053142),(1192,2810167),(1193,1062978719843836079),(1194,3449175),(1195,2810143),(1196,26599578080272879938953242),(1197,3383639),(1198,3088727),(1199,2547999),(1201,1292563332980850710),(1202,26599578134329822517215302),(1204,1040432131183337622),(1205,125359158419656),(1206,117659958714422),(1209,113810192195738),(1210,113812004143263),(1211,963869287847886934),(1212,14315123807345938333762),(1217,16309330098),(1218,1589797059895279630),(1219,3394597262067920928800),(1220,87420771614784),(1221,96217939001494),(1222,102816082550934),(1223,1062978718233223343),(1224,932341340804694166),(1225,1094504467595583658),(1226,19647258394225192422604814),(1227,3383631),(1228,4169360520860974448654),(1229,968388282987126926),(1230,2941271),(1231,2744607),(1233,15705260218),(1235,129205167079583),(1236,8929061901823307538601),(1237,1040432130981970062),(1239,8929061886975671803965),(1241,13208413754460270542886),(1242,19647110820264355939139598),(1243,1094495120403980438),(1244,1292580927314640918),(1246,14508844000472858901004302),(1247,3481969),(1248,23879015370781403396653070),(1250,14295900304),(1251,129206576603295),(1253,792727553399988360),(1254,968361341596418201),(1255,8486484158686758821927),(1257,103366643761203),(1258,767579650770084912868771586086),(1259,1544801199621603384),(1260,113808983597127),(1261,279794095989347741577211330592),(1265,13872496542212319518776),(1266,6862832853051513225232),(1267,1693419988129865753),(1269,128649974456375),(1270,19647258394225192691040270),(1271,4665484102188652763256395961466894),(1272,581900734135753303782763856023),(1273,990912328639144095),(1275,13872496542762075086873),(1276,87421509361679),(1277,13208332681418425950255),(1278,1400676665629884454),(1279,15772434587),(1280,1058466322848465038),(1281,15772434575),(1283,36572404367797585294180384),(1284,96718529974000387191210001),(1285,13577348635934461386769),(1286,13872496541113814548536),(1288,1058448728581857422),(1289,120960977600719),(1291,1026941125658230984),(1292,12322933991431280402446),(1293,1445686270402904086),(1294,19647258430258388293386262),(1295,297137347494756763937762803746),(1296,96218677321870),(1297,8412710713539755106449),(1298,1058466323049865370),(1299,1693481561116835896),(1302,79169199677487),(1304,12617969311017995788313),(1305,972895730905194646),(1306,1094495120404332698),(1307,3449191),(1308,1040449725315760270),(1310,8412710711340798976150),(1311,99517681959056),(1312,819740898450939932),(1314,3023159),(1315,129204361674911),(1316,34154552733070276633559054),(1317,1035928531555958934),(1318,1094477526137757862),(1319,87971601793169),(1320,1042418959786412277015595376678),(1321,1094477526070509718),(1322,1094477526070542490),(1323,119311374598343),(1324,1585329197147226129),(1325,4169450606598893985824),(1326,1094495120471548054),(1329,1058466322915647686),(1331,118211594494102),(1332,6715263390866586460175),(1333,7600878300365559554063),(1334,71946493708433412669367604883407241247),(1335,601708682971479263127449272524),(1338,7896026206101379940494),(1339,1035930730847658126),(1340,120410617782426),(1342,127007620407462),(1343,14765744338),(1344,16926990841650492131688462),(1345,1058470167984726170),(1347,4169378540207890579470),(1349,3247018814125625311254),(1352,10551803340134145040406),(1354,986403780672577695),(1355,13960339611),(1356,851283146058317978),(1357,129207784661197),(1358,129207784562893),(1359,716156463458951214),(1360,36573843362462369485094944),(1362,1914091971287842864),(1364,1099011914909311159),(1365,7626485626920758319577906935300162),(1366,102816485294234),(1367,3246987288378746650656),(1368,102815746965565),(1369,100953866267494516076961806),(1370,26296202859679909463449626),(1371,3246987262537337356310),(1372,1657386792527921231),(1373,15772459210),(1375,819754099772031030),(1377,119859250970654),(1378,1035927977369919527),(1379,1585333594590093344),(1381,8486322008206566809616),(1382,279794095952431733781381193750),(1383,4169450606598625550368),(1384,1982621),(1386,8560329705972183711912),(1388,133605830910133),(1390,4169450606598021529670),(1392,65289816399338940839149704),(1393,113813011087519),(1394,10551929453568162258970),(1395,299615645461891771489036132384),(1396,13577312604387052888111),(1397,12215058489),(1398,120409073991837),(1400,10551893412126692392977),(1401,289712427268365160154757873716),(1402,13208413754460270772294),(1404,128657491476510),(1406,1089973376687325334),(1408,500915750973232424705161973518060919259202),(1409,4464634540574997348384),(1410,1040457423172321486),(1412,184174372323360),(1413,3394561240968422752270),(1414,414374601393692689),(1415,106397794961000157212311566),(1416,120410617757883),(1417,11437373169657520209951),(1418,130307833036971),(1421,127000640020519),(1422,1058449279075868826),(1426,990912328102273183),(1427,120960977617099),(1428,113813011087535),(1431,34155991687204313848217632),(1433,102815075917981),(1434,8929215044004330766538),(1435,13825089600),(1436,113811198918825),(1437,127558852821031),(1439,968376734893449369),(1440,2744641),(1442,1099011915513651410),(1443,1094504467595583690),(1444,119857371365409),(1445,133605831139541),(1447,133605830877365),(1449,8296332496021207130562548075782162),(1451,1035927981598785678),(1453,1544783056068943903),(1455,113259361976353),(1456,34155401386895302713409567),(1457,85769423691809),(1458,8523422704279586791623),(1460,1053921484755968033),(1461,128653464518689),(1462,129207382007995),(1464,1058466322512830634),(1465,129207314636970),(1466,15772377275),(1467,264949394984034486422730194972),(1468,96720965439677298989531168),(1470,129207382007967),(1471,127008761258150),(1472,36574175471422335722389542),(1474,10551785325185745502233),(1475,130306826453197),(1476,8080642294215360282803),(1478,986391685037899935),(1479,1040428282691272873),(1480,10551947455322220896270),(1481,13097638680886774136866),(1482,391856603189739542),(1483,133053390503966),(1484,1585329197415661585),(1485,69823878784447326914666650),(1486,13825605713),(1487,120406858768467),(1488,1589832798117167152),(1492,1002758937318736161087940681743),(1494,1103503417291391130),(1495,571996609764109550677863374870),(1497,123616834470152191827386402),(1498,10551929453568162258958),(1499,15772377298),(1500,571996609764109550677930729494),(1501,8966144560948835467414),(1505,2398346975798534291481),(1506,103366643802266),(1507,8412701699742960402574),(1508,1094498968359354550),(1509,96218408771726),(1510,1035946125889749142),(1511,1094498968963571890),(1512,71946493676246668789299004826024402958),(1513,1089973926376104090),(1514,1040432681274695830),(1515,981851246267523162),(1516,1040455772025569454),(1519,11806208973588706598929),(1520,1040450824424702118),(1522,120407261962382),(1523,8523422700980582056135),(1524,8523413693780991590574),(1525,119860592590929),(1527,11031603344631304355874),(1528,1040450275608486038),(1529,1044962121573064870),(1532,1040450275608436886),(1534,127008962429102),(1536,1589801458478759958),(1537,87421510402063),(1538,126458401571015),(1539,129207784546474),(1541,10201276503),(1542,13577312602188029493265),(1543,12617969311018801094687),(1544,10604380193),(1545,837756402579406875),(1546,26296202859679909463449614),(1547,1504264403250921486),(1548,927828388952268815),(1549,1089970077414260850),(1551,96768768688283),(1554,6899915550115629490349),(1556,810742502202261534),(1557,98967590600768),(1558,4464634533977927385120),(1559,1040455773099507878),(1560,1094503917571063974),(1561,15705260096),(1562,1094503917638443174),(1564,101716571013289),(1568,129207784399021),(1569,129207784300717),(1570,842269349196808334),(1572,26296534923593984359268377),(1573,102264782659642),(1574,85772108242972),(1575,119856968712281),(1576,129207784521915),(1578,103366643630223),(1579,103366643679391),(1583,16926990787607296603275286),(1584,1058470170803527855),(1585,7969961829223346978968),(1586,102816149790865),(1587,10551893420373096783894),(1588,15772377245),(1589,13577348635934797389872),(1592,990912328639144093),(1594,14362542169),(1595,255041945181199821217651351566),(1596,711652312129151006),(1597,963883580156223566),(1598,15772377231),(1599,11812593830),(1602,1058472916629209118),(1605,31133086873890827477975062),(1606,8670996655768945770638),(1607,113260301525022),(1608,85766202204185),(1609,11812593819),(1610,127008760987814),(1613,824246703410593945),(1615,98967590600824),(1616,1058472370632253582),(1617,8634098664021563957402),(1618,1058449279075877039),(1622,8412557571359201657000),(1624,13872496542763753201720),(1625,1099011914909573335),(1627,120410080764061),(1628,129207314825403),(1630,15369650290),(1632,8412710711340798935190),(1633,1040432130981970075),(1634,128657491869774),(1636,711647909250457630),(1637,23878683284360327426474001),(1638,1040432681274720431),(1640,8523413693231168676009),(1642,4464580488031405129753),(1643,8375664084311025746090),(1644,102816485359770),(1645,133605361377451),(1647,927840490828922958),(1648,8486430115490425069607),(1650,8929151952371149299727),(1651,15704998003),(1652,118208171548817),(1653,8486186877128538316823),(1654,69518842685763405895426071),(1655,1035926881885814886),(1656,1035927977906790439),(1658,819734301381173264),(1661,11806425149670160719904),(1662,5313130711024602046502),(1663,23878056036510077672480790),(1664,2398328957001978265617),(1666,9664077871),(1671,1445717608699125792),(1672,824246703410585745),(1673,927820692370874383),(1674,36574175471424535349559328),(1675,819741997962543137),(1677,91281500151093737711550502),(1678,96722588789153246367678496),(1681,981870488190181403),(1683,34155548960842945191600160),(1684,15938405764483546472462),(1686,15052993575241854238749),(1687,114363102445713),(1688,747805852612901954708832616486),(1689,127005875372207),(1690,1855545174051389472),(1691,12322785372643577421855),(1694,1585381973705629727),(1695,1072111387911702669827462397966),(1696,8043744286519219970071),(1697,26296534905579585715617823),(1705,7674566196924947480712),(1706,1040455773099507751),(1707,12987327533606542688288),(1709,106691651544554202632413198),(1711,19647258430245742634549270),(1712,13872496536164938293303),(1713,15705260144),(1715,927841584031473721),(1716,6715425585332478287929),(1718,65288783422209257534333078),(1719,34155401386880458299793430),(1720,411078048925822023393198867443441444667426),(1721,12483190848),(1722,1026919682966642856),(1727,128656686399566),(1730,409871548636438542),(1731,15704998008),(1732,128655343992862),(1733,7600896314764337471503),(1734,15705260152),(1736,128658297274470),(1737,13873000948669052624951),(1738,128655344189494),(1740,1058466322848464911),(1741,1288061931101593622),(1742,129207314407581),(1744,10604445729),(1745,86871619674145),(1748,98967590600816),(1751,1035894442332856384),(1752,1585380328733376544),(1753,86871620321313),(1754,8043708236831480209423),(1755,91281943089141334170525734),(1756,15704998000),(1757,128658297012326),(1758,8154384211972057055372),(1760,8966158069548157657238),(1761,119860593377358),(1762,16241279009),(1763,1950076232918024206),(1766,10588822942266880737311),(1768,810742502202245148),(1770,120407261962385),(1773,981870490338172944),(1774,1058466323519627465),(1775,1058466322848006215),(1776,102264246001680),(1777,73148683047312037197529166),(1778,102264782872600),(1780,128655343943704),(1781,119859250855952),(1782,1026919682966651047),(1783,100949475365900790123339790),(1785,1040455771018879144),(1787,12483190896),(1788,16241868912),(1789,14362214489),(1790,12483231859),(1791,62129454243904),(1792,117660227149882),(1794,13208765039629923311714),(1796,1094495120404119727),(1797,129204428857489),(1801,102264782405665),(1803,12282355879),(1807,26297162157915291007500302),(1809,12550791325),(1810,1094500066327453871),(1811,1400667868462891030),(1812,1360182748199043086),(1813,819738700904136727),(1814,31133086873890827478319136),(1817,193528878202912),(1818,2398324453952576544793),(1819,34155991687204313848209440),(1820,113261912113209),(1821,13577312604387119996945),(1823,85769960300575),(1826,91278068836016347458822161),(1827,7464674484083645453358037196857361),(1828,100953829121806994521063503),(1830,2312442301262406305528384630046738),(1831,96722736381154319414001696),(1832,1585329197147611168),(1833,8296213649545309759541139105619982),(1835,981886980864598043),(1836,96722994613019821327376416),(1837,11142342363015744405542),(1838,1072087206259336866963938205728),(1839,599232802117798418224710410263),(1843,23878683279857277890461727),(1844,34155069282443334821085215),(1845,279794096099992167325771186190),(1848,120409074000029),(1849,1058466322848489614),(1853,1058448728514699406),(1854,102815747006621),(1855,16241279004),(1856,54103894832584708849975328)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11061d48c7d1471 0x37e420582db0b7d 0x152c01a8347142e 0xa5c5008e7307d2) (w 0x3840138a970d42 0xff42738441001a 0xea455d88ed01a2 0x84071809d0376)) (q (w 0xd7453e83de81a3 0xac40f6896b003e 0x401080e30756 0x9bc2e680d10046) (w 0x6ec06880230002 0x3460318a768043 0xa840b78c9b0905 0x9343cf40e3829a))) (q (q (w 0x64c51f41bb8482 0x41c55682ae83db 0x9c403c42db83fa 0xc4c17e88e7021a) (w 0x3744346808686bb 0x9c649823f03a6 0xff60fe802f021a 0x7f42a2802b1cf5)) (q (w 0x8fc0cf8a068883 0xac3a081bb088b 0x21c01184a704e6 0x7f418082610eb6) (w 0x16c42d98dd10882 0xd741fe82fd062e 0x1d440fe82db0542 0x8ec2aa8dec86bb)))) (q (q (q (w 0xebc63e8545047e 0x1d442d2807b0e9a 0x1ea1fec35d0e86 0xd741fe84418402) (w 0x11061ae844087fb 0xebc498801f0379 0x1ec3ac874d0a6e 0x65c220859f0b4a)) (q (w 0xd743a183fd0326 0x1d4c1a7853e86bb 0x1524498854b09b2 0x1bb41d7874b0a8a) (w 0x167c2d287590e9a 0xff63ad874300f6 0x1e42b181a70a75 0x7c206851b0e82))) (q (q (w 0x1106126875b0ea6 0x114e4c988691261 0x11042298b7300f1 0x396c6aa87528883) (w 0x22bc20e857711de 0x16cc324853314fe 0x290417e83230b56 0x8c139810d0e82)) (q (w 0x11043aa8001010e 0x9341f883d307fa 0x1c5a220c35d006a 0xa840b788991a22) (w 0x5dc626453b829a 0x24cc39d84d7149e 0x332c328804f0dee 0x9340718cfb13da))))) (q (q (q (q (w 0xd4220802d03ce 0x135a071c3f106ba 0x51c0a68177189a 0x13c023873b0dee) (w 0x194445789330456 0x38c52083230c92 0x11040f38029005a 0xfc41ae8035049a)) (q (w 0x11ec5bb851681c7 0x2ba426b82130782 0x193c32889bf1266 0x349c71b83290a3e) (w 0x16943a1435d849a 0x22646ea8c570e9a 0x1d3c1ae814d0542 0x38c181875b0e8e))) (q (q (w 0x5dc37b435d9482 0x104023873b0996 0x119c1a383d91a6e 0x11cc626800d017a) (w 0x14f21ecc75b08d6 0xb3c109830f05ca 0x194c4df832915d2 0x3944290869f0d32)) (q (w 0x22bc4cb83d90c36 0x7c27e853b121a 0x1cf43a7835d053e 0xfc412680e30eb6) (w 0x984013844486bb 0xb6c47382fd0542 0xb6e3ad875103fa 0xf6603d820107f9)))) (q (q (q (w 0x1cfc3a0830305b6 0x1ea16dc0e306ba 0x96437b8c651c16 0xd7439f82db0482) (w 0x7f46618bc485b7 0x6dc63f824107b2 0x1cfc0718303003e 0x38e3a282db06ba)) (q (w 0xb6e1d583ad010d 0xa8413081a713b5 0x34422188e7006a 0x151422985b10ea6) (w 0x1e42d287430406 0x29043a0874d010e 0x1d2416d80210e8a 0xa84237408781c6))) (q (q (w 0x4241f485450376 0x31f45e383e3005a 0x843a28a410ea2 0x21c071874905b6) (w 0x2f1c2d98c548377 0x6ec03d810d094e 0x1d243a882db010e 0x10ca043c75701c6)) (q (w 0x3252071c3470082 0x14aa0ddc51103c6 0x1d320f1c39103ca 0xe3c5da41e58b4a) (w 0x194c35d863f0652 0xb6c3458c0e85b7 0xd76687809885b7 0x12945e48bad1965)))))) (q (q (q (q (q (w 0x14c0a1438f883a 0x11845e4439181f6 0x7f454c43d997b2 0x23121fecbc5055e) (w 0x4c2220c4f500c2 0xe42098c2751236 0x6dc617439182ea 0x1041198ab2888b)) (q (w 0x11be18c88f68467 0x14460118a2500f1 0x221448f85ef0c55 0x2e62290c043049e) (w 0x1762295c24f130a 0x4244b9453b8b82 0x13a402b8a008a7b 0x11cc41681d906c2))) (q (q (w 0x284c40e41d990ca 0x394425583e90adb 0x24cc26985ab89ae 0x5bc3d780990ca2) (w 0x218423f87f705a6 0x28c63345b38e6e 0x1e42d988648bb3 0x6ac25585388b67)) (q (w 0x212c405879307e2 0x14e63d787f7049a 0x18660118b6d00f1 0x18641a9884d1445) (w 0x14e440e80790046 0x228c72f8d9a8c33 0x39ac16381d90082 0x23b4076886509ce)))) (q (q (q (w 0x37143d7884d0fc2 0x1f2403c80230fee 0x186429c881d0042 0x11cc22c41d99cfe) (w 0x12ac5854539869e 0x186625484a5072a 0xe5434a8e330945 0x3a409c86f1111e)) (q (w 0x764430462f8c32 0x12e4105852083b3 0xdec21783c10a2e 0xfec52c8b990b7e) (w 0x1b3c43080430496 0x202c3c983990d3e 0x1fdc6e287af1096 0x122c29681d90e26))) (q (q (w 0x1e2021c0790046 0x5dc6ea41d98916 0xe6602187790b66 0x51430c80bb0841) (w 0x1d641668bde8843 0x108408580ff0fc2 0x14f440e8ce50806 0x3714064884b1016)) (q (w 0xfa402187790b66 0x20ec1cc87130496 0x100e3d787f703b2 0x76441d83990809) (w 0xc0c22189ae880b 0x108602187790fee 0x2cd4020813f10f5 0x79c25589ed094e))))) (q (q (q (q (w 0x15042a284d509ce 0x1b6c328854b1266 0x21844e2842119f6 0x213420280230752) (w 0x1c4c12583e91b8a 0x1fdc0ec883b0732 0x1de420181730f5e 0x15b209fc5b30086)) (q (w 0x10bc1bc84b9059a 0x158c52c83c10956 0x21841fd86db1732 0x193c32889bf1266) (w 0xe64389824b064e 0x212c40580790916 0x37142d980c90f5e 0x174209fc13f0fee))) (q (q (w 0x16fc2b1842f0426 0x1a7c3678b9914b2 0x26ba0ecc3fb0496 0x339469f440395a2) (w 0x16cc72c80b90042 0x92c02187791b8a 0x194c3d787f70e26 0x202c296886103b2)) (q (w 0xe64389813f1b8a 0x1e401187af0fee 0x4fe48688648087 0x2c720eccb1d0fc1) (w 0x1e4201824b821a 0xe6602187f70606 0x1fda202c3bd11d1 0xb2c1534421864e)))) (q (q (q (w 0x11e623c8a308a43 0x10403281390ef1 0x397c09b453d8086 0x14f40fd456d8a7a) (w 0x24dc1f483f1103a 0x12ac26187590b8e 0xb84425880b0f26 0x14f603c87f710c2)) (q (w 0x2420fdc05d03f5 0x8542f6811f00fa 0x394428b8d2d08fe 0x19442fd8933158e) (w 0x1b6c17784b50c96 0x1d644d78937064e 0x202c486864315a2 0x9ec3fb88611096))) (q (q (w 0x24617088650a5a 0x10c0fd881d07e2 0x20b208fc2e110c2 0x102c20b82c709ba) (w 0x232c47287c90732 0xfa4048881d0042 0x1e4432853d023e 0x1fdc426884b1016)) (q (w 0x97c60d802304f6 0xebc03c40918482 0x85c10f80230a8a 0x10fc53f40918122) (w 0xc7c2a585bb0b1e 0x64c1cc8ad10db6 0x21843fb80790322 0x1c4c120886107f6))))))) (q (q (q (q (q (q (w 0x14f4170804304ba 0x24601180910482 0x10c01182e703b1 0x306a08fc30301d2) (w 0x766021825b04ba 0x7a0fdc28f12d1 0xe6c1ac427b9a66 0x2c044bc86590cd6)) (q (w 0x1354563847b096e 0x265c4df893309ae 0xfc4324864f0ca2 0xb1c13d87c8851f) (w 0x9ee6e280430d6e 0x207402181f30045 0x1d64432827b051e 0x212c40587e115a2))) (q (q (w 0x122c011852d1b8a 0x7ce22687f700f2 0x103213dc02104ed 0x24041488277036e) (w 0x32940ff8c1f046e 0x10c011807903e6 0x142c42b41f390c2 0x1f240108d33103a)) (q (w 0x212c40584dd058e 0x378a13bcdc50086 0x37140908e510956 0x10a177c0790046) (w 0x385c3e4431f9926 0x10435b823d058e 0xe5434f8a870ca6 0x12a4177881d0956)))) (q (q (q (w 0x9dc2058511094a 0xc7c02180791b8a 0x2b443ac84030fc2 0x16ac090427790ca) (w 0xb3c19286511266 0x219436f886104ee 0x1fdc03c8dc50806 0x284213bc1f3105a)) (q (w 0x1e40f9827705b2 0x21820f9c0430046 0xc4c0ec427787e2 0x64c12f41d983e6) (w 0xd2c4c742d9843a 0x1b6c09f854b132e 0x306c73d87f70082 0x8c6e2804305b2))) (q (q (w 0x76410e83030482 0x4fe43081f304ee 0x434480829104f5 0x8c03c813f103a) (w 0x8c021824b0086 0x3714210413f80f2 0x21820ecc1f30482 0x24cc26b8473051e)) (q (w 0x47c0ec824b8ca2 0x14b46e2884b1016 0x1d6403c848b0046 0x47e13b886515a2) (w 0x3714425880b0495 0x1e424580230a5a 0x9dc4328ad10eb2 0x76417280908497))))) (q (q (q (q (w 0x1f840f98dc5023e 0x108208fc24b027e 0x139c2b6888f0c92 0x2440f382e50a92) (w 0x7cc1208dc501da 0x4fc56887590fc2 0x1f2403c80230752 0x24608f881d0042)) (q (w 0x1de403281091919 0x1e408f881d0122 0x10e021884d0046 0x1a5422c89d909ad) (w 0x246300888f12aa 0x47e0ef81d30a29 0x5fa09fc21d19ad 0x4fc17c417f820e))) (q (q (w 0x4fe0db8237199a 0x1fbc0ed8c251959 0x7660ff81b7046e 0xfd4578899f1c91) (w 0x27c418c870107da 0x2741118b1d00aa 0x1f9c3b281d917aa 0x23ac3f7843100be)) (q (w 0x7660ff87f5036e 0x764480813f13fd 0xb5411b41d983fe 0x1546668c39036e) (w 0x8ca0f9c9ab0056 0x7ca119cc0d0a32 0x65c29b41f38402 0x7cc0db89a904f2)))) (q (q (q (w 0x30ac10f8992832f 0x9bc69981df1aea 0x7cc0db87ef186a 0x1e6c69981d9032e) (w 0x6dc2668c94832f 0x7f43cd819709d2 0x9ac6f941d98f36 0x1e6c0ec819709d2)) (q (w 0x7ce699879a83b3 0x97c10e88f70185 0x7640cb823103b6 0x30a0f9c1f30f36) (w 0x6dc0f9821f949a 0x7ce0ec81970f36 0x65c12f81db043d 0x8f44d5821703b2))) (q (q (w 0x7ce3cd81b703e6 0x974615826f0001 0x7640cb879b04b6 0x1e6c0db8c7f03e6) (w 0x7666188042832f 0x7ce25684af12f1 0x1bd46d182850905 0x87e5e78042842f)) (q (w 0x8c637e80450f71 0x5763bd815d0e29 0x92e39a80a70f8d 0x9be52c8ddb09a5) (w 0x68428481c90459 0x180c31486010c72 0x189c4aa834c8393 0x1c4402384f284ef)))))) (q (q (q (q (q (w 0x10a13cc3d30f8e 0xe5449c42918afe 0x206a16ac5410a86 0x1146f7427984f2) (w 0xd840178b2885b3 0x22418685c485df 0xc9c16182bf0822 0x19243fc82a908b6)) (q (w 0x1804447863912aa 0xd1c0598ae518be 0x8fc1f387cb033e 0x20bc71f883d0eb6) (w 0x404031802f052e 0x41c177877b021a 0xb840748795109e 0x217a044cc1f0482))) (q (q (w 0x10c273859b18c2 0xf4c01780d1035e 0x87400b40898112 0x2ce455682fd193e) (w 0x309464f40178112 0x8ca044c29d17aa 0x4ec30189bf0cee 0x218c1fa8089013a)) (q (w 0x56c120804104da 0x17c3bd80550e2a 0x327a044c225032e 0x28d46c6421d862e) (w 0x2cc2a5882f131e 0x56c1fa85690db6 0x90438a87f910c6 0x8fc11b80550056)))) (q (q (q (w 0xbf41818017103e 0x214455682af0ef6 0x3632119ca550f96 0x2745e6857702c2) (w 0x258c5784161802e 0x20bc51a816084db 0x207c0ad826d0166 0xabc3bd830104c2)) (q (w 0x67c3e58851155a 0x319438a823b0056 0x8cc52a81bd03a6 0x1e40adc7f9002e) (w 0x584394802282c3 0xbf20adc15b09ce 0x327a0b0caad043a 0x7fc5568e7b188a))) (q (q (w 0x5860ff8160843b 0x77c61a808917a5 0x8740b08b8f0366 0x5c40f815b0602) (w 0x2c4200bc02703fe 0x5c011841d0056 0x58600b80228113 0x15a416c83491431)) (q (w 0x19dc43183f504b2 0x180c16182bf137e 0x1f2c0598bb5182a 0x1e54000826104e6) (w 0x2244178161103e 0x15438a815d0ff2 0x17c3bd80170082 0x22603180171b1a))))) (q (q (q (q (w 0x1c8a0aec8a10a0d 0x1ae442d4161842e 0x8ce25e87f4843b 0x1dea11dc9930085) (w 0x1074021426d98f2 0x9c61388042852f 0x10a14ec57b0085 0x15f402142d98af2)) (q (w 0xc7e271804285df 0x10a1a4c56509d1 0x162c021434b8aee 0xfd620c80428733) (w 0x1092201c41b0085 0x15d4021440d8aca 0x9ce13980428823 0x139a20cca350085))) (q (q (w 0x294c021441b8aca 0x10865a58042883b 0x10a212c8b30085 0x1bbc021443f898a) (w 0x12de5a380428907 0x10a25ec8670085 0xa5402140cb8196 0x13162b28afc852b)) (q (w 0x10a266c56517a5 0x32cc021436386c6 0x139e374804289c7 0x10a274caa90085) (w 0x336c02144f39792 0xe0e1c180428a23 0x10a1bfc37f0085 0x2b6402145159776)))) (q (q (q (w 0x14f649f80428a6f 0x10a2b4cb4f0085 0x188c021456d9262 0x15de6e080428aeb) (w 0x10a2bccb450085 0xa1c021457b936e 0x15f62b28b96850f 0x10a2bfce250085)) (q (w 0x159436f458b9c12 0x16ae2b2891c8b1f 0x10a079c0f30085 0x14d402145b390de) (w 0x16fe53780428a6b 0x3622e3ca510085 0x295402140d98aca 0x17b661a80428ba3))) (q (q (w 0x10a1c5c38b0085 0x115402141af835e 0x1e62b2807888ab 0x10a011c5650045) (w 0x159407046199306 0x12ce259804281c3 0x2b421e3c565078d 0x117402146238aca)) (q (w 0xf2e2b283ca88bb 0x10a2d4c5a90085 0x11bc021445388a6 0xade15b804288df) (w 0x10a16bc2d70085 0xf6402142bb8576 0x18c652e804287b3 0x10a232c4650085)))))))) (q (q (q (q (q (q (q (w 0x3dc021438f871e 0x9ee2b2827a81ef 0x38a2021c8db0085 0x33d4380456590da) (w 0x1df416388d88c83 0x191610588ee8c87 0x5b2323c8fd0fbd 0x32f41fe416d82de)) (q (w 0x41c0b184cd052e 0x26c2298b5687fb 0x17c0fe84cd07fa 0x6720b1c10702c6) (w 0x2d5a1fec25d04b6 0x20f2325c05f0402 0x235c2b0465788e6 0x287c2af46598eee))) (q (q (w 0xfe4383465f8ac2 0x85e0b782168ccf 0xd2334c3f1155d 0x147c28b466b9c9e) (w 0xc9c2b18561061a 0x1e6468b87b48a3f 0xd0422480dc8ce7 0xd062c0859481bb)) (q (w 0x11263fc81690eb5 0x19f620081711bd5 0x19fe3e681690e85 0xa9c04082810b89) (w 0xfdc26840818546 0xa9413382a28d0b 0x1a365f38bd884cf 0x5b21c0c38117c1)))) (q (q (q (w 0x36840b6c161050a 0x5840b78c908d1f 0x1542347c68f0d27 0x15460c981b900be) (w 0x1a863f881690ea5 0x5fc2e885ab00f1 0x15b415d417f820e 0x41c014802b0c2e)) (q (w 0x1a8e015802902fe 0x1fc40d38dff19f9 0xa40bf87b50d46 0x26243cd80530056) (w 0x43414a417f80be 0x1a8c288838e8d47 0xa5c59385b2871f 0x1ab63e0896b0d47))) (q (q (w 0x330424287990181 0xa5c35186ad0676 0x1b043b0433b8f82 0x3a454b810907d2) (w 0x19cc36484e5144a 0x1a8c255838f052e 0x121619d8631013a 0x2a4444786951aad)) (q (w 0x11743d987610e82 0x12ac3398cb90212 0x1ee4318809d0d46 0x121614b833b090a) (w 0x121624283af0831 0x1f042428b6509c9 0xcec25e86a3071e 0x1a544b686368677))))) (q (q (q (q (w 0xcdc1db8415080e 0x2d4c33886810736 0x19cc3db877f10e2 0x14b419d800d0916) (w 0x25b4728433787e2 0x19cc19b89970d2a 0x10ac1e843378676 0x2ac19b87c6871f)) (q (w 0x16ea19bc33b001a 0x15e414e849d1236 0x2c0c2a58581096e 0x1f1c3e583f1159e) (w 0x146418f84510ce6 0x341a787c3084a 0xcde19b83470676 0x84c0e78283061d))) (q (q (w 0x2ba404c8cfb0c36 0x26fc34f865307e2 0x1332187ce510d32 0xaf4194439b820e) (w 0x291c1a443b797aa 0x30ba20ac1b7124a 0xe6a032c4df00ca 0xc921cdc035082a)) (q (w 0x10ae2c38415858e 0x1892228c20b03dd 0x1502242c4fb09ea 0x127627c84f50752) (w 0x35a40d3834f1701 0x1f0467788510712 0x138c274897706c6 0x30ac27b84fb067e)))) (q (q (q (w 0xd40cc819b032a 0x205427c84f512a6 0x19ec69b44cd893a 0x13ac44d8c2914da) (w 0x65461588030f1a 0xd3c06c81990336 0x13d44a9803519de 0x25dc24e881509f2)) (q (w 0x2c140ca819b0332 0x13d44a98035049a 0x66c0ca8c2b09f2 0x127440a83f10332) (w 0x1dc206cc849099a 0xb54020804f114e 0x13d44a98035049a 0x66c0ca8c2b09f2))) (q (q (w 0x127440a83f10332 0x23bc2ea83be85ab 0x21446b481e70a36 0x2ff467781a70a86) (w 0x133406c82d50f82 0x13d44a98035049a 0x66c0ca8c2b09f2 0x1d4206cc8490332)) (q (w 0x5a444d8395122e 0x33bc1a7850b12ca 0x8440a836307e2 0x25dc1c4840b04ea) (w 0xf2c2718619197a 0x13ec19f84f501b2 0x66c0ca8c2b09ee 0x226a06cc8490332)))))) (q (q (q (q (q (w 0x281c178814d18ae 0x9340d388510a86 0x2ff4130803519de 0x121430c89530f82) (w 0x13d406c8079089e 0x66c0ca8c2b09f2 0x264206cc8490332 0x1dc440a80350216)) (q (w 0x2c4c1e8809d034e 0x18fc4ad82a50546 0x146c2cc86e70dba 0x30ac4288d690712) (w 0x6540cd819912ee 0x9844248cef0f82 0x66418e84e30002 0x13a465e840b032a))) (q (q (w 0x173427a84fb0046 0x20216ac19b01b2 0x6340c589491676 0x10544a584dd0c92) (w 0xc0c18d875102d2 0x200c3c684f709d6 0x102c4bb88450b46 0x214416a87c1197a)) (q (w 0x17342748c2b1ad2 0x8c271819b0712 0x13d406c831d09f6 0x2b52040c1950332) (w 0x2042dd849f178a 0x173465e84e905aa 0x66c06c831d0046 0x13dc27d819509ea)))) (q (q (q (w 0xfec71d408189f2 0x62e02b8c1081b3 0xf820c6c9d708ad 0x65604080571196) (w 0x214c0d3824f0d35 0x66642d87c50e1e 0x31a0cdcb5b08ad 0x232c69742d58042)) (q (w 0x20416a83f508c2 0x180c5528ac485e3 0x1040c5813b137a 0x69c28d862c8637) (w 0x1d843b987770ef6 0x152c68280410636 0xf7c2a2803507d2 0xc6e1d680630052))) (q (q (w 0xc760d1831f17b1 0xc74178809d0635 0xbc601082d508c2 0x118417883ad07cd) (w 0x1962178c07905aa 0x1aec4df813b1992 0xfb426a869f0d32 0x1514255854b0986)) (q (w 0x9c0148035094e 0x280402083a9023a 0x298c4658a6307d2 0x118404e82f1082e) (w 0xa5a08ec08105aa 0x26c08e82d50046 0xd1208ec11d05aa 0x6541d080251082))))) (q (q (q (q (w 0x65604088cb00ae 0xbf46c683030845 0x1e8c4d18c3304c2 0xbc010809d0002) (w 0xb561d583ad0062 0x4740308081178e 0x118422d800c85e3 0xc6e205809d068e)) (q (w 0xbc608e810905e1 0xa946c682c71865 0x27400087a304c2 0xc6c345863f05e2) (w 0x6e464a431d8042 0x120c62882750326 0x6e62b6831f0402 0x107c19e8367063a))) (q (q (w 0xb540108461081a 0x47416a8ae305e2 0xbc6344831a85ab 0x8406284610de5) (w 0xc7608e82d5029a 0x268a19fc14d0de5 0xd9c1ee81b912ea 0x103420f833d067e)) (q (w 0x47418e80bb029a 0x2f920dcc02105aa 0x47403082d5029a 0x6e454b8146863b) (w 0x53408e8061063a 0xa5c3d3411d85aa 0xf46de812e8373 0xb560408344807b)))) (q (q (q (w 0x28f218ec081116d 0x2044b5433d8102 0x676040819c867f 0x13021a2c08110f1) (w 0x2045e343638102 0xe260408a1686cf 0x139a1d0c0811735 0x20428a43bf8102)) (q (w 0xf4604085be8797 0xaba095c0810255 0x2046ba42af8102 0xf8604088ca87bb) (w 0x6b2206c08111d9 0x2041ce41ad8102 0x105e0408c8c873b 0xada227c0810b51))) (q (q (w 0x20430342b78102 0x1216040857e8907 0x3721fec08107f9 0x20434640dd8102) (w 0x127605385208103 0xeec069860d01a9 0x4e408b8038893f 0xe62f385d300d6)) (q (w 0x178401c862b1c89 0x13c42a7854d0cc2 0x93c1bd842f0ac2 0x1fc29d800a822f) (w 0x4e403681810026 0x17a40aa822d0276 0x45c36785d50d76 0x4e1278a5909aa))))))) (q (q (q (q (q (q (w 0x391a03fc5330ac1 0x1a7c34c85d5137e 0x62009c24f0026 0x74406780390bb6) (w 0x13542b08563042a 0x1ac036813b14b2 0x179c2e989330d8a 0x66127862b115e)) (q (w 0x33c00585db0071 0x24cc09d8a5909aa 0x1b3403f400b8ba6 0x179c005806c8073) (w 0x8b444281eb0072 0xcd400183330032 0xe020824f0026 0x2e3fe80b311f1))) (q (q (w 0x4e364811d17e1 0xb5200cc3b50ff9 0x274360403996fe 0x14641a0406b867a) (w 0x315c0af876680db 0x264191814d0606 0x1fe40487e5049a 0x21c43fd85770031)) (q (w 0x2024197832d0656 0x256c152809d101a 0x661308949132e 0xb1c00c864900fd) (w 0x4011880d0fca 0x18fc489880c80ff 0x20140d385070d66 0x1f94198832b00fe)))) (q (q (q (w 0x1fe296800104c2 0x33e198832b13f5 0x1fea08bc9d31225 0x105c3fd41558026) (w 0x265c11588710082 0x5341948649115e 0x2e3462b810b03ce 0x746126832d0656)) (q (w 0x4c4a0846b1a79 0x33c3fd88050752 0x221c49985e50016 0x1924328899712b6) (w 0x7443b3815f0652 0x934196832b00f2 0x74640682c71012 0xcac2f281550015))) (q (q (w 0x20144ad8997065a 0x1d9a0aac887019e 0x9842358155134e 0xcbc198856f0b2e) (w 0x1fea0f5c6d1058e 0x5341ed86c304f6 0x42c0a581450082 0x85603c832d0656)) (q (w 0x1fec2358a2717e5 0x1d9c2f2800b02aa 0xa940cf809d042a 0x20140f5856b1226) (w 0x256c44388a5019e 0x19243268949132e 0x74418183130646 0xcb4195880d058e))))) (q (q (q (q (w 0x201c3f28809049a 0x27520aac79d00fe 0x18fc1b288ef0606 0x2bd435986530baa) (w 0x934198832b034e 0x16520e8c2c71012 0x1464145855f1156 0x67c0d085ed0b86)) (q (w 0x68640487851002 0x2b540e981d700e9 0x1a428c87030bda 0x26fc2b0855f07d2) (w 0x45c116863b0082 0xc7c404824d053e 0x201411d854b029a 0x393208bc79d03a2))) (q (q (w 0x18e436282a3122a 0x68408b8627115e 0x8ec0f7854b0c3a 0x1e1440081e70412) (w 0x202412682e1000a 0x201c0e88805058e 0x35b2002c3030f3a 0x17b456a872503aa)) (q (w 0x165c28c846b019a 0x98414e85810b2a 0xa7c15382a3013a 0x18e4452814d063e) (w 0x14642678562822f 0x1b1408b819f0bda 0x202431388af114a 0xa9406687248343)))) (q (q (q (w 0xa7418d826101ca 0x16642c0846b0af2 0x229431c89550b2a 0x1c0a066c14d063e) (w 0x158c1f4806900ea 0x78c0ef80cd0d8e 0x17b464a81bb0a32 0x8ac0cf804103b2)) (q (w 0x93400281a10452 0x201418f82c71012 0x201c3ce880d03a2 0x78c0664005829a) (w 0x7642f681bb0a32 0xc8c3268117033e 0xb1c404824d000a 0x20340e88805063e))) (q (q (w 0xa72002c8070f3a 0x20342ca85810032 0x242c14e4019863e 0xa8c0f382610476) (w 0x14642f6819f1cb6 0x22bc4a488a50032 0x1419486490c9a 0xb1c0e88805063e)) (q (w 0x20243f2824d101a 0x5543ce807f100e 0x6645d80ce800b 0x1ffa034c67710e1) (w 0x6440240758b4a 0xcac03a8295063e 0x20243ce829f065a 0x1428088070f9e)))))) (q (q (q (q (q (w 0x6600287cf0b3e 0x1403fc59f0f9d 0xcbc19583b4819b 0x1a1a0aac7fd022f) (w 0x20340aa806980d2 0x2024196832b0032 0x68618f840c8033 0x201c2d288050ffe)) (q (w 0x1e7428080cd019e 0x643fd80050f9e 0x2fa20e8c68711c6 0x39cc1c441d3863e) (w 0x1ffc02d82970752 0x1b1450585a50e06 0x74c40280cf110e 0x201c40681170ffa))) (q (q (w 0xa7c28080cd03a2 0x143e788090f3a 0x32a067c0190ff6 0xa5c1d483891bba) (w 0x2c2d287ff022f 0x140406681d1100e 0x643fd80cf0ece 0xe22002c0050f9e)) (q (w 0x1d414b83a90196 0x1414f80d10f9e 0x1414f80d08033 0x64065c50500eb) (w 0xa5c5c382108033 0x1f3c2d287ff0906 0x1400c80cb00ea 0x2bd44ce81548033)))) (q (q (q (w 0x2024198832b101a 0x318200cc019100a 0x1401180790752 0x6600c841b00fe) (w 0xcac40688bb15e9 0x20244028331065a 0x2c2200cc0190ff6 0x1d1c43883f102d2)) (q (w 0xcb419584ab0986 0x1d9c034800a80eb 0x2024196832b0736 0x2e0028019044a) (w 0xb1c4388b411c9d 0x1d9c3f2815f101a 0xcb4195800b02c6 0x167c3e780231012))) (q (q (w 0x68c2d5400b800a 0x1f3c00587fb0752 0x142cf802300f2 0x9ac0ce400b8032) (w 0xc7c0ff85371882 0x169439487fe80d3 0x1418f80690f9e 0x32e1d5836680ff)) (q (w 0x21c2066c063021a 0xa841638b791682 0x388c0fe82af0fca 0x14404832d0656) (w 0x1406687fb101a 0x14142e785a10ffe 0x64005807f100e 0xc7c0348294800b))))) (q (q (q (q (w 0x6608685048017 0x259403fc4731019 0xcbc196832b07e2 0x1eda067c7fd019b) (w 0x1fec0aac0050042 0x33640487fd019a 0x20243f2807514fd 0x1aa03ac0cd052e)) (q (w 0x2a5c035c4ab07d2 0x3a4084876702be 0xa5c3f288e5144a 0x68e03a87fb019a) (w 0x68c1d580190831 0x6606680750ff6 0x155c24285dd0f39 0x2f405f85350ece))) (q (q (w 0x143db832d0656 0x1d640480cf013a 0x1d400281af0f6d 0x7540a0853480eb) (w 0x33620e8273056a 0x15a40ce83170a69 0x9cc15a81d5019a 0x143db8075083a)) (q (w 0x1d42d287ce80eb 0x2aba00cc0190ffe 0xcac40683f308fe 0x5344e68725065a) (w 0x3ec0a281750e06 0x1d600287b7017e 0x1edc03a80210ff5 0xfc44044075800a)))) (q (q (q (w 0x5543fd807f12ca 0xcb419580750ffa 0x19a44044075865e 0xcb419580210ff6) (w 0x143db87e502d2 0xdc381407f80fe 0x14c516887107e2 0x24443ce88090082)) (q (w 0x1fec3e7810b02c6 0x842cf859b00f2 0x1e14400832d0656 0x143db80190fca) (w 0x1d43a3807f0ffa 0x1400f87b6806f 0x34fc126880880eb 0x4c1a2894080ff))) (q (q (w 0x33e02b8386819b 0xcb419588711011 0x27044a2832682ab 0x19ec02082410ca6) (w 0x7fc0aa88eb046e 0x57c196832b036e 0x1fec3f280370ece 0x1f3c03a80230042)) (q (w 0x143db80190b3e 0x19ec04e807e8033 0x1e742f285dd009e 0x57c01087fb0032) (w 0xcb419580370ece 0x1600287b70fca 0x1f7a00cc39f05a9 0x88c55840378512))))))))) (q (q (q (q (q (q (q (q (w 0x192415982b9064e 0x4e40e2888f057a 0x23ac11b80410482 0x6dc112819703fe) (w 0x194c08983b680eb 0x2adc34f8041013a 0x8940cb8e51072e 0x131203fc3f1036e)) (q (w 0x1fc2c78c4b017a 0x6dc03a8249006e 0x842cf8023003e 0x93425a851e806f) (w 0x37dc3a181ab07e2 0x1e046fe859b0c46 0x1924002859f0fae 0x4e4301888f137e))) (q (q (w 0x4cc6b982491b16 0xdc01a80210b3e 0x134c2b58c00806f 0x4246014075985a) (w 0x106a0d1c07902ab 0x362c1d4840d1472 0x167c0118079006a 0x39ec0de41d18082)) (q (w 0x243c67041bd91d6 0x67c0758c5e83ab 0x170c11c86a70b7a 0x834185824104ae) (w 0x12c14784150652 0xd5c1e3824902a2 0x26ac51c8df71ae6 0x74410087290836)))) (q (q (q (w 0x11342cd859d0ec6 0x8c03c83af0082 0x1d0c3eb87811bfa 0x746002859f0c46) (w 0xf1c1658c4b00e9 0x2746f284ab0d1e 0x68c05d8b7d1222 0x1e46fe81d10212)) (q (w 0x1d6020859f0046 0xebc03a820316e1 0x67203ac02300f2 0x7fc73d8c45155a) (w 0x7461d484188347 0x14220c8c19103e9 0x18fc57282a9055a 0x2e620efc0050d76))) (q (q (w 0x2bca08ac171022a 0x7ae00284af095a 0xf6c24a84991c3d 0xa720fac04f0b5a) (w 0x418f85ed00da 0xa941538261033e 0xe22036c639114a 0xa5c1e58a67005e)) (q (w 0xadc5fc41ff8136 0xc425b420d85aa 0x10841068553180e 0x7fe0ff820d863e) (w 0x846002804d0b79 0x1409d8ba9026d 0x88e24984d2842b 0x68a114c31705f9))))) (q (q (q (q (w 0x2ed4572804101d2 0xa944af81368473 0xab60af82da84f7 0xb4c3238c131abd) (w 0x55c46f886308ba 0x37da0abc7f50eee 0x7a159c07916ea 0xacc0ab820308a6)) (q (w 0x2f439a80bf013a 0x41398db8817b 0xa2452541578046 0x55c05e820d04e6) (w 0x2f4010820d0bbe 0x2f60ab82b302ae 0x1e42b681bd037d 0xc04013810d005e))) (q (q (w 0x15120dfc0bd0406 0x2db41d782ff0b72 0xa2603c8203021a 0xc92159c3e106a5) (w 0x192434a8327041e 0x36142ff888f0bf6 0x17f415983b11722 0x1d5c69182df0e22)) (q (w 0xd418183190542 0x211c3c8890105fe 0x1fd44d387771072 0xc2c20a420f800a) (w 0x198c30584e10a4e 0x90c0f7861f0cba 0x1924116822f048e 0x180c4478a370c52)))) (q (q (q (w 0xf0a15acb910c02 0x2b1415a83b10566 0x23ac2b6803510aa 0x9c01787570542) (w 0x1ddc3fa820f0202 0xa5c41c8203134e 0x1f1c423879107ea 0xae6170852d017a)) (q (w 0xad438882b30761 0x23ac01a8ac503c2 0x40401387570542 0xa1c107836f0fea) (w 0x80c65c87771072 0x1f1c4238791134e 0xae4170852d017a 0xae4148831f10aa))) (q (q (w 0x118a0dfc1bf0512 0x33e1f383df019e 0x1acc31f836f0545 0x2b1406783470a0e) (w 0x34426c834b006a 0x15b46288855084e 0x1e40df8261075a 0x358c10180bd0f8e)) (q (w 0x388c1508e4e819f 0x17943bb420f82c6 0x31442da83950886 0x141c26c82d90d5e) (w 0x19241078035158a 0x18ec4a4867711c6 0x1f1c5e6809d054a 0x6fc130881b017a)))))) (q (q (q (q (q (w 0x21546b18079019e 0x52c1d8420f8fea 0x1eb431d867707b6 0x31440de8395006a) (w 0xd2c2308a0313fe 0x2f43fa836f041e 0x358c0df82611036 0x1e40678863068e)) (q (w 0x110c5b188d2841f 0x108404042899cfa 0x1a411d831f0aa6 0x1cd41f480728103) (w 0x2841eb87110482 0x1ddc1d881e1045a 0x19dc32482891036 0x1eb431d89490c52))) (q (q (w 0x218c1b78395004a 0x31045018c51033a 0xd456287f50f8e 0x1a92039c0bd0102) (w 0xec40608a8101ae 0x19243fa82890eee 0x1f1c04e82a91292 0x118c1b78081158a)) (q (w 0xd4039834b179a 0x6fc040827104c2 0x8d40914073817a 0x3cc03981bd0056) (w 0x80c0678081041e 0x1ce05e8d6300f2 0x143a040c28b0441 0x117c3fa40a186c2)))) (q (q (q (w 0x33e1d18388817b 0x35e20b80e314c5 0x38e0bb805b0285 0x1272091c1750409) (w 0xa040f54143834e 0x229434a859709a6 0x2ad4300888f06d6 0x2cc5728959156e)) (q (w 0x1fd41b7815f02eb 0x6fe43187c7108e 0x134c140837503d5 0x229434a85970b32) (w 0x2adc13d8601111e 0x1cc46f41e1826e 0x1e002800680e7 0x2c020f5c0050b95))) (q (q (w 0x1425c420f800a 0xa260028338846b 0x183a148c00512f1 0x142de42b5800a) (w 0xb4e00285c08573 0x2aaa16cc005120d 0x1404142db800a 0xb7e00288228107)) (q (w 0x145a17fc0050d4d 0x146964313800a 0x3e600280f88647 0x2f42195c0050c65) (w 0x1421b432d800a 0xa36002828c865f 0x72a198c0051ca5 0x140d541cb800a))))) (q (q (q (q (w 0xcce00284808357 0x94219ac005081d 0x145364251800a 0xb3600282cc8673) (w 0xa3a19ec0050ccd 0x140f9428f800a 0x16002849e83e7 0x134a1a0c10d0795)) (q (w 0x17cc34a80d30236 0x2f0c5c28601111e 0x46e0af82c50146 0x1cd418187a510c5) (w 0xd043fa80bb171a 0x144414b84a50956 0xff42c54345821a 0xd1c2ee8035155a))) (q (q (w 0x2c3418e871108c6 0xd143bb845f0182 0xeac25585d11036 0x29e404e8511072a) (w 0x4341a084a9094a 0xd0603982970fea 0x3c203bc10f00ed 0x41c43b40f18266)) (q (w 0xd161018452821f 0x126a0b3c1670bdd 0xb45ab436188ea 0x18c1d58a390042) (w 0xdee03183ab06ce 0xf840f682750109 0x84086800d07c6 0x8fc286840d1926)))) (q (q (q (w 0xdec2e48b29005a 0x100a0f6c3ab00c6 0x21f40f683890046 0xb411f850d081a) (w 0x18c1bd85c91652 0x26e457241ed8756 0x7b41b3437b8166 0x1bf2031c3ab00c6)) (q (w 0x62a0f6c7c71732 0x8a1b3c0cb00c2 0x129c066841b081a 0xa066c3ab0832) (w 0x1bf43e387c507f6 0x209460585728007 0xe84602838515c2 0x84063800d06ce))) (q (q (w 0x10f406680cb00c2 0x129c261833f0952 0x69c29543858756 0x1d843bb86f90ee6) (w 0x2b144df80d8870f 0x180c29982bb1596 0x2ed40cc88a9137a 0xc68280410166)) (q (w 0x5f41c2838b070e 0x10403180350986 0xd9c065806100ae 0x3340708021001a) (w 0xe1d584a70956 0x24ea06cc3870069 0x35e06b8bb507d2 0x7b41fd824f1741))))))) (q (q (q (q (q (q (w 0xd406b86fd0f8e 0x15b406c854b001a 0x12ac00180290a8a 0x384254840b094e) (w 0x15c0308367019a 0x8403180cb0082 0x12ec2d940038756 0x1514650841b035a)) (q (w 0x9c01683ab081a 0xa5444540578006 0xc086805709ca 0x43402b8ce70042) (w 0x54c3a140578006 0xc081810d0b3e 0x37449182ee80c7 0xe742018a7f088e))) (q (q (w 0x43408183ed029e 0x840138a39018e 0xc1d5814d0212 0x18c2be40cb80ae) (w 0xc084810d0196 0x32e205838880c7 0xc08681090af9 0x3342b68d88819b)) (q (w 0x15c084810d005a 0x2562066c3ab0006 0x15b46ca8d870312 0x34086802d01d2) (w 0xf9c1a380211472 0xc01383ab00ae 0xdea016c0cd00c6 0xd1c43e80e90196)))) (q (q (q (w 0x34066806307ce 0xc01383ab1472 0x43401683c700ae 0x1292001c0210006) (w 0xae4148402d852e 0x15e15289e304d2 0x134a031c5811295 0x256c4998457173e)) (q (w 0xcba065c6490ca2 0x135c1bb8009095e 0x24cc06a80d309a6 0xa9413d863d0bea) (w 0x3360518159074e 0x134c26b80090009 0x24cc06a81371242 0x28c0ac85f50ba6))) (q (q (w 0x24c2f581c6800b 0x564069807d0872 0x15c19540098502 0x135c00784af06ea) (w 0x1a7c09b892109a6 0x242f885f7111e 0x279c2cc82a70502 0x33400286e50c7a)) (q (w 0x1623f81590146 0x13ca004c2b90b85 0x57c3b1400f863e 0xfc431740578f9a) (w 0x24e04e82a880fb 0x1492063c0c701c9 0xca4728828306f2 0x3363248695064e))))) (q (q (q (q (w 0xa8a06cc1fb17a9 0xae40f940dd833e 0xf541eb801106da 0x2da008c0f50922) (w 0xb4c33240b785a6 0xd7c19f8a7e8207 0xaa20a7c297097a 0x273c6db4153833e)) (q (w 0x1fc40b8870c82b3 0x8fc0ed83dc82fb 0xf841f14189847a 0x1d0c0a887628333) (w 0x6b61fa846282a3 0x6e208ec11d08c5 0x136c34980ff0c46 0x79433f41c79b42))) (q (q (w 0x10040b4867d0722 0x71e0e380bb0af6 0x71c311859f0cfd 0x167c0a88d72838f) (w 0x11745b541518c46 0xa8402b872d0b46 0x354a0a8c1c702a2 0xd8c00e837f0056)) (q (w 0x534082802d0832 0x54460882a11b42 0xec079812e803b 0x5440a681010566) (w 0xa84608801d0632 0xa846d0843f02a2 0x3cc18c82f4838f 0x74019818b03cb)))) (q (q (q (w 0x544608803b0202 0xc4409440338542 0xf840f24095812a 0x1c40ed812b012e) (w 0xa40ce801b1396 0xec04a801d03ee 0x368415081011822 0x4aa014c14d02a2)) (q (w 0x4440ed83e1012e 0x6e00d807100de 0x25c0ca835b05a9 0x4bc094803d01e6) (w 0xac00d819d062a 0x71c04a80290066 0x53400e81010076 0x30441508da102a2))) (q (q (w 0xc6417e81508037 0x760a882a10202 0x54400e82030045 0x43c0a2401b8036) (w 0x6c0a686930176 0x2cfc0b6401d82a2 0x6e0a8801b003a 0x1d5200ec2c5054d)) (q (w 0x2dac5b48169050a 0x83c20340298fe6 0xf604e81fe8067 0x1be1dd84350469) (w 0xdf41dd82890f75 0x27dc2cc808f011a 0x34c06a84d709a6 0x25242fa89330dba)))))) (q (q (q (q (q (w 0x8c13082a50c7a 0x1c623f82cb0002 0xd2046cc450069 0x319c01a408f9cf6) (w 0x34e1838326812b 0x1a5a06ac3351515 0x1e24152411180da 0x4a637386dd0c7e)) (q (w 0x8e2095c2390069 0x4be01a8e4f1122 0x2520a8c1a30069 0x1a401a40958472) (w 0x174c32481ca80d3 0x4340ad41698bea 0x604117416d83fa 0xfa4360418b8306))) (q (q (w 0x6260c48bd4832b 0x1ee20c8c25b0321 0x207a0d1c0b3066e 0x2ed20e3c4070242) (w 0x7ac35441cb9b9a 0x3640c441db89c2 0x83400640d9836e 0x26aa0c4c09d0166)) (q (w 0x131202ac0550402 0xbfc2e141e5836e 0x9641fd890c83d7 0x11ac0098e0083db) (w 0xfc4066856283e7 0x7de06c8034819b 0x1bc20fdc31f1249 0x6ac2498201891e)))) (q (q (q (w 0x268c0fd80351b16 0x4cc3eb878107e2 0x7ec01a420f8b4a 0x83e1078dc2845f) (w 0x1f544d18e69045d 0x3942107c20f1022 0x19d409b84070022 0x62403686010d2e)) (q (w 0x1ecc1ab83f11346 0x1e43eb87810fc6 0x1e446f820f0b4a 0xb9c09b40119b86) (w 0x1b43268601082a 0x1ef416389a30312 0x83c00887d5107a 0x4a008c8df00f2))) (q (q (w 0x8400840a18142 0x78434b8222841f 0xd5c0f9818900da 0x443eb87e30f66) (w 0x268c2d28079041e 0x1934173841483c3 0x7ce451806d026e 0x624050800d0cae)) (q (w 0xb1c41c87d5063e 0x7843de89a3107a 0x100403c8011041e 0x155411d401182be) (w 0x6d472d819d03ce 0x1c8a050c53d033e 0x4420041b588f2 0x15602a80348023))))) (q (q (q (q (w 0x54186830b0011 0x2bc450c8d1d0876 0x59c44789970ca2 0x3ac022825903da) (w 0x4640d580548013 0x188c3a180090dfe 0x1e043f187df006e 0x24cc42e40098fae)) (q (w 0x347400ac651051e 0x122c31187430012 0xfc43f187d70a5a 0x52004c7df0fa2) (w 0x12c6e3401587e2 0x101c17f82b90d3e 0xc8a01bc11901d6 0xbfc3608ab708fa))) (q (q (w 0x95c5d985c3006e 0x1054194830d0616 0x188c3a18015006f 0x122c00487b306ae) (w 0x1e043eb852d0022 0x1f7c3e883f10fc6 0x11636280cc8013 0x305a004c59f0011)) (q (w 0x70c19683950cf6 0x4cc6c58055849a 0x3361f887810fae 0x62408cc11110b9) (w 0x2c3d98357001a 0xfc4066803503f6 0xc7c00887e30fbe 0x10d409040cd8012)))) (q (q (q (w 0xfc402a41678a46 0x13c427879510c6 0x70e21083d080ab 0x4cc0f0cc691825) (w 0x1a540b388dc83db 0x223c1f783eb114a 0x7b409c83970c02 0x13f416786090d6a)) (q (w 0x70c0068473009e 0x1e4418f8a9b056e 0x59e1218247108e 0x166419283050441) (w 0x223c1f788a50c92 0x78409c83970c02 0x399c3c8824302ce 0x70c00684731cd2))) (q (q (w 0x13f40998a9b056e 0xd40278011063e 0x7ec01a805503f6 0x59e0668009063e) (w 0x11632480d30089 0xc7c02a87290069 0x3c20582ac80ab 0x3423987c706de)) (q (w 0x34e008831f052a 0x194c3d384150e81 0x102c07480ed05ce 0x39440cd8ab70d3e) (w 0x15423980d307e2 0x4418f8295001a 0x59c14a800d0346 0x334004831f0022)))))))) (q (q (q (q (q (q (w 0x17b44ff838280ab 0xc7c106821f0562 0x34e6348588819b 0x22bc050c0a10085) (w 0x206c0698d1d0c92 0x1f4406681fb006a 0x34e00480550022 0x624006847303e5)) (q (w 0x34c3dc8e39052a 0x1543e8881f1036 0xc0088009063e 0x1566b980098022) (w 0x17540ec819f1a35 0xe5c34f834705da 0x34239885d1332 0x4cc0cb80cd1832))) (q (q (w 0x2cdc3fc87cd0022 0x15400487e70fea 0x18fc0a981d8819b 0x2adc34f834705d6) (w 0x34239885d1516 0x3343da82950312 0x4459b8055063e 0xc00487f90f9a)) (q (w 0x100c00740098022 0x336036864c80ab 0x180457240d3882a 0xb1c069806d05ce) (w 0xa84634801082a7 0x218a004c0090266 0x26aa0b3c121038e 0x13c455c40318062)))) (q (q (q (w 0x24011418989de 0x70e0048d86832f 0x362c01a85111355 0x4cc14b862f0082) (w 0xc425441d98fa2 0xd402080e90816 0x35bc09d8ab70336 0xd2c317419b87e2)) (q (w 0x6dc06c8041185e 0x13c126832c81b3 0x66c04e80d9006a 0x2174000869f0d76) (w 0xfc40ec800d1c02 0x1f5c3c087d10fbe 0x70c00881970012 0x12ec1c083d081b3))) (q (q (w 0xa5c53f84bf067e 0x3a407681cc8337 0x40ab834b00fe 0x66c00684731afe) (w 0x55a03fc1b7124a 0x1fc01a8d7f1cd2 0x70c0cb80090022 0x4ea03fc15f01b2)) (q (w 0x2cc0a940d9815e 0x55e1e5800c82a7 0x1b20a7c46b029d 0x39440ff8697013a) (w 0xd5c3d9814f0337 0x340598118829f 0xd5c3ef83f1029e 0x65c00887d10f66))))) (q (q (q (q (w 0x34a08cc07f0386 0x98404e827b05ce 0xcec163800103fe 0x340a98d94829f) (w 0x65c0088119029e 0x57c004807f0386 0x60472d879080ff 0x112c14982748233)) (q (w 0x44001807e829f 0xda008c0090186 0x5400f87b306ae 0x1f441f886230e86) (w 0x1e46fe848b0a5a 0x443ef87810fae 0x1fe12c8114806f 0x1e420d840d006d))) (q (q (w 0x7a01bc59f0022 0xdc01141158022 0x158c1098404806f 0xb3c168832118d6) (w 0xdc6b941538a36 0x268c15980f2806f 0x22f420a40f3887e 0x1a5c1298653114a)) (q (w 0x1f5c20383cd0d3e 0xacc3e841978f02 0xfc0ce81c1032e 0x10fc0bc80f3025a) (w 0x1403f87211bd6 0xdc00f87b306ae 0x1f5c03b89a301d2 0x124c72b851b0f02)))) (q (q (q (w 0x238446c80f10faa 0x303c3d9403f8022 0x1a543e8895b0042 0x3470081210a16) (w 0x4447088d9007e 0x1f5424984971cae 0x13847028466807f 0xb642cc86a908d6)) (q (w 0x2740578887114a 0x105450e86490c9a 0x146c08a85930c86 0x236447980371072) (w 0xb9c175801111c2 0x287203bc5a50f16 0x1fe2c98d410c86 0xd3c32b8beb01a9))) (q (q (w 0x3403f802104fe 0xbac173878b00ee 0x4cc470803f0b4a 0x156201fc0370022) (w 0x1f443ef80070096 0x139429681d10c22 0x1d0c075801f052a 0x10643d3809d072a)) (q (w 0x3a424582970796 0x1a5409040778f02 0x266409a8a8a80ff 0x1f7c075c47307e2) (w 0x1f6c01087d1069e 0xfc3f18077001a 0x1d0a078c011006e 0x1b9c20582510f4e)))))) (q (q (q (w 0x2cc2398d61031a 0x1ecc1ab87df0a36 0x1f6c03b800d01e2 0xfc01b80110fc6) (w 0x2cc0ab407781d2 0x29043a08a1d013a 0x4d633b812481e3 0x207c1a7845b0d0e)) (q (w 0x218c3e583a90166 0x55e1ca88591b0e 0x10540bcc6fb10b9 0x1a2c4ad86530d2a) (w 0x2a820c6c47305e6 0xea43e2821d058e 0x340ab8473031a 0x1e9c253802d0816))) (w 0xb9c08a80f10986 0x1dc2d180ed05d6 0x4409980e9007e 0x2d806e)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1917106),(1,1794255),(2,20106601902529836385319151595296096281),(3,218255339962374),(4,129208119935007),(5,71032915284528045936205938),(6,1753174),(7,8671010161618616500338),(8,15503671327),(9,127008090284239),(10,6510953098417758832379939923427357),(11,1058448728514486392),(12,1058462474557808840),(13,1761313),(14,11437274089914821189654),(15,1884343),(16,1695927),(17,1917043),(20,15704342561),(22,837705266966552603),(24,1040443126635159694),(25,4103816254209124950405615668125406349117423648),(26,1425454),(27,102262299164703),(28,1040455772965273766),(30,127008022347799),(33,8671010163818981802098),(34,68457675951880885056771382506451910688),(42,71032915284526946693070962),(43,102265185058849),(49,74051170959814380025741344),(50,8523413693229088161951),(52,1058472918575366190),(53,66801084579530779870355482),(54,127247965455200005283831830),(55,35364769991426894075592732),(56,579392512081197841500873105430),(57,14631493744),(58,14429347855),(60,1785971),(61,128655343976476),(62,66196436765362096076742670),(63,1855549573104853024),(64,2373319253934111589751169952874530),(65,465561775529117575924051373723523234783266),(66,15704932439),(67,1277980),(68,102816082419832),(69,824246153520562329),(70,842268248410013742),(71,1058448728111824942),(72,86748065148955690476503062),(73,1396198901304148006),(74,5801351034983334026245465115451414),(76,11806425149669892284448),(77,15705260247),(79,129205167022126),(80,50183123779130415626746193573768077359),(82,120409074057373),(91,25993897523210070901538822),(94,10604118049),(97,15704997952),(99,534854781291855223646099546248),(101,97024377391581003019190294),(102,97024819964834275916177430),(103,1058466323049849032),(104,1035941726299537583),(105,4685536234389827135951622015025174),(106,18943588246027971313571338393630294048),(107,319901816720906869024092501516591881773070),(108,10551785325735635435527),(109,31435871731116696058249230),(110,1396207697464320050),(111,7969808679346279465096),(112,986405979695562867),(113,7637668203529170501777),(117,299615644871555431480852471835),(121,547235391754244786343164125298),(123,581901339631788854069122973760),(124,27202970916779489044348934),(129,179772432990214),(135,12550627361),(136,106696226521751309313826838),(137,747675611052908593),(138,12483747871),(139,1058466323385409650),(140,1360122824748253219),(141,26598766355966447967223833),(142,972895730905170071),(143,127006882013353),(144,1585333595462623264),(145,788217356501598353),(146,12322934004626561294410),(147,71032472269866475763007510),(148,113943435466711315293397014),(149,708172733762614003680923615263),(150,8117382631936224346265),(151,4766829272729370187430001906024479),(152,66497783087353573571510412),(154,15680241426041699688522),(159,69823841746828046554751146),(160,124807254859944),(161,93696215596118192817561625),(167,604181238061297200779742331059),(168,1058448727105191982),(169,61146942257474661218891827075759939618),(170,120407194779663),(172,747785305006705784942442004527),(173,8486344543255389225080),(174,1292589724481404966),(176,10200817688),(177,118210050777247),(178,842269348257276049),(179,1585380324706803744),(180,583992998906572183929797398953587219046422),(181,15705260065),(182,1035948323369246840),(186,164715609117140443419357188074826734231578),(188,106393073004367394183233568),(189,14362288217),(190,126453501706273),(191,842260551090184256),(194,1053968771272007719),(196,202317723639887),(197,166029410197518),(199,14905419600110310195234),(200,8671005642625088069777),(202,7711153371570577293334),(204,954876934013198478),(205,38385819395970179001520141841723744288),(206,12081004712),(208,1058472920723611762),(209,4766908536861892264854642502131735),(213,279804675418543037526971793439),(214,972895731307823218),(215,102816619053134),(216,128657491476513),(218,103368765932232590506852407),(220,986406526431477874),(221,127008761127078),(222,8671005645374336917646),(223,450644632818217985456140967962),(226,19647110820264355939172366),(227,12987435631543344357408),(228,86743637538542289527496718),(229,26296202859673312393682958),(233,71032915266509249380204658),(234,569514684466311547505743290383),(237,4206335084794386464774),(239,71946777681972486200700469567958466566),(241,1908873),(242,8523233532201562980467),(244,64473683330876377718920003313610309666),(245,247604632505755320172889235479),(247,1342130966965354539),(248,14698561693),(250,27506272485524495810158614),(251,1040432129304018990),(252,279800745413397015364444094489),(255,127008022642802),(256,230284353321311817703318831118),(258,788217906391629969),(262,1058472920454709362),(264,14351922699557398528015),(266,1002817873374779577945752330262),(267,10201079841),(268,120410953392282),(269,299615645461855750389538013198),(270,128658296356969),(271,1017933926738837618),(275,8043600154838469697559),(276,102815948423322),(279,1058472918306930734),(280,7600878292668978028559),(281,13208904651217364893760),(285,1062978720179241074),(292,113262180851790),(293,819738702582046743),(298,837753097937174585),(305,19647258394225192691089440),(306,11437373171306787553299),(307,767611684168065468537604784168),(309,1040455770481967273),(310,86871619870750),(311,106393515609144219029667872),(312,102816485367922),(313,102816619585650),(315,50346599676158378974776458692735975430),(316,4665464295147507733390974425366575),(317,16926990841650492131721238),(322,10671595665),(323,118211795632242),(326,2454453846526653233688126951727126),(330,8338914727845095194738),(331,120410953375858),(332,1916979),(333,1035941171509780551),(334,134155586650226),(336,10604478497),(341,50033617788953),(343,102816418226335),(346,1769969634775760968),(347,1058472920589369458),(358,794787731281506264483297951761),(361,216056316706822),(362,14228750536),(363,1058466318552809536),(365,930967483754975380807849967688),(366,101717040857255),(367,14942074387581001416719),(376,235859405758615),(378,8117414156033902870561),(379,10604183585),(381,100066161795102),(391,18777373899323627469310950961469194268),(393,4021867640762111950892),(397,188030649950359),(398,119311441690777),(399,129208120270962),(401,1837523629790265373),(405,4206118886174890352646),(406,8782530966035846037480816169443342),(408,1012721392360838498943123038222),(409,297135835857889432578000748568),(410,18943588246027971313571332344638603287),(412,8782530970267713599941270992846879),(413,986406528108871734),(414,279804675123404139547209375778),(416,118210050277488),(417,70729023352407690131652624),(418,129208119943282),(420,15705333875),(421,124808731189362),(422,56826586155609843855182518111602655238),(424,10201727009),(425,129206576603281),(426,12027664488512367419398),(427,102266795671609),(428,827042477460455760500823244872),(430,34155401386890355515187232),(432,3800421135785612533785),(434,11806425149670160793647),(439,12214730809),(440,8486430098996811202592),(441,6899870500373311791134),(445,26297162157928485549760538),(454,34155548960833047976206358),(455,103366958025213128301256783),(457,849263441162063704976221536281),(459,3246987262537337356302),(460,16443416690),(461,1040434328931033134),(466,69520835370989574557130784),(472,927828392173494287),(473,195611453197918226425913270294),(476,13245271208861257801798),(479,120409946275954),(482,36574175471417386913234969),(483,102266796138550),(484,12987543773460409483296),(485,986406526230118514),(487,128657491427352),(492,571996610391591634844800704626),(496,116562259992721),(506,118211795902578),(511,63173938059685388611739663),(512,14631256128),(515,1585329197416046624),(516,45639348037428601246072864),(518,129207784661199),(520,134704335839346),(522,11806461178467179749408),(523,1058466322848104590),(524,986406529451376754),(525,15436898419),(528,124259244089458),(529,36572404390318332344270870),(530,1058473471284658290),(531,129206509478058),(533,36573400636101000828477472),(536,113811198918822),(537,26297162157928485549760526),(543,968391028410359922),(544,69823841881953629843873951),(545,129205234262175),(546,8523413693231168676015),(548,10469965857),(551,71032288036674493754171456),(552,1342132619454136363),(554,842273745968218226),(562,968391028141899890),(567,842273747042017394),(571,102260017848378),(572,12618117929805699014681),(579,14564376781),(580,11806735945873540644896),(590,11437526309087280939033),(601,1058466873409724530),(606,986407080079966322),(611,55497419007054343473973257905663180870),(613,824246703410585742),(624,194621209395299),(625,1099002568590942322),(626,15705358563),(630,119857237172288),(639,13577839579421807050800),(644,11437373169657520111647),(648,120410953048178),(661,34155548816712912097910798),(663,123617129618052973334986786),(667,124257364779122),(668,12618117938602933084182),(670,1058472918307479666),(671,36574175493948582075613232),(680,8670789469293285531807),(684,34155069322960886986620942),(685,299615645461887276137289482254),(690,11142617126028152455182),(691,931000430673260010152024014902),(692,124257096343666),(696,38884584370696058699427461822308278304),(697,66196141802109452939427862),(698,9039972078437486870642),(701,986406526565662834),(702,102265185525790),(710,837753099548024890),(712,111225640025567413313937456),(723,1837531327244222522),(738,2312442300355490579888528234397714),(739,1042382087290659613793833115686),(743,15705006261),(745,3514655),(746,3547439),(747,36573843362457421347078166),(748,86441110935733452277014553),(758,1058473471284396146),(764,14206428078128464511811598),(770,36574175493948582075686982),(776,1783488131715776570),(777,114363102126230),(778,10884029392041627942946),(779,842273197286178931),(781,34155991723241357808361504),(785,1286259),(790,34155991687194967395319822),(792,986407080079573106),(794,129207784308911),(796,3449143),(799,3547447),(800,100065222270992),(801,981886985562497081),(802,91277921235013572783104045),(805,1058472368484507807),(809,3547457),(810,4169432583403485921312),(813,827043686533867342118183862342),(814,3252579),(815,61146921975065661993044060364001869858),(820,4169360520861243195424),(821,96722736381093845670412320),(823,118211593429015),(825,12214255649),(827,3481935),(828,3514703),(830,119859250855969),(831,102265050841121),(833,3394597274163891191830),(834,1585329197416120397),(839,1245217),(840,1035945575864393792),(841,10470228001),(845,14508844000472858901004305),(846,1292595221636964384),(848,126454307012641),(853,1589895470011703334),(855,15839617250),(859,11806208973589243494429),(861,3547423),(888,24181431311140196295327758),(893,113261912137782),(909,14630649915),(919,113260301500449),(943,1040455772025569327),(958,119859251167286),(971,113647513365766309310562358),(972,12215115830),(977,128657491673142),(979,120410617389210),(1001,963872582959571002),(1042,963870386419859479),(1070,1585333595127021600),(1081,126454441230369),(1089,1058459725644046478),(1090,11142342353119804121105),(1091,3383655),(1094,1058459725644292241),(1095,3383583),(1098,126454038577241),(1099,8486186887577791701081),(1100,10470162465),(1102,10201464921),(1103,1945617168411000880),(1104,2941215),(1106,3449209),(1108,14508844018487257410486286),(1111,3383599),(1119,36574175471417936736157721),(1120,4464634531778367258656),(1123,13872496542763753201751),(1128,36573843430029008950460454),(1130,126453501706321),(1132,14631256184),(1135,14631256176),(1136,126458468450406),(1138,1058466873409683663),(1139,12617998514),(1141,1058448728514674830),(1143,11142297321521979711530),(1144,100065759207481),(1145,14631256171),(1150,85769423659067),(1158,124523824041323385426673696),(1161,11437526296992653131814),(1163,120410080534685),(1167,14508844018487257410519054),(1170,127008761110703),(1171,19647258394216945615552526),(1177,3514721),(1178,2892097),(1185,120410416455834),(1188,3383607),(1190,2629943),(1191,19647073926779507122053142),(1192,2810167),(1193,1062978719843836079),(1194,3449175),(1195,2810143),(1196,26599578080272879938953242),(1197,3383639),(1198,3088727),(1201,1292563332980850710),(1202,26599578134329822517215302),(1206,117659958714422),(1210,113812004143263),(1219,3394597262067920928800),(1221,96217939001494),(1222,102816082550934),(1223,1062978718233223343),(1226,19647258394225192422604814),(1227,3383631),(1229,968388282987126926),(1230,2941271),(1233,15705260218),(1235,129205167079583),(1241,13208413754460270542886),(1242,19647110820264355939139598),(1246,14508844000472858901004302),(1247,3481969),(1251,129206576603295),(1255,8486484158686758821927),(1261,279794095989347741577211330592),(1266,6862832853051513225232),(1269,128649974456375),(1271,4665484102188652763256395961466894),(1273,990912328639144095),(1276,87421509361679),(1277,13208332681418425950255),(1278,1400676665629884454),(1279,15772434587),(1283,36572404367797585294180384),(1284,96718529974000387191210001),(1285,13577348635934461386769),(1286,13872496541113814548536),(1288,1058448728581857422),(1293,1445686270402904086),(1294,19647258430258388293386262),(1296,96218677321870),(1298,1058466323049865370),(1305,972895730905194646),(1307,3449191),(1314,3023159),(1315,129204361674911),(1316,34154552733070276633559054),(1319,87971601793169),(1323,119311374598343),(1324,1585329197147226129),(1325,4169450606598893985824),(1331,118211594494102),(1332,6715263390866586460175),(1333,7600878300365559554063),(1338,7896026206101379940494),(1343,14765744338),(1344,16926990841650492131688462),(1345,1058470167984726170),(1349,3247018814125625311254),(1354,986403780672577695),(1357,129207784661197),(1358,129207784562893),(1359,716156463458951214),(1360,36573843362462369485094944),(1366,102816485294234),(1367,3246987288378746650656),(1370,26296202859679909463449626),(1371,3246987262537337356310),(1372,1657386792527921231),(1375,819754099772031030),(1377,119859250970654),(1378,1035927977369919527),(1381,8486322008206566809616),(1382,279794095952431733781381193750),(1383,4169450606598625550368),(1386,8560329705972183711912),(1390,4169450606598021529670),(1394,10551929453568162258970),(1395,299615645461891771489036132384),(1396,13577312604387052888111),(1397,12215058489),(1398,120409073991837),(1404,128657491476510),(1415,106397794961000157212311566),(1417,11437373169657520209951),(1418,130307833036971),(1421,127000640020519),(1426,990912328102273183),(1431,34155991687204313848217632),(1433,102815075917981),(1435,13825089600),(1439,968376734893449369),(1444,119857371365409),(1455,113259361976353),(1456,34155401386895302713409567),(1457,85769423691809),(1461,128653464518689),(1462,129207382007995),(1470,129207382007967),(1471,127008761258150),(1476,8080642294215360282803),(1478,986391685037899935),(1479,1040428282691272873),(1481,13097638680886774136866),(1482,391856603189739542),(1486,13825605713),(1495,571996609764109550677863374870),(1498,10551929453568162258958),(1499,15772377298),(1500,571996609764109550677930729494),(1506,103366643802266),(1509,96218408771726),(1510,1035946125889749142),(1515,981851246267523162),(1524,8523413693780991590574),(1525,119860592590929),(1527,11031603344631304355874),(1539,129207784546474),(1541,10201276503),(1543,12617969311018801094687),(1544,10604380193),(1546,26296202859679909463449614),(1547,1504264403250921486),(1548,927828388952268815),(1551,96768768688283),(1557,98967590600768),(1561,15705260096),(1564,101716571013289),(1569,129207784300717),(1572,26296534923593984359268377),(1573,102264782659642),(1575,119856968712281),(1576,129207784521915),(1579,103366643679391),(1583,16926990787607296603275286),(1585,7969961829223346978968),(1587,10551893420373096783894),(1588,15772377245),(1589,13577348635934797389872),(1592,990912328639144093),(1594,14362542169),(1595,255041945181199821217651351566),(1597,963883580156223566),(1602,1058472916629209118),(1605,31133086873890827477975062),(1607,113260301525022),(1610,127008760987814),(1616,1058472370632253582),(1617,8634098664021563957402),(1618,1058449279075877039),(1624,13872496542763753201720),(1627,120410080764061),(1634,128657491869774),(1640,8523413693231168676009),(1642,4464580488031405129753),(1644,102816485359770),(1647,927840490828922958),(1648,8486430115490425069607),(1651,15704998003),(1652,118208171548817),(1653,8486186877128538316823),(1654,69518842685763405895426071),(1656,1035927977906790439),(1661,11806425149670160719904),(1662,5313130711024602046502),(1663,23878056036510077672480790),(1664,2398328957001978265617),(1666,9664077871),(1673,927820692370874383),(1674,36574175471424535349559328),(1683,34155548960842945191600160),(1684,15938405764483546472462),(1688,747805852612901954708832616486),(1690,1855545174051389472),(1695,1072111387911702669827462397966),(1696,8043744286519219970071),(1697,26296534905579585715617823),(1709,106691651544554202632413198),(1711,19647258430245742634549270),(1712,13872496536164938293303),(1713,15705260144),(1715,927841584031473721),(1719,34155401386880458299793430),(1720,411078048925822023393198867443441444667426),(1721,12483190848),(1727,128656686399566),(1730,409871548636438542),(1731,15704998008),(1732,128655343992862),(1733,7600896314764337471503),(1734,15705260152),(1736,128658297274470),(1737,13873000948669052624951),(1738,128655344189494),(1740,1058466322848464911),(1742,129207314407581),(1744,10604445729),(1748,98967590600816),(1751,1035894442332856384),(1752,1585380328733376544),(1753,86871620321313),(1754,8043708236831480209423),(1756,15704998000),(1757,128658297012326),(1761,119860593377358),(1775,1058466322848006215),(1776,102264246001680),(1778,102264782872600),(1780,128655343943704),(1781,119859250855952),(1787,12483190896),(1789,14362214489),(1790,12483231859),(1792,117660227149882),(1797,129204428857489),(1801,102264782405665),(1803,12282355879),(1811,1400667868462891030),(1813,819738700904136727),(1814,31133086873890827478319136),(1818,2398324453952576544793),(1820,113261912113209),(1832,1585329197147611168),(1837,11142342363015744405542),(1838,1072087206259336866963938205728),(1848,120409074000029),(1856,54103894832584708849975328)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4cc6c582010355 0x1f441f887810fae 0x26fc4998032807f 0x193c328847b08fa) (w 0xfc428d84151542 0x3470081748067 0x9647058dea80ef 0xfc59780350482)) (q (w 0x146c4d187d507e2 0x1f443ed87e30fbe 0x312c08d8004807f 0x1f8c3c087d70e42) (w 0xfec12c8b2e800b 0xfd4035835281e3 0x1ae4d180f30992 0x3ce1f0899b05a9))) (q (q (w 0xfd41cc814f050d 0x17418e806b01e6 0x193202ec9a3111a 0x3ce04c806b8b8e) (w 0x37ac02e8035034e 0x1dc02ec51b01e2 0x1f543f187d7000a 0xd5c3ef803f0f66)) (q (w 0xdc01687db003e 0x7ac13d40058022 0xb8c182830704ae 0x1e2c5f58033165e) (w 0x237c28d85a51062 0x190c46c88f31b86 0x44470801f0efa 0x166201fc02d000a)))) (q (q (q (w 0x1741138c4f0252 0x146c321877d0b4a 0xb8c13d405d91b2 0x17447040779abe) (w 0x237c03b8d41003e 0x7c3be8643007e 0xdc00880050b4a 0xa5c5e64005805a)) (q (w 0x2b3c2988668807f 0x101c25584b280bb 0x33e067831c8237 0x28c3188a670e72) (w 0x1a7c35d8137013a 0x4a614b88630236 0x27403b811b0fbd 0xb1c1e98695007e))) (q (q (w 0x2745e6403f8676 0x4a401f888f026e 0xfe1e982970676 0x59c5ca83f1098d) (w 0xd3c1bd89590852 0x213c42c88630f96 0x454002848b0022 0x1a54301867707a6)) (q (w 0x53e0168137111e 0x11cc29c8e5110a9 0x255434a814f02af 0x68c09b8601111e) (w 0x441e9803f001a 0xdc0028115005a 0xc40f403f8a5a 0x299c0678726829f))))) (q (q (q (q (w 0x1dc04e80a30c62 0xcec08b82c70fa2 0x68c03b40cf852e 0xdc3dc87d11c72) (w 0x53c067800d0006 0x1408a802d007e 0x2ad4006403f806e 0xa5403bc261058e)) (q (w 0x13946c380011b2a 0xb40028115007e 0x62002c0370022 0x28cc16a401986b6) (w 0x14200402d863a 0x3434880ea807f 0x3b43a281b90fce 0x8ca067c7cd01d2))) (q (q (w 0xa5423484d9068e 0x221c09b801f013a 0x46c34f86950d76 0xdc01f80cf052e) (w 0x1fe400887e70fea 0xcd455b40eb800a 0x3ac00640ed88e6 0x1fd459b80cf01da)) (q (w 0x1f343c180370fce 0xfc00887f10ff2 0x30c01f8003000a 0xc3f34005800a) (w 0xde0af80048023 0x31a4061403f8802 0x1401b81330542 0x62c1964005807e)))) (q (q (q (w 0x95c19440378baa 0x33e23b87d0807f 0x36201fc2c3007d 0x121c15b404b8096) (w 0x3ae0c381da81b3 0x35e20584ab01ad 0x2bc054810306a9 0x9f419540af8166)) (q (w 0x69c02482a9054e 0xc7408e802c81db 0x1084016c2d506b6 0x3b409d4103953a) (w 0x45635d863f026e 0x178a08ec2cb0b31 0x131a028c05105a6 0xfc4203834f0312))) (q (q (w 0x2a0a099c47108da 0xebc070414f93fe 0x1aac14a40e18212 0x4cc00641678236) (w 0x18fc0a141338236 0x12ac6d841438d16 0xa5c2bd80bb14fe 0x93c0d3822c82eb)) (q (w 0x1d5c37b8753008e 0xd3c06a41878e92 0x1c8408e87e281ab 0x62e13a829c823b) (w 0xd20c6c041028d 0x8fc01a4197846e 0x6e60fe80348347 0xd20dbc1b70069)))))) (q (q (q (q (q (w 0x16401a405f80be 0x6ce0d9803480b3 0xd20e0c25d0069 0x288401a41c3948e) (w 0x7461128ad4839b 0x2fa20ecc98f0069 0x2e3c01a41db844a 0x7ae60f803483c3)) (q (w 0xd20f6cc390069 0x2f1401a41f391d6 0x7f611283fe83f7 0xd2100c9250069) (w 0x262c01a420f8c6a 0x88e70580348443 0xd2113c98d0069 0x310c01a4205840a))) (q (q (w 0x8d615780348467 0xd20b2c1650069 0x329401a423792a6 0x8f650880348473) (w 0xd211fc3730069 0x9ac01a42478862 0x94611283d8849f 0xd212bc4450069)) (q (w 0x4fc01a40d181a2 0x56e0ad8034827f 0xd2044c0890069 0x8942b24017802e) (w 0x97670b803484b7 0xd2032c0650069 0x58c01a42698c96 0x9ae5e5803482c7)))) (q (q (q (w 0xd20e9c22503a5 0x6f401a400b8016 0x48e0918034837b 0xd20b6c16d0069) (w 0xc401a41e583ca 0xd60c880348063 0x32820c8c01b0019 0x2c6c24e422580c2)) (q (w 0x1c842c6811d08f2 0xc561411d8fc6 0xe3c041427b800a 0x24cc72884d10322) (w 0x1b74372899712b6 0x1cea041c51b0b32 0xcc25983090986 0x20c23981910ed6))) (q (q (w 0x1da46478ac30b4a 0x14b43bb857d04f6 0x1dec3b7875d0ec6 0x1417d87650ee6) (w 0xc03c427d853e 0x5dc084820484ff 0x2640788de51bc2 0x1d0c33f8015078a)) (q (w 0x146c03c86230b3a 0x1f5c3ed87df0fa2 0x14b42cf8d73058e 0x8166fe827f04fa) (w 0x9fe13e829f04d1 0xa7c1ab80f30f99 0x3ce0d387e30a36 0x26fc1f283e90ac5))))) (q (q (q (q (w 0xa0646886e3068e 0x5c43e98d6113ca 0x934079801b0322 0xd5c28d827f034e) (w 0x1f6c3ef87e30f9a 0xf4c1028005053e 0xa3e00184008513 0x2384148c51b0b8d)) (q (w 0x45e14f8117139e 0xc2398ae711c1 0x2643268117001a 0xc46f4117858e) (w 0xa2410285a5022e 0x234208bc27f051e 0x146c0d3805b1bbe 0xea448b86a11132))) (q (q (w 0x16c14085988527 0x273c470867d0a36 0xb1c14f824d0526 0x2d8c1d4891680b7) (w 0x11cc2d2805b11be 0x9f413f81170322 0x265202dc28f0512 0x141c18483471b32)) (q (w 0x1acc48b84d90eb6 0x236472e83a9081a 0x89208bc863049a 0x9fc67881170036) (w 0xa24147805b10b2 0x35202dc27d053e 0x10040b387e908e6 0x2cdc3f3851b034e)))) (q (q (q (w 0x1f343c187f10fea 0xba44ed4117853e 0x9340d380f311de 0x59e04c8649115e) (w 0x23841f8811b0791 0x19444998167102e 0x9fc02d82050132 0x23f4215800c8237)) (q (w 0xebc25584c30832 0x1f7c46f810916fa 0x45c163827d0236 0x45e13f805b040a) (w 0x196c13280070cd9 0x1ac41dc863f0cf2 0x26cc2d2804d0d66 0x1a4428d81a701b6))) (q (q (w 0x1fc43fa8b370fce 0x244a003c7cd0f06 0x18fc3e8836505c6 0x2344373834f0ca6) (w 0xb1c28d81a71ac2 0x3674470404d88e6 0x367446f40db8d42 0x9f406d804d16c6)) (q (w 0x45c00d8191000e 0x1e296805b04fe 0x1a7c36781331ca1 0x23642d28e5d0cf6) (w 0x216440f87e30a5a 0x1363fc8863049a 0x1342248d9d11b1 0x9f402d827f000e))))))) (q (q (q (q (q (q (w 0x11940164007840a 0xa9c33789fa809b 0x16e0d38949110e 0x128a06dc6910369) (w 0x3ec09141178816 0x1f3433f81710dfe 0x129c02080d68237 0x3a41d48417144a)) (q (w 0x253458940d795ca 0x42420b4133864a 0x243b1806100f2 0x3782030c0070b3e) (w 0xca412082590446 0x188c2ce8743002a 0x1f341ab87df0fa2 0x167c29687d70fc6))) (q (q (w 0x15f2030c061053e 0x46a0b8c0070012 0x18603081710b3e 0x14b400a80030fa1) (w 0x16743a187e30fae 0x1f7c04c80790c46 0x18414f87cd06ae 0x188c33f40618b3e)) (q (w 0x2eba030c59f00c2 0x3c625872108c2 0xa7c106809d0176 0x18418f8009190a) (w 0x157a08dc7e3000e 0x146444e82a7148a 0x2ee40cf82410a96 0x70c10786af084a)))) (q (q (q (w 0x2ec0078aeb08c2 0xc7c14f820d013a 0x1c0048061190a 0x8840bb80c482e3) (w 0x15444ff814f04be 0x8cc03281b3033a 0x5c446c4065863e 0x2464280650016)) (q (w 0x2e030829f000e 0x1f44032c3e9138d 0x3804499835d09ae 0x1f7c04c811b0ca2) (w 0x2464287cd06ae 0x1c030800b053e 0xc7c128820c8237 0xc7c2068400829f))) (q (q (w 0x2dfc13080dc82e3 0x160431f82d5053a 0x230434f80551536 0x1f9c59b8e510802) (w 0x11cc18f87f502e2 0x184005814f001a 0x5c206ec29f000e 0x1d7a0b8c00700c2)) (q (w 0x6d604e8459068e 0x5240bb8d1304b5 0xb545bf819f036a 0x2a6c16b85d512b6) (w 0x100434f869500aa 0x2bac0b887e71ca2 0xc7c3fa847301ba 0x3214005814f001a))))) (q (q (q (q (w 0x18414f80070012 0xb8c174826281bb 0x165a0b8c24d13b6 0x135c09086b700de) (w 0x252449986490dba 0x18c14e406f8c7a 0x1bc489826105c6 0x67c0b888471bf6)) (q (w 0x2a6c16a836916fe 0x3418f848b00aa 0x1c030800b029e 0x374163811b053e) (w 0x22946c985ec80c7 0x2640b8864d033e 0x374163806311be 0x184005814f001a))) (q (q (w 0x18e08d829f000e 0x15454d819f0071 0x1f8c14f88d902e2 0x1c030831f10c6) (w 0x8b201cc7f90016 0x67c0f482650422 0x1145bf88af1292 0x15454d8e3905aa)) (q (w 0x93401c88d90342 0x1fe43ca884f10c6 0x3427e80630fc6 0x184005831f029e) (w 0x1f4201cc29f000e 0x52202ac7df06ba 0x134434a895b036a 0xb5c59b8b7d0956)))) (q (q (q (w 0x5340048c850342 0xa7c003831f0016 0xe40c8847300c2 0x17b40eb81d080c7) (w 0x1002037c31f03c6 0xb72031c7f900c6 0xa9a06ec0e501be 0x37404e81b512a2)) (q (w 0x6d206fc29f033e 0x14640728d6112ba 0x58406f85ed0376 0x53418f816f08e6) (w 0xb1c14f806f0322 0x1d7c178863c81bf 0x37404e82a7001e 0x1bc01c814d033e))) (q (q (w 0x1c030800b063e 0x15d40c540dd853e 0x37464a81930d5e 0xa7c0038061063e) (w 0x36406f800a81bb 0x18400380390036 0x367420f40df80c6 0xaf40738097001e)) (q (w 0x11240b7816101ba 0x321406c806301be 0xe400d814d0012 0x1c030800b00de) (w 0x9342af4007853e 0x2e2a5865e8013 0x462007c00719cd 0x67c08940398306)))))) (q (q (q (q (q (w 0x194c31f83291226 0x1bfc6b080590dce 0x146c14a80f1001a 0x1f340078dbb09ca) (w 0x1f744798d870fbe 0xd5c003800104c2 0x1660028763053e 0x47452c8a9f0dfd)) (q (w 0x2294499800d1c02 0x19440ff894912b6 0xc9404e86490c9a 0x1c6c387cd01a6) (w 0x143b1829f06ae 0xc34b817480c3 0x3c0ff809d00da 0x1852031c0071b0e))) (q (q (w 0xfc194826704a6 0x1a7c14586530c7e 0x1f440678e511182 0x1840318e010006) (w 0xd5c3b1805909fa 0x361c4798261000a 0x1f5c3c0829f0002 0x1f7c3e680070fba)) (q (w 0x4240714059801e 0x15452c8de90dfe 0x34700809d014e 0x1944031806d1266) (w 0x2643ed88f30c9a 0x1f8c1ab80f30ec6 0x1c3ee829f000a 0x3c3e687df00b2)))) (q (q (q (w 0x4e220801280b3 0x130c07f812d04e9 0x1c14f816b0002 0x15c709867f029a) (w 0x3fc091405780b2 0x1c3c550830900f6 0xa540b380f102f6 0x3624163821d0052)) (q (w 0x36e42d189a31b76 0xa7c27280c31b0e 0x140078057000e 0x245c012813080b3) (w 0xd0a012c4c301fe 0x24cc04e8de914b2 0xc2432880d31892 0x36e401287550d6e))) (q (q (w 0x413080570b46 0xb1c4d18063001a 0xa7c00780070186 0xd740018d7e801f) (w 0xa4031817b001e 0x168c4d18d89058e 0x1640618d871b72 0x1e02b8007000a)) (q (w 0x8413d800f8f32 0x9626586928043 0x7a014c0050af9 0x1c0028761190a) (w 0x160028d890052 0x792014c007078d 0x1e202bc01f017e 0x95c00f405981c2))))) (q (q (q (q (w 0x70a030c0210692 0xa402b806104ba 0x16447284057800a 0x5434f86cf0132) (w 0x1f5c06787431a7e 0x16742cd824900ea 0x9346fe859f0c46 0x2fc01080571ae6)) (q (w 0x339a014c029000a 0x37dc014800500b2 0x3e00780048053 0x2fc00f805f03ed) (w 0x3a02bc005001e 0x15cc0064059803e 0x27405c8c0b1346 0x17c0fb803104d6))) (q (q (w 0x140db8057001a 0xa402c800f045e 0x1c19d877c801f 0x15e014801f0063) (w 0x1bec3e1896d01a9 0x1c3d9877f0f72 0x15c00680290042 0x2fc0ff4057803e)) (q (w 0x15c01480050062 0x18605f857a8063 0x49a031c1090295 0xb5c031809d0212) (w 0x1fe423980c30802 0x14018800d0052 0x67c1728e5a80df 0x22bc32985ed19f6)))) (q (q (q (w 0x243434f85191b2a 0x25b43e58e510c36 0x1c3d987b90df6 0xc402b80210052) (w 0x1ee007806f049a 0x1aba04bc0211afd 0x334466f80bf8aaa 0x25c29e831f0042)) (q (w 0x5dc37f40978052 0x34fc02080470292 0x15412a885d0d3e 0x3401087e30fa6) (w 0x25c1f88005049a 0x15c018806f00f6 0x16bc3574055801e 0x34fa061c31f16fa))) (q (q (w 0x361c42e869f02aa 0x93400680290186 0x1ec04b83f1000a 0x3c02b803100de) (w 0x24343ca80448187 0x84050404587e2 0x30c02288af1346 0x93427e802900aa)) (q (w 0xc4037807b012e 0x35c2022c00f00ae 0xe4141830705ca 0x13bc32985d519f6) (w 0x394430d82550d3e 0x11405c8c0b06ba 0x1c03d809707e2 0x3402b84fd000a)))))))) (q (q (q (q (q (q (q (w 0x3c037824d0062 0x1f1c030871a801f 0x36a2018c7df000e 0xc7c6688569017e) (w 0x36e400387c70042 0x1401480590062 0xa14012400f801e 0x19cc002814d00a6)) (q (w 0x22a010c007001e 0x19cc44c835101f6 0x840028007001e 0xcc2003c2e1000b) (w 0x1a4419186bb00ea 0x2b7452d847d0d9e 0x1fb43c18acf1572 0xa843a28daf0fce))) (q (q (w 0x1fd43b287f90f6a 0x152c57683950752 0x27c20d82370a92 0xb5c0de400f800a) (w 0x3e00f800f000a 0x15742c285830679 0x22944df8cb109fe 0x19ac28d864d0c9e)) (q (w 0x206c40f87871026 0x106c11b854b1ace 0x1d460b4021800a 0x1b141a78997001a) (w 0x9628d8ab915ba 0x3412080750389 0x185c09780e903d6 0x27c3e3877706de)))) (q (q (q (w 0x1aec0954029800a 0x158403a86cf105e 0x12841f8824100fa 0x1f2c0ad877b03d6) (w 0xea40148021004a 0x8dc2a58549072a 0x27c20d8aed0542 0x19aa010c005001e)) (q (w 0x1d4c1638025802a 0x216441f88170063 0xa8401480210f86 0x106c2a48aed0752) (w 0x3c04f852d0916 0x3440024021800a 0xcc402081bc8053 0x1d243358649111e))) (q (q (w 0x38e43dc87690f0e 0x3201cc0050052 0xd1c1a7846b097a 0x11628d8605159e) (w 0x1ddc1b7812f1055 0x15600287c70682 0xcec1638025010d 0x96002852d0916)) (q (w 0x9400684731c59 0x152c27881d9072a 0x96002804507e2 0x341a7815d0255) (w 0x3a40d18129033e 0x1f2c0ad877b002e 0x15404f8aed004a 0x20fc0184017800a))))) (q (q (q (q (w 0x15400b87c310b2 0xa8432e84e10072 0x122c57686110b4e 0x84007809f0a5a) (w 0x3e00f8007000a 0x1200bc1b90009 0x3c01140219ce2 0xc61388004804b)) (q (w 0x1201cc2030009 0x4340024045813e 0x166082800480af 0x12030c10b0009) (w 0x404002406f820e 0x1ee07e800480eb 0x12043c2f90009 0xc64002408b85fa))) (q (q (w 0x27e1808004812f 0x12050c00703dd 0xc5c00240c384e6 0x34618a8004819f) (w 0x1206ac8e70009 0x76400240d996da 0x37e5c6800481bb 0x12070c1f30009)) (q (w 0x31c4002408d811a 0x396576800481c7 0x34c2073c1fb0009 0x336400240f1800e) (w 0x3ee29b800481e7 0x1207cc00701f1 0x2cfc00240fd844e 0x406628800481ff)))) (q (q (q (w 0x12082c9a70009 0x8d4002410793e6 0x42e59280048213 0x12086cc570009) (w 0x8e4002411382ca 0x23e04780048237 0x1208ec4430009 0x6bc0024123952a)) (q (w 0x2960528004824f 0x12094c1410009 0x1154002412b847a 0x4be30b8004825b) (w 0xe4a098c0070b89 0x8fc0024141800e 0x52e2e780048293 0x120a7c3450009))) (q (q (w 0x56c002413f827e 0x56e556800482ab 0x12044c0890009 0x43c002415d9666) (w 0x586003830e821f 0x120b2c00708a1 0xe6c002416382c6 0x5ae4ba800482cf)) (q (w 0x120b7c17f0009 0x11bc002406980d2 0x5d60de800482e3 0x120bdccb70009) (w 0x1c0ef415182a2 0x62e114800482ff 0x120c9c3410009 0x5b40024095812a)))))) (q (q (q (q (q (w 0x3b600380ec800b 0x672003c0070229 0x2360ad808d039a 0x1e9c58a84110b75) (w 0x25c05284c31286 0x16dc07340a580b2 0xa5c271805714fe 0x456007802509ca)) (q (w 0x4941bd8395022d 0x55c2558859069e 0x255433b8695038e 0x180c447836f1c72) (w 0x2cc5728ab50c02 0x146c1a7805c822f 0x1f0c3dc87c512da 0x17600687c70f96))) (q (q (w 0x323c17d84730105 0x1d743b487730ef6 0x1a4455740838eee 0x108c1ca87e7166e) (w 0x22c23983030ae6 0x45c05980e902aa 0x984245805d0106 0x3c08a800d0002)) (q (w 0x3e0018017004a 0xa82012c0a501c9 0xa82041c00f0042 0x3e007808301ca) (w 0x20e01180c30001 0x4ba007c01f001d 0x2cc6454115802e 0x36441f8800d08e6)))) (q (q (q (w 0x2be46c68cc50136 0xa40078d630f46 0x11400781b1008a 0x16c401580dc822f) (w 0x32097c151024b 0x2be404d82c70266 0x1fd2099c7a31866 0x4bc099405580aa)) (q (w 0x27c130830302aa 0x22c00780970542 0x6244094117822e 0x4e40208174825f) (w 0x54600780788267 0x105427684070fcd 0x3720aac303012e 0x90427f854b005e))) (q (q (w 0x192434a81550236 0x4cc301888f137e 0xc4043402f81d2 0x23c01a8129157e) (w 0xd602280410462 0x1bc409c848f0d39 0x1bec3de87b9006a 0xbe4ff80e9005e)) (q (w 0x2cbc18182410235 0xbec3b2851b0066 0x1dbc3b48773191e 0x154296802f0ec2) (w 0xde42568332805f 0x140c26a84d70166 0x28dc34a82610552 0x38d40438d350c72))))) (q (q (q (q (w 0x4a41208601111e 0x4ac09983f1033e 0x207c41e80e1011e 0x22442c87cb0ff2) (w 0x154017884f0ef6 0x27fc26c804501d2 0x5440148117001e 0x2be404d8076805f)) (q (w 0x36340008c330f46 0x45c074802f0067 0x123c09a402f801e 0x2cc29c86830d0e) (w 0x11cc1f8834f0292 0x2d2405e872f1822 0x19cc0c882f710e6 0x7c0078029005e))) (q (q (w 0xa62398004801f 0x2e7420a86911515 0x27408983030196 0x3f4062800501ce) (w 0x9a4014800300ba 0x3c0b1800d00c2 0x53402f8146800b 0x160078061000a)) (q (w 0x11e2014c269001d 0x102407e402f8282 0x1bc13080e70606 0x30cc3d18d8d058e) (w 0x3c01480050002 0x17c0878146800b 0x7c0078005029a 0x3e01880f2800b)))) (q (q (q (w 0x14240bf804b1c71 0x65a014c0b30c7e 0xaa201ac1dd03ae 0x159c3e3404b93fa) (w 0x17e06d87f880ab 0x44203bc017013d 0x1e8c059885d058e 0x2e7457c8d8d1866)) (q (w 0x5c0c54087801a 0x70404d80868113 0xac65181b3048e 0x93c034808d03c2) (w 0x1dc0188089033a 0x21e00b8005022a 0x47c6d98a57018d 0x7b401a82470382))) (q (q (w 0x3440ce81b303c2 0x21c0a6801b0542 0x5c08a80310116 0x15c018c00500ee) (w 0x15c019403580f2 0x3a4002803500d2 0x1d415040338062 0x22a018c0310066)) (q (w 0xd240708045024a 0x1401881b70402 0x6dc1a480e1004e 0x9e00280310402) (w 0x9c0618017027d 0x5e00280310402 0x59c00740278212 0x1bc00b8005004e))))))) (q (q (q (q (q (q (w 0x10cc3da4005802e 0x3460c86910eca 0x8ac47781d4801f 0x54a00bc24d1cb6) (w 0x20fc00a40278d9e 0x69c0d280a901f2 0x29244da81c519c2 0x9340c182c70132)) (q (w 0x2fbc0784015800a 0x2fbc0b240318412 0xc467d40338416 0xc6126803f1cb6) (w 0xd60c181190f05 0xebc01fc0390a89 0x15e59b885c808b 0x112034c6210141))) (q (q (w 0x392022c0d90b5e 0x11403c40218042 0x1d601b869e808b 0x14e2011c0450045) (w 0x211a022cc6712ae 0x2627784f10012 0x29d203bc3ad0201 0x14e527817700a6)) (q (w 0x37a03cc16f0fe9 0x33ec115830303ce 0x1c9a043c6530baa 0x5aa00ecce1003a) (w 0xd8438f4089829a 0xf2a045ca8113de 0x23e011808d8182 0x1418f835f0ebd)))) (q (q (q (w 0x304106409f8046 0x313c0278b0e8143 0xe941f8835d04da 0x192432889971266) (w 0x23c05083710132 0x64c6d08aeb000a 0x13c0e2408f8046 0x9341d2835d04da)) (q (w 0x2bac00280a106e2 0x3a401181931b42 0x29ac09d408f811e 0x116434586bb0052) (w 0x10c3af819f068e 0x8c002831f190a 0x2b140e54029801a 0xd743bb83b10f8e))) (q (q (w 0x36845758371074a 0x344128c750052 0xa66d08005011e 0x2524535804f0039) (w 0x2641268649136a 0x23e011814e8087 0x7a050c26d06b9 0xa6014801f811e)) (q (w 0xa0c4df800b0475 0x180c0c081e70412 0x319c67f88a9124e 0x93427e8023009e) (w 0xb143dc400b800a 0x1b430040c18e4e 0x1ed43f387f9012a 0x1f1a04ac023190a))))) (q (q (q (q (w 0x1804126886300da 0x140278c67136a 0x33404c40c58046 0x31440d87b9103e) (w 0x8c6428005012a 0x1fc40a1805e812b 0x2bac152405f8e46 0x28c014800104c2)) (q (w 0x1d942ec86010c72 0x1439187e70f6a 0xf406240c79b42 0x2b32065caeb0046) (w 0x34640d80cd8532 0x32c39387b90146 0x2bac06240cb800a 0x1c9c06887b881b3))) (q (q (w 0xa4065882501b2 0x32e0638da1000a 0x64c0218ced1491 0x1402780230196) (w 0x10e6d080c715d6 0x8c021833b0135 0x23404d40438052 0x3040518c5f01d2)) (q (w 0x10c39387b919c2 0x368400280290046 0x22a021c0cb018e 0x13c478808504c2) (w 0x22e412800d000a 0x7431e894902d1 0x1c9c3dc80c118f6 0x209404588130f0e)))) (q (q (q (w 0xa400280cb0086 0x64a00ec0c71b42 0x368401180050142 0x31c3b082c50ed2) (w 0x1dda021c01d0e32 0x1d840218825019a 0x3684063801d0e32 0x20a00ec0050052)) (q (w 0x24a00ec01d0052 0x18410f83cb04c2 0x64c0cd83708053 0x1fe423f801b0fce) (w 0x1ed40118aeb0e46 0xd4403d80528087 0x44402b408b8d26 0x1fe402f808b0ff2))) (q (q (w 0x10c0068e2b15d6 0x1ed4002801d0046 0x17e255810a8087 0x10c06181050039) (w 0x10e02180830046 0x1f2a046c297176d 0xde444b83130c8a 0x13fc5978895085e)) (q (w 0x9346d883f106ba 0x193c4df8649115e 0x24e04c86511266 0x6c296808f074a) (w 0x10c00280230326 0xbc43140a195d6 0x24c3e387350536 0x85c0028023074a)))))) (q (q (q (q (q (w 0x2bac2968043011e 0x332017c0a1001a 0x42c04d4093814e 0xad43328359072a) (w 0x12ac1e0842f06f2 0x349c5748e51165e 0x265c126844d07e2 0x2432889330c92)) (q (w 0x6c04c864f137e 0x1ee401e80cc8013 0x7427e80090e4e 0x2bac01780050086) (w 0xf601181930036 0x1e6401481a70011 0xf4272809b074a 0x64c04c86491292))) (q (q (w 0x10c00e80230036 0x26575802f000a 0xd7439380930f71 0x8403887568053) (w 0x92c6b18863108e 0x31d401487c70e6a 0x2bac004800d0116 0x10c00e8005005e)) (q (w 0x144418180de8013 0x7fc130809d143a 0x6c01180010136 0xa628880de803b) (w 0x138c01485b7020d 0x40a5809b1712 0xbe71382a48053 0x358c1e7826103f1)))) (q (q (q (w 0x7c004403d810a 0x2832004c0090106 0x1b9c57587f908fe 0x1ed43f880a3000e) (w 0x49c0e987650e46 0x24002802307a6 0x16c41d6803e8087 0x33ac3b9403f81aa)) (q (w 0x11ac3cb805b054a 0x1426c834b18c6 0x1dc01182611292 0x192432688a5007e) (w 0x64c021824d0912 0x49c575800503a6 0xfe011800907a6 0x661f1801907c9))) (q (q (w 0x1fac16b809101ad 0x1c8c3da82ab08ea 0x49c412800d0eca 0x10e011800907a6) (w 0x12340d388e51069 0x134c20582a70956 0x2294499845700aa 0x1934328894912b6)) (q (w 0x335202ac00d0c92 0x2b14155800317ae 0x1f1c39a886310aa 0x3402a80990eee) (w 0x1da02acc75104a 0x15202dc023063e 0x49c002804315d6 0x2402d802307a6))))) (q (q (q (q (w 0xc04d403f807e 0x15601f80090087 0x303c3a2840b03e1 0xaac3f5814100e2) (w 0x1fb439187b50ff2 0x1de1e981270eca 0x1c7c3e3828d0f95 0x21601180050f7e)) (q (w 0x214045c0030079 0x20940068c7500ee 0x49c02a803f000a 0x3684011800907a6) (w 0x1bc10c809a807f 0x49c00281db0026 0x16c011803f07a6 0x943a240138012))) (q (q (w 0x3471580711866 0xfc3cc805b0026 0x8c00483d3024e 0x4e3fc87230fda) (w 0xf43ab80a501bd 0x211c06980710606 0x1405380cd10c6 0x16c009801d001a)) (q (w 0x49c01f879915d6 0x4e011800907a6 0x16c0098003079d 0x19445f40138012) (w 0x49c575803f0fea 0x1fe4391802307a6 0x7600480130fe2 0x7400480031865)))) (q (q (q (w 0x29244fc894e803b 0x961268cf100de 0x20d425882850ea5 0x135c57384d311aa) (w 0x1944499802508fe 0xa42012c0050132 0x9439c8731034e 0x23403980990c9a)) (q (w 0x2bac009803f000a 0x7401183d3024e 0x89401f40258012 0x1e6400480250026) (w 0x241e98127007e 0x22c00640138046 0x7400480050086 0x49c01f87990026))) (q (q (w 0x1a3c011800907a6 0x4e027807c8013 0x765b08499072d 0x3382012c0470a55) (w 0xf66a189b5009e 0x21545da88a113f5 0xfe3bb83b10536 0x1f9c007840b00f9)) (q (w 0x2e4a007c0051832 0xecc2708207057e 0x2ed40e485f919fe 0x2b14423803f0166) (w 0x1fd41d887911036 0xfe00280230eee 0x33fa021c0230119 0xf471c82c719e2))))))))) (q (q (q (q (q (q (q (w 0x14059800f049a 0xafc018400f801a 0x11cc57340318c92 0xbec3b987770ef6) (w 0x1143f8403d8eca 0x2b92022c7e70ff2 0x223c4a4805581da 0x1960598023000a)) (q (w 0x3e006800f007d 0x29ac12686fb0ab5 0x1f2c3e387b90f86 0x3c01e403f8f6a) (w 0x23c021800d007e 0x7c001852d000a 0x18e42e98054801f 0x8c00286270c56))) (q (q (w 0x123c2ac403d8166 0x83404e8043871a 0x35ba02ac023000a 0x15400680b308e6) (w 0x32140028c190fce 0x1fac02d87b50046 0x15600787f50ff2 0x27c16a8039180d)) (q (w 0x1c6011831f0842 0x25471c82c70015 0x16c0118c850166 0x582005c071001a) (w 0x29ac4b686fb1b0a 0x1dfc3df87b90f7a 0x321400780050016 0x1c402d80550046)))) (q (q (q (w 0xdbc05980948017 0x1c4006800b0f8e 0x2e0118c8500b6 0x274233846b0039) (w 0x2cdc10d83470086 0x1c0200ecc190fce 0x274505804d1106 0x1acc44380070d8a)) (q (w 0x40c07b84d90a06 0x69c28d8009003a 0x7600280230fe2 0x1a7c607848d0241) (w 0x2cc23980070d16 0x1fc43f5801d001a 0x3c01187b50ff2 0x207a00ec00b000a))) (q (q (w 0xa9a021ccf119fe 0x1924027894919c2 0x10c1638099136a 0x6b40164043849a) (w 0x141c4418347063a 0x26f435987150082 0x216467880070d36 0x1e0118009000a)) (q (w 0x98444182870059 0x252415382a51596 0x34044da86490082 0x136400382c70132) (w 0x93400480430206 0x6aa003c023000a 0x13c1f883391a52 0x213c3ca883d103e))))) (q (q (q (q (w 0x13c00a4055849a 0x6aa00ac0051022 0x29240e28ce10926 0x193c4df812f049a) (w 0xb7c03440718132 0x13fc105801500e2 0x22bc4df8035002e 0xb1c04c86490c9e)) (q (w 0x56002824d00aa 0x141c281851d015d 0x33c44778627146e 0x5e1e988590f2a) (w 0x221402081991595 0x19244578e5b0456 0x79c00b82c70132 0x13426c8427073e))) (q (q (w 0x2a423280150206 0x240118007013a 0x934005800f0a5a 0xc2003c005003a) (w 0x26f46a18065007a 0x213c42c879519e2 0x560598005049a 0x2b9441a84930241)) (q (w 0x194444780651266 0xb1c04c89b50c92 0x1c00680b3002a 0x934005800f0a5a) (w 0x227a003c005003a 0x9343dc86fb0672 0x249a00ac7bf0efe 0x93419689b5004e)))) (q (q (q (w 0x3bc2588194802f 0xb421f874106a6 0x14fa013c0090046 0x261c075802d8426) (w 0x124c07a818f068e 0xfa409b821507ca 0x186c04882d1059e 0x9c006896d15ce)) (q (w 0x1040248a691106 0x9342968023002e 0x146c3df877f000a 0x6a405b40178f96) (w 0x247c35980f50a06 0x240648005065a 0x1040fe8018804f 0x136421381e7004e))) (q (q (w 0x11340818465009a 0x1dfc0048023000a 0x6604e87c30f7e 0x1b9c09084ad05b5) (w 0xd1c01640278d3e 0xb7c1f280eb031e 0x194c1968cfb0082 0xfa41fc83f7004e)) (q (w 0x2b9c30d82d1059e 0x344b680ab0162 0x146c00a80170032 0x1efc3de87c30f96) (w 0x7412680070efe 0x14007852d0046 0x146c03540078016 0x1dcc3bd8099034e)))))) (q (q (q (q (q (w 0x1c3b2876105f6 0x1e002800b0046 0x72c249806500fd 0x2154562800d037e) (w 0x218c6fd883906de 0x8c3bb81930f8e 0x3c0058007000a 0x146c67e4007803e)) (q (w 0xb1c678400b8fea 0x1c63482a0801f 0x113c2948424802b 0x545a481f5068e) (w 0x2fc07d872f1856 0x6c002831f00b6 0x1c0c880b30046 0x2cdc3488964802b))) (q (q (w 0x105c20583950e5e 0x16426180e302f6 0x644239801b05ae 0x1c01182a105ee) (w 0x1aec07a813c802f 0x140c02586b30262 0xb2429786a909c2 0x10b460740198582)) (q (w 0x22944aa88c705b6 0x8b41fc83f70c4e 0x8c00c82450c5a 0x140d3851b0bae) (w 0x303a00cc0b308e6 0x13842098503133a 0x14bc0c786a905be 0x175c16082c90046)))) (q (q (q (w 0x760598005034e 0x303c1a6848d0d09 0x1b14366895b1266 0x9dc477401f8166) (w 0x31ac2b1820b077a 0x12400e8245003e 0x11cc059851b0032 0x21cc00b8b49000a)) (q (w 0x14b43c187ed002a 0x1c05e82f70322 0x56003867302be 0xd3c2ea80510459) (w 0x234437380b5015a 0x69c28d8d610bae 0x1dcc17d824d08e6 0x543ae8765190a))) (q (q (w 0x8c00282f7017a 0x6443398c1100ce 0xe40b84015800e 0x1c15080150046) (w 0x4e0098004800f 0x82429986cf0cbd 0x249c4548037057e 0x5612680b3182a)) (q (w 0x4200bca1b0651 0x6601182970026 0x2cc2398d6f0021 0x1fe40028019001a) (w 0xc71c40198fea 0x93404e8013002e 0x140c981ff052e 0x5200ec2610046))))) (q (q (q (q (w 0x38e44278795009e 0x93400b89eb058e 0x56059800104c2 0x5440d836f0189) (w 0xc059800509fa 0x64000801d001a 0x660038c32802b 0x3413080b3002d)) (q (w 0x26c00082c7049a 0x6400ecd8d1ac6 0x560038005002a 0x1efc535807502f1) (w 0x3400187c7049a 0x1ed400280230676 0x543d180150f96 0x93400b4015800e))) (q (q (w 0x9e4b18c66803f 0x8c14b80130fe9 0x33844ed40118022 0x4e00280131c72) (w 0x13c013800f1501 0xa5c0098192801f 0x8c10f801104c2 0xc00a800709ca)) (q (w 0x1400180448023 0x3c40d40138166 0x14021800104c2 0x3400980030166) (w 0x3e00a80070022 0x340028015007d 0xc011800f0676 0x1400e8019001f)))) (q (q (q (w 0x1c3d1800f000e 0x27400f400f801e 0x8c00281ff0eee 0xdac04040118ec2) (w 0x1b7442e8d610b2e 0x252412682430d2e 0x5c50e806d005e 0x13f40118005054a)) (q (w 0xd743bb401388e6 0xc23980050ed2 0x461308011001a 0x1dcc0d389db0eed) (w 0x1400082610022 0xbec3b280070ec2 0x1c0078af90ef6 0xbd2007c0070106))) (q (q (w 0x2d2402c84c30076 0x2dac15085a1012e 0x1e0078c11000e 0x305c26a839500bd) (w 0x934043867b0d3e 0x1f9c6898d5a801f 0x3400183fb00ae 0x5dc05d8d050e02)) (q (w 0x1e4030814700c6 0x1fcc61987f90fea 0x460038009000a 0x328c294831b0a25) (w 0xac1df868b0246 0x26540ce8087033e 0x51c18180cf0082 0x184011810d028a))))))) (q (q (q (q (q (w 0x15ea00ac005049a 0x6600480230176 0x1bf4320809d002d 0x3c020804700c6) (w 0x3e126800104c2 0x1ee442e89351411 0x2e740078705103e 0x24002801502ee)) (q (w 0x23c008814b0002 0x560038019001a 0x341438882cd0651 0x4c04e814502ee) (w 0x1d5c40d879110c6 0x543e3836f108e 0x2406480050042 0x23c008800104c2))) (q (q (w 0x1c00c800d00c2 0xfa430940138006 0x1944662893310ba 0x5c04c835d013a) (w 0x341638473049a 0x26c3d18d8d1ac6 0x4c0008261000a 0x4604780070022)) (q (w 0x14a009c06f00a5 0x6c0ae8899021e 0x460038011029a 0x4c0048ce9000d) (w 0x69c0054013800e 0x1ed43f887f90fce 0x73c14180328017 0x26401a822b09fe)))) (q (q (q (w 0x194c2ea89bf064e 0x195434f869909de 0x2c5ce8d0504de 0x1c542588024802b) (w 0x33c440f875b107a 0x24cc2038816802f 0x61c328851b0962 0x22bc1638099165e)) (q (w 0x12c468a4019921a 0x643dc87410f86 0x5c48688af02b2 0x8c07f808d0326) (w 0x2e7468280070012 0x6e00280110016 0xe41a585b90a8d 0x4745db83af16fa))) (q (q (w 0x1f0a00ec023020a 0x19546da851b0032 0x7400b8473002a 0x2e74682852d000e) (w 0x1400d800d0016 0x57200ac0110026 0x9e200bc00902e6 0x2e7400d800d002a)) (q (w 0x4400280131a0a 0x109a00ac007002e 0x8c05d804d0072 0x4400a82250012) (w 0x1bc5274015800e 0x5e003800902ee 0x6640f8ce1140d 0x6400785711b19))))) (q (q (q (w 0x984006827900ba 0x2e7400580010052 0x4427280070046 0x1400a80171a0a) (w 0x61474087a28017 0xc61980011b1a 0x5400b8d050016 0x632000c011000a)) (q (w 0x2d7c5ce8c7700f6 0x4c0be8d051132 0x5340c886730112 0x4400380050002) (w 0x2e4037812c8003 0x2401180070002 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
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
  intro h48 h55 h59 h61 h67 h69 h73 h95 h97 h112 h125 h126 h128
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4087,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u69 Z1065 69),Z2044,Z3463⟩,⟨(R u1 Z420 1),(R u18 Z1297 18),Z2247,Z3706⟩,⟨(R u69 Z652 69),(R (R Z1499 u95 95) u125 125),(R (R Z2615 u55 55) u59 59),(R Z3903 u96 96)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1827 98),Z2965,Z3985⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z4114,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,(R u82 Z1119 82),(R (R Z2114 u73 73) u97 97),Z3524⟩,⟨Z517,Z1349,Z2320,Z3765⟩,⟨Z694,Z1617,Z2665,Z3924⟩,⟨Z922,(R u69 Z1882 69),(R u63 (R u61 Z3138 61) 63),Z4023⟩⟩,⟨⟨⟨Z300,Z4142,Z300,Z300⟩,Z1182,(R u98 Z2152 98),Z3582⟩,⟨(R (R Z559 u67 67) u73 73),Z1398,Z2364,Z3817⟩,⟨(R Z771 u95 95),(R u98 Z1739 98),(R (R Z2747 u119 119) u125 125),Z3944⟩,⟨Z970,(R u34 Z1922 34),Z3319,Z4043⟩⟩,⟨⟨⟨(R u69 Z341 69),(R Z4162 u120 120),(R u69 Z341 69),(R u69 Z341 69)⟩,Z1235,Z2211,Z3641⟩,⟨Z614,Z1447,Z2513,Z3861⟩,⟨Z789,Z1789,(R (R Z2883 u55 55) u64 64),Z3964⟩,⟨(R u82 Z1010 82),(R Z2006 u111 111),Z3380,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4095 u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z1081 18),(R (R Z2063 u112 112) u120 120),Z3488⟩,⟨(R u1 Z426 1),(R u18 Z1305 18),(R (R Z2275 u112 112) u124 124),Z3722⟩,⟨(R u69 Z659 69),Z1503,Z2623,Z3908⟩,⟨(R u18 Z887 18),(R u98 Z1837 98),(R Z2990 u62 62),Z3995⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),Z4119,(R u69 (R u65 Z232 65) 69),(R u69 (R u65 Z232 65) 69)⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2119 34),Z3540⟩,⟨Z524,(R (R Z1367 u31 31) u59 59),(R (R Z2328 u111 111) u125 125),Z3774⟩,⟨Z718,(R (R Z1631 u31 31) u64 64),Z2683,Z3929⟩,⟨Z936,Z1892,(R u128 (R u126 Z3214 126) 128),Z4028⟩⟩,⟨⟨⟨Z317,(R Z4146 u120 120),Z317,Z317⟩,Z1189,(R u98 Z2161 98),Z3614⟩,⟨Z565,Z1403,(R Z2377 u112 112),Z3829⟩,⟨(R (R Z775 u95 95) u111 111),Z1751,(R (R Z2752 u119 119) u125 125),Z3949⟩,⟨(R u18 Z981 18),(R u98 Z1937 98),Z3326,Z4047⟩⟩,⟨⟨Z362,Z1251,(R (R Z2222 u111 111) u123 123),Z3651⟩,⟨Z618,(R u61 Z1465 61),(R (R Z2539 u81 81) u97 97),Z3866⟩,⟨(R u48 Z793 48),Z1799,(R u61 Z2918 61),Z3969⟩,⟨Z1025,Z2011,Z3399,(R Z4068 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4104,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1089 18),Z2076,Z3495⟩,⟨(R Z483 u2 2),(R u82 Z1319 82),Z2285,Z3745⟩,⟨Z677,Z1532,(R (R Z2642 u119 119) u123 123),(R Z3914 u120 120)⟩,⟨(R u82 Z906 82),(R u98 Z1841 98),Z3091,(R Z4009 u120 120)⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),Z4125,(R u69 (R u65 Z239 65) 69),(R u69 (R u65 Z239 65) 69)⟩,Z1158,(R u34 Z2131 34),Z3559⟩,⟨Z530,Z1381,(R u48 Z2333 48),Z3791⟩,⟨Z722,(R u34 (R u1 Z1669 1) 34),(R u61 Z2708 61),Z3934⟩,⟨Z948,(R Z1899 u97 97),(R u128 (R u126 Z3218 126) 128),(R Z4032 u124 124)⟩⟩,⟨⟨⟨(R Z322 u5 5),(R Z4150 u124 124),(R Z322 u5 5),(R Z322 u5 5)⟩,Z1196,Z2179,Z3618⟩,⟨Z585,Z1412,(R (R u48 (R Z2456 u47 47) 48) u64 64),Z3833⟩,⟨Z780,Z1765,(R Z2778 u62 62),Z3954⟩,⟨(R u18 Z986 18),Z1955,Z3335,Z4053⟩⟩,⟨⟨Z401,Z1268,(R u48 Z2228 48),Z3670⟩,⟨Z628,Z1478,(R u34 (R u18 Z2560 18) 34),Z3875⟩,⟨(R u48 Z797 48),(R u34 Z1803 34),Z2946,Z3974⟩,⟨Z1051,(R u48 Z2019 48),Z3432,(R Z4073 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R Z165 u2 2),Z4109,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1107 82),Z2093,Z3505⟩,⟨(R (R Z509 u66 66) u73 73),(R u82 Z1328 82),(R u61 Z2296 61),Z3761⟩,⟨Z681,(R u126 Z1536 126),Z2647,Z3919⟩,⟨(R u82 Z912 82),Z1866,(R (R Z3096 u59 59) u64 64),Z4018⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R Z4129 u120 120),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,(R Z1178 u119 119),(R u34 Z2137 34),Z3575⟩,⟨Z544,(R (R Z1392 u95 95) u123 123),(R Z2354 u62 62),Z3800⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 (R Z1729 u2 2) 34),(R u61 Z2720 61),(R Z3938 u124 124)⟩,⟨(R (R Z964 u67 67) u81 81),(R u34 Z1911 34),(R u126 Z3223 126),Z4038⟩⟩,⟨⟨⟨Z334,(R Z4156 u124 124),Z334,Z334⟩,Z1202,(R (R Z2195 u47 47) u59 59),Z3633⟩,⟨Z608,Z1423,Z2488,Z3849⟩,⟨(R u48 Z784 48),Z1770,(R Z2802 u120 120),Z3958⟩,⟨(R u82 Z1000 82),(R (R Z1983 u47 47) u55 55),Z3352,Z4058⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z1286 u73 73) u81 81),Z2233,Z3686⟩,⟨(R Z643 u5 5),(R (R Z1495 u95 95) u125 125),(R u98 (R u82 Z2586 82) 98),Z3897⟩,⟨Z814,(R u34 Z1813 34),(R (R Z2959 u123 123) u125 125),Z3978⟩,⟨Z1058,(R u48 Z2028 48),Z3445,(R (R Z4077 u96 96) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4088,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u69 Z1069 69),(R Z2059 u112 112),Z3464⟩,⟨(R u1 Z421 1),(R u18 Z1299 18),Z2253,Z3716⟩,⟨(R u69 Z653 69),Z1500,(R (R Z2616 u55 55) u59 59),Z3904⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1828 98),Z2968,(R Z3987 u96 96)⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z4116,(R u69 (R u65 Z226 65) 69),(R u69 (R u65 Z226 65) 69)⟩,(R u82 Z1121 82),(R (R Z2115 u73 73) u97 97),Z3525⟩,⟨Z518,(R (R Z1363 u31 31) u59 59),(R (R Z2323 u111 111) u125 125),Z3769⟩,⟨Z695,(R (R Z1628 u31 31) u64 64),Z2670,(R Z3925 u96 96)⟩,⟨Z924,Z1886,(R u63 (R u61 Z3139 61) 63),Z4024⟩⟩,⟨⟨⟨Z308,Z4143,Z308,Z308⟩,Z1184,(R u98 Z2154 98),Z3589⟩,⟨(R (R Z560 u67 67) u73 73),Z1399,(R u126 Z2365 126),Z3823⟩,⟨(R Z772 u111 111),(R u98 Z1742 98),(R (R Z2748 u119 119) u125 125),Z3945⟩,⟨(R u18 Z971 18),(R u34 Z1923 34),Z3321,Z4044⟩⟩,⟨⟨⟨(R u69 Z342 69),(R (R Z4163 u120 120) u124 124),(R u69 Z342 69),(R u69 Z342 69)⟩,Z1236,(R (R Z2217 u111 111) u123 123),Z3642⟩,⟨Z615,(R u61 Z1454 61),Z2525,Z3862⟩,⟨(R u48 Z790 48),(R (R Z1794 u67 67) u97 97),(R (R Z2884 u55 55) u64 64),Z3965⟩,⟨(R u82 Z1011 82),(R (R Z2008 u111 111) u119 119),Z3384,(R Z4063 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4097,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z1083 18),Z2064,Z3489⟩,⟨Z459,(R u18 Z1306 18),Z2276,Z3724⟩,⟨Z660,Z1512,Z2624,Z3910⟩,⟨(R u18 Z891 18),(R u98 Z1838 98),(R u126 Z2997 126),Z3997⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),(R Z4120 u120 120),(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2122 34),Z3542⟩,⟨Z525,Z1369,Z2329,Z3784⟩,⟨Z719,(R u34 (R u1 Z1663 1) 34),(R (R Z2699 u120 120) u124 124),Z3930⟩,⟨Z938,(R u69 Z1893 69),(R u128 (R u126 Z3215 126) 128),Z4029⟩⟩,⟨⟨⟨Z318,Z4147,Z318,Z318⟩,Z1190,Z2166,Z3615⟩,⟨Z571,Z1404,(R u48 Z2446 48),Z3830⟩,⟨(R (R Z776 u95 95) u111 111),Z1752,Z2753,Z3950⟩,⟨(R u18 Z982 18),(R u98 Z1942 98),Z3327,(R Z4048 u124 124)⟩⟩,⟨⟨Z377,Z1260,Z2223,Z3661⟩,⟨Z619,(R u61 Z1466 61),Z2541,Z3868⟩,⟨Z794,(R u34 Z1800 34),(R u61 Z2919 61),Z3970⟩,⟨Z1027,(R u48 Z2013 48),Z3418,(R Z4069 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4106,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1094 18),Z2077,Z3496⟩,⟨(R Z484 u2 2),(R u82 Z1322 82),(R u61 Z2286 61),Z3756⟩,⟨Z678,(R u126 Z1533 126),(R Z2644 u123 123),Z3915⟩,⟨(R u82 Z907 82),Z1850,(R (R Z3092 u59 59) u64 64),Z4011⟩⟩,⟨⟨⟨(R u69 Z244 69),Z4126,(R u69 Z244 69),(R u69 Z244 69)⟩,Z1161,(R u34 Z2132 34),Z3560⟩,⟨Z531,(R (R Z1389 u95 95) u123 123),Z2338,Z3792⟩,⟨Z724,(R u34 Z1714 34),(R u61 Z2709 61),Z3935⟩,⟨Z950,Z1905,(R u128 (R u126 Z3219 126) 128),Z4034⟩⟩,⟨⟨⟨(R u69 Z328 69),Z4153,(R u69 Z328 69),(R u69 Z328 69)⟩,Z1197,(R (R Z2191 u47 47) u59 59),Z3619⟩,⟨Z588,Z1413,(R (R u48 (R Z2458 u47 47) 48) u64 64),Z3842⟩,⟨(R u48 Z781 48),Z1766,(R u126 Z2787 126),Z3955⟩,⟨(R u82 Z997 82),Z1958,Z3337,Z4054⟩⟩,⟨⟨Z402,Z1274,(R u48 Z2229 48),Z3680⟩,⟨Z630,Z1479,(R u34 (R u18 Z2561 18) 34),Z3881⟩,⟨Z804,(R u34 Z1810 34),Z2947,Z3975⟩,⟨(R u69 Z1052 69),(R u48 Z2020 48),Z3434,(R Z4074 u96 96)⟩⟩⟩,⟨⟨⟨⟨Z184,(R Z4110 u120 120),Z184,Z184⟩,(R u82 Z1109 82),Z2096,Z3506⟩,⟨(R (R Z510 u66 66) u73 73),(R u82 Z1331 82),(R Z2298 u47 47),Z3762⟩,⟨Z690,(R u126 Z1545 126),Z2652,Z3920⟩,⟨(R u82 Z914 82),(R Z1877 u5 5),(R u63 (R u61 Z3135 61) 63),(R Z4019 u96 96)⟩⟩,⟨⟨⟨(R u69 Z275 69),Z4130,(R u69 Z275 69),(R u69 Z275 69)⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2145 98),Z3577⟩,⟨Z545,(R (R Z1393 u95 95) u123 123),(R u126 Z2361 126),Z3810⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1735 98),Z2732,Z3940⟩,⟨(R (R Z966 u67 67) u81 81),(R u34 Z1916 34),(R u126 (R Z3228 u125 125) 126),Z4039⟩⟩,⟨⟨⟨Z335,(R Z4158 u120 120),Z335,Z335⟩,Z1211,(R (R Z2196 u47 47) u59 59),Z3635⟩,⟨Z610,Z1428,Z2499,Z3854⟩,⟨Z785,Z1777,Z2878,(R Z3959 u124 124)⟩,⟨(R u82 Z1007 82),(R (R Z1984 u47 47) u55 55),Z3353,Z4059⟩⟩,⟨⟨(R u1 Z411 1),Z1288,(R u48 Z2235 48),Z3688⟩,⟨(R u69 Z646 69),(R (R Z1496 u95 95) u125 125),(R u98 (R u82 Z2587 82) 98),Z3900⟩,⟨(R (R Z826 u96 96) u112 112),(R u34 Z1814 34),(R (R Z2960 u123 123) u125 125),(R Z3979 u124 124)⟩,⟨(R u69 Z1059 69),(R u48 Z2031 48),Z3452,Z4079⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4091,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1076,(R (R Z2061 u112 112) u120 120),Z3465⟩,⟨(R u1 Z423 1),(R u18 Z1302 18),Z2258,Z3719⟩,⟨Z654,Z1501,(R (R Z2619 u55 55) u59 59),Z3906⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1829 98),Z2969,Z3989⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z4117,(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,Z1129,(R (R Z2116 u73 73) u97 97),Z3536⟩,⟨Z519,(R (R Z1364 u31 31) u59 59),(R (R Z2325 u111 111) u125 125),Z3771⟩,⟨Z703,(R (R Z1629 u31 31) u64 64),Z2671,Z3926⟩,⟨Z934,(R u69 Z1887 69),(R u63 (R u61 Z3140 61) 63),Z4026⟩⟩,⟨⟨⟨Z309,Z4144,Z309,Z309⟩,Z1186,(R u98 Z2157 98),Z3602⟩,⟨(R (R Z562 u67 67) u73 73),Z1400,(R u126 Z2374 126),Z3826⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2750 u119 119) u125 125),(R Z3946 u96 96)⟩,⟨(R u18 Z972 18),(R u98 Z1932 98),Z3324,Z4045⟩⟩,⟨⟨⟨Z346,(R Z4165 u124 124),Z346,Z346⟩,Z1247,(R (R Z2219 u111 111) u123 123),Z3644⟩,⟨Z616,(R u61 Z1456 61),(R (R Z2537 u81 81) u97 97),Z3863⟩,⟨Z791,(R (R Z1795 u67 67) u97 97),Z2912,(R Z3966 u96 96)⟩,⟨(R u82 Z1012 82),(R (R Z2009 u111 111) u119 119),Z3395,(R Z4065 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4099 u124 124),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1087 18),Z2065,Z3491⟩,⟨Z471,(R u18 Z1308 18),(R u61 Z2282 61),Z3726⟩,⟨(R u69 Z664 69),Z1514,Z2636,Z3912⟩,⟨(R u18 Z894 18),(R u98 Z1839 98),(R u126 Z2998 126),Z4002⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),Z4121,(R u69 (R u65 Z237 65) 69),(R u69 (R u65 Z237 65) 69)⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2125 34),Z3543⟩,⟨Z528,Z1370,(R u48 Z2330 48),Z3787⟩,⟨Z720,(R u34 (R u1 Z1666 1) 34),Z2700,Z3932⟩,⟨Z940,(R u69 Z1894 69),(R u128 (R u126 Z3216 126) 128),(R Z4030 u120 120)⟩⟩,⟨⟨⟨Z319,Z4148,Z319,Z319⟩,Z1191,Z2170,Z3616⟩,⟨Z572,Z1406,(R u48 Z2448 48),Z3831⟩,⟨Z777,Z1754,Z2756,Z3951⟩,⟨(R u18 Z983 18),(R u98 Z1943 98),Z3328,(R Z4050 u96 96)⟩⟩,⟨⟨Z378,Z1262,(R u48 Z2224 48),Z3665⟩,⟨Z621,(R u61 Z1467 61),(R u34 (R u18 Z2551 18) 34),Z3869⟩,⟨(R u48 Z795 48),(R u34 Z1801 34),(R u61 Z2929 61),Z3971⟩,⟨Z1038,Z2014,Z3420,(R Z4071 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4107,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1095 18),Z2089,Z3498⟩,⟨Z497,(R u82 Z1323 82),(R u61 Z2293 61),Z3758⟩,⟨Z679,Z1534,(R (R Z2645 u119 119) u123 123),(R Z3916 u124 124)⟩,⟨(R u82 Z909 82),Z1852,(R (R Z3093 u59 59) u64 64),(R Z4013 u124 124)⟩⟩,⟨⟨⟨Z247,Z4127,Z247,Z247⟩,(R Z1176 u95 95),(R u34 Z2134 34),Z3561⟩,⟨Z532,(R (R Z1390 u95 95) u123 123),(R u48 Z2342 48),Z3794⟩,⟨Z735,(R u34 Z1715 34),(R u61 Z2717 61),(R Z3936 u120 120)⟩,⟨Z952,(R u34 Z1906 34),(R u126 Z3221 126),(R Z4035 u96 96)⟩⟩,⟨⟨⟨(R u69 Z329 69),(R Z4154 u120 120),(R u69 Z329 69),(R u69 Z329 69)⟩,Z1199,(R Z2192 u47 47),Z3620⟩,⟨Z590,Z1415,(R (R u48 (R Z2459 u47 47) 48) u64 64),Z3847⟩,⟨Z782,Z1768,(R u126 Z2788 126),Z3956⟩,⟨(R u82 Z998 82),(R (R Z1979 u47 47) u55 55),Z3339,Z4055⟩⟩,⟨⟨Z404,(R (R Z1282 u73 73) u81 81),(R u48 Z2230 48),Z3683⟩,⟨Z631,Z1481,(R u98 (R u82 Z2577 82) 98),Z3895⟩,⟨Z805,(R u34 Z1811 34),Z2948,Z3976⟩,⟨Z1053,Z2021,Z3437,(R (R Z4075 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨Z185,Z4111,Z185,Z185⟩,(R u82 Z1113 82),Z2102,Z3517⟩,⟨Z512,(R u82 Z1332 82),Z2307,Z3763⟩,⟨Z691,(R u126 Z1546 126),Z2653,Z3922⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1880,(R u63 (R u61 Z3136 61) 63),Z4020⟩⟩,⟨⟨⟨(R u69 Z282 69),(R Z4131 u124 124),(R u69 Z282 69),(R u69 Z282 69)⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2148 98),Z3578⟩,⟨Z548,Z1394,Z2362,Z3813⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1736 98),Z2733,Z3941⟩,⟨(R (R Z967 u67 67) u81 81),(R u34 Z1917 34),Z3317,Z4040⟩⟩,⟨⟨⟨Z336,Z4159,Z336,Z336⟩,Z1214,Z2198,Z3637⟩,⟨Z612,(R (R Z1442 u96 96) u124 124),Z2511,Z3858⟩,⟨(R u48 Z786 48),Z1778,(R (R Z2880 u55 55) u64 64),Z3961⟩,⟨(R u82 Z1008 82),Z1985,Z3359,Z4060⟩⟩,⟨⟨(R u1 Z414 1),(R u18 Z1290 18),(R u48 Z2240 48),Z3690⟩,⟨Z647,(R (R Z1497 u95 95) u125 125),Z2594,Z3901⟩,⟨(R (R Z827 u96 96) u112 112),(R u34 Z1815 34),(R (R Z2961 u123 123) u125 125),Z3981⟩,⟨(R u69 Z1063 69),Z2034,Z3460,Z4081⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4093,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R u18 Z1077 18),(R (R Z2062 u112 112) u120 120),Z3467⟩,⟨(R u1 Z424 1),(R u18 Z1303 18),(R (R Z2270 u112 112) u124 124),Z3721⟩,⟨(R u69 Z658 69),Z1502,(R (R Z2620 u55 55) u59 59),Z3907⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1836 98),Z2981,Z3993⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z4118,(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,Z1135,Z2117,Z3539⟩,⟨Z522,(R (R Z1366 u31 31) u59 59),(R (R Z2326 u111 111) u125 125),Z3773⟩,⟨Z716,(R (R Z1630 u31 31) u64 64),Z2673,Z3928⟩,⟨Z935,(R u69 Z1888 69),(R (R u61 Z3149 61) u62 62),Z4027⟩⟩,⟨⟨⟨Z310,(R Z4145 u120 120),Z310,Z310⟩,Z1187,(R u98 Z2160 98),Z3613⟩,⟨(R (R Z564 u67 67) u73 73),Z1401,(R u126 Z2375 126),Z3828⟩,⟨(R (R Z774 u95 95) u111 111),Z1746,(R Z2751 u125 125),Z3947⟩,⟨(R u18 Z973 18),(R u98 Z1936 98),Z3325,(R Z4046 u120 120)⟩⟩,⟨⟨Z353,Z1248,(R (R Z2221 u111 111) u123 123),Z3649⟩,⟨Z617,(R u61 Z1457 61),(R (R Z2538 u81 81) u97 97),Z3864⟩,⟨(R u48 Z792 48),(R (R Z1796 u67 67) u97 97),(R u61 Z2917 61),Z3967⟩,⟨Z1023,(R (R Z2010 u111 111) u119 119),Z3397,(R Z4067 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4103,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1088 18),Z2068,Z3493⟩,⟨Z472,(R u82 Z1316 82),(R u61 Z2284 61),Z3741⟩,⟨Z671,(R Z1525 u62 62),(R (R Z2641 u119 119) u123 123),Z3913⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1840 98),(R Z3015 u124 124),Z4007⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),(R Z4122 u124 124),(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2128 34),Z3553⟩,⟨Z529,Z1375,(R u48 Z2331 48),Z3789⟩,⟨Z721,(R u34 (R u1 Z1668 1) 34),(R u61 Z2705 61),Z3933⟩,⟨Z941,(R u69 Z1898 69),(R u128 (R u126 Z3217 126) 128),Z4031⟩⟩,⟨⟨⟨Z320,(R Z4149 u124 124),Z320,Z320⟩,Z1192,Z2172,Z3617⟩,⟨Z574,Z1407,(R u48 Z2453 48),Z3832⟩,⟨Z778,Z1763,Z2757,Z3953⟩,⟨(R u18 Z985 18),(R u98 Z1948 98),Z3333,Z4051⟩⟩,⟨⟨Z400,Z1265,Z2226,Z3668⟩,⟨Z622,(R Z1468 u31 31),(R u34 (R u18 Z2557 18) 34),Z3872⟩,⟨(R u48 Z796 48),(R u34 Z1802 34),(R Z2936 u59 59),Z3973⟩,⟨(R Z1048 u5 5),(R u48 Z2016 48),Z3424,(R Z4072 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4108,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1103 82),Z2091,Z3500⟩,⟨Z498,(R u82 Z1325 82),(R u61 Z2295 61),Z3760⟩,⟨Z680,(R u126 Z1535 126),(R (R Z2646 u119 119) u123 123),Z3918⟩,⟨(R u82 Z910 82),Z1854,(R (R Z3094 u59 59) u64 64),Z4017⟩⟩,⟨⟨⟨Z262,Z4128,Z262,Z262⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z2135 34),Z3572⟩,⟨Z536,(R Z1391 u123 123),(R u48 Z2344 48),Z3795⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1723 34),(R u61 Z2718 61),Z3937⟩,⟨Z961,(R u34 Z1910 34),(R u126 Z3222 126),Z4036⟩⟩,⟨⟨⟨(R u69 Z330 69),Z4155,(R u69 Z330 69),(R u69 Z330 69)⟩,Z1200,(R (R Z2193 u47 47) u59 59),Z3632⟩,⟨Z595,Z1418,(R (R u48 (R Z2460 u47 47) 48) u64 64),Z3848⟩,⟨Z783,Z1769,(R u126 Z2799 126),(R Z3957 u120 120)⟩,⟨(R u82 Z999 82),(R (R Z1982 u47 47) u55 55),Z3341,Z4057⟩⟩,⟨⟨Z405,(R (R Z1285 u73 73) u81 81),Z2231,Z3684⟩,⟨Z634,Z1490,(R u98 (R u82 Z2583 82) 98),Z3896⟩,⟨Z808,(R u34 Z1812 34),Z2958,(R Z3977 u120 120)⟩,⟨(R u69 Z1057 69),(R u48 Z2025 48),Z3439,(R Z4076 u96 96)⟩⟩⟩,⟨⟨⟨⟨Z187,(R Z4112 u124 124),Z187,Z187⟩,(R u82 Z1115 82),(R (R Z2112 u73 73) u97 97),Z3521⟩,⟨Z513,Z1341,Z2309,Z3764⟩,⟨Z692,(R Z1547 u96 96),Z2664,Z3923⟩,⟨Z917,Z1881,(R u63 (R u61 Z3137 61) 63),Z4022⟩⟩,⟨⟨⟨Z287,Z4141,Z287,Z287⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2151 98),Z3579⟩,⟨Z557,Z1395,(R u126 Z2363 126),Z3816⟩,⟨Z751,(R u98 Z1737 98),Z2745,Z3943⟩,⟨(R (R Z969 u67 67) u81 81),(R u34 Z1918 34),Z3318,Z4042⟩⟩,⟨⟨⟨(R u69 Z340 69),(R Z4160 u124 124),(R u69 Z340 69),(R u69 Z340 69)⟩,(R (R Z1234 u96 96) u120 120),Z2205,Z3639⟩,⟨Z613,(R (R Z1446 u96 96) u124 124),Z2512,Z3860⟩,⟨(R u48 Z787 48),Z1780,(R (R Z2881 u55 55) u64 64),Z3963⟩,⟨(R u82 Z1009 82),(R (R Z2005 u111 111) u119 119),Z3375,(R Z4061 u120 120)⟩⟩,⟨⟨(R u1 Z417 1),(R u18 Z1293 18),(R u48 Z2242 48),Z3697⟩,⟨Z648,(R Z1498 u125 125),Z2604,Z3902⟩,⟨(R (R Z829 u96 96) u112 112),(R u98 Z1826 98),(R (R Z2964 u123 123) u125 125),Z3983⟩,⟨Z1064,Z2041,Z3462,Z4083⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
