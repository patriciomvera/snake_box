import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2386820 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 138548935098396) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1053937981860438178) (lf 1504253957890424846) (lf 136905641074869)) (node (node (lf 113811198697607) (lf 136352327729216) (lf 113811198697607) (lf 113811198697607)) (lf 7852171315) (lf 48934106587159) (lf 3473695)) (node (node (lf 828750302635262088) (lf 138555109113976) (lf 828750302635262088) (lf 828750302635262088)) (lf 3422904347) (lf 6376054863) (lf 3277139)) (node (lf 123705863905425) (lf 47834057990151) (lf 130307900137643) (lf 3375485))) (node (node (node (lf 9597689991) (lf 15436374118) (lf 9597689991) (lf 9597689991)) (lf 15906250925) (lf 15101173905) (lf 16712106168)) (node (node (lf 5570453523) (lf 128656685744206) (lf 5570453523) (lf 5570453523)) (lf 31339772796967) (lf 48934106603545) (lf 3309867)) (node (lf 119857170497674) (lf 68723839311917) (lf 128658297348258) (lf 3342685)) (node (lf 434221) (lf 1646665) (lf 132507057873069) (lf 100065222246416))) (node (node (node (lf 2885902347) (lf 14631157850) (lf 2885902347) (lf 2885902347)) (lf 106114751783085) (lf 63228026183699) (lf 139104597409980)) (node (node (lf 1677910023) (lf 126458467762266) (lf 1677910023) (lf 1677910023)) (lf 66524279136309) (lf 51133398212635) (lf 3440955)) (node (lf 2214780943) (lf 1499311) (lf 128108608643239) (lf 3211625)) (node (lf 127005875314855) (lf 58829174300683) (lf 64329148424243) (lf 10939990040))) (node (node (node (lf 95118293082253) (lf 126456051843126) (lf 95118293082253) (lf 95118293082253)) (lf 3691421747) (lf 1089988771796639890) (lf 3350935)) (node (node (lf 819738705199775878) (lf 16643981413) (lf 819738705199775878) (lf 819738705199775878)) (lf 136901614297257) (lf 68725718605901) (lf 3260741)) (node (lf 6509830169) (lf 614467) (lf 136904835915945) (lf 3391859)) (node (lf 11879653543) (lf 1679437) (lf 66528306159701) (lf 10469269532)))) (node (node (node (node (lf 1204363) (lf 12215148598) (lf 1204363) (lf 1204363)) (lf 4094009387) (lf 13893165199) (lf 1135041812513849524)) (node (node (lf 9731956873) (lf 14630469699) (lf 9731956873) (lf 9731956873)) (lf 7852171285) (lf 12617996333166656897046) (lf 3195173)) (node (lf 6107144219) (lf 172627352436762) (lf 53332555800609) (lf 3408215)) (node (lf 1008911880453062800) (lf 98531217821732469624815622) (lf 1062978719843958954) (lf 3359103))) (node (node (node (lf 13355835527) (lf 1966243) (lf 13355835527) (lf 13355835527)) (lf 8707709976289488486540) (lf 16174882961) (lf 68727329366109)) (node (node (lf 12013723795) (lf 138552290541646) (lf 12013723795) (lf 12013723795)) (lf 1396146674501828646) (lf 66526426882121) (lf 3162419)) (node (lf 88521223397525) (lf 139101174472885) (lf 860261) (lf 3440993)) (node (lf 1482915) (lf 12101532535098123534344) (lf 139104396091597) (lf 117657408552976))) (node (node (node (lf 10403029131) (lf 15704899690) (lf 10403029131) (lf 10403029131)) (lf 132503030849705) (lf 120410953392339) (lf 8658067553)) (node (node (lf 3691175955) (lf 136354072559706) (lf 3691175955) (lf 3691175955)) (lf 66524279136297) (lf 12765570287405265141786) (lf 3178813)) (node (lf 1288047087359016974) (lf 35738222010401) (lf 1044962122311188646) (lf 3359083)) (node (lf 6715398561535624495238) (lf 99740291233316286277107722) (lf 1666395641519685682) (lf 10201096216))) (node (node (node (lf 1140973579) (lf 136351656640566) (lf 1140973579) (lf 1140973579)) (lf 7717969971) (lf 5973385299) (lf 3547567)) (node (node (lf 1253401) (lf 133056342933606) (lf 1253401) (lf 1253401)) (lf 136901614280857) (lf 68725987057741) (lf 3211591)) (node (lf 35736342732825) (lf 696393) (lf 1080992019110232232) (lf 3539315)) (node (lf 15637815465) (lf 7315496973) (lf 68727597867061) (lf 105563585773596)))) (node (node (node (node (lf 1105927) (lf 13825761358) (lf 1105927) (lf 1105927)) (lf 7315267629) (lf 13893214353) (lf 66528305946681)) (node (node (lf 11879587985) (lf 1966147) (lf 11879587985) (lf 11879587985)) (lf 16443154611) (lf 14430126278) (lf 3326245)) (node (lf 6107127819) (lf 4362575917) (lf 12987084341976450662432) (lf 3539287)) (node (lf 417827) (lf 118210990497927) (lf 68726792478797) (lf 3473791))) (node (node (node (lf 84122371432583) (lf 16644333688) (lf 84122371432583) (lf 84122371432583)) (lf 11879702671) (lf 1080977173958426768) (lf 14020102025498824900668)) (node (node (lf 14161436819) (lf 126458199326806) (lf 14161436819) (lf 14161436819)) (lf 12416639155) (lf 53332287332377) (lf 3408183)) (node (lf 103914386137229) (lf 139100905971869) (lf 57731273482311) (lf 3162467)) (node (lf 98967590600866) (lf 1646729) (lf 1135037413930401964) (lf 126453501706256))) (node (node (node (lf 11476787339) (lf 16912859260) (lf 11476787339) (lf 11476787339)) (lf 132504104607917) (lf 120410819158163) (lf 8657838145)) (node (node (lf 5838659591) (lf 128657893703776) (lf 5838659591) (lf 5838659591)) (lf 66524816023593) (lf 14698496154) (lf 3440961)) (node (lf 1288081172219478030) (lf 11806492703664571285536) (lf 66527500755017) (lf 3539307)) (node (lf 1384489) (lf 120410282221707) (lf 134706483585203) (lf 123155503644696))) (node (node (node (lf 5301723143) (lf 117660629778496) (lf 5301723143) (lf 5301723143)) (lf 133602945179827) (lf 7852499029) (lf 3244303)) (node (node (lf 84122774184073) (lf 133056611369066) (lf 84122774184073) (lf 84122774184073)) (lf 136901614182553) (lf 105181121531399715324264476) (lf 3342667)) (node (lf 53330676293657) (lf 1745097) (lf 59930565173323) (lf 3342709)) (node (lf 8560118009301034123400) (lf 1941709) (lf 139104933028083) (lf 119857237147676)))) (node (node (node (node (lf 4764852231) (lf 14631067738) (lf 4764852231) (lf 4764852231)) (lf 12684992683) (lf 16175079631) (lf 13872528070709319761976)) (node (node (lf 3422740499) (lf 119860592590926) (lf 3422740499) (lf 3422740499)) (lf 16443220149) (lf 14430027926) (lf 3309863)) (node (lf 120407060603019) (lf 8389107765) (lf 106993846205060452603936802) (lf 3440987)) (node (lf 1466531) (lf 127008023044231) (lf 13429720636300764741676) (lf 85771570872336))) (node (node (node (lf 1138699) (lf 12886327360) (lf 1138699) (lf 1138699)) (lf 1450033) (lf 63227757764691) (lf 16980541676)) (node (node (lf 954862087250813074) (lf 136353804124246) (lf 954862087250813074) (lf 954862087250813074)) (lf 100617327796375) (lf 103972048106303450790821912) (lf 3211577)) (node (lf 846763051944411276) (lf 1135012671898681500) (lf 1612345848116297766) (lf 3424615)) (node (lf 10846928731713944436742) (lf 58829174317131) (lf 16175145137) (lf 136349106503696))) (node (node (node (lf 13624500363) (lf 117659958689846) (lf 13624500363) (lf 13624500363)) (lf 132503030800529) (lf 133605092909203) (lf 3227907)) (node (node (lf 118207768879239) (lf 138553498501216) (lf 118207768879239) (lf 118207768879239)) (lf 101717107974297) (lf 53332555817037) (lf 3547567)) (node (lf 4362346525) (lf 12953526433) (lf 136905372803303) (lf 3342701)) (node (lf 7046766631) (lf 129207314768011) (lf 134156727763122) (lf 16107372568))) (node (node (node (lf 96216999387271) (lf 126456722931776) (lf 96216999387271) (lf 96216999387271)) (lf 1089971177462849698) (lf 16443416725) (lf 3375389)) (node (node (lf 720660063086346376) (lf 16644964472) (lf 720660063086346376) (lf 720660063086346376)) (lf 9150449853405433495704) (lf 794719) (lf 3457359)) (node (lf 123705863938201) (lf 47834058006599) (lf 1630362445917470762) (lf 3424633)) (node (lf 10994736873683535806474) (lf 43435743043599) (lf 139104664576181) (lf 128653330300956))))) (node (node (node (node (node (lf 1138823) (lf 1425443) (lf 1138823) (lf 1138823)) (lf 1053936882281627786) (lf 12322848423038629232654) (lf 139104664330421)) (node (node (lf 1187857) (lf 138551351017536) (lf 1187857) (lf 1187857)) (lf 4094107701) (lf 48934106488855) (lf 3490079)) (node (lf 1269787) (lf 1414163271698956314) (lf 778327) (lf 3293523)) (node (lf 123708011454617) (lf 56630151012359) (lf 129207851638955) (lf 3391869))) (node (node (node (lf 10134560903) (lf 15704342563) (lf 10134560903) (lf 10134560903)) (lf 12684992653) (lf 16174915729) (lf 16712007864)) (node (node (lf 10403094675) (lf 16107814990) (lf 10403094675) (lf 10403094675)) (lf 31339772796951) (lf 53332287348809) (lf 3326251)) (node (lf 1286173) (lf 68723839311901) (lf 133056343859362) (lf 3318163)) (node (lf 10773348927599370633250) (lf 5973286983) (lf 139104127639757) (lf 105562780467216))) (node (node (node (lf 5033385995) (lf 15033811040) (lf 5033385995) (lf 5033385995)) (lf 97318524526737) (lf 102157552558725185994768402) (lf 1056863)) (node (node (lf 3691192343) (lf 128657491050586) (lf 3691192343) (lf 3691192343)) (lf 35737953558569) (lf 12765570287955625001034) (lf 3473723)) (node (lf 6375612439) (lf 12886393006) (lf 127008828350631) (lf 3260777)) (node (lf 127004935774343) (lf 58829979607051) (lf 63228563054643) (lf 11678187544))) (node (node (node (lf 918828891648401546) (lf 128655075131446) (lf 918828891648401546) (lf 918828891648401546)) (lf 63225610018867) (lf 1089990970819895442) (lf 3449251)) (node (node (lf 963870386017198226) (lf 16912449637) (lf 963870386017198226) (lf 963870386017198226)) (lf 136901614297241) (lf 68725718605853) (lf 3293509)) (node (lf 4362346513) (lf 680003) (lf 136905372803273) (lf 3424627)) (node (lf 12416524455) (lf 6241755211) (lf 66528306159669) (lf 10940022812)))) (node (node (node (node (lf 1335435) (lf 12885426211) (lf 1335435) (lf 1335435)) (lf 3020251149) (lf 113813011087502) (lf 1135043461982617780)) (node (node (lf 9731940489) (lf 15033172035) (lf 9731940489) (lf 9731940489)) (lf 12416622771) (lf 12617996333166656798742) (lf 3227941)) (node (lf 221203) (lf 172626681348122) (lf 12987084341976450695256) (lf 3424599)) (node (lf 1008911880453030032) (lf 118211393167559) (lf 129758144315562) (lf 3383707))) (node (node (node (lf 11208417415) (lf 16241279011) (lf 11208417415) (lf 11208417415)) (lf 97318524510375) (lf 16175079569) (lf 68727329366077)) (node (node (lf 14161207443) (lf 119861129461846) (lf 14161207443) (lf 14161207443)) (lf 1396146674501828630) (lf 48934106505241) (lf 3277107)) (node (lf 103914654638235) (lf 106115557073053) (lf 893029) (lf 3490145)) (node (lf 1417385) (lf 1646791) (lf 139104396091565) (lf 119856431841296))) (node (node (node (lf 11476770955) (lf 1966254) (lf 11476770955) (lf 11476770955)) (lf 106114751783057) (lf 133605092925651) (lf 8658067521)) (node (node (lf 5838659603) (lf 138553095848026) (lf 5838659603) (lf 5838659603)) (lf 66524279136281) (lf 120410684874907) (lf 3350935)) (node (lf 1288081172622163990) (lf 11806208974138999439392) (lf 127558852591782) (lf 3391851)) (node (lf 8486285992611741450374) (lf 120410416455883) (lf 1666395090623021106) (lf 113259898847256))) (node (node (node (lf 1140973575) (lf 138550679928886) (lf 1140973575) (lf 1140973575)) (lf 63225610002451) (lf 6241820755) (lf 3383707)) (node (node (lf 31338296188951) (lf 136354877866086) (lf 31338296188951) (lf 31338296188951)) (lf 106115288604825) (lf 68725987057693) (lf 3342663)) (node (lf 35736342732817) (lf 696397) (lf 1117020816129196200) (lf 3178869)) (node (lf 12416524425) (lf 1679563) (lf 112434528969722038816768052) (lf 10469531676)))) (node (node (node (node (lf 1006706695) (lf 14362001443) (lf 1006706695) (lf 1006706695)) (lf 7315365933) (lf 15101190345) (lf 13872528070710125199448)) (node (node (lf 6493974569610265067656) (lf 16241279043) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12685090997) (lf 118211594469526) (lf 3162407)) (node (lf 745499) (lf 4362575901) (lf 1843360) (lf 3211609)) (node (lf 811043) (lf 127008023109831) (lf 68726792478765) (lf 3506559))) (node (node (node (lf 92919001391241) (lf 16912449571) (lf 92919001391241) (lf 92919001391241)) (lf 11745452199) (lf 1080987069563076752) (lf 14020102025498824769596)) (node (node (lf 86321931657363) (lf 128657222615126) (lf 86321931657363) (lf 86321931657363)) (lf 12416639143) (lf 66526963769417) (lf 3424567)) (node (lf 720662262378037388) (lf 139100905906333) (lf 57731273482279) (lf 3228003)) (node (lf 1368103) (lf 15638012041) (lf 1135039063399170220) (lf 128652524994576))) (node (node (node (lf 13624270987) (lf 105565330604086) (lf 13624270987) (lf 13624270987)) (lf 132503030833297) (lf 133604958691475) (lf 3162371)) (node (node (lf 5838921751) (lf 16107962464) (lf 5838921751) (lf 5838921751)) (lf 66524816023577) (lf 120410617757850) (lf 3473729)) (node (lf 1318945) (lf 11806492703664302850080) (lf 66527500754985) (lf 3178861)) (node (lf 3288670247) (lf 129207314800843) (lf 133605898215603) (lf 10201374744))) (node (node (node (lf 9961593089371192508422) (lf 119859653066816) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 133602810945683) (lf 7852433429) (lf 3457297)) (node (node (lf 101715094462613) (lf 136355146301546) (lf 101715094462613) (lf 101715094462613)) (lf 7084382990303170461848) (lf 6510338139) (lf 3359055)) (node (lf 53330676293649) (lf 1745101) (lf 59930565173291) (lf 3252619)) (node (lf 1400875) (lf 1679501) (lf 136905641320661) (lf 123155772080156)))) (node (node (node (node (lf 2617434119) (lf 15033172003) (lf 2617434119) (lf 2617434119)) (lf 11611234445) (lf 15101190289) (lf 136905641238713)) (node (node (lf 5570224147) (lf 123159127523406) (lf 5570224147) (lf 5570224147)) (lf 16443154581) (lf 118211594469526) (lf 3326247)) (node (lf 85772310036618) (lf 8389107757) (lf 106994141352965631956762658) (lf 3490139)) (node (lf 1859747) (lf 963883583378350214) (lf 13429788191944442740780) (lf 9663963152))) (node (node (node (lf 1812062219) (lf 1425475) (lf 1812062219) (lf 1812062219)) (lf 35737416605713) (lf 63228026216531) (lf 139104597409980)) (node (node (lf 954862087519248530) (lf 138552827412566) (lf 954862087519248530) (lf 954862087519248530)) (lf 828762948696850582) (lf 1794139) (lf 3277113)) (node (lf 846764701413179532) (lf 1135012671898615964) (lf 1612345848116068390) (lf 3457383)) (node (lf 10847144904496058220550) (lf 58829979623499) (lf 132506990739632) (lf 138548129792016))) (node (node (node (lf 9887797121271134789642) (lf 119858981978166) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 132504104607889) (lf 133605361344659) (lf 3260675)) (node (node (lf 118209782161559) (lf 15704342629) (lf 118209782161559) (lf 118209782161559)) (lf 136901614297269) (lf 68725987057755) (lf 3178821)) (node (lf 6509830173) (lf 106115557171361) (lf 132506789404873) (lf 3285391)) (node (lf 3825606697) (lf 981897982156300426) (lf 133605831098546) (lf 133051108442136))) (node (node (node (lf 113809185431687) (lf 128655746220096) (lf 113809185431687) (lf 113809185431687)) (lf 1089970077883973778) (lf 134154714497172) (lf 3359007)) (node (node (lf 828750302635278484) (lf 16913399932) (lf 828750302635278484) (lf 828750302635278484)) (lf 4094058539) (lf 6376087639) (lf 3490127)) (node (lf 123705863938193) (lf 56630151028807) (lf 1630362445917274154) (lf 3449251)) (node (lf 129204361732267) (lf 1504253957890457670) (lf 134706483601589) (lf 16107405340))))) (node (node (node (node (node (lf 1204359) (lf 1425571) (lf 1204359) (lf 1204359)) (lf 1417261) (lf 13893198023) (lf 1135043461982863540)) (node (node (lf 26939175854089) (lf 13825065027) (lf 26939175854089) (lf 26939175854089)) (lf 7852204085) (lf 47834326425623) (lf 3522847)) (node (lf 237595) (lf 172627352502314) (lf 778319) (lf 3342675)) (node (lf 123708011454609) (lf 56630687883271) (lf 129758144512202) (lf 3416479))) (node (node (node (lf 10134610055) (lf 15704809578) (lf 10134610055) (lf 10134610055)) (lf 15906349229) (lf 16175079625) (lf 136905574121656)) (node (node (lf 12013707411) (lf 133054732320846) (lf 12013707411) (lf 12013707411)) (lf 31339772698647) (lf 66526963769431) (lf 3211569)) (node (lf 85837127663781805736280084) (lf 95509714830349899516968988) (lf 133056612294818) (lf 3375457)) (node (lf 1384611) (lf 7047028807) (lf 139104127639725) (lf 9664225296))) (node (node (node (lf 5033517067) (lf 1425509) (lf 5033517067) (lf 5033517067)) (lf 132503030849709) (lf 102158438002440724053245970) (lf 25636634718)) (node (node (lf 5838675991) (lf 16107913306) (lf 5838675991) (lf 5838675991)) (lf 35737953558553) (lf 12765570287955625000986) (lf 3506491)) (node (lf 1812127759) (lf 1581121) (lf 127558852821190) (lf 3309929)) (node (lf 127005338427527) (lf 99739700883462732043010058) (lf 1666395641519816786) (lf 100065759117336))) (node (node (node (lf 918828892453707914) (lf 16107618358) (lf 918828892453707914) (lf 918828892453707914)) (lf 7717953587) (lf 1089990970954113170) (lf 3482023)) (node (node (lf 963870386017198214) (lf 128658296356966) (lf 963870386017198214) (lf 963870386017198214)) (lf 106115288703129) (lf 68725987057749) (lf 3342661)) (node (lf 6509830161) (lf 811075) (lf 136905372803241) (lf 3473779)) (node (lf 15637749927) (lf 7315497035) (lf 68727329415253) (lf 11678220316)))) (node (node (node (node (lf 1335443) (lf 12886237248) (lf 1335443) (lf 1335443)) (lf 7315234859) (lf 15101190349) (lf 2039929)) (node (node (lf 10805715085) (lf 15435874371) (lf 10805715085) (lf 10805715085)) (lf 12685058227) (lf 12617996332616565440534) (lf 3260709)) (node (lf 6107127827) (lf 1548349) (lf 106390194929471084095537184) (lf 3473751)) (node (lf 319523) (lf 127007486189767) (lf 129207784521898) (lf 3408255))) (node (node (node (lf 13355901063) (lf 16241680498) (lf 13355901063) (lf 13355901063)) (lf 11879702699) (lf 1080987069697327304) (lf 68727329235005)) (node (node (lf 12013756563) (lf 123159664394326) (lf 12013756563) (lf 12013756563)) (lf 1396146674501730326) (lf 66526426882073) (lf 3326259)) (node (lf 103914386186389) (lf 139101174472877) (lf 958565) (lf 3514795)) (node (lf 1482921) (lf 15638012103) (lf 1135039063399416012) (lf 123154966773776))) (node (node (node (lf 13624254603) (lf 16241770610) (lf 13624254603) (lf 13624254603)) (lf 132504104607919) (lf 118211795902611) (lf 8658034785)) (node (node (lf 47832446984211) (lf 15033213024) (lf 47832446984211) (lf 47832446984211)) (lf 35737953542169) (lf 14698561738) (lf 3375425)) (node (lf 1288081172622163982) (lf 11806492703664571351088) (lf 127008761233574) (lf 3457387)) (node (lf 8486322021408760414342) (lf 129206509478091) (lf 134706483716307) (lf 117657945423896))) (node (node (node (lf 5301739535) (lf 12885450816) (lf 5301739535) (lf 5301739535)) (lf 7717937171) (lf 7852433491) (lf 3178765)) (node (node (lf 84626873552489231146975240) (lf 138553901154406) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 136902151184553) (lf 105180088500219139439820828) (lf 3424585)) (node (lf 53328528777233) (lf 11953940565911115726914) (lf 1117024664621220008) (lf 3277173)) (node (lf 15637881001) (lf 15906480331) (lf 112434676543674628493180980) (lf 113260167282716)))) (node (node (node (node (lf 1543626759) (lf 14362632278) (lf 1543626759) (lf 1543626759)) (lf 7315234829) (lf 16174932169) (lf 13872528070710125199416)) (node (node (lf 1204243) (lf 16643981379) (lf 1204243) (lf 1204243)) (lf 12416622741) (lf 14430126230) (lf 3211559)) (node (lf 6107127827) (lf 8389140541) (lf 1859683) (lf 3359067)) (node (lf 1368227) (lf 118211393151111) (lf 59930564993069) (lf 3539327))) (node (node (node (lf 110511187435657) (lf 16912769148) (lf 110511187435657) (lf 110511187435657)) (lf 11745452175) (lf 1728595) (lf 14020102025498287898684)) (node (node (lf 99516339658901) (lf 16107880534) (lf 99516339658901) (lf 99516339658901)) (lf 101717107859607) (lf 53332287234073) (lf 3506487)) (node (lf 846764701413228692) (lf 864795044384964764) (lf 57731273252903) (lf 3309923)) (node (lf 56628540153895) (lf 1663051) (lf 16175177961) (lf 16107307024))) (node (node (node (lf 11476885643) (lf 12214362166) (lf 11476885643) (lf 11476885643)) (lf 106114751733905) (lf 133605361377491) (lf 3187075)) (node (node (lf 84023517546404981246148614) (lf 133055940280416) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 94300641405253634983526424) (lf 120410617757850) (lf 3506497)) (node (lf 2214830105) (lf 12953559217) (lf 13282128667113555558440) (lf 3244397)) (node (lf 3825541159) (lf 120410416439435) (lf 134156727894226) (lf 126454038577176))) (node (node (node (lf 96216999387275) (lf 123158187999296) (lf 96216999387275) (lf 96216999387275)) (lf 133602945163411) (lf 16443416787) (lf 3211543)) (node (node (lf 101715631349911) (lf 138554169589866) (lf 101715631349911) (lf 101715631349911)) (lf 9150449853405433594024) (lf 6510338135) (lf 3408207)) (node (lf 88521223381137) (lf 14228750536) (lf 59930564976683) (lf 3375481)) (node (lf 7181017131) (lf 15906480269) (lf 136905641320629) (lf 10469810204)))) (node (node (node (node (lf 4764917767) (lf 15033720928) (lf 4764917767) (lf 4764917767)) (lf 15906218155) (lf 16174932113) (lf 16712106216)) (node (node (lf 3422773267) (lf 13825253454) (lf 3422773267) (lf 3422773267)) (lf 9002857885867424759956) (lf 53332287348821) (lf 3162411)) (node (lf 119857237680274) (lf 8389107741) (lf 106994141370980030466244642) (lf 3539291)) (node (lf 368681) (lf 1035941177416278150) (lf 139104396091627) (lf 10939924496))) (node (node (node (lf 2885804043) (lf 13825851470) (lf 2885804043) (lf 2885804043)) (lf 35737416572945) (lf 50033618214931) (lf 16980541628)) (node (node (lf 1237015) (lf 123159932829786) (lf 1237015) (lf 1237015)) (lf 1515577) (lf 51133398278219) (lf 3359035)) (node (lf 2214813719) (lf 1581239) (lf 1612345298024710182) (lf 3506535)) (node (lf 96218610196615) (lf 58829979639883) (lf 1990771) (lf 85772107743256))) (node (node (node (lf 86321394720907) (lf 123157516910646) (lf 86321394720907) (lf 86321394720907)) (lf 8855301943827363070096) (lf 1089990970954121427) (lf 3293443)) (node (node (lf 118209782145171) (lf 1966181) (lf 118209782145171) (lf 118209782145171)) (lf 136902151184567) (lf 53332555816989) (lf 3195205)) (node (lf 2214797329) (lf 869298094524989600) (lf 132506789404841) (lf 3482023)) (node (lf 7046832169) (lf 1053955576194228362) (lf 2007157) (lf 136349643374616))) (node (node (node (lf 113811198713999) (lf 16107700288) (lf 113811198713999) (lf 113811198713999)) (lf 1089971177395601554) (lf 1761367) (lf 3408159)) (node (node (lf 828746454143238280) (lf 136355683172466) (lf 828746454143238280) (lf 828746454143238280)) (lf 4094058523) (lf 6376087631) (lf 3539279)) (node (lf 123708011454621) (lf 56630687899719) (lf 1630361895557480490) (lf 3187075)) (node (lf 129204361715851) (lf 12322848423038629232654) (lf 139104933028053) (lf 133051376877596))))) (node (node (node (node (node (lf 1335431) (lf 12214255651) (lf 1335431) (lf 1335431)) (lf 3288703019) (lf 13893197967) (lf 1117027414004367540)) (node (node (lf 10035244966473436872716) (lf 14362001475) (lf 10035244966473436872716) (lf 10035244966473436872716)) (lf 7852236853) (lf 12617996333166656897094) (lf 3178789)) (node (lf 6107144219) (lf 172627352502298) (lf 1843297) (lf 3359063)) (node (lf 864779649611399312) (lf 98531217785703672605851654) (lf 129758144512170) (lf 3539325))) (node (node (node (lf 11208351879) (lf 1966115) (lf 11208351879) (lf 11208351879)) (lf 15906218125) (lf 15101141137) (lf 2072701)) (node (node (lf 10403111059) (lf 136353267253326) (lf 10403111059) (lf 10403111059)) (lf 11437233557518980268054) (lf 53332287348761) (lf 3244337)) (node (lf 85837127663781805736280076) (lf 106115557138589) (lf 827491) (lf 3408225)) (node (lf 1417379) (lf 7047159881) (lf 130307900154029) (lf 113259361976336))) (node (node (node (lf 9597722763) (lf 15436464230) (lf 9597722763) (lf 9597722763)) (lf 97318524493969) (lf 102158438020455122562727954) (lf 8658067577)) (node (node (lf 47832447000599) (lf 133055537627226) (lf 47832447000599) (lf 47832447000599)) (lf 66524816023607) (lf 12765570287955624935450) (lf 3522875)) (node (lf 6375563287) (lf 35738222010417) (lf 127558852821158) (lf 3342697)) (node (lf 127005875298439) (lf 99740291179273090748661770) (lf 1666395641519816754) (lf 105563317338136))) (node (node (node (lf 1171471) (lf 133053121708086) (lf 1171471) (lf 1171471)) (lf 3691405331) (lf 1744981) (lf 3514795)) (node (node (lf 963870385950048390) (lf 16108011622) (lf 963870385950048390) (lf 963870385950048390)) (lf 136902151184565) (lf 53332555767837) (lf 3162439)) (node (lf 6510092321) (lf 630857) (lf 136904835670185) (lf 3506547)) (node (lf 12416589993) (lf 7315628109) (lf 68727329415221) (lf 100066027552796)))) (node (node (node (node (lf 89070240874630) (lf 13825064995) (lf 89070240874630) (lf 89070240874630)) (lf 4094042157) (lf 16174932173) (lf 66528306077785)) (node (node (lf 11879456905) (lf 15704342595) (lf 11879456905) (lf 11879456905)) (lf 12148170901) (lf 118211661586583) (lf 3309861)) (node (lf 221195) (lf 4362575925) (lf 12987084341976450695200) (lf 3490135)) (node (lf 352291) (lf 127008023060679) (lf 1941613) (lf 3441023))) (node (node (node (lf 13356032135) (lf 16643981347) (lf 13356032135) (lf 13356032135)) (lf 11879702695) (lf 1008919579920498832) (lf 14020102025498824900700)) (node (node (lf 14161240211) (lf 14362124374) (lf 14161240211) (lf 14161240211)) (lf 1396146124410372118) (lf 66526963769429) (lf 3359031)) (node (lf 103914386186381) (lf 139101174472861) (lf 1892455) (lf 3539297)) (node (lf 1482925) (lf 1908937) (lf 1080994218401956012) (lf 9664503824))) (node (node (node (lf 10403045515) (lf 16644423800) (lf 10403045515) (lf 10403045515)) (lf 132503030849681) (lf 133605361361107) (lf 8658034753)) (node (node (lf 3691175943) (lf 126458870415456) (lf 3691175943) (lf 3691175943)) (lf 66524816023605) (lf 14698561690) (lf 3408193)) (node (lf 1288081172622131214) (lf 11806492703664571351072) (lf 1908841) (lf 3506539)) (node (lf 8486322024707295297670) (lf 129207314784459) (lf 134706483716275) (lf 119856968712216))) (node (node (node (lf 5301723147) (lf 113262583201856) (lf 5301723147) (lf 5301723147)) (lf 92487031301390908245950482) (lf 6241853525) (lf 3211535)) (node (node (lf 88520954929301) (lf 16108044394) (lf 88520954929301) (lf 88520954929301)) (lf 136902151184537) (lf 105181121517887267174711324) (lf 3244363)) (node (lf 53330676293661) (lf 1679561) (lf 1925227) (lf 3309941)) (node (lf 15637749897) (lf 13758980237) (lf 112434676557187076642734132) (lf 117658213859356)))) (node (node (node (node (lf 2617368583) (lf 14630469667) (lf 2617368583) (lf 2617368583)) (lf 11879686315) (lf 13893181585) (lf 13872528070710125068344)) (node (node (lf 1812127763) (lf 117661569302606) (lf 1812127763) (lf 1812127763)) (lf 16443187381) (lf 118211594469526) (lf 3260711)) (node (lf 120407060603027) (lf 4094074909) (lf 63229100089443) (lf 3391835)) (node (lf 1400995) (lf 127007486173319) (lf 68726792233005) (lf 83572547584016))) (node (node (node (lf 900812294115631238) (lf 12215238710) (lf 900812294115631238) (lf 900812294115631238)) (lf 792729753094504590) (lf 50033618231379) (lf 139104664527037)) (node (node (lf 117108525703317) (lf 133055269191766) (lf 117108525703317) (lf 117108525703317)) (lf 12282388631) (lf 66526963769369) (lf 3522871)) (node (lf 846764701413228684) (lf 1135012671898681516) (lf 1612345848116297798) (lf 3342691)) (node (lf 56628540137479) (lf 50033081294923) (lf 16175177905) (lf 133050571571216))) (node (node (node (lf 13624369291) (lf 113261912113206) (lf 13624369291) (lf 13624369291)) (lf 132504104607913) (lf 120410953375891) (lf 3195139)) (node (node (lf 118207768879251) (lf 136354475212896) (lf 118207768879251) (lf 118207768879251)) (lf 94300641436780481642561560) (lf 53332555817045) (lf 3522881)) (node (lf 2214830097) (lf 12953559201) (lf 13282196222757233557544) (lf 3309933)) (node (lf 2751782921) (lf 129206509461643) (lf 134156727894194) (lf 128653061865496))) (node (node (node (lf 113809185431691) (lf 12885729344) (lf 113809185431691) (lf 113809185431691)) (lf 819754100241744018) (lf 14295916693) (lf 3490073)) (node (node (lf 101715631349909) (lf 16242311282) (lf 101715631349909) (lf 101715631349909)) (lf 9150449853405433594008) (lf 6510338127) (lf 3440975)) (node (lf 106113677893785) (lf 1630279) (lf 1630362445917470794) (lf 3408249)) (node (lf 7181000715) (lf 1695823) (lf 139104664576213) (lf 126454307012636)))) (node (node (node (node (lf 4765048839) (lf 15435874339) (lf 4765048839) (lf 4765048839)) (lf 12685025453) (lf 16175079629) (lf 136905574121656)) (node (node (lf 5570256915) (lf 126457662455886) (lf 5570256915) (lf 5570256915)) (lf 1499191) (lf 66526426882133) (lf 3244331)) (node (lf 119857237680266) (lf 68723839311925) (lf 133606435250403) (lf 3244381)) (node (lf 434217) (lf 1035945575462789254) (lf 132507057873101) (lf 11678122000))) (node (node (node (lf 5033287691) (lf 14362722390) (lf 5033287691) (lf 5033287691)) (lf 1369121227708629008) (lf 63227757748243) (lf 16980476092)) (node (node (lf 1677910035) (lf 14630559834) (lf 1677910035) (lf 1677910035)) (lf 35737953558581) (lf 51133398278171) (lf 3391803)) (node (lf 2214813711) (lf 1581231) (lf 128108608643271) (lf 3178857)) (node (lf 127005338443943) (lf 50033081278475) (lf 64329148555347) (lf 10200834072))) (node (node (node (lf 95118293049483) (lf 12214640694) (lf 95118293049483) (lf 95118293049483)) (lf 1466419) (lf 981902380739747986) (lf 3326211)) (node (node (lf 118209782145159) (lf 16241279077) (lf 118209782145159) (lf 118209782145159)) (lf 101717107875993) (lf 68725718605909) (lf 3227973)) (node (lf 4362346521) (lf 581699) (lf 136904835915977) (lf 3359091)) (node (lf 7046897705) (lf 1053962173263995018) (lf 68727597867123) (lf 138548666662936))) (node (node (node (lf 113811198697611) (lf 133053792796736) (lf 113811198697611) (lf 113811198697611)) (lf 3825639475) (lf 48934106587207) (lf 3440927)) (node (node (lf 828750302635278472) (lf 138554706460786) (lf 828750302635278472) (lf 828750302635278472)) (lf 4093992987) (lf 778331) (lf 3162451)) (node (lf 106113677861009) (lf 56630687948871) (lf 130307900334283) (lf 3219847)) (node (lf 783720904639398026) (lf 1504253957890457614) (lf 139104933028021) (lf 136349911810076))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14e2481c4550921 0x102a482c18d0326 0x1e2c33d49078756 0x52c484c6cd0cf7) (w 0x24363c586cc9217 0x23e446984b70fb1 0x2446089814a921f 0x244e46484f302ce)) (q (w 0x1de236bc6690dad 0x245e36889158ef6 0x147c2a249198c2a 0x1de43bd87289237) (w 0x13e4288491d8a22 0x1c92490c167123f 0x1e2432249238cf6 0x1e2c3c449258cd6))) (q (q (w 0x1914494c725124f 0x1af2496c5111257 0x5cc28846bd8f16 0x1996332873a925f) (w 0x249c3ba49318a7a 0x24ce1e984cc924f 0xdd249ac1e50ad9 0x10462088417882e)) (q (w 0x191249bc6690d09 0x19a43ca49398f26 0x102a49dc6850c8a 0x34c488493d86ee) (w 0x1fea27ac4f502ce 0xc4c3f8493f8626 0x36424c4941869e 0x2516089814c9287)))) (q (q (q (w 0x13fc45e494782ce 0x58c3d6494989f2 0x1df4354494b82ce 0x1aa60d1826f0d0e) (w 0xd324a6c2c70551 0xc64318494f862a 0x12622f4c6470bd2 0x103c1ba49518756)) (q (w 0x2556145827692a7 0xc144abc6bd0d99 0x19240b38315069e 0x1c7c3b986de92b3) (w 0x1762276c4ed06da 0x16742c2495b8be2 0x257e40a800e92bb 0x1caa4b0c66b0f01))) (q (q (w 0x1d7437c49638e5a 0x1f424b3c79112cb 0x1bea4b4c7c70ca2 0x198c359496b8e5a) (w 0x25b6491850e8cc7 0x25be3c187850d9d 0x1c944b8c78b0e29 0x25d633386c492e7)) (q (w 0x19f435fc7850d7d 0x25d64ba871a92ef 0x21ca4bcc64b11b1 0x3a4bdc8bd0ca2) (w 0x20d400748199032 0x2036406800e92fb 0x1b924bfc81d001d 0x2606348836d0cc2))))) (q (q (q (q (w 0x13424c1c78f0c89 0x2408e49858796 0x10341ba411d823e 0x225a4c3c86f023f) (w 0x1aba4c4c5050a06 0x245c30b46af8f16 0x263635786cc9317 0x1dec385498f855a)) (q (w 0x122c4c9c67f1323 0x265e3c58706932b 0x39a4ccc6630cfd 0x2024007499b814e) (w 0x216416388b89013 0x1294434499d90e2 0x1c924cfc85d10b2 0x1e143c149a1932e))) (q (q (w 0x199e33386829347 0x217443a82c711ad 0x1ae43bf86888d07 0x20540d846b98346) (w 0x269636d836c902b 0x1a4241ac8350361 0x133a330c1a30cc2 0x17c431046918156)) (q (w 0x26a622b8494934f 0x1ac24d5c0ad001d 0xabc18389ad8d7e 0x26c62f885d6935f) (w 0x1bca4d9c51f0b0d 0x26de39289b58f16 0x22024dcc7850e2d 0xdd24ddc64b0c8e)))) (q (q (q (w 0x188c2fe8563083e 0x193c45c49bd8c42 0x27062f8861c937f 0x10044e1c9650d01) (w 0x22d42ac88b0938b 0x21d43268880938f 0x194432788d69393 0x15742a549c99392)) (q (w 0x199438649cb837e 0x20f44e2814e939b 0x2746281883e939f 0x20f24e9c77b0ded) (w 0x13fc45549d58a0a 0xf5426649d78a06 0xc54189880093b3 0xd44486878893b7))) (q (q (w 0xc4c3fe490d8c8a 0x1f94191885093bb 0x238435c82d493bf 0x2786402800e85ab) (w 0x22b2408c811001d 0x233a4f1c50309f2 0x145c46849e589f2 0x27a627c88d513cf)) (q (w 0x22f240ec4f91039 0x16224f5c7f3020e 0x169e1e681fb0b4e 0x72a4f6c44d0929) (w 0xebc2b541cb832a 0x1cb43c9456b8b76 0x27be49d814e8f27 0x27c602b858b0a49)))))) (q (q (q (q (q (w 0x27ce41f84a5109d 0x1fcc46c84e31179 0x864112858a93eb 0x27e61f885b293ef) (w 0x27ee1b883730865 0xbda3a4c78b0e91 0x1d8a17bc2f9035a 0x1d8e36082f98ef6)) (q (w 0xbd24fec78b0ebd 0xd3a4ffc1ab035e 0x11241ba496f92de 0x1d843c286b09403) (w 0x1d7e4b0875e9407 0xc1a4b0c9a30eed 0x194a502c34f12ae 0x43438a078efa))) (q (q (w 0x12dc30b4a098346 0x1d863c287609417 0x283647982c710f5 0x194e32a86530001) (w 0x17221cfc3ab073d 0xe7c20546558bbe 0xb1416387dc873f 0x20dc1638838941f)) (q (w 0x284e20a83749423 0x282a334c6690d8d 0x66c2914a0b8596 0xc1c35e87808a47) (w 0x15402b858c942b 0x285650a8632942f 0x10ba50cc3d30815 0x163250dc5bb075e)))) (q (q (q (w 0xd4a50ec05100a6 0x16742c34a1f858e 0x13e4282889a9443 0x28964a483d31447) (w 0x2812513c5dd0c71 0x18f2502c6430626 0x18e2514c5dd061a 0x13e43e84a2b8b3a)) (q (w 0x28be27c885c945b 0x1712518c2690b95 0x20740074a338c1e 0x28d64c682aa903b) (w 0x163c5134a37869e 0x177431e4a278b8a 0x1d363ae874c9473 0x28ee31f82990c71))) (q (q (w 0x1d2a51ec269060d 0x11d4230474b8f0a 0x29062db85ae947f 0x15da521c6690609) (w 0x1df437f4a458b1e 0x22a2523c6db0dff 0xf4c26a4a498bbe 0x29362fe863c9497)) (q (w 0x1352527c2cb1101 0x1dec39c4a5188aa 0x29561c9840a94a7 0x261e4378413130d) (w 0x124a52bc31d0fd1 0x1252249c02b005e 0x6bc12e4a59814e 0x297610f833494b7))))) (q (q (q (q (w 0xdd252fc3950935 0x12641f58a618756 0x188c14b860894c7 0xa3419a4a658c3a) (w 0x29a6256861694cf 0x29ae43c851710f5 0x15da536c4050921 0x177430e4a27944e)) (q (w 0x153c3114a6f8a9e 0xbca539c2bd14e3 0x7b42b44a758516 0x15ea53bc61d0c42) (w 0x7242a34a798e9a 0x47e209811e94f7 0x18d23e0c7c1001d 0x1b6a335c66b0f02))) (q (q (w 0x1b6e1b68001140e 0x281e13082671411 0xdd20d2c1a5001d 0x26040d14a7d884a) (w 0x29fe186863e9303 0x2a0641e8501107d 0x2102541c669060d 0x210a542c83f09f6)) (q (w 0x220a543c83d09ee 0x1252544c6490ca2 0xf3c2684a8b88aa 0x2a3e22784ce951b) (w 0x2a4630e81ed0c41 0x2a4e155898d06a5 0x11cc1f482151301 0x18cc31a82cf05a2)))) (q (q (q (w 0x1e041a78125024e 0x52a092c6cd0cf2 0x148a093c503018a 0x1e1433e42158a86) (w 0xc1c4bb814c87d3 0x52a239c31502c6 0x150e321811302ba 0x19e632289270c2d)) (q (w 0x24ac28649278bbe 0x2a5e4dc878c952b 0x136c54cc6450986 0x1b6a54dc4f30c92) (w 0x49254ec3b7077e 0x193c0ac8323020e 0xebc1d5854a824b 0x2a8628f85d4953f))) (q (q (w 0x18e2551c9770611 0x15c1ee4aa5844a 0x53a553c4cf099a 0xd3a554c2ab1332) (w 0x10c24c5c64f1316 0xdcc1b8851302f6 0x15f418085ca9557 0x130c3358714955b)) (q (w 0x153c2ee86128cd7 0x16ea557c5450baa 0x26842884ab184ae 0xfa61f487169567) (w 0x2ad621e84370db5 0x1d7455bc7910c89 0x107c53e473b8e76 0xef408384c694fb))))))) (q (q (q (q (q (q (w 0x248e49185109573 0x52a55dc06d029a 0x11241ed4abd820a 0xe4c24d4abf86ea) (w 0x2b0626d84c68937 0x16120f5c1eb006d 0x2b161e68ac38b46 0x17cc0d885a10ad9)) (q (w 0x54c1a74ac78bf6 0x14444db83fa9593 0x2b2e05b87e4936f 0x52c566c9990555) (w 0x2b462ce8850959f 0x29dc14585a10361 0x212a569c6211522 0x53a568c64715a2))) (q (q (w 0x52a56ac4891326 0x26540a549239246 0x2b5e2ae8546932b 0x10ac3cf4ad98382) (w 0x2b760b087c295b7 0x138c18681390fc9 0x1c3a56fc62f0c62 0x122c3c9c6450f26)) (q (w 0x2b8e49d891095c3 0x3ea572c78d0c89 0x2a52573c7c3017a 0x1e143c64ae989b6) (w 0x18bc575c6450f06 0x17dc42884db15db 0x1b941b64aef8bba 0x154454e83fa8dcb)))) (q (q (q (w 0x1be42438537087a 0x1dec3ae870b0e72 0x17543c787910a2a 0x200c41d8aef0c8a) (w 0x2bc61bf8467108a 0x54c579c0fb0f85 0x143424582bd01d6 0x1ddc39387090c2e)) (q (w 0x136c31787830f0a 0x17742fb847910a2 0x1e2c3c086308a1b 0x16cc0e18ad68e4f) (w 0xbc2a341c38362 0x70c0d58ac70a8a 0x147c2ea85fb0bee 0x58457141c386e6))) (q (q (w 0x10644254ad789fe 0x2b5c57bc84315eb 0x2be649d814a95af 0x2f406d8ad70f85) (w 0x1cec29b4ad7892a 0x2bee06d87c28e77 0x2bba57ec9550c41 0x2bfe57b858f09e6)) (q (w 0x2c0613b828f08f5 0x2bfc2ec84950152 0x2b5e4208ad7100a 0x187257fc1830a25) (w 0x17cc53b8b038b6a 0x136c0b28a94960b 0x167420e88510f3e 0x2bdc58289f31096))))) (q (q (q (q (w 0x2b5e4208ad7150a 0x2c1629b854f0c39 0x19143c7877b0e72 0x17cc56985d8960f) (w 0x1cb43874b09900a 0x2b860698ae08e1f 0x2c2e1bf84fd106e 0x24ec068807102a1)) (q (w 0x163c27e811315e2 0x213c41f89f315e3 0x211c585883c961b 0x1e2418a87269617) (w 0x1c9e19e86451072 0x163c2ee85f710a2 0x2c3e420883d09fa 0x2c4608983151505))) (q (q (w 0xcf432288390f2a 0x212c2ce88511627 0x2c2c58785d904be 0xe74248883f09fa) (w 0x2c3e4208ad7107a 0x1e24271878b0249 0x5e432288390fca 0x17dc42885130306)) (q (w 0x13f442288031076 0x2b2c23d4125907a 0x18bc58ac4e31597 0x1e0439c85370c1e) (w 0x1e243c7878b0ef6 0x212c2ce88510c8a 0x1f0c09285d50a2a 0x163c58784a9095a)))) (q (q (q (w 0x210c427837f09fa 0x124441f8b09161a 0x210456b883d073a 0x34c4e74ad7908e) (w 0x54c0c0879f00da 0x1e52584c83d0a26 0x19141858b0d8cd2 0x2b5e2668ad6961f)) (q (w 0xe7405483d7001d 0xaba58bc491092a 0x20dc2868535090a 0x9d405486130986) (w 0x3c3bb86b10e2a 0x1e041eb87850f16 0x2bc4317883d0f06 0xed42c7880509b6))) (q (q (w 0x213c2ed825f0bba 0x17542fb88510be6 0x5455a45358afe 0x121c201855109c2) (w 0x1be4309862f0916 0x1d743ba87810e16 0x1e3c3c8878b0ef6 0xe4322837f0f12)) (q (w 0x210c57a883d07b6 0x2114401883b0a6a 0x17741da83730b1e 0x210442385f3109e) (w 0x15fc2ea85f710a2 0x1e2c3c0862e8a6b 0x19143f2878909c6 0x2b411282270272)))))) (q (q (q (q (q (w 0xf5c20c800f0b66 0x1dde428858f100a 0x13402b8aeb15bd 0x27cc421877707b6) (w 0x163c4208a850a6a 0x11e42ee85db06e6 0x17542f985f710a2 0x133a29ac83f0afe)) (q (w 0x2c5c29a83d91356 0x2b5c2bf88050bb6 0x1ade36c86b68a6b 0x1dde32282ab0f2a) (w 0x125256bc0c70596 0x2bba578c491005a 0x1bec2004aef8b1e 0x24e43cf872d00da))) (q (q (w 0x212c58cc42b0df7 0x210c57a883d06fe 0x2c4a577c84715de 0x2bbc58dc5d904be) (w 0x2104578883f150a 0x24ac2854aef8a6a 0x2c2a58fc4db163b 0x2bbc58f884315ea)) (q (w 0x2104578883f150a 0x201457e4aef8a6a 0xb8c3104b0b8be6 0x17cc3e185d91616) (w 0x20fc00289f3094e 0x492585c53515e2 0x12b425487c315ea 0x1f0a092c5f3109e)))) (q (q (q (w 0x2bf442784ad1612 0x176457a883d06fe 0x144028837024a 0x211c29a8af1107e) (w 0x1852584cb0b1086 0x49458d4b21857a 0x2bbc58588431612 0x14d4578883f150a)) (q (w 0x9420541259082 0x1e540898a8295df 0x18f41868a838c8a 0x2a142fb85d904be) (w 0x14d4092885115e2 0xc7418341259082 0x2c2e26681249613 0x2a04402872704ed))) (q (q (w 0x17ec2fb8af110a2 0xf4c2ea85db0bba 0x163c0928b0b0afe 0x9da092c535000a) (w 0x8742d981b115b2 0xabc41b45358a3e 0x151c15c81c88e4f 0x1c9a56cc51f158e)) (q (w 0x15742a382b70366 0x1ac456c81ab0b66 0x15c56f87830f0a 0x3c29a858d009a) (w 0x163c24a80bd0152 0x177440281c306e6 0x176c12f84790bf6 0x147c2ea85f710a2))))) (q (q (q (q (w 0x9d40074535824a 0x151c1cd81c907ae 0x874563858d0a8a 0xaba393c51f0356) (w 0x18bc05e87870d6e 0x210c4f984db0a1a 0x6cc0e08419106e 0x15142a383770736)) (q (w 0x1c9c2d981b10aba 0x210429a883f150a 0x20140e183730b1e 0x176c12f85fb0bba) (w 0x17dc42885f3109e 0x1436092851f0baa 0x2a3c26680571355 0x147c0e185db0a1a))) (q (q (w 0x2b4a092c805024a 0x17cc2ea85d90a3e 0x20140928ad1109e 0x2bc41ce8490824b) (w 0x143617086228387 0x14d61ba859f1095 0xfc41ba4125824a 0x13144b9850e8bf7)) (q (w 0xcf441c811302ce 0xb8c3e1472789e6 0xdd423a8a768f07 0x3ae0758af292e7) (w 0x1c1c4d5c0d30911 0x1c9c39288370f16 0x136c32484f30a16 0x20fc581872793e6)))) (q (q (q (w 0x21441ba844b08ea 0x10d4425859d0b3e 0x52a563c843024a 0x113c29a4ad381a6) (w 0x14d60928ac71082 0x25ca3c9c793090d 0x2c0a563c12507e2 0x2b1c2cf837508ea)) (q (w 0xdfc37d4ac7824a 0x20fc20c883d0856 0xdd4227844b150a 0x213c568884b0b3e) (w 0x211c0928535158e 0x1bee4c884888a6b 0x2a7420181450991 0x1be424680d10196))) (q (q (w 0x1dec3ae87170e16 0x1e343c787910f0a 0x2b661588620958f 0x15842a381e30c45) (w 0x2c2e0ff858c95bf 0x20da58dc2b10bad 0x1b7c1b647838f06 0x151c017839a8dbf)) (q (w 0x1532592c5451647 0x24d42a64b27872e 0x156430e49358a8a 0x2c2e1ed8b0a9653) (w 0xc1cd81c90a99 0x15740d882711616 0x210a585c51f164a 0x167442884190e4e)))))))) (q (q (q (q (q (q (q (w 0x175c5948b0b107e 0x113c22584751082 0x212c2d0859f06ea 0x147c0928435100a) (w 0x44c18541258a6a 0x1c9e2f886388a6b 0x201400780d715b9 0x2cae0b2879e9617)) (q (w 0x2104596c3cf0999 0x2cc61bb8496965f 0x14da599c1730f3d 0x44c2634b358a2a) (w 0x122c4d0850a966f 0x2cee371836c9673 0x182a59ec4ff0c89 0x2cfe2ea85db0522))) (q (q (w 0x1cee41e837f0e75 0x136c32484fd0a15 0x1e263c4878b0e4a 0x14dc29e81d90aad) (w 0x1cd43a2851d1683 0x12741b686e30e46 0x1dec39c87890946 0x20fc1bf86450f1e)) (q (w 0x200c41d86490386 0xf842b785bd108a 0x20f427e88470c1a 0x1b8e1ba884b081e) (w 0x1b8c3c4c41f1085 0x1f0a371c84b06ea 0x2d0e25b849501ae 0x2c724a9c9531095)))) (q (q (q (w 0x254c0e18b4593e6 0x191c42184f309b6 0xdd420f86e3109e 0x44c18446e39096) (w 0x19143ca86d90d8e 0x18fc0f9864d061a 0x29f42c58843150e 0x1c9c427840f07d6)) (q (w 0xdd409286e310a2 0x10dc54e46e39096 0x121c2a8801b087a 0x1c1c29b853d07f6) (w 0x1cb43c5873d0de6 0x142c59c872b0e4a 0xdb221bc37f0c9a 0x1b8c5974707948e))) (q (q (w 0xadc57e46e386ea 0x201439ec4950152 0x291e2f98a7692a7 0x1e7a543c3511071) (w 0x59c0b2883904b6 0x97c0f9853484b7 0xac415588368a6b 0x2ba42408621057a)) (q (w 0x14d42c583b50986 0x1e2c35a86c50e2a 0x143c39587250e5a 0x17cc20e879f02ca) (w 0x2a1441f8a4704be 0x1c5626d81250976 0x14d42c583b507f5 0x1b643ae86c70df2))))) (q (q (q (q (w 0xdfc32287950f22 0x211c41f8715107a 0x1c5609284bb150a 0x1c52395c72d0e35) (w 0x49439388510c92 0x106439d47159086 0x1dec33f85428e77 0xaac21586b30f3e)) (q (w 0x20e417780d30f86 0x214441b873b0c96 0x153c15e87270562 0x1c5430e8a770c42) (w 0x12ec4a9883f150a 0x175428a8847024a 0x1b8c2f985d904be 0x2b456c8afc8a87))) (q (q (w 0xd6428946b389aa 0x210c41c87158c42 0x2a0458386490c96 0x1acc1e9883d06fe) (w 0x211c402873d107e 0x1cee58686448d67 0x13540f98103161d 0x214239ec25f0b16)) (q (w 0x150c42087270d66 0x175428a85d9024a 0xaaa2a1c6e30be6 0x2c5c2c246b381a6) (w 0x20142e78b4515e2 0x214426d8543024a 0x24424a9c6e30bee 0x143c39786d90d0a)))) (q (q (q (w 0x10743cf84db02ca 0x2d1424a80bd1096 0x17dc42884db0a86 0x27cc21b46858dc6) (w 0x1a1441e81c3107e 0x136c4a985db0a2a 0x211c42288031076 0x17dc4288543109e)) (q (w 0x2f407546858dc6 0x1c3430b848b057a 0x54c3c5875d0eea 0xfec4db86f30df2) (w 0x70c41f89f306fe 0x13341da83d3107a 0x150c42786851082 0x1b8c23c85dd108e))) (q (q (w 0x1a1657a81c281d7 0x12b416989df1315 0x6040c287c31072 0x54c1b98aab0862) (w 0xdfc58c89538a26 0x1a1441f8af5107a 0x150c42780eb1086 0x1b8c2fb85dd108e)) (q (w 0x133427f884081d7 0x277e24881c3080a 0x277c54289331501 0x20da075c0eb13bf) (w 0x11ea523cad71626 0x41c5654ad7816e 0x162c1da8b15098e 0x1e1436387170a6a)))))) (q (q (q (q (q (w 0x1f0c3ca878d0db2 0x176412f8a470c8a 0x150c075884f0dc6 0xc1a38bc83f024a) (w 0x18e4428473b8e76 0x3ac09287170f0b 0x2a415b8b008e2f 0x1b8c4028717092a)) (q (w 0x46a38bc0eb0bb2 0x133c05283d90252 0x4a623d84cd0a26 0x1c9428584eb1595) (w 0x58437987c30f16 0x1cf41da89b707f6 0x27cc41f884706fe 0x70c3c281291086))) (q (q (w 0x1c5c4208933107a 0x17642a186e3024a 0xf6a075c9df01d6 0x4a62c3858500b2) (w 0x20e450882d315f5 0x1c5e4e987388de7 0x214439ec5f70c71 0x136c3c2478b8c8e)) (q (w 0x200c41d84370f1b 0x34c41b4437908a 0x2cf4494850e936f 0x1e2c075492989b6) (w 0x4943718543109e 0x191454b84c481d7 0x1b8e1bf83fa8a87 0x2bc40d5856d1649)))) (q (q (q (w 0x133c056800f03fe 0x29ea3c5c05907b6 0x7fc13a81ab0ada 0x24d43c58397001e) (w 0x176c2ea83730be6 0x8640ff478b80b2 0x1b4239883893a7 0x9dc3cf89d5067a)) (q (w 0x133c08180ad0856 0x164402883d07b6 0x1e2c428841904be 0xa4440283730bee) (w 0xdd23c5c5d50bb6 0x1e2e3c589df87d6 0x3ac4d9851f0b0a 0x40c1854a47824a))) (q (q (w 0x29ee12f81f3151e 0x2c944f9854f0c25 0x1b0453d4a97909e 0x2bc454b87790ef6) (w 0x201454780ad001e 0x17542f985db0bba 0x210c1b9805907b6 0x1c6c0898ac08ef3)) (q (w 0x13cc29a86c50e5a 0x29ee1c984908e37 0x1de41e9871b1081 0x176c4d985f710a2) (w 0x147c2c283b50baa 0x291c42180eb024a 0x18fc38d88508ef3 0x1de41ba83cf1082))))) (q (q (q (q (w 0x274c1da8a471086 0x147c2ed858500b2 0x201409280eb1366 0x213c2f888508e37) (w 0x1e2c421864d0c92 0x26cc2ea85850e36 0x3ae09280eb0a3e 0x53238dc9670c89)) (q (w 0xddc200477980da 0x2f43ae84990df2 0x1be632289ef0f22 0x27140a6478b80da) (w 0x1b43cf479180da 0x259e2158401100b 0x1e5436c86c70a69 0x4942e985870c8a))) (q (q (w 0x2b1a29ac0eb1082 0x1ce42438537074e 0x19143c7877b0e16 0x2114401883b06fe) (w 0x2bd441e46c7908e 0x20fc21a86c70db3 0x14541ba8467150a 0x11d429a85d71082)) (q (w 0x14d654280eb06ea 0x9ea290c19b0a41 0x6540e4427b8332 0x73e0ca81ce8393) (w 0x7fa292c19b0a49 0x65c10041ff832e 0x80e0cb82028403 0x9f20e6c1950399)))) (q (q (q (w 0x66413c427d8332 0x9de0cc827684f3 0x7e2363c19912a9 0x14a42aa41f9831e) (w 0x17b629685ec8aab 0xe22385c6511241 0xd841e4438986be 0xf1e1b083c68793)) (q (w 0x155a1e2c3610789 0x14b42f745578a52 0x17ae29685ea8bdf 0x6e2137c19104dd) (w 0x14ac2cd41b9831a 0x166629585988b37 0x110a223c363088d 0xd8c222444386c6))) (q (q (w 0x6ee0c681ba888b 0x146a1c3c35f070d 0x64c28c451b8326 0x14760c9851c8a33) (w 0x282a39cc0d713d9 0x13fc488478f8c9a 0x24862798ac09223 0x1aa24a3c4f9128d)) (q (w 0x20bc16a46a98322 0x25560cd89f085ab 0x2aea4e2c3611539 0xd8c55a49d38a0a) (w 0x248e27c892293db 0x24a23c8c5050f21 0x27544e7492989f2 0x197632e8000939f))))))) (q (q (q (q (q (q (w 0x232fc65f0001 0x196400046578cae 0x632d80008cb3 0x68a32dc6870345) (w 0x1a2c0d146878d12 0x1a2e34681a28d13 0xdb20d1c68f0345 0x1b841b6468d8dba)) (q (w 0xea637683a886db 0xea2322c7950c89 0x1d7433943a98ef6 0x19de39686768ce7) (w 0x1b9a347c77d0e61 0x1df434946dd8efa 0x1a763be869c8d27 0x1a1a32bc77f0cad))) (q (q (w 0x1dfc34646878efe 0x1b863b987328d1b 0x1a2232cc7730cb1 0x1dcc36f46898ee6) (w 0x1a5e3ad86968dbf 0x2373c75b0e85 0x1d6c34540018eb6 0xdb63ad836c8d17)) (q (w 0x1972376c7230e05 0x1c8c59d465d8e46 0x1a6e365869a8e07 0x1ab2351c6cb0d45) (w 0x1b2c32f46ad8d96 0x6560ca800e8cbf 0x3a0d4c1a9001d 0x65c007419b8336)))) (q (q (q (w 0x6660cc800e832f 0x3a0d3c1a7001d 0x20b400746cb9042 0x1cb6414800e8e47) (w 0x3a398c7e3001d 0x209400747339062 0x3e3ce800e8e87 0x6c2003c0070361)) (q (w 0x340d8400b8016 0x6c61b2851a801b 0x147228cc3650a31 0x149c0d8451b86ca) (w 0x146629385188363 0x290228dc5270a35 0x192c4a7451d87e2 0x1d762818ad28eb7))) (q (q (w 0x274a3b9c05512a9 0x140c570477b82ca 0x1dfe32489288efb 0x31c24689cd0a6d) (w 0x1f0c41b837f0a2a 0xbbc16e883d0252 0x187431084190a9e 0x192c427884b1072)) (q (w 0x2a1421a85350c8e 0x211c225883f089e 0xdd423a863910a2 0x1c0a29ac12501d6) (w 0x127e24384a9093e 0x14d43cac41f1095 0x12340a284028a6b 0x26e44c889650992))))) (q (q (q (q (w 0x1e765728983156e 0x153431081c70d8d 0x175c20c8397126a 0x114c23a83db032e) (w 0xfac02c8375089e 0x147c2c280eb1366 0x1b8a29ac535024a 0x1afc18347e3877a)) (q (w 0x10643f1883c9043 0x20a60848b08904b 0x14d4416c5210ba9 0x2594412884a9063) (w 0x20fc5428929956e 0x214432388471082 0x17dc2f9884f0d0a 0x14d442483751062))) (q (q (w 0x14d449488488d0b 0x211c1ba844b107e 0x20e41ab863c9063 0x24a6323864f10a2) (w 0x20e4271817d0fc9 0xef44dc864b0986 0x18e441e86f510a2 0x25cc5818419104a)) (q (w 0x144c4188929109e 0x14d44248841108e 0x2a1441f8475086a 0x1a161ba86850896) (w 0x1a142278af5154d 0x662342c53506ea 0xd3a412c00b000e 0x1e5434248318626)))) (q (q (q (w 0x253e08487e48d0b 0x255622f80b10bad 0x26024b9c5a90c71 0x1b324e6c5510aa6) (w 0xbfc2bd49d3924a 0x2756062848885ff 0x13424f8c315060d 0x4141834a0b87a2)) (q (w 0x19f2523c3131483 0x41c3ae48219042 0x175c23a85da953b 0x2144323884e956b) (w 0x53255dc5f70be6 0x1322560c4031386 0x27b43298ac7822a 0xde42c8803d134a))) (q (q (w 0xffc2bb857d0702 0x25943a6872b07f6 0x20ec4228ab71272 0x2b2e1de85151006) (w 0x2bc407782b701c1 0x3be0528513092a 0x21443a68a450c71 0x3bc41f8acb156e)) (q (w 0xef428a846708f6 0x20141ff40ef8bb2 0x2b2e4b28a458856 0x254e1fb8ab712a6) (w 0x273c0368adb1095 0x124424a8377017a 0x213c0a98953107e 0x17742fb85f30a26)))))) (q (q (q (q (q (w 0x2a9c42083bd01de 0x14d41ba884907ee 0x1c6c1fd40ef8db2 0x254c41f849106ee) (w 0x20f45538841077a 0x17dc2f9884f0bba 0x21241ba80ef0baa 0x194a077caf50a6a)) (q (w 0xf9c38dc9a5022a 0x132401e838106f2 0xfec2bb857d0986 0x25943a6872b07fe) (w 0x20ec4228ab71272 0x16ba4a9c3bd1006 0x16be31c863d044a 0xe0401d810d0cb9))) (q (q (w 0xffc1fd84c90e6a 0x254c4b2872b0362 0x200c41d8ab71272 0x21242de883d077a) (w 0x2bd441f84670a5e 0x10d4227844b1082 0x14d4342837501de 0x112c553884081df)) (q (w 0x254e41e8a8109fa 0x2a124e8ca7b13a1 0x254c4e8844f0896 0xdd4342853501de) (w 0x14d62f98b2881df 0x254e1c083790db5 0x15da4e8c4e31571 0x1e540774a858a2a)))) (q (q (q (w 0x2ae64e9835281df 0x2782569c65f0e09 0x2b66005800d000e 0x49a56dc3570c7d) (w 0x1f0c3f28ae1820e 0x2ba60a9818302fa 0x1bee33f84ad0df5 0x26da57dc74b0aed)) (q (w 0x10d426749b7867a 0x1332580c10315fb 0x144a583c45507d6 0x14d44278abb1252) (w 0x1a1407783751096 0x2712342c79501df 0x13f426284c70882 0x24a61bb83fa8f2b))) (q (q (w 0x18ba55dcaeb0c65 0x1b5c1a74b098b1e 0xb9c1768ad8961b 0x2c564e9834e9627) (w 0x18cc41485c10989 0x2b943c086bf1372 0x20a6084831d124a 0x127a2e0c5c10c65)) (q (w 0x146449a873506ee 0x1d8438785c50a2a 0x127e2978ae51272 0xfe44e284a9090d) (w 0x2be40a680cb01a2 0x132449c870f0cce 0x18f258bcae51372 0x9a45674b1988ea))))) (q (q (q (q (w 0x163410e85b2959f 0x2bca59cc585165f 0x20e415e86f305a6 0x2cee05e849895e7) (w 0x10ec57480c50df5 0x271237dc1830f86 0x17742e24ae986f2 0x3140ae8ad4967b)) (q (w 0x197c3a34ad5895a 0x177c18a898a968b 0x16740944b4785a6 0x1f940838b169693) (w 0x12b43e18b1782f2 0x2d2e0a98803108a 0x54c4018845162d 0xd3c5148616962f))) (q (q (w 0x1c444cb86d70eea 0xb4c5a3885113aa 0x20e45a58b170f86 0x20f40a9843b0df6) (w 0x54c3c546fb8832 0x1bec41f842b0f3e 0x106441e837508ce 0x212c2898685109a)) (q (w 0x29c4f046fb909e 0x15c3c5c49515e2 0x11244eac4cd099e 0x5345658680962f) (w 0x1b456a4acb80da 0x1de256ac1830f86 0x40c0a98b479276 0x24e44b58a449697)))) (q (q (q (w 0x13441da883d148b 0x144c20c883d1696 0x1e7a5a5c42b0f3e 0x20fa565c42b1596) (w 0x2d2c4254b4d962e 0x2be237dc6fb1082 0x1b625a5c0c502aa 0x2a0236cc84109fa)) (q (w 0x1bec36c8af5162e 0x4340a846d986ea 0xe041bc8483138a 0x291449b896b12ce) (w 0x200c42286451272 0x1bee215879f00da 0x121c00e80cb15d1 0x291437d89ef1322))) (q (q (w 0x1b440188451306 0x20a237dc42b0f3e 0x213455587e509c6 0x1bea414c3750d0a) (w 0x54c233883f0876 0x20f4342884d0a26 0x1be41ba88411052 0x20f4289815300da)) (q (w 0x2104414842b0f3e 0x1bee1498ad88df3 0x188431c863d0b4a 0x2142414c5fd1522) (w 0xdd436c88290df2 0xef4522884a8df3 0x210437c8849107a 0x197c37583868df3))))))))) (q (q (q (q (q (q (q (q (w 0x1be657a86f892cf 0x133a574c5fd0b5d 0x4145a54b4f8206 0x2aac0c087e50f86) (w 0x2d2e1ba85130862 0xed45a8c10309a1 0x10ac3cf8a450ef2 0x2d2c0a98645126e)) (q (w 0x1be458b883f0a26 0x1e0a37cc83d06ea 0x17f431c47838eba 0x1be657a86f8948b) (w 0x10d45a5c3b50999 0x2ce61e98b3896a7 0x18825aac4350929 0x2d6615e8b578bba))) (q (q (w 0x21025adc2b50929 0x20f454084fd162e 0x1be637c8af506ea 0x2a0608384e30989) (w 0x1e162ee85df0f09 0x181a5aec2990c7d 0xbe438c4b5f8532 0x18e45af863e8e33)) (q (w 0x2d8621a849096bf 0x2d962618b6386ee 0x8e42118b3306a1 0xcbc41c8b338b76) (w 0x18fc3f28b67861a 0x142c2d4884109ba 0x24e44b186450dae 0x6c41be848696d3)))) (q (q (q (w 0x68c34784350e06 0x1454167865b0baa 0x15ec2bb883903ea 0x18f43f2858f065e) (w 0x211426c84dd0f1a 0x142c42688031076 0x2da41ba84670bee 0x258c309854f03be)) (q (w 0x19e44c889150e96 0xef44c18ae51272 0x2134420883d1092 0x173421b884696d3) (w 0x49442785150a3e 0xfac2c2443781d6 0x10dc5b6c12916d7 0x20f44278b69024a))) (q (q (w 0x10de41f884d1082 0xc1c243811512a5 0x2ad42ea825f086a 0x15dc1ba81f70a2a) (w 0x163c2d4830d0af6 0x1364238878d0c7a 0x1774401883b108a 0x8342cd4953877a)) (q (w 0x2dbe2be8b698aee 0x1d2c4b189530a15 0x2b9449c86691322 0x254e42886451306) (w 0x17744a98a2b1091 0x210441e883f086e 0x18fa21bc84d10a2 0x13743f285a916ce))))) (q (q (q (q (w 0x2a162c78a8496cf 0x17dc225878d0baa 0x153c2858b6706ea 0x24543a589630c26) (w 0x260c57289390dae 0x24ba5b8c3bd0c8a 0x108c36a879f12c6 0x20e456c855d1666)) (q (w 0x17e4186832f0666 0x1f942d4878d0c7e 0xb4c586492f89ba 0x20e43e1875102e2) (w 0xcbc28a80b70aee 0x175423d858f061a 0x17dc225878d0c7a 0x13743f2892f06ea))) (q (q (w 0x25c45b283fa8ea3 0x26d62858725136a 0x2132586c7070889 0x17345154b3396e2) (w 0x3ac225837516d6 0x213c5998849024a 0x1d444164b33909a 0x21241ba83bd0896)) (q (w 0x20b63c68a2b0b52 0x3ac42483bd1369 0x20b44b983750896 0x212c21b8b330bba) (w 0x2144420883d109e 0x25c32f4437909a 0xef42bd84c90082 0xe0426c86e5012f)))) (q (q (q (w 0x121c24484c306f2 0x2b944c889b90e96 0x212423383bd1306 0x163c2d4859d06ea) (w 0x20b6401883b108a 0xaf41698ae70911 0x20e44c186791322 0x18fc3f28479065e)) (q (w 0x13743c68b5f0f0a 0x213c21d882d0b7a 0x2a62416c843107a 0x20b458e4973877a) (w 0x20b6421883f1096 0x2bca1c4c0190711 0x18fc23c8679065e 0x26d63c68b5f0f0a))) (q (q (w 0x153c494c9290a89 0x44c26485bf0c26 0x163c2bb8517108e 0x16f42b78525077a) (w 0x213c2de89b49533 0x21224dac4dd0fca 0x25ac4da859d1532 0x24e448a89b90e96)) (q (w 0x212c427898315ca 0x20b6416883d1086 0x184c4dac1df0aa9 0x145c2df8a998cf2) (w 0x2c722dfc983122a 0x20b64288843105a 0x21241de85170aed 0x10da573c58f0b3a)))))) (q (q (q (q (q (w 0x10de4208843105a 0xcbc579834f1071 0x2d7c31f8479061a 0x13743f2884f0f1a) (w 0xfec28b8388905b 0x21241de857707fe 0x20b42c7884b0b3a 0x24e436b874b12d6)) (q (w 0x1ba42de864515ca 0x211426c85090d1a 0x129425989f31076 0x18fa579c84f095e) (w 0x59c3f28839065e 0xef459b4b3382b6 0x143a5b2c59d1092 0x212c5b28b339666))) (q (q (w 0x258c57289b9107a 0x210441e8af31272 0xffc09f850e95e7 0x26e44b58963098e) (w 0x2d961de8ae51272 0x2cce49c89631665 0x2dae2c283b50985 0x2dc6075851f086a)) (q (w 0x15dc3a7872b166d 0x17dc22585d50a2a 0x16a44248375077a 0x20f4599858f024a) (w 0x21344f988411096 0x2b5a3a7c85115e6 0x3fa599c5f70896 0xaf45b386f303de)))) (q (q (q (w 0x17e456c830d069e 0xcbc41c83330f1a 0x13743f285a90c7e 0x212c599837513a6) (w 0x1d3c28484dd0fca 0x12dc3e18af3109a 0x213c421843713e6 0x2b6221bc8511082)) (q (w 0x2bce12c874f84a6 0xe225b3caad0991 0x1a341ff83fb0dd2 0x5c43e14b738966) (w 0x2dde0b8834e96eb 0x118a5bcc9b71071 0x2dee24c84910156 0x4a42918b7d871e))) (q (q (w 0x10dc2ce836f06e2 0x2dfe4f9850710a2 0x16ec1ae854f1641 0xc340b3825b1072) (w 0x177c31786330b1e 0x260c48a85bd16fe 0x2c864278ae51346 0x18bc31982130b31)) (q (w 0xfdc590850e96ff 0x143a590c8491096 0x1d542cc4b8182a6 0x2e162ad85449707) (w 0x2d945904b87871e 0x24e44b184bb1702 0x2c8649c89630a16 0x171a5bec37116f9))))) (q (q (q (q (w 0x2f424a4b818a2a 0x2e2e06d81c89713 0x2b9c42483bd16e5 0x136441d88450b3a) (w 0x129426d885109ae 0x20e40368946971b 0x20b40ba81770f3e 0x13743f284db10a2)) (q (w 0x12dc3e1850913e6 0x1b5c3a58b8d109e 0x1914572866712d6 0x2c8442785bd1272) (w 0x54c288482d9096 0x211c5c38947886e 0xfdc2ce8ae70a4a 0x21442de84bb0a0e))) (q (q (w 0x2d7a573c93912c6 0x54c21b8b8d86e2 0xfdc28888510a0e 0x258c2de84bb15ce) (w 0x25c4244ae79272 0x200c41d858f0b3a 0x25c5c68946812f 0x121c1c083790dca)) (q (w 0x2b9c41f843b0912 0x1c3c39589630e96 0x20ec422893915ca 0x16f425d850707ee) (w 0x136c42884d709b2 0x25e416884b1642 0x1262416c38f0a89 0xe3c24c494781b6)))) (q (q (q (w 0x2c861b7812895cf 0x2b625c6c51f170d 0x20e41ae82eb05ca 0x143c0a9825b02ce) (w 0x268c4b18635061a 0x16842c78ae51272 0x2d94424859d10a2 0x2caa5c7c4b70f86)) (q (w 0x3ac22583750846 0x2e4e1d785ba9723 0x143c5c88b9584b6 0x2124426893912c6) (w 0x27cc4258b8f16ca 0x4925b2c84f012e 0xe241fd4b8f971a 0xe644a1438987fe))) (q (q (w 0x147c5908b709723 0x2d9458e4b218976 0x2dc628f8b3e96cb 0xe0424580150805) (w 0x12fc04d8af88807 0xe0c01e865f158e 0x15ec5b983fb07fe 0x24e44dc874b12d6)) (q (w 0x167442483bd15ca 0x2144401858f1096 0x1b9428484a509b6 0x136441d88450966) (w 0x147c2c24ac789ae 0xc1408a826e972f 0xb1c0d182070612 0x19a41a78351059e))))))) (q (q (q (q (q (q (w 0x2b640e886450dae 0xccc19783311072 0x200c563863f061a 0x136c42884dd0fca) (w 0x1aac38180970a12 0x211442784b306da 0x2d9426b84d91076 0x186414285ec8d57)) (q (w 0x2e6622585d4958f 0x15dc28a8b870ea1 0x163c5c78849077a 0x152a3a8c4db10a2) (w 0x28441c78b8f8382 0x2b6433c83750aba 0xcbc19885dd0bee 0x1d4431f878d0666))) (q (q (w 0x13743f28ae50e96 0x213c26d8851125e 0x212c3558097109a 0x17dc5cc475196ca) (w 0x2b1e56386129733 0x1f0c0ba803501fd 0xaf441c86f305a6 0x2b1c29883fa8de7)) (q (w 0xdd41d0836d0eda 0x14841de85771732 0x163c2ce85a91092 0x1364426883b108a) (w 0x245426d885109ae 0x25ac572874b1306 0x1e7a5cdc8471272 0x54c0b984370de6)))) (q (q (q (w 0x144441c8507109e 0x1e3419785dd0cf2 0x24e44b18b9b0c7e 0x213c1fb884b0ea2) (w 0x214426e87e50976 0x1aac04b8b6509b6 0xe844a98a96886f 0x14540d887350e06)) (q (w 0x167442483bd0aee 0xfdc41d88450b1e 0x136c42884d709b2 0x20fc4258847109a) (w 0x25c5b286ab086e 0x2b943a58983122a 0x28441d58b8e8de7 0x2b6433c83750aba))) (q (q (w 0xcbc19885dd0bee 0x1bcc31f878d0666 0x213449784dd0fca 0x212c42384db10a2) (w 0x213c04b8b650d56 0x16742bd8848812f 0x12f41fd46f38b1e 0x24e44c8896b090e)) (q (w 0x20fc04b837f1306 0x25e3558b65086e 0x175a21bc38f0a95 0x16a455346ab8bf2) (w 0x1e361fb87518b3a 0x75c00982a50371 0xea4200853b0c32 0x211434b836d0aa2))))) (q (q (q (q (w 0x4e48a8a531076 0x1c0c0d1832116f1 0x18c40ef85510506 0x111c2ef89270c26) (w 0x214427480130e02 0x20ec422858f0f1a 0x268c48a88411006 0x10d449c896b15ca)) (q (w 0x121c245809b08d6 0x75e1bf89831322 0x10ba152c3e307f5 0xdc41b985bb15e6) (w 0xa64309854f16be 0x213c31f86390bba 0xfc00a865e8533 0x26c190c40107f6))) (q (q (w 0xdfc4f9848b090e 0x1b9441d8803107e 0x21442ef86130aa2 0x1c0422385bd0532) (w 0x26c0eb82a50026 0x25ac243848b08d6 0x260c49c8991122a 0xfdc41d884506fe)) (q (w 0x20fc04b8507109e 0x17b433c401393e6 0x2b1c2aa819f03be 0x1a3438187410ede) (w 0x15120cfc983122a 0xdd4243855b06ee 0x111a0ebc46708d6 0xea6243848b0136)))) (q (q (q (w 0xe841ba844f0f19 0x189c41d8845033e 0x19722f6c84d0b52 0x1d142bb83c10196) (w 0x77c2a285550a2a 0x184c2ad801d06ee 0xdd424484870cf2 0x119c1b4846b08e2)) (q (w 0x211c401883b0bda 0x1d2c4c189151322 0x21242d4858f15ca 0x10fc19043698b3a) (w 0x1b7c1bc84870916 0x75c277871f0e42 0x21141b485bd0a4a 0x211c42088031076))) (q (q (w 0x189c4b589831322 0x14440ad85a90b3a 0x2b1a0ebc93912c6 0x1a3c2a2876b0a9e) (w 0xda628a88470362 0x155621f8b450b7d 0xda42aa81410911 0x1bcc2bb8377007a)) (q (w 0xf8c15283ff0806 0x21240eb836706d6 0x200c41d86270b3a 0x1d2c4c189151322) (w 0x14442c7896b15ca 0x1c120ebc93912c6 0x122c04d84470642 0x2d2c2bb436b890e)))))) (q (q (q (q (q (w 0x10d4557851f1092 0x2b943a58983122a 0x100e1bb884d1082 0x1556092855b1235) (w 0x155442483c10aed 0x100c24480cb0cbe 0x1c0c37287350362 0xdac1bb83790702)) (q (w 0x200c41d8845109a 0x1d2c4c18991108e 0x163c49c896b15ca 0x20e412d835c8aab) (w 0x18c415e830d0692 0x13942aa85df124e 0x54c0eb885109d2 0x20fc04b884f0a22))) (q (q (w 0x2b944d1801313e6 0x75e2c7893912c6 0x2a622aac37906d5 0x197a2dfc983122a) (w 0x2e5c42483c10196 0x12240a083ff076a 0x14442df86290806 0x1bfc0d883a90702)) (q (w 0x26940cf87410e6a 0x211434687030dca 0x15544268963108e 0x260c4c8893912d6) (w 0x12220cfc83b1006 0xddc0a083690806 0xf8c152851107fe 0x211c0cf84e907ce)))) (q (q (q (w 0x25ac4c189151322 0x16fa0cfc93912c6 0x10021b4c68d0e82 0xde4288848b0282) (w 0x214427485df06d2 0x21140cf85bd0532 0x141c42783f71076 0x4c4f9883f012e)) (q (w 0x25ac4c189151322 0x67e0eb893912c6 0xcc42a581e115b1 0xddc2a785bb0666) (w 0x214424386130c7e 0x139423584710fca 0x24540eb819f09ce 0x20fc42789831322))) (q (q (w 0x4e009884713e6 0x67e08c83d909a1 0x1c0407583a106d9 0x211424383a9086a) (w 0x3aa0ebc84d1076 0x185a1d4c375089e 0x1442201c613136a 0x13ba238c5bb04b6)) (q (w 0x1752273c6df0e3e 0x4c42544ef886a 0x171405084428027 0x2e3407545558b8e) (w 0xf643c545bf88aa 0x16122f6c4cd099e 0x152a30bc59f079e 0x45c4f083990926))))) (q (q (q (q (w 0x124e26684cf07b2 0x18a62ce8b1716bd 0x11c4249859f1401 0x115c08c89e088e3) (w 0xe64249c4cd09a2 0xed423885250a8a 0xe842a783a507f6 0x16f42ef83690c26)) (q (w 0x260c48a883b108a 0x14bc49c896312d6 0x133c1e8878a86d3 0x11542df8aa7099a) (w 0x213c1fb8369109a 0x13a404b88410026 0xda627587e509ca 0x10041fd803f0791))) (q (q (w 0x155429885170793 0x1b7c4d286ef0dfe 0x21142ef86130aa2 0x260c48a82f91076) (w 0x1394274893912d6 0x14c622a89d488e3 0x213c1b48471108d 0x4c298884d08fa)) (q (w 0xda642580971082 0xee4273815b0a21 0x145c2e285770bc2 0xdd41d08b87108e) (w 0x149455384350892 0x163c2ce85a91092 0xfdc41d88450532 0xbe40098507109e)))) (q (q (q (w 0x2b943a58983122a 0xda4428893912c6 0x212c2de80971082 0x2104298884c8533) (w 0x2c2c06c8adc86d3 0x4c14c836888e3 0x2e442494299812e 0x21144238b73076a)) (q (w 0x1f0c257847d1076 0x115c4f04369896e 0x16fe1ec85ed1286 0x12642df80d90925) (w 0x145c42483c906ee 0x211436f86ef06d2 0x1f0c25984af1076 0x1f942748841096e))) (q (q (w 0xbe44b5855509d6 0x269437f89831272 0x20ec42284e90bbe 0xda625784b308fa) (w 0x14942d48b8706e9 0x52a2f6c62916be 0x17b4425468f817a 0xda44288847162e)) (q (w 0x4c2de884f0532 0x7fa34bc0971082 0x16142c3821907b2 0x1bce425859d0c7e) (w 0x1d06297852310a2 0x1a3c29b83770931 0x13442e281030c1e 0x15dc55383b5086a)))))))) (q (q (q (q (q (q (q (w 0x2c5c5af858f0b52 0x212428b85bd109e 0xf9c1f185768f1b 0x24dc3c68840924f) (w 0x260c17c8a530c8a 0x1d044258ae50e96 0x16f41b488510d2e 0x25c420801307ee)) (q (w 0x213442782990a12 0x25c42080130a62 0x17b214ccb1d0027 0xdc40754369962e) (w 0x9a450a45ed96e2 0x40c08c87e5063a 0x36c1ec883709aa 0x2d0c24a8af113c2))) (q (q (w 0x1a5e2ef84b70f86 0x14645bf875f0aa9 0x269439a87570dfe 0x10a459547418e06) (w 0x17143b389630a1e 0xf841ba8b870a2a 0x1a5c21a84490e82 0x12cc41d88450ade)) (q (w 0x177c42084af094a 0x15c41c447418a5e 0x269437486ff0aaa 0x25ac31785910d1a) (w 0x2b9449c82f91346 0x14bc3a088491306 0x1294259883b108a 0xe2642685df095e)))) (q (q (q (w 0x2afc4f083910b7d 0x12dc3e1869708ae 0xfdc2c283d9079e 0x16fe2ef862f0b1e) (w 0x145c2c887070aa9 0x268c31785bf1092 0x148c4c18ae505f2 0x21342ef8389108e)) (q (w 0x12cc420883b108a 0x4c29884af094a 0xa6404b884113e6 0x2845694013909e) (w 0x6dc2e285c70aaa 0x14dc29e80390c1e 0x36c1bb89e1106e 0x2d0c24a849115e2))) (q (q (w 0x12bc25288031076 0x15da1c4c4b70f86 0x1b9432d83b90b2a 0x6d401c865f0ca6) (w 0x36441b89e104d6 0xddc1c1849901b6 0x183c2f185370a72 0x10d422b85c50b96)) (q (w 0x200c41d88450712 0x1f0c42084af0966 0xda44238517096e 0x2b9452982f90e96) (w 0x213431488491306 0x2104427829913e6 0x14c40098851012e 0xa6404b884113e6))))) (q (q (q (q (w 0x25e30885c88027 0x212a135c11914a1 0xcc0f840138026 0xda61da83fe8533) (w 0xe2626880550b19 0x16562a683ad0a8d 0x52a2dfc3990931 0x1b341a9462992da)) (q (w 0x36406b89e08d2f 0x134405784608dd3 0xdcc1e78b2d0dff 0x4c53e88428e0f) (w 0x4c3c4474186e2 0x1e243a086d88f13 0x144a009c0131086 0xc5448646d982fa))) (q (q (w 0x1e2606889c48e83 0x1e223c6c6110c65 0x131424684c3021a 0x254e48d8846925f) (w 0x25b6212841f0df1 0x17224dac0bd16a9 0x285626789d5886a 0x2d7a528c3b509a1)) (q (w 0xf742684a978b52 0x2a9c2308009015e 0x19e4514834e87bb 0x4e009884a9453) (w 0x2a662b1837114c9 0x2abe344869f03f1 0x188a495c92b0a1d 0x87c56c8ac783ce)))) (q (q (q (w 0x156431f85bb0bfe 0x4c425859d1456 0x2bce01781c895bb 0x134421a83b5144d) (w 0x2bcc2a24a27899e 0x15644254af38a8e 0x1594178861e9617 0x2d0e56f8af29657)) (q (w 0x1564594847514c9 0x188c1598af2968b 0x10ba5a5c54715be 0x1d3e2dd81e70e9e) (w 0xdcc30084cd0afe 0x29943118b4506e2 0xfdc2ac8b4b1652 0x12325b2c84b0026))) (q (q (w 0x20fa5b9c43f0196 0xed41ec878b0dc6 0xaea371c4cd099e 0x159414880050396) (w 0x188c23a8609147e 0x1f0c41b82e30c42 0x123425380bd01a6 0x211c41f837f090e)) (q (w 0x167c2c241cb886a 0x2de62b183748577 0x1b8c0e58b1714ca 0x212c2918617108e) (w 0x2adc4c8896516ca 0x210442180131306 0x1b8e02a81fe8397 0x20b25b2c55f0a89)))))) (q (q (q (q (q (w 0x1274285482d8abe 0x1bfc2664b7f89ca 0x16944fb863e8dff 0x2cf659e861c971b) (w 0x13445c686e30b19 0x1bce37988408dc7 0x1bca5c7c2ef0c45 0x72e0e58add0a46)) (q (w 0xd4c56c82511071 0xaf45c9823903ce 0x2bcc2248b5a8de7 0x299459286230a8e) (w 0x2d6e2ac8a9915be 0x133a5cdc315069d 0x2e7e22b8b9d822e 0x124e24983d113c2))) (q (q (w 0x4c1fb8b5b1095 0x124e24987e496b7 0x2d6a5d0c31506a1 0x11d45534b5b8a4a) (w 0x2e8e532861d06e6 0x2be404e806f0ca5 0xc2494ba593de 0x26945d2847102b6)) (q (w 0x17142e583e10bca 0x126421a8375017a 0xdec41f8491162e 0x14dc1bb837f0706) (w 0x211454c8ba30a9e 0x4c1fb88031076 0xbe4529851710a2 0x210c5ad88471306)))) (q (q (q (w 0x21044258849109a 0x15645a544718396 0xdfc4b583fa8927 0x40c093878296b7) (w 0x10d45ad83b509a6 0x188c30e85dd0b8a 0x199c1bf85370a9e 0x171453785368f07)) (q (w 0x125424c843506ee 0x289c0818af9017a 0x24e40098783107e 0x1d2c4c182f914a6) (w 0xd723c1c51715ca 0x1f0c41c832f05de 0x5840b3825b0fca 0x211c3c1815302b6))) (q (q (w 0x213442580130926 0x72c42485251086 0x187a0e5c84108e2 0x2b0a12dc5ff05b6) (w 0x1a540dd4471879e 0xdc41d78a648f07 0x2b0e4b6884a94df 0xbe42e241cb8396)) (q (w 0x4344e24b5b9306 0x1cac49784c50702 0x211449c8a9b0e1e 0x1274251843b1006) (w 0x72c42884db163a 0x1d3a497c843109a 0x177430083731612 0x15645948a650c46))))) (q (q (q (q (w 0xfdc5be884b10a2 0x24bc41f89250f02 0x12ec421885109b6 0x13123a7c0130396) (w 0x70c21a8a9b8226 0x214426d83f71532 0x72c49c872b0026 0x24bc41f874f1096)) (q (w 0xb6c310474f9086 0x1694199863e925f 0x2b7656e874e9613 0x16742b28ac70b75) (w 0x2c762ff8ad8958f 0x2dd25d1c59d16d9 0x2c4c56c883905e2 0x2dd65ba8838974b))) (q (q (w 0x212a5d3cb090fc9 0x1d3c56e85231746 0x25b40e584bb07ee 0xdc41b986f88e9f) (w 0x1d3e3a7884a8df3 0x25b6198833315b1 0x197a56ecb0b0025 0x1b945b381f70882)) (q (w 0x20ec42284d909ae 0x25ca5b3c57d1006 0xdec41f8b6716c2 0x14dc1bb837f0706) (w 0x1d2c56e88470a2e 0x2b943958a5305f2 0xef442689391306 0x210c0e5874f1092)))) (q (q (q (w 0x2ddc41c4b618a9e 0x20dc17182dd0f86 0xaf42e382fb04d2 0x15f430e86230bba) (w 0x1d2c49488470a2e 0x2b94366896b05f2 0x213449289391306 0x1d3c42483bd0a4a)) (q (w 0x2d8400988430396 0x25b431e41cb9586 0x2e9a3a7c4dd0fca 0x25b4320492989ba) (w 0x24be2fa892e96c3 0x176a4b7c96f0c65 0xac413b4ba788b6 0x1764158c28b015a))) (q (q (w 0x2eae061814a9753 0x14425d6c3ed0999 0x1f0c41c84a702e2 0xdaa5d7c2e305ba) (w 0x1c94285436b96fe 0x2c7c4214b7f89b6 0x2c341d183fa963f 0x16444908469013e)) (q (w 0x2c8442483bd12e6 0x18742ee862f0b1e 0x24e43c0896b0e56 0xfdc41d8845124a) (w 0x136c00981cb0b7a 0x2c7e56e8b1f1086 0x212429084ef12e5 0x2c4c1748b7489df))))))) (q (q (q (w 0x4dc4a74b2195b2 0x40c2c589f70436 0xed428781531642 0x49421a84c50986) (w 0x212c2b184ef01d6 0x4c0e586211522 0x2494392884309b6 0x214458f89390e56)) (q (w 0x10d42e68b6a824b 0x10d40e140eb81d6 0x158c075884912e6 0x1774317858f1096) (w 0x4c0e583f7024a 0x1e0441f884309b6 0x2c7c49c872b124a 0x2e54379412590a2))) (q (q (w 0x4c2fa84db01d6 0xe8c586421b8396 0x27c28583fb08d2 0xef44b985911242) (w 0x163c425821b1092 0x187431185dd0c5e 0x1e044b5872b024a 0x249449c86cd0e4a)) (w 0x72c2de883b108a 0x210c42884db0026 0x24b 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(9,1116988373690204239),(75,111830102944381927290249266),(117,57494080609760700549266129388755976283),(119,1094498418201002158),(142,14631010459),(143,15101231311),(146,623989486065773527869323657295),(147,1288077324331466777),(148,8707921672962785788108),(202,91819019944070),(203,94018043199622),(204,98416089710726),(205,124804368777350),(207,129207314391179),(209,14905419600110310195234),(210,92918531571846),(211,95117554827398),(212,99515601338502),(216,194621209362531),(220,1324087979945549830),(221,1324114368224616454),(225,1035946125889749192),(228,819750800968704134),(229,1089966775925981263),(230,1035927981128999046),(231,1035927981531652230),(235,465545327549641549699088304010208299548742),(245,900821639964467334),(252,1342130966025822218),(255,95669055742090),(256,128654538801323),(257,128654404575370),(266,133056142303399),(269,258937170821360090062689068701197401564829509330100303),(301,1139547610493149365),(309,8966104026352293486731),(311,11289920813158069854226),(315,100067639189650),(316,133053122248883),(317,133052988022930),(318,133053122240658),(332,70124486732194071539032209),(338,12322848430735546228806),(344,12416606363),(349,1085496717980836042),(362,614054529363309102598229131288),(379,1116998273120780440),(380,3449203),(383,13355929156954310025243),(400,8296332500252447499213750187253778),(436,1504313882280845326),(437,2158009666832148800128573056675220720030741770690303115298),(438,14794739153262386675778),(451,12027736546106405347334),(452,1058470171944501387),(463,8486466158039661658246),(468,8966176086145489240238),(482,12175256455500821782538),(483,12175328513094859710474),(484,827043686533885362014251483206),(494,73148646149317541506957516),(500,2842911),(513,931039717589282765552942252104),(520,14228775057),(523,116562125750417),(539,1044962121573015718),(545,12470404365078758055954),(546,12470512451469814947858),(547,12470512453668838203410),(568,1139539913509396685),(569,37782400143604484420018190),(585,1121528813870399662),(589,1040449725517127830),(591,1520415186962817106571511853606216649854713179204422828098),(627,2515266406971510306941989988876316),(630,2028478672963555933725056765018140),(634,10551974509359336529975),(646,136904768413865),(652,194620672491619),(653,194621209395299),(654,130307832815788),(656,15705358563),(657,16242229475),(658,16242262243),(664,133605361377454),(666,1121529914053157077),(673,4722789871818260496410),(682,916177787583101432530488442964),(683,1621361843598065704),(693,9150670557827942449320),(714,127008761258150),(716,1639370194860736556),(717,1639378441399271468),(723,8670987641972487217325),(727,1139544862251368652),(735,127008022642823),(736,940873120095320660024565923891),(756,1711436585998581813),(757,13724918087124272185396),(758,76171477315286115515252910),(759,13724936103172250435636),(765,15906537672),(779,1085496717980950733),(788,38689205319407377899012118),(802,28992077918),(809,14351864145614343323654),(810,13651153631026661179442),(811,14499438098204019736582),(812,14647012050793696149510),(813,14315123789751604543522),(814,14942159955973048975366),(815,15089733908562725388294),(816,15089887040847405711394),(817,3449143),(818,3481959),(819,3514655),(820,3547451),(821,2596457946921700691196017059119164),(825,3481873),(827,3514649),(828,4722911482202540408888),(829,3383583),(833,9150593972441799458873),(834,133605763907758),(835,14499591230488700059682),(836,14647165183078376472610),(837,14794739135668052885538),(838,14499591248083033849922),(839,1288112512864354330),(840,120406859243667),(841,3186983),(843,15200693613226860347424),(845,3350823),(846,3186987),(849,3350827),(852,282280554095039643588122443794),(853,1139544311555596466),(854,3350835),(855,3383607),(857,1396163716999209010),(859,3547447),(860,11548112178695171801122),(862,3383611),(863,3416379),(867,101717040849042),(869,1035908187906162790),(875,3547457),(876,15101075613),(877,2028448957264014187361744988487686),(878,3187015),(879,14647165200672710262850),(880,3252579),(881,9335110971468977619118),(882,15052993570294320398402),(883,3285353),(884,968369587665166474),(886,3318099),(892,123709353738368),(893,851282046076944552),(895,1089991520709935306),(897,14942313105852063088706),(899,1090000317138518221),(901,193520556769345),(903,3514711),(906,136905574064321),(907,2941263),(908,3039579),(909,16617195854582279560451134473835200518),(913,1089951383434608754),(915,139104933011692),(917,3514715),(918,131951194357894),(920,702641815480746012),(921,1116972981198831736),(924,118211795427475),(925,576512433376870426),(926,139104530301141),(928,4722929484504475500576),(929,1053922586415644778),(932,3383659),(933,3416427),(934,3481963),(935,76473560885451966210875483),(936,9335137999114055860430),(941,1441220604597829680),(942,1288077325875019802),(943,3121523),(944,3416435),(945,3039547),(953,1090000867430719627),(955,4722789852024635015190),(956,10551960991959693344785),(957,4722803380417313587217),(958,576509136654090295),(959,68725987041312),(961,1765467131706925062),(962,1062945177692184691),(964,16617195862012337906097615701350211602),(965,968389380283785354),(966,940873120095347681622732800057),(967,13872496542762679066649),(968,355822855616938001),(969,4722789869618968805446),(970,470969905499487010437540806338517494087686),(974,316941063171517573827779969094),(992,684627416971264024),(1009,100949254004975754705297487),(1026,95667175940111),(1028,819735405792378934),(1030,864771402066083904),(1032,927821796849270862),(1034,963869287847886934),(1036,981864992377716826),(1038,1008886590141939807),(1040,157783945527322),(1042,810746350761476242),(1044,1139547610694721710),(1046,1121523315976626377),(1048,11806492703664302719005),(1050,1135006073687965820),(1153,133605361377478),(1154,196819561537571),(1155,113813011112078),(1156,2629919),(1157,1445707159580131350),(1158,4722789856972772868128),(1159,1117024664016846937),(1160,157236269940758),(1161,86447346669357241903620118),(1162,3449209),(1163,3088705),(1164,11843386222602074521656),(1165,1094503917638443206),(1166,13909421545661928243232),(1167,1585337444088872992),(1169,4722803380414159470614),(1170,27717009502),(1171,1630361895557636173),(1172,76473228844061388218015835),(1173,576514084926357536),(1174,576514084926324768),(1175,136905506611381),(1176,1914086473058533414),(1177,129207314825423),(1178,9150666051479267770566),(1179,3547423),(1180,28723642462),(1181,19261292638),(1182,113813010628679),(1183,131951864848445),(1184,792347517355773034457530302496),(1185,118210788794503),(1186,1288081176581636110),(1187,118210789040281),(1188,15034171487),(1189,123154966519841),(1190,11437526296992653131814),(1192,14430052502),(1193,8966176093291911954534),(1194,73753441132045579415355603),(1195,2629947),(1196,4612122903329129250858),(1197,1139547611231568050),(1198,1139543212648317130),(1199,963850593868234838),(1200,3121529),(1201,3514721),(1202,3481935),(1203,2068998919981883390543564107759622),(1204,1008911879848861720),(1205,3514703),(1206,1139514621251879069),(1207,316950433268979299540374323232),(1208,3383643),(1209,38689574254288856049926223),(1210,2842939),(1211,2580767),(1212,1135030260057505857),(1213,1008926176184377434),(1214,1134987379708313724),(1215,1008886590141939808),(1216,2028448957264014187371642338213922),(1217,28186771550),(1218,120410416455834),(1219,1013426477276446784),(1220,14362984543),(1221,36574286084320138514333728),(1222,2629943),(1223,1445686270402805782),(1224,3449175),(1225,2810143),(1226,28413003779752411122581526),(1227,3383639),(1228,2547999),(1229,963870386218524806),(1230,9150548936445525671993),(1231,9150593984536427307062),(1232,2892119),(1233,3416445),(1234,14315123807345938333762),(1235,139104933011640),(1236,120410952876179),(1237,12617996333166656897079),(1238,2580791),(1239,2213857014314992615446),(1240,1139547611231699122),(1241,1094504467595583658),(1242,14429085719),(1243,106114549735447),(1244,3416411),(1245,136352327803005),(1246,1139547611097473208),(1247,1117010363989803073),(1248,139104933011688),(1249,2744607),(1250,2028466290842674116885172300431366),(1251,1121524414682021974),(1252,136354475802753),(1253,1085494517078286505),(1254,20106703344301110340738612848971055138),(1255,7600842223188552368142),(1256,104576695564620694282690589),(1257,21542994014),(1258,1666447868389384242),(1259,14631485535),(1260,120410617798795),(1261,138548934615101),(1262,1089956879381569597),(1263,14228742344),(1264,95667310641286),(1265,15034138719),(1266,126458870415455),(1267,8634085096041432768608),(1268,8929278097140443013215),(1269,1008926173768187931),(1270,2028466291749516060052333485178886),(1271,576512431497592846),(1272,1414199006833557530),(1273,1117010367009792089),(1274,9298167939323382202461),(1276,138554573168812),(1277,131956429463696),(1278,3383667),(1279,1116998273120780461),(1280,986406530055766216),(1281,3039543),(1282,28714386544806094212145178),(1283,2028404385074964498368057458114566),(1284,2028404384168011861222355525255174),(1285,120410281820299),(1286,9150639008432972570679),(1287,1116976274834137143),(1288,864791195691196473),(1289,132505379922124),(1290,13651576987533643243570),(1291,129207784136843),(1292,1058466322848465038),(1293,72846488503903778604712080),(1294,129207784038539),(1295,96718788480624496352821280),(1296,1139543212648317098),(1297,15034073183),(1298,129207650312287),(1299,916185046192895401651203825762),(1300,6490997509518503701202938517454880),(1301,139104597450987),(1302,123155503636504),(1303,123157516902454),(1304,1666395090623021111),(1305,111830102944390724457275474),(1306,1445686270402904086),(1307,316932297315487608762469187606),(1308,16980082805),(1309,16980476085),(1310,1414193508939915290),(1311,1103514963975757970),(1312,172627352502301),(1313,238048294354986),(1314,139104932954325),(1315,172627688046621),(1316,9298086821201158496334),(1317,1058466323049865370),(1318,139104932765884),(1319,9150449786876590481433),(1320,14698102859),(1321,3449191),(1322,1040449725315760270),(1323,864776898751234109),(1324,118211594117267),(1325,8855301946026721869968),(1326,864795044385005724),(1327,968389382498336903),(1328,14228750535),(1329,118211728728214),(1330,1135044011537268948),(1331,864795044317855900),(1332,113643749955257344492765209),(1333,8634112159971199967296),(1334,118211594543307),(1335,138555177189577),(1336,16711614569),(1337,16710967353),(1338,7084382990303103352984),(1339,1121530463741853896),(1340,1914089222441615402),(1341,127008023134415),(1342,16175079636),(1343,16980475965),(1344,12765709900643585114141),(1345,576512435457327154),(1346,1630433372470599754),(1347,96721149902591346377883680),(1348,138551351058529),(1349,133605361377430),(1350,129207314784410),(1351,133605361361050),(1352,16712106153),(1353,316932297167909149824252117014),(1354,4722803383716721393696),(1355,9335169527061702934733),(1356,1135044011537342665),(1357,1558297154291458130),(1358,10551947485560401297437),(1359,15503794342),(1360,1099011915513651410),(1361,157783945461786),(1362,139104597024941),(1363,1053962723422486732),(1364,28411823044005510519111694),(1365,1080987619922919581),(1366,916185041101089603360561643547),(1367,262473513392650549699564290058),(1368,1085497268139204777),(1369,12655042948649678733344),(1370,133605831123122),(1371,28455207006),(1372,4722789856972504432672),(1373,4722929496601049923644),(1374,1288081172622188566),(1375,64987548258139110620332170),(1376,28412671679812289194835982),(1377,15100919936),(1378,1139539913509298381),(1379,1139547611097555113),(1380,11806641357087226429496),(1381,596755107432796934844027502618),(1382,1292563883072307222),(1383,34760085554038264018714646),(1384,1067482315981070457),(1385,12507189738243388162054),(1386,37388452317356061097898671916003745809),(1387,1098995421160906905),(1388,98967724851368),(1389,139104060186785),(1390,8597223165528675958863),(1391,136904701657257),(1392,10551947485558857768985),(1393,576512435457097750),(1394,27918336094),(1395,127008023060630),(1396,9335174029561348923596),(1397,25569525854),(1398,4722929496601989464156),(1399,932356186828890247),(1400,14430126215),(1401,8560329705972183711912),(1402,15101190318),(1403,13892960352),(1404,576512431497625622),(1405,1878060425422848074),(1406,14698102867),(1407,15101075609),(1408,14697521179),(1409,136905574195437),(1410,13208990287230585815110),(1411,133605361377485),(1412,139103992914077),(1413,136904835915950),(1415,576512432705716250),(1416,1950127364235599922),(1417,1121502422503899308),(1418,4722789856972772933664),(1419,120410953392302),(1420,139102516830396),(1421,1099011914909294775),(1422,9335174032306101125288),(1425,70126220951341723301773511),(1426,8560329705974331457736),(1427,1040455772629418119),(1428,136905574195431),(1429,1121530463808463001),(1430,129207314825421),(1431,76171182140359338062610634),(1432,118211594076231),(1433,9335146994218279608473),(1434,1612413468148555846),(1435,1558297154291458122),(1436,76171182131347190535807180),(1437,14430027799),(1438,13651712138403350593618),(1439,9298276039463033012434),(1440,891425031574011810672575840326),(1441,9187523510829667762350),(1442,9298280542513911357651),(1443,4722789864667475034129),(1444,76473450479738995181469900),(1445,1121523866068074670),(1446,120410818854998),(1447,14698561563),(1448,14698496027),(1449,14697521227),(1450,14429634643),(1451,16711614581),(1452,16711065657),(1453,4722888963654916227154),(1454,139104664518837),(1455,1139547061408858324),(1456,9335151509360161915037),(1457,14429085767),(1458,1121523315976511686),(1459,276899940508776635486028089636686652236426768244342790),(1460,901329760961706433388141428779),(1462,1062978719844090062),(1463,110025605586145804856950858),(1464,76171477315286115515269330),(1465,12618090912057366462483),(1467,96718788372538105631539225),(1468,1121528814004502732),(1469,1089990971021230278),(1470,1089998118048161993),(1471,124524082349792960684187736),(1472,1666456664482406450),(1473,1783485382936592428),(1474,1085494518957547718),(1475,1085494518957662409),(1476,14430126103),(1477,64986183027920525952475270),(1478,139103993151661),(1479,136904768495769),(1480,127008022667399),(1481,132506990485680),(1483,1094504467595583690),(1484,1139544311555875029),(1485,11806492736650255728672),(1486,120410617389203),(1487,120410952933523),(1488,11806492736650255663136),(1489,9335137998015014060238),(1490,75262458377061540641382433),(1491,1094498968963268755),(1492,1099011913835552923),(1493,10551960978765553811481),(1494,130306826453197),(1495,7140024730544523557810619659567191)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2386820,get4 s2386820 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2386820 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x128c24e83b70e05 0x1cd421a84870986 0x16f42b7851b0baa 0x25ac3f144ef8a2a) (w 0x158c07546f39272 0x1774317858f1096 0x14dc379884909de 0x1c3c3958a5306fe)) (q (w 0x24e44c188470f02 0x21142a78add124a 0x136c00981cb1076 0x187400940eb9086) (w 0x188c10d884a89df 0x18bc2c786cd0026 0x1e0407584ef0bba 0x1cac42184db124a))) (q (q (w 0x11fc1fd40eb9272 0x21241de897316fe 0x249449c896b01d6 0x2144092884309b6) (w 0x3ac298884081d7 0x2cd430b41258396 0x158c42383a906fe 0x212c10dc54f0ab2)) (q (w 0x72c07588410026 0x49441f898314a6 0x20dc06683208753 0xf8437287c305c6) (w 0xdd4251849d094e 0x10d42278487091a 0x20ec42286210baa 0x210442180131006)))) (q (q (q (w 0x3361bf81cb01d6 0x1774317857107f5 0x14841bf8537019a 0x212c2ac8563108e) (w 0x4c2a783a91092 0x25ac492878110a2 0x260c52989390e1e 0x254a1d4c125107e)) (q (w 0x20e2277c37706fe 0x129c3e182ef02ce 0xea4311850b0a1e 0x24943928125107e) (w 0x2012092c8430026 0x17cc1ba84010846 0x86c290837f019a 0x1564423898314a6))) (q (q (w 0x25ac3878531107e 0x72c07588411272 0x336009884b0ac6 0x75c37784a30dbd) (w 0x21142b784ef0792 0x2a9a0ebc5bd1076 0x2bcc2e684cd07d6 0xdfc5d288470356)) (q (w 0x200c41d836b0a22 0x17d442085bd07ee 0x2e6c41c421b975e 0x129c28487c305de) (w 0x249439286cd0436 0x75c31182bd0c3a 0x13a4298883f019a 0x25ac387885109ca))))) (q (q (q (q (w 0x4c42081251272 0x3360e5884301d6 0x18ea075c0610125 0x89437d41258b56) (w 0x2a4431087270c7a 0x4c0e580cd0be2 0x3364aa85d48027 0x7fa009cac30025)) (q (w 0xe4c2a241cb80a2 0x86e033814c83af 0x7fa1b5c3cb0dfd 0x180431043a9843a) (w 0x9445898ad90793 0x8fc34386a489df 0x18be2fe8a768ae3 0x18ba343c82906e9))) (q (q (w 0x1dc205462f86e2 0x1bce23a83748d4b 0x1ee03d807713c1 0x17142e582810bdd) (w 0x20162fe83748df7 0x1bea490c5a50c75 0x1c0c3b687350a32 0x11d4499494f86da)) (q (w 0x188c1718b4292a7 0x2ba41ba49559616 0xdae1b9836a93ef 0x2d2c2af855913ee) (w 0x254c5814ac38a4a 0x29141ba4add86ea 0x121c00e83869617 0x168c5af4b0d8912)))) (q (q (q (w 0xe2c5bd4b1f86ea 0x1ec4fd4b2186e2 0xe4c53d8b7b089a 0x126437487c280f7) (w 0xf3415d46e9896e 0x121c10d893c8577 0x24cc26884350206 0xc5c543cd87a6)) (q (w 0x12dc37484990f86 0x2cd62ef8632927b 0x2d2e196832915b1 0x2dae2a981b50a71) (w 0x18f25bac0d3029d 0x9fc3544b7f865e 0x1c0c3b785ea9717 0x2e5629f861c8bd7))) (q (q (w 0x17523c9c3770f25 0x103c5094ba58be6 0x2ec622c8494975f 0x1c9a04ec09d0ca5) (w 0x24425d9c5f11606 0x74c3c14bb581a6 0x59420e879e8f07 0x2ede009883d1256)) (q (w 0x210a5dcc28d04ed 0x2e4a5dbc84b176e 0x15640eb4bbb8b3a 0x247648e8612977b) (w 0x75c2a6855d1279 0xe5c205493d8726 0x24dc4cb83cc977f 0x210c288872f0e4a)))))) (q (q (q (q (q (w 0x7fa1e6c013107a 0x148c2c2858d0b42 0x20fc1e689f31652 0xdd408c844912a6) (w 0xf4c207841509a2 0x210427587e51266 0x20f44218bb709b6 0x24b44214bc18026)) (q (w 0x2ef449e884e9787 0x20fc58b8bae927b 0x210c5db84db1082 0x2f164288013107a) (w 0x27bc57c803b0139 0x11fc24183850b96 0x260c3b08a531682 0x124c423851715ca))) (q (q (w 0x128c4d287030e8a 0x11f45e184a513e6 0x2f044248525178a 0x200c41d88451096) (w 0x210c5db84e909ca 0x15f204ec851109a 0x14c404e438583ee 0x2edc42884db1082)) (q (w 0x116c5ce44939086 0x113c509884a973b 0x20f426884cf0796 0xc641374a138026) (w 0x197c01e830b0612 0x1afc06980cb029a 0x24e45728af90cce 0x4644f080110d5a)))) (q (q (q (w 0x128c3728a130206 0x124c41f8b9d1786 0x21043f2809d0b7a 0x136c27584e509d2) (w 0x200c41d884510a2 0x29ea04ecbb71086 0x9be1c984990156 0x16ec18cc1e10a95)) (q (w 0x167431f896d0aba 0x2bc053849a8927 0x284e03389448d5b 0x16142c383d703fd) (w 0x1ba25e0c59d1252 0x20a4205884f07ae 0xe4c5bd849300f6 0x2f04425407b9086))) (q (q (w 0x1ec374c5230927 0x210c42084dd0fca 0x1ee009883d176e 0xac0e482b50c41) (w 0x126423a893503ca 0x15342a2893d16f6 0xad61c98a7b16fa 0x17f45488b0316c1)) (q (w 0x53c0358b66927b 0x126405e868f0982 0xdd449e884f0966 0x107420784150f3e) (w 0x145c42084dd0fca 0x12f45b7468f9092 0x1d5c5a0860f0b8a 0x14dc1d387030e8a))))) (q (q (q (q (w 0x294c425868f06ee 0x199c395874b0ec2 0x145c49c8ae51306 0x212429282b5108e) (w 0x211441f8bc300f6 0x189c009883d1076 0x213426b84d9013a 0x1ee4218bb71082)) (q (w 0x265c2ee87750c25 0x153c0f28b0d0e9e 0x26942a685450dba 0x2c7c5af83a10afe) (w 0x135c26c883b108a 0x213c297884d0876 0x15fc3c2849e856b 0x211415a8371126a))) (q (q (w 0x210c5db84d91076 0x2104426807b0876 0x213c04e80130ade 0x24a40e5858a856b) (w 0x72c2d186868397 0x1a1a0e5c8430816 0x253c1d081cb07d6 0x189c41d88450c1a)) (q (w 0x2edc26b84d9013a 0x4c41e856f1086 0x1b7458641cb8a5e 0xad4205449f934a) (w 0x72c009883d1426 0x1cbc49b872513fa 0x2134420807b0876 0x2a1a0e5c8430a22)))) (q (q (q (w 0x72a15ac30d065e 0x213403d843b0f26 0x1c3c3b341cb9082 0x1a3e2ee85c88d0f) (w 0x16ec36b82390569 0x25b42e2855d0ed2 0x28ac28a863f0bba 0x1f940e58bc10b3a)) (q (w 0x10ec4218bb709ba 0x20f4420884d00f6 0x20f4374809d0026 0x210c5db809d0026) (w 0x2acc24341cb9082 0xad62ac854506ee 0x2d8236ec373152d 0x15342a281c10b6a))) (q (q (w 0x184c2ee89b71422 0x127c1bb83a50c32 0x265c48a8489090e 0x211428887250e52) (w 0xad4427852f1076 0x136404e80131096 0x2edc26e87e509ae 0x213403d843b1086)) (q (w 0xad60e585251082 0x1b945b383c30cbd 0x172c00e837d0132 0x1d2c3b08489090e) (w 0x24e4572870f0e56 0x212415a88470a2e 0x200c41d88450396 0x210c5db84d709b2))))))) (q (q (q (q (q (q (w 0x2104426807b0876 0x15841788622803b 0x24a458e874e8397 0xad42928954856b) (w 0xad64218bb70396 0x27400984931079 0x1bea1becbb71086 0x212428b8ae50ec2)) (q (w 0xad4423852306fa 0x129c38187c30ede 0x7425289f30946 0x135c03d847d0876) (w 0x20ec422884109b2 0x2743138bb71086 0x942df401d909a 0x1344205804f13c2))) (q (q (w 0xe4c49983d308ae 0x102a03dc013107a 0xf2c4c289e1009e 0x9bc24c83750056) (w 0x75c2a683af162e 0x741c9807b0a4a 0x27ca03dc013107a 0xf4c1e686ff1052)) (q (w 0x74009883d1086 0xad603d883f013a 0x86a1bec38d16c9 0x2b0c4f9421b8206) (w 0x210c03d82b51786 0x4c41e801d013a 0x20f41e986e280f7 0x148c04e801d0026)))) (q (q (q (w 0x27643c542b580f6 0xeac2fd8638879b 0x132c2e2840b0bba 0xf3658b83cd086a) (w 0x1dbc37d848115f1 0x20fc25284a30e06 0x210c41d8845079a 0x249c5e1846f0c4e)) (q (w 0x1d2c513821b0206 0x2b943b0809d0a2e 0x212449c8667176e 0x213403d8847056a) (w 0x76009883d003a 0x1ee2f88a910e9d 0x1f0c5998baf1095 0x1ec42789f3096e))) (q (q (w 0x7404e8013107a 0x2edc42084dd0fca 0x7203dcbc31086 0xcd203dc07b0a62) (w 0x25b417482ef044a 0x2a4431087c30c7a 0x27cc25385f10e4e 0x7403d8bc3107e)) (q (w 0x212a00ec843013a 0x20f40b2879f083a 0x76421801d0026 0x262a03dc43b0911) (w 0x16f454c409d8bbe 0x54c062814e8437 0x20f437c811e856b 0x2012009c01d0026))))) (q (q (q (q (w 0x2d2c31f863d0b52 0x2d2a00ec5630aca 0x18ea1e6c63f1562 0x9445a58ad90bfe) (w 0x188a249c5bb1562 0x7424985ab1626 0x213c249c6511072 0x1924428884b0c9a)) (q (w 0x26e43ca449f9086 0x1e4433e838306f6 0x1f9427181070ef2 0x200c422815302fa) (w 0xdee009864b1072 0x21042ac88470a26 0x213c53e8467107a 0x2134215879f0c8e))) (q (q (w 0x127c212841f01de 0x14c600988511096 0x168442385251685 0x13bc28985bb06f6) (w 0x188c1768b1305ba 0x119c32588391096 0x21340098647109e 0x1094077879f0a62)) (q (w 0x212c53e841f0856 0x127c41e884110a2 0xd6431140ef8026 0xdee0618aa886b3) (w 0x18ea277c5f90c79 0x16d431c45318bf2 0x17f430e8a7d0bfa 0x1574291461994fa)))) (q (q (q (w 0x18fc09483cd1696 0x2b2c1de884915a2 0x20e40be87e5020e 0x54c30c884f0c9e) (w 0x107c21286850a26 0x20f442080ef1096 0xc22077c013093e 0xbb45a543cd8cd2)) (q (w 0x17f400e863d0c4a 0x2144207841506ea 0x20e4427801d9096 0x4c328864d0c92) (w 0x2bd4077449f81de 0x273a077c49f1086 0x127e41e80c506fe 0x127c423855906b1))) (q (q (w 0x1f0c0368b17107e 0x1e7c28981530306 0x212c41c8a7d0856 0x2144324864b1086) (w 0xd6641e80ef0026 0x210c009884b0926 0x124c30c884a8927 0x25941b4435986b2)) (q (w 0xad421a8681099a 0x1b40c187c315aa 0x193c41c80ef0a26 0x212c215879f107a) (w 0xd64427864d1086 0x212c53e8b4d0026 0xd64427864d1086 0x20e2077c0ef0026)))))) (q (q (q (q (q (w 0x2bdc3288649003a 0x213c3268af6803b 0x4e00980ef003a 0x24d200ec3ef00c5) (w 0x2ac0ca40ef8a3e 0x13ac43542b58056 0xb4c43443598fce 0xfbe28f858c86d3)) (q (w 0x197a249c3950931 0xd3a24fc10b021e 0xd3a18fc2cf063e 0x2022342c30f059a) (w 0x152a371c00d0016 0x1c37146e9845e 0x1bee03f840a8dc7 0x1c2a3a7c3f10b15))) (q (q (w 0x16f410a47579342 0x134405784cc842b 0x1e16198863c8edf 0xf7a3c5c1bf0a8d) (w 0x194449c479387d6 0x87c110863e8f2b 0x2e5c28f8b2e8f3f 0x4d411180628fcb)) (q (w 0x13fc0a648038266 0x115c52c4805820e 0xdd422484cc9053 0x210e0d9854c9083) (w 0x278c06e80df1039 0x211e24889e2908b 0x115c414c829099d 0x125405384d49093)))) (q (q (q (w 0x211c1ca8949103a 0x288c4ec89e31446 0x20a440e484b9292 0xe544a4884b07aa) (w 0x20a651189e3108e 0x8da423c6890ddd 0xcd40d5821f039a 0x124415a84989097)) (q (w 0x6ac122856a90a3 0x207402784d09253 0x24f624c840b004a 0xdd4511840f11a5) (w 0x25244f188290892 0xe2c49e494f89f2 0x20a422b8a23129e 0x235a49ec94913c6))) (q (q (w 0xaac15e82cb0c46 0x9a42e587690d6e 0x250c51688d5086a 0x28bc05e8457103a) (w 0x27a41d78499108a 0xe2c4288a9f13ca 0xf5422483cb06ea 0x20a422a84f91446)) (q (w 0x24f451289e31292 0x20a61f5842e903b 0x211632182c5146d 0xb14549493d8626) (w 0x253e4c783529293 0x9da4aac0a90331 0x176c2ea896d8522 0x26de2c98630930b))))) (q (q (q (q (w 0xc4c162898f069d 0x11542ed498f8c86 0x175414885da939f 0x9dc2ed49e188aa) (w 0x25224f0c45513c2 0x7940e449498c86 0x1f3a4f1c5450a9a 0x5a44c749e582e2)) (q (w 0xc4c0b58350931f 0x16341d4858493d3 0x27ce1c9854c8753 0x278a508c38f06e9) (w 0x145c2e24a138726 0x1d8e3b185c89447 0x162a512c2690b91 0x1722516c3b50b1e))) (q (q (w 0x9a41544a2f8ec2 0xb2c31188ea946f 0xe4c24c4a59857a 0xd942938a08950f) (w 0x2a5e1d684989527 0x2a44149835b05e5 0xc54422435b8c42 0x9c014854c9563)) (q (w 0x25864b086309567 0x133a561ca8f06e9 0x15642a34acb9632 0x2b5628b88c295a3) (w 0x188257ac5170b8d 0x175c2ea80b10d8e 0x1632586c5f115ef 0x1e8a1f6c58707da)))) (q (q (q (w 0x1fea589c87502ca 0x16842c34b17820a 0x2cbe0698aa8963b 0x290e18a8a430c89) (w 0x2d0e00580070e45 0x20324b0c9610c29 0x2d2e003800b001a 0x16c62dd83f10b61)) (q (w 0x15325a6c5950735 0xdfc4384b618a3e 0x147c2a34b6590f2 0x2dbe1bb854c96cf) (w 0x2ede0fd85a50b0d 0x2002302c63f0c09 0x1f3a5e0c4db09ba 0x16ea5e1c8c9096e))) (q (q (w 0xef41fd4bc58b3a 0x1fc427588ca978f 0x29244524bc19782 0x2f2628b88609493) (w 0x19604983f300c9 0xefe1df83b713d9 0xdd24facbc113e9 0x2c725e0c421084e)) (q (w 0x4642684bcb83f6 0x2f3e1b9842e979b 0x2d762ce8b5d1455 0xffa5e8c5590b75) (w 0x13f41de893912d6 0x133c02b811a97a7 0x17fc30e4bd5899a 0x17fc149863c97af)))))))) (q (q (q (q (q (q (q (w 0x2f6e2ce863a97b3 0x2f762ff8bd90c41 0x131a5efc5ff0c71 0x10a41ba4be1877a) (w 0x1c5e38b853697c7 0x118c5bd80050739 0x147c58d8af697cb 0x15862b085469637)) (q (w 0x9c62eb827115ed 0xcea5f3c55f06e9 0x21d219cc339035e 0x2ae219dca8912f2) (w 0x5c60b88651058a 0x24c628b8931156d 0x188a4bcc3af0ad9 0x12b43e842dd85ba))) (q (q (w 0x129c46b44ad894a 0x1f32256c4ad0fba 0x9ea544c8ad096e 0x9ee14885d10162) (w 0x2fa61b883730861 0x2a262568a891171 0x70a3afc75f0c61 0x18a5f5c491075a)) (q (w 0xadc4b64bed87ea 0x112c24a85d50152 0x5545d5496d956a 0x1a8e35186f09757) (w 0x402378c3eb0e9d 0x180c1ba474f816a 0x20de19f88368c07 0x7228ec2210a39)))) (q (q (q (w 0xcf441b401d809a 0x252e4a58b1297df 0x2cda589c64b1741 0x344124b3789fe) (w 0x2cd63238b34904b 0x1ea4d5c5031355 0x13f43f1407b89f6 0x2a0627f8a808fc7)) (q (w 0x27423bcc5050ef1 0x13fc4a249d189fa 0x2dce2818b72928b 0xc7a570c15515c1) (w 0x140c5ba431f8c8e 0x1e5627c879496eb 0x2dda549c1931525 0x14b42f54b778ca2))) (q (q (w 0x5a60b4893c8bd7 0x273249ec64b12dd 0x193448e496f8a52 0x1e76282879c923b) (w 0x38e071800501c9 0x1d02072c4fd12e5 0x192c52147418c96 0x27360bf80e292e7)) (q (w 0x19c632c867100e5 0x182e55a860b0bad 0x290e00180050235 0x2c8a191c3231279) (w 0x14e2591c91b0a3e 0xf4c2684ba18a2e 0x16410e820297e3 0x1641cf4bf38b02))))) (q (q (q (q (w 0x151c2ca856c97eb 0x161402c81fe97ef 0xfb42d94bf98b0e 0x343994bfb8b0e) (w 0x15325fec0070016 0xef42644b4d969a 0x22dc2ef88ba97ff 0x300e1de857c9803)) (q (w 0x382602c4750929 0x10ec2e24c07814e 0x16ac30281249813 0x2c006819a8c0b) (w 0x340ca4c0b800e 0x182623a8608981b 0x2efa607c5df10d1 0x11545784bbf8102))) (q (q (w 0x304e1d786229823 0x161a343c6870b91 0x2cd260acbfb0442 0xaaa575c64715d6) (w 0x1d7c2e34c1784d2 0x1d7e325831504d2 0x1f02321c643129d 0x253e003800b001a)) (q (w 0xc2a552caa50c79 0x133408184350ec6 0x1c3a1476389a2 0x251260cc00d0016) (w 0x65a49dc06d1276 0x204260dc00d000e 0x3076006800b000e 0x18de30f86370b75)))) (q (q (q (w 0x18fa60fc5650c45 0x308e1ba8c218b52 0x188c2b186210bfa 0x309e08287f0984b) (w 0x2bca614c14d128a 0xcfc56c4af38ab2 0x3094194832d15b3 0x226c1de88bc8653)) (q (w 0x309e0898c269857 0xca412b85650c6d 0x16ac56c4257984a 0xca612b82ed05ce) (w 0x95c17682e715b1 0x16ec30d812485cf 0xb9c196825104ae 0x30c3e641258652))) (q (q (w 0x1934495425181a6 0x34003897e84af 0x12403142e78016 0x24b2176c13b026a) (w 0x31442c43298c9a 0x1eb231bc2510f8a 0x1b2a56cc15d02c2 0x3096005800d000e)) (q (w 0x133a5a1c00d1685 0x14145604c2d88aa 0x30be06982ac9583 0xd3a618c1051755) (w 0x7e2619c2c502be 0x30d618283070082 0x68a1fac3f50b65 0x30de29681d5050a)))))) (q (q (q (q (q (w 0xc17482db01c1 0x17fc4e44c398012 0x10ec5124c3b8676 0x30f631e88ba944b) (w 0x30fe4c481050e75 0x2261d88089006d 0xffc1bf83bd11c9 0x193c47c43b18802)) (q (w 0x3106004827691cb 0x100255cc2c71571 0x18dc5674c4386fe 0x13943814acf90b2) (w 0x13a427286e4988b 0x31261ec858c988f 0x3112288c4b30a21 0x74c0dd4c4589d2))) (q (q (w 0x2c9e0e28b269897 0x6ea626c99d069d 0x28dc00d8c35033a 0x1af43578c1704d2) (w 0x313e00d81ba833b 0xb0616482c10cc1 0x15e248cc5dd1231 0xf4c3b74c518e9a)) (q (w 0x3156087865298a7 0x47a30fc5590c3d 0x315e4c489d7089e 0x2c5262cc6211339) (w 0x59c27c83150c96 0x316615e8c5898b7 0x53a62ec87118b6 0x127c06782ad002e)))) (q (q (q (w 0x19ec35786bd0612 0x24f425986cd188e 0x22e44ce898b069e 0x216440988af110e) (w 0x59c27c83150c96 0x6fc2b0498b90e2 0x282262fc51f0ac3 0x53c108810f00e2)) (q (w 0x99c15186310612 0x1d0433387810cd2 0x1e54492864512e6 0x204c4578887112e) (w 0x59c27c83150c96 0x2ebc45a4c61857e 0x7440f98c5b18c2 0x262c2fa85f3102a))) (q (q (w 0x21c442c8c5d0bba 0x316e45981fb03e6 0x25ca5c1c6891705 0x13e462d88b704d2) (w 0x316e0f9887110b2 0x22aa4e9c9d31865 0x3176081811309a2 0x315c32286690612)) (q (w 0x192c2eb85d90b06 0x22cc0f98871062a 0x4140bc87ee98c7 0x30cc18487cd0a26) (w 0x249432286cd0cd2 0x21c418a864b10b2 0x254c08f4c6583e6 0x3194633c98913ae))))) (q (q (q (q (w 0x22cc62d88ad18c6 0x2b26564851298c7 0x3196438864b133a 0x3194634c2e90c41) (w 0x1b345488c6498d7 0x22dc13483050d7a 0x319642c8871062a 0x1f346328c6b1029)) (q (w 0xc1435e86cd1866 0xc5432588b704d2 0x25ca632c85910e2 0x22dc1348c6518ce) (w 0x216462d88ad18c6 0x22cc0fd81f310e2 0x192c4ce8b1498b7 0x21c40b384f9062a))) (q (q (w 0x2f4410e85b098c7 0x14bc45a89c70b63 0x318c59488b498cb 0x319e21587a898c7) (w 0x2494366834f02c6 0xf361e6864498d7 0xc543258c6b1169 0xaf430f899c98db)) (q (w 0x22b462b8c6d116a 0x15bc290887118c6 0x318e62d85d70bb2 0x22d41618baf18c1) (w 0x192c49286cd069e 0x31860b384f9062a 0x21c442c898b0be6 0x22d24c5c5dd03e6)))) (q (q (q (w 0x31c64c48c6f8832 0x22b4438899d18da 0x22d2636cc631316 0x31d62f98c7394fa) (w 0x318c4c588ad18da 0x13e40b38b149317 0xd3c0a1864498c7 0xc54325899d182e)) (q (w 0x50e42c88b710e2 0x15f42e58b5313ad 0x1b0c3a6851712e6 0xc5418286c105f2) (w 0x8ac2a346c383e6 0x1b0c45889c718ca 0x1b340a1856f0c4e 0x1b0435e86690cc6))) (q (q (w 0x22dc2928269060a 0x7cc62d856f1316 0x50e438831510b2 0x2b22115c1530a25) (w 0x2624360c9250d9a 0xc5463188ad0832 0x2674361c8b50c96 0x315c635498b90e2)) (q (w 0xc5463188ad0bb2 0x17cc53e4b538c96 0x192c63188ad16a6 0xfac2c54b53862a) (w 0x158c40a83750b42 0x188c2fa85f30aca 0x2d4e5a982bd0c42 0x22d262dc3a30a6d))))))) (q (q (q (q (q (q (w 0x21c44c588b316a6 0x2d4e35b8a369317 0x197434c86a10339 0xc1c00d80c90082) (w 0x1af41548c17060a 0x162a0cec2690d5e 0x188a632c59f079e 0x2d4c3c34c6b8ab2)) (q (w 0x2584318875f0a66 0x189c45c899d1802 0x22dc43883150c96 0x51c183475f90b2) (w 0x1af44928147982e 0x9a418a864b0d5e 0x2c0c2b44961916e 0x177430e8a9114de))) (q (q (w 0x189c4b087810c62 0x2d4e2c783150c96 0x24944c483d313ad 0x18842ee86310f02) (w 0x163c3af8b53057a 0x22c429185870b1a 0x21c418a864b10b2 0x1cec09e87768ebf)) (q (w 0x58c3d4841b1312 0x67445686cd069e 0x192c409888718c6 0x22dc1348871062a) (w 0x1a7c61a419d90b2 0x19a43a082070d12 0x22b4322897302ce 0x192c40988af103a)))) (q (q (q (w 0x271c311469f862a 0x6744e3c2bd133a 0x262c459875f0a5e 0x1d7e20d87a8833b) (w 0x14844c48ab5023d 0x318c45686c10ade 0x24b2360c3150c96 0x311c2dd854f18b6)) (q (w 0x19842c78573116a 0x7d431886330472 0x31843c086650e82 0x22b44928ab702ce) (w 0x204c4578887103a 0x15ce45883150c96 0x15ca4c5c11f1311 0x175c55a85dd18e6))) (q (q (w 0x148436082c3057e 0x15ce2b7887110b2 0x1d7a360c5dd1651 0x1b0a3afc34f02c6) (w 0x21c42b9852f138e 0x2b244564573833a 0x192c4b08c630d9a 0x1c0422146c3862a)) (q (w 0x171c2e5868b0bca 0x1d840fa810b0226 0x192c57289730e76 0x31c440e4961862a) (w 0x1b0c16182bf12c2 0x204c45788b10a2e 0x216445b826910e2 0x1b3409e834e8d87))))) (q (q (q (q (w 0x4f6492873b0eee 0x9a435786bd028d 0x51c366875e828f 0x318c456813d1312) (w 0x9a443883150c96 0x27ba0a3c859116e 0x2a4c06782af002e 0x1adc0fb81f50216)) (q (w 0x25cc39d896102ce 0x22bc40e88ad0c8a 0x9a418a864b1026 0x14bc4e381468ebf) (w 0x50c0ce85730d86 0x67628988ac8287 0x2a0a2b9c15302ce 0x117a361c8ab13ae))) (q (q (w 0x29f24b0c5db156a 0x13ac28749c78a6a 0x50e19f814293af 0x18dc1628a351865) (w 0x292a541c8590f9a 0x8ec5044ac9822e 0xd4406482c3057e 0x199c366814b069e)) (q (w 0x1b1435e806b00d2 0xc54325830708e6 0x1b5c40e864496a7 0x54c325823906a2) (w 0x30040bc8a829803 0x1af418381050fde 0x97c11c83510d9a 0x21c418a864b0286)))) (q (q (q (w 0x33c3294c0182a6 0x33c03589ee986b 0x8ec15f865b0ca6 0x192c3a08c63047a) (w 0x42c0878c5b862a 0x207445687a916a6 0x22bc443817902ea 0x50c12f88591026)) (q (w 0x7cc11b4b5382a6 0x19c636c1b318c3 0x53c153830518e3 0x1b3433d86af0d7a) (w 0xb146198ab1054f 0x192c42c87cd0c6e 0x13e44eb4ab1862a 0x22b463a862093af))) (q (q (w 0xd3c15e899d13ae 0x1b1435e89630d9a 0x2d4c3f78105060e 0x97c0a98c011562) (w 0x21c418a864b0286 0x316c353823e93af 0xafc085810f0d12 0x318c39d82070586)) (q (w 0x22bc443874112e6 0xc5432588591026 0x50c12f84f910e2 0x21c42b989d7033a) (w 0x8fe3af869e833b 0x18941d98181006d 0xa4411f80fd01f6 0x1405480a5035a)))))) (q (q (q (q (q (w 0xaf44ce82c3057e 0x51c13e82791506 0x97c42c819d116e 0x21c418a864b0286) (w 0x1b144b1850e8287 0xc7408284eb060e 0x18a20a3c64909f2 0x192427c811309b6)) (q (w 0x50e19f8142833b 0x8fe19883331029 0x18fa344c55d1789 0x269c4ce469f8b56) (w 0x1de444b46a7857a 0x13be27788148ebf 0x18f436b85f11899 0x22b4328881d0c8a))) (q (q (w 0x1e3c45c49d790e2 0x19e23c7c5dd0be2 0x17742f888b91512 0xbf43bb4a83903a) (w 0x24245bb4a8995f2 0xb1440e88ad1862 0x19c6304ab18626 0x2dde0bc851296a7)) (q (w 0xed42bf85771165 0x2c52600c58f0a2a 0xc3440e88ad0ca2 0x3136353887116ee) (w 0x18524ebcb7713ad 0x249432d877503ba 0xc4408786531572 0x2a2406780c9061e)))) (q (q (q (w 0x105c44b4c5b8c9e 0x1a403783e10f52 0x196c0d186530e06 0x12bc30a814d03ba) (w 0x19e43ba89370966 0x221c55c89250c8a 0x316c3278813115e 0x22b454480c9019e)) (q (w 0x204c4578887103a 0x2ddc18783110c9e 0x17dc45c899d13ae 0x216431e85dd0be2) (w 0x50c45d8c4d10e2 0x105e11f84ee87c3 0x105c277c2491169 0x18e233cc8bb0f3e))) (q (q (w 0x1e3c3cfc5d71802 0x1d2448a814b18ba 0x207436686d10cf6 0x2a0c31e478f915a) (w 0x19443c78c33061a 0x1f341628637115a 0x4ac289478f90b2 0x275e48888ab09a2)) (q (w 0x1e7c2fb898b1249 0x1b3433d874913ae 0x21643e686371866 0x2a423a4c30d0f1e) (w 0x193c45c879f8be2 0x274a3a4c23f0e92 0x1f3416286371512 0x22e4327898b10b2))))) (q (q (q (q (w 0x1d2431e85f10bee 0xf840a188bb0f1e 0x1a9c58a43e190e2 0x21c44568651103a) (w 0x22ec3f788710626 0x315c49246a78286 0xc4c4ce834f0d9a 0xf842ec88710fde)) (q (w 0xa4c31088b90c9e 0x18f431c8225066a 0x1a9c0a188bb10e2 0x1d7c3d4474987c2) (w 0x144c33d8181023e 0x2674327834f0d9a 0x1d242f885f71172 0xc4c0a188bb0d4e))) (q (q (w 0xf843f7810510e2 0x1d260c385128d4f 0x195c33780730106 0x5c1848267007a) (w 0x52428281690c86 0x1b3433d86bd1756 0xc4c40988870696 0x1f3455882c5020a)) (q (w 0xc22039c8710fde 0x5244c7806718da 0xc4c33d86bd1756 0x2ca42904169820a) (w 0x22d42f889b11456 0x1b34619864f1172 0xc4c039823902d2 0x18dc43887ef0f9a)))) (q (q (q (w 0x22ec42c83e10d4e 0x11b42f740738286 0x17be349865a82d3 0x324067803d0ca5) (w 0x44c4888945161e 0x88427788148c87 0x22e461e85ff0c7e 0x207445686511572)) (q (w 0xc3411c88591176 0x2072277cb7710e2 0x2ddc456466f96ee 0x13bc48686a78ca2) (w 0x13be33788710472 0x9a44388c590279 0x22e23afc859116e 0x8fc3af864f1522))) (q (q (w 0x28523afc8710c7a 0x2b9439d87610206 0x1d7c2ee86a70d86 0x216445b826910e2) (w 0x1b0e0a188bb0cde 0xaa23afc2f1183d 0x7cc16182370366 0x2514587865b00ce)) (q (w 0x24e433381130c86 0x28da321c6450d6e 0x8dc54981b30586 0x33c0f98067007a) (w 0x2be4587814d0192 0x190c45584cf0206 0x1adc2e385c9086a 0x24e432287610cce))))))))) (q (q (q (q (q (q (q (q (w 0x204c457888715ca 0x177435388b704d2 0xc34188830f0c7a 0x216433784ef0d86) (w 0x1cc43881431176 0x30fc637881c89df 0x41418386bf15ca 0xc4c42c88b704d2)) (q (w 0x1de4633464390e2 0x22d420c88970d4f 0x199c3218651115a 0xc4c08283070d8a) (w 0x9a443884ef0fde 0x13be42c8073116e 0x1e3e14682910c79 0x22d41228249102a))) (q (q (w 0x267409e48139176 0x4f612f887110b2 0x17c431e8a91047d 0x22ec33786c3027a) (w 0xc0a09ec14309de 0x1af40a6894d18e2 0x2814366867b0d5e 0x216445c899d069e)) (q (w 0x299a11fc10510e2 0x17c4393863d044a 0x4f43f78643047e 0x13bc409825f1176) (w 0x2ecc361413d8286 0x22e445a81431176 0x8fe438813d0c9e 0xc1c36286670d4d)))) (q (q (q (w 0x225c11f87ef020a 0x194445688b50832 0x13bc12f8871027a 0x19040ba8bec827b) (w 0x6bc14881350272 0x9e400480ad014a 0x89c5f6423f84fa 0x4d409c817504f3)) (q (w 0x261400480ad014a 0x18f431f85cf04f6 0xc3418987ef047e 0x50c45d84ef027a) (w 0x1cc45b413d90e2 0x1ce42c825f04d2 0x18dc11c8a350695 0x8fe42c87cd058a))) (q (q (w 0x211416282a71865 0x9f63e688590c6e 0x1c9c2d58a91082d 0x3b2153c8b90be2) (w 0x2140358a930512 0x17242e587a9047a 0x22dc289843502f6 0x43c4558207099e)) (q (w 0xd2c15381030216 0x1b340a58911060a 0x19dc33386bf0ec2 0x22d435a86b10d5e) (w 0x193c1558aa9115a 0x22ec11f827d0ca2 0x216431b8845058a 0x208461840858f9a))))) (q (q (q (q (w 0x211404287ef020a 0x21642c87cd0c6e 0x133c076c5dd13a9 0x44c3b088ab0c7a) (w 0x305c56786b10206 0x8e433c8949116e 0x1f3416286371176 0xc4c3f7830d10b2)) (q (w 0x9e211fc871010a 0x4d409c8a8302f6 0x2405680a50c9e 0x17c413d89851172) (w 0xf8431e863f0b9e 0x21643e682c51176 0x21418987ef061a 0x50c039813d10e2))) (q (q (w 0x9e65a78ace814b 0x7cc45881c5046d 0xc2c4af851700ce 0x40c08b88b30292) (w 0x133c26683d507a6 0x9e448888ab1312 0x17742e385c9086a 0x1d8448888ab0c7a)) (q (w 0x1ad435886670d7e 0x8fc05288b7182e 0x21418683130fde 0x4f43e68637058a) (w 0x21c40a188bb10b2 0x1ce438857300e6 0xcd2042c5dd1455 0x17c431e40a596ba)))) (q (q (q (w 0x1b3435e8a3c827b 0x1ce19f80728287 0x14e429e83a50aad 0x8fe0858c548293) (w 0x32461a42798cb6 0x1ce039883e84f7 0x172a13ec5fd175d 0x2c320b4c5c702d2)) (q (w 0x178c2e342898a3e 0xa9e39a81a30a32 0x18f21a5c0b104ed 0xd0403943a58bee) (w 0x147c5a643e1907e 0x1a3438984b8882f 0x85c110858a8973 0x13be2118be28443))) (q (q (w 0x2c2a2abc5170b95 0xf942cd45cf8c2e 0x178e3a3814887cb 0x144a321c275174d) (w 0xb643a7466f8302 0x19de16387e685b3 0x19e648084db1191 0x26aa346c06d16e9)) (q (w 0xd8c24646a7886a 0x8f41a946c386be 0x1d723d4c2c30e27 0x196a3e6c0d3159a) (w 0x174c57b47ef857e 0x159c31145d18ba2 0x87c5e8456786ea 0xecc01b45d3844a)))))) (q (q (q (q (q (w 0x205621d8a809027 0x1f12410c4db1575 0x1f1a1b4ca0f06d2 0x306a41fca0f149e) (w 0x17fc63448458016 0x1cac24084c490b3 0x94c12c88248903 0x24e42408af89173)) (q (w 0x11e405d4481952a 0x136c3d540a38146 0x41c46240bb8f76 0x194c3a949498ff6) (w 0x22b4328887092bf 0x12060898480915b 0x22ae45580d310b5 0x24aa4c5c2e91815))) (q (q (w 0xa44412498f89b2 0x35633a80d48523 0x2b0233ac0b501f5 0x1cea4cec35f06c2) (w 0x5cc3cc49d384d2 0x17d4310416f82de 0xdfc29e49d585d2 0x275e01e865c8a7b)) (q (w 0x229a33bc6770ffd 0x2ff2502c857058e 0x20d2507c6e3058e 0x1cb241ac2e905e2) (w 0x28560058007001a 0x28d6134843b0b95 0x209c46e88911301 0xcdc11181329303)))) (q (q (q (w 0x1e1e3c38632949f 0x159a533ca850b75 0x1ae416b45678c5e 0x2a061788b4a8d73) (w 0x1b6a541c43509a5 0x56c3f44a858872 0x2ac626e87e89513 0x2aee08883c30991)) (q (w 0x181210bc2171089 0x344b04acd865a 0x5943cc4acf904a 0x20944b04b0d82b6) (w 0x2e9e0828778962b 0x1f1a5d5c1570fe5 0x2d2a5d9c16702c2 0x302c58a4be38662))) (q (q (w 0x1c40c4b15801a 0x1ef2006c00d0016 0x22ea5f6c16102b6 0x1e5a600c7df094e) (w 0xea260dc16502c2 0x20944d84c3187a6 0x2b360d78acc904b 0x244261ac59d17f1)) (q (w 0x30fe03d8c3d9326 0x232a626c9451195 0x17c09c4c558226 0x1a961eb86a480bf) (w 0x303262bc97903ad 0x2482606c00b000e 0x30143034921865a 0x2af448887f08c0f))))) (q (q (q (q (w 0x31660cb858c980b 0xfd2010c0210111 0xa6c0514089844e 0x89e0c68c368147) (w 0x2f1a14dc5011885 0x13fc55d43f589fa 0x2aee0928acc8a03 0x181227bc4f70a21)) (q (w 0x140c5974511835e 0x2b362958b828c0b 0x18a2597c1750a25 0x13ec1d844f989f2) (w 0x13ee3288c628763 0x281a0a3c15b028d 0x192441046298322 0x20862828b468c93))) (q (q (w 0x2f8227bc64d09ed 0x17dc2d74a0789fa 0x2ae63278ab8968f 0x1a7a279c4f30c91) (w 0x13f449d46498666 0x24ee1b88bce89fb 0xa6a10ec21d1089 0x5543fd4b8392ca)) (q (w 0x2f3e3618886978f 0x23025f0c22517f5 0x1eb261bc7f70212 0x22ea586cb0d1756) (w 0x1f625d5c8d9094a 0x5543f94bc7978e 0x316e1bb8b3a9887 0x75c4f981e518ad)))) (q (q (q (w 0x315e22a84cc83af 0xdd2520c31d1481 0x12944694ae795ce 0x232262ec8f9116a) (w 0x65c5fd4c6389ba 0x37606e89a898cf 0x31224d4c3410025 0x112c2ec4c4983fa)) (q (w 0x2ac6558887298d3 0x21ba544c1671511 0x59c43c4c6f82ce 0x21cc5ff886e98e3) (w 0x59c4064bff90f6 0x68c00a89d698e7 0xa3e147813893af 0x172a427c341109d))) (q (q (w 0x155a63ac1910326 0xb4438945578876 0x288410c85108e27 0x28843054c77986a) (w 0x66c0cb81a90332 0x31ee2d0892898f3 0x28a649286cd1451 0x30d651082191869)) (q (w 0x1fa263ecb6510dd 0x1aa2275c88309d6 0xb442b846a9840e 0xbb60c582ec98ff) (w 0x176a640c2930669 0x1e8a056c0ad015e 0x5b60b787e902da 0x18f20b7c43f1509))))))) (q (q (q (q (q (q (w 0x2262542caa5066a 0x1f2a641c4ff0a0a 0x14144514c8582be 0x14162828810990f) (w 0x2312408c3d90999 0x17dc63444ff89fe 0x3226225849498d3 0x9d613a84590bb5)) (q (w 0x47a281c5031169 0x29b42664c8b8c5e 0x3236224811e94db 0x2c08c833300bd) (w 0x96c28681870172 0x133202fc00905ba 0x11240e142dd87a2 0x324623b80f8991f))) (q (q (w 0x9bc428819b13e5 0xb74553426f8726 0x20464088aa685bb 0x16fc1cc802b0a99) (w 0x204405385049927 0x11245788495099e 0x262440e841f14fa 0x32345368505990e)) (q (w 0x140a4c4c505103a 0x141440e89890832 0x207420c84fe8a07 0x47a27fc5031906) (w 0x140e20c840d168e 0x14161b9844f154d 0x20760cd81a718cd 0x175a481ca111205)))) (q (q (q (w 0x26263108a9114ea 0x14d4508c44b0385 0x1804179862294db 0x29d65948adf0ab2) (w 0x319e2f8835b0279 0x1952641c3ab0921 0x113c4994c8795fa 0x325e1f88584992b)) (q (w 0x232a41fc83f10a5 0x326647a88a9140e 0xa464dc0250931 0x327e0368798993b) (w 0x32860b181590f31 0x1eea54dc4ff1535 0xfa454d4ca380da 0x2b643e84ca59222))) (q (q (w 0x31bc44d4ad99836 0x31be0b3887a9837 0x59c4394ca791a2 0x21bc0b987a69953) (w 0x5643f847a79136 0x1fa40aa87c69957 0x32b60af87bc82ab 0x242a4f2c9e510e5)) (q (w 0x242e27f8c330186 0x281a3a0c4ff0e81 0x13fc4d44caf87d2 0x13ec4d1878c9353) (w 0x1e3627f8ae5152a 0x22f254ac53509dd 0xcfc0094ca99952 0x15942864cb189fe))))) (q (q (q (q (w 0x32d6325887c9967 0x32de30e853f0ba9 0x214a656c1591959 0x13fc0094cb98682) (w 0x21bc32788a68027 0x232432788729977 0x2396472887c997b 0x214a4a1c3911285)) (q (w 0x32fe27f883f0eee 0x2a2443a81590fe5 0x261405485da9513 0x26a442d4cc1892a) (w 0x3316167865a9987 0xc1a663c65110f9 0x24fc43e4cc98226 0x24043278882927f))) (q (q (w 0x32b40aa49bb9376 0x232c325887282ab 0x13fc657814c995b 0x2cc621a8b30995f) (w 0x332e1cc81c50a99 0x1d5265accb511f5 0x59c46b46e18dc2 0x33360b3885c8eab)) (q (w 0x18fa2a1c4ff0a85 0x302c4124ccf8b3a 0x292652488a6904b 0x19c668c1b3046d) (w 0xd4c0a782ad0472 0x13fc36b89370d6e 0x52e27f814a99a7 0x121a0a7c4ff029d)))) (q (q (q (w 0x13fc0a6448789fe 0x54627f8150829b 0x1312263c4ff098d 0x13fc26144c589fe) (w 0x143e27f850e8987 0x122a285c4ff0a15 0x13fc246448b89fe 0x122627f8488891b)) (q (w 0xffa264c4ff0991 0x13fc20043ff89fe 0xff627f83fc8803 0x27ba1fdc4ff07f5) (w 0x13fc55449ef89fe 0x19ae27f866a9553 0x2af2239c4ff08e5 0x13fc3bb4abd89fe))) (q (q (w 0x249627f89248eef 0x260a322c4ff0c89 0x13fc572498389fe 0x24e627f893895cb) (w 0xc8255bc4ff156d 0x13fc587432189fe 0x2be627f8af8961f 0x24b2152c4ff0549)) (q (w 0x13fc4b9492d89fe 0x24c627f893092e7 0x24725adc4ff16b5 0x13fc0b8491d89fe) (w 0x24ae27f892a82e3 0x30a2576c4ff15d9 0x13fc5754c2989fe 0x1cee27f873a95d7)))))) (q (q (q (q (q (w 0xca255cc4ff1571 0x13fc12b432989fe 0x243627f890c84af 0x263a240c4ff0901) (w 0x13fc1e6498f89fe 0x1b0e27f86c2879b 0x274a1bdc4ff06f5 0x13fc60249d389fe)) (q (w 0x2f3e27f8bce980b 0x26525ffc4ff17fd 0x13fc571499589fe 0x13fe27f8a2895c7) (w 0x18e2514c72b1271 0x335e2fe8cd59606 0x21fc66cc33f1099 0x186447f864b19b7))) (q (q (w 0x337e387848a99bb 0x22ee45d864b10e1 0x3386435864b10a5 0x338e3e3864b0fbd) (w 0x3396476864b10f1 0x33606685f5159d 0x1c5e1bf871707f9 0x2b3e454864b10dd)) (q (w 0x31467082e319c5 0x17cc38a4ce781a6 0x2a7464f471594fa 0x12343888937029e) (w 0x61c07b847b086a 0x30f424640f782a6 0xbcc14a847b086a 0xdfc67080f702f2)))) (q (q (q (w 0x5c4e240f782a6 0xfec21e84ab0a4e 0x241429b853b0536 0x294c4b2848d0916) (w 0x244433f86811322 0x339c07b82e319c6 0x153c3108a9108ce 0x54c1bf85f30c3a)) (q (w 0x14d4672842b0a26 0x1c9c38a88bb159e 0x106453685f31606 0x3de66e8a7d06e2) (w 0x32b42278ba9099d 0x2c0c393862101ee 0x337438a8a7d0be6 0x12ae122801281ef))) (q (q (w 0x23d238ac22d0025 0x264c2464a6d8c96 0x2a7632587ba9327 0x4a25d4c1030f21) (w 0x1ca61ec41f0b6a 0x1b40a74c9f867a 0x33a611b801299c7 0x24dc6714ceb8472)) (q (w 0x316e62d840099db 0x1322677c05d0265 0x12d43724cf1936a 0xa5c17944b18962) (w 0x25144848b9a896b 0x27a4484814c99e7 0xf5439149e9820a 0x18842b186f28e47))))) (q (q (q (q (w 0x18045a146f38c46 0x13642874cf586ea 0x33e61f5842c99ef 0x53267dc9c30801) (w 0x2fc32f4cfd820a 0x340612787b699ff 0x340e33d8725123d 0x1b6e235809f0db5)) (q (w 0xa6224dc4570935 0x7060e0855d05be 0x2f4214cc5fd1651 0x258c28542df8b42) (w 0x142e32684a51272 0x1912682c16719b5 0x34260a88d07926e 0x235459781590ff9))) (q (q (w 0x1ff666c887f1a0a 0x21fc3fe81630f6d 0x57c3ed47fd99b2 0x1f6e66c887f0ffa) (w 0x1ff633f8663185d 0x102a0aec15d0f8d 0x1c6426447938f26 0x177c44147198b96)) (q (w 0x341621d854299b3 0x342e21484231615 0x1322686c2690f99 0x9240094d0f8876) (w 0xfa61f484c89a23 0xed41de8b8d11dd 0x257c2cd4d138992 0xcec20c8cb48b37)))) (q (q (q (w 0x29b6536887a92bf 0x345637e89370299 0x32b426781030295 0x3dc24684350876) (w 0x144c0a989bb196a 0x264437e89370676 0x26a467046f78dee 0x1bde45d86f701a6)) (q (w 0x100254eca9d0f45 0x1bde4af8acf0dee 0xacc67187fd19c1 0x152c15e8ce70366) (w 0x22ec4dd855918d6 0x1bdc1bb851302a6 0x32d42158a9d00da 0x33944af8acf0676))) (q (q (w 0x22ec03686f706fe 0x10ac54e895f159e 0x132237bc33b196a 0x26e43a58761155a) (w 0x1ff61de85170dea 0x1ff445dc06d07fd 0x2b3c2158a9d077a 0x1124656843519ca)) (q (w 0x3dc2de8a990386 0xcec65a8a7d0832 0x29b23fec9bb0dee 0x11d458187fd0252) (w 0x2a6429181c30892 0x26ec37b80f70b7a 0x32d453e8419083e 0x33ec67147fd8676)))))))) (q (q (q (q (q (q (q (w 0x2f41bb895f80da 0x1ff45a284950922 0x1bdc07b85bd02a6 0x2b3c2158a9d1376) (w 0x144c19d8cb50832 0x1944173433b8676 0x10644e446f79696 0x26ee66388d28ffb)) (q (w 0x23f2536c5ab0c71 0x239254ec87f0c9e 0x86442247fd8ffa 0x2b3e31082931522) (w 0x80c001807f17e9 0x194443c42018402 0x194443d4bf5919e 0x291419d4cad91a2))) (q (q (w 0x1ff420a840f06ea 0x103c1ba85fd1606 0x291619d87fd082a 0x214a65acc3b0c39) (w 0x2852670c85d0ca2 0x2a4442c8ce58b4a 0xcec2fe85af0c72 0xdd428987fd030e)) (q (w 0x29144dd8413081a 0x17f41ad8a4c99cf 0xd6e19d89bb02f2 0xb6c50a8b0913ed) (w 0x339c548862106b6 0xcec28987fd0bfa 0x26ec209840d06ea 0x25dc3ae435b948a)))) (q (q (q (w 0x23dc5508b468ffb 0x291619d84350876 0x2e3431e82931429 0xba43124b478676) (w 0x194443f4ce79876 0x193c43d4cfb91aa 0x193c3e34d1791e6 0x193c3f44d198fba)) (q (w 0x106c4dd4d1b8ffe 0x4a1adc35b083a 0x26fc4384d1d849e 0x21bc328889a937f) (w 0x9b438c4d1f86b6 0x7d42cd44418882 0x454220459b83ee 0x110632887e8822b))) (q (q (w 0x2c437b82e10d8d 0xcec4d885d50516 0x337454e40b19392 0x84c10683088517) (w 0x1c661b4883e841b 0x20fe475864f10f1 0x144a54ec35b1145 0x19bc3e34cdd82f6)) (q (w 0x12241df83fe9a43 0xe041bc899112ca 0x53c4af867f0d02 0x19bc3d14d2380da) (w 0x1c7c27884c49a4b 0xedc4e286df021a 0x1b7e4dc896507fe 0x269a38fc9a910a5))))) (q (q (q (q (w 0x27165bd849901ea 0x4ac31e82690d1d 0x133421a89bb0a26 0x344c50a468f8676) (w 0xde447383bf0396 0x271445a837f0702 0xddc4dc896507fe 0x20143c8867d0d02)) (q (w 0x2fa43fd894900da 0x19bc0bc88590f6a 0x209c472835b0676 0x26ec289815311ba) (w 0x128436f43bf918a 0x348c33e868108fe 0x314036812319c6 0x331c19d8627030e))) (q (q (w 0x54c46e8891104e 0x1f6446289bb0a26 0x1ed41bc8381077e 0xef45a388ee88ff) (w 0x19f44dc84c9076a 0x291457086211522 0x2f043fd89490bfa 0x239c23f8cdd0842)) (q (w 0x26ec472833b06fe 0x11fe1df87d9118a 0x2914062899315c1 0x2f043fd85fd0c5e) (w 0x239419d8cdd0842 0x3144af44a19376 0x54c23f84a10f6a 0x1f6446289bb0a26)))) (q (q (q (w 0x44c3c8447f877e 0x1ed4462851302a6 0xa4c67244a19376 0xcec31e863913ee) (w 0x17f43108a9111ca 0xcec21384211782 0x2852210c9bb11ca 0x319c49782e1044a)) (q (w 0x2dec4d38727027a 0x10845f484a106ee 0xcec1df847f116a 0x26ec28988e506b6) (w 0x2a9430d805e85c3 0xb6c06f8a150e5a 0x3d45e088e50676 0x134202fc9bb0a26))) (q (q (w 0x126453183771752 0x54c06e805f05b7 0x26ec5e087b50a26 0x3d416d405f85c2) (w 0x144c0a9805f05e6 0xb845ec8bc10f6a 0x17e19d88e51376 0xb8c58b8d0d10c9)) (q (w 0x61c15e815311ca 0x1bfc1f583dd1612 0x17c447b805f116a 0xd6c5ec8a15154a) (w 0xcec170851311ca 0x219202fc9bb1782 0x3f435f80db147a 0x290c3bc80370cfa)))))) (q (q (q (q (q (w 0xccc08180a3030e 0x18fc26886ff061a 0x10c450a83f107d6 0x188460988f70bfe) (w 0x23941ad805f134e 0xcec170851302a6 0x17e4dd8bc10f6a 0x10c41f883350c7d)) (q (w 0xd6c0bc82f11826 0x6ac0d689bb0a26 0x1d24051c8e50676 0x1bf206ec9bb1782) (w 0x298c1ff80bd19da 0x219216dc06d076a 0x12643b080df0d1e 0x1de40d283770cfa))) (q (q (w 0x1dbc08181190f22 0x54c06e82db09a2 0x2f043da82e10a26 0x2a442f888f71376) (w 0x376472833b00be 0x239c16dc37f12bd 0x78c432854b018e 0xeac1d78c130a1a)) (q (w 0x22d437f83eb06ea 0x17c405187d901ba 0x2f043da805f1522 0x26ec289815311ca) (w 0x188202fc33b05c2 0x17f431e8aa51902 0xd6c19d805f1556 0x187202fc9bb11ca)))) (q (q (q (w 0x37659480a397d6 0x11720f1c00907b5 0xb8631c85fd17ca 0x272419d80b1134d) (w 0x16141f58b488163 0x1e8a1dfc35b0676 0x11d424844218856 0x117668b84279456)) (q (w 0xddc4b283ff077a 0x41c40287910d02 0xcec2898153197a 0x272402f8a7d00da) (w 0xffc4e1877888ff 0x133c1da81030943 0x29f423f8449099a 0x1e8c3f4806d08ff))) (q (q (w 0x144c0c0817902a6 0x11fa286c9c900be 0x1b40bc87ff02a6 0x604286864f0f72) (w 0x6064e4805f0a26 0x10041de837708b9 0x2514340896507fe 0x27242898a7d02a6)) (q (w 0x1e8a22ec33b00be 0x18fa23fc7b90c9e 0x112426787510256 0x11fc036845d197a) (w 0x60453e842b030e 0x17c4e4851306b6 0x34541ff41818676 0x133c1da810308bb))))) (q (q (q (q (w 0x2c9441f450d899a 0x40c3c8837f0c37 0x11fc0c089bf06b6 0x28ac22785250856) (w 0x143423a86390b6a 0x144c53e8153084a 0x1a3e02f833b1392 0x1d8451385170c35)) (q (w 0xed41ff86f50e96 0x345c2da868f09a2 0x28ac31c828b0a4a 0xd6c2868475089e) (w 0x144c212818102a6 0x272402f8a7d0676 0x34640bc8d1a884b 0x27240a78805018a))) (q (q (w 0x3024145461b82a6 0x2d2439e85dd0a2a 0xef468b859d1456 0x1a043b0896507fe) (w 0x109465e861b0cfa 0x144c1ad841f14fa 0x26fc19d805f1392 0x10ac23f41818302)) (q (w 0x17c4e4818100da 0xa2e2ac8b248303 0x10963d686510f45 0x1b42128cd709dd) (w 0xcec02f81810c32 0x2ca42f88a3e884b 0xed45fa876f099a 0x1a044b283ff0536)))) (q (q (q (w 0x17c4d48ce116ea 0x11f419d84250302 0x173e2ce85ce88ff 0x13441bb83b507f9) (w 0x53405e81030932 0x1d9449b8965029e 0x2a4437b461b8ed2 0x1884149833b154a)) (q (w 0x1722347c33b0c7a 0x9a455486df936a 0x186c4d48ce1057a 0x17c467d85dd084a) (w 0xcec23f88ad0d1e 0x288c65646fd8302 0x2fd429185cf086a 0x188c635856317d6))) (q (q (w 0x109430d805f06b6 0x1a3c2f88cfb0bba 0x60419d847f115a 0x57c43a447f8dfa) (w 0x1a3e4b4861b9766 0x1d7c37b8c3b0f09 0x11fc54486490d1e 0x186419d818100be)) (q (w 0x11fe0c0805f0676 0x1a0451589650761 0x218453e8b750bfa 0x10945fa88c11162) (w 0x17c19d8cb308fe 0x5e43f343b18302 0x18dc67081070a26 0x53c5ba814d1156))))))) (q (q (q (q (q (w 0x17c659847f084a 0x2e0c34046198302 0x149230cc4250c32 0x15944e08adf158e) (w 0xf8430c83b08d03 0xcec02f81810d02 0x53c4e183fc8763 0x338465680c3077a)) (q (w 0x29f44b4837712f6 0x188c2fe82f116f6 0x10941d88ac71522 0x15944e08cb308fe) (w 0xec619d818100be 0x60402f875f0d1d 0xec40a985130762 0x186632486f68763))) (q (q (w 0x1a3c32488590ded 0x17c19d822b1512 0x2bea347c3b10302 0x33ec2c7867d0a2e) (w 0x4f432083bd128a 0x30ec5ae8331195a 0x15643248bf50dee 0x10940c0805f0676)) (q (w 0x11fc4bd868f0762 0x190465a86188c83 0xec40c0805f0676 0x249c482859a8c33) (w 0xe0c08a85770afa 0x2b0428b874b14a6 0x19f433f899d195e 0x2c4614811319f6)))) (q (q (q (w 0x2d746568521077a 0xcec31381af1876 0x11fc4bd868f084a 0x15645fa854f0c32) (w 0x70a058c18100be 0x145c38b88ad05c2 0x148c1df8cad077a 0x1bdc2d5872719f6)) (q (w 0x158c2ac8bf50162 0x17c1ad833b0a9e 0x25ec1d884250302 0x11044f540b188fe) (w 0x22b2083c97b020e 0xddc264843b16f6 0x270467d897b1582 0x26e419d81810162))) (q (q (w 0x1864083814d0cfa 0x41e347842508fe 0xed41de8b8d1959 0xcec30e85fd020e) (w 0x2c423f897b0302 0xaf4134837a820f 0x96c312896919c2 0x41c37b8c3b19ce)) (q (w 0xcec05889c119f6 0x1a3c1d884250302 0x18e42fe8a7c8163 0xcec08ac5ab020f) (w 0x96e02f81810162 0x16742da8bd71831 0x1d8459e42e1820e 0x1c5c1fe854f0dea))))) (q (q (w 0x10ec1de851706fe 0x44c1f489448707 0x110614c8a7c877f 0x10d421d80dd07c1) (w 0x110461285ff077e 0xd6c07b82e1077a 0x10941d8868f04b6 0xcec02f81810162)) (q (w 0xf845b18ac08883 0xe0c1de8113077e 0x1a3c12d82e10882 0x17c05880f70762) (w 0x3de19d8181084a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,981883686357368922),(7,657604719695413264),(9,174),(14,111611974123661),(16,11275460745),(47,131954281291855),(50,435806883542358030672054009992),(57,14362787926),(61,12618090910408166268950),(66,139104396075125),(68,138554573168781),(75,111830102944381927290249266),(78,309521584070535900715876286496),(81,9187577553474702426318),(82,76473450479720301537362076),(86,133605830647955),(88,123158188269647),(93,9298140877039728304144),(102,616567590146571189319584022696),(106,118477903405421912725274630),(110,9187577559522016379086),(113,117659959230615),(114,4722848418613416312911),(117,53199119357155448965939336),(118,1666466566462398514),(119,74962367014719950362837190),(123,105561774055503),(131,1139547611097563361),(138,1139547611097473197),(142,14631010459),(143,15101231311),(146,139104932995265),(147,1288077324331466777),(148,8707921672962785788108),(158,139104933011644),(161,1445718706331508762),(163,68725986705437),(164,108816532174561988472799270),(165,157232310468630),(166,157232310468622),(167,157232310435854),(168,157231907782670),(170,105563586494497),(174,864774695634083857),(180,921139219441970303187357696050),(182,864776900026572833),(183,19109680895795185690677187267669344262),(184,436884901674221593),(192,136352327802959),(202,91819019944070),(203,94018043199622),(204,98416089710726),(205,124804368777350),(206,563003285842427926),(207,129207314391179),(209,14905419600110310195234),(210,92918531571846),(211,95117554827398),(212,99515601338502),(216,194621209362531),(220,1324087979945549830),(221,1324114368224616454),(224,72846303851798961763590289),(225,1035946125889749192),(228,819750800968704134),(229,136904701190297),(230,1035927981128999046),(231,1035927981531652230),(235,9150666051479267893455),(241,981897982156300435),(245,900821639964467334),(252,1342130966025822218),(255,95669055742090),(256,8634112172072002486443),(257,128654404575370),(262,172630640795674),(266,124807925784691),(267,98967926169768),(269,1135044011469906035),(270,130304208887976),(272,129206173704365),(275,1819518574713471015),(277,1843233),(287,1751936541212762118),(296,117657945169943),(299,66526963793952),(309,8966104026352293486731),(311,1040449725315235974),(312,1121530463943147701),(314,1094498968694874259),(315,100067639189650),(316,247607957051759260403119644678),(317,14351864157160289263626),(318,1139547611366039759),(324,9335174031210683621558),(325,75264524642109967228846280),(327,6936791021664173506700),(328,134702188298408),(332,1139547611097522389),(333,1504258906229694478),(338,1504253408134668358),(339,549957784193497929607120731413282958934050),(344,12416606363),(346,116009685147786),(349,1085496717980852429),(352,123617129618052973334986786),(362,614054529363309102598229131288),(364,6752323570481717518472),(365,3800421135784605827089),(366,1053962723422486667),(367,9187564045425672847533),(371,1008905284121591904),(374,4543764888789378702095716080320656),(379,1116998273120780440),(380,3449203),(383,13355929156954310025243),(396,1044962120431968425),(399,11806479223652350337056),(400,1012735900356279738309762277394),(401,37783211921949165929889821),(404,66526963761184),(412,138551351550108),(413,16913006721),(421,116010692018355),(428,9297978754050212732982),(429,13893107841),(436,1116992773347090489),(437,1089991520709894349),(438,14794739153262386675778),(445,2066283061724913541134),(446,1121523315976560841),(450,1630361895557480459),(451,12027736546106405347334),(452,1058470171944501387),(463,8486466158039661658246),(466,139104530112700),(468,1058470170803421322),(472,105564458721359),(482,12175256455500821782538),(483,12175328513094859710474),(484,136903493353653),(486,70372771053594),(494,73148646149317541506957516),(496,1753174),(498,1639378441399263276),(500,1292583126337929242),(502,129207784546474),(503,1094503917571096746),(506,1504261105521385542),(509,183623744045126),(510,1504245711217672206),(511,183623744045070),(512,183623744012302),(513,931039717589282765552942252104),(520,14228775057),(523,73450914551752541345202310),(528,1085491218139840528),(531,9335137998014275821766),(539,1044962121573015718),(545,12470404365078758055954),(546,12470512451469814947858),(547,12470512453668838203410),(558,355825054640193550),(568,1139539913509396685),(569,4611978779892702650382),(575,120409409200207),(576,4722803382617142648864),(579,1540279456911474758),(580,1540279456911474710),(581,1540279456911376406),(582,1540278906820018198),(585,118211392749703),(589,8523382168583599734931),(591,1842008533760172038),(592,2914918847612465586190),(597,16174686381),(598,1117015863091470423),(600,123314123386405014953541657),(602,9039769388963176186008),(604,2434136767347830231678982132613144),(609,1558296054712647754),(610,1558296054712647706),(611,1558296054712582170),(612,1558295504352788506),(627,2515266406971510306941989988876316),(629,9298023790046486437952),(630,2028478672963555933725056765018140),(631,16174973073),(633,563013731606028348),(634,10551974509359336529975),(635,12987052816778052313120),(636,4722803382613182726166),(637,53330676514872),(638,576510785384349713),(639,76469281002092102731366432),(640,1558304301049856011),(641,1139544312092827855),(642,1094503367010066638),(645,66526963794007),(646,986403772416917518),(647,1585337444088905760),(648,9335169527061702738093),(652,194620672491619),(653,194621209395299),(654,15906717873),(656,15705358563),(657,16242229475),(658,16242262243),(664,1139544312226742453),(666,1121529914053157077),(670,13208332681419566997542),(673,576511335945879578),(682,916177787583101432530488442964),(683,111829881547431942942285874),(688,1121523315976298665),(691,76473745650164370754699433),(693,9150670557827942449320),(696,30225064172449968842620944),(697,117653516066849),(714,127008761258150),(716,1639370194860736556),(717,2515288694122941222521138632081414),(723,8670987641972487217325),(727,1139544862251368652),(728,623997044324487282614945054891),(735,127008022642823),(736,940873120095320660024565923891),(743,76473745654670720637821128),(744,1121529912039489715),(745,1121528813870096557),(753,123323642009937538569273382),(756,1711436585998581813),(757,297140974714950986839901093940),(758,76171477315286115515252910),(759,10884029392041627942946),(765,15906537672),(769,1139545409590984885),(770,3209985700644520198158),(771,9150688575523980214422),(772,1135041812513841332),(773,9298276039463032750258),(779,1085496717980950733),(781,1008911879848075289),(783,1121530463808970936),(788,247607957162471252242194317318),(791,1139547611030405333),(795,117659959230487),(801,1094498968963309715),(802,3539072),(804,139104395567261),(809,14351864145614343323654),(810,13651153631026661179442),(811,14499438098204019736582),(812,14647012050793696149510),(813,14315123789751604543522),(814,14942159955973048975366),(815,15089733908562725388294),(816,15089887040847405711394),(817,3449143),(818,3481959),(819,3514655),(820,3547451),(821,316950432973831408656149200956),(823,15100747921),(824,193138594659002634868287946758),(825,3481873),(826,6789217058629136621718),(827,9150404801458388541468),(828,9298276025712023183453),(829,3383583),(832,1139547611097522345),(833,9150593972441799458873),(834,11806492703664101392409),(835,1544798451580682290),(836,9335137998015349260457),(837,14794739135668052885538),(838,10551929466763845304337),(840,120406859243667),(841,3186983),(843,15200693613226860347424),(845,3350823),(846,3186987),(847,139104395690157),(849,2711851),(850,1058459725174284427),(851,1540347076943732791),(852,2312442299146564760276648040136722),(853,1139544311555596466),(854,1040449725315375251),(855,3383607),(857,1396163716999209010),(859,3547447),(860,2434136759790973803798492227059736),(862,3383611),(863,3416379),(864,136905372786805),(865,188022327369750),(867,101717040849042),(869,1035908187906162790),(875,3547457),(876,15101075613),(877,16617236416925606785221221818539524102),(878,1139547061408899277),(879,13651558952244345192471),(880,2990435),(881,819754099772031030),(882,15052993570294320398402),(883,3285353),(884,1044962120431968431),(886,3318099),(888,15772262570),(889,1121528812528042168),(892,123709353738368),(893,932356186829086859),(895,1089991520709935306),(897,14942313105852063088706),(899,1090000317138518221),(901,193520556769345),(903,3514711),(905,96718788480624495413166097),(906,1450155),(908,1116998272919207993),(909,16617195854582279560451134473835200518),(911,12885426230),(913,73148092692946082948235378),(915,139104933011692),(917,3514715),(918,131951194357894),(920,702641815480746012),(921,1116972981198831736),(924,118211795427475),(925,70372771119130),(926,139104530301141),(928,68723839205408),(929,1053922586415644778),(933,3416427),(934,3481963),(935,6789217058629136621704),(938,1117015860943790113),(939,188572754444353),(941,1441220604597829680),(942,1288077325875019802),(943,136905372278937),(944,3416435),(945,8080583695188904788010),(951,14698496147),(953,1090000867430719627),(955,576491542320398358),(956,1288072926284955665),(957,4722803380417313587217),(958,576509136654090295),(959,68725987041312),(961,1765467132310904838),(962,139104596959389),(963,15938563409164618137660),(964,16617195862012337906097615701350211602),(965,1044962122311000233),(966,316950433453469273119349243936),(967,16980025523),(969,8634058125027579117706),(970,28723388481),(974,38688983926947801589170246),(975,139104933011625),(979,8265069192107898028065),(980,96718788228417418722279441),(992,684627416971264024),(998,3209985700644520198170),(1005,16241279009),(1009,12322906983029065572431),(1010,76171292834334579537576138),(1015,960671696029278924051612762146),(1022,1418681715068764186),(1025,61661120465599488792330378),(1028,819735405792378934),(1030,864771402066083904),(1032,986403780941152395),(1033,1049431081818857606),(1034,12765709912188457246749),(1036,981864992377716826),(1038,9298240006262598221958),(1040,576504185160417297),(1042,9335174031206992150696),(1044,1008919579853389968),(1046,1121523315976626377),(1048,11806492703664302719005),(1050,9298280511173198815356),(1051,12953501750),(1056,986406529585987784),(1057,127008761233447),(1058,98967590625448),(1059,12212194965348715659298),(1060,14698602643),(1061,38219199569456580082988150333811835014),(1063,16644497528),(1064,118210788909194),(1068,139104932503705),(1109,981902378725490711),(1116,1085466478256726161),(1117,183623744045073),(1153,8966158071747718054092),(1154,196819561537571),(1155,113813011112078),(1156,2629919),(1157,38688024574643932191997977),(1158,576496490458251296),(1159,1117024664016846937),(1160,157236269940758),(1161,86447346669357241903620118),(1162,3449209),(1163,3088705),(1164,11843913147607103111224),(1165,1094503917638443206),(1166,4464634540575601393696),(1167,1585337444088872992),(1168,1139544861915488429),(1169,4722803380414159470614),(1170,3383424),(1171,1630361895557636173),(1172,9150670557827942441133),(1173,70375254491168),(1174,70375254458400),(1176,4722884455657577693222),(1177,129207314825423),(1178,9150666051479267770566),(1179,3547423),(1180,3506304),(1181,123159598186640),(1182,37783211921949166198521888),(1183,131954281513021),(1184,792347517355773034457530302496),(1185,118210990121095),(1186,157236269940750),(1187,118210789040281),(1188,131956026343451),(1189,123158188392481),(1190,11437526296992653131814),(1191,810742502202212376),(1192,14430052502),(1193,1103511116020621519),(1194,98416425255046),(1195,2629947),(1196,4612122903329129250858),(1197,1139547611231568050),(1198,1139543212648317130),(1200,8966135553199758000274),(1201,3514721),(1202,3481935),(1203,2068998919981883390543564107759622),(1205,3514703),(1206,133605831139541),(1207,2454431560583041301546289728946210),(1208,3383643),(1209,68723839221802),(1210,2842939),(1211,2580767),(1212,136355549880488),(1214,1134987379708313724),(1215,1008886590141939808),(1216,72538648572195291275821096),(1217,3440768),(1218,1094498968359321746),(1219,1013426477276446784),(1220,75264635376617603538010264),(1221,9187500967539139477657),(1222,2629943),(1223,576514084724908064),(1224,3449175),(1225,1292580927314640918),(1226,3247018808625516986390),(1227,3383639),(1228,2547999),(1229,963870386218524806),(1231,9150593984536427307062),(1232,2892119),(1233,3416445),(1234,14315123807345938333762),(1235,139104933011640),(1236,183),(1237,1540279456911474743),(1238,2580791),(1239,2213857014314992615446),(1240,1139547611231699122),(1241,1094504467595583658),(1242,14429085719),(1243,114852675792886373519163437),(1244,3416411),(1246,1139547611097473208),(1248,139104933011688),(1251,1121529914053157089),(1253,1085494517078286505),(1254,7896075758342134489233),(1255,1094498968963571890),(1256,12765709907790410670109),(1257,576523978249003034),(1258,136905506594969),(1259,16616688715104353277841031299877453839),(1260,120410617798795),(1261,138548934615101),(1262,1089956879381569597),(1263,14228742344),(1264,8966135553749580955794),(1265,8523413684433464967302),(1266,8043645190835213647905),(1267,8634085096041432768608),(1268,38688024520588092078432270),(1270,2028466291749516060052333485178886),(1271,70370891841550),(1272,1414199006833557530),(1273,1040455773166624934),(1274,1135030266030686301),(1275,9335174029561348849864),(1276,138554573168812),(1277,131956429463696),(1278,3383667),(1279,1116998273120780461),(1280,986406530055766216),(1281,3039543),(1282,9150512902143969075257),(1283,12765628834750780792858),(1284,2028404384168011861222355525255174),(1285,120410281820299),(1286,9150639008432972570679),(1287,74960116241692341310070841),(1288,8966153565948933161160),(1289,69823804979453883109982342),(1290,131953476337832),(1291,129207784136843),(1292,1058466322848465038),(1293,72846488503903778604712080),(1294,129207784038539),(1295,96718788480624496352821280),(1296,1139543212648317098),(1298,13651113095329869389879),(1300,2842752),(1301,139104597450987),(1302,129204025663563),(1303,1878064824006098994),(1304,1666395090623021111),(1305,111830102944390724457275474),(1306,13651108582384393183287),(1307,1396179110161997862),(1308,16980082805),(1309,16980476085),(1310,1414193508939915290),(1311,1103514963975757970),(1312,172631714578461),(1313,10470252679),(1315,172627688046621),(1316,9298276038911934242894),(1317,1058466323049865370),(1318,139104932765884),(1319,623979815212853156516149280916),(1320,14698102859),(1321,3449191),(1322,1040449725315760270),(1323,864776898751234109),(1324,8560325134194445836313),(1325,8855301946026721869968),(1326,864795044385005724),(1327,968389382498336903),(1328,14228750535),(1329,118211728728214),(1330,1135044011537268948),(1331,109416679050727388246532170),(1332,113643749955257344492765209),(1333,8634112159971199967296),(1334,139104597450925),(1335,138555177189577),(1336,16711614569),(1337,16710967353),(1338,616566985868164850988013240472),(1339,1121530463741853896),(1340,1914089222441615402),(1341,127008023134415),(1342,16175079636),(1343,16980475965),(1344,75262716653999869247299648),(1345,120410080493651),(1346,1139544859029700764),(1347,127008023109782),(1348,123158188490785),(1349,133605361377430),(1350,129207314784410),(1351,133605361361050),(1352,16712106153),(1353,29922832695026112912244742),(1354,1121529914053157009),(1355,128107534688406),(1356,1135044011537342665),(1357,190221686366290),(1358,131954281291854),(1359,15503794342),(1360,1099011915513651410),(1361,157783945461786),(1362,16980541613),(1363,1053962723422486732),(1364,2066283061724913516558),(1365,1080987619922919581),(1366,916185041101089603360561643547),(1367,262473513392650549699564290058),(1368,8043645193034236928064),(1369,127008760782983),(1370,133605831123122),(1371,3473536),(1372,544971292731113504),(1373,1139543762806513837),(1374,157232310493206),(1375,64987548258139110620332170),(1377,1094495119666118810),(1378,1139539913509298381),(1380,8670956118424497135763),(1381,1139531116543705242),(1382,32947139636544433371283490),(1383,136905573769387),(1384,1121528813870399654),(1385,12507189738243388162054),(1386,8634058074443668545626),(1387,1098995421160906905),(1388,123155504037921),(1389,139104060186785),(1390,616566986089566315568715890888),(1391,136904701657257),(1393,70374851346454),(1394,3408000),(1395,1040449725651320982),(1396,9335174029561348923596),(1397,563016481593065532),(1398,576529479565672540),(1399,932356186828890247),(1400,14430126215),(1401,75264524642109965081100456),(1402,13651113095330943262770),(1403,1121530463943147702),(1404,70370891874326),(1406,14698102867),(1407,15101075609),(1408,14697521179),(1409,136905574195437),(1410,13208990287230585815110),(1411,133605361377485),(1412,139103992914077),(1413,1139547610761756872),(1414,123155772473377),(1415,70372099964954),(1416,1950127364235599922),(1417,1441220604597764128),(1418,8966099522201434030248),(1419,16107405339),(1420,139102516830396),(1421,9187577560622870356153),(1422,1085496717980573866),(1423,9335169527061300281544),(1424,1089990971021189321),(1425,73450914556265487358607560),(1426,8560329705974331457736),(1427,1040455772629491847),(1428,136905574195431),(1429,1121530463808463001),(1430,129207314825421),(1431,123705595469969),(1432,118207566995527),(1433,9335146994218279608473),(1434,14020088512500852293692),(1435,190221686366282),(1436,76171182131347190535807180),(1437,14430027799),(1439,9298276039463033012434),(1440,891425031574011810672575840326),(1441,1089970077414260850),(1442,9298280542513911357651),(1444,76473450479738995181469900),(1445,864790096045736000),(1446,8523413693231168536710),(1447,14698561563),(1448,14698496027),(1449,792729752825061391),(1450,14429634643),(1451,16711614581),(1452,16711065657),(1453,576524531696156754),(1454,139104396075189),(1455,1139547061408858324),(1456,1094503917571063974),(1458,8486466149785069477952),(1459,1094503917638443174),(1460,901329760961706433388141428779),(1461,13208413748962376736809),(1462,1062978719844090062),(1463,127008760971335),(1464,76171477315286115515269330),(1465,1540294300318351379),(1466,1288077325875019790),(1467,15100780697),(1468,1121528814004502732),(1469,1089990971021230278),(1470,1089998118048161993),(1471,139104597057693),(1472,1666456664482406450),(1474,1085494518957547718),(1475,1085494518957662409),(1476,14430126103),(1477,282280554205729115229634494482),(1479,136904768495769),(1480,127008022667399),(1481,132506990485680),(1482,1121530463137849543),(1483,1094504467595583690),(1484,1139544311555875029),(1485,11806492736650255728672),(1486,133605360902291),(1487,120410952933523),(1488,13208386729564038815782),(1489,9335137998015014060238),(1490,1121529913046376658),(1491,1288072926284980241),(1493,9298167937122211668057),(1494,130306826453197),(1495,16174973135),(1496,133605092409491),(1497,105563317608481),(1498,1288079527045947424),(1499,1139539913509036205),(1500,103916064104594),(1501,1139543212648112304),(1502,9187564043226314367183),(1503,1040445326933483655),(1504,15101231249),(1505,9150566928848098377817),(1506,1139543212648366256),(1507,131951865561121),(1508,8486321992267675230262),(1509,1085496717980590253),(1510,120410080518283),(1511,188030850195478),(1512,1121528814205984944),(1513,576519582283063310),(1514,120410617381010),(1517,1139544862318485692),(1518,16980582581),(1519,139104932954293),(1520,76171182140359338062487722),(1521,76471642491624498616574016),(1523,1121524415823773900),(1524,131955691208848),(1525,1049465171444646094),(1526,85772108308513),(1527,1581110),(1528,129207314800794),(1529,15906463915),(1531,9150666051479267508390),(1532,1062978719843729580),(1533,9298240006267967209642),(1534,1116991675178483832),(1535,856725237389638869256136818714),(1536,9298122867041077305433),(1537,13355924648408021327914),(1538,1288149350664634390),(1539,819740354534367366),(1540,13651113095330339184727),(1541,124806650757288),(1542,98967590600871),(1543,9150404784419448447030),(1544,133605361377415),(1545,16711753912),(1546,9298240006267967250602),(1547,1396179110161997846),(1548,1053941280395296874),(1549,1008919579114192929),(1550,927840490828922958),(1551,136905372401833),(1552,139104395829436),(1553,1139543211104600252),(1555,14631010331),(1556,1288149350664634382),(1557,8265123242997524987979),(1558,133605361377434),(1559,1396163716999208998),(1560,8670987648569691193482),(1561,11806492703664571342873),(1562,9335137998015013822638),(1563,1035947771532460059),(1564,1121498024188764299),(1566,72846451650959024357851342),(1567,4243161012903637942294),(1568,100067639189643),(1569,1008892084880678937),(1570,122408351372412926619615298),(1571,123315045737123898500644930),(1572,1058470171944280203),(1573,1324114368828596230),(1574,10552672637123050078222),(1575,1324114368224616471),(1576,1914089222441812010),(1577,129207314800787),(1578,138553095847963),(1579,133605361377482),(1580,8670987639219748421766),(1581,1504320478343520270),(1582,1117024664017354841),(1583,9187573052624927580329),(1584,792729752825872427),(1585,9150566911255912357917),(1586,1085496717511073962),(1588,1139544310817661106),(1589,136905372786872),(1590,792729751214448679),(1591,1053947873035296801),(1592,1035933474257379361),(1593,7084207325725359611937),(1594,203417369329699),(1595,76473708765689471985008814),(1596,74962367019223544285446278),(1597,9150670557278186627245),(1598,8486466157489234174016),(1599,2454419169696856929128845819527184),(1600,864795044720509084),(1601,14430126281),(1602,927825091357057057),(1603,111833718681880553656836146),(1604,133605092925590),(1605,9335174029561080586447),(1606,1013430327111737551),(1607,8486488680436583743688),(1608,7859263322892843270280),(1609,127008761372807),(1610,1094503916765880527),(1611,129207784546506),(1612,856730678146176996341057290266),(1613,118210788712583),(1614,14429577351),(1615,14362878038),(1616,85771571175457),(1617,1134986279256711183),(1618,414381199000338454),(1619,1053965470992777249),(1620,1008926176184057889),(1621,981870486714064929),(1624,193),(1627,9187577560622601748679),(1628,105564860842038),(1629,1117005970171502670),(1631,614076294640189578897028169750),(1632,1094498968695095478),(1633,14630469686),(1634,960678044181140015910979174434),(1636,172629432959026),(1637,1040455773166362759),(1638,1008906376451637281),(1639,139104396075196),(1640,792729753094307879),(1641,8782716688778993169534749866459158),(1642,139104933019889),(1644,9298023770806375309376),(1645,16241279040),(1646,15100780689),(1647,1932092624492609558),(1649,1288072926284922897),(1652,96768433111182),(1653,93469629595697),(1654,1950102071508385809),(1655,5903665253400882323595),(1656,12766115222959639707671),(1657,38690238323549864955478030),(1658,616568195199713748898828058738),(1659,12987084341976249245728),(1660,1080987069697319112),(1662,157232310493198),(1663,123615100178949695544049670),(1664,8929309596504143314960),(1665,1292603468309790752),(1666,4722884447410435317786),(1667,2351232),(1668,70370489188366),(1669,1139547611097563281),(1671,12765664862997775466522),(1672,16174686377),(1678,16174686353),(1679,123158188269646),(1680,1013415479005937688),(1682,1013415479542808592)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2386820 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26f212dc3bd08b9 0x6042ff863d0526 0xb8619d805f0162 0x3dc17081150019) (w 0x60423f83b10162 0xcea02fc33b00be 0xd6c65d8d1f020e 0x17f4581805f153a)) (q (w 0x347c1ad8cbb14fa 0x17e19d805f153a 0x16ac5e882451079 0x2ca42ff8681183a) (w 0x1a5a058c299175e 0x10ec26240f7924a 0x45649286cc820f 0x20c43f94181869e))) (q (q (w 0x3352170c05f10ea 0x86431f427d84fa 0x20f219dc5ab1442 0x260a1adc27d0682) (w 0x225a1c1c5c705f2 0xddc05e8485092e 0x153c15e85370eee 0x260c529861d0c42)) (q (w 0x171c2e585dd086a 0x260c17c889f04d2 0x9f4058835b10ae 0xec613e88a500be) (w 0x17542eb88590695 0xd6e1ad85f11312 0xd6c45285170761 0x9f444f856f0a42)))) (q (q (q (w 0x28ac450435b8162 0x24321d8c27d06b6 0x29f427782390f4e 0x86460e8565178a) (w 0x17fc2fe863f061a 0x17c4378a210762 0x9f41ad88a10b3a 0xec439385228763)) (q (w 0x9f41ad88a10b3a 0x57c48540b18162 0x2c941d5854486b7 0xefe502886e8763) (w 0xf8c1e386a303f1 0x2a6c2648209008a 0x19a4395830b060e 0x44c2e587690ece))) (q (q (w 0x49e0af8126808b 0x1fb21e3c70f0919 0x28bc572442582b2 0x1324280871a8883) (w 0xde44dc84e109be 0x1e7457280e50702 0x149c5ad4379877a 0x64c2be445d8a5a)) (q (w 0xd7c1bc447f831e 0x11fc21d879d08ba 0xde61de8ae50e96 0x13240a883f90919) (w 0x15cc64f887088bb 0x121653c8ab688ff 0x188a262c0b30265 0x2ada25ac61d096a))))) (q (q (q (q (w 0x170c26445738e9a 0x18662ee8af48b87 0x522312c5ff0c79 0x25ac49c46418542) (w 0x12161de84848d1f 0x10ec34bc3bd0991 0x1a8e42d885710c6 0x1bd602f894110e5)) (q (w 0xf400a81f51411 0x199c57c814d0612 0x1bde57286bf1272 0x1bf624e84a30dc9) (w 0x1f8a250c06d0941 0x337c49c47178d1e 0x177c576471b86fe 0x8ec11e8cc48e93))) (q (q (w 0x121a3a8c351069e 0x564418476593da 0x1e4602f8ae48ecf 0x15f23ceccab10e5) (w 0x1e7437a45738ae6 0x219c3ed8b748deb 0x1f8e08988c48f4f 0x15aa402c3e71599)) (q (w 0x2c3a2b5c1ab0b56 0x25dc520483d84d2 0x305c4c68b9a907f 0x24440898cf0912f) (w 0x12342348446915b 0xafc359448b8916 0x1c411f86290cb6 0x224c3d3875d00de)))) (q (q (q (w 0x219c3ed882b11be 0x22c618781a28f4f 0x1bc314865d060e 0x2be40a680c9019e) (w 0x17c3228669126e 0x107447b48e5868a 0xc4413c814c9217 0x24dc06782bf0586)) (q (w 0x19144f780f7121a 0x23f2497c34500be 0x250615e82c718d6 0x124c26884570e45) (w 0x22dc4638103092a 0x2f40698945029a 0x1f6c32289ef126e 0x196a391c34500be))) (q (q (w 0x51413d8307061e 0x1ddc11f87ee92bf 0x19a4314895f15f2 0x18a61a2805f0c8a) (w 0x18a411d83111219 0x17c49286cd0f52 0x1ea6034806b068a 0x1c8a4afc94106a5)) (q (w 0x20ac46f88930f52 0x4c1a088670fb6 0x1632391c90b0f6e 0x33d23d4c3d703fa) (w 0x148c2b28bcb07da 0x2a6463586230c42 0x219c15e82c711fa 0x4545cd45658682)))))) (q (q (q (q (q (w 0x17c3ed88ff0aca 0x28aa08ac235068a 0xd3c47e85659232 0x148c186894117a2) (w 0x2f14510854f199e 0x8c411a81150b3a 0x219c1a2805f0fb6 0x1de468041158682)) (q (w 0x133c2a78103178a 0x28ac2ee84750c2a 0x2454366867b0fb6 0x22b445b42318da2) (w 0x8c446388ad976a 0x1f6c4a0829911fa 0xd04433834500be 0x162c1da8a210a46))) (q (q (w 0x1b344b8867b0b3a 0x8c62ce858b13be 0xeac5dd855b0dd1 0x2f1411c895e8dd3) (w 0x242e1a2805f0fb6 0x8dc47e8239143d 0x8c448585410ab2 0x1f6c51085230dd2)) (q (w 0xd04433834500be 0x148c2e78b6c8463 0x173e5dd859d17a2 0x23f41638565069d) (w 0x153c667830d0b9e 0x1f6c118822d178a 0x219c452834500be 0x201208ac1150682)))) (q (q (q (w 0x18c431982318422 0xb1c47e86210bba 0x2e6c15e81db057e 0x20ac36687811626) (w 0xc541a2805f0fb6 0x219c08a88ff124a 0x23dc1a2805f0682 0x2a9a08ac0130ade)) (q (w 0x22dc08988c70892 0x237c44987a711ca 0x24dc45287db1056 0xd1402f86450d6e) (w 0x231a2b2c37310ce 0x12142bd810314a2 0x83c10382110612 0x2b943a586450cd2))) (q (q (w 0x22dc58c8494890b 0x30bc05e88ff061a 0x76c1568b9b069e 0x1f6c242856503a6) (w 0x249436688f1114a 0xd1402f86450d6e 0x1c4314456590ce 0x24bc18882c300de)) (q (w 0x2494366835106a6 0x1bda2e7c34500be 0x173c47281a1041e 0x191449b814b0192) (w 0x173a0d0c34500be 0x1f6c45288670aca 0x159644988df1056 0x24dc3bc84230f6d))))) (q (q (q (q (w 0x1f6c1a2805f0c8a 0x231c1f584d08dd3 0x1ba637481030226 0x1e9e3ed83bd1159) (w 0x76c15482fb069d 0x1ede1a2805f03a6 0xaf416386f311f9 0x6841dc82fe915b)) (q (w 0x1854257855312de 0x2b943a5877509fe 0xc3431e85dd061e 0x17c49286cd069e) (w 0x2e417641a1868a 0x17fc5a1842905e2 0x18f40d088fd0de6 0x23fc18689dd0c92))) (q (q (w 0x23a44568b9b069e 0x2a9c1ee8b8708ae 0x149453e848511aa 0x2e4c2c789250d9a) (w 0x15941ba87a7118e 0x173c11c88f70dd2 0x1f6c426834110ce 0x1cac44988df1056)) (q (w 0x17c32289371272 0x229408a88f1068a 0x28aa05cccdb0e46 0xe2208acbaf12a6) (w 0x1a840fc41a187a6 0xbfe053869085db 0x10b21c4c0c315c5 0x6f411b44859556)))) (q (q (q (w 0xf4c483407980f2 0xb140af837a837b 0xe0e28b838286f7 0x1f422b2c6870911) (w 0x233a343cbb30c36 0x2bf424446e993ce 0x1bf2391c9831322 0x2bd446147a78cbe)) (q (w 0x20ae57a87f88fb7 0x33e2426c47508c5 0x24c4a54867875e 0x33f4400489382a6) (w 0x22b66838944914b 0x120245bc1fb0025 0xfac20548c789b6 0x20fe41f8abc91ab))) (q (q (w 0x121a472c1030265 0x29a43e348e9886a 0x2454366834f1102 0x23c602f867f0cf6) (w 0x21ec43c838310fd 0x7142ca438380be 0x23f622484ce90ff 0x242e2fb844f0bb1)) (q (w 0x246612a82eb06b9 0x32843f481570f45 0x25062f885d4925f 0x17a058c1250161) (w 0x3a430d41259962 0x5fe0bf89188c37 0x70248cc64b1735 0x91c03c41c184b2))))))) (q (q (q (q (q (q (w 0xb764ec82dc80f3 0x1c4a408c9d91021 0x192c67947138c9e 0x257e0c78aae928b) (w 0x225a4b4c15913d1 0xd8c36d48978c96 0x5be1b1816e8db7 0x32fa242c3710909)) (q (w 0x63c2cd497180be 0x1946328878c8b37 0xd4227fc64f09fd 0x1b341a8c34500be) (w 0x1d22327c14f0cf6 0x106461e47498c8e 0x12161b984848f1b 0x25ee17582e5000d))) (q (q (w 0x12424c4c9070bf5 0xc6c4db498d8b9a 0x26de21d8ca4933b 0x22f461581130941) (w 0x1f3a250c7ad07ee 0x143c2538c0109b6 0x32da253c47d123e 0x310c3e849bb8be6)) (q (w 0x167c5b649bf97da 0x1f3c061885a8b3f 0x271662a8c989387 0x48408e80490275) (w 0x27265278134823b 0x1a5a4ecc1131131 0xe243e849dd8226 0x7fa4f3c8bd10ba)))) (q (q (q (w 0x13c09041ff9882 0x226c25088d093d3 0x27ae0b2892a8943 0x2434333891110e5) (w 0x4dc5444a059272 0x1d544404a0982a6 0x21f416388f88eab 0x13744954a2390ca)) (q (w 0x28be08983cc944f 0x16a427783ab085d 0x8943934a458b76 0xb1c48c4225827a) (w 0x29a6681814c949f 0x21cc43784fd0f45 0x62407f44fd80be 0x1e162fc878494f3))) (q (q (w 0x121a08ec11d0269 0x8742c64a9986fe 0x25d4185421d8b0a 0x2a7621d82690992) (w 0xc2c18a826911fd 0x34c43048ff8612 0x2b065db8012955f 0x1fcc43a816b0f59)) (q (w 0x34c1f0416b82da 0x9ae1ec826a82db 0x9c2563c33f1295 0x66c2ed42718bea) (w 0x12542678955014e 0x315c22a8af107b2 0x2b86138821c8beb 0x104576c20712bd))))) (q (q (q (q (w 0x13b257ac307060a 0xd0443244ed87ce 0x218c50f88f295f7 0x3dc43e4a1f90f6) (w 0x28a45034b1980be 0x2adc4b283fc9453 0x3fc14a80f8964b 0x1fb4189886e852b)) (q (w 0x215c3bc87a0967b 0x2be449c80d30cce 0x1f3c16288729687 0x214c0b187a0968f) (w 0x21cc0b187aa96c7 0x2e36089885a9707 0x31f2344c2490d11 0x1fea5cdc37701de))) (q (q (w 0x155c4734ba982b2 0x22d447b88c511de 0x2ece642886e91ef 0x77e0ef81d50a71) (w 0x18825ebc3f117a1 0x17cc22785d90562 0xac61e98baf09a2 0x269c3cf82931049)) (q (w 0x147c056479f827a 0x167e30b859e815b 0x24b2412cbc910c5 0x1f3442e4bc9894a) (w 0x12dc02f891e97b3 0x305a30dc5070c36 0x186a5f2c0c30d6e 0x214c4408be50e5e)))) (q (q (q (w 0x203230dc7c70e32 0x4a5f2c0d701b2 0x25ac1fe4235846a 0x17c5b28b2487fb) (w 0x21bc347829a964b 0x19c43880130102 0xa45b0887900be 0x9e0148c9b004e)) (q (w 0xa6322893719f9 0x2d9602781171019 0x292c43780671649 0x9c5b284d5076a) (w 0x2c9603a801289ab 0x135422d819f1019 0x1356297847d004e 0x2a22014c05f0051))) (q (q (w 0xa45b2c1530a26 0xa626a87e900ce 0x6cc15786b70c89 0x214c5a6825f01a6) (w 0x2b43218a4b0bb6 0x147c50e880d08b6 0x17c23e802910f2 0x30b44384029804e)) (q (w 0x29c54544d58052 0x9c26a804f101a 0x4a013c02910e2 0x8943cf402980fa) (w 0x1e7e0f7881289ab 0x204e43e81630f69 0x5763d18b7702b9 0x57c0b18b770f2d)))))) (q (q (q (q (q (w 0xf5c37d415d82ba 0x142e26d850a90e3 0x22ba50ec1130991 0x149c45f88df1812) (w 0x242448848af8a5a 0x37c52f48df9232 0x297e37d801281bf 0x292a5fac7a90025)) (q (w 0xc12525c0ab014e 0x6b452d49ad935a 0xecc0f7856c835b 0xece5f0858683df) (w 0x296e497841b1511 0xa8c42f88550ded 0x8f413f818f0132 0x6041e6873b15f2))) (q (q (w 0x192e32583150e82 0xdd41d5898d170d 0x26365eb85351652 0x2f866068c0b15a1) (w 0x27cc509802b0925 0x28461b88a109803 0x2ee20e1cc830385 0x17c44a085d708b2)) (q (w 0x302606189108be3 0xa3e13b8bb9051d 0x12422f8c5f10279 0x26ec2484b95972a) (w 0x14fc6604bb986ea 0x300c4114c258922 0x226a615c18f0326 0x8fa514c8d11452)))) (q (q (q (w 0x1ae0a7814b00d6 0x30c213cc68504f1 0x26c2644c318342 0x24e4395810d15f2) (w 0x2be417e82aa9877 0x30f632286b70186 0x3106520897719f9 0x117214ec2e90539)) (q (w 0xec221ec43d0196 0x1643c9445d8ab2 0x33fc25840598816 0x16c62ac85b08963) (w 0xf4c1ca80810815 0x251603689449887 0xec20f4c1e90631 0x1dda18cc5590832))) (q (q (w 0x17c57c818105fa 0x1c142454c67868a 0xcf41a088389907 0x32162e983369073) (w 0x2ab264cc1090fd1 0x10d42688c9b876a 0xd0438c4c9f899e 0x32ae20c8b6c9943)) (q (w 0x1f1c38c822b1231 0x1ef45d38796995b 0x1b640a981850f96 0x24dc65685130832) (w 0x1f7c32386450dae 0x284453e4ba78fba 0x32be05c8cad8832 0xffa5d3c9a9174d))))) (q (q (q (q (w 0x54c03687790982 0xed42c287d68983 0x26e426084c301ca 0x2adc572893712ca) (w 0x10d43e78b030c8a 0x112423a85230f2e 0x32b421581c3024a 0x1f2c5d3851314fa)) (q (w 0x70e0a98cec81cb 0xc8a072c41901c9 0x177c19f87c71942 0x1f7405c84e302a6) (w 0x2512191c7c30fbe 0x1b643e380131942 0x1f2c0a983230f7a 0x1f7c21587970832))) (q (q (w 0xfd634783f48647 0x1e1a191c3230a25 0x70e27181c3063a 0x1ef436c89450f8d) (w 0x1e5c20c87cb0386 0x144c0a987df0856 0x177424a8125017a 0x31ac5948b45057a)) (q (w 0x1f020e1c0e50646 0x1254578881105fe 0x70c3e7831d8892 0x1f3a0e1c41f14fa) (w 0x1f2c3eb850507ea 0x147c4b643238c8e 0x1f7424883770646 0x29f40e185350896)))) (q (q (q (w 0x3963ef80e50832 0x125405482b704ed 0x29f4634844b0f1e 0x96a15bc0e50387) (w 0x1f3c5a487d70226 0xadc291851302a6 0x10ac3cb806d06e6 0x39453e84190f96)) (q (w 0xadc224850c856f 0x1f2c289815300da 0x29f421587970832 0x2c24344894e856f) (w 0x2f4c00987d716ba 0x394289818700da 0x17c15b84190f96 0x107c18e405f8106))) (q (q (w 0x167456d42b794fa 0x44c036825b0fae 0x10643e5851302a6 0xadc21587970f9e) (w 0x1e5c3e7805f01ca 0x17e3ec82b70856 0x338a072c4750b5d 0x110212dc06d18b6)) (q (w 0x9a457589d3097e 0x2d8405c42b78bbe 0x135c26c89a4863b 0x107e4e780b88647) (w 0x9a441e8b010881 0x1e840368856897f 0x1ee403688a68983 0x1436326891e89c7)))))))) (q (q (q (q (q (q (q (w 0x17a29ac73f0291 0x176c05c46478186 0x141628280b88bb7 0xc5e18b8265060d) (w 0x942326c95b0171 0x4143ff46478c8e 0x1e1e5bb86468d1f 0x24323cbcbb10171)) (q (w 0x49443e893f1752 0x150c3c085c08f83 0x170609289250e76 0x7bc2b681ed0201) (w 0x7be212886e83db 0x2b321e4c2e90791 0x1e3459144258422 0x177c5ad47c38a3e))) (q (q (w 0x27c24a2c1250876 0x43421e494f8226 0x9a415f8af4887b 0x26cc05c495b83b6) (w 0x9c628f82709367 0x2e222ac4550171 0x17e405c427384e6 0x175e2eb80b88bf3)) (q (w 0x2e22eac5d50171 0x147c05c45d98bb2 0x14962de85248a3f 0xd4a2e6c5cd0171) (w 0x4941a64353824a 0x118e2de8462869b 0x2e248fc125123d 0x49430945f78bee)))) (q (q (q (w 0x185609286148c27 0x2e2225c44b0171 0x114c05c444f889e 0x11862de846088a7) (w 0x2e2232c5bd08c9 0x116405c445b88b6 0x18d6092863488b3 0x143a318c1250c61)) (q (w 0x494319450f824a 0x17ce2f980b88c67 0x27ba1a7c125069d 0x16f43b949cf824a) (w 0x27be2de8a3e8ee7 0x2992291c5bd0a45 0x49433549f18b7a 0x28fe54780b88cd7))) (q (q (w 0x1dea532cb3f0171 0x4943bb477b824a 0x1c9e39380b88eef 0x2e2491c1251245) (w 0x4943be473d8e7a 0x2a3e58380b88efb 0x2d7a56dcb710171 0x16f45bd4b038b7a)) (q (w 0x2cfe5cc80b8960f 0x249248dc91b0171 0x4942014925824a 0x2cce59980b88807) (w 0x260a322c1250c89 0x4945724983824a 0x24e6092893895cb 0x2c3a55bc125156d))))) (q (q (q (q (w 0x17b405c4b0f824a 0x2ad655a80b88bdb 0x1be257cc12515f1 0x2e5c05c46f9824a) (w 0x2d7e2de8b7c9693 0x1bfa1eec5bd07b9 0x16f453746ff8b7a 0x2c862de8b2094df)) (q (w 0x2c7a383c5bd0e0d 0x16f436e4b1f8b7a 0x3be07780b88dbb 0x2e2342c1250d09) (w 0x278405c4b61973a 0x2bde57b80b893c3 0x2e2496c1251259 0x2b0c05c47e58fca))) (q (q (w 0x24c609289309587 0x2d6a58dcb1b0171 0x26c405c4b5b824a 0x182e30580b89363) (w 0x2e2591cb230171 0x4944954b719822 0x13e609284f89257 0x2e2288c5bd0a21)) (q (w 0x1aac05c496d92da 0x26164c280b88d57 0x30ca39dc1250e75 0x30b405c4b7b824a) (w 0x2a2e54580b896fb 0x2e2486c1251219 0x269c05c413d827a 0x25864b080b8934f)))) (q (q (q (w 0x2e2144c2890171 0x49441043ef87de 0x2e5e62f80b89043 0x263a240c1250901) (w 0x4941e6498f824a 0x274e09289d2879b 0x2e2303c5bd0c0d 0x16f455d4aa19542)) (q (w 0x9d613a80b89577 0x31da321c6430171 0x4945714b998b7a 0x2e7663c80b895c7) (w 0x2e21adc12506b5 0x4946694ba798ae 0x240e48180b89763 0x2e22a1c1250a85))) (q (q (w 0x16f452445d18ba2 0x2d162de8b449493 0x34125e9c12519ed 0x2c5405c4c11824a) (w 0x3de09280f6962b 0x2e2066c0cd0171 0x270405c49419282 0x18262de86089383)) (q (w 0x25a23b3c1250ecd 0x49441e4969824a 0x1bde09286f6907b 0x20c21c4c1250711) (w 0x2d9c05c4831824a 0x1d46092875096cf 0xde238dc1250e35 0x4942b94379824a)))))) (q (q (q (q (q (w 0x289e0928a268ae7 0x1c8a38bc1250e2d 0x4946844723824a 0x231e09288c6985b) (w 0x2e2253c125094d 0x140c05c4a95952a 0xe0e2de83828a07 0xdaa4e3c9c70171)) (q (w 0x494220436b8b7a 0x242e48580b88883 0x2672426c5bd1099 0x26ec05c499d824a) (w 0x2e965d280b89377 0x29a247bc5bd11ed 0x89405c4a69824a 0x2d0e0928b42844b))) (q (q (w 0x2e22fac5f50171 0x4940c047858f0a 0x23fe2de88fe8303 0x2812456c1251159) (w 0x9ac05c4a05824a 0x279e09289e684d7 0x2e2158c2b10171 0x4945174b9b9736)) (q (w 0x287e0928a1e945f 0x2e2570cae10171 0xe9405c45f18be2 0x2b605680b8874b) (w 0x28a2013c0270171 0x4944f54a29824a 0x2ee65dc80b893d7 0x2e22dec5bd115d)))) (q (q (q (w 0x322405c44d589aa 0x9e60928278915f 0x2e24c6c98d0171 0x325405c4a119422) (w 0x309661280b89867 0x30ea61ec1251879 0x4945e44c3b824a 0x105e20b80b89793)) (q (w 0x2e21fac12507e9 0x49415b41c38386 0x49609284be856f 0x2e225fc5310171) (w 0x1f0c05c453193aa 0x2e613880b88f87 0xc44181820706a1 0xb0c15f82a30cb6))) (q (q (w 0x235a138c6690dae 0xb140c0430398c6 0x91c121800a93ab 0x18f42d48602848f) (w 0x145c62846038c7e 0x12944644c51956e 0xc543184c57917a 0x317e21a89dc98b7)) (q (w 0x318e42982690705 0x1fe2634c2690eed 0x1c40a84c7782b6 0x20de41b885298f3) (w 0x177c59a84ed0c61 0x32264c8898289db 0xfc687407b80f6 0xfac2fa8aa6992b))))) (q (q (q (q (w 0x20da650cba708aa 0x217241bc66f199a 0x20dc3e281610a26 0x2fbc5b1483782a6) (w 0x2dc5e04837906e 0xcde10f833696c7 0x6025b1cb6301f1 0x2f0641b886b062a)) (q (w 0x19125f7c41910c9 0x25ac12d4cad926e 0x24e431b86671967 0x106442b84c1139e) (w 0x33740bc87a1106e 0x333a65ac51310ca 0x268c3184cb7861a 0x87c2b54cbb8d9e))) (q (q (w 0x1344081875c997b 0x1cc196864902d6 0x2ebc2778829174e 0x87c5c9829f14fa) (w 0x24dc2d5873d0c7e 0x40c541416b8c8a 0x9a44e985c91507 0x260c17c85dd07d6)) (q (w 0x18fc18685631616 0x16ec552816b0b56 0xfae2d5863f043e 0x5ac1f58cbd0a21) (w 0x28f43fe8072997b 0x2f5455381030d5a 0x11d45b2829f099e 0x1b7455d8aa51606)))) (q (q (q (w 0x32f42d58333061a 0x1ab60b583eb0a22 0x2dd407e871911e1 0x84521899b00e6) (w 0x8dc267849100ce 0xa7c0d782f516ca 0xccc1868abb0356 0x8642c385410a7e)) (q (w 0x11d423c85dd0b76 0x28ac5c986dd06ea 0x87c3568cbd0b56 0x4c0b583eb0a22) (w 0xccc1968b648043 0x914579416b8d3e 0x2e120d7c1ab17a2 0xcb434f42f58756))) (q (q (w 0x3f63cf80fc865b 0x5a21f5c3130301 0x19843b687470c82 0x150615f82c30d16) (w 0x19062a08a7f0301 0x1fdc43c831313a5 0x2b542a0469f986e 0x63c0f988bf1442)) (q (w 0x28f418282c70212 0x81431383131062 0x1b5c134852302d6 0xbe452986450cd2) (w 0x1924196869f1306 0x177463146ad8042 0x7cc1868a210c76 0x21cc084883d13a6))))))) (q (q (q (q (q (q (w 0xcb42d5829f0d5a 0x1fe2084c5230042 0xcec41546ad8a2e 0xcee2d5863b0bba) (w 0x288416386ad0a81 0xcec18682190302 0x4243f087e90fea 0x260c52982f90d3e)) (q (w 0x814313852304d2 0x84196864902d6 0x19dc11c8bd08213 0x6ba10cc181121a) (w 0x18ec28885dd1702 0x1a0c17041af8b56 0xb1c64c88728677 0x1a3c55285dd0c2a))) (q (q (w 0x87c51e85bb0a9e 0x9a40d7830d0ba6 0x42432485ab053e 0xbe448a86450cd2) (w 0x42619680211306 0xb1c30a8917069d 0x6bc1818218835f 0x8414f892b1562)) (q (w 0x153c196864902d6 0x8662d5856b0b76 0x86446b81af10e9 0x5ac2d585bb0a9e) (w 0x12ac0848225065a 0x8664b1850e82d7 0x1774536421f8daa 0xaf44d3416b82d6)))) (q (q (q (w 0xc0e39e8a7c844b 0x29fc084816b0b56 0x165c31a41098b56 0xaac62782a882d7) (w 0x1446456885a865b 0x165e4bd80310201 0x174e4bf815b0e61 0x18ee4bf8165001d)) (q (w 0x20411b8bf30815 0x107c0548a8a8103 0x29c545468f93c2 0x133c02b8b711012) (w 0x247a34fc455174e 0xbd41ba46ad906e 0x147c30b859d0e7a 0x153c1b88b2285eb))) (q (q (w 0x177417a861314ca 0x245424384351542 0x1ab43928729132e 0x147c22e8869133e) (w 0x141c1fb869f00e6 0x20dc5e48868890f 0x2c12356c69f00e6 0x2e942f987298a2a)) (q (w 0x260c529844f0d5a 0x108c26084008e8f 0xaf448c440187ee 0x20dc5c7862310a6) (w 0x10041ba86ad0ac6 0x19144b586d70e8e 0x218431b886b1272 0x100634f8865090e))))) (q (q (q (q (w 0x24b2243c59d0e4d 0x21942008487133e 0x100634f88370a0e 0xbd4243856b0149) (w 0x2902052c59d0c7e 0x1d9c052886b1716 0x8ec11e86bf0d9a 0x25a433e867b0472)) (q (w 0x1e8426088530ef2 0x217c289866f0306 0x32c31b83f7106e 0x1f9c082869f00e6) (w 0x100442e8865196a 0x145e589e2814b 0x2ad455089850522 0x185c2ad8375089e))) (q (q (w 0xc7448d81e510ca 0xddc1bf88610a3e 0x29634f8073014a 0x311460787450805) (w 0x1006434885510be 0x260a201c24f17ad 0x2684286456b85f2 0x1d164dc8ae48d5b)) (q (w 0x31ac594829717c1 0x232a3a3c249048a 0x21cc4f28b47112e 0x1ff634084b48f3f) (w 0xd3a415c67911ad 0x1b5c1a64831858e 0x1b842cc48f18c8a 0x86c14545998a32)))) (q (q (q (w 0x276c52b88828517 0x304431684408dc3 0x18b6134843b13a6 0x25fa48bc9a315c9) (w 0x4cc497497b98e6 0x44c1f4499782a6 0x113c1ba43e99222 0x286446a8525153e)) (q (w 0x102a4cdc0250a9a 0x11c4cb49a187be 0x15c0994997809e 0xfa445e404d809a) (w 0x27860bc804c934f 0x33ba1e3c3c71271 0x59c43e49e582ea 0x5e458b814a94af))) (q (q (w 0x24e4333841902a6 0x26a407180bd0a26 0x13ac4ed818094cb 0x3d44e482e10a1e) (w 0x1884363829d057a 0x18742dc8237159e 0xac071894b0026 0x258c05880e7004a)) (q (w 0xfdc32286d71272 0xa7417786f2853b 0x27bc071840b0996 0x11841b8843308ee) (w 0xb401288d514ca 0xa764d480ab01ce 0x15a40d5820100f1 0xa7420e80130c3a)))))) (q (q (q (q (q (w 0x286423089ef06e2 0x2ac073802d004a 0x200c58b40799352 0x2be460980f501e6) (w 0x252c00180e3017a 0x10445d783af171e 0x38c03c844f06ea 0x102c26588d514ca)) (q (w 0x2ac0738025005a 0x2eac48040799352 0x1c3c62e848881e7 0x2f4039829d9272) (w 0x2f2444042e1886a 0x2ebc17042ef90ea 0x299403c89a9089e 0x1474040801285c3))) (q (q (w 0x243417744eb8c72 0x24a410082370472 0x20628e80808403 0xc3400e81390dc1) (w 0xac04082011252 0x4c012802d0816 0x27bc23b89fb09d6 0xac03982e108c2)) (q (w 0xb420584cb1432 0x26a405580e7004a 0x206532894b00f2 0x80625286ad0911) (w 0xa72040ccb10101 0x2f403c8081083a 0x26a45328073086a 0x39c016802b1336)))) (q (q (q (w 0x244203cc9a90156 0x24dc05e851302a6 0x10cc03c8645118a 0x1e422f837306e2) (w 0x129433c40818156 0x264439284890a1e 0x220214ec67f0cf6 0xa7410082e19226)) (q (w 0x16e42c182368403 0x269c100861d15ee 0xcfc205894b076a 0x94016802b017a) (w 0x106403984350026 0x117c23a80811456 0x2ac073807908ca 0xc4d040819352))) (q (q (w 0x39c0408025005a 0x1e422f83731352 0x1d5c24440818156 0x23843d34201894a) (w 0x1364088810d105e 0x2f3c26184c9094a 0x24e4387872b0912 0x102c1da8011017a)) (q (w 0x39c0398025005a 0x119426a84351352 0x165a14ec0ab00f2 0x21ca219c9cd1242) (w 0x80646488bd0402 0x10cc100829d11a5 0x11d423b80bd09aa 0xc22f837307be))))) (q (q (q (q (w 0x1074012802d0816 0x119407180810836 0x2ac073807300f2 0x23ea071c4351352) (w 0x234c46288f90a16 0xc740718a7700e6 0xac001840b07be 0xdc42328025005a)) (q (w 0x107422f847506e6 0x39c03c80810836 0x1042016c9a90156 0x2b8a03cc02d0896) (w 0x1fc040c8190c76 0x1e400980ab017a 0x202071c02d01b2 0x364071840b07ae))) (q (q (w 0xb424780ab017a 0x15fc31c408180f2 0x2c62100c5cd01c7 0xa7638c82370472) (w 0x2114355828d097d 0xa745f9822d03e2 0xcfc17b8201176e 0x7c62258baf1382)) (q (w 0x205c45f806b1349 0x315426d84e91112 0x24b423780bb0cce 0x2ee495893915f2) (w 0x2b6405e89e703e2 0x102c015802300f2 0x23541ba83af0742 0xb4225848f004a)))) (q (q (q (w 0x26a404080e10026 0x309c27c40798156 0x62c40189f5134e 0x10d405e8121067e) (w 0xed4070800315b2 0x4c055884d1456 0x384012840b13f6 0x11dc1b980ab1352)) (q (w 0xb42478079160e 0x5de0bb81328103 0x21c44bf819d12f9 0x21c4009418b8026) (w 0x62e0c5881903e3 0x102c027804702ed 0x252c586863b07ae 0x62c51589fa808f))) (q (q (w 0x2f404080d9008e 0x2c1c23b80ab109a 0x11e016848f00f2 0x3292027ca2b0e59) (w 0x2064027897d09b6 0x10d405e80d912fe 0xb403c80ab109a 0x20605e83e8809f)) (q (w 0x22f4009833f0f3d 0x10d405e808110b6 0x9420583b500f2 0x2ac4d4804f01c2) (w 0x27ca040c02d091e 0x24b2071c62f01c6 0x2b8a0bbc8bd1786 0x2040718177017a))))))))) (q (q (q (q (q (q (q (q (w 0x384012841d0816 0x2ac42689a9009e 0xb42478079160e 0x192027c2b5008e) (w 0x248431e8355065e 0x3843438023004a 0x2dfc639402382a6 0x8c06c897f0ba6)) (q (w 0x36420e881c8047 0x2134023804f0046 0x2ac4d4802d00f2 0x19608989d28047) (w 0x472040c1610f9d 0x2fb40a98065061a 0x2ac01184770102 0x2c1c02789a9106e))) (q (q (w 0x1960168079091e 0x44c51e89750991 0x22f44df811d061a 0x9420583b500ca) (w 0x54c41b802301c2 0x26a40558435009e 0x123c03c8b0708ee 0x123c02386a5005a)) (q (w 0x66c2c64023805a 0xf4c01281f1032e 0x123c05580231432 0x145c5184023805a) (w 0x943a188090d96 0x102c023c0ab086a 0xad44f9898305f2 0x8c22a85251352)))) (q (q (q (w 0x123c52f802d091e 0x2ab457c404f805a 0xbe441b8863104a 0x196572874b1306) (w 0x1e64c182f91461 0x188c43d82bd18cd 0x1f5c25b88f3067e 0x1f5452c8c168103)) (q (w 0x1ba448f80810a2e 0x2f406c8ad900f2 0x191435b89250e4a 0x8da040c52513e6) (w 0x6940d3833f04ba 0xebc0328081032e 0x260c17c80470026 0xed40558435017a))) (q (q (w 0x27cc22483cb06ea 0x149402783d5056a 0xb422a89a90046 0x10440168449175e) (w 0x225a023c02d0892 0xfa44648873058e 0x1961f488ca809f 0x13c040c3e910b5)) (q (w 0xcfc31c894b00ca 0x2ef42da86fb076a 0x107429285451426 0x1961638c66809f) (w 0x2041f488c910e6 0xed419f8ac70103 0x73c0e686fb1656 0x13e428841d009e))))) (q (q (q (q (w 0x73a071cc2715f1 0xcfc54441779426 0x15c4f2817701c6 0x13c4fd80770816) (w 0x2f4428802b01c2 0x2ac42689a9086a 0x2c1c23b80230a4a 0xae023802d091e)) (q (w 0x1360a9804d1511 0x20430e85b914ed 0x8dc19f83b5009a 0x4c03f86fb00b2) (w 0x21345908435017a 0x123c58384770156 0xb401589f3008e 0x13e4d480230a4a))) (q (q (w 0x1d0c365851700f1 0x13c1ef8aef1012 0x2c1c1b980ab086a 0xac4f98047091e) (w 0x26a40118525005a 0xe8426a80ba8057 0xcfc1ba89a70102 0x4c37d88d5076a)) (q (w 0x104421a89cf00ce 0xac02380bd0896 0x13e4d4802d091e 0x112c2088cb11295) (w 0xae027802d0056 0x13e31d80d915b1 0x13c4e780670f25 0x11c24780ab017a)))) (q (q (q (w 0x13e016802b0046 0x13c009807d0f25 0x123c01180470056 0x1b643984023805a) (w 0x273c0b18157101a 0x19c012807d001e 0x3e01180ab017a 0x123c0078c8d0f25)) (q (w 0x3e0098023005a 0x65c0cd84070b19 0xae00780ab004a 0x203450781531761) (w 0x29dc28986450026 0x6a4137880915fe 0x3840cb81a5034e 0x10644d480ab017a))) (q (q (w 0x8c08f84750826 0xc345024047805a 0x8e460a822b0c7a 0x13e291833f046e) (w 0xc3413489ad182d 0x61c38c8bef0272 0x7ec0318513067e 0x106c53b804f03e6)) (q (w 0x11d423b84130832 0x25e2027c11f0896 0x6b40f482f30c42 0x27cc2c1833f046e) (w 0x2864090804f0a96 0x106420d88d50816 0x364009811f08ea 0xad4007802b008e)))))) (q (q (q (q (q (w 0x123c4d480ab017a 0x102a007c023005a 0xae4cb892f13c2 0x144c07a86210101) (w 0x11dc23a8aff0056 0x32341da841b023e 0xc07080130df6 0xb42478023001e)) (q (w 0x2ac21a80bd1352 0x8e3c78276801f 0x167a015cb250125 0x2b4c223402d8576) (w 0x1c6c1e38469013e 0x2be401d807106fe 0x242455e4047939e 0x13e0ac80d30ece))) (q (q (w 0x15e53d800f150d 0xd7c49c896b07f5 0x18e442805986c2 0x49c03bc2fd0d65) (w 0xd3a03cc2c516f6 0x222c0b3875d05fa 0x13c35987eb16ee 0x13e43680790f92)) (q (w 0xaf41638c6b1129 0x1b5c49b86b7009e 0x21b406986c30e22 0x15c443404f9962) (w 0x2c4a027c063009e 0x18e18a891912b6 0x6ba03cccb71061 0x333c2a7830d010a)))) (q (q (q (w 0x28c203ec59d0b76 0x13ba040c36306ca 0xd8450e4085947e 0x1154499409f86c6) (w 0x22246198bae81c3 0x2f3c38489b9013e 0xfea071c88701a6 0x34c5e7870d12ca)) (q (w 0x2214443836106be 0xfec44240e381c6 0x1cac04f888901c2 0xd7c55b89651272) (w 0x2ada04fc0e306c2 0x15ac04040e18cca 0x17cc3104081813e 0x294c5388536813f))) (q (q (w 0xd7c16388951306 0xaf4027888d06ca 0x38c0b9835281c7 0x16ec11c86450dae) (w 0x1064445841d0f4a 0x260c52985370a9e 0x1d342bb858f06be 0x2044478365156e)) (q (w 0x22141b0804f111a 0x934436405980b2 0x153c2c785bb00b2 0x294c3a685370aee) (w 0xd841af8983156e 0x2234040888f06ca 0x13e448883b009e 0x20ec027834110a9))))) (q (q (q (q (w 0x1662278ba4809f 0x2061e78abf099d 0x2ad42e8878d01dd 0x38e48d851f06e2) (w 0x3be18e81c50025 0x25b41f683af06e9 0x278c48d831d0466 0x2e92090c0ef0a3e)) (q (w 0x1e344bc812788a6 0x7940ca83db023e 0x2614071845e82b3 0xfbc1f681590012) (w 0x278c48d831d0466 0x26a409080ef0a3e 0x147c1f68a6081c7 0x2c6c31040ef81c6))) (q (q (w 0x2c8a090c0ef0be6 0x15b4017819507ae 0x147c2d981ab17ee 0xf6c001839a82b3) (w 0x114c22581590832 0x38c1f683ef1366 0x48428f80ef06e2 0x15743c585ec82e7)) (q (w 0x3bc55a8b1d0522 0x4840b9851f0baa 0x2fdc15c898482ef 0x16cc0ac81ab092a) (w 0xfb41f789b302ee 0x3bc55a837101c6 0x4860b981210a3e 0x240b9c40507b5)))) (q (q (q (w 0x38c1f683ef0242 0x2aac19a41218a3e 0x1e3c2898357080a 0x28842d285f70c7a) (w 0xfbc0778ab50242 0x3be071851f1366 0x33740c285f71509 0x1e3c1d5843106ea)) (q (w 0x7f437c41218a26 0x17dc5508453032e 0x4841cb838d06ea 0x38c2d1859d01de) (w 0x48455a8a608243 0x486071851f0b46 0x1cf40bbc11f16d9 0x5da090c51f0242))) (q (q (w 0x101409441778a3e 0x147c5a4817706e6 0x25b43e140e381c6 0xdc41b987e50832) (w 0x38c2c081210a3e 0x17ec071417781de 0x29f43f2418582ee 0x38c2c0812106de)) (q (w 0x38e0c2817701de 0x3be03781110299 0x4460a58909069d 0x48629b8b310b95) (w 0x5de0a6890906a5 0xad455f855b0a95 0x61657883990b7e 0x62e59c83d3192d))))))) (q (q (q (q (q (q (w 0x52a0d2c94306e9 0x128c05d41a79546 0x44c0d340bb925a 0xe4c3be8072834f) (w 0x147c30541a986ee 0x73e66e87ba838b 0x23e20f2c51f1925 0x23ec43e8865149e)) (q (w 0x7c64578ae683d3 0x7c41f681fd0025 0x6ac0ff41fb8a3e 0x2d9c13982330392) (w 0x116413a8c250bb6 0xfb40f281fb032e 0x259a0e4c51f03e2 0x128c01d810d0032))) (q (q (w 0x1ec4e78af9078e 0x21f2086c04f0876 0x74c432834d067a 0x16443158981036a) (w 0x8fc4d241f18b26 0x15dc1fc83b902a2 0x209c46e85e503e2 0x13c140801f0a2e)) (q (w 0x7c2d788fa803f 0x3c5ad85cb1146 0x124424c8435017a 0xeb415e8ba10a6e) (w 0x18841b783a10a9e 0x23bc28b8a770c3a 0x2b943b0874b11ce 0x24dc36b898314a6)))) (q (q (q (w 0xe8c309401f8c8a 0x207a0f8c5510a6e 0x7ee0c681930a7a 0x27c20fec4a50a19) (w 0xe8c1fa41ff9276 0x52a100c04f0646 0x10da126c2ab1332 0x26a4432425d952e)) (q (w 0x21f449f818084df 0x21f449f835a84eb 0x275c67e4277867e 0x199c132820703b6) (w 0x1cec1e682750f82 0x2374413893915f2 0x21f45d4893f0ff6 0x34c57c4281809e))) (q (q (w 0xa7633787b48523 0x2f1c0ad815711a6 0xa8c39d41578ff6 0x219449f8af904ea) (w 0x40c65880130682 0x133c13ac11702ae 0x4a179c45b0573 0x1972125c35d0496)) (q (w 0x1acc1578227036e 0xa02113c04f01a6 0x152447342f7962e 0xabc28b81b3075e) (w 0x1d8433183770b96 0x34c5728983078e 0x23bc22b88b5086a 0xbcc13a8bf10a4a))))) (q (q (q (q (w 0x11441e5837515f6 0xd361348864865f 0x1344179832f0682 0x9d4267801304ea) (w 0x30c0af8896865f 0x35c24a4355858a 0xd7628b88ee86af 0x1342045c08b16c5)) (q (w 0x4cc111808b003a 0x760598179026a 0x144c523818310f9 0x55c55e867d0d7e) (w 0x1a4400e408b8ff6 0xdea00ec2750116 0x5ec43e87b500da 0x9a4451851302fa))) (q (q (w 0x9dc009408b90ca 0x743ec808b162e 0x26a4432826901a6 0x7645a82f3065e) (w 0x6ec1bf82a51255 0x197432f86990dfa 0x273c0878071125a 0x13c49c896b15f2)) (q (w 0x4d6658887c8117 0x754045817b82ce 0x260c3bb8663055e 0x228c46e8827012a) (w 0x9a4197801d11a6 0x9bc45a80d305e6 0x7422b82b8803b 0x136c10f8918803b)))) (q (q (q (w 0x87e06b87968307 0x30f41ad4223916a 0x26a443282c50fc6 0x5e40be87d910fa) (w 0x5f600e851302a6 0x93213ac7611449 0x28f213bc7e304d2 0x5f44a4833f127e)) (q (w 0x52c33e86bf003a 0x4c00e817d1292 0x191a0abc17d02ae 0x2bfc14042b98cde) (w 0x191c00e8949012a 0x256137817d02ae 0x144c0a9829110c9 0x252411180130682))) (q (q (w 0x25604a801d02fa 0x2be2088c0d30221 0x300a0abc8650c8e 0x55a111c3bd16d2) (w 0x252404a8bc71352 0x44204ac17d003a 0x44643e88651446 0x234c0bd82911169)) (q (w 0x55e4d48865012a 0x59c0bec0d31245 0x2e22140c86510fa 0x254469892308b2) (w 0x87c0ab429182ae 0x25446981610fb2 0xd5c48742918522 0x55c22c80950522)))))) (q (q (q (q (q (w 0x58426d84f88523 0x35c32687d911f6 0x231424a80bd0152 0x55c22c809511a6) (w 0x196204ac291003a 0x13c00040a9809e 0x55e027865c8003 0x139a148c04f0cbd)) (q (w 0x13c1b642f3809e 0xd6e027870286af 0x1b921afc04f1349 0x13c3294361809e) (w 0xd96027865686c7 0x17aa190c04f0641 0x13c24f436d809e 0xe36027896e86f7))) (q (q (w 0x311a1c9c04f1889 0x13c13d4397809e 0x8fe027823e84f7 0x1bda1cdc04f0b35) (w 0x13c31443a1809e 0xee602785ce875b 0x1bf21ebc04f0971 0x13c33843db809e)) (q (w 0x9e6027827887bf 0xc8a035c04f00d5 0x13c2584323809e 0xfe602784ec87d3) (w 0x289a023c04f008d 0x574497404f82b6 0xf320aec94b02b7 0x212c31f4407820a)))) (q (q (q (w 0x133422489891476 0x26a402a833f0232 0x1fc00183d514aa 0x20dc42f83a08867) (w 0x644132826d10c6 0x7340e8873b13a6 0x274c42941d18006 0x8e4223c90d086f)) (q (w 0x6840e8823708a3 0x10cc37081030a46 0x26a402a833f14b6 0x46403f83d514aa) (w 0xf5426883d5174e 0x18dc256899483a3 0x8a2229ca790867 0x15841e4800b08a2))) (q (q (w 0xce42d681870222 0x14942d785130dc2 0x1034266844f13de 0x2420c841b023e) (w 0x7441cf89a900e6 0x40c1ea800300fe 0xcfc52d804900aa 0x113c4dd40498232)) (q (w 0x34c4c9875c823f 0x133421a88650453 0x26a403986fb06ee 0x296c08183d503a2) (w 0x133219cc33f0232 0x2ebc08f83c9968a 0x7441cf86fb0672 0x47e1ea800300fe))))) (q (q (q (q (w 0x27dc1f8836b0e4d 0x1fc483811f04fa 0x114a08fc1d107aa 0xcd40d589ff006e) (w 0x26242088a3b0c7e 0xde03980e7120e 0xde01b837301c9 0xa4c072c0fb0865)) (q (w 0x11d423b863d150a 0xdc20e8baf0312 0x1fc37d8377099a 0x24073810307aa) (w 0x46419f8a5b0006 0x744039811f0092 0x7ac07d40379352 0x1cc21984771922))) (q (q (w 0x10745d782dd0312 0x1fc37d8377120e 0x24073810307aa 0x47c0248a5b0006) (w 0xcfc08c89a903a2 0x12437081108093 0x744039811f006e 0xcfc52d81031352)) (q (w 0x24407240378232 0x11dc14981ad0836 0x16cc266863d150a 0x254c2db82210c3a) (w 0x8541f88989046e 0x6842c583ef0a7e 0xddc19f8a5b006e 0x1fc1cf80730df6)))) (q (q (q (w 0x46402a810307aa 0x26a4001800901ce 0xe1ea84d103a2 0x218c43d8a4f11e5) (w 0xc009403791ea 0xc6298c588007 0x1263b780030336 0x20cc47183a111e9)) (q (w 0x128c24e82f280ff 0x2594495870b054a 0x2464928725156e 0xe12070c0e11741) (w 0x9ec32d40e58782 0x209c46e830f0223 0xc140208306823f 0x234c59787d88313))) (q (q (w 0x2ea4409816702be 0xc439641a190fa 0x5d407d80ff0166 0x1cec1518af8835b) (w 0x2ea40a1835083a3 0x50e43e893f162e 0xc4433282f90a81 0x2adc4c180f70a2e)) (q (w 0x23bc55c8741121a 0x9da0f5c82711ba 0xf8210ac2c50186 0x9dc3e680bd150e) (w 0x257a149c7e304d2 0x20f44568311007a 0xafc16182690e76 0x7dc3db83ac854b)))))))) (q (q (q (q (q (q (q (w 0x20f445686cd0d6e 0x7ac183c9250c8a 0x23bc41388dd11ce 0x228c18383b88673) (w 0x209c46e833900ae 0xc440c0430791de 0x9dc06788c5060e 0x9a43f187cd07c2)) (q (w 0xcfe3f189d2860f 0xe403481ad0f69 0x5340a580bd04f6 0x196c0d6ccad104e) (w 0x209c46e82bd0586 0xc3c10a87d90fc6 0xcfc1a2893f0622 0x196c3f181ac868b))) (q (q (w 0x6b649f88dd104e 0x4f4183cb09060d 0x6b417482f1142a 0xc5447d893f061a) (w 0x85409e41ad90fa 0xc5447d81ad0fb2 0x196a0d6c30d10fa 0xf4c024435186c6)) (q (w 0xe7e28f8984870b 0x2f121e0c1671105 0x26a441b43d5849e 0x10ce08b84d2881b) (w 0x2ca43af860117c1 0x141c277894a88a3 0xc244ba810688a7 0xdfc1fe8938820f)))) (q (q (q (w 0x1166061824c87fb 0x117e63582971651 0xf7a165c2cb08b1 0x9a41654459807a) (w 0x28f44ab88308597 0x13dc13d832288c3 0x238c333896301de 0x862232c4db1066)) (q (w 0xcc4301421989ba 0xffc1f1892a88d3 0x21ca1f1c93912d6 0xd9406a44898226) (w 0x127e26d874881ab 0x9ec49684af06bd 0x12b649c866701de 0xc3c18881d30ae1))) (q (q (w 0x12c64188ab9129a 0x90612182411295 0x90e06c80310529 0x2b2214ac0b706e9) (w 0x90400944b988ae 0x12fe1f980928483 0x572261cc71119d 0x33740aa44cb9962)) (q (w 0x32c426580310d0e 0x79c120800682ab 0xdd425f824301fe 0x3e405b8c9d1286) (w 0x2a24343815501b2 0x8ac0a98cb11296 0x3e622b843281b3 0x36407c8bcd12f5))))) (q (q (q (q (w 0x2a2207cccb11512 0x23620aaccb1173e 0x91c00941e78782 0xdd401a80930487) (w 0x14c1e880b5016e 0x5544bd805d009a 0x2a2434380d902a6 0x13607c8cb11296)) (q (w 0x279409b80b5066d 0x8ac026405380ba 0x3e661389d2809b 0x4de4e9834918d1) (w 0xdcc1f984c508c5 0xccc198800a82ab 0x172458887688667 0x72421a82690bbe))) (q (q (w 0xc5415b4337892a 0xcdc06b848f073e 0x20dc0268ca90d0e 0x114215bccb103ce) (w 0xfc41ba842d0b42 0x13bc05b89e4866f 0x14407888928783 0x10b437889e500a6)) (q (w 0x54c5b687730782 0x252c544805d0d0e 0x35c247897b073e 0x26a415b8755066e) (w 0xeac06c839d009a 0x1461158cb10d0e 0x14e0aa80af08c5 0x7245a2842d06e6)))) (q (q (q (w 0xadc3aa8051092a 0xe74544868702a6 0x1344d483ab01b2 0x329a028c22b1962) (w 0x134654805107ea 0xddc658822b1836 0x72c6058b6c80a3 0x2be42c83371612)) (q (w 0x2c0c1a183d50909 0x2bc5b6851f0a7e 0x306c1bb83f5194e 0xeac06c839d1952) (w 0x32c43438a891296 0x10b2057c04d0456 0x329c05783f10b3a 0x306c1bb89a907ea))) (q (q (w 0x144658804d1952 0x1242028c22b0756 0x239409b40af8896 0x2bc0a98499017a) (w 0x20dc27780af816e 0x2a2402e8687128e 0x31a20aaccb11296 0x33ac47842b7817a)) (q (w 0x4cc18689e900aa 0x90c0154337823a 0x54c19b80b501e2 0x252c544805d0d0e) (w 0x1d5416382ad0366 0x191435b8837017a 0x23c61c874e8057 0x26cc653408f848e)))))) (q (q (q (q (q (w 0x132411b83bd039a 0x4cc1f8810300aa 0xcc01a80f1085a 0x54c03a808f0126) (w 0x2a2402e8c1b0d0e 0x1cac01580131296 0x1a1c4a38ca91272 0x126406c897b02aa)) (q (w 0x8ac2488b07086a 0x2bc02680511962 0x2a2406c897b00ba 0x1444a388371296) (w 0xae658822b0d0e 0x14401580d70931 0xae658822b0d0e 0x21f2028c839086d))) (q (q (w 0x8ac015894b09de 0x36c21b40759962 0x1a1c54d8435092a 0x964449408f9962) (w 0x136c0f383330066 0x4cc18689e9011e 0x32a43438153023a 0x174026848910ea)) (q (w 0x252c54480d912f6 0x2dc39c87451962 0x1766588a890d0e 0x2b5c18685dd09e5) (w 0x112c39c811d03ce 0x2dc216805d1666 0x21d403a837106e6 0x1a1c5448ca90056)))) (q (q (q (w 0x13465881530456 0x1360bd88d28057 0xac658894b083a 0x1d620d815a80bb) (w 0xae658802b00ba 0x21d202ec00f0921 0x177c24f8631062a 0x2be3308360811f)) (q (w 0x39a059c0b30201 0x24c05980ff004a 0x954019802b067a 0xcac1938c1905d6) (w 0x402012c15318de 0xbac01980250262 0x54c193832b1832 0xb94125402598de))) (q (q (w 0x5fc0a980611832 0x4ea030cc6f004a 0x96012806102a6 0x9405b84ef11dd) (w 0x940b087d6804b 0x940b287b2804b 0x26d42a1402598ee 0x55c176406195f2)) (q (w 0x2b8c5e984ac8167 0xd5a05ac9250e4a 0x1ae435d831b02d6 0xa1431940b785ae) (w 0x159205bc0b70506 0x35e21c85e5093a 0x13a406cc3db123d 0x3c6038837a81b7))))) (q (q (q (q (w 0x240a08ec0bd1515 0x4ce5dc813186e2 0x17742ef863d11e9 0x28dc29985188277) (w 0xd6c39b84d90aaa 0x5560d186610dda 0x55413186df0555 0x208c09d861503ba)) (q (w 0x1d84492877511b6 0x12cc32286b715ca 0xc3425288b3095e 0x287c0c0892b041e) (w 0x1b3414f8cb110f6 0x24c209dc60d124a 0xf1200cc0170032 0x10c2b9415586ce))) (q (q (w 0x9a415740438082 0x32c241832082b7 0x205c02388c082c3 0x5ae1ad873482cb) (w 0x21d20bdc31513a9 0x147c5d1417f8c36 0x90e0898922839b 0xd8a021c0430299)) (q (w 0x55c34c42478a02 0x44c45e424b8376 0x98e1a3895a84ab 0x43c6164283982e) (w 0x6ec34a836500de 0x9a460b82af0592 0x19d20ddc6450d6e 0xc443a842ab85d2)))) (q (q (q (w 0x3440ab83630346 0x1b5c49b8713029e 0x1434085810f0e5e 0x217c26087a10ef6) (w 0x56a164c857100e 0x1a343d8415b81a6 0x130414d42d790c2 0x6d43d7808a85cb)) (q (w 0xb94069815b05b6 0x1adc52981fb05ae 0x260c085866712d6 0xb5e5a189390c8a) (w 0xb6e06982830771 0xa42172c0d3187d 0x263c1ed80cb01a2 0x91a175c92d021a))) (q (q (w 0x120419180cb01a2 0xb84479882f0876 0xf8425184a518ae 0x1d841a688f6848f) (w 0x1b3403142e195ca 0x18e57286bf124a 0xbb64658bb510d5 0xc86431837910b5)) (q (w 0x32d442d88150fcd 0xc9e65a87e68647 0x2e341758c951159 0x31d449c872b10ba) (w 0xbae21d8ae50ec2 0x34c3ae810d04a9 0x1d842de8c7505d6 0x10ec49c8ae50cce))))))) (q (q (q (q (q (w 0x1c5a6410d80e6 0xbae3ae86a2800f 0x22ac42e804f0fcd 0x309c1f08af901a6) (w 0x1b544b1850c8657 0xcc45ed4333949e 0xb2443443318bf2 0xb261f08853133e)) (q (w 0xb245ba8bc909c5 0xcde1f089390cce 0x2dd219ec4730f71 0xcdc18f886909c6) (w 0x191436b89390cce 0xcde1f082ef07c2 0x29606980a510ad 0xcb2199c4a50665))) (q (q (w 0x5841ed435b8bde 0xf8c496896b02c3 0x201c42f84c10f2a 0xa4439b436781a6) (w 0x13c42d43798a36 0x12c43ff404f8fce 0x137413487e10fea 0x1adc36b892b1562)) (q (w 0xc4c230439d8c8a 0xe7443988c90fe2 0x1de41a0833b009e 0x191400986670dae) (w 0xe766138a891272 0x1fe2027c04f10b9 0x135c26e844513ba 0xcec000892b0e02)))) (q (q (q (w 0x199c36b8c2b01de 0x33c06489b90e96 0x1e4449c864501a6 0x13c6138a8915f2) (w 0xcac05e81c88757 0x20c21e0cc2715f2 0x23243f886d70626 0xf041d5864510e6)) (q (w 0x26a41ce8a89009e 0x192451d8c0a809f 0xe762ce8ba30d12 0xeae496827b0401) (w 0x3bc470886911e6 0x12521e0c9390cce 0x236a1e8c86318be 0x12b43a985270446))) (q (q (w 0x13dc1e8822384f6 0x258c5e9892b0782 0x2f449c866701de 0x12c21eacc2b15f2) (w 0x235c42e83f184d2 0xf841ea88cd10ea 0x1de41ce82eb1856 0x26e41fb86270226)) (q (w 0x24e433387910e96 0xd0432286b70dae 0x119443543d5809e 0x2be4495882b09b6) (w 0x293c46c43f39272 0x21d446b83f590ba 0xf541f9c11307e6 0xf561a086450dae))))) (q (w 0x31a4258825b1155 0x232442d82c704d2 0xf5440b88bf10e6 0x24e44b586670682) (w 0x96e32286b70dae 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(1,14698537099),(3,571996610354788217590283305126),(5,98967590600843),(6,981883686357368922),(7,14161666199),(9,174),(12,517972787932028935),(14,16107921555),(15,75264635363111205252817011),(16,1139543211574140983),(17,139100436193426),(18,128649974784033),(19,8670956108524597166144),(20,13892722831),(21,1761313),(22,132506923581645),(27,792357796619918106011519238176),(33,10552019549200209526795),(34,34760528465067011962683442),(35,282281462117727569246540791830),(36,1058466322848497798),(38,16107962401),(39,74961924220795238829228111),(40,864754354669191194),(41,539805937982314700202786889843),(43,15503909071),(44,1121520566727778418),(46,118211393142935),(47,123709487775768),(48,968324503526703130),(49,37783175091530655351627808),(50,544971292730982422),(53,14352854937533304455185),(57,14362787926),(58,123708951232545),(59,11437373172406366429211),(60,792358098593123057195991621664),(61,517963990832963606),(62,626470506329796615209455378464),(63,5111746613537520756354882679816210),(64,581898015085780434982102319242),(66,1085487917055484018),(68,138554573168781),(69,16617317556468447219837452871604027410),(71,940902136786900168943178973275),(72,20605062415814132859445798329628491804),(74,131951261270042),(75,111830102944381927290249266),(78,309521584070535900715876286496),(79,136903493353586),(81,9187577553474702426318),(82,71032472504105335245168663),(84,1787947744971800582),(86,1058472916428152946),(87,247613398103517349159771635746),(88,139104932995150),(89,32038157726939636452900870),(90,2454419179369517986252726527606816),(91,4237311748844727271663978747047691322776633368),(92,1121525515335147634),(93,76170370064709453865025558),(102,616562451916671906465533198450),(106,212942008510136900825406062598),(107,37783175050991113221849110),(108,123323420558933362234458144),(109,1010265462141132823407740248096),(110,9187577559522016379086),(111,968389382498607239),(112,517972787999858726),(113,1058472921126355058),(114,1630361895557521419),(117,53199119357155448965939336),(118,1666466566462398514),(119,1288079526508888075),(120,1842015680585752591),(121,9298276029016866521177),(123,35737886392352),(124,981870488391745591),(126,70426718083504490834690182),(131,34760011924705550203699226),(132,139104395567159),(134,4543799557759349082959569777967136),(136,247604632505755320172889169930),(138,1139543212648259791),(142,120410952581143),(143,594230866152301768839679631370),(144,7505377983404543734616880419979314),(146,986352097786519594),(147,1121520566324584562),(148,8707921672962785788108),(152,8523382168583398826098),(153,75264155653179249926963314),(154,1966144),(155,4243043901167760523286),(157,4746383463504526401792493467656224),(158,139104932561010),(161,8855301932278664847408),(163,68725986705437),(164,108816532174561988472799270),(165,157232310468630),(166,157232310468622),(167,157232310435854),(168,157231907782670),(170,12175256455500754657290),(171,1823976541990764550),(172,23021416407076794149391889443272594995096633622642),(173,1396179112242372646),(174,12886081569),(176,6774572424947250035609842932269079),(178,569518308734706944349917413398),(180,921139219441970303187357696050),(181,1598832848935682120),(182,14361747479),(183,2332724718724998253256490438705158),(184,436884901674221593),(185,981896882577531018),(187,2398328957551801221134),(189,562985691240464409),(190,3579064714899308675098),(191,74961665822243224925659200),(192,35738154893344),(193,4612122917623384440864),(194,596756922334663842718372937863),(196,172627352502283),(197,9298240006267967594703),(202,91819019944070),(203,94018043199622),(204,98416089710726),(205,124804368777350),(206,563003285842427926),(207,129207314391179),(208,16107700257),(209,14905419600110310195234),(210,968390481808662663),(211,409860554258382870),(212,8523328116590300037175),(214,338961118715168938095042993845831737868320),(215,36574286156377732552253472),(216,194621209362531),(220,1324087979945549830),(221,2454456319081410992214206947934214),(222,1058466322848489614),(224,8892371075658583056529),(225,1139543211977138290),(226,76171477279255116050219122),(228,1058472920454709362),(229,136904701190297),(230,76473450479741743960539250),(231,1135030811692597264),(232,270247317414871066),(235,9150666051479267893455),(239,1612345298024603689),(241,981897982156300435),(242,1058472920454586482),(243,1135030264285593633),(244,96723363845208145460117536),(245,594281945260645031210935255072),(246,74962256302711064495333524),(247,927847086824210465),(248,113652235457531251960594505),(252,1342130966025822218),(253,1612415116274950179),(254,1585333595798167584),(255,76171514159228618041065587),(256,960673812940915499691307376719),(257,128654404575370),(262,172630640795674),(266,72543592475243582813634585),(267,98967926169768),(268,1932097572563058717),(269,1135044011469906035),(270,1058470170803470504),(271,118207768846450),(272,129206173704365),(273,270901935313715750019946203300711757057331500117319690),(274,139104931954745),(275,51509958133631061579194132508990128138),(276,3210102802481504583706),(277,1843233),(280,32947139713105627372126242),(282,1400975),(287,213857293524998),(288,123157181997089),(289,436899197539844118),(291,31608162251443157933511146419870673784527022399520),(293,30829084315358019092299782),(294,2066283061724913549334),(296,117657945169943),(298,123159932829723),(299,66526963793952),(301,41210956502042878151979499874234785824),(302,1040449724912812182),(305,777461105199692872552538366001),(309,8670956121169920614514),(311,1966134),(312,71952335094392443473864382451326074903),(313,99517816004722),(314,15385107038258567241783),(315,72543592475238635011309590),(316,53171148233302504850202539672243216390),(317,1751930493898776586),(318,139104932995279),(320,72542633546310519351861274),(321,6369444173131509922949790114914326),(324,9335174026812368273522),(325,623997044324473768516387455091),(327,6715421073485574848652),(328,1841990940500246534),(329,594281042366778001272326250528),(330,918844285683703957),(332,1139547611097522389),(333,1504258906229694478),(334,131956496080912),(338,2332739577934773689924672569999386),(339,549957784193497929607120731413282958934050),(341,9187293788211378331798),(344,9187564045424867795058),(346,116009685147786),(347,83020845875255),(348,123704789360663),(349,1085496717980852429),(352,123617129618052973334986786),(356,337597330710398677912906569484679072088096),(357,4464630010033576558617),(362,614054529363309102598229131288),(363,4665464295147507746907271335632928),(364,6752323570481717518472),(365,427446162770274953534699708484762460241952),(366,128657559011467),(367,9187564045425672847533),(368,72544183289052021977956467),(370,4243161012903638130720),(371,1008905284121591904),(373,57494912166266088324436146942078353434),(374,86447494243343918252613664),(375,9150593972435423854624),(377,307039356319764441765379637276),(378,9335137998015349612658),(379,1080969474155110418),(380,3449203),(383,14698078355),(385,1139543212715417714),(387,42041703684796989844404367029332008992),(395,1414193508469940250),(396,9187564043226314449110),(398,1058472919313989746),(399,11806479223652350337056),(400,579421831557904821954267439158),(401,856722517306436613118012088374),(403,123707272380444),(404,66526963761184),(405,8265123247400605155360),(406,93702598165047054264844328),(407,131956093870227),(408,9335137998011993661554),(409,37783396411919996394332192),(411,41210611658984213612415352722177138720),(412,326709956828216596268502615146672152592390),(413,792356586808465619160633442336),(414,614061785427281229120410959886),(415,1080983765054357559),(418,72543592475243582948040736),(421,116010692018355),(422,131953610088499),(423,1441187618913452064),(424,247603725516224686323537100806),(425,1441187618644951072),(426,563013179702435865),(427,1805998431794724936),(428,9297978754050212732982),(429,51509653890049997393332488773183012898),(430,1080992561147732067),(431,1747451636638908488),(432,1837523629186318408),(433,1751918947952836614),(434,1769933346462318598),(435,4178627032051452552086749641441303),(436,1116992773347090489),(437,986405980031524979),(438,36272091640008665385730100),(444,34458297014635613919461382),(445,224852409802758),(446,1121523315976560841),(449,70730646814484620961644594),(450,129207314800774),(451,12027736546106405347334),(452,50031470313497),(454,299613227610234533879222730786),(457,14942425704640249831496),(459,15053106169082507141192),(461,37480722280188517554470918),(462,626470506330044366524738035869),(463,8671010161618347769970),(464,2170465433734391747183118066597906),(466,139102516641906),(468,1058470170803421322),(469,145657470359732989718231970936198095101962),(470,16616668440122389751175401861950816262),(472,1044962122311319758),(473,9298240006267967348906),(476,30226060368693591047159840),(479,9150512907648506642489),(480,337598991596143347338865185276669334913047),(482,12175256455500821782538),(483,47834259308566),(484,76171514199764863850987635),(486,4026875930),(488,856725237278850295333682536502),(491,297135835857889432578000748568),(493,15052993577442018517068),(494,70730241085246973819846771),(495,23575307942155871548686342),(496,1753174),(497,436892599731879950),(498,1639378441399263276),(500,2028481147634191950828891317288966),(501,35737886261277),(502,129207784546474),(503,1058472919582457970),(504,53175407677990016748001232130014445584),(505,53174231612702722512191360029772341280),(506,792357795734240164254403010592),(508,517249969361716922252418954640481151582236),(509,183623744045126),(510,463918595677175822),(511,183623744045070),(512,511825889608668849075781676435295168954422),(513,9187564043224904753297),(515,4026875933),(518,442401),(520,14228775057),(523,71032915262005098922950770),(527,1017933926738837618),(528,1085491218139840528),(530,32947139636544433706827810),(531,9335137998014275821766),(542,104584702257691367991533587),(544,63779392602162),(545,12470404365078758055954),(546,12470512451469814947858),(547,58035154474291976380612634),(551,120410819158130),(552,9187564043225441599641),(553,1085484071314530337),(554,120410953375858),(556,23575640055607891937320966),(557,120410684416114),(558,9187564043226314358990),(559,136905372786869),(560,36574249087246450550898714),(564,1139543210299138205),(568,1139539913509396685),(575,14362001441),(579,1139547611097555058),(580,119859652853787),(581,846853145309220564801958363154),(582,1540278906820018198),(585,118211392749703),(589,8523382168583599734931),(592,70730425570698806728327200),(595,106394770266968805148909600),(597,16174686381),(600,53175407677985481984860553365887909904),(602,9187523489386238115992),(604,8670956121173276205203),(608,927841588460568591),(609,1035951072483262497),(611,1558296054712582170),(612,1558295504352788506),(618,16980582514),(625,1117005966950203407),(631,16174973073),(633,563013731606028348),(634,10551974509359336529975),(635,12987052816778052313120),(637,53330676514872),(638,8043708263223383293984),(639,9334597485234819104800),(640,1558304301049856011),(641,1139539363686375538),(642,1053962723623813234),(645,563016480385097815),(647,193520556802080),(648,981884777949036558),(652,194620672491619),(654,15906717873),(655,129208120270962),(656,15705358563),(657,15436898419),(658,15705333875),(664,136901345615986),(666,117279012911864392695742502),(672,33801217365467661710456948560858443338369357676578),(682,916177787583101432530488442964),(683,111829881547431942942285874),(691,76473745650164370754699433),(696,30225064172449968842620944),(697,58830449360938),(714,127008761258150),(716,4021867645710920941612),(723,8670987641972487217325),(727,1139544862251368652),(728,76171514199766513923522731),(735,127008022642823),(736,4612203982968177786906),(737,104576326593708772664172570),(742,134705409843314),(747,134155586650226),(748,134154512908402),(749,124258908258418),(753,123323642009937538569273382),(756,1711436585998581813),(760,9335174021863492206706),(761,136905641074802),(762,129207314866290),(763,139104664330354),(770,3209985700644520198158),(771,9150688560678224183411),(772,1135041810433212531),(777,1693419988130267224),(778,1693419988130267192),(779,1085496717980950733),(780,13651694059682874056754),(783,1121530463808970936),(786,139104932561077),(790,4612203982418153496602),(791,1139547611030405333),(792,1711436585663037500),(793,1711436585662906428),(794,1711436585126035516),(795,117659959230487),(800,2268361310998258012579972415878424698374096960626364792864),(801,1017933924591100018),(802,432),(803,123705259122711),(804,139104395567261),(805,55010736960404951241277457),(807,2398346971950310670350),(808,37783396411922745173442592),(810,13651153631026661179442),(813,14315123789751604543522),(816,15089887040847405711394),(817,3449143),(819,3514655),(820,3547451),(821,37782916774058281973399612),(823,15100747921),(825,3481873),(827,9150404801458388541468),(828,9298276025712023183453),(829,3383583),(832,1139547611097522345),(833,9150593972441799458873),(834,1441187618443493401),(835,123158188458017),(836,9335137998015349252265),(837,14794739135668052885538),(839,1017933926738870386),(841,3186983),(843,12765628834200420999194),(845,3350823),(846,3186987),(847,986406528108871734),(851,1540347076943732791),(852,2312442299146564760276648040136722),(853,1139534962686836850),(855,3383607),(857,1396163716999209010),(859,3547447),(860,2434136759790973803798492227059736),(862,3383611),(863,3416379),(864,136905372786805),(875,3547457),(877,2028471242300489109506482273075206),(878,1139547061341495411),(880,138551351279677),(881,819754099772031030),(883,3285353),(884,8634112177563386011744),(886,3318099),(889,1121528812528042168),(890,11806898097456465788984),(895,986405980367044723),(899,1058466323318284403),(903,3514711),(905,11806461178465904492561),(906,1450155),(907,481941791085092943),(908,1116998272919207993),(909,463919145969901590),(911,12885426230),(913,986372986695770134),(916,13208990287238907355206),(917,3514715),(918,131951194357894),(921,1116972981198831736),(925,4026941466),(928,68723839205408),(931,1121528813869998255),(932,563016481593196636),(933,3416427),(936,7870367244415686452791706793541649),(938,1117015865776078881),(941,1441220604597829680),(942,1288077325875019802),(943,136905372278937),(945,8080583695188904788010),(946,465522895143708307142464802077541291606022),(947,175926222979101),(951,14698496147),(955,30790016974870),(956,1288072926284955665),(958,48384350666807),(959,68725987041312),(961,1765467132310904838),(962,139100368904306),(963,123705594667031),(964,16617195862012337906097615701350211602),(965,1044962122311000233),(968,3408064),(971,118207567519858),(974,981890282352754721),(980,1058470171138973835),(987,792375319291987964199147216928),(998,3209985700644520198170),(1005,916146359274931756155043266610),(1009,16107913243),(1015,960671696029278924051612762146),(1022,626472924403049035413115551896),(1026,32947139713105627036581922),(1028,819735405792378934),(1030,864771402066083904),(1032,120410617774219),(1038,9298240006262598221958),(1040,43432856993809),(1042,8634112154473641828406),(1044,1008919579853389968),(1046,1121523315976626377),(1048,11806461178467179749408),(1050,9298280511173198815356),(1051,12214255649),(1052,1499200),(1054,63225609928730),(1055,562977443359727638),(1056,986406529585987784),(1057,127008761233447),(1058,98967590625448),(1059,12212194965348715659298),(1060,14698602643),(1063,16644497528),(1068,139104932503705),(1075,1080992018707628235),(1087,1040455772226838663),(1099,37783174906858880702349334),(1106,10552672603038189617166),(1109,981902378725490711),(1110,6107168782),(1111,118211795402866),(1112,122105197422659802392494114),(1115,15772000427),(1116,1085466478256726161),(1117,183623744045073),(1123,563003285842878496),(1135,4612095881731364880406),(1140,1540347076943732806),(1144,35738154893360),(1150,120410953392282),(1151,94909974516711234795290650),(1154,196819561537571),(1157,1139531116543623282),(1158,35738154827808),(1162,3449209),(1163,381),(1164,1441220604597829664),(1165,1058473471284658290),(1166,4464634540575601393696),(1167,193520556769312),(1169,436897544514256918),(1170,413),(1171,1630361895557636173),(1173,6510313504),(1174,6510280736),(1176,517972787932479526),(1177,129207314825423),(1178,9150666051479267770566),(1179,3547423),(1180,428),(1182,37783211921949166198521888),(1183,131954281513021),(1184,1139547610090717298),(1186,4612231017210795745367),(1187,118210789040281),(1189,123158188392481),(1190,11437526296992653131814),(1191,1414199008578510898),(1192,14430052502),(1194,98416425255046),(1196,4612122903329129250858),(1198,1139543212648317130),(1200,8338910223695174844530),(1201,3514721),(1204,292760366004445198),(1205,3514703),(1208,74960485185570012660121622),(1209,68723839221802),(1211,2580767),(1213,8265006116423945207841),(1214,1134987379708313724),(1215,1008886590141939808),(1216,72538648572195291275821096),(1217,420),(1218,1017928976721657970),(1219,1013426477276446784),(1221,9187500967539139477657),(1222,9187564043225575850098),(1223,53332421484576),(1230,1711436585663029293),(1231,9150593984536427307062),(1233,3416445),(1236,183),(1237,1540279456911474743),(1239,2213857014314992615446),(1240,1139547610090455154),(1243,4243165518152532754454),(1244,3416411),(1246,1139547611097473208),(1248,139104932921458),(1249,981884784526180375),(1250,104581381609640746623664220),(1251,1121528813870391410),(1252,76169410996181846868574356),(1253,1085494517078286505),(1255,2147663886),(1256,12765709907790410670109),(1257,63225945579546),(1260,119860592492571),(1262,1558304301049856079),(1263,14228742344),(1267,8265123229806405353504),(1269,6510313489),(1270,2028466291749516060052333485178886),(1272,1135044010866016371),(1273,1040455773166624934),(1275,9335174029561348849864),(1276,138554573168812),(1278,3383667),(1279,1116998273120780461),(1280,986406530055766216),(1281,3039543),(1283,12765628834750780792858),(1284,8265006139514763182113),(1285,120410281820299),(1286,9150639008432972570679),(1287,74960116241692341310070841),(1288,1035946126091075698),(1290,131953476337832),(1291,129207784136843),(1292,1058466322848465038),(1293,72846488503903778604712080),(1296,1139543212648317098),(1297,1117024661869609017),(1300,70730425516595134570651674),(1301,139104597450987),(1302,129204025663563),(1303,6107398186),(1305,111830102944390724457275474),(1306,13651108582384393183287),(1307,1396179110161997862),(1308,16980082805),(1309,16980476085),(1310,1414193508939915290),(1311,120410818691186),(1312,172631714578461),(1313,10470252679),(1314,626470506219332373586554446000),(1315,172627688046621),(1316,9298276019114752237646),(1317,1058466322848080019),(1318,139104932765884),(1319,11806479223652350353440),(1320,14698102859),(1321,3449191),(1323,131954281029665),(1326,864795044385005724),(1328,14228750535),(1329,118211728728214),(1331,109416679050727388246532170),(1332,436897544514256910),(1333,8634112159971199967296),(1335,138555176853619),(1337,16710967353),(1338,616566985868164850988013240472),(1339,1121530463741853896),(1342,16175079636),(1344,75262716653999869247299648),(1345,120410079911963),(1348,123158188490785),(1349,120410952876146),(1350,129207314784410),(1351,120410953326706),(1352,16712106153),(1353,29922832695026112912244742),(1354,1121528813869736050),(1355,128107534688406),(1356,12618036865563303231567),(1357,190221686366290),(1358,34759975013195857113989146),(1359,15503794342),(1362,16980541613),(1363,1053962723422486732),(1364,2066283061724913516558),(1367,1035927976699158551),(1369,127008760782983),(1372,544971292731113504),(1374,157232310493206),(1376,139103993348269),(1377,986400482003206258),(1378,1139539913509298381),(1381,1139531116543705242),(1382,32947139636544433371283490),(1384,1121528813870399654),(1389,76171477279255118197964914),(1390,616566986089566315568715890888),(1391,136904701657257),(1392,9187537018878160076914),(1393,6107168790),(1394,416),(1396,9335174029561348923596),(1397,563016481593065532),(1398,32040223802816536584192010),(1400,14430126215),(1402,777458384895057659619990446120),(1403,1121530462801936498),(1404,2147696662),(1406,14698102867),(1408,14697521179),(1409,1139547061006008435),(1412,139103992914077),(1413,1139547610761756872),(1415,3355787290),(1417,1441220604597764128),(1418,8043744285425212391538),(1419,16107405339),(1423,9335169523211465982067),(1424,981902930159935603),(1427,1040455772629491847),(1428,136905574195431),(1430,129207314825421),(1431,123705595469969),(1433,9335020892325443477618),(1434,14020088512500852293692),(1435,190221686366282),(1437,14430027799),(1438,927847086824210493),(1439,1139534964968824946),(1440,891425031574011810672575840326),(1441,7600878292671192629274),(1442,9298280541963484291187),(1445,864790096045736000),(1447,14698561563),(1448,14698496027),(1449,792729752825061391),(1450,14429634643),(1451,16711614581),(1452,16711065657),(1453,63779392733266),(1454,139104396075189),(1455,1040451375120064627),(1456,120407060537458),(1458,12886179873),(1459,1058473471284396146),(1461,13208413748962376736809),(1463,127008760971335),(1464,120410952753266),(1465,1540294300318351379),(1466,1288077325875019790),(1467,15100780697),(1468,1121528814004502732),(1469,1441187618913443865),(1470,120410952908914),(1473,981890281547448353),(1475,1085494518957662409),(1476,14430126103),(1478,119858981683227),(1480,127008022667399),(1482,9187577554025263587538),(1483,9187537021625127215218),(1484,76473708761182573218349171),(1485,41210936229533772057357261927011115072),(1486,74962293205176722878677106),(1489,9335137998015014060238),(1491,120410953302130),(1494,130306826453197),(1495,16174973135),(1496,1072108970797933207916078432278),(1497,927847086555775009),(1498,1288079527045947424),(1499,1139539913509036205),(1500,75264155635162102235725938),(1501,1139543212648112304),(1503,1040445326933483655),(1504,1135007166018027574),(1506,1139543212648366256),(1508,66526963752992),(1509,1085496717980590253),(1512,1121528814205984944),(1513,1585320401255899168),(1514,120410617381010),(1515,1121528813870227632),(1516,554652147266809534891753209882),(1517,1139544862318485692),(1518,16980582581),(1519,139104932954293),(1520,9187564043223227007144),(1521,76471642491624498616574016),(1522,7932964726946336424000),(1523,1121524415823773900),(1524,131955691208848),(1525,1049465171444646094),(1528,129207314800794),(1530,129207784562827),(1531,9150666051479267508390),(1532,1062978719843729580),(1533,9298240006267967209642),(1534,1116991675178483832),(1535,856725237389638869256136818714),(1536,8523413693780991590574),(1538,1288149350664634390),(1539,819740354534367366),(1540,1288079524898275353),(1541,124806650757288),(1542,98967590600871),(1545,16711753912),(1547,1396179110161997846),(1549,1008919579114192929),(1550,927840490828922958),(1551,136905372401833),(1552,139104395829436),(1553,1139543211104600252),(1556,1288149350664634382),(1557,1630431714076123171),(1558,1745010702),(1559,1396163716999208998),(1560,1058470171944542382),(1561,1058466323251191922),(1562,9335137998015013822638),(1565,50032745381907),(1566,274750367286427673),(1567,4243161012903637942294),(1568,562977443359727630),(1569,8670956121173276352647),(1572,1058470171944280203),(1573,1324114368828596230),(1574,10552672637123050078222),(1576,517973337956999210),(1577,129207314800787),(1578,138553095847963),(1581,1711436585663037505),(1582,1117024664017354841),(1584,792729752825872427),(1585,70730646814520904912887872),(1586,1085496717511073962),(1587,292764765795909654),(1588,63225677144086),(1589,136905372786872),(1590,792729751214448679),(1593,7084207325725359611937),(1596,1288072925882269703),(1597,9150670557278186627245),(1598,8486466157489234174016),(1599,2454419169696856929128845819527184),(1600,864795044720509084),(1601,1010262439420710375717817466898),(1602,76171514199764862038941876),(1603,111833718681880553656836146),(1604,343),(1605,9335174029561080586447),(1607,8486488680436583743688),(1608,7859263322892843270280),(1609,127008761372807),(1613,916185044347752594079337824283),(1615,916185044938224049222161547291),(1616,120410953334898),(1617,1134986279256711183),(1619,1053965470992777249),(1620,1008926176184057889),(1621,8892393622247848026330),(1623,1085493969134739570),(1624,193),(1625,15828594562939025096721),(1626,123707273224246),(1627,139104396075069),(1628,105564860842038),(1629,1445724207648178236),(1633,14630469686),(1636,172629432959026),(1637,1040455773166362759),(1639,139104396075196),(1640,792729753094307879),(1644,9298023770806375309376),(1646,15100780689),(1649,1288072926284922897),(1652,96768433111182),(1662,157232310493198),(1669,1139547611097563281),(1672,16174686377),(1678,16174686353),(1680,1013415479005937688),(1682,1013415479542808592)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2386820 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23c4a2820d0b31 0x329c1db839d03ce 0x10ec08989dd0992 0xac23f8ca90eaa) (w 0x13c1fb852f04b6 0x1e444d189b90d7e 0x30ec1b1408f8026 0x217c431835f077a)) (q (w 0x88c49c866701de 0x24ac1e084d709ee 0x3bc615896317a6 0x199c0a6807115f2) (w 0xe94611420d9272 0x1eb44188429061a 0x83443a88d710ba 0x189c1a081130ef2))) (q (q (w 0x191436b89390cce 0x23c0e687910e96 0xfca111c01307ee 0x88c32286d70682) (w 0x299c3c542238026 0xef42ae82590026 0x1e143248ca7162a 0x57401583f7039a)) (q (w 0xab20e6c7910e96 0xd9418a88f10f06 0x142c40d88750d06 0x34c6168c7900de) (w 0x191435b8113106e 0x199c3c889b9087a 0x11fc3aa89390e1e 0x14bc1a0825b8056)))) (q (q (q (w 0xfbc1f681e286cb 0xf3412f81f312c2 0xd9400941e3929e 0x13c11181cd03ce) (w 0xe3c611404f811e 0x2f445583a50932 0xb1c4188c67061a 0x26a432286d710b6)) (q (w 0x32a40e6c8731192 0x330a047c08f009e 0x191418a86d71062 0x21cc464808f1196) (w 0x138a027c04f1952 0x1302047c8690572 0x1fd2111c0790856 0x191c52384b116ee))) (q (q (w 0xbac1f083d104d2 0x44c1fb82231856 0x4c05e834100da 0x214c15c84fc8447) (w 0x4c1a0808f0446 0x26e43a586670d6e 0x24e432286cd0d7e 0x249457188ad0f22)) (q (w 0x28f2047c04f07ee 0x22044348901062a 0x76c42f8aec8447 0x3e4517818104ca) (w 0x1afc3708cc9088e 0x1e1c65a42b98f22 0xc8416980d486cb 0x644136856f10d6))))) (q (q (q (q (w 0x332415c80f90302 0x44c57183650dc2 0x1afc456807100de 0x10ac27e40d58f22) (w 0xd0411180d501f3 0x23c3c886bf0026 0x23e02783f70226 0x23c06ac42b02b9)) (q (w 0xda43b3408f809e 0xae626087e70cde 0x70e5da81c307c1 0x70c65a82b910a5) (w 0x34c4e883268387 0x4380844505da 0x27745038c3b08d6 0xd040e18037077a))) (q (q (w 0x2b8c45680710026 0x1b5c61580ef0226 0x19144dc874b0cce 0x38c1fb87911272) (w 0x13c06a804f011e 0x1bd45bb89c2811f 0x57c5bb87ce8387 0x319a190c8730f3a)) (q (w 0xd0442d82c70386 0xc8432286d70026 0x13c04788731192 0x23e0e9835a809f) (w 0xf820e1c31508c1 0xc8605e80d30392 0x3ec01880ab01cd 0x1e442b40ab8202)))) (q (q (q (w 0x432073c86f114e 0x14bc07380570832 0x26a432286d7009e 0x74c0fb83ac81cf) (w 0x20f451b80cf0622 0x2b8c45684611572 0x229c4508857077e 0x21bc44e880f13b2)) (q (w 0x43207dc6450d6e 0x3ec20c852f00ae 0x39e02789a901ce 0x22a2080c05707c1) (w 0x21bc4538857149e 0xbb45da8322864f 0xc9c02b83e1021a 0x19144dc86670dae))) (q (q (w 0x39c4d487911272 0x29a2073c04f0a5e 0xb1c5ec410d8226 0xc8e4cf84a504d2) (w 0x1d4438983111161 0x1b5c1b2c36302ae 0x7f43d0872f00d2 0x32c068810d083a)) (q (w 0x30fc42e885f100e 0x436089832305ca 0xc8e32487851815 0xe94611895107c1) (w 0x319c18680bd01a6 0x26a442b83bf0302 0xe3e027886f01ce 0x2c545ce82730d55)))))) (q (q (q (q (q (w 0x1a245e587a9164e 0x23a2139c0570a3e 0x34c2ec870f133e 0x69c004828f0d8a) (w 0x80c02a804b0612 0xddc204823703e6 0xc3428e81bf1396 0x19241d28639162a)) (q (w 0x2ebc2fb832b08d2 0xf840898419082a 0x26a41a1827300ae 0x602025c0e7071e) (w 0x22a418a89a9077e 0x156025804f10de 0x5f443540e780ae 0x2172079c0f311b2))) (q (q (w 0x674341417d918e 0x3cc0be80d311be 0x129449140f38226 0x214c440887501a6) (w 0xf84089841901e6 0x26a402a804b01ce 0x23240fe88bc8097 0x1acc35a89630832)) (q (w 0x13c44c805707c2 0x9a443988c9058e 0x15602589a910b6 0x732073c0571155) (w 0x22f202ac0550096 0x15c1f083330832 0x26a442d80551196 0x12c44c88731192)))) (q (q (q (w 0x2ddc0f7404b809e 0x13c20e8bb31836 0x24b2025c04b02ba 0x2374027c0b50966) (w 0x12c47c8865104e 0x234c02589a91146 0x15602588c50096 0x12542188be900a5)) (q (w 0xf840bc866f16be 0x1f343ec893f017a 0xd3410a846104ee 0x26a408988651446) (w 0x12c47c804b00aa 0x2d65bb87ca80a7 0x14e02580531189 0x12c4328a230525))) (q (q (w 0x1f3a029c9a900a6 0x4da079cb83165e 0xac23f80d30226 0x23241638c6882bb) (w 0x26a441b80d302ba 0x14e029802b08fe 0x13c3e3866f10e9 0x13f449b88531812)) (q (w 0x202c43786451352 0x4020aec87310ee 0x9d2080cae301a6 0x2ed43e6867d0c22) (w 0x9a402b83e105ca 0x21cc0ae883910a6 0x14c41c415d8912 0x21d4252807a82fb))))) (q (q (q (q (w 0x34c289802b08fe 0xac23f817d106e 0x21cc440815d02a6 0x13c432405380a6) (w 0x57614e864680f7 0x22b4571886500da 0x228c46280551352 0x72462e40558096)) (q (w 0x2614190800f0486 0x12c04a88d310ca 0x147c07189a900aa 0xa020bec11300a6) (w 0x234c02b83e118ba 0x44c4d480550096 0x6fe0808868834f 0x2b8c18980cb0741))) (q (q (w 0x201c65a88630fce 0xb1c16782d110be 0xfac3f341cd8226 0xf840e68101196a) (w 0x5f40d381bf00ae 0x319a0bec9a900aa 0x232442d82c701ce 0x39e02a89a902fa)) (q (w 0x404429417d9072 0x39c439805502fa 0x39e0798ca880ab 0x25840d98005082d) (w 0x1ddc35b825f185e 0x38c28f86830c8a 0x11fc41b80d300a6 0x249a002c0550056)))) (q (q (q (w 0x1cd439084f10362 0x1bc0ab829108d6 0x30b463c89dd04b6 0x206c6538a29087a) (w 0x2d940918c1b04aa 0x24dc23f883701a6 0x24e4395870f0c8a 0x8ac01587910e96)) (q (w 0x14029852f02ce 0x39c02a81671352 0x1602a815f16ca 0x2d9c2ca829503d9) (w 0x38c46940e78a3e 0x1540b380530096 0x15cc28a85da81e7 0x14040fb83c3086a))) (q (q (w 0x5c49c872b07be 0x1adc12f8267185e 0x329c61686450eee 0x32a412a881b0d06) (w 0x20dc069816302ce 0x3cc03a802b08fe 0x15400283f71352 0x12c43e400580a6)) (q (w 0x13a42874005800a 0x28ac23a84ce8097 0x14e36e8bbb06ea 0x201202ac5190aa9) (w 0x1b343188633063e 0x3ce33e867b1346 0x91407b8b5d141d 0x286c11c89a90d12))))))) (q (q (q (q (q (q (w 0x40600986dd0b3a 0x12c336820b00b5 0x258c13d8305010e 0x1b5408786bd0ce6) (w 0xcf432786cd0da6 0x9a44b483151626 0x21a43dc84e31202 0x2ae4435405b905e)) (q (w 0x16e02d80878e82 0x199c0afc27b00d5 0x98c15f86c50cb6 0x2ca0bec23d0476) (w 0x5f444b8959019e 0x8ec19e810f0216 0x1ee4271890104d2 0x5f6470882f10d2))) (q (q (w 0x191449c89371965 0xa9c501832c834f 0x115c4be41b18d32 0x55c01c85bf092a) (w 0x2f406480cf0362 0x8f43028aa907c2 0x1eec13482c70476 0x14bc435883311c6)) (q (w 0x7360d38336837f 0x125422b819f1011 0xb3c04e41ed8b7e 0x1f9c0f682c9133e) (w 0x3cc6718cfd017a 0x201c3d0823b047a 0xc544d4856f000a 0xe4c0d841ed8bbe)))) (q (q (q (w 0x7741d3818f040e 0x256404e893d0a52 0x7b413482c7035e 0x14bc0df83150bbe) (w 0x40402d817d000a 0x225a0dfc56f1352 0x328c16381c3028a 0x16c0be81bf0982)) (q (w 0x16e2b789a90202 0x227442b80631151 0x4044d4856f00b6 0xe9c4d183f880b7) (w 0x6bc0bec6cf08de 0x293c620809d127a 0x1b418a85df04d2 0x1eb446c885d0d06))) (q (q (w 0x16c46688d71136 0x26a400284bb0202 0x4063448bfc80b7 0x6fe43480210026) (w 0x124442e899f1239 0x1b8c2a78bb70a7e 0x4c1278689178a 0x133c08181bf08c2)) (q (w 0x18fc2ee8475061a 0x10a41ba8a2b16ba 0x18a0dfc6dd0b3a 0x21a448088e10ade) (w 0x1cd4380805483db 0x10041c98357094a 0x2cd402584f709ca 0x27f44d1891512c6))))) (q (q (q (q (w 0x1b3436786d10daa 0x18c202ac5df10be 0x76c2b88211122e 0x15418f8b131232) (w 0x201c43583150bbe 0x15bc25d852f10be 0x67c04084d080ab 0x5dc5a988fe8103)) (q (w 0x200412e80810206 0x291c0d980bd07c2 0x1af44a68c170d66 0x9a41a986cd0d5e) (w 0x1adc3224081858e 0xc3c2b881d3146e 0x20cc16380830622 0x55c0d8417791c6))) (q (q (w 0xc1400d81d3040e 0x1abc35e894d182e 0x42c0bb88310d9a 0x9a42b7852f021e) (w 0x5de4718833058e 0x53447f806f0165 0x1ad435886670d7e 0x33c2b881d3146e)) (q (w 0x934188830f0192 0x238c040817708c2 0x93c041856f1066 0x20616382690026) (w 0x12cc2948291072d 0x43c085818f019e 0x225c04e81af127a 0xc542ef81c312b2)))) (q (q (q (w 0x15413482c70102 0x16c04181bf03da 0x1b6a02ac0051352 0x33c32a84b309d2) (w 0x27f404e893d021e 0x9a418a81c3112e 0xefc52488a90d9a 0x2274407832710ae)) (q (w 0x16c0df81ed00aa 0x5f202ac0051352 0x2740d7893d020a 0xc542ef81c3149e) (w 0x235c46c885d0d06 0x16c0df8055119a 0x15600284bb1352 0x1acc05e85bf07c1))) (q (q (w 0x1b3439686af182e 0x740a18353033e 0x1adc625894c80b7 0x1a6428c85cb0ed2) (w 0x441bd81570e6e 0x133c0cf84350e5a 0x40c087810b162e 0x20600e88270ade)) (q (w 0xf840cf8b910e59 0xb2c3e6893f0fb2 0x288c02d808108c2 0x1400e834d10ca) (w 0x1544d4852f11f2 0x21a4031890080ab 0x12c1ed405b91c2 0x2be4038872506f6)))))) (q (q (q (q (q (w 0x2064e7892d124a 0x2f24470882f1202 0x17d41f089a9014a 0x27602a800505ea) (w 0x1a3c1f08bc911f1 0x147c002809d1352 0x1a0c0c0409d80aa 0x236418a80130682)) (q (w 0x27402a800505ea 0x7f204ec09d11a6 0x50e48c86d512c6 0xf840a189a9077d) (w 0x1417a85f51152 0x285c5be4143914e 0x7240f2841f12aa 0x50c45141778a3e))) (q (q (w 0x15602a809d1136 0x12204ec0d3112d 0xf4c0098143977e 0x6be5df801282fb) (w 0x156002817d00a9 0x20320d8c59d1605 0x7cc0cf8c65034a 0x177c0a387630fd2)) (q (w 0x133422481b11106 0x9a444080050ede 0x2f241f0414790a6 0x20e40bf8147034b) (w 0x51e02a88751102 0x61424a84571019 0x20e40bf81a517ca 0x140a383cf07b2)))) (q (q (q (w 0x51e02a88751102 0x140a385f50349 0x21f402a88751102 0x40c491414780aa) (w 0xf8425280d309a2 0x22044d4885300ae 0x51c1e9805510ea 0x2ddc08d4055800a)) (q (w 0x125440882ff180e 0xdcc22484cf15e2 0x2d74080411b94fa 0x2ddc3ff40218042) (w 0x24041aa883f0fba 0x34c13480130042 0x3f2010c3e110d2 0x290c2dd89ff014e))) (q (q (w 0x29740c3833517aa 0x11e421584cf0256 0x28ac5ae863f08ea 0x29e289859d0362) (w 0x1f9c33b809d1001 0x8ec11e80f2813b 0x13043d0814d12d2 0x201c43585df0856)) (q (w 0x1b8404e810508c2 0x1c641288c66813b 0x29c04e8b77196a 0x15bc08d83e10042) (w 0x864d4800500aa 0x2c7c1ec82b5153d 0x23f426884cf14c6 0x20843378798813b))))) (q (q (q (q (w 0x1184165831300be 0xb2c02f40a790ca 0x118202fccb502f2 0x17c0538857167a) (w 0x17e04e85130206 0x1b84082846110c9 0x115c40e40a78ff6 0x2f424c8399092a)) (q (w 0x32d40cf82c718d2 0x17c0028055014e 0x8447c800500aa 0x34c032405f9352) (w 0x3ce1f08865014f 0x26a401088f900be 0x5640d58bf88043 0x71c18e859517ee))) (q (q (w 0x5dc1d4881d079e 0x17e1a0851f0c86 0x28fc22780ad073d 0xec207eca7d015b) (w 0x147c2388375075e 0x1f9c0828af88203 0x46c16381808237 0x32d208dc8f90dc2)) (q (w 0x40447c811b00ca 0xf8405280ad01fa 0x844d4851f0d1e 0x140be8055000a) (w 0x208469287c68043 0x220404e81030596 0x45c665880c80cb 0x145459684cf1022)))) (q (q (q (w 0x29042e384350fd2 0x19444185df0caa 0x260c32282f90cd2 0x9a4440800500aa) (w 0x6ea032c02110a6 0x2be44e7810b00e2 0x214c03283e101a6 0x202c29780131072)) (q (w 0x196010886f1102 0x203204ec0211071 0x4c5cd8c4910fe 0x2b6c21a845b078e) (w 0x3f419083e10202 0x274429868f015a 0x1402a80650a3e 0x6bc40640558042))) (q (q (w 0x1541e980030ede 0x31a2010c0050042 0x196341805581a6 0xac23f89a9106e) (w 0x3f6010809d82ce 0x1bfc00780311921 0x1261e989330092 0x71417388b901d5)) (q (w 0x2acc01881c105b2 0x2b427741018a3e 0x39a080c2f50202 0x147c02f81c708e2) (w 0xd0c43f893480bf 0xe7c21a83c706ee 0x25fc080805f014a 0x54c002819f16c2)))))))) (q (q (q (q (q (q (q (w 0x252c544868708fe 0x147c010802b02ce 0x50c61840e781fa 0x3f428f80e707a6) (w 0x39e010822b000a 0x6ea07ec22b0041 0x1df44d58381087e 0x20e441b810181a6)) (q (w 0x14bc43789390e1e 0x11fc43a84a51016 0x8407388810056 0xac0a980050092) (w 0x126010894b0d0e 0x71445c80eb1695 0xe7a075c1c105b2 0x1c3c07588370d4e))) (q (q (w 0x12940a982f51272 0x9c440802b08fe 0x2d840cf8c730062 0x1240738b6510ea) (w 0x84343894b000a 0x10d464489aa8063 0xc402f8837073e 0x140cf8b6118e6)) (q (w 0x12943438b6502a6 0x84015847f10ea 0x3f402480e71102 0x88c575886a8043) (w 0x19a433b8105147a 0x202018c6450302 0x282c500404981a6 0x291a02fc119099e)))) (q (q (q (w 0x39e43487ff04d2 0x3ae36e8a01154d 0x1b84018883106b1 0x19a407389250d9a) (w 0x2e1c07540318c8a 0xc40d280eb8a4a 0x1b34002833b01ce 0x26a43228669124a)) (q (w 0x20c0e640318042 0x76c15f81f50ae2 0x9a41dc891912e6 0x20bc43488d71202) (w 0x1b3401b832711c2 0x20e4d48021124a 0x21ac41988e307e1 0x217c4038c7e81fb))) (q (q (w 0x293c48c831f133a 0x1b340d380fd0bbe 0x260c33189250f02 0xc9c01b8083010e) (w 0x2494366800501d6 0x2aa01bc0211352 0xaf41b4842f02ea 0x11d431e830d0302)) (q (w 0x2a9c1ee837108ee 0x2f241fa40ab8dba 0xdc1f080ab0106 0x26a449286cd0062) (w 0x23a018c021000a 0x20c451b8311061e 0x2194511834d1572 0x2494366882711ba))))) (q (q (q (q (w 0x26a447c89830cc6 0xc604e852f0062 0xf8421a84a51355 0xde36e80eb154e) (w 0x13dc1b084af123d 0x76419640838096 0x1a6c1608615146e 0x9a42ef899d0106)) (q (w 0x1c3c01b8004811f 0x214c04788831272 0x1e044c186631072 0x21bc49287250eea) (w 0x202c43b888110f6 0x9ea01bc52f0042 0xd7c67e8abd00de 0xdc43e408f85e6))) (q (q (w 0x40201bc03110ea 0xac23f89390e1e 0x2ac41c88368157 0xdc015847f094a) (w 0x202c440887510de 0x1cca018c52f0062 0xabc59380bd0936 0xc4f981b31802)) (q (w 0x7d4182403790d2 0xb0c1d683110157 0x2dd4359810f002e 0xdc1f0815b0eba) (w 0x9a433386630cd2 0x21a449c89830c8a 0x238441788f31352 0xde0108525000a)))) (q (q (q (w 0x2172080c0570349 0x15c1f0810100ca 0x27401880371352 0x15c17783e0806f) (w 0x252a032c0370062 0xc40328101883a 0x6a4421815a80cb 0x129435b89a910a6)) (q (w 0x1940eb83e10c8a 0xc401b888110ea 0x1d9a018c0210a4a 0x1b34082831303a2) (w 0x2142714037924a 0xf843ae8b750206 0x1449c86671942 0x26a443487550062))) (q (q (w 0x34c54583e080cb 0x23e208bc0bd010b 0x272c191406580ca 0x2674330411b8686) (w 0x24ac27480db06da 0xafc39184a3093a 0x1c943c081030586 0x34c4928af918ce)) (q (w 0x4ae01b886881b7 0x1c1425183870915 0x42c1bd87230dd6 0x34c3ae80110206) (w 0x1c3c5b083e10e66 0x1ffc49c80570cce 0x1941fb80030256 0x1d5446b89a910d2)))))) (q (q (q (q (q (w 0xc425d852f105e 0x66c20f4065800a 0x11545b082dd0332 0x50e2118aa68257) (w 0x476163811d18cd 0x1a3c09583990235 0x47608e869e8237 0x192095c0cf029d)) (q (w 0xc4002811d034a 0x23620a3c9a900ca 0x1fcc18a83e10236 0x319c01b818101a6) (w 0x140a3885d0d06 0x46e4d480310042 0xc4002811d01e5 0x19608d89a900ca))) (q (q (w 0x3ce4a5890b09dd 0x17742bc85150bad 0x15c40fa899d0b26 0x3cc0f3875b03a6) (w 0x59c466881b02c6 0x1d2c49287810d9a 0x1ddc130825f0f22 0x260c3318c2f01a6)) (q (w 0x234c41b802b08fe 0x19465381670d06 0xc401080051352 0x2be4081872280cb) (w 0x46e06984a501e7 0x20e208ec10111a5 0x3c457c414780ca 0x32414840f1939e)))) (q (q (q (w 0x21f20a7c0f1019e 0x11540d387a30286 0x114a0a1c1a510de 0x8401881430a0a) (w 0x1944408875000a 0xf82018c06510fa 0x21d444080570236 0xc4032814710a6)) (q (w 0x107443e411b800a 0x46c4a580310287 0x41433b403180ca 0xc3421581811686) (w 0xf741f084750c7a 0x1436e80eb154e 0x19601889a90042 0x33f433780370981))) (q (q (w 0x60433383690cee 0x46e4d480311272 0x31a2032c0650dc2 0x2ddc0a3c7190c8e) (w 0x26a40188065196a 0x19449f811a80cb 0x32d40bc814680cb 0x26a4018851300ca)) (q (w 0x1f9c15c8cfc80cb 0x51e2828a7c8237 0x1403280310042 0x46c01b87fa82b3) (w 0x24e433389250d9a 0x288c08b8c668237 0x26a4018811b196a 0x1960ac800500ca))))) (q (q (q (q (w 0x201c13f80990741 0xdc5238abd10be 0x243433b81db020a 0x24e433386e10302) (w 0x26aa08dc6450cd2 0xf8421a86b3012e 0x25e36e80eb154e 0x1fa45bb864712e1)) (q (w 0x9a404b88831482 0x214c4408031000a 0xbe433189390e1e 0x8432286691306) (w 0xc400281471352 0x19443e802100ca 0x1960188419000b 0x319c1b48b770ced))) (q (q (w 0xf8443280d3006e 0x14292806503ae 0x140c01880211352 0x19600280310042) (w 0xc465a811b10c5 0x1964d4802100ca 0xf840698a2318cd 0xc420c806500ae)) (q (w 0x21f2032c0051352 0x1403280978832 0x16018822b0062 0x832018ca291179) (w 0x216c42e8857171a 0x2e8c3c8874b1352 0x19631380050a46 0x3ae29183411731)))) (q (q (q (w 0xf320a3c313080d 0xc3426781598206 0x6c4515863f08ea 0x148c2ce8a2103e6) (w 0xe820bbc065000a 0x13ec62882d10602 0x18f431c830d0b1e 0x171413682650bba)) (q (w 0x209455384350b96 0x217c434880710c6 0xbe44d4886110ba 0x19436e81771306) (w 0x17740924065800a 0x28845d181f31456 0x49603280050a46 0x23a0bbc1130419))) (q (q (w 0x178403689eb07c6 0x23043ed84b109ee 0x5dc40b88bf1192 0x249439286cd053e) (w 0xbe433189390cce 0x2262047c2691306 0x1de425840fb81f6 0x95440d88cd11ae)) (q (w 0xa7c13480fb011e 0x24e433389250d9a 0x1e443a589830cc6 0x145c475408f800a) (w 0xc340c08831141a 0x172c2e485dd0c7a 0x24943668aa7086a 0x1b74134898305f2))))))) (q (q (q (q (q (q (w 0x140328125011e 0x8b403e40658c4e 0xdd4202842680fb 0xaec4ae83d31642) (w 0x4341f0408f8a46 0xf4c434885b011e 0x23e075852312ba 0x2f421a8405092d)) (q (w 0x199c395814b0992 0x2a7418583e10d8a 0xed451081f30226 0x3ae134852312ba) (w 0x23c075807d1191 0x2e64510895d07a6 0x1f603280050a46 0xe6a047c4151081))) (q (q (w 0x542b985771876 0xf5a075cae3115a 0x91c1f483a708fa 0xddc49684670a6e) (w 0xed41e1840b175e 0x1cac529874b01d6 0x263c03380150cce 0x24e428b89830f22)) (q (w 0x23ac47988ad15c6 0x14470882f1192 0x2cdc1f380ea81f7 0x1a4c1af410d8aee) (w 0x14dc38985510372 0xddc3d684671262 0xeec205841d175e 0x294c3a5810d076a)))) (q (q (q (w 0x1cac36b8067002a 0x22b457189830f22 0x235c46789390c8a 0x1ba445e88d1119a) (w 0x14dc25e8a32821b 0x102c1bb82570652 0xbe43a580eb076a 0x260c3c8898f14a6)) (q (w 0x218c412851100ce 0x3ec4d4886110b6 0x1943138005021a 0x318400940eb80fa) (w 0x22b441e8067021b 0x183c09041258226 0x49446087db0a2e 0x24b41f081b30276))) (q (q (w 0x8e405e80d3129a 0x319c3318a5305f2 0xb1c13489831572 0x194313800501f6) (w 0xf7a07dc0eb00fa 0x7dc36683ad0e26 0x249400c80c903ea 0x233c4568ae3107a)) (q (w 0x234440d88cd11ae 0x3ac07d88bd04aa 0x1f403283f7000a 0xddc0aa8b408033) (w 0x2a4205873f0dde 0x32c033803f06c6 0x2d4457c814d01a2 0xfdc1da808f07c2))))) (q (q (q (q (w 0x199c41788e10976 0x2a64c18a531272 0x7d42c7864110d1 0x2a42b98577109e) (w 0x1e4452982f90e96 0x23ac47985171306 0x189c00288e1105e 0x26a443140a98dba)) (q (w 0x40c47e8bae81d7 0x18e451d860681f7 0x26a441285770b1e 0x69407d8af9017a) (w 0x23c0d240eb81d6 0x3ae36e80eb076a 0x15dc2bd81f71525 0xf842c7808f076a))) (q (q (w 0x74c31f813b0192 0x13fc63386b30036 0x2534186830f0622 0x9a455c8831058e) (w 0x1b34331874b01d6 0x1449289830f22 0x1f400c80a90dba 0x10d464d401b80ca)) (q (w 0x3ae0818c9e811f 0x80c11c8cd10025 0x1a0c0848ab9146e 0x53403389a910ba) (w 0x198c17c874b01d6 0x24e44c187910cce 0x2a400d86e911a2 0x19403e80190006)))) (q (q (q (w 0x6e1378019800a 0x1f8c0a68b531079 0x2ae44a682390366 0x6c134801311f2) (w 0x198c49c86670032 0x22fc32d401b9306 0x532032c113047e 0x43c08f407d80de)) (q (w 0x12c418881b50ef2 0xd344188c67146e 0x239c4d488651446 0x1b34451882711ba) (w 0x198c49c8667124a 0x6447c80051306 0x3ae0818bf08153 0x1acc05e849307c1))) (q (q (w 0xd34432872d18ce 0x260c331832f1446 0x6405489a90006 0x109431840198036) (w 0x196c11f87788037 0xc440db81d30ae2 0x9a4418894d061e 0x23b443588e31066)) (q (w 0x201c16884248153 0xc5448c831f0c62 0x2a42ef8a4f0096 0x26a4193805b010e) (w 0x24943c087250d9a 0x260c33189390cce 0x16e002856f0032 0x18cc31882d10461)))))) (q (q (q (q (q (w 0xc5448c8741063e 0x206c46b88d90bbe 0x1b343c0805b0153 0x16e2b78019124a) (w 0x232433c81130b81 0xd0443440fb9202 0xc5407d8c3100c6 0x3ee2b788e11202)) (q (w 0xc4401e87b70221 0x21ac41888ff061e 0x313457189a9010e 0x232c62a88e31066) (w 0x24e433389250d9a 0x191433489830cc6 0x84440b8acc8223 0x18c427982d109d2))) (q (q (w 0x1d0448c831f0ca2 0x1b3408885df062a 0x196a088c9250f02 0xc3c0678121847e) (w 0xa0c47f87130476 0x20cc43580fd1062 0x177c62d40fd91c6 0x21c2c781f301fa)) (q (w 0xf4c4d485850b1a 0x15bc29180fb0222 0x198c49287810d9a 0x1432286691306) (w 0x249436687810152 0x16e02d856f0032 0x198409287050885 0xc440d980c908da)))) (q (q (q (w 0x1acc2e585c7061e 0x28dc5b582390eee 0x21c13482c71062 0x294c17c89a910d6) (w 0x145c4c186d70d6e 0x238c41988f50c8a 0x6402d88ed1202 0x164c2bc4087800a)) (q (w 0x57c2b840a983ea 0xafc08780fb8cb6 0x4c1a088690446 0x19a43a581db0152) (w 0x1e443a081810cce 0x23cc49c85170c8a 0xc54470882f11d6 0x1400c805b010e))) (q (q (w 0xb3c168801a81fb 0x19440c0878109d2 0x208c18a89250e82 0x201c0f880ae8037) (w 0x2674412886110be 0x139416382cf05a2 0x1dd43c08a5309d2 0x260c32881810036)) (q (w 0x26a42ef8315124a 0x1402d808701fa 0x249c23580ae8037 0xc7c0f8899d03b6) (w 0x294c3a5818115d6 0x2d6c36687750f02 0x260c3c883150e82 0x233c46c85df124a))))) (q (q (q (q (w 0x234440d88cd11ae 0x6402d801b0dd2 0xffc4534019800a 0x1ffc66e841909c6) (w 0xed449c814712d6 0x1674510858503e6 0xf942b9401b8a46 0x1dc40b482fb0af2)) (q (w 0xc3c18886610eb2 0x15e202dc98305f2 0x382043c1f50422 0x16c0ee80af83a6) (w 0x38628b818101ee 0x26a40738b7706d1 0x1e44334874b01c2 0x6400d88f30c8a))) (q (q (w 0x14475882f11c2 0xfc0ab401b9202 0x2be40a68573002a 0x5a413682fd05f6) (w 0xc4433081a30ee2 0xbe449c8667061e 0x6c47c403f9306 0x1fdc5bb87d48037)) (q (w 0x40c0298caa81cf 0x167448683cd0472 0x333c1868a2103e6 0x3f600c80050a46) (w 0x9e40ab80690299 0x15c403580c1017e 0x73a035c1a30cb6 0xb4c07b806b047a)))) (q (q (q (w 0xc3c1888b770fbe 0x1b3441988e30dc2 0x2fe49c8667124a 0x22940a3803d15d9) (w 0xb443ef8b771002 0x60448682cf05a6 0x238c49c8667017e 0x4463238c168183)) (q (w 0x6c2b780fd0181 0x2b2c53e40c18032 0x1b43bc8c290206 0xd043e240fd96ee) (w 0x3f420c87ec824b 0x3f65bb866f0f32 0x4c49c8667024a 0xc3400c82c705a6))) (q (q (w 0x154c05741258626 0x1f843fa87bd00d6 0x32d2057c7f90fee 0x444057813b8682) (w 0x24e433389250d9a 0x3f407b89830cc6 0x49400989390cce 0xc34189830f0622)) (q (w 0x14060801b0032 0x3f61a08676815f 0x55c1a0885f0345 0x81c01e801504da) (w 0x2af467e8a47031e 0x24e433380fd028e 0x243400986450cd2 0xb3c49286cd1062))))))))) (q (q (q (q (q (q (q (q (w 0x6207ec18105a2 0x20c407e80130276 0x6c49286cd015e 0x291c136807e815f) (w 0x1f7c5bb8801020a 0x60416782d305a2 0x2bc3228669017e 0x1fe00d80190182)) (q (w 0x24fa057c2d30fb1 0x30605780bf96ee 0xf400a826d0165 0x33f4523818f040e) (w 0x24e43338147157a 0x1fea07ec6450cd2 0x2bc07e812596ee 0x1ed411e806a815f))) (q (q (w 0x209c46e87d919ba 0x199c49286cd127e 0x3dc188830f1272 0xbda05fc0bf0182) (w 0x19a43fd8a4704da 0x26a465a40c18c8a 0x2fc41880c10277 0x1b3403f801b0032)) (q (w 0x8ec035401b924a 0x1f74342842b0f72 0x76c07e87ff16ee 0x238441787411232) (w 0x24e433389250d9a 0x2b342a7890480ff 0x8441f380e70b76 0x76c07e82d30b1e)))) (q (q (q (w 0x246457586310472 0x177c18f83150e82 0x1b343c08a5300fe 0x6c00289251306) (w 0xd3a03fc56f0032 0x1aa05fc58f1976 0xb52035c1db059a 0x1ffc14f8105062e)) (q (w 0x1ac3ee8b770236 0x1b34334874b010e 0x1e440c081db0cce 0x24e449285170c8a) (w 0x23ac47983150e82 0x6400288e1105e 0x1ae03f801b0c4e 0x46a060c8231599))) (q (q (w 0x844060813b1352 0xb1c167863107ce 0x604575878103b6 0x177c31389250e82) (w 0x6403f806b062a 0x2bc0c0406b8036 0x1fe3a088f9062a 0x2d6c0f8846b1301)) (q (w 0x84403f88e70a2e 0x76c167863107ce 0x2bac3ba878114a6 0x24944c187410302) (w 0x6447c83150bbe 0x6600d800500d6 0x14c3f4824917c5 0xf340818489020a))))) (q (q (q (q (w 0x31ec0f98ccf061a 0x642918b991442 0x26a4631401b800a 0x40c268848880a7) (w 0x1fe1248b4a80d7 0x1cec04c82650741 0x23c26740af95f2 0x1ae081848900d6)) (q (w 0x314417d8a390705 0x23e186887b10f2 0x23c2c7863f1105 0x220c00d8005061a) (w 0xbe4035408f8032 0x1ae3c8874b1306 0x29ac43d808f00a2 0x6444180050036))) (q (q (w 0x40c5f884888037 0x12242e18b0e80a3 0xed41e981f310e6 0x24e439585850b0e) (w 0xd043238852811f 0x432060c7a30cde 0x6c43e40fd8472 0x2bf45ad401b8032)) (q (w 0x321a086c1030bbe 0x40c2ef863105fa 0x20c0a7871e8237 0x163c047886f0277) (w 0x148c087810d0236 0x6c44088771016 0xbe449287810e4a 0x43600280191306)))) (q (q (q (w 0x177c2e382690e3d 0x251a08dc98305f2 0x754429853b06ee 0xe5c3e381a30582) (w 0x12cc25b83e10726 0xe3430a8613094a 0x17a427484e50636 0x21dc40587490c62)) (q (w 0x24943c087750bbe 0xa420a5c98314a6 0x2c3c041806f04da 0x161c04781f310de) (w 0x5408d814b0b1e 0x21cc0868af9029a 0x21dc40585230efe 0x1c94440801b10f2))) (q (q (w 0x6449c8667124a 0x22ec437408f800a 0x13443d183b507a6 0x25ac08184890856) (w 0x1de4210410d9272 0x21d4086841910de 0x6449c8667011e 0x4363bc8d24811f)) (q (w 0x14c00c808f10f9 0x64440801b0bbe 0x26a45c64019800a 0x1940da894c8037) (w 0x83c18782fd019e 0x2ae4163883118ce 0x24943668113102e 0x230400d89830cc6)))))) (q (q (q (q (q (w 0x6e00281131192 0x34c0238baf114d 0x12ec009834110d2 0xf8447c88eb105e) (w 0x40c2678b7d089e 0x1a3c03c852080a7 0x34c633408f8d3e 0x52e33b87e70237)) (q (w 0x556341811b10b9 0x40c0298b7d0349 0x57e00280190036 0x52c0aa80a71969) (w 0x133c22a83e11352 0x40c029810502be 0x6e00280190036 0x14e1fe8145008d))) (q (q (w 0x2b0a053c41306e9 0x30d20a2ca8d1776 0x1674515863f0b9a 0x22b427784e28297) (w 0x23241c487dd1666 0xdc3ff80d307c2 0x24044d48af910d2 0xdc3ff8b33175e)) (q (w 0xf8446483890fba 0x26a44348af901a6 0x6c00c88f91202 0x13042fb84ee82ab) (w 0x291203cc0791456 0x126453e8375152e 0x20c411c830d1842 0x57e49286cd1572)))) (q (q (q (w 0x216c431869710ad 0x2cfc4c2843502be 0x1b343cb80790a42 0x53405e872b124a) (w 0x1e657c89390cce 0x267c4c784f70ec9 0x19bc1bf806f10ba 0x2abc42f880710ae)) (q (w 0x22ac31b875d1686 0x2494392807907c2 0x199c0a680150e1e 0x644d48af91272) (w 0x22bc1ba4079800a 0x1264207815f8716 0x5e6034836482ef 0x201c0bc841d0f41))) (q (q (w 0xf843ae80cb10be 0x53400a807902ee 0x2be43668667017a 0x644d489251272) (w 0x237403d88c480f3 0x234a03dc8a3104e 0x199c3bc886502ba 0x5764518af91272)) (q (w 0x5fe1f0875d10c9 0x1e44d4807b02b9 0xf7a03dc01b02aa 0x1cb4064803902f2) (w 0x209c46e8865012a 0x2f4249801507ee 0x1ec0aa80790032 0x53449286cd15f2))))) (q (q (q (q (w 0x6c4d489390cce 0x6c0aa807902fe 0xe64d489390cce 0x22a4027851311b1) (w 0x1044465883311c6 0x1f7c3dd88af02ea 0x30c1f0880102f2 0x21ac17680370192)) (q (w 0x1b3433380bd1352 0x249449c8af9002a 0x238c41988cb115a 0x6c00c81550072) (w 0x37c0cc841e8073 0x1e6321800308aa 0x1ee05e808510d1 0x1e843378bc910b9))) (q (q (w 0x32c42f880702f2 0x23c1f086370eba 0x24e4333814d002a 0x2be449286cd00f6) (w 0x6401c89a90036 0x2a2c0bf407b800a 0x2f400c803900f6 0x26a457c89390cce)) (q (w 0x214435407b8036 0x26a457c80bd00f6 0xe601c801b0032 0x2a2c1f081150149) (w 0x7440c0407b817a 0x136c030408590d2 0x23e528805280c3 0x256296852b0c61)))) (q (q (q (w 0x1aa205ac0b50fd9 0xf3457c82cf0132 0x6c04281d10e76 0x6040ed8781012a) (w 0x26a418a8741124a 0x126200dc0190072 0x1d7201cc0bd02be 0x9ac5ea407780ee)) (q (w 0x1d72004c4550012 0x13c38f408581d6 0x13e43b880b10de 0x26a40bb816d10a5) (w 0x21cc0278ae3017a 0x13e00c801b1102 0x1674027830310e9 0x26600d80191106))) (q (q (w 0x3e2065c77f10e5 0x26406588750832 0x26600d887d0036 0x13e00d804f10f9) (w 0x1c1422280c51a41 0x1bc04d846b0522 0x21bc27e8bff140e 0x5443d84891016)) (q (w 0x1cac4398ae3115a 0x34c38f409b9272 0x21d404b809a8197 0x6c00c8099009e) (w 0x52c324807e809f 0x1fe1988145099e 0x1fa403f813b1105 0x202c0818105021e))))))) (q (q (q (q (q (q (w 0x1fe492872510ee 0x1ec0a780831105 0x4c037834110a6 0x199c03f8af9029a) (w 0x202c49289390e4a 0x6400d888110ee 0x6c4378875009e 0x214a03dc01b10fa)) (q (w 0xf844d484350452 0x40c1bb8ba71266 0x9c1e98bf11432 0x6c00c807b004f) (w 0x3141e3407b809e 0x1f1c21a83e118fa 0x1fa45bb84cf0bea 0x30203fc103020a))) (q (q (w 0x1fc57c80130ef2 0x1fe49c866710de 0x14a041c9a90149 0x17d426883e1076a) (w 0x14e25d880b0206 0x2f4545808307c1 0x64437805315f2 0x6c027800510f2)) (q (w 0xfdc619898680a7 0x6c00c807b00a6 0x129454c4053809e 0x133c5be843507c2) (w 0x24e438788790206 0x20e1a0868e80f7 0x20c1f0875d1971 0x13c440807b0026)))) (q (q (q (w 0x24e433385210032 0x1ee002801b00a6 0x3ca03cc0790d1d 0x1e41f084a50196) (w 0x13c440807b10de 0x14c00285210032 0x26a4347407b8036 0x202c081808e8107)) (q (w 0x3143e3810d0976 0x21bc04183e1008e 0x199c25d88791016 0xf2c05340839272) (w 0x40c5a7844f09a2 0x1d7438f408f90ea 0x20c03c83e1011e 0x24e4333807b10ea))) (q (q (w 0x6c02780530a42 0x27400cc0050032 0x13e00c822b0037 0x1c5c2fb8a2b194d) (w 0x32a4015847f09de 0x18d2029c89b1296 0x27b203cc4c7145a 0x1c4037871b0952)) (q (w 0x11fc26483fd0282 0x12a43c4407b8056 0x1ec25e8a99078e 0x1c3c21e84e109be) (w 0xdfc49c872b0cce 0xc203dc02b08fe 0xf340f9807b00f2 0x32a402981e7062a))))) (q (q (q (q (w 0x24943c088cd1036 0x59c44d89390e56 0x1d54080816711a6 0x1402788d30986) (w 0x8ac00c816704aa 0xa6c23f40318032 0x13e49c896b0056 0x4fc02781011835)) (q (w 0x13e0b388d30986 0x2a9c267812f199d 0x123403384350126 0x199c015847f02a2) (w 0x14e0a984230e1e 0x14c03cc1410535 0x1e14173803304b2 0x24e44b586490036))) (q (q (w 0x13c4a58a890d0e 0x59c44d837f0062 0xac23f80050986 0x640b388d30032) (w 0x640b381e7023a 0x1bc254816e8067 0x54438d8c79091a 0x1624653405386fe)) (q (w 0x5041fe83b50aea 0x18c41f3858f00a6 0x11fc29185df15d6 0x199c49287810056) (w 0x7cc26189390e1e 0x2841488c8280a7 0x54463c848d00de 0x14c03c870f0cce)))) (q (q (q (w 0x25ac015847f06fe 0x233440d84c31272 0xc541e6873b02ce 0x99c22c815080a7) (w 0x444d4885d01a6 0xc00d8b6112f6 0x1cec1e680531836 0x206c0278033062a)) (q (w 0x58c23f87551512 0x199c01884bb02ce 0x1400c802b1272 0x6c11580188037) (w 0x12943be840c8037 0x31f423f888110ea 0x6400d80050056 0xc40a1894a8063))) (q (q (w 0x21f2018c01b0032 0x6400d803101aa 0x8e465b890c8033 0x15640ff401b978a) (w 0x642ac801b0063 0x18742fe84ee8067 0x27240468138809f 0x2be46028c850206)) (q (w 0x2ca405e829708f2 0x199c5a2849518d6 0x14e00c84ef1272 0x171421d83151195) (w 0x2ca415e85dd0302 0x14544c182f918d6 0x13c02983e10762 0xce00c85590066)))))) (q (q (q (q (q (w 0x3032027c29906e9 0x16a40f08bdf0956 0x2b44416804f17ae 0x149422e80310032) (w 0x13ba018c0190066 0x14c14540798532 0xcc292803100f2 0x168460640318032)) (q (w 0x2d9c016812915be 0xce2ac80b90a3e 0x4a029c5591381 0x1ee4c680798e8e) (w 0x1b541718963094d 0x8e43a383530686 0x2ea041cc6b057a 0x2a7c1598bc101a6))) (q (q (w 0xf840418bd7085e 0x14c63582bd00f6 0x6401880330942 0xc600c8031152a) (w 0x24fc1a383071429 0x274c1dc88590396 0x237443282150fb2 0x643f188a3104e)) (q (w 0x274a019c0311352 0x1f8c47d8865062a 0xc401989a900f7 0x20e3bf88fa8067) (w 0x1c4095408d918a 0x23626a808c811f 0x234c00c80310066 0x16c05740318062)))) (q (q (q (w 0x294c3a580e103be 0x22844c187910a2e 0x183444f889d101e 0x8e463640338032) (w 0xa941dc88ff0552 0x238c419801304d2 0x19c030886b1152 0x260c33188ad0226)) (q (w 0x232a049c6450cd2 0x25e45f885b00c6 0x1dfc176809307c1 0x148c2b78ba3012e) (w 0x6b2049c9390cce 0x20f418783110f6e 0x21941a2833f0772 0x2494366882711ba))) (q (q (w 0x24c00c89830cc6 0x231404988a30226 0x24e4d480310126 0x25e0d3877f0f75) (w 0x13bc04b81a70f55 0x21aa04bca1109aa 0x26627a88c7090e 0x199c04c88ab02c9)) (q (w 0x25e04b83e11272 0xf8426a80611151 0x276442b8ae301a6 0x26a401880971132) (w 0xbb204bc0930032 0x231c49c866709aa 0x25c046409987c2 0x24b2046c0190126))))) (q (q (q (q (w 0x5a40fc85270402 0xc3c18887710d42 0x3240a7827b02ae 0x24ac134883d147a) (w 0xcc1e880ef1856 0x2f400a83e100c2 0x44c57188ad05d6 0x24e439586670c1a)) (q (w 0x1914334898305f2 0xce00c87910e96 0x89a049c43501b9 0x177404983e1087e) (w 0x39404387db0b96 0x230c1dc82690a2e 0x205c45f889910b6 0xbe433180331182))) (q (q (w 0x643c8874b1306 0x28f418883388067 0x19a449c872b07a2 0x5405e81130c8a) (w 0xf8445188ad15c6 0x1cac333811305d6 0xc401988c51272 0xeaa019c08d1352)) (q (w 0x238c41989c501de 0x1cac47a886b1152 0x24e457180610cce 0x26408985210be2) (w 0x194102800c8127 0xb0c15f8531183e 0x24643e782bd03a2 0x1354465831502f6)))) (q (q (q (w 0x23c49286cd102e 0x216c44c89390cce 0x17c4041400d8126 0x231404c800d0a42) (w 0x640468033001a 0x2362018c9a90062 0xaac48c82e70212 0x234c0ba82710ebe)) (q (w 0x1bc3f987ad04f6 0xdc36680bd00da 0x24943228ae3115a 0x22f412a885d13ce) (w 0xc440d88cd1136 0x133a018c0191352 0x182424a4033968a 0x149422e40659652))) (q (q (w 0x31aa041c5590036 0x24e48c808d857a 0x12c068837b01b1 0x209c46e88fb0102) (w 0x2661b78130812f 0x24b204ec1191415 0xdec46e80a187b6 0xf8c4e7814d01a2)) (q (w 0x242053c9390cce 0x2dcc46e82f70246 0x24649c870f06fe 0xc5402580950141) (w 0x1c403782910122 0x1c941bf8b73014e 0x24e438789250f02 0x2f442d586e280df)))))))) (q (q (w 0x31ac3a384b505d2 0x13a038c5590d02 0x2b445c3822f17ae 0x15641a1801b0a4a) (w 0x177405f8bd08037 0x2ca43a38315057a 0xada027c86b18d6 0x31ac22f8065057a)) (w 0x6400d8343009e 0x37 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1805962143481282566),(1,14698537099),(2,16644890816),(3,571996610354788217590283305126),(4,1058466323384852594),(5,98967590600843),(6,338961285193281095766812537593311693119520),(7,14161666199),(9,174),(12,2031808),(13,596756922334600780223055667232),(14,16107921555),(15,75264635363111205252817011),(16,136355214319808),(17,139100436193426),(18,128649974784033),(19,71032472508614432430489632),(20,13892722831),(21,1761313),(22,132506923581645),(24,8265123243003228987424),(25,76171514199764863850594419),(27,35737819152413),(28,968387733029273623),(31,168799994745464305431037877496513556660256),(33,10552019549200209526795),(34,34760528465067011962683442),(35,282281462117727569246540791830),(36,309515236545895641355783520288),(37,1585335794821341216),(38,16107962401),(39,5111783787106088913506412488212512),(40,1058459724770967579),(41,1139547611097522290),(42,63227757527095),(43,15503909071),(44,1121520566727778418),(45,492749472769627472280687993802105706315810),(46,118211393142935),(47,986406529317183627),(48,7932662954980949622810),(49,37783175091530655351627808),(50,623997044324473762466791342195),(53,7084067697092064706587),(55,326702976048731912293596133039135187550240),(56,626472924403044510372340293686),(57,14362787926),(58,123708951232545),(59,93702302949590629347680288),(60,136905372786865),(61,9298239996919165116481),(62,1288072926284955659),(63,4766935777286371779628317515710496),(64,309515236545895641354374217750),(65,5132066196709740728062593601118240),(66,86446867058562753167286304),(67,1630361895557275693),(68,138554573168781),(69,16617317556468447219837452871604027410),(70,136905372786745),(71,1288072927828508679),(73,96723253133213553511637024),(74,208915598712892),(75,871585958838417487545487327259),(76,1040451924875878514),(77,579423948506619554765237387296),(78,120410281844875),(79,136903493353586),(81,9187577553474702426318),(82,71032472504105335245168663),(84,1630371791766306861),(85,1414189110893363245),(86,8671010166568230764658),(88,139104932995150),(89,32038157726939636452900870),(90,1013423171090743320),(91,4237311748844727271663978747047691322776633368),(102,616562451916671906465533198450),(107,37783175050991113221849110),(109,2442101760363296099647842353766091122696011808),(112,492749472769627472280798683273746882773024),(113,1058472921126355058),(114,1630361895557521419),(115,1035951616198672408),(117,129207314800667),(118,1666466566462398514),(120,1842015680585793558),(123,35737886392352),(124,72846082648512558424129568),(125,47521929226460229788379417147980644362),(126,91268994965547),(128,1085490669391708193),(131,34760011924705550203699226),(132,139104395567159),(136,11437994719186682052663),(139,120404174102551),(141,391848905467682848),(143,594230866152301768839679631370),(144,30225064149929771279802374),(146,131956496080924),(147,1121520566324584562),(153,75264155653179249926963314),(154,1966144),(155,4243043901167760523286),(158,139104932561010),(163,4362420253),(164,108816532174561988472799270),(166,157232310468622),(172,10402365482),(173,1396179112242372646),(176,6774572424947250035609842932269079),(180,921139219441970303187357696050),(181,1598832848935682120),(184,436884901674221593),(185,981896882577531018),(189,562985691240464409),(190,129208120205519),(192,35738154893344),(193,4612122917623384440864),(196,172627352502283),(197,9298240006267967594703),(202,91819019944070),(203,94018043199622),(205,124804368777350),(206,563003285842427926),(208,16107700257),(209,14905419600110310195234),(211,118202801848337),(215,127007486197895),(222,1058466322848489614),(228,1058472920454709362),(229,136904701190297),(232,270247317414871066),(239,1612345298024603689),(241,28684590284638259265889703599691965070008528633882),(243,1135030264285593633),(244,96723363845208145460117536),(245,594281945260645031210935255072),(252,1342130966025822218),(253,1612415116274950179),(267,98967926169768),(268,1932097572563058717),(269,1135044011469906035),(270,1058470170803470504),(271,118207768846450),(272,129206173704365),(274,139104931954745),(275,51509958133631061579194132508990128138),(276,3210102802481504583706),(277,1843233),(282,1400975),(287,213857293524998),(288,123157181997089),(293,30829084315358019092299782),(298,123159932829723),(305,777461105199692872552538366001),(317,1751930493898776586),(318,139104932995279),(321,6369444173131509922949790114914326),(324,9335174026812368273522),(325,623997044324473768516387455091),(328,1841990940500246534),(344,9187564045424867795058),(346,116009685147786),(363,4665464295147507746907271335632928),(365,427446162770274953534699708484762460241952),(367,9187564045425672847533),(368,72544183289052021977956467),(370,4243161012903638130720),(374,86447494243343918252613664),(380,3449203),(383,14698078355),(396,9187564043226314449110),(400,1058472913675935767),(407,131956093870227),(421,116010692018355),(424,247603725516224686323537100806),(429,51509653890049997393332488773183012898),(430,1080992561147732067),(435,4178627032051452552086749641441303),(437,986405980031524979),(444,34458297014635613919461382),(445,224852409802758),(446,1121523315976560841),(449,70730646814484620961644594),(450,129207314800774),(452,50031470313497),(470,16616668440122389751175401861950816262),(472,1044962122311319758),(473,9298240006267967348906),(476,30226060368693591047159840),(482,12175256455500821782538),(483,47834259308566),(484,76171514199764863850987635),(493,15052993577442018517068),(496,1753174),(502,129207784546474),(503,1058472919582457970),(509,183623744045126),(513,9187564043224904753297),(518,442401),(544,63779392602162),(545,12470404365078758055954),(552,9187564043225441599641),(554,120410953375858),(557,120410684416114),(558,9187564043226314358990),(559,136905372786869),(568,1139539913509396685),(575,14362001441),(579,1139547611097555058),(580,119859652853787),(585,118211392749703),(597,16174686381),(604,8670956121173276205203),(608,927841588460568591),(609,1035951072483262497),(618,16980582514),(631,16174973073),(637,53330676514872),(638,8043708263223383293984),(652,194620672491619),(655,129208120270962),(656,15705358563),(657,15436898419),(658,15705333875),(666,117279012911864392695742502),(672,33801217365467661710456948560858443338369357676578),(683,111829881547431942942285874),(691,76473745650164370754699433),(696,30225064172449968842620944),(714,127008761258150),(723,8670987641972487217325),(727,1139544862251368652),(728,76171514199766513923522731),(749,124258908258418),(753,123323642009937538569273382),(761,136905641074802),(770,3209985700644520198158),(779,1085496717980950733),(780,13651694059682874056754),(783,1121530463808970936),(786,139104932561077),(790,4612203982418153496602),(791,1139547611030405333),(792,1711436585663037500),(802,432),(805,55010736960404951241277457),(813,14315123789751604543522),(817,3449143),(819,3514655),(820,3547451),(821,37782916774058281973399612),(835,123158188458017),(837,14794739135668052885538),(839,1017933926738870386),(846,3186987),(847,986406528108871734),(857,1396163716999209010),(859,3547447),(860,2434136759790973803798492227059736),(864,136905372786805),(883,3285353),(886,3318099),(889,1121528812528042168),(899,1058466323318284403),(903,3514711),(906,1450155),(907,481941791085092943),(911,12885426230),(916,13208990287238907355206),(918,131951194357894),(925,4026941466),(928,68723839205408),(931,1121528813869998255),(933,3416427),(942,1288077325875019802),(951,14698496147),(956,1288072926284955665),(958,48384350666807),(959,68725987041312),(965,1044962122311000233),(968,3408064),(987,792375319291987964199147216928),(1009,16107913243),(1015,960671696029278924051612762146),(1022,626472924403049035413115551896),(1028,819735405792378934),(1032,120410617774219),(1038,9298240006262598221958),(1042,8634112154473641828406),(1044,1008919579853389968),(1046,1121523315976626377),(1048,11806461178467179749408),(1050,9298280511173198815356),(1054,63225609928730),(1055,562977443359727638),(1058,98967590625448),(1059,12212194965348715659298),(1060,14698602643),(1068,139104932503705),(1075,1080992018707628235),(1099,37783174906858880702349334),(1111,118211795402866),(1115,15772000427),(1123,563003285842878496),(1150,120410953392282),(1158,35738154827808),(1164,1441220604597829664),(1165,1058473471284658290),(1170,413),(1174,6510280736),(1176,517972787932479526),(1177,129207314825423),(1179,3547423),(1180,428),(1184,1139547610090717298),(1189,123158188392481),(1191,1414199008578510898),(1194,98416425255046),(1205,3514703),(1209,68723839221802),(1211,2580767),(1213,8265006116423945207841),(1214,1134987379708313724),(1217,420),(1221,9187500967539139477657),(1222,9187564043225575850098),(1236,183),(1239,2213857014314992615446),(1240,1139547610090455154),(1243,4243165518152532754454),(1246,1139547611097473208),(1248,139104932921458),(1251,1121528813870391410),(1255,2147663886),(1257,63225945579546),(1263,14228742344),(1272,1135044010866016371),(1275,9335174029561348849864),(1276,138554573168812),(1284,8265006139514763182113),(1288,1035946126091075698),(1291,129207784136843),(1293,72846488503903778604712080),(1296,1139543212648317098),(1306,13651108582384393183287),(1307,1396179110161997862),(1309,16980476085),(1311,120410818691186),(1317,1058466322848080019),(1318,139104932765884),(1321,3449191),(1323,131954281029665),(1328,14228750535),(1333,8634112159971199967296),(1335,138555176853619),(1337,16710967353),(1338,616566985868164850988013240472),(1339,1121530463741853896),(1342,16175079636),(1344,75262716653999869247299648),(1345,120410079911963),(1350,129207314784410),(1351,120410953326706),(1352,16712106153),(1354,1121528813869736050),(1355,128107534688406),(1357,190221686366290),(1362,16980541613),(1364,2066283061724913516558),(1376,139103993348269),(1378,1139539913509298381),(1384,1121528813870399654),(1390,616566986089566315568715890888),(1391,136904701657257),(1392,9187537018878160076914),(1393,6107168790),(1394,416),(1396,9335174029561348923596),(1400,14430126215),(1402,777458384895057659619990446120),(1403,1121530462801936498),(1404,2147696662),(1408,14697521179),(1412,139103992914077),(1413,1139547610761756872),(1417,1441220604597764128),(1424,981902930159935603),(1427,1040455772629491847),(1428,136905574195431),(1437,14430027799),(1442,9298280541963484291187),(1450,14429634643),(1451,16711614581),(1452,16711065657),(1461,13208413748962376736809),(1463,127008760971335),(1464,120410952753266),(1465,1540294300318351379),(1466,1288077325875019790),(1467,15100780697),(1468,1121528814004502732),(1469,1441187618913443865),(1476,14430126103),(1478,119858981683227),(1482,9187577554025263587538),(1483,9187537021625127215218),(1489,9335137998015014060238),(1491,120410953302130),(1494,130306826453197),(1495,16174973135),(1496,1072108970797933207916078432278),(1498,1288079527045947424),(1500,75264155635162102235725938),(1501,1139543212648112304),(1504,1135007166018027574),(1509,1085496717980590253),(1512,1121528814205984944),(1515,1121528813870227632),(1517,1139544862318485692),(1518,16980582581),(1520,9187564043223227007144),(1523,1121524415823773900),(1525,1049465171444646094),(1528,129207314800794),(1530,129207784562827),(1533,9298240006267967209642),(1541,124806650757288),(1542,98967590600871),(1545,16711753912),(1547,1396179110161997846),(1549,1008919579114192929),(1550,927840490828922958),(1566,274750367286427673),(1569,8670956121173276352647),(1572,1058470171944280203),(1574,10552672637123050078222),(1576,517973337956999210),(1577,129207314800787),(1578,138553095847963),(1585,70730646814520904912887872),(1586,1085496717511073962),(1587,292764765795909654),(1589,136905372786872),(1598,8486466157489234174016),(1600,864795044720509084),(1605,9335174029561080586447),(1607,8486488680436583743688),(1609,127008761372807),(1619,1053965470992777249),(1620,1008926176184057889),(1623,1085493969134739570),(1624,193),(1626,123707273224246),(1637,1040455773166362759),(1644,9298023770806375309376),(1652,96768433111182),(1669,1139547611097563281),(1672,16174686377),(1678,16174686353)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2386820 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x20cc454856f05b5 0x24c292886b11c6 0x1b3433186690516 0x24944c186450106) (w 0x6e00c801b07c2 0x2faa041c59d1a15 0x13ba048c6230de6 0xaf40c0830d149a)) (q (w 0x286a048c4230122 0x1502049c59d08e2 0x28628b80e1010e 0xee411c80930f66) (w 0x1e843d887af0f36 0xbe45298523034e 0x24405886271306 0x29cc29b40918c1a))) (q (q (w 0x218c412837f01c2 0x7ec306886110be 0x5a2049c98314a6 0xafc3b8808b0a4e) (w 0x1acc078810b03aa 0x9a4069875d02b6 0xbe433189390cce 0x20c049808b9306)) (q (w 0x294c30681fb05ae 0xf8405886271306 0x6c3c8874b0122 0x24600c80311352) (w 0x15c2049c4ef0f41 0x145c05481db057e 0x1e6c3d987411232 0x1b343dd87b10f5e)))) (q (q (q (w 0x18c47a40a7924a 0x13bc05340af91b6 0x148c1ba86170126 0x24e10d8c8f034e) (w 0x9a448c8b590b8d 0x227c42b88a90a2e 0xdd430b80931142 0x2494366821b191e)) (q (w 0x24e291898305f2 0x22c18a80950101 0x22e492878101a6 0x3441bd807d0521) (w 0x12c04083db16e6 0x217c435892d06fe 0x1c940fd808b10c2 0x24e43878667124a))) (q (q (w 0x3f203ec98314a6 0x1d044b980670366 0x22a41348b7502b6 0x24c1f0807d10ae) (w 0x199c331874b0122 0x6c49c89830f22 0x26a401880190c1a 0x18840968c808037)) (q (w 0x23f4224847b0b4a 0xdd458585fd149a 0x1f6238882d00cf 0x172c2ee84351729) (w 0xee2040c5150b8e 0x274396409191ba 0x20b44fb801d0ff6 0x9a404080371996))))) (q (q (q (q (w 0x1f4009898305f2 0xbe443282690102 0xc400d89a91306 0x5c12540818032) (w 0x319c085818d03aa 0x2dd43ae803b02b6 0x199c331886501a6 0x2041f089391306)) (q (w 0x20600d89a90a5e 0x1cb414183911675 0x198c46e801d0772 0x24e32286691306) (w 0x207c51b8a730a71 0x294c331818d0326 0x24c033409d9306 0x15bc00c8c4908e2))) (q (q (w 0x7c30c88ee80cf 0x2840f5401f91ce 0x239c46e88ef0127 0x189c306801300ce) (w 0x1d2c4c182f914a6 0x19e00c85230f22 0xbc40c08c3d0f95 0x2f7460e8567057a)) (q (w 0xdc3f68b0908e2 0x16bc5d686388143 0x171c2e585dd086a 0x2844508517014f) (w 0x9a404e8067113e 0x260c17c801b10ca 0x20429189a90062 0x201c03740678032)))) (q (q (q (w 0x228a037c86110ae 0x1bc0ad818d0116 0x260c331806707c2 0x12ec00c860d0102) (w 0x19e00d89a90062 0x2bc417f88110335 0x27c2037c449092a 0x2192037c06f17ce)) (q (w 0xd42040c9a90036 0xb0c15f82070216 0x24644b989d30312 0x237447d8091062a) (w 0x19a449286cd104e 0x24e4333808f0c8a 0x19c040809184d2 0x6e00d88a30036))) (q (q (w 0xd0c5d384031051 0x20604c84551772 0x17c04ecb710335 0xdc04c801d0ff6) (w 0xc434f868f0102 0x7600c801b1352 0x215c1b384c1139d 0xaf42d88bb080bf)) (q (w 0x34c3228c6b0e8e 0x2a5422e805f0a3e 0x6c4d4834300a6 0x17e00e83e10032) (w 0x1c94069809715f1 0x219426a88a3124a 0x26a400e83e100be 0x8a00ec0190036)))))) (q (q (q (q (q (w 0x8e4a089b108b6 0x21ac02581611259 0xf84403885f0046 0x25ac49287250d3e) (w 0x11c05285211272 0x215c403869f07c2 0x92a011c4bb10c2 0x4ca025c1d5031a)) (q (w 0xaba02fc455151e 0x9a460b810b0096 0xee01d80170097 0x25e4e78af9055e) (w 0x3e00789550bb5 0x2661d1816b0a31 0x56a050cb451265 0x2ddc3f840a58d6e))) (q (q (w 0x9601288d08173 0xaf42ed82b501fd 0x6cc15782ad04be 0xf3c1ba8595006a) (w 0x110a01ac51f07b2 0x8642e585c708da 0xa1c3648701064a 0x7dc2e3827b0002)) (q (w 0x20f428b8209031e 0x260c17c89d304d2 0x32449c86670eba 0x2ca000caf9019e) (w 0x3240c7803d0412 0x5600a89d3107a 0xf8201ec19306f1 0x2502059c68f008e)))) (q (q (q (w 0xf8205dc9b10696 0x8cc00940bf8d1e 0x3162d380128183 0x4a064cbcb0025) (w 0x1e2c00940cb972e 0x356621801281a3 0x4a06ccb270025 0x13c009407180e2)) (q (w 0x13e015847e8027 0x26ba003cc0b000d 0x32c400c40dd8366 0x3be00a814c81bf) (w 0x14665880510eb9 0x188c31080ed17d5 0x6f411a858c81db 0x18bc1ba8b2107a6))) (q (q (w 0x1f8a079c523158a 0x1cc3ae810317e2 0x191449b80f3053e 0xc3409e40f381be) (w 0x4d407982250302 0x19c46940fd81be 0x135409a80fd1962 0x3f665881a101be)) (q (w 0x3fe29685270b8d 0xaf408888591501 0x9a42918ac101da 0xf1c5808488821b) (w 0x191449b80d30eba 0x1cc63e81119962 0x3f414f8cb1021a 0x260c17c86450d6e))))) (q (q (q (q (w 0x187208ac0f301be 0x11042ee8a77152e 0x305c05e8495086a 0x1adc13480ed057a) (w 0x37c4c182f90c8a 0x63409040f381e6 0x2dd40ad875d002e 0x98c4868311002f)) (q (w 0x1adc49b811b057e 0x9a407f86450cd2 0x46c161898305f2 0xa7c08a80f300e6) (w 0x135407e822b0ade 0x3ac43940f381be 0x3ba07ecae315f2 0xc3c067865b047e))) (q (q (w 0x13ec07b8c67041e 0xbe407f8645126e 0x23ea067c2691306 0x3fc09a80ef80c6) (w 0x3cc2b7898305f2 0x44c316411584d2 0x4660f3804f1952 0x161c1d980891411)) (q (w 0x25cc4e981f30206 0x9a40f3887d062a 0x45429180f31962 0x315400a8af88113) (w 0xbe407f8063189a 0x9a43228983126e 0xbe407f80ee802b 0x222077c2691306)))) (q (q (q (w 0x1ca044c1150456 0x1840394085810a 0x9c02888730912 0x24dc6588875053e) (w 0x3544be40278c8a 0x200404280030972 0x191449b829f006e 0x246407581d0810b)) (q (w 0x24943668085062a 0x45607988fa81d7 0x246418a87e303a1 0x3ac08a89250d9a) (w 0x178a075c13501e6 0x228c04780f1007a 0x24dc0e8810f11ce 0xa840c8898314a6))) (q (q (w 0xafc57a82670546 0x1d040ed86450cd2 0x1e0404a86cd1232 0x15bc47d8315124a) (w 0x37c079860d01d6 0x2bda044c1350112 0x13404440eb8e52 0x1341158088809b)) (q (w 0x21cc2448060809b 0x9f4441838500c3 0x1cc07e80bd0926 0x24dc026829f00a2) (w 0x21d465880df0c8a 0x2c404240519962 0x15bc00a806307ee 0x9a407f804d04fa))))))) (q (q (q (q (q (q (w 0x14406f898305f2 0x2be401c807280a3 0x220c0428c5505da 0x103c0588645126e) (w 0x32c406f804d07ee 0x27c5d74039853e 0x2464044c2bd010b 0x24943668039004e)) (q (w 0x9e02880df009a 0xf4c2c2821b15b9 0x125201cc52304fa 0x11242c681971496) (w 0x14600183d301aa 0x3565da8977129d 0x161c1da858f0cd5 0x188a078c1f30b1a))) (q (q (w 0x60a04fc09f16f2 0x9a079c09f057a 0x9e0268cb10202 0x3f643980d3136d) (w 0x9a08acb8900e5 0x2f6a013c04d0832 0x344410b830d0bfe 0x2c2c0f98bbb060a)) (q (w 0x47630b859d1442 0x48610d8c8f06e9 0x21d443780491105 0x22c46c41239016) (w 0x48c03188a91066 0x47409080730117 0x260c33482f901fe 0x18342b7829f0c8a)))) (q (q (q (w 0x32c413485230c2e 0x486026802701be 0x142425181d5016d 0x1df40ad86b301ae) (w 0x3a4027887501a6 0x1adc49287810d0e 0x260c17c80ff0c8a 0xed41fd40b784d2)) (q (w 0x2dc4b981f30b1a 0x79c4b58a5303f6 0x9a404189391306 0x130c4a58c1b06fe) (w 0x18346588121009e 0x148c013804d01be 0x21cc3bf88828107 0x15bc00a8cb110ea))) (q (q (w 0x148c0418ba301af 0x2e8c08c8027009a 0x9c0268cb10106 0x18c43740838a46) (w 0x260c17c80ff1152 0x31c44b412184d2 0x20d407640c7858a 0x69c27787a281db)) (q (w 0x21bc09180731422 0xa7c0138cb110ee 0x27a094c04d0106 0x2be415e8103151a) (w 0x9c45481171232 0x13424389250d9a 0x87c04e409f81be 0x11a004c68f0012))))) (q (q (q (q (w 0x294c0fd88ed01a6 0x254024409d9306 0x1cc0fd809d062a 0x294c49287810012) (w 0x4a404f84bb1306 0x37c026829f090e 0x5c43ef40498106 0x30f45bd412b8e82)) (q (w 0x249436687df058a 0xf41508534825b 0x2bd4087810b047e 0xb0c15f81d1011e) (w 0x24643ea87bf0fa6 0x4ac096817b062a 0x1b34306856f0092 0x19143348937124a))) (q (q (w 0x4a404f898314a6 0x20c06f804d090e 0x1cc1518046807b 0xb0c15f800915ea) (w 0x5ec18a89190fa2 0x233446788d90772 0x4a404f803d1036 0xa7c2b784bb090e)) (q (w 0x2494366804d0106 0x2606f86450cd2 0x2426a80310251 0x37c04180271962) (w 0x3ac2f984ee8013 0xdfc4c18a53053e 0x13c261894b1836 0x13465880830012)))) (q (q (q (w 0x13f2004c02701be 0x86c53e842b191e 0x1adc004804d021a 0x9c4c182f90c8a) (w 0x2e8a01ec0df1962 0x4440394049823a 0x9c01e8c7d053e 0x3b4096403d9962)) (q (w 0x20e134898305f2 0x191433486b705b5 0x260c17c826901fe 0x484419808300e6) (w 0x9a407f804900c6 0x19144c1866905f2 0x9c06f856f1962 0xa7c02685230192))) (q (q (w 0x34c41f403d807a 0x32c403f80f88093 0xdc02380e680c7 0x11e4c18a5303f6) (w 0x76c15f8af50546 0xc543a08919012a 0x12ec04f809d02f6 0x1e0436684870ade)) (q (w 0x1cc3228669124a 0xf4031829f195e 0x37c02680270012 0x2ed4023889880ff) (w 0x2bd41518645126e 0x246404a81db057e 0xbb40bd83150e82 0x32bc039806300fe)))))) (q (q (q (q (q (w 0x1b343c089370cd2 0x9c2b789250c8a 0x1340048487053e 0x22013c0df007a) (w 0x84004c0270456 0x6341ad40219962 0x28dc188830f03a6 0x191435b818101ee)) (q (w 0x9a44c182f901fe 0xf65ab85c6804f 0x171a026c52f004d 0x18e4c182f904d2) (w 0x303410e83d3000d 0x1f45608adf17ba 0x5cc2a640079962 0x2f740058c0d043a))) (q (q (w 0x2b7c422400b95be 0x2c2d183ed1476 0x302a003cac1000e 0x1774031400b97ba) (w 0x1c28a8a9100c7 0x1c00580090042 0x2a92005c0090042 0x1c005851500c6)) (q (w 0x151a003c0090042 0x16cc2c280c110ce 0x24003818b17f6 0x212450b81948017) (w 0x1514145802f0066 0x2c2ac8ad10142 0x2e00480070042 0x1dbc50b8c93032d)))) (q (q (q (w 0xf3c1f6870709a2 0x172a005c0090016 0xbe4134883d1506 0x162c0f9802f9306) (w 0x32c4045403387a6 0x3fc003860d0ade 0x844c182f904d2 0x7cc2c1802e80c7)) (q (w 0x262c310402f8a2a 0x1a1c2e385dd0396 0x32c4019806304d2 0x1bc03985b30a2a) (w 0xa7c00480070016 0xce010898305f2 0x2f445378d1d085d 0x18c2bf83c880c7))) (q (q (w 0x1c01080330142 0x162a019c00b0012 0xcc1e7800b005e 0x2f5a005c00713f2) (w 0xcc0058c650e2a 0x21f2005c0090042 0x1c2b78cb1002a 0x32c408c40158016)) (q (w 0x5600a80070016 0x2e005800701ad 0x1a1c2ac845113e1 0x540038cb10016) (w 0x2f82005c0210012 0x5663581cb05d2 0x1c43e856f01dd 0x12ac16f402f9962))))) (q (q (q (q (w 0x2c0048021005e 0x6bc629897a8067 0xf4c00180331962 0x7543f740638012) (w 0x7e434e815b0d66 0x206c134804f0ade 0x1cec02086b7119a 0x236418a89730c8a)) (q (w 0x1c09a826902ce 0x106019800b040a 0x29bc12988290441 0x18c020c04105be) (w 0x2c00380090042 0x1c740d980a480c7 0x9040148a9b19d2 0x21cc26d843b1296))) (q (q (w 0x1c65888751106 0x22dc0318033009e 0x374674406f8016 0x90401480d304aa) (w 0x22dc0278cb11296 0x9a40b388d9062a 0xcc005800700de 0x84005804100c6)) (q (w 0x8a2005c0070012 0x11426f84e10132 0x3f421d82e50912 0x32c443b888310e6) (w 0xfdc003852f0ade 0x240be805700e6 0x23ea014c269053e 0x2e43e74033800e)))) (q (q (q (w 0x31c06a80490083 0x15c03980290066 0xa7c004800b02fa 0x32c403a402984d2) (w 0x106400580290067 0x45455440298016 0x9a414f806d0c0a 0xa4658886f0f46)) (q (w 0x10ac63582bd168a 0xbc0108009000e 0xaf402640078016 0x840178c6b000e) (w 0x8ac00540078012 0x3141ba4007800e 0x3c0e48127019a 0x32c06c8bf5103a))) (q (q (w 0xa2428f837d0316 0x1c14f80210017 0x74469400f8012 0x21f4004800f1962) (w 0x157c1d8400f9962 0x2b7c57083cf06ea 0x38c056805f0316 0x8428f8289001e)) (q (w 0x3e003829f0012 0xfbc26881f302b1 0x1c0a980ad006a 0x191435b829f0012) (w 0x9540f14029801e 0x191433480291952 0xc8409a8167062a 0x32c44a5868703ce)))))))) (q (q (q (q (q (q (q (w 0xac005851f0512 0xa7c0048021000e 0x3c0a98513001e 0xb42f98a608017) (w 0x2c2ac8af71236 0x2401080070a3e 0x1ac3ae4007853e 0x24dc658887b14d6)) (q (w 0x172004c0070c8a 0x1cb2005c493072a 0xc005800f865e 0x304c15e86b28017) (w 0x2ba41ba86450d6e 0x1cc06f800706d6 0x86134829f0016 0x196a001c003001d))) (q (q (w 0x1acc11f85e703aa 0x318c054875d02b6 0x202c441887b14d6 0x191435b8937053e) (w 0x9a407f8ae50e96 0x5a2007c98305f2 0x1dac1d685170152 0x8fc087804b057e)) (q (w 0x34c5ba875d0d66 0x1d2c32286b7126e 0xbe413480ff15ca 0x7ac4b987b71306) (w 0x2bc41388e711f6 0x1adc49286cd001e 0xa007c2690c8a 0x1cc010800f0022)))) (q (q (q (w 0x1c14f8cb10016 0x2001c0df0c1a 0x21d443d8a6b00d6 0x189c0038cb110f2) (w 0x32c400d88d28003 0x2e658800310fa 0x1f8c070834713a5 0x209c47388ef03d6)) (q (w 0x9a407f8ae50e96 0x4003898305f2 0x2c06f86270c1a 0xa7c03d8134801f) (w 0x4da005c00f0016 0x75411386b9021e 0x34c0ad86b3031a 0x3fc02786450d6e))) (q (q (w 0x3e4c182f904d2 0x1d2c2ef80a90bce 0x172c21f85c715ca 0x9a44c182f90a2e) (w 0x29c0f34011809e 0x3a451a8ca90022 0x130c343851704d2 0x32c4005804f194e)) (q (w 0x2e003898305f2 0x294c413809311cd 0x9a407f8ae50e96 0x62008c98305f2) (w 0x860058cb11916 0x29c014c35d11cd 0x9a4003898305f2 0xb1401b80e6805b))))) (q (q (q (q (w 0x244451402f804e 0xc0168cb110fa 0x1cc5908a768007 0xb62e385570bba) (w 0x318c01685df1101 0x220c439887b14d6 0xd64c182f910f2 0x145c06f802d1189)) (q (w 0x2bc4c182f9005e 0x2c0018269006a 0x1c0108cb1053e 0x39408f8c168043) (w 0x21c5b582c71062 0x7ac45180110052 0x189c43e88e711de 0x1adc49286cd1962))) (q (q (w 0x1d2c4c18a530c8a 0x46010800715ca 0x44170801f03d1 0xa7c658800304d2) (w 0x260c17c89250d9a 0x8ac0054003800e 0x6dc1a840038006 0x24c429b843f03b2)) (q (w 0x2a407285cb0bce 0x21ec5358c6318fa 0x202c43c888310de 0x2b943a58a53053e) (w 0x260c17c826901fe 0x2dd401d875c8017 0x12008c15b01a6 0x4403940059962)))) (q (q (q (w 0x1adc13480968023 0x10d424a80bd0c8a 0x9a431085dd0882 0x140088027057a) (w 0xc297829f026a 0xe32286b7126e 0x18340d98b6f016d 0x32c4405801902b6)) (q (w 0x191435b804f0a4a 0x6840014005800e 0xa3431240039962 0x1352008c9b10176) (w 0x7200fc0df0006 0x1a3c030401d9962 0x7c47d40219962 0x1a3c04e80728053))) (q (q (w 0x2fa016c8a90976 0x209c47787e301b6 0xc5448c809503a2 0x1834001829f0052) (w 0x1b34290813501be 0xbe00389250f02 0xc0e880db0fc5 0x2540c080df0c1a)) (q (w 0x4d418a89250f02 0x1cc00388ef104e 0xa4017829f00ae 0x234c09a802f003a) (w 0xc52b88d28007 0xdc09240039962 0x1f6200ec1350006 0x7c00e812d02f6)))))) (q (q (q (q (q (w 0xe001822b026a 0x6d407080cf11a1 0x1adc51b8027031a 0x3fc572874b0c8a) (w 0x764c182f904d2 0x234400fc27d00cd 0x1c00180df1962 0xbe05585408053)) (q (w 0x19143348517007e 0xbe413480ff14a6 0x233a01ac2c31306 0xc06f8cb1003e) (w 0x1b9c0a4401f8002 0xd40b4818d0eda 0xb0c014801f0a2e 0x189c003801d057e))) (q (q (w 0x260c17c8a530c1a 0x6000826901be 0x19a428b805b005d 0x2b943a58a530c8a) (w 0x260c17c826901fe 0x4008401f8586 0x37c003829f0a42 0x28dc15e861e8003)) (q (w 0x151c5f081b30bfe 0x1564084852515be 0x1adc003800100a6 0x606f80030c8a) (w 0x3445f085ff1651 0x156408480070a4a 0x15644e0800301be 0xc345268a7c8053)))) (q (q (q (w 0x2d54039402f8302 0x32c453580090b96 0x260c17c8007053e 0x1adc60b80bd04d2) (w 0x4001802f0c8a 0x84c182400981be 0x1db434581f518a2 0x29ac142816903be)) (q (w 0x202c43d838310f2 0x3fc52986450cd2 0xa017c98305f2 0x2415e8001137a) (w 0xa7c290801101be 0x1ff2000c0df000e 0x32c40008559002a 0x37c0018109053e))) (q (q (w 0x402a804e8003 0x63c00f84c28013 0x240178349060a 0x32c4322866904d2) (w 0x9406f860d0c4e 0x41158001000e 0x1c14f85210022 0xc06f802901be)) (q (w 0x220466c83828003 0x24dc03480428013 0x1acc08a40158c8a 0xa6134829f182e) (w 0x1bb457c810b0885 0x5c0d180c30712 0x10d401481df0d72 0x17942f380a90b96))))) (q (q (q (q (w 0xe0c43c8a6b1106 0x1adc49b880b10f6 0x2b943a58a530c8a 0xbe413480ff0c1a) (w 0x246400e40179306 0x23b200ec9250d9a 0x3ea00fc833003e 0x25cc0c4818f040e)) (q (w 0xb0c00f83150e82 0x2bc00e801f857e 0x19143348937002e 0xbe413480ff0c1a) (w 0x20cc070401d9306 0x24943668919004e 0x9a407f8ae50e96 0x72014c98305f2))) (q (q (w 0x37c00380011962 0x179c21f800e803b 0x2a42e385cb0bbe 0x130c343851701d2) (w 0x940278cb103ce 0x1d2c4c182f9003a 0x9a4003800115ca 0x28c0058072801f)) (q (w 0x2e14f8c630bba 0x10d40058033002d 0x29ac13485cb0012 0x260c17c800f1962) (w 0xa2004c0070002 0x24dc06f860d003e 0x2405786450cd2 0x260c17c826901fe)))) (q (q (q (w 0x3c11580070002 0x2e51f8bae8013 0x231c3ae88730206 0x220c01080730246) (w 0xa7c658887710ea 0x24dc00485210006 0x3e00380010c8a 0x1a3c4578baf0019)) (q (w 0x46c6338073017a 0x240038521053e 0x21400140178006 0xb4006401d8012) (w 0x236400b82bd003a 0x1c2908001053e 0xc00780df0012 0x158c4ef84d0801b))) (q (q (w 0x2240188a3f0c46 0xaf400480031962 0x246418a81d10206 0x37c00689250d9a) (w 0x1064001400d801e 0x12ec08b80b2801f 0x21e4007886f0136 0x148414f8cb11016)) (q (w 0x2002007c009000e 0x1ca00bc12d16ee 0x45c34780b5008e 0xdc0048521053e) (w 0xc540e8811302f6 0x1c49286cd1232 0xaf408980850082 0xc540bd891903a2))))))) (q (q (q (q (q (w 0x240018037002e 0x37c00089250d9a 0x13ba006c00d001e 0x32a2007c94b00b2) (w 0x107460d800f0e2e 0x13c290894b0986 0x240018cb1004a 0x2606f800d000e)) (q (w 0x26004822b0019 0x2b440d9808d146d 0x191435b800d8a4a 0x163c3608630801f) (w 0x1e4492878117a2 0x347427e40179106 0xa7c02b898d0102 0xc00480df001e))) (q (q (w 0x1da007ccb1000e 0x5c0078073011a 0x24dc00480df053e 0x400186450d6e) (w 0x14004400f9962 0x3c0008cb11106 0x5e54a894a800b 0xc658800f000a)) (q (w 0x271a002c0df0012 0x2406f8005001a 0x1c00186450d6e 0x14bc0468026800b) (w 0x37c0048003000a 0xac080828a801b 0x1c6588525001a 0xc06f80090002)))) (q (q (q (w 0x263408d8072801b 0xc14f80f70472 0x3400280df0012 0x2400180df011a) (w 0x24658800d002e 0x192002c0df0006 0x29f422f8a7501ea 0x1494289831918d6)) (q (w 0x1406f829f1962 0xc00380010012 0xc00480df138e 0x26a44328001800a) (w 0x16000840c8007 0x2022003c40f0071 0x2f42498495089a 0x26028885b033a))) (q (q (w 0x10ec26d80f1020d 0xf84003885b171a 0x214c43583150012 0x86c1ba852317ea) (w 0x103c00083f70162 0x21740018cb10032 0x3cc42d40078002 0x214c42e80070562)) (q (w 0xfdc20780b110d6 0x40018cb10032 0x1c20c8002800f 0x260588012800f) (w 0x32c4429800307ee 0x32c400c80070002 0xf141328846800f 0x31442be83050b22))))) (q (q (q (q (w 0xc0401e400d8152 0xaf40ed8113001a 0x1d2c58983150c96 0x21ac5e0866905f2) (w 0x260c57280150d9a 0x209449280b10c8a 0x218c42f880710a6 0x32c400c800110c2)) (q (w 0x40c0058b8c801b 0x34008886b0c96 0xfdc00c841d0f42 0x218c65888530006) (w 0x1e00380010a42 0xc1fb80090031 0x1c0008cb110a6 0x1e000840d1352))) (q (q (w 0x260008cb10e3d 0xc442e801b0045 0x1c0008cb11352 0x1de42b8400b8012) (w 0x24dc10381db04fe 0x51c0c0890d0e76 0x1f9c08283130c8a 0x4403885f10ae)) (q (w 0x2c06f4007800e 0x465a80068017 0x1e4d480090016 0x465889a900e1) (w 0x26a4009400b8006 0xc00080090016 0x2800701be 0x0)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h15 h23 h29 h55 h56 h59 h61 h95 h97 h104 h108 h110 h114
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u40 := (R u104 Z2011 104)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2386820 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3960,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z1071 u93 93),(R (R Z1983 u40 40) u55 55),Z3007⟩,⟨⟨Z345,Z4077,Z345,Z345⟩,(R u18 Z1297 18),Z2174,Z3464⟩,⟨⟨(R Z617 u108 108),Z4167,(R Z617 u108 108),(R Z617 u108 108)⟩,(R u29 Z1464 29),(R u63 Z2399 63),Z3703⟩,⟨Z821,Z1764,Z2736,Z3873⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4006,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1115 82),(R u104 Z2052 104),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨(R u1 Z426 1),Z4109,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1343,Z2227,Z3524⟩,⟨(R (R Z670 u79 79) u93 93),Z1515,(R (R Z2537 u97 97) u114 114),Z3749⟩,⟨(R u18 Z894 18),Z1799,Z2783,Z3901⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4024 u23 23),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1210,Z2083,(R (R Z3229 u110 110) u128 128)⟩,⟨⟨(R u15 Z517 15),Z4127,(R u15 Z517 15),(R u15 Z517 15)⟩,Z1398,Z2285,Z3593⟩,⟨(R u15 Z729 15),(R u127 (R u95 Z1597 95) 127),Z2624,Z3794⟩,⟨Z952,Z1868,Z2922,Z3921⟩⟩,⟨⟨⟨Z287,Z4044,Z287,Z287⟩,(R u29 Z1236 29),(R Z2114 u97 97),Z3328⟩,⟨⟨(R Z559 u79 79),Z4149,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1429,Z2337,Z3637⟩,⟨(R u15 Z784 15),(R u34 (R u1 Z1666 1) 34),Z2682,Z3835⟩,⟨(R u82 Z997 82),Z1905,Z2968,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3984,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1081 18),(R u104 Z1991 104),(R Z3016 u114 114)⟩,⟨⟨(R u104 Z386 104),Z4083,(R u104 Z386 104),(R u104 Z386 104)⟩,(R u18 Z1308 18),(R Z2193 u59 59),Z3489⟩,⟨(R u29 Z628 29),(R (R (R u29 Z1471 29) u31 31) u61 61),Z2448,Z3718⟩,⟨(R Z827 u79 79),Z1770,(R Z2749 u119 119),Z3880⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4010 u56 56),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1126,(R u104 Z2056 104),Z3194⟩,⟨⟨(R u65 Z446 65),Z4113,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1363 u31 31) u59 59),Z2231,Z3553⟩,⟨Z698,Z1539,(R u34 (R u18 Z2557 18) 34),Z3760⟩,⟨(R u82 Z903 82),(R Z1824 u40 40),Z2793,Z3907⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4029 u23 23),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1215,Z2091,(R u63 Z3267 63)⟩,⟨⟨(R u15 Z524 15),Z4131,(R u15 Z524 15),(R u15 Z524 15)⟩,Z1403,(R Z2302 u61 61),Z3598⟩,⟨(R (R u15 Z745 15) u31 31),Z1618,(R Z2643 u119 119),Z3801⟩,⟨Z964,Z1877,(R (R Z2935 u59 59) u61 61),Z3926⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4048,(R u15 Z302 15),(R u15 Z302 15)⟩,(R u29 Z1248 29),(R u34 Z2119 34),Z3339⟩,⟨⟨Z565,Z4155,Z565,Z565⟩,Z1436,Z2343,Z3644⟩,⟨Z789,(R u34 Z1720 34),(R Z2696 u114 114),Z3841⟩,⟨(R u82 Z1009 82),(R u34 Z1924 34),Z2978,Z3946⟩⟩⟩,⟨⟨⟨⟨Z88,Z3994,Z88,Z88⟩,(R u18 Z1089 18),(R u104 Z2041 104),Z3087⟩,⟨⟨(R u104 Z399 104),(R Z4095 u56 56),(R u104 Z399 104),(R u104 Z399 104)⟩,(R u82 Z1323 82),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3496⟩,⟨(R u15 Z633 15),(R u29 Z1502 29),(R Z2460 u40 40),Z3724⟩,⟨(R u18 (R u1 Z838 1) 18),Z1781,Z2761,Z3884⟩⟩,⟨⟨⟨Z172,Z4014,Z172,Z172⟩,(R u95 Z1163 95),(R u104 Z2060 104),(R Z3199 u61 61)⟩,⟨⟨(R u65 Z452 65),Z4118,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u95 Z1368 95),Z2236,Z3574⟩,⟨Z714,Z1545,Z2597,Z3765⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u104 (R u98 Z1838 98) 104),(R Z2804 u114 114),Z3912⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4033 u23 23),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1223,Z2097,(R u63 Z3274 63)⟩,⟨⟨(R u15 Z530 15),Z4136,(R u15 Z530 15),(R u15 Z530 15)⟩,Z1412,(R (R (R Z2326 u110 110) u111 111) u125 125),Z3616⟩,⟨(R (R u15 Z750 15) u31 31),(R Z1630 u31 31),Z2655,Z3809⟩,⟨Z970,Z1887,Z2948,Z3931⟩⟩,⟨⟨⟨(R u15 Z318 15),Z4068,(R u15 Z318 15),(R u15 Z318 15)⟩,Z1265,(R u34 Z2134 34),Z3385⟩,⟨⟨Z593,Z4159,Z593,Z593⟩,Z1440,Z2355,Z3670⟩,⟨Z796,(R u98 Z1736 98),Z2706,Z3849⟩,⟨Z1021,(R u104 (R u98 Z1943 98) 104),Z2992,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3998,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1107 82),(R u104 Z2045 104),(R Z3096 u59 59)⟩,⟨⟨(R u1 Z420 1),Z4104,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1332 82),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3505⟩,⟨Z653,(R u29 Z1507 29),Z2511,Z3737⟩,⟨(R u82 (R u65 Z864 65) 82),Z1792,(R Z2776 u56 56),Z3896⟩⟩,⟨⟨⟨Z194,(R Z4019 u23 23),Z194,Z194⟩,Z1182,Z2067,(R (R (R Z3224 u110 110) u125 125) u128 128)⟩,⟨⟨(R Z509 u66 66),Z4122,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1381,Z2247,Z3582⟩,⟨(R Z722 u110 110),(R Z1549 u93 93),(R (R Z2616 u55 55) u59 59),Z3787⟩,⟨(R Z938 u23 23),Z1855,(R u104 Z2904 104),Z3916⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4039,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1227,Z2106,Z3321⟩,⟨⟨Z547,Z4140,Z547,Z547⟩,Z1423,Z2331,Z3620⟩,⟨(R u15 Z780 15),(R u95 Z1638 95),Z2678,Z3817⟩,⟨(R u18 Z974 18),Z1898,(R (R Z2961 u123 123) u125 125),(R Z3936 u56 56)⟩⟩,⟨⟨⟨Z332,Z4073,Z332,Z332⟩,(R Z1283 u93 93),(R u98 Z2163 98),Z3451⟩,⟨⟨(R Z613 u108 108),(R Z4163 u56 56),(R Z613 u108 108),(R Z613 u108 108)⟩,Z1445,(R u63 (R u15 Z2392 15) 63),Z3684⟩,⟨Z816,Z1751,(R (R Z2722 u55 55) u61 61),Z3860⟩,⟨(R Z1046 u23 23),Z1971,Z2998,Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3981 u23 23),(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1074 u93 93),(R Z1984 u55 55),Z3010⟩,⟨⟨Z353,Z4078,Z353,Z353⟩,(R u18 Z1299 18),Z2179,Z3465⟩,⟨Z618,(R (R u29 Z1468 29) u31 31),(R u63 (R u15 Z2401 15) 63),Z3704⟩,⟨Z822,Z1765,Z2745,Z3874⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4007,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1119 82),(R u104 Z2053 104),(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨(R u65 Z437 65),(R Z4110 u56 56),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1344,Z2228,Z3525⟩,⟨Z671,Z1516,(R (R Z2538 u97 97) u114 114),Z3756⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1801 34),Z2787,Z3903⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4025 u23 23),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1211,Z2086,(R u63 Z3235 63)⟩,⟨⟨(R u15 Z518 15),Z4128,(R u15 Z518 15),(R u15 Z518 15)⟩,Z1399,(R Z2297 u61 61),Z3594⟩,⟨(R u15 Z731 15),(R u95 (R (R Z1600 u79 79) u93 93) 95),Z2636,Z3797⟩,⟨Z953,Z1872,Z2932,(R Z3922 u23 23)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4045,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1239,(R Z2115 u97 97),Z3333⟩,⟨⟨(R Z561 u79 79),Z4151,(R Z561 u79 79),(R Z561 u79 79)⟩,Z1430,Z2339,Z3639⟩,⟨(R u15 Z785 15),(R u34 (R u1 Z1668 1) 34),Z2690,Z3837⟩,⟨(R u82 Z998 82),(R u34 Z1910 34),Z2969,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3987,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1082 18),(R (R Z2010 u111 111) u119 119),(R Z3017 u114 114)⟩,⟨⟨(R u104 Z392 104),Z4085,(R u104 Z392 104),(R u104 Z392 104)⟩,(R u82 Z1316 82),(R Z2195 u59 59),Z3491⟩,⟨(R u29 (R u15 Z630 15) 29),(R (R (R u29 Z1473 29) u31 31) u61 61),(R Z2456 u40 40),Z3719⟩,⟨(R Z828 u79 79),Z1777,(R (R Z2750 u119 119) u125 125),Z3881⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4011,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1156,(R u104 Z2057 104),Z3195⟩,⟨⟨(R u65 Z447 65),Z4114,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1364 u31 31) u59 59),Z2232,Z3559⟩,⟨Z700,Z1540,(R u34 (R u18 Z2560 18) 34),Z3762⟩,⟨(R u82 Z906 82),(R u104 (R u98 Z1826 98) 104),Z2794,Z3908⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4030 u23 23) u56 56),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1216,Z2093,(R u63 Z3268 63)⟩,⟨⟨(R u15 Z525 15),Z4132,(R u15 Z525 15),(R u15 Z525 15)⟩,Z1404,Z2320,Z3613⟩,⟨(R (R u15 Z747 15) u31 31),(R Z1627 u31 31),(R (R Z2645 u119 119) u123 123),Z3803⟩,⟨Z966,Z1880,(R (R Z2938 u59 59) u61 61),Z3928⟩⟩,⟨⟨⟨(R u15 Z305 15),Z4049,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1251,(R u34 Z2122 34),Z3341⟩,⟨⟨Z571,Z4156,Z571,Z571⟩,Z1437,Z2345,Z3651⟩,⟨Z791,(R u34 Z1723 34),(R Z2697 u114 114),Z3842⟩,⟨(R u82 Z1010 82),(R u104 (R u98 Z1932 98) 104),Z2989,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3995,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z1094 18),(R u104 Z2042 104),(R Z3092 u59 59)⟩,⟨⟨Z400,Z4097,Z400,Z400⟩,(R u82 Z1325 82),(R (R Z2218 u108 108) u111 111),Z3498⟩,⟨(R u29 (R u15 Z634 15) 29),(R u29 Z1503 29),(R (R (R (R Z2484 u108 108) u110 110) u111 111) u128 128),Z3726⟩,⟨(R u18 (R u1 Z840 1) 18),Z1789,Z2762,Z3885⟩⟩,⟨⟨⟨Z184,Z4015,Z184,Z184⟩,(R u95 Z1166 95),(R u104 Z2063 104),(R Z3200 u61 61)⟩,⟨⟨Z486,Z4119,Z486,Z486⟩,(R u95 Z1372 95),Z2240,Z3575⟩,⟨(R Z719 u110 110),Z1546,Z2598,Z3769⟩,⟨Z917,(R u98 Z1841 98),(R Z2805 u114 114),Z3913⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4035,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1224,Z2100,Z3317⟩,⟨⟨(R u15 Z531 15),(R Z4137 u56 56),(R u15 Z531 15),(R u15 Z531 15)⟩,Z1413,(R (R Z2327 u110 110) u125 125),Z3617⟩,⟨Z777,(R Z1631 u31 31),Z2656,Z3810⟩,⟨(R u18 Z971 18),Z1892,Z2958,Z3932⟩⟩,⟨⟨⟨(R Z323 u23 23),Z4069,(R Z323 u23 23),(R Z323 u23 23)⟩,Z1271,(R u34 Z2137 34),Z3395⟩,⟨⟨Z594,Z4160,Z594,Z594⟩,Z1441,(R u63 Z2385 63),Z3680⟩,⟨Z797,(R u98 Z1739 98),Z2707,Z3854⟩,⟨Z1023,(R u104 (R u98 Z1944 98) 104),Z2994,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3999,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1108 82),(R u104 Z2046 104),Z3112⟩,⟨⟨(R u1 Z421 1),Z4105,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1334 82),(R (R Z2222 u111 111) u123 123),Z3506⟩,⟨(R (R Z665 u79 79) u93 93),(R u29 Z1509 29),Z2512,Z3739⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1794 u97 97),(R Z2779 u56 56),Z3898⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4020 u23 23),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1196,Z2076,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R Z510 u66 66),Z4123,(R Z510 u66 66),(R Z510 u66 66)⟩,(R Z1391 u123 123),Z2276,Z3585⟩,⟨(R Z723 u110 110),(R Z1550 u93 93),(R (R Z2619 u55 55) u59 59),Z3789⟩,⟨(R Z940 u23 23),Z1860,(R (R Z2907 u119 119) u128 128),Z3917⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4040,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1228,Z2109,Z3323⟩,⟨⟨Z548,Z4143,Z548,Z548⟩,Z1424,Z2332,Z3632⟩,⟨(R u15 Z781 15),Z1644,Z2679,Z3823⟩,⟨(R u18 Z981 18),(R Z1900 u97 97),(R (R Z2964 u123 123) u125 125),Z3937⟩⟩,⟨⟨⟨Z333,Z4074,Z333,Z333⟩,(R Z1286 u93 93),(R (R Z2166 u108 108) u110 110),Z3460⟩,⟨⟨(R Z614 u108 108),(R Z4164 u56 56),(R Z614 u108 108),(R Z614 u108 108)⟩,(R u29 Z1452 29),(R u63 Z2394 63),Z3686⟩,⟨Z818,Z1752,(R (R Z2724 u55 55) u61 61),Z3861⟩,⟨Z1053,(R (R Z1979 u40 40) u55 55),Z3001,(R Z3957 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z3982 u23 23),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1076,(R u104 Z1985 104),(R Z3013 u114 114)⟩,⟨⟨Z359,Z4079,Z359,Z359⟩,(R u18 Z1303 18),Z2185,Z3467⟩,⟨(R u29 (R u15 Z621 15) 29),(R (R (R u29 Z1469 29) u31 31) u61 61),(R u63 (R u15 Z2402 15) 63),Z3706⟩,⟨Z823,Z1766,(R (R Z2747 u119 119) u125 125),Z3875⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4008,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1120 82),(R u104 Z2054 104),(R (R Z3123 u108 108) u128 128)⟩,⟨⟨(R u65 Z440 65),Z4111,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1349,Z2229,Z3546⟩,⟨Z694,Z1526,(R (R Z2539 u97 97) u114 114),Z3758⟩,⟨(R u82 Z901 82),(R u34 Z1802 34),Z2788,Z3904⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4026 u23 23),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1212,Z2088,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u15 Z519 15),(R Z4129 u56 56),(R u15 Z519 15),(R u15 Z519 15)⟩,Z1400,(R Z2299 u61 61),Z3595⟩,⟨(R u15 Z735 15),Z1606,(R (R Z2641 u119 119) u123 123),Z3799⟩,⟨Z962,Z1874,(R (R Z2933 u59 59) u61 61),Z3923⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4046 u56 56),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u29 Z1242 29),(R Z2116 u97 97),Z3335⟩,⟨⟨(R Z563 u79 79),Z4153,(R Z563 u79 79),(R Z563 u79 79)⟩,Z1432,Z2341,Z3641⟩,⟨(R u15 Z786 15),(R u34 (R u1 Z1669 1) 34),Z2691,Z3839⟩,⟨(R u82 Z1000 82),(R u34 Z1911 34),Z2971,(R Z3943 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3988,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1083 18),(R u104 Z2039 104),Z3071⟩,⟨⟨(R u104 Z394 104),Z4091,(R u104 Z394 104),(R u104 Z394 104)⟩,(R u82 Z1319 82),(R Z2196 u59 59),Z3493⟩,⟨(R u15 Z631 15),Z1500,Z2458,Z3721⟩,⟨(R u18 (R u1 Z833 1) 18),Z1778,(R (R Z2752 u119 119) u125 125),Z3882⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4012,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u95 Z1157 95),(R u104 Z2058 104),Z3196⟩,⟨⟨(R u65 Z449 65),Z4115,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1366 u31 31) u59 59),Z2233,Z3561⟩,⟨Z703,Z1541,(R u34 (R u18 Z2561 18) 34),Z3763⟩,⟨(R u82 Z907 82),(R u98 Z1828 98),(R Z2800 u114 114),Z3909⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4031 u23 23),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1217,Z2094,(R u63 Z3270 63)⟩,⟨⟨Z528,Z4133,Z528,Z528⟩,Z1406,(R (R (R Z2323 u110 110) u111 111) u125 125),Z3614⟩,⟨(R (R u15 Z748 15) u31 31),(R Z1628 u31 31),(R (R Z2646 u119 119) u123 123),Z3806⟩,⟨Z967,Z1881,Z2946,Z3929⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4065,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u29 Z1254 29),(R u34 Z2125 34),Z3372⟩,⟨⟨Z586,Z4157,Z586,Z586⟩,Z1438,Z2351,Z3654⟩,⟨Z792,(R u34 (R Z1729 u2 2) 34),(R Z2699 u114 114),Z3847⟩,⟨(R u82 Z1011 82),(R u98 Z1937 98),Z2990,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3996,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1095 18),(R u104 Z2043 104),(R Z3093 u59 59)⟩,⟨⟨Z406,Z4099,Z406,Z406⟩,(R u82 Z1328 82),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3500⟩,⟨(R u29 Z637 29),(R u29 Z1504 29),Z2488,Z3733⟩,⟨(R u82 (R u65 Z859 65) 82),Z1790,Z2763,Z3886⟩⟩,⟨⟨⟨Z185,Z4016,Z185,Z185⟩,(R u95 Z1169 95),Z2064,(R Z3201 u61 61)⟩,⟨⟨Z497,(R Z4120 u56 56),Z497,Z497⟩,Z1375,Z2241,Z3578⟩,⟨(R Z720 u110 110),(R Z1547 u93 93),Z2604,Z3773⟩,⟨Z926,Z1852,(R u104 Z2897 104),(R Z3914 u56 56)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4036,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1225,Z2102,Z3318⟩,⟨⟨Z536,Z4138,Z536,Z536⟩,Z1418,(R (R Z2328 u111 111) u125 125),Z3618⟩,⟨(R u15 Z778 15),(R u95 Z1634 95),(R Z2670 u56 56),Z3813⟩,⟨(R u18 Z972 18),Z1893,(R (R Z2959 u123 123) u125 125),Z3934⟩⟩,⟨⟨⟨Z329,Z4070,Z329,Z329⟩,Z1277,(R u98 Z2151 98),Z3424⟩,⟨⟨Z597,Z4161,Z597,Z597⟩,Z1442,(R u63 Z2388 63),Z3682⟩,⟨Z814,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2710,Z3858⟩,⟨(R u29 Z1032 29),(R u98 Z1950 98),Z2995,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4000,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1109 82),(R u104 Z2047 104),(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨(R u1 Z423 1),Z4106,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1337,Z2224,Z3517⟩,⟨(R (R Z667 u79 79) u93 93),(R u29 Z1510 29),Z2513,Z3741⟩,⟨(R u18 Z890 18),(R Z1795 u97 97),Z2781,Z3899⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4022 u23 23),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1199,Z2077,(R (R (R Z3226 u110 110) u125 125) u128 128)⟩,⟨⟨Z512,Z4124,Z512,Z512⟩,Z1394,Z2281,Z3589⟩,⟨(R u15 Z725 15),(R u127 (R u95 Z1586 95) 127),(R (R Z2620 u55 55) u59 59),Z3791⟩,⟨Z949,Z1866,Z2912,Z3918⟩⟩,⟨⟨⟨Z275,Z4041,Z275,Z275⟩,Z1234,(R Z2111 u97 97),Z3325⟩,⟨⟨Z554,(R Z4145 u56 56),Z554,Z554⟩,Z1427,Z2333,Z3633⟩,⟨(R u15 Z782 15),(R Z1658 u128 128),Z2680,Z3830⟩,⟨(R u18 Z983 18),(R Z1901 u97 97),Z2965,Z3938⟩⟩,⟨⟨⟨Z336,(R Z4075 u56 56),Z336,Z336⟩,(R Z1287 u93 93),Z2170,Z3462⟩,⟨⟨(R Z615 u108 108),Z4165,(R Z615 u108 108),(R Z615 u108 108)⟩,(R u29 Z1453 29),(R u63 Z2396 63),Z3688⟩,⟨Z819,Z1754,(R (R Z2726 u55 55) u61 61),Z3866⟩,⟨Z1065,(R Z1980 u40 40),Z3003,Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3983,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1077 18),(R u104 Z1988 104),(R Z3015 u114 114)⟩,⟨⟨(R Z377 u40 40),Z4081,(R Z377 u40 40),(R Z377 u40 40)⟩,(R u18 Z1306 18),(R Z2191 u59 59),Z3488⟩,⟨(R u15 Z622 15),(R (R (R u29 Z1470 29) u31 31) u61 61),Z2435,Z3716⟩,⟨(R Z824 u79 79),Z1769,(R (R Z2748 u119 119) u125 125),Z3879⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4009 u56 56),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1121 82),(R u104 Z2055 104),Z3177⟩,⟨⟨(R u65 Z443 65),Z4112,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1362 u31 31),Z2230,Z3547⟩,⟨Z695,Z1538,(R u34 (R u18 Z2551 18) 34),Z3759⟩,⟨(R u82 Z902 82),(R u34 Z1813 34),Z2789,Z3906⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4028 u23 23),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1214,Z2089,(R u63 Z3265 63)⟩,⟨⟨Z522,Z4130,Z522,Z522⟩,Z1401,(R Z2300 u61 61),Z3596⟩,⟨(R u15 Z737 15),Z1617,(R (R Z2642 u119 119) u123 123),Z3800⟩,⟨Z963,Z1875,(R (R Z2934 u59 59) u61 61),Z3925⟩⟩,⟨⟨⟨Z300,Z4047,Z300,Z300⟩,(R u29 Z1247 29),Z2117,Z3337⟩,⟨⟨(R Z564 u79 79),(R Z4154 u56 56),(R Z564 u79 79),(R Z564 u79 79)⟩,Z1433,Z2342,Z3642⟩,⟨(R u15 Z787 15),(R u34 Z1719 34),Z2693,Z3840⟩,⟨(R u82 Z1007 82),(R u34 Z1922 34),Z2972,Z3944⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3993,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z1087 18),(R u104 Z2040 104),Z3085⟩,⟨⟨(R u104 Z398 104),Z4093,(R u104 Z398 104),(R u104 Z398 104)⟩,(R u82 Z1322 82),Z2211,Z3495⟩,⟨(R u29 (R u15 Z632 15) 29),(R u29 Z1501 29),(R Z2459 u40 40),Z3722⟩,⟨(R u18 (R u1 Z836 1) 18),Z1780,Z2753,Z3883⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4013,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u95 Z1160 95),(R u104 Z2059 104),(R Z3198 u61 61)⟩,⟨⟨(R u65 Z450 65),Z4116,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1367 u31 31) u59 59),Z2235,Z3572⟩,⟨Z705,Z1542,Z2594,Z3764⟩,⟨(R u82 Z910 82),(R u104 (R u98 Z1837 98) 104),(R Z2802 u114 114),Z3910⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4032 u23 23),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1218,Z2096,(R u63 Z3271 63)⟩,⟨⟨(R u15 Z529 15),Z4135,(R u15 Z529 15),(R u15 Z529 15)⟩,Z1407,(R (R (R Z2325 u110 110) u111 111) u125 125),Z3615⟩,⟨(R (R u15 Z749 15) u31 31),(R Z1629 u31 31),Z2647,Z3808⟩,⟨Z969,Z1886,Z2947,Z3930⟩⟩,⟨⟨⟨(R u15 Z315 15),Z4067,(R u15 Z315 15),(R u15 Z315 15)⟩,Z1259,(R u34 Z2128 34),Z3384⟩,⟨⟨Z592,(R Z4158 u56 56),Z592,Z592⟩,Z1439,Z2354,Z3665⟩,⟨Z793,(R u98 Z1735 98),Z2700,Z3848⟩,⟨(R u82 Z1012 82),(R u98 Z1938 98),Z2991,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3997,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1103 82),(R u104 Z2044 104),(R Z3094 u59 59)⟩,⟨⟨(R u1 Z417 1),Z4103,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1329 82),(R (R Z2220 u108 108) u123 123),Z3503⟩,⟨Z651,(R u29 Z1506 29),Z2499,Z3735⟩,⟨(R u82 (R u65 Z862 65) 82),Z1791,Z2773,Z3895⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4017 u23 23),(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1178 u119 119),Z2065,Z3221⟩,⟨⟨Z498,Z4121,Z498,Z498⟩,(R u95 Z1379 95),Z2242,Z3579⟩,⟨(R Z721 u110 110),(R Z1548 u93 93),(R (R Z2615 u55 55) u59 59),Z3774⟩,⟨Z937,Z1854,(R u104 Z2901 104),Z3915⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4038,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1226,Z2103,Z3319⟩,⟨⟨Z542,Z4139,Z542,Z542⟩,Z1420,Z2330,Z3619⟩,⟨(R u15 Z779 15),(R u95 Z1635 95),(R Z2673 u56 56),Z3816⟩,⟨(R u18 Z973 18),Z1894,(R (R Z2960 u123 123) u125 125),Z3935⟩⟩,⟨⟨⟨Z330,Z4071,Z330,Z330⟩,(R Z1282 u93 93),(R u98 Z2152 98),Z3437⟩,⟨⟨Z603,(R Z4162 u56 56),Z603,Z603⟩,Z1443,(R u63 Z2390 63),Z3683⟩,⟨Z815,Z1746,(R (R Z2721 u55 55) u61 61),Z3859⟩,⟨(R u29 Z1043 29),Z1958,Z2997,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4005,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1113 82),(R u104 Z2051 104),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u1 Z424 1),Z4108,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1341,Z2226,Z3521⟩,⟨(R (R Z668 u79 79) u93 93),Z1513,Z2525,Z3745⟩,⟨(R u18 Z891 18),(R Z1796 u97 97),Z2782,(R Z3900 u23 23)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4023 u23 23),(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1205 u23 23) u56 56),Z2080,(R (R (R Z3227 u110 110) u125 125) u128 128)⟩,⟨⟨(R u15 Z513 15),Z4125,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1395,Z2283,Z3591⟩,⟨(R u15 Z726 15),(R u127 (R u95 Z1588 95) 127),Z2623,Z3793⟩,⟨Z950,Z1867,Z2920,Z3920⟩⟩,⟨⟨⟨Z281,Z4042,Z281,Z281⟩,Z1235,(R Z2112 u97 97),Z3327⟩,⟨⟨Z558,Z4147,Z558,Z558⟩,Z1428,Z2335,Z3635⟩,⟨(R u15 Z783 15),(R u34 (R u1 Z1663 1) 34),Z2681,Z3833⟩,⟨(R u18 Z985 18),(R Z1903 u97 97),Z2966,Z3939⟩⟩,⟨⟨⟨Z342,Z4076,Z342,Z342⟩,(R u18 Z1290 18),Z2172,Z3463⟩,⟨⟨(R Z616 u108 108),Z4166,(R Z616 u108 108),(R Z616 u108 108)⟩,(R u29 Z1455 29),(R u63 (R u15 Z2398 15) 63),Z3697⟩,⟨Z820,Z1763,Z2732,Z3868⟩,⟨(R Z1070 u93 93),(R (R Z1982 u40 40) u55 55),Z3004,Z3959⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
