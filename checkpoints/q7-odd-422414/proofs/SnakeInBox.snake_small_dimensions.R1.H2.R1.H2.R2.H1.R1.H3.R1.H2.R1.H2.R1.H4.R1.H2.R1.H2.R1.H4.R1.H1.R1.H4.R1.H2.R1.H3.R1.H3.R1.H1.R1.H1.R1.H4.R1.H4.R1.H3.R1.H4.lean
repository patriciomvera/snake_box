import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s2536705 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 3691405351) (lf 16980549875) (lf 138553095848026)) (node (lf 5570224147) (lf 127007486173319) (lf 3473723) (lf 5570224147)) (node (lf 720663361889681550) (lf 7852499029) (lf 3391869) (lf 720663361889681550)) (node (lf 7315234859) (lf 1908841) (lf 12214255651) (lf 7315234859))) (node (node (lf 11208351879) (lf 33539064422427) (lf 1056863) (lf 11208351879)) (node (lf 47832446984211) (lf 15772246155) (lf 3490127) (lf 47832446984211)) (node (lf 417827) (lf 120960977551514) (lf 113259361976336) (lf 417827)) (node (lf 166029477363750) (lf 130307900137643) (lf 16241680498) (lf 166029477363750))) (node (node (lf 11476885643) (lf 68723570860061) (lf 3547567) (lf 11476885643)) (node (lf 50029859659787) (lf 43435743043599) (lf 3408231) (lf 50029859659787)) (node (lf 6912663591) (lf 6376087583) (lf 14630469656) (lf 6912663591)) (node (lf 1466419) (lf 15906726061) (lf 119859250413626) (lf 1466419))) (node (node (lf 113809185431691) (lf 499761) (lf 3162411) (lf 113809185431691)) (node (lf 8043618172539877081226) (lf 14027448465) (lf 3375473) (lf 8043618172539877081226)) (node (lf 1044931881915957384) (lf 827491) (lf 131951865233436) (lf 1044931881915957384)) (node (lf 6863008549520194945170) (lf 64329148424243) (lf 128656685744206) (lf 6863008549520194945170)))) (node (node (node (lf 1204363) (lf 1396146124410372118) (lf 2007273) (lf 16241279077)) (node (lf 12013723795) (lf 7047028807) (lf 3375425) (lf 12013723795)) (node (lf 2214846489) (lf 1540282755446259734) (lf 3408255) (lf 2214846489)) (node (lf 11879686315) (lf 13282160193960214593576) (lf 13825064995) (lf 11879686315))) (node (node (lf 92918464454791) (lf 1414162721943142426) (lf 1056881) (lf 92918464454791)) (node (lf 86871553228934) (lf 1712331) (lf 3473751) (lf 86871553228934)) (node (lf 1466531) (lf 1810651) (lf 126453501706256) (lf 1466531)) (node (lf 1450033) (lf 129207784521898) (lf 12214362166) (lf 1450033))) (node (node (lf 24740957921293) (lf 139100906021045) (lf 3375389) (lf 24740957921293)) (node (lf 85232590957988797898440714) (lf 12322848423038629232654) (lf 3178857) (lf 85232590957988797898440714)) (node (lf 127005875298439) (lf 1810641) (lf 16241279000) (lf 127005875298439)) (node (lf 32439284424723) (lf 16980484269) (lf 131953878499386) (lf 32439284424723))) (node (node (lf 711647915559436422) (lf 1441222253529661472) (lf 3408175) (lf 711647915559436422)) (node (lf 103914654638235) (lf 16174948497) (lf 3424627) (lf 103914654638235)) (node (lf 3959775243) (lf 1892455) (lf 10940039198) (lf 3959775243)) (node (lf 434227) (lf 1666395641519685682) (lf 14630469718) (lf 434227)))) (node (node (node (lf 1105927) (lf 450613) (lf 14020102025498824900668) (lf 138553901154406)) (node (lf 12080816274) (lf 58829174300683) (lf 3547567) (lf 12080816274)) (node (lf 2214797329) (lf 12765570287955625000986) (lf 3539327) (lf 2214797329)) (node (lf 11879686285) (lf 16175145129) (lf 1335397) (lf 11879686285))) (node (node (lf 2885804043) (lf 846779546229620890) (lf 3227907) (lf 2885804043)) (node (lf 32437673631771) (lf 1810641) (lf 3440987) (lf 32437673631771)) (node (lf 1417385) (lf 14832853149) (lf 138548129792016) (lf 1417385)) (node (lf 925745) (lf 68726792478765) (lf 12214640694) (lf 925745))) (node (node (lf 43432789811215) (lf 139100905906333) (lf 3473695) (lf 43432789811215)) (node (lf 120407060603019) (lf 114363102445710) (lf 3391851) (lf 120407060603019)) (node (lf 7046766631) (lf 1859683) (lf 100066027552796) (lf 7046766631)) (node (lf 92484965266054652776169490) (lf 13577380161132188794928) (lf 14630469699) (lf 92484965266054652776169490))) (node (node (lf 97317584773263) (lf 811075) (lf 3522863) (lf 97317584773263)) (node (lf 1302559) (lf 63227623530515) (lf 3277173) (lf 1302559)) (node (lf 90068884532266470469812234) (lf 1612345848116068390) (lf 10603905054) (lf 90068884532266470469812234)) (node (lf 958517) (lf 134156727894226) (lf 16107044950) (lf 958517)))) (node (node (node (lf 2617434119) (lf 335897) (lf 139104597409980) (lf 133057014022256)) (node (lf 47830836387863) (lf 14698537163) (lf 3244363) (lf 47830836387863)) (node (lf 88521290514576) (lf 120410684874907) (lf 9663963152) (lf 88521290514576)) (node (lf 3288686631) (lf 1630362445917470794) (lf 15704809578) (lf 3288686631))) (node (node (lf 10403029131) (lf 4094124061) (lf 3350935) (lf 10403029131)) (node (lf 50031738724379) (lf 1810573) (lf 3514795) (lf 50031738724379)) (node (lf 1368103) (lf 16980353181) (lf 12214255640) (lf 1368103)) (node (lf 7583703057) (lf 16175177963) (lf 133053121708086) (lf 7583703057))) (node (node (lf 2080497671) (lf 1532087) (lf 3260709) (lf 2080497671)) (node (lf 120409073901723) (lf 1712335) (lf 3178861) (lf 120409073901723)) (node (lf 11879653543) (lf 133606435250403) (lf 119857237147676) (lf 11879653543)) (node (lf 133603213615283) (lf 132506990543024) (lf 13825130574) (lf 133603213615283))) (node (node (lf 7674638256168252833928) (lf 56630687948871) (lf 3424567) (lf 7674638256168252833928)) (node (lf 10551960966121102983182) (lf 133605361344659) (lf 3449251) (lf 10551960966121102983182)) (node (lf 837764100167843978) (lf 127558852821190) (lf 128653464518686) (lf 837764100167843978)) (node (lf 16443220149) (lf 2007157) (lf 126458467762266) (lf 16443220149))))) (node (node (node (node (lf 1138823) (lf 3691405335) (lf 16443662517) (lf 15435874405)) (node (lf 3422773267) (lf 15436726471) (lf 3506491) (lf 3422773267)) (node (lf 1318945) (lf 47834326425623) (lf 3416479) (lf 1318945)) (node (lf 4094042157) (lf 62129454243913) (lf 12215148598) (lf 4094042157))) (node (node (lf 13355835527) (lf 1414163272303001642) (lf 25636634718) (lf 13355835527)) (node (lf 30238650327047) (lf 129207314800843) (lf 3293523) (lf 30238650327047)) (node (lf 811043) (lf 120410617757850) (lf 9664380944) (lf 811043)) (node (lf 166029477363726) (lf 129758144512202) (lf 16912449571) (lf 166029477363726))) (node (node (lf 13624369291) (lf 8389107765) (lf 3383707) (lf 13624369291)) (node (lf 50031738740763) (lf 12322848423588720623686) (lf 3424615) (lf 50031738740763)) (node (lf 6912532487) (lf 6376054863) (lf 15435874328) (lf 6912532487)) (node (lf 63225610018867) (lf 16980517101) (lf 12483076154) (lf 63225610018867))) (node (node (lf 113809185431687) (lf 499745) (lf 3244331) (lf 113809185431687)) (node (lf 85835946946058649289785356) (lf 132505178595473) (lf 3457393) (lf 85835946946058649289785356)) (node (lf 1400875) (lf 860261) (lf 133051376877596) (lf 1400875)) (node (lf 8929043885775664726162) (lf 63228563054643) (lf 131955220676686) (lf 8929043885775664726162)))) (node (node (node (lf 1335435) (lf 12282388647) (lf 1999080) (lf 16912449637)) (node (lf 14161240211) (lf 7047094345) (lf 3408193) (lf 14161240211)) (node (lf 2214846481) (lf 12617996332616565440534) (lf 3441023) (lf 2214846481)) (node (lf 12684992683) (lf 16175145191) (lf 704547) (lf 12684992683))) (node (node (lf 11275411590) (lf 12685107379) (lf 3162371) (lf 11275411590)) (node (lf 1677910037) (lf 1810635) (lf 3490135) (lf 1677910037)) (node (lf 1859747) (lf 16980353243) (lf 128652524994576) (lf 1859747)) (node (lf 401453) (lf 1941613) (lf 113261912113206) (lf 401453))) (node (node (lf 774704907479523466) (lf 139100906021037) (lf 3391773) (lf 774704907479523466)) (node (lf 102815008792731) (lf 114363102478534) (lf 3309929) (lf 102815008792731)) (node (lf 819747502366670982) (lf 1810593) (lf 16912449560) (lf 819747502366670982)) (node (lf 63225878470707) (lf 1974385) (lf 133053390143546) (lf 63225878470707))) (node (node (lf 927828394321764490) (lf 581699) (lf 3440943) (lf 927828394321764490)) (node (lf 8117414157133615939724) (lf 16174948497) (lf 3473779) (lf 8117414157133615939724)) (node (lf 7181131819) (lf 57731273252903) (lf 100066161770526) (lf 7181131819)) (node (lf 4094074931) (lf 1666395090623021106) (lf 827478) (lf 4094074931)))) (node (node (node (lf 1543626759) (lf 450601) (lf 14020102025498824769596) (lf 131957099724906)) (node (lf 1237015) (lf 58829979607051) (lf 3227973) (lf 1237015)) (node (lf 10805829789) (lf 12765570287955624935450) (lf 9663873040) (lf 10805829789)) (node (lf 15906250925) (lf 131957033582760) (lf 15435874339) (lf 15906250925))) (node (node (lf 5033287691) (lf 1548349) (lf 3260675) (lf 5033287691)) (node (lf 50029859676187) (lf 1941713) (lf 3473755) (lf 50029859676187)) (node (lf 1482921) (lf 139103053766813) (lf 10469212184) (lf 1482921)) (node (lf 7583703057) (lf 68727060930605) (lf 126456051843126) (lf 7583703057))) (node (node (lf 5301739535) (lf 851282596235411612) (lf 3490079) (lf 5301739535)) (node (lf 120409073885339) (lf 113813011087502) (lf 3441003) (lf 120409073885339)) (node (lf 401449) (lf 63229100089443) (lf 102265050841116) (lf 401449)) (node (lf 92487031301390908245950482) (lf 13577380161131920359472) (lf 16107044931) (lf 92487031301390908245950482))) (node (node (lf 97317584773261) (lf 1459221260487163970) (lf 3162419) (lf 97317584773261)) (node (lf 17044242358287) (lf 63228026216531) (lf 3309941) (lf 17044242358287)) (node (lf 129205167038635) (lf 1612345298024710182) (lf 119857371365406) (lf 129205167038635)) (node (lf 7852236853) (lf 134156727894194) (lf 16241279062) (lf 7852236853)))) (node (node (node (lf 4764917767) (lf 1531963) (lf 139104597278908) (lf 138554572243056)) (node (lf 47832447000599) (lf 15772278987) (lf 3342667) (lf 47832447000599)) (node (lf 1335331) (lf 120960977617098) (lf 10939924496) (lf 1335331)) (node (lf 3288686607) (lf 1630362445917470762) (lf 16107044899) (lf 3288686607))) (node (node (lf 10403045515) (lf 8389107771) (lf 3449251) (lf 10403045515)) (node (lf 32437673615379) (lf 1062970472298791052) (lf 3162467) (lf 32437673615379)) (node (lf 3691323431) (lf 16980353181) (lf 12482723864) (lf 3691323431)) (node (lf 132503030833297) (lf 132507057873069) (lf 138550679928886) (lf 132503030833297))) (node (node (lf 5301723143) (lf 1532063) (lf 3309861) (lf 5301723143)) (node (lf 120409073868947) (lf 16174948559) (lf 3244397) (lf 120409073868947)) (node (lf 15637749927) (lf 128658297348258) (lf 10469810204) (lf 15637749927)) (node (lf 133603213631667) (lf 132506722107568) (lf 119860592590926) (lf 133603213631667))) (node (node (lf 1204243) (lf 47834057990151) (lf 3522871) (lf 1204243)) (node (lf 10551960966121102950414) (lf 14631461010) (lf 3187075) (lf 10551960966121102950414)) (node (lf 1417261) (lf 127558852821158) (lf 131951999451166) (lf 1417261)) (node (lf 16443154581) (lf 68727329415221) (lf 128657491050586) (lf 16443154581))))) (node (node (node (node (lf 1204359) (lf 3691307031) (lf 16980549813) (lf 15704342629)) (node (lf 5570256915) (lf 13826056326) (lf 3522875) (lf 5570256915)) (node (lf 2214846493) (lf 1540282755446358086) (lf 3359103) (lf 2214846493)) (node (lf 7315267629) (lf 62129454243881) (lf 12482723875) (lf 7315267629))) (node (node (lf 13356032135) (lf 1414163272303001626) (lf 8658067569) (lf 13356032135)) (node (lf 47832447049751) (lf 120410416439435) (lf 3408215) (lf 47832447049751)) (node (lf 1368227) (lf 1810525) (lf 119856431841296) (lf 1368227)) (node (lf 166029477330958) (lf 129758144512170) (lf 16912769148) (lf 166029477330958))) (node (node (lf 13624500363) (lf 8389107757) (lf 3211535) (lf 13624500363)) (node (lf 50031738707987) (lf 12322848423588720623630) (lf 3457383) (lf 50031738707987)) (node (lf 88859811120682653817520134) (lf 6376054815) (lf 15704342552) (lf 88859811120682653817520134)) (node (lf 63225878454323) (lf 139104396091565) (lf 126456320278586) (lf 63225878454323))) (node (node (lf 113810124972175) (lf 8657543217) (lf 3309867) (lf 113810124972175)) (node (lf 85837127663781805736280084) (lf 1974481) (lf 3482023) (lf 85837127663781805736280084)) (node (lf 3959791659) (lf 893029) (lf 138548935098396) (lf 3959791659)) (node (lf 8929061900174174208146) (lf 1666395641519816786) (lf 133054732320846) (lf 8929061900174174208146)))) (node (node (node (lf 1335443) (lf 12282388631) (lf 2072701) (lf 128658296356966)) (node (lf 14161436819) (lf 1663051) (lf 3473729) (lf 14161436819)) (node (lf 2214830105) (lf 1794139) (lf 3473791) (lf 2214830105)) (node (lf 15906218155) (lf 132506789404841) (lf 1335382) (lf 15906218155))) (node (node (lf 11275468937) (lf 12685107371) (lf 3187075) (lf 11275468937)) (node (lf 1269787) (lf 1941707) (lf 3539287) (lf 1269787)) (node (lf 368681) (lf 14832853149) (lf 131951059927056) (lf 368681)) (node (lf 401449) (lf 68727060930667) (lf 12214517814) (lf 401449))) (node (node (lf 1171471) (lf 139100906021021) (lf 3359007) (lf 1171471)) (node (lf 120407194837147) (lf 936862535504150670) (lf 3342697) (lf 120407194837147)) (node (lf 1035927981128999074) (lf 1712289) (lf 86871887822876) (lf 1035927981128999074)) (node (lf 63225610002451) (lf 62129722695729) (lf 138550948364346) (lf 63225610002451))) (node (node (lf 927828394321764486) (lf 614467) (lf 3457327) (lf 927828394321764486)) (node (lf 8117414155484147122316) (lf 1728595) (lf 3506547) (lf 8117414155484147122316)) (node (lf 7181000715) (lf 1612345848116297798) (lf 102265185058846) (lf 7181000715)) (node (lf 7852171315) (lf 134706483716275) (lf 15435874390) (lf 7852171315)))) (node (node (node (lf 2617368583) (lf 450585) (lf 14020102025498287898684) (lf 133056611369066)) (node (lf 47830433718291) (lf 12175256455500754599946) (lf 3342661) (lf 47830433718291)) (node (lf 10805829777) (lf 12765570287405265141786) (lf 85771570872336) (lf 10805829777)) (node (lf 15906349229) (lf 1925227) (lf 15436374118) (lf 15906349229))) (node (node (lf 2885902347) (lf 4094124085) (lf 3293443) (lf 2885902347)) (node (lf 32437539397651) (lf 1712269) (lf 3490139) (lf 32437539397651)) (node (lf 1482925) (lf 2072797) (lf 10603446296) (lf 1482925)) (node (lf 7583703085) (lf 13429788193594314358828) (lf 128655075131446) (lf 7583703085))) (node (node (lf 2080497675) (lf 1135011022429913244) (lf 3522847) (lf 2080497675)) (node (lf 120407194820755) (lf 1712209) (lf 3457387) (lf 120407194820755)) (node (lf 7046832169) (lf 106993846205060452603936802) (lf 113260167282716) (lf 7046832169)) (node (lf 92487031319405306755432466) (lf 132506990739664) (lf 16241279043) (lf 92487031319405306755432466))) (node (node (lf 7674638247921714299016) (lf 1630279) (lf 3277107) (lf 7674638247921714299016)) (node (lf 52228882915343) (lf 63227757748243) (lf 3342709) (lf 52228882915343)) (node (lf 129204227498123) (lf 128108608643271) (lf 10604027934) (lf 129204227498123)) (node (lf 12685058227) (lf 134156727763122) (lf 16912449622) (lf 12685058227)))) (node (node (node (lf 9597689991) (lf 33539064487979) (lf 139104060407996) (lf 138554706460786)) (node (lf 30238650327059) (lf 15772377291) (lf 3440975) (lf 30238650327059)) (node (lf 319523) (lf 990912328639266970) (lf 100065222246416) (lf 319523)) (node (lf 3288653839) (lf 1630362445917274154) (lf 16107462768) (lf 3288653839))) (node (node (lf 11476787339) (lf 33539064504349) (lf 3482023) (lf 11476787339)) (node (lf 50029859659795) (lf 1695823) (lf 3309923) (lf 50029859659795)) (node (lf 6912548903) (lf 6376087639) (lf 13825064984) (lf 6912548903)) (node (lf 132503030800529) (lf 16980484331) (lf 113262180548666) (lf 132503030800529))) (node (node (lf 5301854223) (lf 1499295) (lf 3326245) (lf 5301854223)) (node (lf 120409073868939) (lf 14027448465) (lf 3342701) (lf 120409073868939)) (node (lf 15637815465) (lf 133056343859362) (lf 126454307012636) (lf 15637815465)) (node (lf 133602945163411) (lf 1085497268139327664) (lf 13825253454) (lf 133602945163411))) (node (node (lf 1812127763) (lf 56630687883271) (lf 3359035) (lf 1812127763)) (node (lf 10805829787) (lf 16242073746) (lf 3219847) (lf 10805829787)) (node (lf 3288703019) (lf 127558852591782) (lf 133051511095326) (lf 3288703019)) (node (lf 1098981675319574676) (lf 13724904574675183108148) (lf 131956025983066) (lf 1098981675319574676))))) (node (node (node (node (lf 1335431) (lf 30239992635415) (lf 138554908754100) (lf 16107044965)) (node (lf 10403094675) (lf 15436669062) (lf 3350935) (lf 10403094675)) (node (lf 18144022437905) (lf 1540282755446358038) (lf 3383707) (lf 18144022437905)) (node (lf 7315365933) (lf 13282128667113555558440) (lf 12483584058) (lf 7315365933))) (node (node (lf 7305658333200028598407) (lf 1414163272302936090) (lf 1056893) (lf 7305658333200028598407)) (node (lf 47832446984199) (lf 129206509461643) (lf 3424599) (lf 47832446984199)) (node (lf 1400995) (lf 68725718605853) (lf 9664503824) (lf 1400995)) (node (lf 166029074677774) (lf 129758144315562) (lf 102266795671606) (lf 166029074677774))) (node (node (lf 15944059559947) (lf 8389107741) (lf 3244315) (lf 15944059559947)) (node (lf 50031738707979) (lf 12322848423588720590862) (lf 3506535) (lf 50031738707979)) (node (lf 127005875314855) (lf 6375989279) (lf 16107044888) (lf 127005875314855)) (node (lf 63225475784723) (lf 16175177901) (lf 128655343566906) (lf 63225475784723))) (node (node (lf 113810124955783) (lf 401441) (lf 3359023) (lf 113810124955783)) (node (lf 88521223397517) (lf 1712273) (lf 3391859) (lf 88521223397517)) (node (lf 7181017131) (lf 958565) (lf 10603487262) (lf 7181017131)) (node (lf 1482805) (lf 1666395641519816754) (lf 138552290541646) (lf 1482805)))) (node (node (node (lf 89070240874630) (lf 100617260679318) (lf 68727329366077) (lf 131956831289446)) (node (lf 1220629) (lf 58829979639883) (lf 3522881) (lf 1220629)) (node (lf 2214830097) (lf 50033349713947) (lf 3506559) (lf 2214830097)) (node (lf 12685025453) (lf 15638257833) (lf 14630469667) (lf 12685025453))) (node (node (lf 1812062219) (lf 12550824107) (lf 3195139) (lf 1812062219)) (node (lf 17044376608787) (lf 1663117) (lf 3391835) (lf 17044376608787)) (node (lf 10773348927599370633250) (lf 16980353243) (lf 133050571571216) (lf 10773348927599370633250)) (node (lf 401425) (lf 62129722712109) (lf 119858981978166) (lf 401425))) (node (node (lf 2080514063) (lf 139100905971869) (lf 3440927) (lf 2080514063)) (node (lf 120407060603027) (lf 114363102478478) (lf 3359083) (lf 120407060603027)) (node (lf 335911) (lf 14765654176) (lf 10469269532) (lf 335911)) (node (lf 63225878437907) (lf 13577380161132188991536) (lf 704579) (lf 63225878437907))) (node (node (lf 44533509398543) (lf 680003) (lf 3506479) (lf 44533509398543)) (node (lf 8117414157133615890572) (lf 63227757764691) (lf 3539315) (lf 8117414157133615890572)) (node (lf 58827831861259) (lf 1612345848116297766) (lf 113260301500446) (lf 58827831861259)) (node (lf 499765) (lf 134706483585203) (lf 15704342614) (lf 499765)))) (node (node (node (lf 4764852231) (lf 434201) (lf 139104597410012) (lf 138554169589866)) (node (lf 30238650343447) (lf 12175328513094792527882) (lf 3211591) (lf 30238650343447)) (node (lf 10805813393) (lf 121510733439179) (lf 86871082516496) (lf 10805813393)) (node (lf 15906218125) (lf 59930564976683) (lf 15704342563) (lf 15906218125))) (node (node (lf 5033385995) (lf 4094124077) (lf 3326211) (lf 5033385995)) (node (lf 32437539397643) (lf 1941725) (lf 3318163) (lf 32437539397643)) (node (lf 98967590600866) (lf 1810589) (lf 286744) (lf 98967590600866)) (node (lf 7583703081) (lf 139104396091627) (lf 131953610063926) (lf 7583703081))) (node (node (lf 5301723147) (lf 1135011022429847708) (lf 3178789) (lf 5301723147)) (node (lf 120407194820747) (lf 62127843434513) (lf 3539307) (lf 120407194820747)) (node (lf 860201) (lf 106994141370980030466244642) (lf 10469687324) (lf 860201)) (node (lf 133602945179827) (lf 132506990739632) (lf 16912449603) (lf 133602945179827))) (node (node (lf 7674638256168252850316) (lf 47834058006599) (lf 3309875) (lf 7674638256168252850316)) (node (lf 10551960966121102983190) (lf 102157552558725185994768402) (lf 3252619) (lf 10551960966121102983190)) (node (lf 129205167022219) (lf 128108608643239) (lf 126454441230366) (lf 129205167022219)) (node (lf 16443154611) (lf 133605831098546) (lf 14630559834) (lf 16443154611)))) (node (node (node (lf 10134610055) (lf 33539064487963) (lf 1139544861982818492) (lf 10134610055)) (node (lf 47830836371475) (lf 14698504331) (lf 3457359) (lf 47830836371475)) (node (lf 352291) (lf 120960977617050) (lf 102264245534736) (lf 352291)) (node (lf 2886000655) (lf 1630361895557480490) (lf 16241279011) (lf 2886000655))) (node (node (lf 13624270987) (lf 33539064438813) (lf 3514795) (lf 13624270987)) (node (lf 32437673615371) (lf 44535523139655) (lf 3342691) (lf 32437673615371)) (node (lf 3691307015) (lf 6376087631) (lf 704536) (lf 3691307015)) (node (lf 97318323159184) (lf 139104127639725) (lf 12482953274) (lf 97318323159184))) (node (node (lf 81605370651179753903570950) (lf 12483739806) (lf 3162407) (lf 81605370651179753903570950)) (node (lf 6862900449933387776138) (lf 16174948559) (lf 3285391) (lf 6862900449933387776138)) (node (lf 15637749897) (lf 133056612294818) (lf 128653330300956) (lf 15637749897)) (node (lf 133603213598867) (lf 1990771) (lf 126457662455886) (lf 133603213598867))) (node (node (lf 3422740499) (lf 98530627489893313900199942) (lf 3391803) (lf 3422740499)) (node (lf 10805829775) (lf 7852433491) (lf 3375485) (lf 10805829775)) (node (lf 4094009387) (lf 127008761233574) (lf 138549069316126) (lf 4094009387)) (node (lf 1499191) (lf 13724936101521842143284) (lf 133055537627226) (lf 1499191))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x113230fc27506d9 0x1886244844d8a0e 0x3da311c5070911 0xb7416746258186) (w 0x123e220848e8c4f 0x119a314c35906f1 0x143c211462b8a0e 0x18be229843f0c5b)) (q (w 0x1414211463181f6 0x141c23e44438886 0x131621e84c488fb 0x188c233463386e6) (w 0x18d615482d088cf 0x115231bc50709c1 0x5040d044558882 0x11b427284508c73))) (q (q (w 0x18ee11c856088a3 0x3e231ec27505a1 0x18d4169463f8186 0x19060b581a28c6b) (w 0x77c00746438ada 0xb8416841df8252 0x115c27d84728c8b 0x1222239c12f03a6)) (q (w 0xedc1ea464788fa 0xc84154834e8c93 0x193620083f48c97 0x193e134862101f5) (w 0x127a328c58d001d 0x109c2bf449f89ca 0x128625c84a08ca7 0x10ec23c465588de)))) (q (q (q (w 0x11e619e85728877 0x3a32bc50308fd 0x142c21145878b0e 0x196614c83208a17) (w 0xd0c2f4465b865e 0x10f4236465d867e 0x15fc1a285f48cbf 0x15bc1a285d88cc3)) (q (w 0xd1c1a185708cc7 0xaa418d46638cc6 0x129a332c32b069e 0x199e22784a789f2) (w 0x160c00746698612 0x11b4272850c8b07 0x19ae0d2846d8846 0x694238c44108e1))) (q (q (w 0x140c280466d895a 0x10fe21f84528a03 0x4da229c58d026d 0x10e422e458d8b4a) (w 0xa941904439825e 0x169612d85a688bb 0x12ba337c40107e5 0x19c625284af8a06)) (q (w 0x19ce308838b0c35 0x19d62f382df0c35 0x19de2f8838b0bd9 0x1a233cc4c50951) (w 0x19ee16882cb007e 0xd3c33ec2ab0595 0x1a0633480fa8cff 0x127233fc2d90cfd))))) (q (q (q (q (w 0x11e42b8449d89f2 0xd141a085e888f3 0x8e42b2447988f2 0x188c28246838476) (w 0x91c282c42304d2 0x171411c855c8c47 0x158c11c85ca8d0b 0x157c12386168d0f)) (q (w 0x1a2e1a985788d13 0x143a346c3c707a9 0x10f4271450f8972 0x62c0ca83a68d1f) (w 0x141e28384ce8d23 0x13a2349c28105a1 0x18dc26744e989f2 0x5042fc44cf879e))) (q (q (w 0x13ec21546378b5e 0x1a56097800108ae 0x139a34bc16702da 0x5ac0d344e78a06) (w 0x68c23382688d33 0x10840d7823b08cf 0x10b421580008d37 0x10b614382d28857)) (q (w 0x11fc234c50308d1 0x191e32382268d3b 0xc7a0a6c1250299 0x1104242469f81b2) (w 0x12161d584148883 0xd72350c14106e5 0xa8c169435d8256 0xf401f83a88d47)))) (q (q (q (w 0x1a961db83a4807f 0x105a21ec43d0919 0x10f4271448d87f2 0x138e1db8416887b) (w 0x1352353c0db063d 0x7e420b44d589ca 0x72c11244e5883a 0x1aae28184d08d53)) (q (w 0x88a356c0cd04a5 0x11a426846af8882 0x1346151832288d3 0x1ac60d881af0a59) (w 0xf42359c3ad0829 0x13e426146b5875a 0x1ade194832089f3 0xc6a35cc03b059d))) (q (q (w 0xaac18f46bb8652 0x1afe089834e8d7b 0xb2a360c65f0345 0xcf42ec46c385be) (w 0x155a32ec65d0bb6 0xb2a362c5e90172 0xcac20d46c78546 0x1b2e027851c8d93)) (q (w 0x3da35ec6bd0645 0x1422366c3450132 0xeb41cc46cf895e 0x1b4e1c583da8da3) (w 0x108a36ac23b0b75 0xadc1ea450d8a1a 0x1b6605880f68daf 0x1e403b801d0055)))))) (q (q (q (q (q (w 0x1de02186b8803b 0x126a284c5090845 0x414b8437090e 0x126e1de83a2852f) (w 0x18bc07b46b98536 0xc1c33380fa8db7 0x19a633480f68dbb 0x1b7e0a3838d06f5)) (q (w 0x143e211850f0955 0x1422370c62f0c49 0x125413946e38a06 0x12ae25c84aa892b) (w 0x14420bbc17703bd 0x77e21182290882 0xb2a23dc49108f5 0x892011c2cf0046))) (q (q (w 0xb7c01144918482 0xb2c01182868dcb 0x1ba628783048dcf 0x1bae1c7814706f5) (w 0x1bb620181d707e5 0xa12139c49304e5 0xde4249c37b004a 0x1bc6140837e8ddf)) (q (w 0x89c23fc6e308fd 0x1bce20084168dc7 0xb6437ac29b0dcd 0x1aee14e86ba8def) (w 0xfd237cc15b0725 0xe2237dc40303ae 0x5461b6837302a2 0x89225ac4b90969)))) (q (q (q (w 0x1274261447f88fe 0x108c3678310893b 0x130e19a84168973 0x1bba367c2790585) (w 0xe2c1ea46fd8812 0xd6e095835a8dff 0x52a0f2c12903c9 0x4ac1af414b824a)) (q (w 0x78e09481e286bf 0x7820bcc12702f1 0x9b414a41e18252 0x5c608f8170852b) (w 0xe221c3c363070d 0xd9c1ff438986c6 0xff61b383fc87ff 0x74a0eac12103a9))) (q (q (w 0x4840e841d38242 0xed61b283b483a3 0x51217bc26f05ed 0x9ac13f4145823a) (w 0xd56091835484ff 0x18921abc12306ad 0x48423946258682 0x9b6136829688e7)) (q (w 0x188a14bc11f0d2d 0x10d40004623884e 0x10de21b8000886b 0x2217c42f0001) (w 0x10cc00044318862 0x10ce22b812e8003 0x4ba22bc459025d 0x1444211412f88b6))))) (q (q (q (q (w 0x112e281844a8847 0x117a22cc4fb0975 0x13ec230445b89f6 0x10be27e842e88bf) (w 0x9ca218c4f70861 0x137c000427389ee 0x115e26f84568003 0x10d2230c4b70945)) (q (w 0x121c21b4435896e 0x496092800e886f 0x3a095c12b001d 0x49c007411b8236) (w 0x4a6094800e824f 0x3a243c591001d 0x165400744a38ad2 0x12ee2d0800e896f))) (q (q (w 0x3a26fc59d001d 0x146c00744f78b32 0x1e0038136801f 0x4da005c00b026d) (w 0x9c41aa400d801a 0xd561388356826f 0xd5209bc361026d 0x19e41b6435586c2)) (q (w 0x13ee0a481e086af 0x124227ec28f0d9d 0x1c09444918172 0x2341f945038016) (w 0xadc1ec451185f6 0x15a61e184c28a37 0xf422c8c4430911 0x10d423b443d887a)))) (q (q (q (w 0x166614f83208b2b 0xc522cec2990dcd 0x91421c45a18ce2 0x1a5e08b834e8cf3) (w 0x9a2367c33705ce 0x1224134443d887a 0x1c0e17683f48e03 0xc7a382c2ad0839)) (q (w 0xc42383c0ad05da 0xf86209849107c2 0xc141cc84d50951 0xbcc147827906a6) (w 0x1c2615183208923 0x1b3231ec04d0c79 0x2b4190470b820e 0x8ec282470d851a))) (q (q (w 0xc9c05c83e08e1f 0x1c460fc841c87c3 0x3bc07580870121 0x1c5615583a28e27) (w 0xb2226ec43909b9 0x9ee13d83090026 0xde238bc3590745 0x80c0e8471984ea)) (q (w 0x12f625e81368407 0x1c6e1dc829d0745 0xbf238ec4390999 0x1aec38fc3210116) (w 0xd3a390c329053a 0x9e4182472385ca 0x1c9e0b182228e4b 0x52a394c2b70745))))))) (q (q (q (q (q (q (w 0x1cae1bd8379004a 0x1cb617a809f0615 0xf52397c3b90745 0x1c7c18d47318772) (w 0xefc348841c8e3f 0x1cce067831e8d23 0x102a39ac23b04d1 0xa7424d4737880a)) (q (w 0x1014124841a8e73 0x142c27483e48e77 0x1cfe17686bc8e7b 0x6fa3a0c38106e1) (w 0xbcc39247438312 0x1cc617287308e4b 0xfda287c50f0e49 0xcbc379474585f2))) (q (q (w 0xadc156831a8e8f 0x1d2e262836c8e93 0xcbc3a6c3c30de5 0x144628883f08e9f) (w 0x1d461aa84590865 0x1c7a1f0c24107c1 0x6340bc47538532 0x9d41a9836c8eab)) (q (w 0x6de0db84388eaf 0xf9a3acc3310641 0xb3a3adc3fb0386 0xa9c1d4803d807a) (w 0x1cbe14d872e8ebb 0x3ea0dac1b5036d 0x7a423941b7814a 0x1d7e14682ce88e7)))) (q (q (q (w 0x189a3b0c04d059d 0xab41ea46278536 0x1d9614d82ca8ec7 0x7423b3c35b0a21) (w 0x5bc1cf41d188ea 0x1bc60a486f082df 0xdf2399c2f90e65 0x97a3b4c1490502)) (q (w 0x5640a5476b841e 0x1dbe1c7840a8edb 0xc123b8c2f3060d 0xbcc36e477385e6) (w 0xca43a946dd8132 0x1dde194871e8eeb 0x105a3bcc335069d 0xf0c1ea877b8812))) (q (q (w 0x10cc22f81708efb 0x1e0611c85048eff 0xea20dcc1b90b6d 0x6b4219478386b2) (w 0x191c39a47858356 0x30421a47878476 0x6b409740c1817a 0x2c2c147898356)) (q (w 0x843b6478b801a 0x1db6003878a8043 0x9b20fac1f50835 0x22c18d426d8066) (w 0x264340408b8642 0xbcc2d087248d03 0xc5433883048b43 0x1c96170834e8ce3))))) (q (q (q (q (w 0x21e075808701dd 0x7603c815f0039 0x1e60c781930839 0x1e2e0ec840307e5) (w 0xc7a3c6c18f07b1 0x13e41b7478f865e 0x123624683e48f23 0x4a2323c64704d1)) (q (w 0xac419040898112 0x1e560bf86948f27 0xde41bf815b0295 0x1a7634e82268297) (w 0x1e5e11c810f04d1 0xe8a033c0670d25 0xe723aac3a90eaa 0x1e4c167446988d2))) (q (q (w 0x50c09e86948f33 0xa341d583a68f37 0x1e7e22f84328f3b 0x6821f4c4e707d1) (w 0xd8434a47a188e2 0x9042b0427184e2 0x1e960d787348f47 0xdea3d3c2d50ebd)) (q (w 0x8542a047a98716 0x1eae155834e8a83 0x16ba2a0c33d0a81 0xcf423c854104ba) (w 0x1eb616c87788a83 0x14423d7c2d9069d 0xd4c2fd47b18802 0x11c02486948f67)))) (q (q (q (w 0x1261a983e6808f 0x1a561d282ad0751 0xc3ae82850295 0x78409a81788f6b) (w 0xe4c3da808d045e 0x78409982b30772 0xe4e0468695045e 0xa861d182a102f1)) (q (w 0x78409a840b0726 0xfc40468695045e 0x17428b422f87e6 0x13c290439380a6) (w 0xb1a1c9c3930ade 0xb5c1e947b784f2 0x11b623681a687a7 0xc1a3dcc05d0c61))) (q (q (w 0xa7435b47bb814a 0x15bc05885548d6f 0x2c42b047bd8b7a 0xe923dfc5c90af6) (w 0x10a430d47c18776 0xc8428847c3884e 0x1f1602280410e52 0x8ec357c6af0845)) (q (w 0x2c00384ba8f8f 0x2c00385868f93 0x2c25147cb801a 0xf6a3e6c00d000e) (w 0xdfa3e7c3d70566 0xa3c16247d186b2 0xd3c15a80ee8fa7 0x100420c40ef866e)))))) (q (q (q (q (q (w 0x1f5e1a985b28fab 0x15e2381c3f90e05 0xadc20d47d9875a 0x6343e647db8832) (w 0x1be637c840a8fbb 0x80e0f4807f0405 0x138e1db871109c5 0xf5a388c3350839)) (q (w 0x10c06f43d78716 0x1f86172877c8fbf 0xf522b4c4090ad1 0x15a62b482b10786) (w 0x5ac28486ab0735 0x15a62b487e08fc7 0xe6a24ec49d06d9 0x243aa47e582d6))) (q (q (w 0x5dc3e6814703c2 0xd641f883f70806 0xfbc3e284a28fcf 0x1ed425143ef811a) (w 0xbe42a086e88f6b 0x100c3e681470f6a 0x1f9c17683ef07e6 0xacc2b883590d2a)) (q (w 0xef42bf84250782 0xf062bd829b0e2e 0xfbe1f883ef07e5 0xfbc20483c106f5) (w 0xa0413a83590e5e 0xbea1e0c3590d2a 0xa741f7c285000a 0x195632a81a48dd3)))) (q (q (q (w 0x1a5438b838f0fb9 0xf041ac86e90dde 0x5dc0bc47b58806 0x1f341c7837b004a) (w 0x77425147c586b2 0x10241bd872b004a 0x100c34a87c50262 0x963da835907ee)) (q (w 0x1ed61f981d7045d 0xd641f886e90ea9 0x1ba40ed822e8dd3 0xf041ac802507e6) (w 0x1f340ba8694804b 0xd6401281d70dd6 0x7840bb869483b7 0x2400183590806))) (q (q (w 0x76c11781db004a 0xf0437e402586b2 0x961ac802507e6 0x5d40a586ed0f99) (w 0xd641bf815b0006 0x5e20bac0250c52 0xd640ba81350f16 0x76e27d84a282ef)) (q (w 0x10241f943c1811a 0x1f340b981750782 0xd641bf815b02ee 0x52a1e0c0250c52) (w 0xdfc0ed800503ba 0x76c1e083f683b7 0x5d40bb87cd02e6 0x18a41ac837f02b6))))) (q (q (q (q (w 0x961ac8695004a 0xb3a0adc04301c1 0x4d412b41758546 0x18cc286417784aa) (w 0xbac1c941db86a6 0x942be425585be 0xf061c887ce84af 0x13ee12c825d0ad9)) (q (w 0x192a319c3bd0839 0xacc1d346e9865a 0x1742d546fd8552 0x7041fc81fc8f17) (w 0x3941128413011e 0x90422586570a02 0x3962138734811f 0x140a0fec4250d69))) (q (q (w 0x1094359444b801a 0x195e1a287ba8a07 0x13f2359c33d0ee1 0xd0431f44fd867e) (w 0x1ad61a2872c8c7f 0x9c20dbc345036d 0xcfc28742718246 0x9ee1a1827a8a1f)) (q (w 0x19c219fc33f0b41 0xd0436e45a1867a 0x19c608e879a8683 0x1b2340c3450d01) (w 0x1dca035c06b0006 0x109c3c3406d867a 0x1b7621387a4867b 0x1f1a387c4270e1d)))) (q (q (q (w 0xd0c248472d884e 0xc00280de8923 0x18a41ac84928e6b 0x1dc61a9836e8927) (w 0xdc23b9c2a30f31 0x9e4308437184f2 0xa841d247878bce 0x1e6e38e83868543)) (q (w 0x4aa3d2c2f307c9 0x1eee003800b001a 0x17923e2c00d0249 0x1b9a3e3c52f05ae) (w 0x34c190434d869a 0x1f7612385028f9b 0x145a3f3c3c707b1 0xa3419147e98366))) (q (q (w 0xc4438184128647 0x18b422184b509fe 0x1c0e13c856e8623 0x962be80250af1) (w 0x34005800709ed 0x3400381268fd7 0x177c0a085aa8fdb 0x1fc605885588fdf)) (q (w 0x11a60b584690c81 0x102a395c38b0e55 0x30c3f847f38802 0x29404b853e8fe3) (w 0x169c0b585b48feb 0x2e4061854c8fef 0x1fee05985528ff3 0x14ec2b680990b7d)))))))) (q (q (q (q (q (q (q (w 0x14e404c85ac8ffb 0x1f4c2d547ff8fea 0x114431f47d38b6a 0x1c25b48018346) (w 0x1f22401c00b001a 0xa341ce47c9801a 0x201e0278800900b 0xf6a3d0c7a10845)) (q (w 0x1094286480985c6 0x68401887949017 0x58c0d0480d834a 0x20460d88268901f) (w 0x1f92409c1c90411 0x4242bb4815875a 0x13c07c48178a86 0x109c20a48198186))) (q (q (w 0x20760b588069037 0x13d233cc2430cf1 0xc40b8481f836a 0x7c440f83fc9043) (w 0x68441081a483e3 0x68c00a814487fb 0x1c3c2df41458342 0x34e0698708903f)) (q (w 0x516219845b0289 0x1a4a22dc2f90d4d 0x1343af46a780c6 0x1d7e26a839a8e13) (w 0x8a410c2a30115 0x1c341cf48238546 0x1c3623e8507044e 0x209603082a5059d)))) (q (q (q (w 0x102a413c0bf0855 0x1d7c40548298716 0xa6c1d3480b875a 0xf6a416c3b91057) (w 0xa8c23c482f85d6 0x42429f48318cc6 0x20d617d83f69067 0xe5e20a83970625)) (q (w 0x10aa20ac2d90b39 0x94422948378146 0xbfc1ff424f849e 0x20e625f813687ff) (w 0x11fa41dc4010835 0x8fc219483d8396 0x17c433b87ce847f 0x21060d8870e907f))) (q (q (w 0xe22421c2750e81 0x21161b783730512 0x14fa423c51b0e45 0xe2c398453f842a) (w 0xae400e83dc9093 0x454175834f056e 0x6c40d785f10a46 0x14fc2d6401d8352)) (q (w 0x17c433b88088573 0x14fe05d882687bb 0x27441b45ad8866 0x1abe0b586ae8cef) (w 0xd3a413c3370f5d 0xffc1f54837866e 0x13d409b83ff87ce 0x212e219843908b2))))) (q (q (q (q (w 0x213602c80550869 0x782427c1650341 0xa2c1c34851811a 0x60c0c383d1079e) (w 0xbac1db83d8830f 0x6c40d785f10a46 0x45c39143878352 0x6c40d785f10a46)) (q (w 0x454175834e90a7 0x215e19c841c90ab 0x4ba42cc7ff0ae1 0xb7c1ed485b909a) (w 0x20ec19c855690bb 0x24242fc2330472 0xacc043841f080a 0x44c41b80ef056a))) (q (q (w 0x8cc11c85570672 0x15c412e82b8810f 0xfc020879890c3 0x9742b8403f8752) (w 0x6240c983a690c7 0x219e42085f090cb 0x114c174c2e90fcd 0x88a3f3c35b0dda)) (q (w 0x20c239486982d6 0xbea435c2270446 0xfcc1f881dd0e9e 0xcec41d474f8802) (w 0x137626e83b48677 0xdf4142802902c1 0xa61c681471012 0xb320b0c1b10a09)))) (q (q (q (w 0x4f426e486d851a 0x1aac32f87e50342 0x17cc1a985090a1a 0x8e411a85570676) (w 0x17ac2828233046e 0x5ac1e5840d0b16 0x1d3c15c486f8b7e 0x71426e87e48e9f)) (q (w 0xd4c28486af0d56 0x162c2f5874f0be6 0x6b42df83cb081a 0x114a3a7c86f0356) (w 0xf5c29183c50052 0x1cdc28281a9035e 0xffa014c2b90716 0x19c421c81cf09ea))) (q (q (w 0x19040d0814f0066 0x1aac273865f073e 0x17cc1a985090a1a 0x5ac2c585eb0b9e) (w 0x1f6e20287da8e6f 0xd4c28486ab073d 0x21c6266884490df 0xee41ec48738872)) (q (w 0x21de196869690eb 0x20da43cc25d08f1 0x176443dc2e1022e 0x3e440c805d0a46) (w 0x207c2fa48198186 0x21d61758874903f 0x207c0d481af0a46 0x207e2df85f510ce)))))) (q (q (q (q (q (w 0x114a433c113104d 0x1c5c37586ed031a 0x10543bb83590f06 0x974418866308f2) (w 0x12123c1c2b9103e 0xbac2ab83d9064e 0x13fc2f885231032 0x6a40d881af087e)) (q (w 0x89c19e848308fa 0x218c11d84270186 0xae42df85e902d6 0x12163c185ef0bea) (w 0x19022c8c4270b21 0x45c2918853009e 0x2c42ab832d0c96 0x18ac23e8227015a))) (q (q (w 0xf043f3481f82d6 0x148c41f85f106d2 0x39436e81a90362 0x8ec15c881f0912) (w 0x1e0c2f785bf0bea 0xd4c1d587e28fcf 0x17c4175883f07b2 0x1b740d481b10a46)) (q (w 0x109c2f9859101ca 0x1e0c2f785bf0bea 0xbac3f3886285d7 0xcf2175c2b9090a) (w 0x197400e88670d8a 0xf74291401d88f2 0x190434d81a90362 0x89c20a80f506d2)))) (q (q (q (w 0x8ec244862b08fa 0x17d42f7816b003a 0x105207ac6630ae2 0x6c429183dd06d2) (w 0x3d407286dd0352 0x17bc0b5801d0cc6 0x1e0c175825d0bea 0x1e2200ec2b90b7e)) (q (w 0x189c29140f5909a 0x13402e804f0bb2 0x16fc12e85710c7e 0x155a175c44d0572) (w 0x30c40c82270472 0x218c0b5847d089a 0x16fc2f482eb0bde 0xef437942eb8572))) (q (q (w 0x207a1eec7210656 0x201438f448590be 0x1646195841d0756 0x155c2f686eb049d) (w 0x89c38680b106a6 0x17cc1af85910466 0xf742f7816b090a 0xbac195825d0ae2)) (q (w 0x742df847d0a0e 0xce4319424f8572 0x9a411982390aae 0x1cc419a877a85d7) (w 0xbac21485f1076e 0xbae00e85bf070e 0x17c43a780290bd9 0xa62f782690362))))) (q (q (q (q (w 0x155c2b8862f1031 0xd7c0148239010e 0xbac2df801d0bd2 0x17c21c3c24f0912) (w 0xa40d8835b1052 0xe1c200885f04d2 0x1224175801d0b7e 0xe043ab4387849e)) (q (w 0x1bfc1ea82d10bda 0x13402e82550bb2 0x120c262843f0c7e 0x3c406182270902) (w 0x100426143dd82d6 0x16fc1ee886288fb 0x11f42f985e90bde 0x10a42f882b90786))) (q (q (w 0x1de21eec01d05d6 0x201c12a8523022e 0x21c2ab85711002 0x17c41ee823904ca) (w 0x17a40b583870852 0xbac2f7801d0b7e 0x20fa043c24f0912 0x6a40d8835b06d2)) (q (w 0x122417582690052 0x1e6a014c01d049e 0xf3c1e8814f0516 0x11c42f887370342) (w 0x135c1d583c310a6 0x217c2c8841d0aae 0x8cc11b8239046a 0x10342c585eb0052)))) (q (q (q (w 0x21c0b5832b09c2 0xbac2f785bf003a 0x17c2014c24f0912 0xcac01484290fc2) (w 0xae2014c01d010e 0x114a043c02910f2 0xf641ea807902ba 0x1e612e866305be)) (q (w 0x198a127c7090739 0x139403c426584ba 0x1bcc3ba40798786 0x1c02175c3bd0656) (w 0x17bc3ba885f090a 0x1e42f881b105d6 0xcac12e85710cc6 0x740148421010e))) (q (q (w 0x218200ec2b90b7e 0x7600e80299066 0x190203cc2e5106d 0x68a043c16b0d3a) (w 0x16540ea42eb80a6 0xe1e1c6880883ab 0x32621884470191 0xe3607d8451034d)) (q (w 0xf763b683910b6d 0x756090808303a9 0x193a223c2750599 0x9e43504451809e) (w 0x6540c783d688a7 0x11460d7845087af 0xf6a23ec0590181 0xf6e1718391037a))))))) (q (q (q (q (q (q (w 0x322240c78b0ad5 0x26c29a40c98b1e 0x17407d44838ffe 0x1fb2283c099090b) (w 0xef441545238016 0x162e33386b28aaf 0x112a2c8c1410cd5 0x76a2cac1bb037a)) (q (w 0x119a2dfc14104f2 0x13622ecc1af00a6 0x19543db45e98856 0x70423f45ed8282) (w 0x176c05c85548c57 0x10fc0cd863e8c5f 0x8ec316870f0dc6 0x8840d1464f8186))) (q (q (w 0xc00280e08443 0x19560d7881c81c3 0x7e620b81f904a5 0x193a1c3c1bd070d) (w 0x10a40b0464f884e 0xdc60a0837082c3 0x178a32ec0310869 0x1072335c5e1075a)) (q (w 0x3426f469b8666 0xfaa34ec00b000e 0x10d2362c1cb05e6 0xb32062c0c5018e) (w 0xf0c37f40c7809a 0x5740c485228dd7 0x1c060a087708313 0x36225800d1069)))) (q (q (q (w 0x184a384c7e90af5 0x15fa386c5c902d6 0x1b3239bc5cd0c7e 0x179a3a7c53d0f7a) (w 0xa8c3aa466b8cd6 0x1dee1db82a08eaf 0x180239bc7370c01 0x147a3c1c5cd0186)) (q (w 0x3dc02785250186 0x5ac30b478b81f6 0x1c3e247bd8b9a 0x100437c40078016) (w 0x1be642684768017 0x156636c86250ab1 0x1b660a3815d06f5 0x1c7a093c1270751))) (q (q (w 0xaa3e2c29d0e52 0x7fc241402b82be 0x120e1a187b682bf 0x141a3cdc3630f35) (w 0x174406445078686 0x114608584508193 0x61a26ec36509b9 0xd1c3dc412d825a)) (q (w 0xd1e1a185be830f 0x148a174c1bb05d1 0x1c0c2bb4523831a 0x174605c85648b7f) (w 0x1c0e1a782a90e3d 0x17e2241c2d70905 0x7423dbc55d0172 0x14434041d18002))))) (q (q (q (q (w 0x14c42a585e70f0e 0x15e23dcc5f50afe 0x1d3c2b746438c86 0x1fe43f885728e9f) (w 0x1f8e0d881a08fc3 0x197609780130cb9 0xf23a2c1dd0e89 0x62c3bd403d808a)) (q (w 0x7dc0fa40458d4a 0x10c01d842c83eb 0x7de14c831c8087 0x8a18ec2e31049) (w 0x5ac2bc82a305b2 0x1dd441d8661067a 0x45c28b8103035e 0x1eba19ec32d0f5e))) (q (q (w 0x1cd4196833d01d2 0x7219ec0ad0ada 0x99412e833d068a 0x974070426584b2) (w 0x17ba132c26504b2 0x198a19ec579068a 0x1b1a216c25d082a 0x133a2f7c2a30f26)) (q (w 0x10862108815075a 0xcf4210865b0afd 0x15ec27d81b10bde 0xe041c58351068a) (w 0xa041be837f003a 0x198c132842d0292 0x99643c825904ba 0xcf616c82990045)))) (q (q (q (w 0x130a1bfc1090a79 0xd142514421877a 0xab438f43458ca2 0x128e16f859c885b) (w 0xc82267c0d70b31 0xd1203bc2a500ee 0x99414c80770116 0x11e4194866308f2)) (q (w 0xb64331426584ba 0x19ea132c25d04ca 0x8c1a2459980e2 0xd1633180770116) (w 0xd122cec15f10b1 0x198c16c86630532 0xd1623c832908f2 0x173201cc0390095))) (q (q (w 0x4442a3404b84b6 0x99415c44798a5a 0x19c09545418a82 0x85429e406786b6) (w 0xd0c328c5ab0bdf 0x1962132c2650572 0x9942a0834b01fa 0xe2c3774343868a)) (q (w 0xf540ae8742868b 0xf020aec3d9074a 0x1cac1c5837b02b2 0xd3c19485408cb3) (w 0x8542a343438686 0x152a330c5b70a83 0x19ee2dd8663842a 0x992351c2810d45)))))) (q (q (q (q (q (w 0xe8a132c34305b2 0x4342a943438566 0x99422147358a76 0x17462e886008887) (w 0x157a387c2650e1d 0x4242994775820a 0x99431583108ef7 0x50423643118172)) (q (w 0xac428d446d84ca 0x1e4e15588650c57 0x15ea188c2410621 0x4143bd47af8fb2) (w 0x141613285048ef7 0x1dec29a810d0a99 0x1f6621386008ef7 0x1f9e29481410a39))) (q (q (w 0x15ec2a380970909 0x203a242c2650b6e 0xadc31583a70352 0x5042db462b8556) (w 0xe043c847e98c1e 0xe8c1ea846b06a2 0xaac15b82b10c56 0x142e132850a8c57)) (q (w 0x1c4225cc2650971 0x99407b4711876e 0x3ee13280fa81ef 0x3e2182c2650609) (w 0x99418940f984ca 0xc2613283088627 0xc1a185c2650615 0x99418a430784ca)))) (q (q (q (w 0xb1613282c4862b 0xb0a163c265058d 0x99416442c384ca 0x18c613286308593) (w 0x108a311c2650c45 0x994284442384ca 0x18b6132862c8a13 0x77a286c2650a19)) (q (w 0x99436d41df84ca 0xf8613283e08db7 0x76a396c2650e59 0x99439e41db84ca) (w 0x1e0613287808e7b 0x11fa3c8c2650fa5 0x994405447f84ca 0xe5e13283968fa7))) (q (q (w 0x2102357c2650d5d 0x99443747ed84ca 0x1e8613287a09003 0x17b22c8c2650b21) (w 0x99437145ed84ca 0x114613284508dc7 0x582327c2650c9d 0x99441e416184ca)) (q (w 0xe36132838c900b 0x1e2a2acc2650ab1 0x994334478b84ca 0x99613286e08cd3) (w 0xb7c1ec82ad0dcd 0x201e213861c8dc3 0x202e15b86ff0dcd 0x1df2334c0990cd1))))) (q (q (q (q (w 0xb94403880f866a 0xee4414835a900f 0x19ee213867a902b 0x3b43bd84270f71) (w 0x774048825d02b6 0x644432867b04b2 0x1d343dd8595031e 0x12ac184415b86b6)) (q (w 0x56c0eb867a9033 0xe4435d86f70e9a 0xf6437f83d506b6 0xfd41f882e5102a) (w 0x1ffc2ce856a82b7 0x167621385f487eb 0x1e1c30883570609 0xe042ce842706af))) (q (q (w 0xd441ad87310dee 0x56c176874d1052 0x1dc14081248beb 0xd141bd837905be) (w 0x82c0a640778716 0x76408a825e829b 0x4620ecc44b037e 0x244076834584b6)) (q (w 0x4d40c781bb03c2 0xb4013413583b2 0x974106859500d6 0x4a40a6813503ae) (w 0xc6414f83d90722 0x23415682af0ec6 0x9e1a784a30506 0x1cc0c880e70071)))) (q (q (q (w 0x194a016c3d90576 0xc1c256845501ee 0x112c0eb82b907ea 0xb41e3840b0722) (w 0x9c19080ad01fa 0xbb43a6834f0206 0x56c1f9808d00ee 0x9e17285f50a22)) (q (w 0x152a016c4270b75 0x109c3084039884e 0x26c10785ba80d7 0x134c25383090126) (w 0xd441f682750736 0x5641bd837d02d6 0x185c2a585cd0b1a 0x1f3c20184270b3a))) (q (q (w 0xb941ea83ab0e9a 0xb203bc0270812 0x109c2a58259042a 0xb94346874d00ee) (w 0xc2203bc0270812 0x39e04d81410cda 0x39c3dc825d0b75 0x6f429880530222)) (q (w 0x152c2c685e70f0e 0x6a4213859d00d6 0x1d8c1ea83c70dce 0xc1207ec2e50f9e) (w 0x129c05685d10e7e 0x68c341846b010e 0x4d630b87bd0b9a 0x1e1c2bf805d0d01))))))))) (q (q (q (q (q (q (q (q (w 0x1dc07e414d8bce 0x9c20484030e9a 0x9e01384090e62 0x3628884030019) (w 0x1de13c849d0591 0xf6207ec4270bcd 0x201a0acc3bb10ca 0x9640164027804e)) (q (w 0x6a403580e7026a 0x1d0c02983a7084e 0x109c03582790a62 0xb40a0862a81cf) (w 0xba4006825d06b6 0x1594086814d01ce 0x1b9c1c880fd084e 0x1bfc035851b07aa))) (q (q (w 0xaac19b8039056e 0xd2401388070b3a 0xb60138329004e 0x1ae2ae82410b89) (w 0x9e01383350059 0x39e07b86250ff5 0x3ea028c05101f5 0xb943754135809e)) (q (w 0x1e5c31080f8829b 0x2c407c415b8162 0xc00480a8831f 0x6860a781a083b3) (w 0xd400c814f0f29 0x3e40d281a300fa 0x7bc22a847101f6 0x7861e2878c80fb)))) (q (q (q (w 0x64e37f81930da5 0x512106c1570f35 0x1f413441458342 0x844097407d891e) (w 0x4fc0b28169086a 0x11c40d281a30276 0xa7e22a84228507 0x14221a4c4430911)) (q (w 0x1b3c297439b8a02 0x152408685630222 0xf1e0b581de8777 0x130a24ec2471021) (w 0x3641904405880a 0x64e16f819281b3 0x1b3225cc2f30971 0x152c08480990b16))) (q (q (w 0x1cc41af86ee89a7 0x162e3dc851b8716 0xb3c13a804d0d01 0x131430f458d8d86) (w 0xd4c02684a90c6a 0xe0433983410d66 0xa6430b87630fb2 0x2642c5858d0536)) (q (w 0x1b3c08181130afe 0xb41ef83cb106e 0x1f0c17280390b3a 0x1f6405984d28953) (w 0x1674016858d0532 0x159408687c305ca 0x12a269c0390952 0x134c32984a90ba2))))) (q (q (q (q (w 0x7b414b404b8532 0xf941f5813d012a 0x13a41b7839f0d66 0x9f426284d5094e) (w 0xc542d084b30962 0x19cc17983530096 0x185c3b187d90702 0xb4146829b0532)) (q (w 0xb9401c859d0796 0xe63e1860b0bae 0x6fc2058133080d 0x1b9c1c581930da6) (w 0xf7c1a588550072 0x194c3e182e5005a 0xaac405403989a6 0x1f0c17280390e46))) (q (q (w 0xd4c1d186168073 0x18441ae838106ae 0x1f6437f83d505e6 0xb41ef8329056e) (w 0xe43e182e50b3a 0x64403981be8097 0xf541ec82bb0722 0x1ce3e182e5069e)) (q (w 0x185c24887770fb1 0x184403983ab0772 0x3f42ce802d07be 0x146c3e1804b0072) (w 0xe43e1802d07be 0x1ce2f483b48097 0xe641cf81810062 0x128425586ab04f6)))) (q (q (q (w 0x1dc17a84c70982 0xf541c0835706da 0xf2c016861706a6 0xa3407e85d70b46) (w 0xab437f87870c22 0x16743e182e50096 0x21540ae40778072 0x1f6419f80b30ca6)) (q (w 0x18441ae80770e42 0xa3415682ab0dfe 0x159401c80fd0096 0x167401683df0952) (w 0xb621387c305ca 0x1bd201cc4290c31 0xf62025c2db0dfe 0x7d41f940778786))) (q (q (w 0x364267806704a6 0x108407483c90232 0xd3c3a384011076 0xc8404582d90e3e) (w 0x19e14c802d0656 0xb416f814d0dcd 0x1a0407f857a81d3 0xb2c1678275009a)) (q (w 0x10a42f885470206 0xb407482d90ef2 0x25400d807281d3 0x1acc036816702da) (w 0x13542558399073e 0x3a2039c4eb09da 0xaac3be40fd8536 0x4f6074802d0267)))))) (q (q (q (q (q (w 0x166c20680730919 0xd4c17986130ba6 0x183c2a386130072 0x1bcc09e85f10bfa) (w 0xb415580fd055a 0x10a4074828d00ce 0x9341a2407385b2 0x57621485c8827b)) (q (w 0x16820c0c4290ac1 0x17f20c8c2f30172 0x10a42bd42bb8852 0x60406186bf067f) (w 0x57417981910b42 0xde413a813d003a 0x10741af80390812 0xab415d86f3082e))) (q (q (w 0xaac1a780fd029a 0x3a4146807305b2 0x151a033c02d00ce 0x196c15d40738852) (w 0x3a601680ad0166 0xe207ec4290be1 0x13415d86f30682 0xb2c31a8299055a)) (q (w 0x3a407e866904ea 0x5340c0833f00e6 0x45c08a8103005a 0xe209ec067069e) (w 0xab415d86f305e6 0xc1c016834d082a 0x40c366844f094e 0x26408b818101d2)))) (q (q (q (w 0x19c08a833f00e6 0xd3c09e877d01fa 0xb8403340e9805a 0xb419a80e880cf) (w 0x203c016406780ce 0x10a430740e985ca 0x454173834e827b 0xb2e12e85b68323)) (q (w 0x26404d833f0852 0xd1607480fd00e6 0x96419f81090909 0x12b422a807304b6) (w 0x10a407480fd060e 0xbcc1a2816b02ba 0x141a1a5c0e901fa 0xbac296434d8212))) (q (q (w 0xd3419f81910d62 0x11c422a834b0852 0xbcc1a28307095a 0x3a419a807301fa) (w 0x9640ae42eb805a 0x14c10a86410b6e 0x3a435880730a5a 0x141c19f81910852)) (q (w 0x40c26b847108aa 0xacc1a887790732 0xe437987b10756 0xcd403980fd05d6) (w 0xa3c186802d01d2 0x2b4119808685d7 0x364190883b02ba 0xcd40c886b10e3e))))) (q (q (q (q (w 0x10aa06cc0e9005a 0x129c25084d904f6 0x2dc235846f076a 0x11a4320817b016a) (w 0x10340ae8253010e 0x174c2cd80fd005a 0x96c11980e90302 0xab435f84e5083a)) (q (w 0x14c06c828d0552 0x14b417582bb0d62 0x3a401683350322 0x199c07b40878852) (w 0xc8417680ad060e 0x4f206cc2ad0e92 0xf941a9813d86f2 0x14252828509ce))) (q (q (w 0x19c17682fd060e 0xe54379835f0072 0x36420b840907f2 0xcfc03980990212) (w 0xbac15d80fd010e 0x576074802d066a 0x19a413a82790279 0x10240ae86bd015a)) (q (w 0x364379841706be 0x21c19f80990212 0xe5419a807301fa 0xb407482eb0576) (w 0x19c21485e2810f 0x42402e834080cf 0x10a410a82ca81b3 0x1c8415d80d9067e)))) (q (q (q (w 0x184c1de86f30072 0xcd403980fd0852 0x3a40338087005a 0xe602780f8805b) (w 0x18c2033c2ab0045 0xbcc1854073805a 0x3660168442810f 0x39e2ac80e70b81)) (q (w 0x1072074c2a90745 0xf1435287930316 0x4f6193831081fb 0x18b20aec02d0a11) (w 0x12ac1854181805a 0x9ee1cd841084a7 0x602142c02d0e79 0xd2440842bb8956))) (q (q (w 0xbae1f485088597 0x143217ec02d0a09 0xb8c1ec430d893e 0x3dc21f81808623) (w 0xd0626a850c867f 0x9ee1d6842504f5 0xb3a1a2c02d0b21 0x21121a4c2dd0532)) (q (w 0x1c441af434b8402 0xdb60d4882e86af 0x3e2069c33101a5 0x96c1fa4379853e) (w 0xf2601684228733 0x1b8a1f4c30d09f9 0xbf2203c0b90472 0x109e087840b8472))))))) (q (q (q (q (q (q (w 0x113e13c88190c59 0xb3a234c02d0a15 0x1f7c18f446b8556 0xd041cf431b8636) (w 0x1aba1cfc02d0683 0x72c0ef446f805a 0x123601687a0890b 0x1522025c3b90095)) (q (w 0x124612e85b9042a 0xe9620e818b0749 0x1a1c11d83390c39 0xb41dd85050b96) (w 0xb5434b87c6894b 0x1a1c20e83ab07a2 0x141430e84e10466 0x172c1dd870f0886))) (q (q (w 0x1d4a254c4a5005a 0x216a254c4a9094a 0x27c1d583cf02ae 0x8d42f9863f083a) (w 0x138422a8233046e 0x110c21185050c3a 0x12a42ff870f04ca 0x167c30485d5094a)) (q (w 0x172c248857d0776 0x1dcc2ff44a5805a 0x12442be80ad0186 0x12960d884a48953) (w 0x8d40e986f90c7d 0x1b8c0ef8455013e 0xb40b5842304ca 0x189c30a41df8186)))) (q (q (q (w 0x167c2ea85f303be 0x15f42e5825f03fe 0x18fa0efc3bb0922 0x77c026829f853e) (w 0x172c248857d0776 0x2c404741df805a 0x3942b181770916 0x6a430e83250662)) (q (w 0x202432487c90116 0xdd40ac83870976 0x1b1c151835d00c6 0x15f41dd875702ea) (w 0xb8c01685cb0922 0x8d44354063863a 0x6b400c853f0f0a 0x18c40d380f90356))) (q (q (w 0x1154238816b0c82 0x6601684230882 0x158c30e833109c9 0x6ec3c0870f0f92) (w 0xeac18881a9037a 0x134167828d073a 0x5ac28486ab0032 0x77c2ff80630c2a)) (q (w 0x1754171825f03fe 0x15f41dd859f0c12 0x186401685cb0922 0x7fc00c4063894a) (w 0x185412f804f0033 0xeec2cf86090baa 0x14bc2e584910afa 0x1d642b1408f80c6))))) (q (q (q (q (w 0x17fc05680b10546 0x15f41dd863f01f2 0x13c244844d0922 0x15f2058c4910afa) (w 0x12a41bc8491009e 0xb4248857d0776 0x172c031852f011e 0x8cc1db885682eb)) (q (w 0x56c134861d0ac6 0x15f41dd81af0dba 0x13401685cb0922 0x14bc04780b102ea) (w 0x129430c85cb00c6 0x6bc43a852e80c7 0x174211807d0352 0xeec2cf86090baa))) (q (q (w 0x186401684910afa 0x6412f408f8bca 0x1794047861500ba 0x18242ea84a500c6) (w 0x12442be83bb0b3e 0xa8c01f40198b96 0x18e0858134807f 0x23e2bd83d30a2d)) (q (w 0x61a058c02d089d 0x6c40fe4135805a 0x126024855e82b7 0x15da0bac8190301) (w 0xb5c163417780ba 0x6f641385aa830f 0x20a20efc28b0419 0xb9436941fd8806)))) (q (q (q (w 0xe0018042841b 0x1d4a021c2df0ef1 0x6c4386428b865e 0xc263338308858f) (w 0x1f0218ec40107e1 0x10a4408417382e6 0xce619c86be870f 0x12721ddc2b70859)) (q (w 0x19416743d38852 0xb4134406585c2 0x106c15b87d484d3 0x10a61b1836e8837) (w 0x14b2216c2b3059d 0xe6c209444d80a6 0xc3618684828737 0x3a41ec818907a9))) (q (q (w 0x16f2074c6950772 0x6262b785db0186 0x1bca1eac0970269 0x178a209c83b032a) (w 0x1732227c57b00ba 0x120e3418553048e 0xea2245c2790609 0x1921d4c3a30a46)) (q (w 0x1b5a032c2e10f56 0x26c2a142e18562 0x122e24583070b66 0xea61d484030f69) (w 0x1aca201c6b10a09 0x14040ae42bb8576 0x12761c582e08923 0x91c016877b0595)))))) (q (q (q (q (q (w 0x15ec2bf83370a9a 0x1f72165c335093a 0xc942bc844309fe 0x15ec21283370a9a) (w 0xe6a221c3350afe 0x91c016832507f2 0xcd42bf83370a9a 0x143c373856e894b)) (q (w 0x15cc15882ab0ae2 0x15f416585770652 0x1d2c28644a9805a 0xe8c1c085bf06a2) (w 0xaac3b387310dee 0x9c2bb8329056e 0xb2c2b884a907be 0xfe4123839a8747))) (q (q (w 0x15342bf83250746 0xf7c19a8027066e 0x4f42b640278952 0xdcc1a8822e8737) (w 0x12b616586f68747 0xe8e0ff81410745 0x15ac1cd821b09f5 0x153419485730746)) (q (w 0x13141658577066e 0x15fc2bd84250a1a 0x12a42528027066a 0xb2c2b884ad0b7e) (w 0x17b2013c0270886 0x12e20d9c0530366 0xb428642cb805a 0xb121d1c4c50737)))) (q (q (q (w 0x1fe42a9428f851e 0xb163f885c10166 0x1b8a212c2390aa9 0x16fc043444382d6) (w 0x1f2043c5730afa 0xb4358852d0216 0x12962cd86070ba6 0x12a62bd81050ac1)) (q (w 0x10ca256c1b107a1 0x8441098785109e 0x5a402b846c8963 0x12e605088128967) (w 0x12ee0ab814f06dd 0x1e821d2c3bf0749 0x8ec0b586af0402 0x171c1a985c4877f))) (q (q (w 0x131e3eb85b48983 0xe22267c16b0c71 0x11940b844d3899a 0x108c22a818e88cb) (w 0xedc38a44d7805a 0x424085851289d7 0x13ee1c0861e89db 0x30e17980c30629)) (q (w 0x13f60d7804f00f9 0x17dc30487a50bd5 0x15ea280c36706c2 0x106a285c52d009e) (w 0xa6c3aa441b8802 0x14be27e84228a37 0x1b32033c2b100cd 0x6b40d582170b5a))))) (q (q (q (q (w 0x174c303859b0af6 0x14fe0b085050a8e 0x100a2acc38b0ed1 0x75c04880ed0466) (w 0x964070802d041e 0x4640818067067a 0x142ac825d0cfe 0xb6401182af0d4e)) (q (w 0x1a4c00f82810292 0xb643b2401f85b2 0xa04378801f06be 0xb14367878a803f) (w 0xb40c086db087e 0x15fc3c186cc80cf 0x6a437040918a96 0x4411d80e50a7e))) (q (q (w 0x108c2478181087e 0xb7c09940e1805a 0xaac38240ed8dca 0x14fc16c82330046) (w 0x10fc070809101da 0x7c01680110302 0x19c2b64011803a 0x1dea008c0110ffa)) (q (w 0x44011c103104e 0x7c20a401184ba 0x17e2008c2590022 0xe9a00fc5770c9e) (w 0x1ea201ec2a7007a 0x5e2003c0070f76 0xb6c416829b02b2 0x246194872280cf)))) (q (q (q (w 0x93a01fc03f0ead 0x386286863109aa 0x62076c3330f99 0x6610a85b904b2) (w 0x152208cc0d90911 0x20418a40198032 0x18b425a80bd0db6 0x52601686e28267)) (q (w 0xfaa028c10700a1 0x10ac13981c705e2 0xed426e84d909b6 0x5c0c28155079a) (w 0x69c3d082890066 0x131421184710ee2 0xd0428484e70a1a 0x6bc289410786a6))) (q (q (w 0x5e63e8801882b3 0xbaa0c2c41b0031 0x71e0e584850e0e 0x211a0ebc27510d9) (w 0xb7c167424f85be 0xaae1fb801884e7 0xabe176835107c6 0xae2162c64d0031)) (q (w 0xb5c0d942f18d66 0x18ec25485048367 0xde216bc02d0b92 0x144a18ac02d00ba) (w 0x14d219ec5170212 0xcf619e81110216 0x7921a0c44d0bc5 0xfcc00c41e587be)))))))) (q (q (q (q (q (q (q (w 0xed61f8801886f3 0xd7a1acc3590031 0xfb400c435f87be 0x78e1ef81e2879b) (w 0x621f1c4010031 0xb41e842f985f2 0xf3e01683ce87a3 0x621f6c02d0821)) (q (w 0xf7c1ae41dd83ba 0xfc6379801886bb 0x621f9c6fb0031 0xb41f043f78c52) (w 0x100638b801887c3 0x62208c3df0e3d 0xf7c390441b8a22 0x1136016850e8847))) (q (q (w 0x119a242c7330031 0x8bc00c4467805a 0x76e01681da845f 0x6226cc66f0031) (w 0x1f5400c44938926 0x13763f9801889b7 0xe5a23fc02d08fd 0x20ec00c4397805a)) (q (w 0xcee19d80188a0b 0x4b2284c6ed0031 0x116c00c412d805a 0x1436016880088b7) (w 0x1142287c02d0bb1 0xb41a34451805a 0x14460168804868f 0x1f12005c00b0031)))) (q (q (q (w 0x1d1400c453f87be 0x99601682648a93 0x11b21ddc3df0775 0xb409e446d805a) (w 0xb403e413d8032 0x36006801880fb 0x6218ec31d0031 0xf7c1ab45598e9a)) (q (w 0x158e1ef875286af 0x621f4c02d07d1 0xb404741fd83fa 0xa2e1ef828a811f) (w 0xbaa2bec3df0e05 0xb418642eb805a 0x104e2098018861b 0x101a201c02d0805))) (q (q (w 0xb421e4407805a 0xf1e01683c6887b 0x21a14fc02d053d 0xea400c408787be) (w 0xea601684b28033 0x110a259c02d0a5d 0xf7c2804443805a 0x13f601684fc87bf)) (q (w 0xefa256c02d0959 0xb407043bf805a 0x4ce016813281c3 0x41a280c02d0c8d) (w 0xb40e34107805a 0x71e0d881a4805b 0x89a297c63b0b91 0x2e41938241072e))))) (q (q (q (q (w 0xe6c1a9875e864f 0x162e23883c8872f 0x14260fe835b0a11 0x16362e381db0b89) (w 0x15dc2bc868b0fc9 0x21a40f982ea8b23 0x7ce1e48441038a 0x77e1e881df079d)) (q (w 0x171c2e287010b4d 0x167627883fe8b2b 0xb2a2cfc1cb078d 0xf5c0fc42cb8172) (w 0x10420fcc3c3083a 0x14e21e1c29d065e 0xe6435945a1821a 0xae42d781810956))) (q (q (w 0x2ac02380e28733 0x8e405c82170432 0x16042d883990b4e 0x168406c84490b52) (w 0x2542a8806d0036 0x60425586b30a72 0x16da023c2b90b5e 0x8e4192816110aa)) (q (w 0x11c28e85a50596 0x12ac35985a107ea 0x15442d782b90302 0x1bfc0dc8268808f) (w 0x45424582330a3a 0xeec1fa85ab083a 0xaa432581030532 0x11c19584110632)))) (q (q (q (w 0x60425580d90912 0x7e4201406d8572 0x1a7c08a848b0466 0xfd42d5841d0206) (w 0x12ac14c83bb0cca 0xae4181806d0302 0x1b6023832b0822 0x8cc28e806f04d1)) (q (w 0x40c08a82c30592 0x19941fa85ab083a 0xc1417682990776 0x122425084ab00da) (w 0xa3415c80d90302 0x1b6023832b0822 0x10240ba87190b65 0x16ac20b835f0162))) (q (q (w 0x1b414c83bb0786 0xae4023832b0822 0x102c10b81b4808f 0x1a7c37f85a70b6e) (w 0x9dc2b585b3092a 0x2b42d5833f0162 0xc7c1dd85630552 0x16a42c085b10822)) (q (w 0xc1c17782ed02ea 0x16bc1948539021a 0xae40c084ab0d66 0x6bc311406d8aa2) (w 0xca40c8810d0a3a 0xf842d2406f8aa2 0x14e41fa806f0b5e 0x36427f855100da)))))) (q (q (q (q (q (w 0xf242208181096a 0x16aa023c0470b76 0x1c2c02880ad03ee 0x16bc17686cf0a3a) (w 0x10fc25586b3060e 0x1ffc19b85390302 0x1462b580470572 0x1b608980cd0dd1)) (q (w 0x143c0b186fd0fed 0x147429c806f8222 0xd3c16c85ab0322 0x14402381130196) (w 0x7ec20f86d4812b 0x25411980ef0e26 0xad415980cb0b4e 0x1440238113069e))) (q (q (w 0x96c119806e812b 0x14742d5809501d6 0xd3c0c882d9056a 0x14e402380510226) (w 0x1bc158883680df 0x11e02380510226 0x1b3c29c810d0aa1 0x1474088853880a3)) (q (w 0x10043c8405180a2 0x1284029830d0b66 0x6f42db82b90302 0xb6415482e50566) (w 0x20dc16a86cf0a3a 0x11c03685af0226 0x16042d884b280a7 0x14c2b580510b52)))) (q (q (q (w 0x782029c6cf0a3a 0xf14195841d05ca 0x1be10083e680db 0x25612883c510ad) (w 0xbaa055c1310e55 0x8e428840b185e6 0x13341a583fe8197 0x84c22b843909e2)) (q (w 0x170c2c280cd8422 0x13e40bd840d0796 0x10a2071c46909d2 0xf9c09080cd0402) (w 0x38c125841907f2 0xf140bd840d0796 0x38e23484e909f2 0x107420c840905c1))) (q (q (w 0xf1407184c10496 0x150a071c35d01fa 0x38e07180eb842a 0x32e3db80cb0ab9) (w 0x17dc35287b30199 0x88c05c811f02c6 0x10341e582390d52 0x11040e5835d02f6)) (q (w 0x11a427484f90792 0x1b404a80e30196 0x4c61a9855e81df 0x10641fc80fd0091) (w 0x4c40664049878a 0x156c024818b0d4a 0x13a406580ef0a9e 0x38c0e5846909f2))))) (q (q (q (q (w 0x5ec20683cb06ba 0xd5a024c06d012a 0x7fc02480ab07ae 0x12419a84128093) (w 0x1b612e80508093 0x60204ac2371095 0x124428140ab84a6 0x38e1d683968197)) (q (w 0x3be23484a7060d 0xb541e840fd85da 0x5d625283c88263 0x24c12c80ef0039) (w 0x3bc15c418b85da 0x3be0c582ed0126 0x102a0c5c2750155 0x8f411f41b5835e))) (q (q (w 0x2dc05a846f0856 0x4ec09f859f0396 0xbf418081f0816b 0x9a205bc27b0196) (w 0x5fc3bf40cb8e12 0x11a425383048373 0x6f62e7826f04d6 0xfdc1ac8409045d)) (q (w 0x7c61ac869483c3 0xd64105840906f1 0x5e60f083f702f2 0xfbc1da84090925) (w 0xa6c0bcc17906b2 0xfd41c641e18802 0xd3c07f810304ae 0x58c09c851b04b2)))) (q (q (q (w 0xd64159875d056e 0xe840bc842d009a 0x3207fc1f103c2 0x63407f837b071e) (w 0x361ac81f103c2 0x3fe15183431045 0x37e190808b01bd 0x1f209cc1770fdd)) (q (w 0x69408e82050b62 0x197c1e4813500ba 0x10aa0bbc1bd0736 0x15e0de805b00ae) (w 0x151c084825b0af5 0x3ec23e80f680b7 0x29415d4179837a 0x3a427584e2831b))) (q (q (w 0x10fc0cd818e83c3 0x15ec0c082d70292 0x12a429785610b92 0x35406d80ad0337) (w 0x19740c740cf819e 0x10fc0e2817d02a6 0xcfc23f814905ae 0x15ec303859b0302)) (q (w 0x12a429785610b92 0x54c43540d5837a 0x36e247844104d2 0xbe40a4c0cf0d79) (w 0x3563df80d483e3 0xe9c12084410e4d 0x15841dd861b09de 0xd443ac832f07d6))))))) (q (q (q (q (q (q (w 0x7c42e480090eae 0x7de067831705da 0xccc1ce840f0c35 0x2d41388561006e) (w 0xfac0c1813b027e 0x135427386410d32 0x57417581f30cbe 0x1c342cf846f0736)) (q (w 0x1e6402681f70c26 0x166c03d82ed062e 0x17240e580cf0c0e 0x186a05ac1bd03e2) (w 0xc7c3c783310f46 0x186a0c1c5c9019e 0xe741d5840f083e 0xbac19083f9051a))) (q (q (w 0x13540c182ed016a 0x1c34237839b0466 0x17240e580cf0c26 0x7dc26840b583e2) (w 0x72c06780b51042 0x5d205ac1f10b92 0x5d612d857b0a16 0x294039863d0155)) (q (w 0x96c2bd805b05da 0x9642db85f105ba 0x2d42db405b82ea 0x5d602d825d016b) (w 0x162c32041838a16 0x5d403441f78c26 0x1435881f70ee6 0x16c2e480cf0012)))) (q (q (q (w 0x3d424640cf8306 0x6f41cd865f0d32 0x97443b80d481eb 0x16c06782dd00f6) (w 0x52402d80b503e2 0x15ec1a6854680b7 0x178c0c0843f0be2 0xd4c309405b80b6)) (q (w 0x1341338282816b 0x33e0de81030202 0x16e330825d00b5 0x3562f1828f0c25) (w 0x992080c25d0cc1 0x9642e485f10132 0x15ec084805b0bfa 0x151c2a085b70202))) (q (q (w 0x5260de84b28203 0x13720bac1090a8d 0x83c00584d906ee 0x60e0de82968017) (w 0x20f8c1bd0861 0x6f421a4001837a 0x7e60de843683ef 0x10ba0fdc1bd0855)) (q (w 0x6f4060420b837a 0x8be0de86708183 0x213211ec1bd1019 0x6f433b423f837a) (w 0x7560de81d48483 0x1f2062c1bd0189 0x6f4141407d837a 0x9460de84fc8497))))) (q (q (q (q (w 0x41a0e8c1bd03a1 0x9d41824107837a 0x7417682a505a6 0x96423484a70076) (w 0x94e2418160837b 0x14542ad854f0291 0x170c2c2814884af 0x95c26b82658a3e)) (q (w 0x15b40da854c84af 0x6d63bd82570a2e 0x11c407c822104d1 0x6041e4843f091e) (w 0x95e15287988443 0x95c02680610369 0x9641528321065a 0xac4167406184ba))) (q (q (w 0x34401d81bd0636 0x2412c825d00c2 0xf4c2a64009854a 0xca422e40618afe) (w 0x6f621683a6836b 0x10fc05286cb01f1 0xe00181b484af 0x822135c0d10ef5)) (q (w 0x35c135426f839a 0x6f42bc426b836a 0x15ac02080ad0b3e 0x15b401d82a50012) (w 0x1060da80dd01ae 0x940dec2390885 0x2b42a6856d0082 0xc06b80dd01a2)))) (q (q (q (w 0x95c19f4003836a 0xae405683490302 0x9ac00481b50076 0x208409340038006) (w 0x22c001812b0006 0xee1d187708013 0xb6c1dc803d00cd 0x10603e83c8807b)) (q (w 0x19d4033c46b069d 0xa7c2bf408b857a 0x13c14f40d18c02 0x96430085cd0216) (w 0x173206bc57f0b76 0x42412c8601053e 0x11ca06ec57f0a96 0x101c23f815302fa))) (q (q (w 0x159424182fd0266 0x9cc045828d022e 0x7fc30580dd009a 0x1e0c30083cb0b9a) (w 0x15fc2a5810904b2 0x344084854a8117 0x9642bf85cd00ba 0x35c298808b0bce)) (q (w 0x14ea045c25d03fe 0x3462de856d069a 0x66a043c0870ae1 0xa440b740d78f7e) (w 0x88c01a822481bb 0x49e0ba857a822f 0x22099c1fb0865 0x98c111416f8546)))))) (q (q (q (q (q (w 0x5d60e583c90882 0x2aa083c107072d 0x82c24b419b861e 0x89610a8050836b) (w 0x1442088c1110a3d 0x4142b642578fc2 0x98c288426b8aa6 0x78e0f1823084ef)) (q (w 0x1a9a020c1b10081 0x804111423185ba 0x15c21984b102ca 0x84c10882630496) (w 0xcfa125c47104ce 0x5c0ed40bd817a 0xdc1cf4015802a 0x54c0d04037806a))) (q (q (w 0x8240e082ae82a7 0x5120d0c14108a6 0xbcc2e041c1846e 0x9ee1f383e50396) (w 0x69a141c05b09bd 0x1542147c11f023a 0x8ec05b429180a6 0xa5e0d580da816f)) (q (w 0x8ec387816b0792 0xd540fc84be8537 0x69c16381a4853f 0xaa611f8476854b) (w 0xabe1e482970e1d 0xc5409a80f30081 0x16142de85c90567 0xd941e742b58b86)))) (q (q (q (w 0x5ac0a242b786c6 0xb1e1c98220828b 0x36e0d5816b01b5 0x47608e87e30b35) (w 0x113c02e87ed0bcd 0xcac2be42c981e2 0x1c3c11d82968597 0x1724303861b0e1a)) (q (w 0x1c9419e42978792 0xfe401642d78206 0x30c04f826c805b 0x73c117409f8026) (w 0x180c2c981448187 0x8bc07a41458c1a 0x4c01981f681eb 0x87419f80f9073e))) (q (q (w 0x13d41ff81cf043e 0x8d411b8439025e 0x11a42748181087e 0xec0cc8396843f) (w 0x217418883810756 0xcb40b7426d8352 0xb7616d82d082df 0x3e2172c7f50b6d)) (q (w 0xfb20e9c1d30552 0x206a154c36706ca 0x1daa177c3130f3a 0xa3c03e4301879a) (w 0x2ec117430588e2 0xedc1f840bf817e 0x3940d4820c861b 0x11602287108627))))) (q (q (q (q (w 0x168a18bc72d0c21 0x47c09185970fa6 0x3bc04482aa8633 0xaae1fc82ea8113) (w 0xfac1f382ff05ed 0x4d43f7820885ef 0x48e091829e85ff 0x10fc03f81eb03a5)) (q (w 0x6041e38443067e 0x2740da827e83a7 0x41a0dac0a50146 0x70c0c141eb81c6) (w 0x1cc1048059039a 0x75213fc4690876 0x9f40c141d583d2 0xe140e681c303d6))) (q (q (w 0x5042ca82090b1a 0x169c2e285850b86 0x11a427c843b0b8e 0x1640ea82088387) (w 0x11920eac02f0282 0xd1401a817d03ee 0x27405180f308da 0x3dc0ea80fa82fb)) (q (w 0x147a0eac45508f6 0x6ce2e285bd0366 0x17e02f820b0889 0x7ae36280c50979) (w 0x1edc113816305dd 0x1ae2fc85c500d6 0x7140f9830f0451 0x2aa0e2c3c90882)))) (q (q (q (w 0x12e409180a70342 0x50413c84530752 0x13e41e4847b072a 0x4dc1f540ab88d2) (w 0x1364428831c8247 0xbb4191839e83e7 0x82e23484e907d6 0x14c428a83270a49)) (q (w 0x170422685bc844f 0xc14c80de8453 0x9e013872281bf 0x9f638483930c85) (w 0x1a8214cc4b90495 0x29c11e429f86aa 0x18e410484b9023e 0x7fc12f42ed8282))) (q (q (w 0x18e401881b885df 0x6e62c285c5068a 0x8dc17685931095 0x84c0f781b90396) (w 0x11ec23881b102c2 0xbb623484e90792 0xc3e1b3836107cd 0xc6e25c80a703f5)) (q (w 0xa663f482990bc5 0x9e4161828d0935 0x1eb401485c50b7a 0x9e6081877905aa) (w 0xcf4161c6cf0ef5 0xc861f18420863f 0x58410982110371 0x11c42e185c90362)))))))))) (q (q (q (q (w 0xbb415c41b98792 0x11a4274830f03fe 0xe540dc81cb0a82 0x128413c42ed881a) (w 0x9e6176835d0302 0x12e4104801303f5 0x212c2198141068a 0x45c111811f02ca)) (q (w 0x6c413182130422 0x4e0e5830f0052 0x1eb4009859b0531 0xa413c81cb061e) (w 0xe540ff82ed0206 0xf24220847b081a 0x9e6190846909d2 0xa8c07f87290011))) (q (q (w 0x15ec3f6857e81ff 0xbb63f686628533 0x110423d80130c35 0xc8e23484e90792) (w 0xa404980a1019d 0x12fc17a81228127 0x33e21c843303f6 0x9ac08586cf0a3d)) (q (w 0x1e0c13b41238ada 0xcdc16b426b8afe 0x48c135823b04ae 0x29c08b81fa84d7) (w 0xb5e25882090972 0x166c3f482b90476 0x11c40ff82ed0c36 0xc3c1e4844108f6)))) (q (q (w 0x11a427481b90396 0x21a193c279072a 0x62412580a10176 0x8ec3968511023e) (w 0x48c0e5801304d6 0xe54093842307be 0xf24220847b04f2 0x11a427481810956)) (q (w 0x14ea043c3270052 0x5042a140bb842a 0x2b40498209042a 0x8ec3968511023e) (w 0x2ec0e5830f0646 0x11ec2748327010e 0x9e41ca83c908d2 0x10f)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805962143481282566),(1,14698537099),(3,1085494515870302376),(4,8670960626971927199878),(5,9335133465824862584946),(6,129208120197234),(7,657604719695413264),(8,13893034119),(9,61483164249228211046918121905908539425),(10,517972787932028935),(12,1058470170803372146),(14,1523798),(15,69521278119894782356971552),(16,100067437764751),(17,13892829217),(18,1040418382992457758),(19,132501889859614),(20,704545),(21,15637487750),(22,74054824005140013426073642),(27,58830448975883),(28,1288047087694594065),(29,517972787999858726),(30,132506923425978),(31,1058470171944542394),(32,4169414539314941124622),(33,139104395845792),(34,1139543212648317114),(35,12214755382),(36,139104395567159),(37,16175161551),(40,12214255649),(41,12215099446),(43,1751943688038268943),(45,131956093378672),(47,193128923104871765245213884422),(48,96723363439837994205577246),(49,157232243326993),(50,113810192195729),(51,114363102134414),(53,517286693199902678962199380812900195942492),(54,10670751777),(55,13651113095330338889767),(57,17594266599438),(59,139104395854000),(60,16174547101),(62,130869909538289826031460366),(67,8855495627749337227319),(68,1017896538175750258),(69,9298244500518859669618),(71,911196410293036462894704099358),(72,16175030432),(73,8782677069860999714217159731453975),(74,4125806660891960694058131874778857705832775714),(79,470969905621178990970224987485254044540943),(85,71028598223926865468809271),(88,522480784801194034),(90,8855491060922825105507),(91,309519468376650186454288580640),(93,12482723895),(94,409845160357314579),(95,255045873415228714428810911771),(96,14942272545964605792262),(97,2332732150293357327472211335110666),(98,14942272559708702466054),(99,936862535504150543),(100,539769060099315557196938428422),(101,96722920717973624549802014),(102,503677388511103851826673063300294013976610),(103,33798507800422718754171393896098305341902251180038),(104,10552465453950287142970),(105,1058466322848374941),(106,827016490425814930981164548110),(107,1080966175754780784),(108,413),(109,8782565641052585654026326000410656),(110,13355924648407215857675),(111,8117553794562533867676),(112,515045622238861879591110434838),(113,4612203994514123972650),(114,1441220604195110944),(115,86446239720617418101612566),(116,132506923581620),(117,15435874359),(118,1139531115805499549),(119,1728663),(122,145657968880994446161649843402404968677386),(123,1288047087694594070),(124,1288047087694594062),(125,1288047087694561294),(126,14160683030),(127,129207784661199),(128,16107331696),(131,2515303549404408924402198767779874),(136,837748699420696601),(139,1414163272303001611),(140,321),(141,80273610948643),(142,166042362265635),(145,102265185058849),(146,91819019944070),(147,131951999451169),(148,98416089710726),(149,124804368777350),(150,13578424996245335941165),(151,14905419600110310195234),(152,1657439569421631536),(153,247603725516224686323537100806),(154,43432857034774),(155,194620672491619),(156,69520835506141546326319119),(158,563012631691485213),(162,6125867125758188055375005291511852),(164,450378656582459409),(165,1040455772025569414),(166,16980517095),(168,891425031278863905493223014470),(169,20267221033),(172,9664077848),(173,1657393389933256784),(174,416),(175,86867257516055),(176,7583793184),(183,1058466322848129158),(184,10994736881380184383498),(185,1085496717980688557),(186,517946396431958049),(187,819698566112215071),(188,122414291183437625738649622),(190,262474420308425724203454652439),(192,428),(193,32342455257716895141478406),(194,16980082802),(195,12322933991431280402446),(197,109407246106646),(198,517963990765592607),(199,10551803340134145040398),(200,14765252753),(201,132506654990509),(205,3357699275819103510550),(208,886458763679773548575596142614),(217,569514684613822455750634979383),(218,193140409412957761349448032266),(219,10551929453568162258958),(220,72544035516879465576063008),(222,58827831746586),(224,50180425894266592825286160888082284578),(225,4746653355894327899029282692218902),(226,34760565327021164353462314),(227,166033839407118),(232,143617366974359995321851920390),(233,282282669899700407778874220570),(234,1072090532207288853195393327126),(235,936862531476611143),(236,10604437643),(237,517972787932479526),(238,100617327632498),(239,911158025053400111273719726114),(240,139104396075234),(241,465521978768795551508016021619),(242,837768498751094899),(245,503637012845616319352831089184252593659910),(248,1787947744971800582),(249,9335070417079615520882),(250,139102986346675),(251,1823976541990764550),(252,1841990940500246534),(253,1751918947952836614),(254,132506654777458),(257,168229171781655),(261,66194370739048437453832234),(262,16175128752),(271,168799163815690331263025957999762150260767),(272,265738768441663502),(274,12214083609),(275,63145348291008882482235112238170464272),(276,65894058065288417879187514),(279,31133529438102815655477258),(280,127007485730951),(286,50180385232885341968700090921890496518),(287,1823976542863245327),(288,14351814606019314769930),(295,132505044123808),(296,15975330746489054158865),(297,1135009371148656672),(298,132505178193935),(299,65892287042749350055206967),(306,837748699420688415),(308,175925887369248),(310,72845418236913098599227441),(311,11437499269896189689875),(312,29922832695026112912244742),(313,132505044336782),(315,517946396431884314),(316,9335133494415654862903),(317,916141522391061676920597569591),(318,747788327911550634074047643678),(319,19109822904840388575423500195379535894),(321,1080984316354281584),(322,63779392733266),(325,139102919450739),(327,20267163662),(328,12214255644),(330,1486237360290619402),(331,623994323982922495006081466400),(332,9298239963925561212958),(333,37783138202546107157233696),(335,108211921663782136048042039),(336,1062978719843827884),(338,11142914413086481104910),(340,208915598712892),(341,134697892593714),(343,309519467896823148815029977120),(345,4169414564054086975519),(346,8855364999162297057311),(347,202317723639856),(348,1491030),(349,63228026216470),(353,10604388385),(354,139102315233394),(355,62265509529831479871537183),(356,76171182000650979570343951),(357,139102919065715),(363,427446166563070690207085525194584086593570),(366,132505044304014),(368,16175136989),(370,1080963973643493399),(372,16174653585),(373,63779392602162),(374,1134969232464207904),(375,12483543095),(376,1540331135837102102),(379,916177787546131378791088799762),(380,120410684416114),(382,4026925088),(383,6288116491816483679071803713773590),(384,74055082110966301847634034),(386,15975330754185635553294),(387,188022327492630),(388,157785757630486),(389,1540278906820018198),(390,1139543212648267890),(391,203417369485362),(392,1085497266461343889),(393,11807001701686291423264),(394,43432857034778),(395,9298194897142962077738),(396,138554169499683),(397,7890624884941170270823672992423946),(398,139103389237362),(399,1294369),(400,16980467826),(412,139102180860061),(413,139100838666354),(414,10604380193),(415,17594266632214),(416,1080977169931173903),(418,56628540211214),(419,4243233078744013463607),(420,120410415964302),(427,1139543212111134835),(428,129208120270962),(429,15705358563),(430,15436898419),(431,15705333875),(438,132506721591345),(440,13208337187767973437495),(444,134155586650226),(447,113254932422687),(451,175929444237344),(452,1621357445551554600),(457,113260302041103),(459,517973337956999210),(461,424),(463,58830449360938),(466,1139539913509404845),(479,563008781253271600),(480,16174678185),(484,432),(490,355814609279770649),(493,132505044066449),(494,8597002492448422625334),(495,203424281813093),(496,940939013525403965817992208413),(497,16980549746),(500,3948067152569081397327),(505,115461003321458),(506,12215107607),(510,91284894117785883143143462),(511,112443752373284640605503538),(513,131951059501088),(514,16980476085),(521,139102986281074),(522,15436832975),(525,134155586977906),(530,927827290380279867),(531,32438814482449),(534,130306021081230),(537,14315123789751604543522),(541,3449143),(542,4169450593402606714912),(543,3514655),(544,3547451),(545,58827899101210),(547,936862535503691847),(549,98968060395688),(551,1080977170870697999),(552,32987429388305),(554,3547423),(555,14794739135668052885538),(556,3187043),(557,990912327095312498),(559,3186987),(560,3318099),(563,270242368740130830),(564,420),(565,121509995208846),(566,56628540162062),(567,58827899101234),(568,3547439),(572,131951059927073),(573,3547447),(576,927841589400092687),(577,138550948626493),(578,990912325082046578),(579,80273610948709),(582,3221569574),(583,3547457),(590,16175128797),(591,3481935),(592,3514703),(593,132506587979983),(594,15975961310915394265102),(597,3514711),(598,202317723697232),(599,3416411),(600,117276946786431952537042978),(602,3514715),(603,1035908187906162790),(604,11437373171306787553299),(605,196819494387753),(608,8634112156672665083962),(609,16980541676),(610,3481959),(611,8634112154473641828406),(615,11142315362309506523184),(617,1837530227665338408),(618,3481963),(620,139103388975218),(621,139104060145778),(622,16980443250),(623,1080944184179867760),(626,139104060407989),(627,3416435),(628,3449203),(630,9663946783),(635,1053922586415644778),(636,3449191),(637,1612416773058781282),(640,2213875027614258954266),(642,139102986403954),(643,10551929466762301792281),(644,1085496165339144306),(645,1080950781652107279),(646,517972787932512298),(648,517946946456313882),(657,130304208887976),(671,129207784661107),(672,16107044919),(676,1017933924591100018),(683,139103993192618),(684,139104395952242),(692,2072817),(705,819735405792378934),(707,837749804301860922),(712,896339319089276680710371368990),(714,886435798775119776134854410298),(716,515045625559591130262144147590),(718,120906233110587044828446770),(719,517972784979566618),(735,8486430102296889712670),(759,13825065015),(785,68722698223645),(787,129206508986510),(791,8043708243427744768027),(793,139103993299132),(794,13893157006),(795,1035947773277192231),(796,1360143716006101034),(800,1360145915297792014),(802,113812742217870),(807,562999985160060959),(808,13825917006),(810,3948013091777675517969),(811,1540278906819895327),(812,132506655146166),(815,3481903),(817,16912449591),(821,9298240005716868702286),(828,15089999657227509891106),(830,121509995208902),(834,1035930179346415677),(836,1135035759427665981),(837,8633787858466026315806),(839,3481969),(840,1139539913106604205),(842,15772434602),(844,1360145915297710094),(845,1139540462795194525),(846,1080962878159519856),(848,1612345298024710199),(849,8671010166567827783815),(851,1040445877024596103),(853,3416427),(854,66195662330929307807113371),(856,16107307057),(858,12618090908207934595091),(859,15772377242),(860,139103993348303),(864,233649442471950),(868,139104597270716),(869,819734300642762767),(871,1286289),(872,13356005721448725102666),(873,132506654998704),(875,132506722214096),(876,1040455771018895529),(878,1441220604194979857),(879,1085494518957400233),(887,127558852821198),(891,15772467407),(894,15772295338),(895,132506990731472),(896,13208386729564038815799),(898,139102986526908),(903,68723436552224),(909,132506923581659),(910,13318999609771288756258),(913,16175038624),(918,68723436568618),(919,132506923581647),(920,16175161576),(922,102265050841121),(923,708177872841491411418101317646),(924,139103993348315),(925,139102986395829),(928,1612416766616059942),(935,708163969013848120573620240416),(936,282282369181081190045405478946),(941,13651153627726985224245),(944,114363102478351),(945,132506722107595),(950,819754099772031030),(951,16376455337),(953,1058466322848104590),(954,1053928081825472543),(956,16980246688),(957,10604478497),(961,9298140900131283918875),(962,1747451634491203618),(964,1819509228529131554),(975,11031603344631304355874),(979,113808983597131),(982,16980238496),(983,8855491084563197567006),(987,8486484144393913065499),(990,1135035761441079339),(997,837768498281513018),(999,16175136944),(1005,16980082869),(1008,981871590654828571),(1009,166033839439910),(1011,1035927979517337616),(1012,1080990366620844071),(1013,1053941280395296874),(1014,68727060520992),(1025,1035926881885814886),(1028,1085495067438088337),(1035,126454441230369),(1051,13959954589),(1052,224307486441571),(1057,1612416773058781222),(1058,108816532138533191453835302),(1060,16175161575),(1061,503638508409663170661393010583121042931746),(1075,13892837533),(1080,123323641973908741550309414),(1081,59485224696296469153607600217912557602),(1085,13892821137)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2536705,get4 s2536705 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2536705 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6263f6864f0bf9 0x100c032c11500c9 0xae2125c8670906 0x7fc30885e70156) (w 0xc8e3f6854084d7 0xbbc0dc824b04d6 0x6e60438279072a 0x92e30880ab0bcd)) (q (w 0x17c22c8017053d 0xd1408f81690962 0x50425c82670c72 0xf2423d84710052) (w 0x2ac078846909f2 0x1cd200bc029072a 0xa42e481b30d9e 0x155202fc1b90dee))) (q (q (w 0xa40558017021e 0x14f40558542802f 0x1bdc02f82250157 0x21c0dc802903fe) (w 0x822043c03d00bf 0x12c2078c4b10636 0x664078410f80ae 0x1c3c3968117023e)) (q (w 0xc3c15c86630476 0x110427480bb0396 0xf24234847108f6 0x17c0ff835d008a) (w 0x3c619a830c808b 0xae41b883810e61 0x17142de846909f2 0x5a60ff805f010e)))) (q (q (q (w 0x5a415c82150155 0x11604381ff008a 0x822055c2290b89 0x95c3db80930282) (w 0x13a41ef83c908f6 0x144405681cb08d2 0x8ec396811f00f2 0x78405581cb0cc6)) (q (w 0x244014808706ba 0x24e02f80450206 0x92c03582a9002d 0x13fc22084b502d2) (w 0xc9406c83c90302 0x1e439184830ef6 0xa4048809301e2 0x17c04380450206))) (q (q (w 0x1161948008802f 0x17e053813f0411 0x1bba035c165019d 0x13a413d4087871e) (w 0xef4150409388d2 0x2ac19a83a48157 0x33e1de84e48157 0x1adc31986ad05dd)) (q (w 0x1a420b2c32b019e 0x5961958165053a 0x5941a880930571 0xcd41de841707f2) (w 0x252049c1ff0156 0x2560b082130422 0x72c18785a30c36 0x45c08f806a8157))))) (q (q (q (q (w 0x98c10882130446 0x1104274805f061e 0xa41e4846908f6 0x1224189406b8396) (w 0x103c037411781b2 0x13a422f81df07fa 0x11a421984e108e2 0x84410980d90792)) (q (w 0x17242e681b102c2 0xda41ca85850b86 0x1cd2037c093002e 0x1ba091c12310ce) (w 0x58412286791072 0x170c2e485cd0426 0x5c1b483950b0a 0xc8c055406f8126))) (q (q (w 0xe54037846909d2 0x2124049801706d2 0x44429d406f802e 0xe5403587350d9e) (w 0x1ae037801706d2 0x3fc043829d0031 0x1ac00b8359001a 0x6605a860e802f)) (q (w 0x32a035c2150a89 0x14aa037c57f0476 0x1dd408580878d9e 0x7342ce40938af2) (w 0x54055c18308ae 0x84415287e302fe 0x17240a08385070e 0x171426085950b8e)))) (q (q (q (w 0x12240ff85850b86 0x13e41e4847101b2 0x2d600b846909d2 0x32e10a80170a89) (w 0x72c2378261099d 0x31434d86368223 0x77c097813f0756 0x1a140d882130fc6)) (q (w 0x8d411b81110c1e 0x167c237811d0466 0x72c18780cb02d6 0x36427081ff016a) (w 0x11a427483c908e2 0x7b414240b5881a 0x1f8c181818307d6 0x1a841c280a70142))) (q (q (w 0x171c2e481c30282 0x170c2e284c10b2a 0x13e41e4847103fe 0x29e00b846909d2) (w 0x110423d80130c25 0x5c23484e90792 0x2d401480a7081a 0x3160b581748027)) (q (w 0x2d401480a70026 0x13416685bc8027 0x9d414682c105aa 0x1a84368815b054a) (w 0x171c2e485cd0282 0x36427085c50982 0x11a427c83c908e2 0x4c00b815d0d56)))))) (q (q (q (q (q (w 0x5c1768612814f 0xc5a05ac0a70026 0x5960e5816b0222 0x8ec0a082d70051) (w 0x165c30b860d016a 0x29c0e5830f02ca 0x11ec22084e90026 0x5c1e4846908e2)) (q (w 0x29e08f811c8027 0x2d61d6824503bd 0xb6195802d0d91 0x72c18780950c25) (w 0x11c4053846909d2 0xaac20c40958792 0xbc1d581fb010a 0x190421981df027e))) (q (q (w 0x13840d882130fc6 0x11a4274830f01b2 0x5ac1e48471014e 0x8dc11a82330b3e) (w 0x352017c1cb08de 0x1b3c2fe82d50682 0x1584016833910ce 0x11bc01782330472)) (q (w 0xda4206809502d6 0x5c0c084a10026 0xb605d81cb05de 0xbe30987ed0c2d) (w 0xbc0b5872d0cc5 0x5c05d81cb005a 0x14ec04d82f0805b 0x12ac0ff82cb0b82)))) (q (q (q (w 0xb401481030302 0x17ec0f58276812b 0x314014846909d2 0x72c02f81030596) (w 0xa400b83c908f6 0x4c1b480a7012a 0x4e01683c908e2 0x17e08188370e69)) (q (w 0x17242e6815b05aa 0xb406c84e10b8e 0x32a009c0170026 0x4e009802d018a) (w 0x84412284e103bd 0xb60d8816101b2 0x2560b082330309 0x2da04dc0fd0589))) (q (q (w 0xaa42a285470a6e 0x36427f823b042a 0x6441198402816f 0x4c17783350a0a) (w 0x31417680ba818b 0x32c05b861a8197 0x31400b80130176 0x12b41d584c2816f)) (q (w 0x4c1f1877905aa 0x2dc06c84e10206 0x11e417387788027 0x4e05b81030026) (w 0x8542a583bf00d5 0x5c00980bb0362 0x15840868546818b 0x184c1df86b10d9e))))) (q (q (q (q (w 0x2dc00980c50c36 0x1a62009c0170176 0x1e140e4820100ae 0xf2423882fd08de) (w 0x1c741c440b78422 0x59c0d58638818b 0xf2c26080cc8197 0x170c2c2840d0026)) (q (w 0x32c23484e909f2 0x171c2e283c908e2 0x4442a240d5802e 0x150c10a83c908e2) (w 0x35600b80d5042a 0xcd426c81f503e5 0x5c0ff835b01aa 0x21ca06ac013029a))) (q (q (w 0x44c03c40fd8426 0x43616a83e880f3 0xb3c13a87410ec5 0x179a088c2db05ba) (w 0xae408884b9021e 0x11a427c847b03fe 0x50430585a30026 0x1341e484710176)) (q (w 0x3543de861108da 0x454289410f802e 0x18ba08ec0130122 0x2dc03c822700ca) (w 0x1514221846f0242 0xaa410a86dd023a 0x2ec177810f0476 0x36427f84890026)))) (q (q (q (w 0x60425a83c90882 0x133a032c01701aa 0x170205bc61104ce 0x17142de805f021a) (w 0x17e09180290b8e 0x1ac05b8267077d 0x11c4009809100be 0x40c00b80d50792)) (q (w 0x1c3c2a5401780ca 0x1f3c0d482150a76 0x4c00b838b01aa 0x40c24e872280bf) (w 0x4e009801700be 0x1b4c3b18021059d 0x4c02340178716 0x17e0c785328043))) (q (q (w 0x1b2032c2d503ad 0x8d40e0406b8026 0x6c41e4816108e2 0x2ee3f685ba816f) (w 0x58206ac369016d 0x43602985510472 0x13402786270a61 0x6040c4843f0e6e)) (q (w 0xfe1ae803f021f 0x22087c10f0531 0x155a004c2a3065e 0xf7c05380b702c6) (w 0x5741e484e708e2 0x4400483690026 0xd7435c411d84be 0x147c43d84828243))))))) (q (q (q (q (q (q (w 0x6c41e4825105fa 0x170c2e4856d0247 0x48401f814d8b0a 0xc84090814d0532) (w 0x5bc1298282807f 0xfc12f80110006 0x170c2c281228243 0xfc0a641238b92)) (q (w 0xfe01f8121021e 0x10fc43d809901cd 0x15b40c082650a76 0x2a41074099803a) (w 0xa9c348869d028e 0x47408084df03ca 0x2419a80cf0132 0x26601f825f0022))) (q (q (w 0x97c00882a30089 0x574257809e808b 0x1e0c3008041067e 0x62430d85a30c16) (w 0xaf404c814d0532 0x34022801d072a 0xfe011803f008a 0x8fc0e884f307fd)) (q (w 0x7bc022c05900aa 0x5740b0804109ce 0x170c260858700f6 0xa0c01f80130b0a) (w 0x266001825f0022 0x149c0b5807b01e9 0x5141a4852b001e 0x1340278055014e)))) (q (q (q (w 0x8842388235046e 0x6c400983c902c2 0x97c00180110506 0x3e2068099007e) (w 0x8e41d5869b0a99 0x1aac119856d0b22 0xfc0ae8161001e 0xc12f80110506)) (q (w 0x8d411b80be801f 0x5840b581d3091a 0x12dc08d84870362 0x152414184f70b0e) (w 0xd6c00880130006 0x1e0c0e9802e8133 0x2a60f780b4813f 0x6c405480950b99))) (q (q (w 0xda42e385c9070e 0x29c06c84e10912 0xb1204ac3c908e2 0xde205ac1dd05f2) (w 0xc05a812b0252 0x19f205ac3e30022 0x137420983750562 0xc7416283f30896)) (q (w 0x87a05fc3e30ede 0x11c40b5835302a6 0x1c1416740cf8792 0x10402682d9066a) (w 0x11c411982b7014e 0x3641e4816109c2 0x21ec06b40e78362 0xc2fe86550a5a))))) (q (q (q (q (w 0x1724080861309be 0x3d601f825f0022 0xbc308860b019d 0xfc3f681610632) (w 0xbe07a80e7029a 0x39415b87bd016d 0x11c40d8814d014e 0x3641e4848909c2)) (q (w 0x3d4073802f06d2 0x106a017c03f0026 0x2a072c3e306b6 0x2fc07782fb011a) (w 0x97a005c0b501ca 0x23601f802f0132 0x29c09187ed013d 0x2c00983c908e2))) (q (q (w 0x23412f803f005e 0xbc0058013052e 0x37a046c25f007e 0x2241074099890a) (w 0x2640958129024a 0x97c00880030652 0x23401f80948113 0x21ec298408d805e)) (q (w 0x185c28086550906 0x2563c186010f7a 0xbc04481890119 0x97c01f800b012a) (w 0x6c4046802f0112 0x4c017800b052e 0x3a017c03f04be 0x4c14c80b706d2)))) (q (q (q (w 0x5ac2bd85750ace 0xbc2b6803f0af2 0x8bc0e783ea801f 0xa4c0e282f309ce) (w 0x740ae848d075e 0x15dc34583970a1a 0x5ac2bd81b10aea 0x15cc2b6803f0af2)) (q (w 0x352007c02f001e 0x4c00785750ace 0xfc2bc816b0af6 0xa62007c02f0ada) (w 0xbc2b6800f0016 0x2e011803f04be 0x1e0c30880cf0885 0xc12007c5a30c16))) (q (q (w 0x1d8c0d482cf009a 0x52428f82e31012 0xbe2c285c30792 0x19f201ec03d0015) (w 0x44143855905b6 0xb3a01fc00b04be 0x1d8423340898ec6 0x83416d81a90ec6)) (q (w 0x45c2bf408d8716 0x26603881be812b 0x1d8c1af86d904e6 0xe2c0c988490da6) (w 0x24616f80910946 0x1dc14385990c69 0x154a021c2df0086 0x147c367826d0c46)))))) (q (q (q (q (q (w 0x171c2e285cd0292 0x2c02185850b86 0x1de01e825f0022 0x1492007c00f0c2d) (w 0x1c3c36e85fb04da 0x1224007801f0c9e 0x2c048804301b2 0x1dc01e825f0022)) (q (w 0x9cc04c8722801f 0x1d8c36b835f0db2 0xe2c0c988490da6 0x2c16f825f001e) (w 0x147c17487ca801f 0x142401781490722 0xf42e1858504be 0x36a00fc00b001e))) (q (q (w 0x8ec38785fb0bee 0x7c00983c90c9e 0xfc01e84a30116 0x7e007800b04be) (w 0x1dbc03481d90601 0x1c8c03886df028e 0xb84156842d000e 0x64c37f86d303fa)) (q (w 0x44007801f0716 0x1e00582df04be 0xf8428b86cf0a99 0x11042bf86dd095e) (w 0x10c24484ff02ba 0x24406c83c90ae6 0x8ec157400f8022 0x15fc14d85788023)))) (q (q (q (w 0x4c007803f007a 0x2c00385750ada 0x8ec046400f84be 0x15a42bc857f02d6) (w 0x1c2b6800f1092 0x974003c0230016 0x169c05d85b68017 0x169a005c00b0026)) (q (w 0x154428e86b1084e 0x1eb4089811504ba 0x2e00580070026 0x4c2d3810d0b6d) (w 0x93c08a851c801f 0x8e417e81a9035e 0x1e400985a70aa2 0x1c12e800b000e))) (q (q (w 0x1e009800700da 0x15b2005c25d0041 0x9f200fc007056a 0x7c110806f0e72) (w 0xd7436786b10726 0x364244839b0cbe 0xacc2a64021800e 0x58415b84250472)) (q (w 0x29c00f80238362 0x1a3c32f802101ae 0xa62010c0070736 0x100c11082330676) (w 0x1c36786b10726 0x8c06b402f803e 0x197c053801f005e 0x84003839b0d1e))))) (q (q (q (q (w 0x1c35882c68043 0x10940b04023803e 0x1b3c3f080d7062a 0x84003801f0046) (w 0x71c1b581868043 0x1b3c1c98517011e 0x6c40b082390a9a 0x842bb856f0af6)) (q (w 0x1a3c32f849f003e 0x3c12e80070736 0xe4c36785328043 0x1c10c814f034a) (w 0x8e0d8839b0cbe 0x9426d82c90081 0x77c1d580231096 0x8e411b816b043a))) (q (q (w 0xadc05b8233046a 0x7c05381610e1e 0x841b480130362 0x13a41cd865f0d1e) (w 0x3c12e800708d2 0x35c36784a4803f 0x1c1e4857b089e 0x3e007801f04ba)) (q (w 0x7e283805d00bd 0x3a010c3290321 0x1ac00782c3067a 0x1b3c0ac400f801e) (w 0x17400f85070442 0x148200fc181087e 0x17743a781490d9e 0x10fc068801f0b12)))) (q (q (q (w 0x7e00e80070302 0x30a011c569001d 0x1a2c23781db01ba 0x85c2b9853f0af2) (w 0x1b3c2a6853507c2 0x1c3c36e81ab0a2e 0xd74011857f0476 0x15dc2b785750ada)) (q (w 0x13fc244801d0b7e 0x12bc1e4844101b2 0x7c003815d0d56 0x85c3a88372804b) (w 0x6ac0d6816b0332 0x15fc38780110a6a 0xe6c26280250ad2 0x15d42bb801d0b7e))) (q (q (w 0x4c00f856d0ace 0x252003c00f000e 0x15b4003800f0046 0x2c003c31f003e) (w 0x14740d782fc8017 0x154411c80510042 0x169c007800700f2 0x4f42dd40118026)) (q (w 0x15442d3800b01e2 0x16bc007800700f2 0x6f2005c0130022 0x169c00885af0172) (w 0x3c00380790aa2 0x974009800b0b6a 0x2e10d8007800e 0x1a007c249000d)))))))) (q (q (q (q (q (q (q (w 0x2c0b84011849a 0x7612c80068027 0x1a00fc25b000d 0x8b400340218456) (w 0x9639d80068047 0xff2017c00b0405 0x116c003403d8016 0x10e00580c8807f)) (q (w 0x1a02fc0d3000d 0x3b4003406982e6 0x1e0f1800680d7 0x752036c00b02f9) (w 0x2c022406f8016 0x1ac19987048017 0x131c1f540118022 0x11604e807f0102))) (q (q (w 0x1ae2d980e30b75 0x9040da84c902a1 0x22427d82d080e3 0x91c134407786a6) (w 0x1e602985510b76 0x16da03fc0b30521 0x1e2035c5b500d6 0x18e409c408b8232)) (q (w 0x2360d887e30346 0x1b6039806d01f1 0x23e1ae86b90119 0x246003807b0479) (w 0x23c04ac163033e 0x5840f782330426 0x29c1e4807d00b2 0x6c415b839b0cbe)))) (q (q (q (w 0x16aa047c0d909c2 0xd740bb808f0d72 0x1e7c01e408f8362 0x84c04cc17f007b) (w 0x15dc2b581410c72 0x197c0538395011e 0xadc0b081ef0736 0x23e06c84e10362)) (q (w 0x197c0b186390a85 0x27e10a81b10736 0x132c09781410259 0x1c03d81f7047a) (w 0x7bc1198213013e 0x1f402a805902c2 0xe6c32f80a70792 0x36427081b1056e))) (q (q (w 0x58c041820a813f 0x2f4003833f0b5e 0x16d4005807b008a 0x103403e809f098e) (w 0x29c0ae84e70792 0x7bc119839b0cbe 0x13840d882b702c2 0x242005c08f01b2)) (q (w 0xd141098163002a 0x15ac2bc81410c72 0xadc047800b0aee 0x6c4053823303de) (w 0xe6c270865f02c2 0x1ae4227400b81b2 0xd740c0843f00da 0x183c2db857b0b36))))) (q (q (q (q (w 0x332047c3950016 0x139c32f84c50196 0x64309815d0736 0x181c2db860f011e) (w 0x2e206800b0b36 0x23e2fc80c1025d 0x184407f833f048a 0x123431c808d040a)) (q (w 0x164108821302c2 0x13840d882b70082 0xe6c32f80a701b2 0x10402c8095011b) (w 0x84c15b82330422 0xd740d88161014e 0xe6c32f80d909c2 0x1e60d880788123))) (q (q (w 0x24606c84890122 0xc404ac45f0025 0x69412282430866 0x6c40b082130fc6) (w 0x15dc2b5857f0282 0x197c04885670aea 0x1842048c3950736 0x1a04fc60d0152)) (q (w 0x18e411e816300f6 0x84402c809f0282 0x84c15b807d0466 0xf240d88161014e) (w 0xe6c32f80d909c2 0x134032848080f7 0x56c368819f03b6 0x131c03585b50082)))) (q (q (q (w 0x16042d885b30b76 0x13840ae86ab00f6 0x31c2b7406581b2 0xafc0d2828d00f7) (w 0x6c4368827505aa 0x50434581db02b6 0x15dc2b585790afe 0x1aac270865f00ca)) (q (w 0x2440ae80d90736 0x134313844e80cb 0x524296839500da 0x246303857b0b36) (w 0x6430980cb01f9 0x131410880910167 0x6041cd843f0cbe 0x181c2db860f0fd2))) (q (q (w 0x2e00580650b36 0x1572032c1630d29 0x2d60a087e70d9e 0x42c05a80650fc5) (w 0x197c028835d020a 0x85429a40b78736 0x49c02880b70173 0x1640c18092816f)) (q (w 0x8240d28213039a 0xadc05a82110fc6 0x2940d881050216 0x36427080510052) (w 0x11a421d839b0cbe 0x2e18f800a8127 0x6b401d83630305 0xd1403680450146)))))) (q (q (q (q (q (w 0x13a40c0843f00e6 0x2d608f84690422 0x2ee0cf81990609 0x14ac3f583db0bc1) (w 0x16241888518817b 0xe5c1b181070756 0x6a405e870103b6 0x11b431c805d009e)) (q (w 0xd8c06640bf8282 0x2f41a987010196 0x47c05a805d009e 0x197c1e58141017e) (w 0x11a4274839b098a 0x177c1ea8542817b 0x200c128852907b6 0x12405e85930c06))) (q (q (w 0x12602383c9081a 0x1b205ec5690015 0x197c0c0843f051e 0xd4009406d8736) (w 0x7e44384035834e 0x114051815502da 0x13a4039834508da 0x13140a0836f08d2)) (q (w 0xcc09940a38736 0xe5c1cf80150762 0x55c422403388da 0xb4205fc14106de) (w 0x150a061c04d04aa 0x32603980c7812e 0x13c2ef83db0a51 0x3a400540cb80ba)))) (q (q (q (w 0xd4c05140cd86ba 0xe6c32f828f00da 0xe6c26281108147 0xca067c04d0282) (w 0x20c0f484bb0306 0xa24038833f0412 0x16241a9870103b6 0x33c2f085e70bba)) (q (w 0x28c02c805d00aa 0xe6c26283cb0282 0x324019c4690876 0x1d4002802a80e3) (w 0x6542918197000e 0xb8c0dd808907b2 0x32c2ef85291006 0x1c4026805d009e))) (q (q (w 0x59c06240058066 0x1e1a2846d02aa 0xe6c262825500ed 0xae02685770af2) (w 0xac027c5bf0571 0xa243ad80070057 0x15fc34587010d42 0x159c2ba85770af2)) (q (w 0x11a426284e9000a 0x2f41e580cd0736 0xdb418240058016 0x16c40a4851d0792) (w 0x14741ed84810b02 0x1a43b683dd0292 0x15ac2d885810796 0xfec01783e680d3))))) (q (q (q (q (w 0x13a42d8817b045e 0x50c000847508d2 0x6a403e40018b02 0x16c42c0876d0782) (w 0x5540fc84d2805f 0xec0d2801b0512 0x4017401b83b6 0x3e402280370036)) (q (w 0x16ec2c083cb00e6 0x197c0c0843f0792 0x16cc23484e90736 0x1da000c5b5098e) (w 0x13424086cb05c6 0x1a42da8001005f 0x16cc2b5839b098a 0x2c1ae80bd000a))) (q (q (w 0x1613383448003 0xdfa01dc1090a85 0x144002805d019e 0x16000800b0076) (w 0x14013c103004d 0x1012000c00b0002 0x232002c001077a 0x10fc048400b86ba)) (q (w 0x58c005860f0302 0x161ae80050d2a 0x1f8a005c0950865 0x6c40b082130132) (w 0x15dc2bd814100d3 0x79c00285670aea 0xe541cd865f0002 0xa240da4005808e)))) (q (q (q (w 0x3e00787da80e3 0xe1415981b504fd 0xa241b1816d023e 0x76c1cd84c50e02) (w 0x15400540758282 0x2d415b817f00ea 0x58405382130fc6 0x197c06c84e10362)) (q (w 0x2ca005c1410736 0x504005859b0c0e 0xe6c262865f03ce 0x8cc3ed809e80eb) (w 0x164c30781b102c2 0x1d606c84e100ea 0x734104808107d5 0x1f8c1a280150306))) (q (q (w 0x50438083850362 0x15dc2bd85790d16 0x197c0f380750aea 0x13a421d839b098a) (w 0x111c0ed407588d2 0x1b4405d82d5051a 0x1f6c2dd806b02b6 0x104119804d0902)) (q (w 0x16dc26385b502c2 0x16042d885b30ad6 0x138426a800500ea 0x406c839b0792) (w 0x1060a0848c800b 0x23a035c6c10735 0x9142ef80f70ee6 0x4fc09d8205009a))))))) (q (q (q (q (q (q (w 0x1ac17e8177087e 0x40f38181091a 0x18442bb86030b26 0x81c06082f680eb) (w 0x1cc0db80f9013a 0x10fc230813f033a 0x1de23484e90302 0x15411f824104dd)) (q (w 0x197c21d8077034e 0x116409b839b08d2 0x79c03a87890f0a 0x180c2c983950002) (w 0x1d61ae80650aee 0x1d403bc3b70809 0x10203ac0050002 0x1f61ae806580ca))) (q (q (w 0x20640488430185 0x14041c35d0e5d 0x9040e682fe811b 0x17743c48785047e) (w 0x79c03e808d0b12 0x174234843b0002 0xe5403a806d00aa 0x1f604e826e80db)) (q (w 0xb3a046c35d0d29 0x23e18882e30742 0x73410480a10571 0x134047856f00ae) (w 0x145c046816308da 0x1940d481af0f0a 0x1400081e706ba 0x1d4234843b0282)))) (q (q (q (w 0x15e03685750ace 0x50c060871b0b5d 0xd42d9858106ba 0x60421f839501f2) (w 0x20201ac39b0cbe 0x117c01a8481033a 0x1e243c281ab0a3a 0x79c04581a90292)) (q (w 0x16c42c080050002 0x16cc1cd84c50ad6 0x14000807700ae 0x962358024806b) (w 0xd4c009817f04d1 0x7e423184cd017e 0xf2c03e805903e2 0x4e018811f0282))) (q (q (w 0x4c2bc802b03b5 0x3642448041068a 0x11a421d839b098a 0x1401a80eb0282) (w 0xdbc1c087ce8027 0x1540d681ab04e2 0x79c03e80a300b2 0x10ec1cd84c50796)) (q (w 0xae0d4814108d2 0x1a2c0d681ab10e5 0x4c01585670aea 0x141e5800103ce) (w 0x50401a839b098a 0x114117401381d6 0x694039816d02ce 0x13a41cd865f00d6))))) (q (q (q (q (w 0x1314017402b88d2 0xbe2da856b0736 0x79c00d81ab045d 0xdc2d885810796) (w 0x1cc07c802b008a 0x60421f81e7005e 0x11a4274839b0cbe 0x131c2b585b30b62)) (q (w 0x1401a80130b6a 0xb8c03340058002 0xd14026805d06fe 0x9c08184ed0076) (w 0x12009c00500a2 0x12009c01304ce 0x1200dc013016e 0x24c0024027902e))) (q (q (w 0x1e9c2b7402b8036 0x15fc1a386d102b6 0x49c01585790d16 0xe6c26a80d909c2) (w 0xd1402680290026 0x14028801b004e 0x4007800504ce 0x1605282b88003)) (q (w 0x4056800f867e 0x57c0d0830a8027 0xae42b785770b7e 0x12ac262843b0106) (w 0x4c0c0839b08d2 0xc5439785aa8037 0x2b41ae801b0ad6 0x91401e401b8002)))) (q (q (q (w 0x8441c381b10426 0x15dc2bf857b0282 0xe5400985670aea 0xe6c32f80d90912) (w 0x1e42db40278036 0x6c06c8489004e 0x1a42b4857a8037 0xe541cd865f0422)) (q (w 0x15dc0a085750ace 0x4e023801b0026 0x1c040ed83830369 0x1a84038836e8037) (w 0xe6c262859b0032 0x1c40ed40198282 0x9e2f085890e02 0xa605680c7067d))) (q (q (w 0xae00080130066 0xac00c82110015 0xcfc07c80550052 0x10fc00080ad062a) (w 0x1a005c0130302 0x13a43ad85750ace 0x5040ed828908d2 0xa61cd84c50e02)) (q (w 0xa402682dd009d 0x9d42bf868b0796 0x15dc0a0857903b6 0xb0416a807a8053) (w 0x1b440ad8345051a 0x9d4014857b0362 0x1a2c2bf814103b6 0x138400585770af2)))))) (q (q (q (q (q (w 0x4c1cd84d501b2 0xa608381da8017 0x14ac17180250091 0x6d41718518804b) (w 0x76c13a828905a2 0xe6c26280250e02 0x50401340258282 0x6e0a0801a804f)) (q (w 0x6c302821100d1 0x9c0128019014e 0x13402a85430282 0xe418a80f9012e) (w 0x115423880ad067e 0x6623484f90792 0x13a400a81570155 0x59c23484f90e02))) (q (q (w 0x560a082110052 0x540d281b1000d 0xa241e484710422 0x76c23484f90e02) (w 0x15d42bc868b0282 0x103400c85770ace 0x11c00980010016 0x6c415b823c8003)) (q (w 0x36427081610426 0x8240f483c908e2 0x29c23d805900fa 0x66a003c3c908e2) (w 0xa34169829504ea 0x4c4070400b873e 0x9c2009c0d909c2 0x7c424c800b0422)))) (q (q (q (w 0x17402c8055009a 0x2e09d819f01e6 0xebc0058085060d 0x1c0ce819f0026) (w 0x11c405381810956 0x17f2003c0f30792 0x1c145800b8576 0x1e00780f30572)) (q (w 0x4e265812d025d 0x2bc2ed80110aa9 0x844009823f02f2 0x17742f181610426) (w 0x115406c84e100ba 0x3cc1e48471014e 0x17ec06080128023 0x584109828b0422))) (q (q (w 0x4400386130c0a 0x41b480a7001e 0x11c406c84e100b2 0xd7c00086590792) (w 0x4610281a4800f 0x1c002c00500e5 0x22003c0470172 0x8c37e40098d46)) (q (w 0xedc32c86ff06ae 0xb9200ac001000e 0x1cc23880110362 0x4600a80b90792) (w 0x2e4008805d0bdd 0x8fc17a86568023 0x138405382b70026 0x84c10884ab08e2))))) (q (q (q (q (w 0x5840c083c901b2 0x6342fe40138362 0x1402680090026 0x1c1b482b90096) (w 0x11c00880b90002 0x2600280b8800f 0x8fc100808505d5 0x844207812f00d2)) (q (w 0x58423883b30426 0x113c1e4800f005a 0x1742c485dd06d2 0x1c02e85e71092) (w 0x2e400083950012 0x4610887848013 0x16242f3866b0059 0xda4002805d089e))) (q (q (w 0x196400480070002 0x56004835f0002 0xda42bd87af0059 0x2400cc5670002) (w 0x196400a80070afe 0x26004835f0002 0x1dcc15c80130015 0xda400780ad01e6)) (q (w 0x40048005009a 0x137c14086448017 0x62a00ac00300b6 0x8c42fe814b05e6) (w 0x3cc009850b002a 0x2c1af800f0572 0x241b48005009a 0x44311400b8002)))) (q (q (q (w 0x163c300804303f6 0xae435a830b05e6 0x30c3b9827507be 0x12ac27480ad01e6) (w 0x2c0c08469001e 0x15402680070012 0x2a002c00500b2 0x4002835f0cb2)) (q (w 0x123c02f8060800b 0x2400280070792 0x2c2004c0050af6 0x90c20780690402) (w 0x11c4247802d070e 0x15c400485730792 0x15d42b383690af6 0x1400080070afe))) (q (q (w 0x260008849072a 0x1c002857f0032 0x4004835f0cb2 0x6c4123843c8003) (w 0x60008046800b 0x6c405480870d11 0x1e06c84e102c2 0x7c18f801d0001)) (q (w 0x14d410a856a8003 0x2e03783c88013 0x2432883f50269 0x3e00f801d063e) (w 0xae404d80210309 0x46000801d07ea 0xb2009c35901fd 0x152c2a28547075a))))))))) (q (q (q (w 0x147200ac2150a6e 0x1422882d50d4e 0x160c2a883ad048e 0x16dc02985b50b76) (w 0x241b4801d002a 0xc0098329007e 0x3c00e83f50022 0xe000800d0002)) (q (w 0x542db80070b75 0x1154053800900c6 0xfd400183c908e2 0xe1b48011003a) (w 0x13413a830901f5 0xb7c00b808906fa 0x2400e82b90716 0x3c00e800307ea))) (q (q (w 0x1600784150007 0x854000800b0a85 0x600e83f50172 0x15ac2d7807f067d) (w 0xc00283f50002 0xf831f003a 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H4 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h23 h28 h32 h55 h59 h61 h95 h96 h97 h108 h112 h114 h124
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u107 := (R u124 (R u112 (R u108 Z2255 108) 112) 124)
  have u106 := (R u124 (R u112 (R u108 Z2261 108) 112) 124)
  have u100 := (R u124 (R u112 (R u108 Z2266 108) 112) 124)
  have u76 := (R u124 (R u112 (R u108 Z2268 108) 112) 124)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u102 := (R (R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u100 100) u106 106) u114 114)
  have u38 := (R u102 Z1905 102)
  have good : Claims4 f s2536705 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u28 Z1343 28),(R u124 Z2992 124),Z4132⟩,⟨(R u1 Z421 1),Z1791,Z3594,(R u1 Z421 1)⟩,⟨(R Z772 u111 111),(R u34 Z2134 34),Z3874,(R Z772 u111 111)⟩,⟨(R u18 Z1083 18),Z2647,Z3983,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z126 65),Z1455,(R u63 Z3235 63),(R u65 Z126 65)⟩,⟨Z528,(R u102 Z1888 102),Z3686,Z528⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2326 u111 111) u125 125),Z3906,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),Z2736,Z4012,(R (R (R u23 Z1151 23) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z237 65),Z1510,Z3339,(R u65 Z237 65)⟩,⟨Z633,Z1971,Z3786,Z633⟩,⟨(R u23 Z935 23),(R u63 Z2398 63),(R Z3930 u76 76),(R u23 Z935 23)⟩,⟨Z1235,(R u102 Z2789 102),Z4055,Z1235⟩⟩,⟨⟨Z330,(R u32 (R u28 Z1617 28) 32),Z3517,Z330⟩,⟨Z670,(R u112 Z2046 112),Z3826,Z670⟩,⟨(R Z1021 u92 92),(R u34 (R u18 Z2551 18) 34),Z3957,(R Z1021 u92 92)⟩,⟨Z1282,Z2922,Z4109,Z1282⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1367 u31 31) u59 59),(R u124 (R u108 Z3111 108) 124),Z4147⟩,⟨(R u65 Z446 65),(R u34 Z1802 34),Z3614,(R u65 Z446 65)⟩,⟨(R u32 Z783 32),(R (R Z2195 u44 44) u59 59),Z3882,(R u32 Z783 32)⟩,⟨(R u82 Z1103 82),(R Z2673 u60 60),Z3993,(R u82 Z1103 82)⟩⟩,⟨⟨Z173,(R (R Z1473 u31 31) u61 61),(R u63 (R u32 Z3273 32) 63),Z173⟩,⟨(R (R Z560 u76 76) u107 107),(R u102 (R u98 Z1932 98) 102),Z3721,(R (R Z560 u76 76) u107 107)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u112 (R u102 Z2357 102) 112),Z3912,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1182,(R (R Z2752 u119 119) u125 125),Z4036,Z1182⟩⟩,⟨⟨Z261,Z1533,Z3451,Z261⟩,⟨Z643,(R Z1984 u55 55),Z3793,Z643⟩,⟨Z963,(R u112 (R u108 Z2472 108) 112),(R Z3937 u76 76),Z963⟩,⟨Z1247,(R u102 Z2799 102),Z4061,Z1247⟩⟩,⟨⟨(R Z347 u87 87),(R u32 (R Z1630 u31 31) 32),Z3538,(R Z347 u87 87)⟩,⟨Z700,(R u102 Z2053 102),Z3837,Z700⟩,⟨(R u23 Z1037 23),Z2594,Z3962,(R u23 Z1037 23)⟩,⟨(R u28 (R u18 Z1290 18) 28),(R (R Z2935 u59 59) u61 61),(R Z4114 u107 107),(R u28 (R u18 Z1290 18) 28)⟩⟩⟩,⟨⟨⟨Z88,(R u32 (R u28 Z1395 28) 32),(R Z3199 u61 61),Z4157⟩,⟨(R (R (R Z509 u66 66) u76 76) u106 106),Z1868,Z3620,(R (R (R Z509 u66 66) u76 76) u106 106)⟩,⟨(R u32 Z794 32),(R Z2299 u61 61),Z3886,(R u32 Z794 32)⟩,⟨(R u82 Z1114 82),(R u124 Z2691 124),Z4003,(R u82 Z1114 82)⟩⟩,⟨⟨(R u1 Z206 1),(R Z1498 u125 125),Z3321,(R u1 Z206 1)⟩,⟨Z621,(R u102 (R u98 Z1942 98) 102),Z3737,Z621⟩,⟨(R u82 Z906 82),(R u102 Z2364 102),Z3917,(R u82 Z906 82)⟩,⟨(R u32 (R u23 Z1191 23) 32),Z2762,Z4042,(R u32 (R u23 Z1191 23) 32)⟩⟩,⟨⟨Z309,Z1546,Z3464,Z309⟩,⟨Z653,(R (R Z2009 u111 111) u119 119),Z3803,Z653⟩,⟨(R u18 Z974 18),Z2488,Z3944,(R u18 Z974 18)⟩,⟨Z1256,(R Z2883 u55 55),Z4083,Z1256⟩⟩,⟨⟨Z387,(R u34 (R u1 Z1669 1) 34),Z3543,Z387⟩,⟨Z724,Z2074,Z3847,Z724⟩,⟨Z1048,(R (R Z2619 u55 55) u59 59),(R Z3970 u107 107),Z1048⟩,⟨(R u28 (R u18 Z1303 18) 28),(R (R Z2959 u123 123) u125 125),(R Z4120 u107 107),(R u28 (R u18 Z1303 18) 28)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u32 (R u28 Z1411 28) 32),(R (R Z3225 u125 125) u128 128),Z4162⟩,⟨Z519,(R u102 Z1880 102),Z3665,Z519⟩,⟨(R (R Z824 u76 76) u96 96),Z2320,Z3898,(R (R Z824 u76 76) u96 96)⟩,⟨(R u23 Z1130 23),(R (R Z2721 u55 55) u61 61),Z4008,(R u23 Z1130 23)⟩⟩,⟨⟨(R u65 Z225 65),(R u32 Z1503 32),Z3328,(R u65 Z225 65)⟩,⟨Z628,(R u102 (R u98 Z1949 98) 102),Z3763,Z628⟩,⟨Z917,(R u112 Z2371 112),(R Z3923 u76 76),Z917⟩,⟨(R u32 Z1202 32),(R u102 Z2782 102),Z4047,(R u32 Z1202 32)⟩⟩,⟨⟨(R u23 Z317 23),(R u127 (R u95 Z1592 95) 127),Z3493,(R u23 Z317 23)⟩,⟨Z660,(R u112 (R u102 Z2039 102) 112),Z3810,Z660⟩,⟨(R u82 Z997 82),Z2525,Z3951,(R u82 Z997 82)⟩,⟨Z1268,(R (R Z2909 u119 119) u128 128),(R Z4103 u107 107),Z1268⟩⟩,⟨⟨Z405,Z1763,Z3575,Z405⟩,⟨(R Z748 u31 31),Z2109,Z3861,(R Z748 u31 31)⟩,⟨(R Z1070 u87 87),(R (R Z2641 u119 119) u123 123),Z3976,(R Z1070 u87 87)⟩,⟨(R u82 Z1332 82),Z2965,Z4127,(R u82 Z1332 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u28 Z1344 28),(R u124 Z2995 124),Z4141⟩,⟨(R u1 Z423 1),(R (R (R Z1793 u97 97) u100 100) u107 107),Z3595,(R u1 Z423 1)⟩,⟨Z777,Z2185,Z3875,Z777⟩,⟨(R u18 Z1087 18),Z2653,Z3984,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1469 u31 31) u61 61),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u65 Z127 65)⟩,⟨Z529,Z1892,Z3704,Z529⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2328 u111 111) u125 125),(R Z3907 u107 107),(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R (R u23 Z1153 23) u31 31) u55 55),(R (R Z2747 u119 119) u125 125),Z4015,(R (R (R u23 Z1153 23) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z238 65),(R u32 Z1513 32),Z3341,(R u65 Z238 65)⟩,⟨Z634,(R Z1979 u55 55),Z3787,Z634⟩,⟨(R u23 Z936 23),(R u63 Z2399 63),(R Z3934 u76 76),(R u23 Z936 23)⟩,⟨Z1239,(R u102 Z2793 102),Z4057,Z1239⟩⟩,⟨⟨Z333,(R u32 (R u28 Z1618 28) 32),Z3521,Z333⟩,⟨Z692,Z2047,Z3829,Z692⟩,⟨Z1023,(R u34 (R u18 Z2557 18) 34),Z3958,Z1023⟩,⟨Z1285,Z2932,Z4110,Z1285⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u95 Z1378 95),(R (R u124 (R (R Z3119 u92 92) u123 123) 124) u128 128),Z4151⟩,⟨(R u65 Z450 65),(R u34 Z1811 34),Z3615,(R u65 Z450 65)⟩,⟨(R u32 Z785 32),(R Z2196 u59 59),Z3883,(R u32 Z785 32)⟩,⟨(R u82 Z1107 82),(R u124 Z2678 124),(R Z3995 u107 107),(R u82 Z1107 82)⟩⟩,⟨⟨(R (R (R Z191 u66 66) u76 76) u100 100),(R u95 Z1474 95),Z3317,(R (R (R Z191 u66 66) u76 76) u100 100)⟩,⟨(R u28 Z568 28),(R u102 (R u98 Z1936 98) 102),Z3722,(R u28 Z568 28)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u112 Z2358 112),Z3913,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u32 (R u23 Z1184 23) 32),Z2753,Z4038,(R u32 (R u23 Z1184 23) 32)⟩⟩,⟨⟨(R Z294 u66 66),Z1535,Z3452,(R Z294 u66 66)⟩,⟨Z647,(R (R Z2005 u111 111) u119 119),Z3799,Z647⟩,⟨(R Z964 u87 87),(R u112 (R u108 Z2474 108) 112),(R Z3939 u76 76),(R Z964 u87 87)⟩,⟨Z1248,Z2859,Z4062,Z1248⟩⟩,⟨⟨(R Z350 u87 87),(R u34 (R u1 Z1663 1) 34),Z3539,(R Z350 u87 87)⟩,⟨Z721,(R u112 Z2057 112),Z3839,Z721⟩,⟨(R u23 Z1038 23),Z2604,Z3964,(R u23 Z1038 23)⟩,⟨(R u18 Z1293 18),(R (R Z2938 u59 59) u61 61),(R Z4116 u107 107),(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u32 (R u28 Z1399 28) 32),(R Z3200 u61 61),Z4158⟩,⟨Z512,Z1872,Z3635,Z512⟩,⟨(R u112 Z807 112),(R Z2300 u61 61),(R Z3895 u76 76),(R u112 Z807 112)⟩,⟨(R u82 Z1115 82),(R (R Z2696 u100 100) u114 114),Z4005,(R u82 Z1115 82)⟩⟩,⟨⟨(R u1 Z207 1),Z1500,Z3323,(R u1 Z207 1)⟩,⟨Z622,(R u102 (R u98 Z1943 98) 102),Z3738,Z622⟩,⟨(R u82 Z907 82),Z2365,(R Z3918 u76 76),(R u82 Z907 82)⟩,⟨(R u23 Z1192 23),Z2768,Z4044,(R u23 Z1192 23)⟩⟩,⟨⟨(R u23 Z310 23),(R Z1547 u96 96),Z3465,(R u23 Z310 23)⟩,⟨Z654,(R (R Z2010 u111 111) u119 119),Z3805,Z654⟩,⟨(R u28 (R u18 Z981 18) 28),Z2499,Z3945,(R u28 (R u18 Z981 18) 28)⟩,⟨Z1259,(R Z2884 u55 55),Z4095,Z1259⟩⟩,⟨⟨Z393,(R (R u34 (R Z1729 u2 2) 34) u38 38),Z3553,Z393⟩,⟨Z735,Z2076,Z3848,Z735⟩,⟨Z1058,(R (R Z2620 u55 55) u59 59),Z3971,Z1058⟩,⟨(R u18 Z1306 18),(R (R Z2960 u123 123) u125 125),(R Z4121 u107 107),(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1447,(R (R Z3226 u125 125) u128 128),Z4164⟩,⟨Z522,(R u102 Z1881 102),Z3670,Z522⟩,⟨Z830,(R (R Z2323 u111 111) u125 125),Z3899,Z830⟩,⟨(R u23 Z1132 23),(R (R Z2722 u55 55) u61 61),Z4009,(R u23 Z1132 23)⟩⟩,⟨⟨(R u65 Z231 65),(R u32 Z1504 32),Z3333,(R u65 Z231 65)⟩,⟨Z630,(R u102 Z1955 102),Z3765,Z630⟩,⟨(R u23 Z922 23),(R u102 Z2375 102),(R Z3924 u76 76),(R u23 Z922 23)⟩,⟨Z1224,Z2783,Z4049,Z1224⟩⟩,⟨⟨(R u23 Z319 23),(R u127 (R u95 Z1595 95) 127),Z3495,(R u23 Z319 23)⟩,⟨Z663,(R u102 Z2040 102),Z3813,Z663⟩,⟨(R u82 Z1000 82),(R (R Z2537 u97 97) u114 114),Z3953,(R u82 Z1000 82)⟩,⟨Z1274,(R (R Z2910 u119 119) u128 128),Z4104,Z1274⟩⟩,⟨⟨Z406,Z1764,Z3579,Z406⟩,⟨(R Z749 u31 31),(R (R (R Z2112 u97 97) u106 106) u107 107),Z3866,(R Z749 u31 31)⟩,⟨Z1076,(R (R Z2642 u119 119) u123 123),Z3977,Z1076⟩,⟨(R u82 Z1334 82),Z2972,Z4128,(R u82 Z1334 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u28 Z1349 28),(R u124 Z3004 124),Z4143⟩,⟨(R u1 Z424 1),(R (R (R Z1794 u97 97) u100 100) u107 107),Z3596,(R u1 Z424 1)⟩,⟨(R u32 Z780 32),(R (R Z2191 u44 44) u59 59),Z3880,(R u32 Z780 32)⟩,⟨(R u18 Z1089 18),Z2654,Z3985,(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1470 u31 31) u61 61),(R u63 Z3266 63),(R u65 Z130 65)⟩,⟨Z531,Z1893,Z3718,Z531⟩,⟨(R u82 (R u65 Z859 65) 82),Z2329,Z3908,(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R (R u23 Z1154 23) u31 31) u55 55),(R (R Z2748 u119 119) u125 125),Z4016,(R (R (R u23 Z1154 23) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z239 65),(R u32 Z1515 32),Z3384,(R u65 Z239 65)⟩,⟨Z637,(R Z1982 u55 55),Z3789,Z637⟩,⟨Z941,(R u63 Z2401 63),(R Z3935 u76 76),Z941⟩,⟨Z1242,Z2794,Z4059,Z1242⟩⟩,⟨⟨Z335,(R u32 Z1621 32),Z3524,Z335⟩,⟨Z694,(R u112 (R u102 Z2051 102) 112),Z3830,Z694⟩,⟨(R u23 Z1025 23),(R u34 (R u18 Z2560 18) 34),Z3960,(R u23 Z1025 23)⟩,⟨Z1286,(R (R Z2933 u59 59) u61 61),Z4111,Z1286⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u95 Z1379 95),Z3177,Z4153⟩,⟨(R u65 Z452 65),Z1852,Z3617,(R u65 Z452 65)⟩,⟨(R u32 Z789 32),Z2276,Z3884,(R u32 Z789 32)⟩,⟨(R u82 Z1109 82),Z2680,(R Z3996 u107 107),(R u82 Z1109 82)⟩⟩,⟨⟨(R (R (R Z193 u66 66) u76 76) u100 100),(R u95 Z1475 95),Z3318,(R (R (R Z193 u66 66) u76 76) u100 100)⟩,⟨Z618,(R u102 (R u98 Z1937 98) 102),Z3724,Z618⟩,⟨(R u18 Z890 18),(R u112 Z2359 112),Z3914,(R u18 Z890 18)⟩,⟨(R u32 (R u23 Z1187 23) 32),Z2755,(R Z4039 u107 107),(R u32 (R u23 Z1187 23) 32)⟩⟩,⟨⟨Z300,Z1536,Z3460,Z300⟩,⟨Z648,(R Z2006 u111 111),Z3800,Z648⟩,⟨(R Z965 u87 87),(R u112 (R u108 Z2479 108) 112),Z3940,(R Z965 u87 87)⟩,⟨Z1251,Z2872,Z4064,Z1251⟩⟩,⟨⟨(R Z351 u87 87),(R u34 (R u1 Z1666 1) 34),Z3540,(R Z351 u87 87)⟩,⟨Z722,Z2064,Z3840,Z722⟩,⟨(R u23 Z1039 23),(R (R Z2615 u55 55) u59 59),Z3965,(R u23 Z1039 23)⟩,⟨(R u18 Z1297 18),Z2947,(R Z4118 u107 107),(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u32 (R u28 Z1400 28) 32),(R Z3201 u61 61),Z4159⟩,⟨Z516,(R Z1874 u38 38),Z3641,Z516⟩,⟨(R u112 Z812 112),(R Z2302 u61 61),Z3896,(R u112 Z812 112)⟩,⟨(R u82 Z1120 82),Z2700,Z4006,(R u82 Z1120 82)⟩⟩,⟨⟨(R u1 Z211 1),(R u32 Z1501 32),Z3325,(R u1 Z211 1)⟩,⟨Z624,(R u102 (R u98 Z1944 98) 102),Z3739,Z624⟩,⟨(R u82 Z910 82),(R u112 (R u102 Z2369 102) 112),(R Z3919 u76 76),(R u82 Z910 82)⟩,⟨(R u32 Z1197 32),(R Z2779 u38 38),Z4045,(R u32 Z1197 32)⟩⟩,⟨⟨(R u23 Z314 23),(R Z1549 u96 96),Z3467,(R u23 Z314 23)⟩,⟨Z657,Z2011,Z3806,Z657⟩,⟨(R u18 Z983 18),Z2511,Z3949,(R u18 Z983 18)⟩,⟨Z1260,(R (R Z2906 u119 119) u128 128),Z4097,Z1260⟩⟩,⟨⟨Z402,Z1746,Z3559,Z402⟩,⟨Z739,Z2080,Z3849,Z739⟩,⟨Z1059,Z2623,Z3973,Z1059⟩,⟨(R u82 Z1319 82),(R (R Z2961 u123 123) u125 125),(R Z4123 u107 107),(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1452,(R (R Z3227 u125 125) u128 128),Z4166⟩,⟨Z524,(R u102 Z1886 102),Z3683,Z524⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z2324 u111 111),Z3901,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u23 Z1135 23),(R (R Z2724 u55 55) u61 61),Z4010,(R u23 Z1135 23)⟩⟩,⟨⟨(R u65 Z232 65),Z1506,Z3335,(R u65 Z232 65)⟩,⟨Z631,Z1958,Z3773,Z631⟩,⟨(R u23 Z924 23),(R u63 Z2394 63),(R Z3928 u76 76),(R u23 Z924 23)⟩,⟨Z1227,(R u102 Z2787 102),Z4053,Z1227⟩⟩,⟨⟨(R u23 Z320 23),(R u127 (R u95 Z1598 95) 127),Z3496,(R u23 Z320 23)⟩,⟨Z664,(R u102 Z2041 102),Z3817,Z664⟩,⟨(R u82 Z1009 82),(R (R Z2538 u97 97) u114 114),Z3955,(R u82 Z1009 82)⟩,⟨Z1277,(R Z2911 u128 128),Z4106,Z1277⟩⟩,⟨⟨(R u1 Z417 1),Z1766,Z3589,(R u1 Z417 1)⟩,⟨(R u95 Z753 95),(R (R (R Z2114 u97 97) u106 106) u107 107),Z3868,(R u95 Z753 95)⟩,⟨(R u18 Z1077 18),(R (R Z2645 u119 119) u123 123),Z3978,(R u18 Z1077 18)⟩,⟨(R Z1337 u92 92),(R Z2989 u60 60),Z4129,(R Z1337 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1355,(R (R Z3016 u106 106) u114 114),Z4145⟩,⟨(R u65 Z437 65),(R (R (R Z1796 u97 97) u100 100) u107 107),Z3613,(R u65 Z437 65)⟩,⟨Z782,(R (R Z2193 u44 44) u59 59),Z3881,Z782⟩,⟨(R u18 Z1094 18),(R Z2671 u60 60),Z3986,(R u18 Z1094 18)⟩⟩,⟨⟨Z139,(R (R Z1471 u31 31) u61 61),(R u63 (R u32 Z3268 32) 63),Z139⟩,⟨Z532,Z1894,Z3719,Z532⟩,⟨(R u82 (R u65 Z862 65) 82),Z2339,Z3910,(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),(R (R Z2750 u119 119) u125 125),Z4034,(R (R (R u23 Z1155 23) u31 31) u55 55)⟩⟩,⟨⟨Z249,(R u32 Z1516 32),Z3445,Z249⟩,⟨Z638,(R Z1983 u55 55),Z3791,Z638⟩,⟨Z952,(R u63 Z2402 63),(R Z3936 u76 76),Z952⟩,⟨Z1245,(R u102 Z2795 102),Z4060,Z1245⟩⟩,⟨⟨Z344,(R u32 (R u28 Z1623 28) 32),Z3536,Z344⟩,⟨Z699,(R u112 (R u102 Z2052 102) 112),Z3835,Z699⟩,⟨(R u23 Z1027 23),(R u34 (R u18 Z2561 18) 34),Z3961,(R u23 Z1027 23)⟩,⟨Z1288,(R (R Z2934 u59 59) u61 61),Z4113,Z1288⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R Z1391 u92 92) u123 123),Z3195,Z4154⟩,⟨Z459,Z1866,Z3619,Z459⟩,⟨(R u32 Z791 32),Z2294,Z3885,(R u32 Z791 32)⟩,⟨(R u82 Z1113 82),(R u124 Z2682 124),Z3997,(R u82 Z1113 82)⟩⟩,⟨⟨(R u1 Z205 1),(R u95 Z1484 95),Z3319,(R u1 Z205 1)⟩,⟨Z619,(R u102 (R u98 Z1938 98) 102),Z3735,Z619⟩,⟨(R u18 (R Z900 u2 2) 18),(R u102 Z2363 102),Z3915,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u32 (R u23 Z1190 23) 32),Z2757,Z4040,(R u32 (R u23 Z1190 23) 32)⟩⟩,⟨⟨(R u23 Z308 23),Z1545,Z3463,(R u23 Z308 23)⟩,⟨Z651,(R (R Z2008 u111 111) u119 119),Z3801,Z651⟩,⟨(R u28 (R u18 Z972 18) 28),(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3941,(R u28 (R u18 Z972 18) 28)⟩,⟨Z1254,(R Z2881 u55 55),(R Z4081 u107 107),Z1254⟩⟩,⟨⟨Z363,(R u34 (R u1 Z1668 1) 34),Z3542,Z363⟩,⟨Z723,Z2067,Z3841,Z723⟩,⟨Z1043,(R (R Z2616 u55 55) u59 59),Z3969,Z1043⟩,⟨(R u28 (R u18 Z1299 18) 28),Z2948,(R Z4119 u107 107),(R u28 (R u18 Z1299 18) 28)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u32 (R u28 Z1406 28) 32),(R (R Z3224 u125 125) u128 128),Z4161⟩,⟨Z518,(R Z1875 u38 38),Z3644,Z518⟩,⟨(R u112 Z818 112),Z2307,Z3897,(R u112 Z818 112)⟩,⟨(R u82 Z1121 82),Z2710,Z4007,(R u82 Z1121 82)⟩⟩,⟨⟨(R u1 Z212 1),(R u32 Z1502 32),Z3327,(R u1 Z212 1)⟩,⟨Z626,(R u102 (R u98 Z1948 98) 102),Z3756,Z626⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u112 (R u102 Z2370 102) 112),(R Z3920 u76 76),(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨(R u32 Z1200 32),Z2781,Z4046,(R u32 Z1200 32)⟩⟩,⟨⟨(R u23 Z316 23),(R Z1550 u96 96),Z3488,(R u23 Z316 23)⟩,⟨Z659,Z2021,Z3809,Z659⟩,⟨(R u28 (R u18 Z985 18) 28),Z2513,(R Z3950 u107 107),(R u28 (R u18 Z985 18) 28)⟩,⟨Z1265,(R (R Z2907 u119 119) u128 128),Z4101,Z1265⟩⟩,⟨⟨Z403,Z1751,Z3560,Z403⟩,⟨(R Z747 u31 31),Z2086,Z3854,(R Z747 u31 31)⟩,⟨Z1069,Z2624,Z3975,Z1069⟩,⟨(R u82 Z1323 82),(R (R Z2964 u123 123) u125 125),Z4125,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1453,(R Z3229 u128 128),(R u65 Z125 65)⟩,⟨Z525,(R u102 Z1887 102),Z3684,Z525⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2325 u111 111) u125 125),Z3902,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u23 Z1141 23),(R (R Z2726 u55 55) u61 61),Z4011,(R u23 Z1141 23)⟩⟩,⟨⟨(R u65 Z233 65),Z1508,Z3337,(R u65 Z233 65)⟩,⟨Z632,Z1959,Z3774,Z632⟩,⟨(R u23 Z934 23),(R u63 Z2396 63),(R (R Z3929 u76 76) u107 107),(R u23 Z934 23)⟩,⟨(R (R Z1229 u87 87) u96 96),Z2788,(R Z4054 u107 107),(R (R Z1229 u87 87) u96 96)⟩⟩,⟨⟨Z322,(R (R u95 (R Z1600 u87 87) 95) u96 96),Z3498,Z322⟩,⟨Z665,(R u112 Z2045 112),Z3823,Z665⟩,⟨(R u82 Z1012 82),(R (R Z2539 u97 97) u114 114),Z3956,(R u82 Z1012 82)⟩,⟨Z1280,Z2912,Z4108,Z1280⟩⟩,⟨⟨(R u1 Z420 1),Z1768,Z3591,(R u1 Z420 1)⟩,⟨(R u95 Z758 95),(R u34 Z2125 34),Z3873,(R u95 Z758 95)⟩,⟨(R u18 Z1081 18),(R (R Z2646 u119 119) u123 123),Z3980,(R u18 Z1081 18)⟩,⟨Z1341,(R Z2991 u60 60),Z4130,Z1341⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
