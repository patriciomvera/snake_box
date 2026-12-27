import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s2574920 : Store4 := (node (node (node (node (node (lf 548871) (lf 97318524493969) (lf 8389369941) (lf 133051376877596)) (node (lf 6420178585566483398790) (lf 833265998702641304) (lf 15839543498) (lf 13087752250)) (node (lf 837756402512576650) (lf 696397) (lf 1892567) (lf 837756402512576650)) (node (lf 11879653543) (lf 14027448525) (lf 3309861) (lf 11879653543))) (node (node (lf 13355786375) (lf 133603213631667) (lf 6376054815) (lf 138549069316126)) (node (lf 14161436819) (lf 102816351084699) (lf 7584211047) (lf 15435874371)) (node (lf 10671546511) (lf 113812943986823) (lf 1121530463204868280) (lf 10671546511)) (node (lf 102816082649227) (lf 8855378520966094717072) (lf 3342709) (lf 102816082649227))) (node (node (lf 11476787339) (lf 16443187381) (lf 1941733) (lf 16107462768)) (node (lf 47832446984211) (lf 103916399599773) (lf 67627817787443) (lf 136353267253326)) (node (lf 811043) (lf 1663051) (lf 139104597410012) (lf 811043)) (node (lf 1433647) (lf 14832803989) (lf 126453501706256) (lf 1433647))) (node (node (lf 43433863536647) (lf 828762948696850582) (lf 66528037642343) (lf 133052584837166)) (node (lf 14563877015) (lf 4094107697) (lf 139104664576181) (lf 16644874360)) (node (lf 1368103) (lf 43435743043599) (lf 576527829895462974) (lf 1368103)) (node (lf 792729753094504590) (lf 16711885015) (lf 126454038577176) (lf 792729753094504590)))) (node (node (node (lf 1204359) (lf 797232803100295312) (lf 16980353237) (lf 95668115193886)) (node (lf 14027202705) (lf 1116994424494424216) (lf 15168258218) (lf 15369453626)) (node (lf 12684861595) (lf 1679561) (lf 2039929) (lf 12684861595)) (node (lf 12416589993) (lf 132505178595529) (lf 3326251) (lf 12416589993))) (node (node (lf 11208417415) (lf 8929061901273753084066) (lf 1777873) (lf 12215148598)) (node (lf 117108257235091) (lf 103366643761306) (lf 7449927727) (lf 16241279043)) (node (lf 1302685) (lf 8486466157489772093634) (lf 1007731) (lf 1302685)) (node (lf 6862972516324592599178) (lf 102158438002440724053245970) (lf 83572547584016) (lf 6862972516324592599178))) (node (node (lf 13624500363) (lf 31339772796951) (lf 495453140528185382) (lf 16644333688)) (node (lf 87421443301511) (lf 139100905906333) (lf 549502933931802674) (lf 126458199326806)) (node (lf 1859747) (lf 13893214411) (lf 1139544861982818492) (lf 1859747)) (node (lf 61026049777679) (lf 423386749323591750) (lf 138548129792016) (lf 61026049777679))) (node (node (lf 96216999387271) (lf 8120639543) (lf 136905372803273) (lf 12214362166)) (node (lf 2080612379) (lf 70372905418800) (lf 139104664330421) (lf 136354877866086)) (node (lf 100617059377319) (lf 4058707078016750108686) (lf 8658034801) (lf 100617059377319)) (node (lf 1450033) (lf 136903762026649) (lf 138548666662936) (lf 1450033)))) (node (node (node (lf 1335435) (lf 63225878470707) (lf 16980353181) (lf 13087522846)) (node (lf 3422740499) (lf 67624059232283) (lf 16175177933) (lf 136351925076026)) (node (lf 17044242358287) (lf 1876173) (lf 576527280542384184) (lf 17044242358287)) (node (lf 15637881001) (lf 132505178595473) (lf 3350935) (lf 15637881001))) (node (node (lf 900812294115631238) (lf 3825639475) (lf 13060808269526108487714) (lf 1597475)) (node (lf 1237015) (lf 4094124085) (lf 132507057856689) (lf 16912449603)) (node (lf 1286297) (lf 14027399367) (lf 4722929499901061333084) (lf 1286297)) (node (lf 11879686315) (lf 1089988771729391762) (lf 95667175669776) (lf 11879686315))) (node (node (lf 1171471) (lf 279253416822489110) (lf 15638257863) (lf 11677491246)) (node (lf 118208171532435) (lf 516151) (lf 134706483716275) (lf 138552827412566)) (node (lf 1482915) (lf 14832738507) (lf 1056863) (lf 1482915)) (node (lf 4058562945784431820814) (lf 14564384967) (lf 95667712540696) (lf 4058562945784431820814))) (node (node (lf 113811198713999) (lf 3825541145) (lf 9150666052579048063144) (lf 12214640694)) (node (lf 102814874558611) (lf 581699) (lf 9298262528114529304756) (lf 138554572243056)) (node (lf 127005875364007) (lf 113813078204559) (lf 3187075) (lf 127005875364007)) (node (lf 7583703087) (lf 136903761928345) (lf 100066027552796) (lf 7583703087)))) (node (node (node (lf 873787397950750854) (lf 100617462112403) (lf 778327) (lf 126454441230366)) (node (lf 10403111059) (lf 4501284809600976371738) (lf 139104396091597) (lf 14362001475)) (node (lf 423372451913842702) (lf 56630151028807) (lf 16712114393) (lf 423372451913842702)) (node (lf 10994466657705893576714) (lf 16174948553) (lf 3318163) (lf 10994466657705893576714))) (node (node (lf 2885902347) (lf 12416622771) (lf 893029) (lf 14362632278)) (node (lf 47830836387863) (lf 68723570860061) (lf 132506990543024) (lf 15369617486)) (node (lf 1335331) (lf 15638077641) (lf 139104664527069) (lf 1335331)) (node (lf 11879686285) (lf 16443416787) (lf 13087408144) (lf 11879686285))) (node (node (lf 43433863553039) (lf 100617327796375) (lf 127008828350631) (lf 11677769774)) (node (lf 7896026202252887867526) (lf 4228341791) (lf 68727597867123) (lf 16108003440)) (node (lf 1482925) (lf 15906611405) (lf 1007679) (lf 1482925)) (node (lf 97318524477583) (lf 66526426882121) (lf 13087473688) (lf 97318524477583))) (node (node (lf 96217938911367) (lf 101717107875993) (lf 15906660555) (lf 133053121708086)) (node (lf 711654513434574986) (lf 1630403) (lf 2039991) (lf 711654513434574986)) (node (lf 8486322021408760414342) (lf 114363102445710) (lf 3178789) (lf 8486322021408760414342)) (node (lf 3288670225) (lf 549490837760393242) (lf 117658213859356) (lf 3288670225))))) (node (node (node (node (lf 548883) (lf 132503030849705) (lf 6241820701) (lf 136349911810076)) (node (lf 7600770206283894702214) (lf 1116994424628740264) (lf 15839543466) (lf 113262180548666)) (node (lf 1286173) (lf 11953940565911115726914) (lf 1892535) (lf 1286173)) (node (lf 12416524455) (lf 132505178595533) (lf 3326245) (lf 12416524455))) (node (node (lf 10134610055) (lf 133602945163411) (lf 6375989279) (lf 11677319203)) (node (lf 7748434236364146507923) (lf 846779546229620890) (lf 7584211023) (lf 15436636262)) (node (lf 87421510402190) (lf 127008023109831) (lf 8389615731) (lf 87421510402190)) (node (lf 12550791339) (lf 1728595) (lf 3252619) (lf 12550791339))) (node (node (lf 13624270987) (lf 12685058197) (lf 2007269) (lf 16241279011)) (node (lf 30238650327047) (lf 139100906021037) (lf 64329148424243) (lf 138552290541646)) (node (lf 1368227) (lf 5302231115) (lf 139104597409980) (lf 1368227)) (node (lf 26941189349391) (lf 9003002018649834406036) (lf 131951059927056) (lf 26941189349391))) (node (node (lf 43433863667727) (lf 1515577) (lf 136905372803303) (lf 136351119769646)) (node (lf 7969822186296669536392) (lf 34088887451696) (lf 134706483601589) (lf 16913309820)) (node (lf 30239724216359) (lf 4058707078566841499718) (lf 8658067577) (lf 30239724216359)) (node (lf 96768768688270) (lf 14564384921) (lf 131951596797976) (lf 96768768688270)))) (node (node (node (lf 1335431) (lf 1080961228892078224) (lf 14832803997) (lf 100066161770526)) (node (lf 7674638247921714299016) (lf 1531963) (lf 1941613) (lf 126456320278586)) (node (lf 14832345243) (lf 1745097) (lf 66528306077785) (lf 14832345243)) (node (lf 11879653513) (lf 114912858284177) (lf 3195187) (lf 11879653513))) (node (node (lf 13355901063) (lf 8929043885775664726162) (lf 14765719760) (lf 12482723875)) (node (lf 117110136316053) (lf 846779546229620890) (lf 7449731119) (lf 16241942642)) (node (lf 1302681) (lf 8486430125394151096454) (lf 8255332411) (lf 1302681)) (node (lf 3288703019) (lf 118211795902611) (lf 85771570872336) (lf 3288703019))) (node (node (lf 42333143965709) (lf 279253966913945638) (lf 495452590436827174) (lf 16912769148)) (node (lf 100615985504407) (lf 851282596235411612) (lf 549502383035138098) (lf 131955757547606)) (node (lf 10773348927599370633250) (lf 13893197963) (lf 1139544861982818492) (lf 10773348927599370633250)) (node (lf 2287612463763440320526) (lf 423386749323591702) (lf 85772107743256) (lf 2287612463763440320526))) (node (node (lf 113809185431687) (lf 66524279136281) (lf 136905372803241) (lf 13087719478)) (node (lf 3959660571) (lf 70372905386032) (lf 9298276040563618513108) (lf 138553901154406)) (node (lf 96218610196615) (lf 114912858300615) (lf 1056889) (lf 96218610196615)) (node (lf 3288719405) (lf 16711885001) (lf 86871887822876) (lf 3288719405)))) (node (node (node (lf 1597579) (lf 92484965266054652776169490) (lf 139103053717661) (lf 113260301500446)) (node (lf 3422773267) (lf 4501284810151336230954) (lf 16175177901) (lf 138550948364346)) (node (lf 52228882915351) (lf 1876181) (lf 576527280542253112) (lf 52228882915351)) (node (lf 15637749897) (lf 16174948557) (lf 3178821) (lf 15637749897))) (node (node (lf 2885787659) (lf 7852171315) (lf 16309346531) (lf 1597603)) (node (lf 17044108140563) (lf 4094124077) (lf 132507057660081) (lf 16913031292)) (node (lf 1286289) (lf 14564270279) (lf 4722929499901061333052) (lf 1286289)) (node (lf 12684992683) (lf 1744981) (lf 100065222246416) (lf 12684992683))) (node (node (lf 17043571204107) (lf 101717107957911) (lf 128108608413863) (lf 13087653934)) (node (lf 100615985488007) (lf 516143) (lf 16309313715) (lf 15435874405)) (node (lf 1417385) (lf 15906480331) (lf 1056831) (lf 1417385)) (node (lf 4058562945234340462606) (lf 14564384919) (lf 100065759117336) (lf 4058562945234340462606))) (node (node (lf 96217938911371) (lf 8120639529) (lf 8855486620552901755048) (lf 15369420854)) (node (lf 102814874558603) (lf 614467) (lf 2040051) (lf 136355683172466)) (node (lf 127005338427527) (lf 114363102478534) (lf 3285391) (lf 127005338427527)) (node (lf 62125695688721) (lf 9150562459341049888920) (lf 102265050841116) (lf 62125695688721)))) (node (node (node (lf 1006706695) (lf 133603213615283) (lf 778319) (lf 131951999451166)) (node (lf 12013723795) (lf 103916399648939) (lf 139104396091565) (lf 14362894422)) (node (lf 3468267126078467915790) (lf 56630687948871) (lf 16712016089) (lf 3468267126078467915790)) (node (lf 102816082665643) (lf 14027399313) (lf 3162467) (lf 102816082665643))) (node (node (lf 5033517067) (lf 12685058227) (lf 958565) (lf 15435874339)) (node (lf 47832447000599) (lf 8389107741) (lf 132506722107568) (lf 126457662455886)) (node (lf 319523) (lf 15638143177) (lf 139104664527037) (lf 319523)) (node (lf 15906250925) (lf 14832836821) (lf 113259361976336) (lf 15906250925))) (node (node (lf 25840603750411) (lf 12282388647) (lf 15503777959) (lf 15369355310)) (node (lf 1253401) (lf 4228309039) (lf 112434528969722038816768052) (lf 16241279077)) (node (lf 1876141) (lf 15906480269) (lf 909407) (lf 1876141)) (node (lf 96218744414351) (lf 66526426882073) (lf 113259898847256) (lf 96218744414351))) (node (node (lf 113810124955783) (lf 136901614297257) (lf 15906660523) (lf 136351656640566)) (node (lf 837756402579759250) (lf 1663171) (lf 1990887) (lf 837756402579759250)) (node (lf 8486322024707295297670) (lf 113813011087502) (lf 3195173) (lf 8486322024707295297670)) (node (lf 7583703081) (lf 549490837760327706) (lf 15369207836) (lf 7583703081))))) (node (node (node (node (lf 9518817198302440800262) (lf 132503030849681) (lf 8389369933) (lf 138548935098396)) (node (lf 7600842263877932630150) (lf 1116994424628740248) (lf 129757540335786) (lf 117660227125306)) (node (lf 414364153013288980) (lf 1646787) (lf 1761463) (lf 414364153013288980)) (node (lf 11342766217) (lf 114912858316945) (lf 3211559) (lf 11342766217))) (node (node (lf 11208351879) (lf 133603213598867) (lf 1810649) (lf 11678277678)) (node (lf 1220629) (lf 103366643826858) (lf 7584210991) (lf 16107044931)) (node (lf 10671595673) (lf 118211393151111) (lf 1024123) (lf 10671595673)) (node (lf 11745452171) (lf 7718232147) (lf 3187075) (lf 11745452171))) (node (node (lf 11476885643) (lf 16443220149) (lf 1892455) (lf 16241680498)) (node (lf 47830836371463) (lf 139100906021021) (lf 549502933931933778) (lf 14362124374)) (node (lf 1400995) (lf 5302214667) (lf 139104597278908) (lf 1400995)) (node (lf 61026184060967) (lf 1761367) (lf 133050571571216) (lf 61026184060967))) (node (node (lf 96216999387275) (lf 3825655849) (lf 132506789404873) (lf 138550143057966)) (node (lf 1269787) (lf 576494841190875184) (lf 139104933028053) (lf 131956831289446)) (node (lf 56628540203047) (lf 4058707078566841499662) (lf 8658067569) (lf 56628540203047)) (node (lf 96768768655502) (lf 16711885013) (lf 133051108442136) (lf 96768768655502)))) (node (node (node (lf 1597575) (lf 1466419) (lf 16980353229) (lf 102265185058846)) (node (lf 1204243) (lf 33539064487979) (lf 13429734148748914294828) (lf 131953878499386)) (node (lf 14832607389) (lf 1876169) (lf 66528306077753) (lf 14832607389)) (node (lf 15637815465) (lf 16174948559) (lf 3277107) (lf 15637815465))) (node (node (lf 13356032135) (lf 8929061900174174208146) (lf 1859683) (lf 12483584058)) (node (lf 810733705035423890) (lf 102816283967642) (lf 1974385) (lf 16643981379)) (node (lf 1302673) (lf 8486466154191170060422) (lf 1007675) (lf 1302673)) (node (lf 4094009387) (lf 1089988771796639938) (lf 86871082516496) (lf 4094009387))) (node (node (lf 774704907479523466) (lf 279253966913945622) (lf 15638257891) (lf 100067235512366)) (node (lf 100615582834823) (lf 1135011022027194524) (lf 16443662563) (lf 133055269191766)) (node (lf 1384611) (lf 927853687049044106) (lf 1056891) (lf 1384611)) (node (lf 4058562945784431853606) (lf 423386749323493398) (lf 86871619387416) (lf 4058562945784431853606))) (node (node (lf 96217938927759) (lf 3825639449) (lf 132506789159081) (lf 113261912113206)) (node (lf 3959676955) (lf 70372771168304) (lf 9298276040563618513076) (lf 133057014022256)) (node (lf 127005338443943) (lf 114912858300559) (lf 1056881) (lf 127005338443943)) (node (lf 3288719401) (lf 14564270233) (lf 10940022812) (lf 3288719401)))) (node (node (node (lf 1335443) (lf 92487031319405306755432466) (lf 139103053652125) (lf 117658348077086)) (node (lf 10403094675) (lf 4501284810151336230938) (lf 16980484301) (lf 13825065027)) (node (lf 423372451913875478) (lf 1026937276964864194) (lf 576527279736946744) (lf 423372451913875478)) (node (lf 8560118009301034123400) (lf 14027432081) (lf 3342667) (lf 8560118009301034123400))) (node (node (lf 1812062219) (lf 4094107701) (lf 8929260084949279064226) (lf 13825761358)) (node (lf 17044108140551) (lf 4094124061) (lf 132506990739664) (lf 117661569302606)) (node (lf 1253521) (lf 15638012103) (lf 4722929499901061201980) (lf 1253521)) (node (lf 15906218155) (lf 14564368595) (lf 102264245534736) (lf 15906218155))) (node (node (lf 25840603766799) (lf 12416639155) (lf 15504007367) (lf 113261375242286)) (node (lf 118208171532423) (lf 516127) (lf 1099011914909499570) (lf 15436914790)) (node (lf 1482921) (lf 14832771277) (lf 1007727) (lf 1482921)) (node (lf 97318524510375) (lf 972895731106496662) (lf 102264782405656) (lf 97318524510375))) (node (node (lf 113810124955787) (lf 8120639513) (lf 9150634525732254580904) (lf 126456051843126)) (node (lf 102815008776339) (lf 680003) (lf 2040039) (lf 138554706460786)) (node (lf 6715398561535624495238) (lf 936862535504150670) (lf 3293443) (lf 6715398561535624495238)) (node (lf 3288702993) (lf 8255070235) (lf 13087506460) (lf 3288702993)))) (node (node (node (lf 2617434119) (lf 133602810945683) (lf 778271) (lf 133051511095326)) (node (lf 12013756563) (lf 103916399648923) (lf 132507057627309) (lf 827459)) (node (lf 10671579287) (lf 118211393167559) (lf 16712016057) (lf 10671579287)) (node (lf 11745468587) (lf 132505178546321) (lf 3309923) (lf 11745468587))) (node (node (lf 13624254603) (lf 16443154611) (lf 1876195) (lf 15436374118)) (node (lf 30238650327059) (lf 103916399665309) (lf 1085497268139327664) (lf 131955220676686)) (node (lf 352291) (lf 15638012041) (lf 139104664395965) (lf 352291)) (node (lf 15906349229) (lf 16443449557) (lf 117657408552976) (lf 15906349229))) (node (node (lf 43433863536651) (lf 12282388631) (lf 1044962122311188646) (lf 126455514972206)) (node (lf 396347555212083220) (lf 4228309023) (lf 139104933028083) (lf 16242221170)) (node (lf 1876149) (lf 8707854109071898132620) (lf 909375) (lf 1876149)) (node (lf 792729753094504590) (lf 14564384981) (lf 117657945423896) (lf 792729753094504590))) (node (node (lf 113811198697607) (lf 136901614280857) (lf 15906463915) (lf 138550679928886)) (node (lf 837756402579759242) (lf 1728707) (lf 1990871) (lf 837756402579759242)) (node (lf 3825541159) (lf 1712209) (lf 3227941) (lf 3825541159)) (node (lf 7583703057) (lf 549490837089239066) (lf 126454307012636) (lf 7583703057))))) (node (node (node (node (lf 1138823) (lf 132503030800529) (lf 8389369885) (lf 10940039198)) (node (lf 11879456911) (lf 1116994424628641944) (lf 15839346858) (lf 12483076154)) (node (lf 414364153013288972) (lf 1679555) (lf 1117025763931635894) (lf 414364153013288972)) (node (lf 15637749927) (lf 14027448521) (lf 3244331) (lf 15637749927))) (node (node (lf 13355835527) (lf 6863008549520194945170) (lf 1810641) (lf 12214255651)) (node (lf 99516071190675) (lf 103366643826842) (lf 7449927759) (lf 16107724912)) (node (lf 10671595665) (lf 127007486173319) (lf 8389615675) (lf 10671595665)) (node (lf 12550758539) (lf 5839151123) (lf 3219847) (lf 12550758539))) (node (node (lf 13624369291) (lf 1499191) (lf 495453140528414790) (lf 16643981347)) (node (lf 47832447049751) (lf 139100905971869) (lf 549502933931933746) (lf 15369683030)) (node (lf 1466531) (lf 12175202411205714526218) (lf 139104060407996) (lf 1466531)) (node (lf 61026184060943) (lf 48934106488855) (lf 136349106503696) (lf 61026184060943))) (node (node (lf 113809185431691) (lf 3825655833) (lf 132506789404841) (lf 102266795671606)) (node (lf 32437673631771) (lf 70372905418808) (lf 139104933028021) (lf 133056342933606)) (node (lf 88858040197222780681601030) (lf 4058707078566841466894) (lf 1056893) (lf 88858040197222780681601030)) (node (lf 96218677297294) (lf 14564368537) (lf 136349643374616) (lf 96218677297294)))) (node (node (node (lf 1204363) (lf 32439284424723) (lf 14832738461) (lf 10603749406)) (node (lf 1812127763) (lf 33539064487963) (lf 16980517101) (lf 133053390143546)) (node (lf 1302559) (lf 1745101) (lf 576527280542384216) (lf 1302559)) (node (lf 12416524425) (lf 14027448465) (lf 3309875) (lf 12416524425))) (node (node (lf 900803498022609030) (lf 1482805) (lf 13060754226330580041762) (lf 548899)) (node (lf 954862087519273109) (lf 1548349) (lf 132507057856721) (lf 16644595832)) (node (lf 10537345169) (lf 1646665) (lf 2072701) (lf 10537345169)) (node (lf 3020251149) (lf 1089987672217763986) (lf 10939924496) (lf 3020251149))) (node (node (lf 918828892453707914) (lf 279253966913847318) (lf 128108608643239) (lf 102266258800686)) (node (lf 100615985488019) (lf 516155) (lf 16443662515) (lf 136353804124246)) (node (lf 1417379) (lf 14027432139) (lf 1056879) (lf 1417379)) (node (lf 4058562945784431853582) (lf 423386199232135190) (lf 10939990040) (lf 4058562945784431853582))) (node (node (lf 113810124972175) (lf 8120639541) (lf 136904835670185) (lf 117659958689846)) (node (lf 102815008792731) (lf 1597507) (lf 9150688575524852891828) (lf 136355548954736)) (node (lf 100617059360903) (lf 114912858267791) (lf 3162371) (lf 100617059360903)) (node (lf 3288719377) (lf 16711884953) (lf 95667980976156) (lf 3288719377)))) (node (node (node (lf 1597587) (lf 102816619602099) (lf 1135028616360984732) (lf 15369224222)) (node (lf 12013707411) (lf 4501284810151336165402) (lf 16980484269) (lf 13826023502)) (node (lf 423372451913875470) (lf 1630279) (lf 16712114409) (lf 423372451913875470)) (node (lf 1400875) (lf 132505178579089) (lf 3162451) (lf 1400875))) (node (node (lf 2885804043) (lf 4094074901) (lf 827491) (lf 14362001443)) (node (lf 30238650343447) (lf 8389107771) (lf 132506990739632) (lf 13825253454)) (node (lf 86871888822416) (lf 14564335817) (lf 4722929499900524331068) (lf 86871888822416)) (node (lf 12685025453) (lf 14832804051) (lf 9664225296) (lf 12685025453))) (node (node (lf 43432789811215) (lf 12416639143) (lf 15504007335) (lf 117659421818926)) (node (lf 118209782210711) (lf 4228341815) (lf 2007157) (lf 16107044965)) (node (lf 1876137) (lf 15906513101) (lf 1007711) (lf 1876137)) (node (lf 97318524510351) (lf 1777753) (lf 10201096216) (lf 97318524510351))) (node (node (lf 113811198697611) (lf 101717107974297) (lf 9150666052578913616040) (lf 131953610063926)) (node (lf 102815008776331) (lf 811075) (lf 2040023) (lf 138555109113976)) (node (lf 8486285992611741450374) (lf 114363102478478) (lf 3350935) (lf 8486285992611741450374)) (node (lf 7583703085) (lf 549490837760393290) (lf 113260167282716) (lf 7583703085)))) (node (node (node (lf 11208302727) (lf 102816619585683) (lf 6376054863) (lf 136350046027806)) (node (lf 14161240211) (lf 103916399583387) (lf 9298240007367613317292) (lf 1876163)) (node (lf 10671579279) (lf 127007486189767) (lf 136905641238745) (lf 10671579279)) (node (lf 12550774955) (lf 16174948497) (lf 3244397) (lf 12550774955))) (node (node (lf 10403045515) (lf 12685090997) (lf 1908965) (lf 16107044899)) (node (lf 47830836371475) (lf 139100906021045) (lf 1990771) (lf 133054732320846)) (node (lf 417827) (lf 8560262142083443769480) (lf 139104127525053) (lf 417827)) (node (lf 15906218125) (lf 16443482325) (lf 15369109520) (lf 15906218125))) (node (node (lf 25840603750407) (lf 12282290327) (lf 1908841) (lf 131953073193006)) (node (lf 396347555212083208) (lf 4228243487) (lf 139104664576213) (lf 16643981413)) (node (lf 1026919682631073954) (lf 1695823) (lf 778303) (lf 1026919682631073954)) (node (lf 96768768688294) (lf 14564384969) (lf 15369175064) (lf 96768768688294))) (node (node (lf 113811198828687) (lf 136901614182553) (lf 15235375275) (lf 12482797626)) (node (lf 837755303000948874) (lf 1859779) (lf 1990839) (lf 837755303000948874)) (node (lf 7046766631) (lf 62127843434513) (lf 3260709) (lf 7046766631)) (node (lf 132503030849709) (lf 1810525) (lf 131951865233436) (lf 132503030849709))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1be60fe81f10b61 0x1bee25084a30d75 0x1bf617882f7088d 0xdda37fc3370629) (w 0x1972380c37b0662 0x197a381c6e5094a 0x1c0e38184a10952 0xbaa382c055039d)) (q (w 0x594225470783de 0xb5407681148e13 0x1c360fe82ea8e17 0x1932387c4610a1d) (w 0xbaa388c2d305a2 0xb5408c471384ea 0x1c5e25085608e2b 0x1c6616882690495))) (q (q (w 0x1c6e17d82ff0901 0x1c761bc834f0dfd 0xe161c2838b0629 0x7321c5c1a303cd) (w 0x7c4175471f82ca 0x1c8e15a85fe8e43 0x199a392c45f0a1d 0x45a393c2cf05a2)) (q (w 0x1c741bd472981da 0x51c11280188e3b 0x1cb606b81228e57 0x1cbe19a845308e9) (w 0x1452398c2b705c9 0xe0c18a473388c2 0x121a39ac3310656 0x150a39bc1e30086)))) (q (q (q (w 0xb9a39cc1b3036a 0x123c25a473b856e 0x1cfe1c684b48e7b 0xba23a0c48f0901) (w 0x18e400c474385aa 0x1fc33647458d36 0xb3c17447478c9a 0x1d2e16b860c8e93)) (q (w 0x1b423a6c5250d25 0x1acc00c474f8832 0x18b400c47518c96 0xc8c1b9462d8d02) (w 0x103420483148ea7 0x3f400780fa8eab 0x3f61c0831481f7 0x1b1a3abc4190cdd))) (q (q (w 0x110c2a047598832 0xd5c2a0475b8882 0x623aec31509de 0x1b3a314c66b0c52) (w 0x1d86337875f84d2 0x14d23b1c07f03c5 0x15cc2c647658a46 0x57a2b9c57f042a)) (q (w 0x150a2bfc6c70c72 0x57a2c6c4410886 0x160a31cc6e30c96 0x182a2bbc14b0aee) (w 0x1cc32a458385a2 0x68c0ef464b80ea 0x3dc03981228ecf 0x3dc07a80188ed3))))) (q (q (q (q (w 0x1db60d184868ed7 0x1d523b7c07f0245 0x185c310861b0732 0x1dce2b5861e8ee3) (w 0xfe23bac31d06f1 0x15ac3674777874a 0x1dee08c86088ef3 0x1df630484210cad)) (q (w 0xde41b980430101 0x1dfe17c832c8103 0x1e0635184a10d4d 0x1e0e20e84190c29) (w 0x184a3c2c17103cd 0x1b9a3c3c619094e 0xad43024789874a 0x148c2b0478b856e))) (q (q (w 0x1a2c15a85fc8f1b 0x180415a868e8f1f 0x17bc15d86648f23 0xb5416986088f27) (w 0x1e5e20e861e8f2b 0x1e6631286530031 0x1e6e35a84a70d91 0x18d634b86350031)) (q (w 0x12ea3cec1a103c5 0x50c0bb47358e6a 0x12dc19c847482ef 0x39c2fe479f8972) (w 0xa923d0c68b0c32 0xcec25d47a3842e 0x6f424347a5866e 0xd5c24f47a78366)))) (q (q (q (w 0x136428947a98882 0xc9e19383788f57 0xa123d6c2bb05cd 0x1c1a142c28702aa) (w 0xa52143c55f0aa2 0x154417547af8422 0x2407f47b18abe 0x1ed60c482088f67)) (q (w 0xdea3dbc211098d 0x13f437647b9864a 0x13f437347bb8d96 0x13ec36647bd8a02) (w 0x1ef63de86c90f7f 0xa9a3e0c5510e65 0x15ba3e1c239047e 0x142bc87c58b4a))) (q (q (w 0xdb425d47c78296 0x1f2e26c861e8f93 0x1b2426c84f50d9d 0x112a3e6c7bd0da2) (w 0x140436747cf82c2 0x1b223e9c6e90fa3 0x1f4c3eac4f509ee 0x1f2e3e586208fa7)) (q (w 0x1f5e27984f70d99 0x1bcc3ecc4fd0d9d 0x13fc36647d78fae 0x13f433c47db8cde) (w 0x123edc7db0a0a 0x1dfa2b7c5710ade 0x83412845718662 0x1f7e01583788fbb)))))) (q (q (q (q (q (w 0x93a3f0c4d90991 0x15c41bb47e384d6 0x65c14b457186f6 0x7a417447e583c6) (w 0x157c2a8873a8fcf 0x1fa615782e68e77 0x79a3f5c1e905d5 0x179a3f6c143028a)) (q (w 0x19323f7c26704d2 0x9ac28947f184d2 0x1fd61c483148fe7 0x10d20e9c16503a5) (w 0x12223fbc149087a 0x1fee02287f9808e 0x14d23fec48b0905 0x10c24447ff8576))) (q (q (w 0x9a417548018082 0x201624784829007 0xb9a403c4d7098d 0x157c2a88809856a) (w 0x20360d181e29017 0x1512407c2110495 0x123c2a04811855e 0x13e427b866e9027)) (q (w 0x205e13486ae902b 0x10d240cc2110995 0x10d240dc4f509e6 0x93240ec4ff0a06) (w 0x93240fc26b016e 0x9142a048218422 0x6ec0f148238a8e 0x6dc0f14825836a)))) (q (q (q (w 0x20942a388278366 0x20ae0c081e29053 0x79c0c0802902f1 0xe241bc482d83c6) (w 0x20c623284b4905f 0x151a419c2af05d1 0x16942cb4835877e 0xe3421545978b26)) (q (w 0x1ec03f8798906f 0x157c2a8870c9073 0x197c0f785c28e1b 0x20f60e081f11077) (w 0x48a41dc6f91075 0xdea41fc07b0052 0x1fc1bb48418646 0x211618e83729087))) (q (q (w 0x11d2423c1590415 0x212625a84b9031a 0xc52425c3bd0629 0xb2a426c3dd07be) (w 0xfac18a484f836e 0x214e26c84c490a3 0xc5242ac48b0a61 0x13642884857876e)) (q (w 0x216e1b7812290b3 0x79a42ec2110991 0xe1c07e485f834a 0xe3c037837481fb) (w 0x218e03f837a90c3 0x1a8a432c38d06e5 0x1414280866b02ca 0x7cc1bd805103a2))))) (q (q (q (q (w 0x218c3cc88650d4e 0x106434d88610b72 0x34009801705f2 0x1d120f9c55f0ab6) (w 0x173c00c48618832 0xbec0f945cf8bb2 0x219e20d86b883e7 0xc0c00287c50b25)) (q (w 0x1f1620d86c08b27 0x18d20a6c14d0031 0xe6418a48698836 0x21b620d866c90d7) (w 0x1ad2437c41b0bb5 0xab2438c41b0832 0xef42a048738442 0x21de07585f890eb))) (q (q (w 0x177243cc4190cad 0x99c2e8487b8832 0x1064365487d8c9a 0x220615a874890ff) (w 0x220e2ac854d05cd 0x932442c4f30cc5 0x193433188878fe2 0x222e02a85b29113)) (q (w 0x15cc0a5488d8c9a 0x452260c2330982 0x223e21085738172 0x10d222cc4590fed) (w 0x1dda21ac4fd0a02 0xd142c948918a5a 0x39c44743438686 0x164e2b387ac868b)))) (q (q (q (w 0x15823d6c56b05cd 0x225638888938ada 0xc5244bc0ed07f5 0x214244cc3ed07ce) (w 0xe4c435485187ca 0x8f412282a490d7 0x227602b81169137 0xdda415c82b03cd)) (q (w 0x145244fc047007e 0x1c0c2b048a184ea 0xd2424a84809147 0x229e05d83cc914b) (w 0x1992454c0570231 0x15a42b1865f091e 0x22b606383cc9157 0x452457c2ad0c9d))) (q (q (w 0x111a458c2dd018e 0xc6c1e648b388be 0x1cac0da81a8916b 0x22e62538560916f) (w 0x2ac07148bb8cba 0x22f629385608157 0x111a387c70f0cbd 0x197c38188bf88c2)) (q (w 0x1d409148c18cba 0x122402088b69187 0xb7408c48b789a6 0x19340288609018e) (w 0x127c0da8488918b 0x231e18784df099a 0x14541ed812b0ba1 0x118427f88c50fe2))))))) (q (q (q (q (q (q (w 0x13cc33188650cbe 0x195c43c832d06f6 0x231632e865309fa 0x1582464c7110ac1) (w 0x129c45f48cb8a4a 0x233e20d8560919b 0x233a468c1a70e55 0x1dac15648cf894e)) (q (w 0x11ec46782d70c9e 0x10b422342d789a6 0xa1401781948ed7 0x57c45686090256) (w 0x124c25784b3073e 0xef41df88c70856 0x193432d862509c6 0x3c0d4402f89fe))) (q (q (w 0x151411d829b044e 0x12240da849f0eaa 0x10b4460419589aa 0x194c32d8625032a) (w 0x4ac06c4227861e 0x3c3fd84e38246 0x122445b88d10352 0x182416b84ff09aa)) (q (w 0x124c3328525115a 0x106c0178227091e 0x195c27986630636 0x231432a865309fa) (w 0x13fc0bd864d0cba 0x31c3bd402f8c4a 0x16c4304879500ae 0x5ee32a81350256)))) (q (q (q (w 0x197c0ca842d1199 0xc3c329865b0c4a 0x22de095860885af 0x23061ed817b0ba1) (w 0x198c27f864d005e 0x106c27e865709e6 0x1e52017c8c50caa 0x1c3c32e48c58256)) (q (w 0x129c18d83628e1f 0x1c3c466c38d0caa 0xd0432e842b06fa 0x21e427986630cae) (w 0xefc1de84d709fa 0x1fc42c985ee91a3 0x174409581310f2a 0x137c33288d107b6))) (q (q (w 0x198c27e865709fe 0x1fc439948d189e6 0x13fc46447338cbe 0x2ec135824c91a7) (w 0xa5246ac3e70ba2 0x17bc46bc2b901d6 0x193c46a83c30816 0xd2c00c872b012e)) (q (w 0x149446984a70caa 0x193432e86530c4a 0x13cc33184fd0cae 0x13fc26a8711041a) (w 0x22543f8888291ab 0x151432f8703055e 0x23543328755091e 0x198c32984ff0cb6))))) (q (q (q (q (w 0x234427e887909e6 0xd9a017c02f08f2 0x9c1b9489580ae 0xf6c3f9402786ee) (w 0x20dc0bd85d111ab 0x196c4688879118e 0x13f432b84ff0c9a 0xef426b84f30cc6)) (q (w 0xfd41e548c7877e 0xb7406385610236 0xdec028807b0c12 0x89c18b831b0caa) (w 0x13fc326865d0e06 0x231c27986630cae 0x89e27e8879005e 0x234a468c38d004d))) (q (q (w 0x123c46cc6650a4a 0x89c4688655094e 0x13f443c802f0cba 0x39407688ae844f) (w 0x1ec30482dd0236 0xc5c1e3837b00a2 0xb5a08dc461088e 0x11ec08d86550636)) (q (w 0x1c0c0ca842d09a6 0x194c32d86250cbe 0x13fc326865d061e 0x89c43c802f118e) (w 0x13cc33184fd0cae 0x46c468817a8237 0x193411383db0ba2 0x13cc331865709fe)))) (q (q (q (w 0xbe27e8879005e 0x197208dc40707f5 0x31c44341958e66 0x1eb2113c55d0c9a) (w 0x18243f881290f26 0x13f432b84ff044e 0x157410684f30cc6 0x123c332852511a6)) (q (w 0x13cc33184ff032a 0x22220cac4fd10f2 0x4ac30482dd018e 0x8340ca83db0ba2) (w 0x1934017847909aa 0x198c27e865709fe 0xbe27d88c709e6 0xbe01788ab1109))) (q (q (w 0x9e1b980270659 0xf320cac3e10855 0xfbc113c5d10172 0x22b445b42d787ae) (w 0xc6c21588c107e6 0x21e401386630caa 0x13f4279864d0cae 0xd641a9865d09fe)) (q (w 0x194c017831506ae 0xa4a017c4fb0cb6 0xc6c1e4432d856e 0x11ee1a083f6878f) (w 0xa5a312c8b70ba1 0x4d437c473381da 0x1744095879505d6 0x11843f8851507b6)))))) (q (q (q (q (q (w 0x13fc27d865d0cbe 0x198c45584fd0cae 0x23041e4488589e6 0x21e441b86550636) (w 0x124418a83b5076e 0x193432b8663110a 0x13fc27e84f30cba 0x196c01783a309f6)) (q (w 0x2dc08a402f8ca6 0x221e1a48026910b 0xb9a444c31501fa 0x15a428748ab84ea) (w 0x165c18148ad88c2 0x165e29688968607 0xfea223c31b088d 0x212244bc52d01d6))) (q (q (w 0x1241a648af871a 0x150245bc4830902 0x231e26f88c18812 0x2362469c5630cca) (w 0x195425388d99182 0x236246dc02f0cba 0x236c4578703005e 0x22be279802f0cb6)) (q (w 0x236632e84a71195 0x236246dc7550a81 0x212246cc6550e22 0x236433248dd90d6) (w 0x13fc017888911b6 0x196c32988af09fa 0x135c3f88510915f 0x13fc32e865f08c2)))) (q (q (q (w 0x21e445784f30cc6 0xdf446648d989fa 0x197432d88d91092 0x12041a084f30cae) (w 0x13f443c88af099a 0x237432f48af805e 0x198c457856911a6 0xbc329865b09e6)) (q (w 0xa6c0d981a8805f 0x22be23184b48537 0x1582017c4fb005d 0x3a444e48cd8aca) (w 0x236613382ea91a7 0x11623fbc2ff0fed 0x51c116445985f2 0x5d60a18174845b))) (q (q (w 0x13ba275c44309d5 0x110c27844ef8886 0xca617c832889e3 0xeba115c1470455) (w 0x5140d443af85fa 0xd3617d834c8353 0xec21d6c2fd0759 0x50c0bc43b185fa)) (q (w 0x1cbe21f872e82f3 0x13b2195c2f90655 0x51c11444ed8886 0x11c621f84708453) (w 0x11da239c43f08e5 0x110424f4477887e 0x11d621f8474893f 0x206a41cc0751071))))) (q (q (q (q (w 0x52440e481b8292 0x10d60a48434903b 0x66214dc1470535 0xbcc1a34199827a) (w 0x136e21d84da868f 0x84a10ac13f0429 0x4ec0b34213827e 0x59e21c848c8277)) (q (w 0x10ba1d4c2f50751 0x504218442f8282 0x10c620e870a8283 0x1cc2246c07310bd) (w 0x18443b8470b859e 0x1dc63f6882c8e63 0x207a21dc43b0981 0xbcc1a144c185ba))) (q (q (w 0xd1616c83448687 0x1cd23f6c4231139 0x159c3c6473585f2 0xb5e21082d6903f) (w 0x1dea3aec75b0eb9 0x15d4002477b8efa 0x15d62bc814a800b 0x52a2bcc57b0295)) (q (w 0x16040a5457b8afa 0x15f62d2859a8297 0x15e22c0c5a70b15 0x168c2bd45798b4e) (w 0x162cc80048af7 0x622c4c5910b11 0x54400c41438286 0x5260a4801882a3)))) (q (q (q (w 0x6209cc1390031 0x51c00c4145828a 0x53e0a78018828f 0x622c5c6070031) (w 0x191400c45918c7a 0x166e32080188b33 0x622d1c5ed0031 0x16bc00c45a58c92)) (q (w 0x2e005815e8033 0x57a008c01102bd 0x18cc0af4015802a 0x10be17b842e82bf) (w 0x10ba0a0c2f70281 0x10dc0a0442f886e 0x10de0c3872e8283 0x20722d3c2ff1035))) (q (q (w 0xbfc21a45af85fe 0x52617f8148886b 0x57a09cc6310271 0x18442c5415f8d3e) (w 0x164635185908b17 0x166a2ccc6ab0b31 0x17d42d1459b8d4e 0x169635785a48b47)) (q (w 0x1c2a00cc5b90031 0x108445845ed8ace 0x10ee09f843a8c0f 0x22422cbc41d0b2d) (w 0x2ec1e746318832 0x18f618b83728c67 0x51a0a0c59d0281 0x19922cec0110016)))))))) (q (q (q (q (q (q (q (w 0x12e2320c2e71022 0xadc3a4464586b2 0x1c2e07682948c93 0xf2a2c7c0050b1d) (w 0x1742397c64d0176 0x3a4303477d911e 0x206e24c88489023 0x207606980cf0291)) (q (w 0x1744389c6f90e25 0x217e43e82ea905b 0x19323f5c7eb0971 0x2c3cc487d89fe) (w 0x144a448c011002a 0x3a444748b184ea 0x2376063811891b7 0x151c23381b70411))) (q (q (w 0x237e24c84b50972 0x14d2470c4f50cc5 0x14a43bb48e38f26 0x136429488e291cb) (w 0x198420583ff0cca 0x196c18a8409005e 0x1312471c6630ca6 0x13e446448e7885a)) (q (w 0xbc33085290e06 0x3a42b948c991c6 0x238c27a88c88ae7 0x23a627b88789193) (w 0xb9a464c8e31192 0x148413187930e22 0x194c1c688b7095e 0x195423d802691d7)))) (q (q (q (w 0x23ac388881f094e 0x13e427b8657074a 0x102c204866507fe 0x13d432e87f70a52) (w 0xc541df83bb1192 0x198447186530cb6 0x11ee47188e9005e 0xf2a464c5290ac1)) (q (w 0x1824471c3db0172 0x23ae09881290ba2 0x4b430480e911c9 0x1e542b985d091db) (w 0xe8409681350c12 0xd0c1ec83c88743 0x45c05f80c506c2 0x1ffa05fc3fd022a))) (q (q (w 0x31626c8529080e 0xd8606980cf0f31 0x20b21ecc2c50a89 0x6d424f45738262) (w 0x23be25185608fff 0xf6c450c4611141 0x14142e8865d0cae 0x23c638888c50a06)) (q (w 0x1c0c28187f105d5 0xe841c786f90ac2 0x14a41d288eb0bde 0xbc330865f11e2) (w 0x195c28088a28743 0x11ec21588f10742 0xbc33085290cc6 0x136438743a18cbe))))) (q (q (q (q (w 0x23ce012814291e3 0x1cba47ac2750f55 0x1cbe46487030a06 0x19942a282af05d9) (w 0x9d409686f90f56 0x151247bc65f0f2a 0x199413a88f98fd2 0x23ac2f788f7018a)) (q (w 0x228432e48f7874a 0x195c47b85d09143 0xf5c1ee83e7077a 0x194c32d83150742) (w 0xbc330866308f6 0x140c1e3865c8743 0x1934281865c91ef 0x17441ed88f491f7))) (q (q (w 0xf6c47b48fd918a 0x195438888c50ba2 0x17ba47bc3a5106e 0x4c42d8860911a6) (w 0x1744469c1350256 0xc6c47d48ff87b6 0x17441e583c90176 0xe9447b88ff11a6)) (q (w 0x1c42469c8370caa 0xee447c48f78a0a 0x190647a86408773 0x23dc45c85010cb9) (w 0x20dc32a88d30cae 0xbc330852908f6 0xf1e1d283c69173 0x11ec47e88130cc9)))) (q (q (q (w 0x195c1de802f0cc2 0x196c18a88b907ba 0x9d432048d38ca6 0xef42e888d30c83) (w 0xe8445c83d707ce 0x11ec329865b062a 0xe8601786610cc6 0x197a45cc4d91159)) (q (w 0xc407148d391de 0x23de295856091df 0x20b6095812d1059 0x197c20e86090abe) (w 0x23ee20d8655106e 0x21e247ec2750e19 0xc541d088fb07ba 0x198c23d86530cb6))) (q (q (w 0x227644e85b08743 0x1c4247dc3a50989 0x46247fc3a109f2 0x18cc2e849018172) (w 0x195c18d817b074a 0x13e427b865d0c9a 0x19841d0865509ea 0x13d4451417b805e)) (q (w 0x1984294817b106e 0xe841f2847b005e 0x23fc329865b062a 0x11ee24984b682f7) (w 0x5ee1d088e902f5 0xe86074840707f1 0x1d72319c2450a8d 0x17bc06286651046)))))) (q (q (q (q (q (w 0xd5c1c9865f0ae6 0x5ec1878653072a 0x1d7601786610cc6 0x3a405f840307f1) (w 0x100e12284ee817f 0x3142f781330ae5 0x19741ed83c68ae7 0x141428185d10cae)) (q (w 0x17ba451c711118a 0xe4c215840f018a 0x198c45185730cbe 0x15ce017866102f6) (w 0x1994206875d0855 0xbc33088a30ae6 0x15ce331865502f6 0x12d23aec52907ed))) (q (q (w 0x1c9626c84910e4a 0x100e2a084030a8d 0x1202451c1290f29 0x196c44848e986a2) (w 0xc0e18183a89123 0xea620984150629 0x10b426544138a8e 0x23fe0db8546882b)) (q (w 0x100c43ac3bb10e9 0x59e2cf81669207 0x12d22cfc5011091 0x12da198c3350662) (w 0x1202482c4b90672 0x13ec32e44338866 0x24262478330920f 0x8aa485c4cd0a85)))) (q (q (q (w 0x243e154890d8476 0xcec39e4911855a 0xf5c3924913866e 0x198c1af83930ae6) (w 0xfb4113472582f6 0x1c94330422787ae 0x245624584bc8e4b 0xf5c1f686410ba1)) (q (w 0x19061cc86630856 0xe9432088eb082d 0xc2433186610cae 0x1994392830b09d6) (w 0x197418d88a689d7 0xf5c1f684fb0ba2 0x2ec08c4641805e 0x16c42e8860900ae))) (q (q (w 0x105c09981310252 0x13fc32686410856 0xe6418583090cae 0x22aa275c4eb005e) (w 0x67c24f46418f26 0x149427588d28e4b 0x1c9424044eb8cca 0xe4c0bd47258912)) (q (w 0x1faa453c42b0732 0xf8c2e882750922 0x194c4538429109a 0x234c33184eb0cb6) (w 0x22ae33286610a46 0x14c40f4845f1229 0x174413a82eb0a22 0xc2418584170262))))) (q (q (q (q (w 0xd7c21284270ae6 0x199433084d90a46 0x1e322b9c3ff0cc6 0x22ac2b9865f0946) (w 0x13ac27e86650cc2 0x46405b887c89d7 0x1e3624c84028ae7 0x14a4469830f09d6)) (q (w 0x229a455c66102f6 0x182248ac4eb1226 0x245432f80bf105a 0x14a41d288eb0bde) (w 0x198431186590cae 0x232205fc8ab0cc6 0xf7c453865f0946 0x2fe33088ab017e))) (q (q (w 0x22dc311c4650fed 0x234c32cc48f0e7a 0x1d5420684270a52 0xd7c32d8653017e) (w 0x195a05fc66109d6 0x228432f482d89fa 0x89e18d82269143 0xba450c3db1141)) (q (w 0x1742453c0bf122a 0x1822450c12b1142 0x197418d88a1112a 0x197c251866309f6) (w 0xe6c2d8837d114e 0x20b421580bf005e 0x4b438945b1817e 0x1c4c11386088e27)))) (q (q (q (w 0x195c33188a70cbe 0x16c41f685d107be 0x2fc48380bf005e 0x16c624787ea844f) (w 0x16c4389c83b05d5 0x4b42758227084e 0x4ac2e8866304ea 0x3a409a889c912b)) (q (w 0x10442f788950c12 0x3a43be84eb044e 0x10442f788950c12 0x2fc41684eb044e) (w 0x12241ac87fe817f 0x161c0cc42278902 0x12642a044eb8af6 0x1df624884808b0f))) (q (q (w 0xc523ffc4690629 0x1bfa1f4c3f107d2 0x12d21f8c3bb06aa 0xb0c2a346ff8922) (w 0xafc2a2482d892e 0x274115489589ce 0x13c244ec2a50552 0x13d405f4245848a)) (q (w 0x228633085291176 0x5ea453c1b10411 0x1cf2455c30b061e 0x21ac37f48b790d6) (w 0x22ee24d85428dff 0x2fe05f84f31141 0x1c0a31ec3410c79 0xd243a987f70efa))))))) (q (q (q (q (q (q (w 0xf2431e83f69143 0x234e1d283c88c7b 0x23ae1b98333004d 0x38a483c1b50351) (w 0x24563bf802b0042 0x100a31ec3a50c79 0xdda201c315092a 0xd243be40418082)) (q (w 0x245e05480a28efb 0xdca3b2c4d90ec9 0xd2c1bb4919866a 0x24761a984b49237) (w 0x1fd248fc34906e5 0xe2442247f58706 0x221e1848886908b 0x244c490c8750629))) (q (q (w 0x31c2184923891e 0x249e11282ac924b 0x143a42bc35110ad 0xc3c3c6450f89b2) (w 0x5d60c081748f1b 0xf2a494c32106f1 0x1fac387492b874a 0xfcc13a84d90646)) (q (w 0x19842e883d70cc6 0xccc0bd8353005e 0x22ac07e837706f2 0x2fc32a86530cb6) (w 0xf8416b8656925b 0x3f41bc8317125a 0x196c05f86551156 0x2e449542d78ca6)))) (q (q (q (w 0x24be4808656925b 0x24c6330802f07be 0xf8432b80b90ef5 0x23d4331477b8c12) (w 0x4a421583d70ef6 0x22ac07e81310ba2 0x14449886530cb6 0x4c430485d105ae)) (q (w 0x22ac07e842b0252 0x194c32d80bf0caa 0x20ec42f42d78cca 0x11f439582aa8ef7) (w 0x13fc3bd84b50696 0x193c1fb83a50cc2 0xcd419086570b2e 0xddc1bc8341063a))) (q (q (w 0x2fc32a88ab01fa 0x14940bd86530cb6 0xebc1ea42ab8cca 0x20604080090046) (w 0x3f425f892f063a 0x196c05f86551156 0x217e02886090ca6 0x14442f85730cc1)) (q (w 0x4c430485d10556 0x1094085810d0252 0xb5c1ff840f02f6 0x212447842ab8266) (w 0x3f41f083230cc6 0x196c05f86551156 0x195a16bc3d70ca6 0x140438745738c7a))))) (q (q (q (q (w 0xd4c2cf463d8cc6 0x215416b470f86e6 0x198c26c863d0e1e 0x3f41f083df109a) (w 0x196c05f86551156 0x199420385230ca6 0x15cc1eb82ab0bde 0x195445580fd07ae)) (q (w 0x148c329865b017e 0xaac2f78665080e 0x12fc45088c885af 0x194c32d88ab01fa) (w 0xaac20b80bf0caa 0x22ac07e82d70856 0x2fc32a86530cb6 0x9c06288e08ae7))) (q (q (w 0x10ac20b83510612 0x196c45580fd05ae 0x199405f86550ca6 0xb5e15585730bde) (w 0xfb433186410ba1 0x3f420b842b07d6 0x196c05f86551156 0xbc18482ab0ca6)) (q (w 0x2222155c2d70cc2 0x196c45582d789ea 0xf8405f86550ca6 0x1d54201457387d6) (w 0x17441eb872e8807 0xf7c32b83a507da 0x194c32d88ab0806 0x15ce33085730556)))) (q (q (q (w 0x18f625a84631111 0xfac42883e10932 0x194c32d88ab01fa 0x190605f86550556) (w 0x5ec387c7550f19 0x190415586530cb6 0x15ce15585731226 0x13e4095812d0ef5)) (q (w 0xe941fc80e90c12 0xffc27b86570a52 0x10ac20885ef0cc2 0x196c45580fd0ae6) (w 0xaac05f86550ca6 0x3a409686088c83 0x1fc417583fb0df2 0xc741b985050682))) (q (q (w 0x19843aa83ff0a52 0x15cc21584110bde 0x194c32d88ab01fa 0x197c15580bf0caa) (w 0x1892397c6410cc6 0xbac1fc827501d2 0x195c1d288ed0df2 0x14a432086630e5e)) (q (w 0x10442f7866107fe 0x22ac07e85730856 0x2fc32a86530cb6 0x229a312c65f0556) (w 0x1fdc1bc8483010e 0x119423683350972 0x10ac3aa88b7091e 0xaac45580fd0ae6)))))) (q (q (q (q (q (w 0x195431286530cb6 0x9ac43e4573817e 0xfb42e883eb0cc6 0x19742308515005e) (w 0x198c1eb865f09f6 0x18962b9802f07d6 0xfea320c4f30ae5 0x4b437c472f8682)) (q (w 0x1fc440882eb0c12 0x190433184ff0c9a 0x10ac20885ef0cbe 0x189427e86570556) (w 0x196c45580fd0ae6 0x189605f86550ca6 0x3f427f87f10b61 0x22ac45b84690cc6))) (q (q (w 0x189401786530cb6 0xaac05f86550ae6 0xaae1e3865c817f 0x15ce3328567017d) (w 0x2fa2d8c0eb0c61 0x3a43f646258ada 0x1896312865e8c63 0x198425a84630555)) (q (w 0xf8401784990cae 0x194c1eb83eb10a2 0x11a439e402f8cb6 0xbc21587550557) (w 0xbe32a865b0ca6 0xbc320c56b0cc5 0xbe3128573017e 0x204a3bdc4af0a81)))) (q (q (q (w 0x21ac20487f189ca 0xbc320865b0ca6 0xbe05f85730c4a 0x12d2312c3a50eb9) (w 0x15023aec31506b2 0x217e24c84b50a3e 0x1d541c0856d0cbe 0x196c32983eb10a2)) (q (w 0x19042b9802f017e 0xaac32f487d817e 0x194c32d87550ada 0x15cc05f887d0856) (w 0x197a2b9c0bf0c82 0x2fc2b9838d0ada 0x694243402f805e 0x15ce0d082a8817f))) (q (q (w 0x190625184a50e8d 0xab232fc2750cf5 0xde4336487d8346 0x23260d382ac9143) (w 0xc52470c7e703c5 0x10ac476c40f0816 0x7ac0f6814a91e3 0xaa411d82ac8297)) (q (w 0x209c11d800a83d7 0x79c0c082a9055a 0x12cc1bc41ed83c6 0x540088628925f) (w 0x190445049318ce6 0x136442a48a18946 0xfb445885d290ab 0x19ec26c854f07ae))))) (q (q (q (q (w 0x19dc39e867d07d6 0x13ec33c83370946 0x22c619d84a70cea 0x5d601281d902e9) (w 0x1d1c30580b90e29 0x11e422e86750952 0x156c25d84b502ea 0x5d6028866d06e6)) (q (w 0x182c27d892d0cf1 0x19dc25086410cea 0x19bc38e855b02ea 0x19b41f683df0ba6) (w 0xcec19983371162 0xf5c339866b0616 0x766005893082eb 0x214219bc51b0969))) (q (q (w 0x19cc33583370922 0x15542a78530866f 0x4a4496860a8a63 0x19bc29884070be2) (w 0x136444c884d0ba6 0x122c248848f0cfa 0x156c1eb86730cd6 0xf5c28746418cf2)) (q (w 0x12d422f86790a9e 0x143e19b867b0c82 0x143c33e870f1245 0x5d4339866b066e) (w 0x143e253866c866f 0x80c25d818703bd 0x11f426a821d1262 0x13cc424849308f2)))) (q (q (q (w 0xc5431483bd076a 0xde41a4834b00fa 0x5d4339866b06e6 0x1934253866d066e) (w 0xcdc27d86750952 0x128c48f866c843b 0x238c44c85d2866f 0x140433d866f074a)) (q (w 0xcdc450860b09ea 0x19d427d86790ab6 0x19cc10e86770942 0x78a10ec4290cd6) (w 0x68c1544337840a 0x19063fb8488876b 0xdea387c1ff03c5 0x234c33c474780ee))) (q (q (w 0x20ac0bc81e69143 0x247e22d81e69163 0x87418b83d711a5 0x2122496c66f0ab6) (w 0x1df41c184910b4e 0x19cc33a84a10cee 0xc5c21988a09263 0x17c2219c3230cde)) (q (w 0x13642988131080e 0x13ec33d83f30cf2 0x122c24a867d09ea 0xd24187855b0866) (w 0xf5c0ba89310646 0x11f40f34433843a 0xf4449686788a63 0xb40f348a1843a))))))))) (q (q (q (q (q (q (q (q (w 0xdc40168530925b 0xe3401388490efe 0x19dc10e8851109a 0x19d4254864d0942) (w 0x5d421988a109f6 0x11620bac66b0ce6 0xb1c2a24433897e 0x14c627a867488b3)) (q (w 0x22861f286ff10a1 0x5d433684a70a61 0x114421484b48a63 0x129c33a84a30cee) (w 0x87610e81750cda 0x13ec2e988f50cf1 0x124424788990cfa 0x19dc298867b043a))) (q (q (w 0x19b425384a30cea 0x19cc335854f02ea 0x1fc1bc417587ae 0x1c9c04d887c843b) (w 0xf1c33a45318e22 0x3640d181ec91eb 0x1c9c33980e10a62 0xa41c540d98e22)) (q (w 0x36407b80990c52 0xb5430587110e4e 0x36616a860b0242 0x2c15f821b0549) (w 0xffc203867d1052 0x10a410e40e18ce6 0x3dc07a8629005a 0x68c03f812303ce)))) (q (q (q (w 0x79c0b988f483db 0x18a2298c1a300f2 0xd32414c0f701ea 0x23d6244848306a6) (w 0xab4039820d082a 0x19b429888290246 0x15641eb83a503da 0x19bc16a860b0abe)) (q (w 0x1c9c38881a301b2 0x1e43e781e68a63 0x10b426982ad1052 0x24c627d86750346) (w 0x23d403980470245 0xc6c49889338912 0x13ec33a81a30cda 0xdec070872e9263))) (q (q (w 0x394077802d0be2 0x22c409181e71056 0x19e427d893100fe 0x19bc06c81a30a62) (w 0x1c9c2af855902ea 0x36616a860b0e22 0xf4c0d181ed1265 0x1c4430580d9086a)) (q (w 0x36633982d50e4e 0xa9a070c67303b1 0x13dc23a41d9844a 0x7b62288335004e) (w 0x5e2112c45b02f1 0x5b40ef43d3830e 0xaa404e82a488b7 0x1cbe0db84b88a63))))) (q (q (q (q (w 0x3a408bc41d022d 0xc9403583789263 0x1360dc804c9267 0x8aa0dcc38906e5) (w 0x7fc3cf422b847a 0x99c173423d82a6 0x24de11d82cc926b 0x99c1264939836e)) (q (w 0x24f604d81469277 0x24420d6c1ad0f8d 0x157c49d47c78342 0x24fe0b082509277) (w 0x25060a2814303cd 0x218e17c82fb10c5 0x241e24489070901 0xbaa4a1c7ef050d))) (q (q (w 0x7c446c49458ec2 0x11260b28448928f 0x10fc22084b50db1 0x252e0f486489293) (w 0x127a122c53d0489 0x33c3a2453d837a 0xaec3d6494d81a6 0x20be190882e929f)) (q (w 0xc9a3f1c0bb0fc5 0xcd43bf432780f6 0x254e199877e92a3 0x12d24aac55f0b25) (w 0xd4c244495788d2 0x159445e49598906 0x16403185ac8acb 0x184c02a85ba917b)))) (q (q (q (w 0x18c08c48bd917a 0x184c07385f692b7 0x124c241495d8d06 0x2586303861a92bf) (w 0x105a4b1c56d0de1 0xaa24b2c42b0216 0x14f64ac84830a7a 0x1a42196c5270659)) (q (w 0x13fc330496789f2 0x44005859892d3 0x5140ef496b8dba 0x50c0af80110016) (w 0x18b24b6c0110016 0x25be34480110016 0x25b23a5c74b0c15 0x14c42c5496d82be))) (q (q (w 0x78c0ef8025007e 0x23ca4b8c19b0552 0x23ce0f181df007e 0xaa24b7c01512dd) (w 0x14c4479497381ee 0x25b600a896c92eb 0x66c4bac9750551 0x160e16a858292ef)) (q (w 0xeba264c3a50991 0x442c543b7876e 0x185c00a86170016 0x150c1df84ee92f3) (w 0xa924bec54712f7 0x6c40db897f84aa 0x77a4c0c9790c1a 0x25e40cd898104ae)))))) (q (q (q (q (q (w 0x9dc3ca82cf0c1a 0x260616a858304f2 0x112a4c1c079104d 0x16bc47a49858636) (w 0x262611f82a4930f 0x262e0c4818303bd 0xb0c24b897b1059 0x2636161889c92f7)) (q (w 0x79a277c83509dd 0x4ac4c04835833a 0x263e24d823c9303 0x6744c8c4970905) (w 0x66c41382a89327 0x262611c8988932b 0x1e7a277c4ef09d9 0x12ea4cbc15b0926))) (q (q (w 0xdfc1b3499990d6 0x267624784b69337 0x14144c084f70509 0x22461698890850b) (w 0x267e2e484d90b89 0x268633782db0cad 0x23d24d1c4dd0a85 0xb4433a49a58346)) (q (w 0x26a60d18488934f 0x105e184830b082d 0xe561ca839b0629 0xe6e011802903c9) (w 0x26ae10181ff12f1 0x25c60de81bb12e1 0x257a4d6c6170b5d 0x543fb89af833a)))) (q (q (q (w 0x183210cc2230432 0x149431042238e92 0x26ce294861c9363 0x18ce24786331025) (w 0x150a4dac7550a8d 0x123c4dbc4e7057e 0x14e40c485209373 0xfac23584b50976)) (q (w 0x185c30887550e62 0x2672398c4ad0a5e 0x21ac21549bb88d6 0x62429084e5137b) (w 0x11ac30b86111376 0x126442849bb8e62 0x26ec28c89bf8a82 0x25e439886170c22))) (q (q (w 0x26ac0d447319372 0x120c240899d0092 0x55430b85a7091e 0x26f24dcc73108d6) (w 0x2ec41047f18fe2 0x1d2c30a861d0b9a 0x13cc131827d0c16 0x183429084f909ee)) (q (w 0x123c2a1474b89ce 0x1d543bd842a9377 0x25e4273874b08d2 0x1cc430b86111372) (w 0x21443aa85868e63 0x132a3a5c6170c22 0x147c3a5477b874a 0x1cf23a5c73108d2))))) (q (q (q (q (w 0x1cc4308861707e2 0x18444df474b8e96 0x1d2c39885190c2e 0x1d2e1ce83148e63) (w 0xdda4dcc2bf1375 0x17524dfc38f00e2 0x195a4e0c69107b6 0x13e4282866307b6)) (q (w 0x17724e1c64d0ba2 0x174a4e2c5d30a0a 0x16924e3c67b07b6 0x25e24e4c5cf07b6) (w 0x69439b49cb82d2 0xe341cf88bc8e6f 0x273627d861c917b 0x61e0c6818703c9))) (q (q (w 0x87c09181db0559 0x218c4d249cf819e 0x3dc07a81430292 0x218c31a49d18246) (w 0xb4433749d38286 0x16262c4859493ab 0xa522cac4950a8d 0x10f42d349d781ce)) (q (w 0x16be21e85ae8b4f 0x91221ac43d0869 0x27c1db4245877e 0x36616880d8876f) (w 0x8924a6c0d71299 0xbf442b4225805a 0x19262b3864885fb 0x255a2cec0150b39)))) (q (q (q (w 0x158c3b248578712 0x24ae20c892a8ecb 0x1c3a4c7c15b131d 0x10741d0470f833a) (w 0x235e29288d68743 0xf1a394c41d0e51 0x108446e43c78836 0x7b617c81ec91bb)) (q (w 0x23924bdc15912f5 0x158c3d548e58832 0xc0e17a83028f57 0x251a2cfc4f70b3d) (w 0x54c4cb494785a2 0x3162b180c4932f 0x14d2471c42111c5 0xc1432c49d98ace))) (q (q (w 0x276e20c83fc8cb3 0x23624eec2d3039d 0xb3c19648d985a2 0x10862108900865b) (w 0x1faa480c2d30e41 0x1241a649df8ad6 0x16724f0c4810906 0x14941d0459d82be)) (q (w 0xb6616c87288743 0x2372394c41911a5 0x56c11e48d385ba 0x1f1e00787c6847b) (w 0x196246ec56d128d 0x106431246598612 0x24062b689008c4b 0x251e22b84d30fed))))))) (q (q (q (q (q (q (w 0x27624b7c68912dd 0x279634989e38576 0x1eca45fc4a1117d 0x114c1e947b3800e) (w 0x13e423a4453805a 0x27a61a7834c93cf 0x10f4188844113c1 0x10fc22084b693d7)) (q (w 0x1b0c18d86ea93db 0x554281817693df 0x266e18d899a82ef 0x22d24f8c0490ae1) (w 0x1240d448b58abe 0x20ba4f9c4830902 0x34c4a049f580f6 0xe944ed49f7819e))) (q (q (w 0x162a4fcc55913b7 0x1f7a4fdc07d00ee 0x256424f49fd80fa 0x1184379449f8906) (w 0x544a049ff8dce 0x4400a85a49403 0x1b42501c6e10016 0xdca502c6cd09b2)) (q (w 0x26407c43d187a2 0x28260ce81de940f 0x20a027c35b009d 0x264153435b807e) (w 0x1d9620387649417 0x270a506c49b0a8d 0x13bc45d48c5918a 0x103c4264a0f8936)))) (q (q (q (w 0x22d61ed88b49423 0x2396074840711c9 0x1b8a509c4f90cc5 0x285637086dd09b2) (w 0x16943a884d912d5 0x28540058011002a 0x285e00480f8942b 0x2c00880150291)) (q (w 0x85c2ce4a19887a 0x287600a81429437 0x180250fc4070c05 0x11c07c4a21880e) (w 0x24aa511c5310552 0x271c3374a258176 0x11cc19c8918938f 0x23ac17c83728673))) (q (q (w 0x25d248cc42911d7 0xc1c3924a278346 0x79a514c2ff05f6 0x884152406980d2) (w 0x28ae0b7858a8443 0x68c4b889ad0905 0x162a4b8c2cf0c1a 0x140c32049ad807e)) (q (w 0xe2c02883650682 0x157c2ae837f0346 0x18342c1816909fe 0x1e54101861b059e) (w 0xe2c29889fa8c83 0x184c167860d0346 0x1e542c181690c82 0x28b61ed892a8c83))))) (q (q (q (q (w 0x1f2c23089b90c35 0x18342a985130a2a 0x90430f8263059e 0x13fc28186190c3a) (w 0x173427c861f07b6 0x25e428286151302 0x1e54167860d0336 0x1d9c30645138b06)) (q (w 0x95c0c48795059e 0x262c3ca42578a26 0x13e412b89890512 0x2604167860d0b06) (w 0xa26161897884af 0x144e00680130b15 0x160a4dcc9ab03bd 0xafc1444a2f89f2))) (q (q (w 0x5a430e87650c42 0x3c413085eb09fe 0x14c415682af0132 0x87c517861f04ae) (w 0x266167860d0b06 0x1e52144c21f0549 0x28ac3ca40998132 0x160c167860d01e6)) (q (w 0x187c3b286209457 0x13fc30e82af145e 0xab451585eb0b06 0x28ae04c82cf0c1a) (w 0x1e5415f82c31395 0x160c167860d1456 0x26b601189ac9397 0x9844d681e70f29)))) (q (q (q (w 0x2642c182571396 0x95e167860d055a 0x16b24d6c8010715 0x27ec10086131336) (w 0x77c30c861500a2 0x186c281850503ce 0xb0c50d81691372 0x2642af855d0c2e)) (q (w 0x183412b8583042e 0x16bc29e499b859e 0x85c4dc899b053a 0xb3c306858304ae) (w 0x5a44b88a1a842f 0x160c12b8617042e 0x85e3ca82cf0c1a 0x95e167860d054a))) (q (q (w 0xa7624f81bb0905 0x23cc10086410b59 0x160c30b89711436 0x183415480990a26) (w 0x95c3ca8217059e 0x18340d187948133 0x186a04cc099059e 0x148c4e642179172)) (q (w 0x914212852084af 0x144e15f82a6848b 0x172a29ec4f710f5 0x179409484d913c6) (w 0x14f42f3855709fa 0xffc43d841d0b9a 0x271427b89428a7b 0x4b42d4821d0ba2)))))) (q (q (q (q (q (w 0x14f42f48755063a 0x106443d841d0b9a 0x14f621385d90bbe 0x21ba320c4d913c5) (w 0x542e7453d8a7a 0x177c00585df0022 0x22e60cd85308f2b 0x250e00a800b0289)) (q (w 0x54008800b0c69 0x59433649718d72 0xb3c14b499b8d76 0x272e1e3868a9373) (w 0x203a3d7c52b0f5d 0x1772515c2db02ca 0x203a517c0c7016e 0x3b42f5480f859e))) (q (q (w 0x10743094a3181d6 0x2e43374a338836 0x6251aca2f0ba6 0x2c2c840198022) (w 0x28de36a8011002a 0x24c24b5c01512d5 0x5943744a3980aa 0xe4425d4a3b8cf6)) (q (w 0xda62118368947b 0x93a2b2c2cf0ac9 0xb3c14a4a3f818e 0x290e0f882e49483) (w 0xda24c8c19f1321 0x5943f143698636 0x291e02a8714948b 0x26242ec3a510b9)))) (q (q (q (w 0xb7c04c4a4985aa 0x293616785609497 0x293e2b6856b0ddd 0x294618d84a706cd) (w 0x792529c52d07f5 0x7a43244a5582d6 0x219419a84bb14af 0x1b1c34d886b062a)) (q (w 0x296e02882d894b3 0x144252ec0550c29 0x28143db4a5f940a 0x1ede36885270d9a) (w 0x78a3cec0650f39 0xb3c3994a6180ee 0x1582399c2b70a4e 0x65c3994a638f36))) (q (q (w 0x299616782e68e67 0x59a533c2b70ace 0x1ccc30a41678af6 0x7fc2bf457b8d0a) (w 0x149c52647338406 0xde2534c7830ace 0x2962535c8490662 0xe3434d80270616)) (q (w 0x29b61a4848694b3 0x11e44244a6f8922 0xe8c18184d5065e 0xff410784050802) (w 0x149c16782950b2e 0xd0427984fb097e 0xcbc4254a7181da 0x10142008303106e))))) (q (q (q (q (w 0x165c1fe820f07fe 0xd040768a71052a 0x1b2c537838d14b2 0x1b142ad84a10f36) (w 0x149c167869b0d8e 0x12fc3de84fb056e 0x83e30a866f14d2 0xc0e29382cf0e15)) (q (w 0x19bc3668211056e 0x20840898294865f 0x83c19786148227 0xcbe2b382e6841f) (w 0x293410882cf0225 0x1a142bd820e8227 0x29041248114841f 0x13cc3b04249859e))) (q (q (w 0x1dba202ca670803 0xa54058857b81ca 0x149c10882cf1042 0x49443b470b856e) (w 0x1c2c13385dd052a 0xadc29382cf0f36 0xa5633786cd0422 0x14cc0cb842d0ff9)) (q (w 0x1f4c3e682930f6e 0x159c293852f059e 0x11143668211056e 0xa563378405052a) (w 0x10162008a670d09 0x19240cb81e903c5 0x1582196c07f065a 0x149c167832d10e2)))) (q (q (q (w 0x1b3410886850ace 0x299a196c66f0d0a 0x1014196470b84d2 0x83c14ac685052a) (w 0xcb602881e4841f 0x26e2202c2cf0fc9 0x13ec36447b7832e 0x1f9643b8a408f9b)) (q (w 0xadc107820d0605 0x15ba107c6150d0a 0xa5410740c38186 0xa5620082e6841f) (w 0x119c4ce4303859e 0x1ff63f686b48adf 0x200a425c48f1209 0x13cc3678a698ad6))) (q (q (w 0x19bc34281e9059e 0x29ce01283d294e3 0xe3453ac48f0971 0x1a1416787fd14ef) (w 0x4d42de820f0da2 0x1b2c2b683028ffb 0x17e407382b50ffa 0x29c434286150262)) (q (w 0x17e415a83028ffb 0x29c615782e28607 0x185451a84310d09 0x15b417547fd8ffa) (w 0x29ee07e842a94f3 0x148253ec52b1499 0x185253fc27f08d6 0x84429582cf13ae)))))))) (q (q (q (q (q (q (q (w 0x2a0615a866f0d9a 0x4c42fc82b513ad 0x8442958615059e 0x1a1433787fd0d9a) (w 0x8443fe86cc93af 0x9323fec66f0d0a 0x185451a8267059e 0x1ff44eb85dd0cde)) (q (w 0x11a44cc47fd8d0a 0x275e09487fc9333 0x1eba541c12b0ff9 0x99c17147af859e) (w 0x7a45418a858bba 0x17e415a866f059e 0xc0a541c68513ae 0x1f92181c68513ae))) (q (q (w 0xc0c366852b0422 0x275c2fc82b50cde 0x145c25b43038d0a 0x26f229dc8130a76) (w 0x14ec2a284e50a32 0x15ac2b686cf0d96 0x83c368869b0d8e 0x290229dc3031506)) (q (w 0xad453247e58422 0x29964388a6293af 0x4ac15a81e91509 0x1d5420485f91332) (w 0x15b436786cb0822 0x1a6c36383030ad6 0x1b443378685059e 0x83e29d87fd041e)))) (q (q (q (w 0x142432b84a90fa5 0xb9c07682488607 0x159c293866f059e 0x1a143688615056e) (w 0xadc19742498f06 0x7bc09685bc865f 0x99c09585dc8a77 0x14ec36885ed0ffb)) (q (w 0x83c32b82490cde 0x12a43e642498d0a 0x7160e2880e8f9b 0x30a149c2cf0525) (w 0x16c00240bd817a 0xe7c53a405b80be 0x7c40f786cb0b7a 0xb3c17280c383d2))) (q (q (w 0x30c0e6480f8ad6 0x594167828d0952 0xa360b28719101e 0xa3436482110f7d) (w 0x195c12486cf0ec2 0x1efe342866f041e 0x9243678761101d 0x203e342820f0cae)) (q (w 0x10bc27d84c70d99 0x1c640b185750afa 0x135c36486370d8a 0x58e208828d0a8a) (w 0x1852146c4110a8d 0x1efc0b1442f946a 0xacc15a82b10bf2 0x1a143b0880f055e))))) (q (q (q (q (w 0x92410786570cde 0xf5c21541638d9e 0x1efe07687ae8afb 0x20142a1842d100d) (w 0xb3c14c8197091e 0xe3425d4807855e 0x28d449d8560901f 0xad42fc81310bba)) (q (w 0x84430a82cf0226 0x201c3df41138cde 0x44c2b686cb01da 0x44e33782110c2a) (w 0x17740988a810bf1 0x13cc366811304ce 0x83c33786850606 0x17e2089c1630492))) (q (q (w 0xb8a0b1c2b50252 0x58c32b853b059e 0x19bc34281130ffa 0x44e342852d041e) (w 0x83e0d881bb090d 0x12e425d849d0ffd 0xb8e1cb874a8493 0x906120823f0a85)) (q (w 0x48c10c810b01fd 0x7540eb863304c2 0x140c36382030e66 0x75608981a5129a) (w 0x12ea10cc39d1061 0x104a181c465073a 0x4c42ee439d8432 0xb3c3d682750827)))) (q (q (q (w 0x46a232c685056e 0x17e452c834110ee 0x1a6c1c68465110e 0xb3c53186850a4e) (w 0x1a1436885670a4e 0x46c38b86ca8237 0x1b442b38527059e 0x140c36786c90d0a)) (q (w 0x4ac3c1411b8226 0xb9c13a85dd08cb 0x1a1415b8567059e 0x46e08d86d10d9e) (w 0x44a24ec2750e75 0x46e08d853b89f2 0x1b2c247838d14d5 0x299416c84a100a2))) (q (q (w 0x14b416786c711ee 0x104c2fc473b8d92 0x1d2417582b504ea 0x1b2a209c56b059e) (w 0x1b24250879b14ee 0x1b34281873a8e97 0x1b3c2b5811b09fe 0x75239dc1130d0a)) (q (w 0x123c40287330482 0x16bc250874b0d96 0x158408985030d92 0x15ac167873b0c2a) (w 0x13fc366852b0d9e 0x756089811b0d0a 0x1b3c08d80c30825 0x30e34281d50cae)))))) (q (q (q (q (q (w 0x30a08dc46d0629 0x10c1a640c38a76 0x9d40b182e683ab 0xb3c3c184650bba) (w 0x30c36785510d0a 0xb9a061c11309f2 0x163c10a416384d2 0xaf416080e0842b)) (q (w 0x11960f788028827 0x28f229dc0b11255 0x6cc166458f88ce 0xf3a39dc2a7055a) (w 0x8523a5c2f105ea 0x20aa049c13f0126 0xc6c384413f80ee 0x1c26303867c842b))) (q (q (w 0x1bd2034c1a300d1 0x1f40f347bf8a52 0x1ffe19e80308ffb 0x1aea3dfc5250f7d) (w 0x220a403c4ab0952 0x99c2d4487784ce 0x81c25d45a98b66 0x174a47bc39108d6)) (q (w 0x173232fc7ef0cbe 0x24ee1e28a350176 0x250a52cc2d30ba1 0x29b24a1c15f0022) (w 0x4407c4495892a 0x12642a34a63802a 0x1ca2532c3a9062a 0x9a43904a6b862e)))) (q (q (q (w 0x25ae36e896a8e43 0x1af2536c2c31419 0x16ca53bc4ab094a 0x7bc540c5c704d2) (w 0x19da541c2e905ce 0xf1c32e4a858c0e 0x3e2543c6550cc2 0x3a42ff4a89807e)) (q (w 0x16744a182ac9517 0x2a3e29186cc951b 0x1862264c5550991 0xb2450649cd939a) (w 0x2a460c68208941b 0x192414b81c305b1 0x70e29680ed056e 0x24c214bc19713b9))) (q (q (w 0x1c50b49dd80a2 0x2c00a8018942f 0x12e454884b48033 0x2a4e15a85aa9523) (w 0x163a390c56b0e41 0xb540e1458f840e 0xb0415e89788387 0x2a5615e857e92f3)) (q (w 0x2a5e33682690d81 0x2a6607082691405 0x166a54dc2d305d1 0x2a76008800b002a) (w 0x250a457c499115d 0x11ca54fc18d0362 0x14b43a6447382aa 0x2a86296860c8e9b))))) (q (q (q (q (w 0x2a8e29585270de9 0x2a8c34985230d1d 0x19dc492861a9547 0x14b43474aa58d1a) (w 0x14a42f24aa78a52 0x2aae29686669553 0x1b9254ec6d91539 0x16fc00c4aad8636)) (q (w 0x27ce24789f28033 0x13c2557c0ed0d25 0x13e436744f1877e 0x69c2444ab18a0a) (w 0x57c0058a1c9567 0xbec38e4a1d8022 0x18e2191c3231082 0x288c24448418a46))) (q (q (w 0x13e0df804e956b 0x24ea0dfc07f13f5 0xb3c14c493b848e 0x235e16788d68533) (w 0x1bfa20fc41f14a1 0xc1c44346ff8622 0x27ee04d8a0a910f 0x24d2442c2dd1109)) (q (w 0xb4c383493585a2 0x85625382148e0f 0x283a3cfc9ed0f3d 0x3d44e74a0b82b2) (w 0x2176294885c939f 0x26620b3c43902cd 0xb4c23244398616 0x1c8616d872088cb)))) (q (q (q (w 0x144239ac9ed0e69 0xb4440149998ac6 0x9260ad82489007 0x2332211c42312b5) (w 0xc1c37f48cd8a46 0x256e16e8a3e8dff 0x10e2410c2cf1041 0x15ac2324439860a)) (q (w 0x200e2b5880288cb 0x250a211c2df0845 0x140c38141b5836a 0x14564ff8514941f) (w 0x1d92342c9c10d09 0x3ac30249ff8572 0x294620385f2947f 0x5de11d817704c1))) (q (q (w 0x18742e28a390c01 0x1d2c34c4a399496 0x292e0de849e8e97 0x1d9a55bc0eb0bf9) (w 0x87c0a34ab982d2 0x1b9425386bc9577 0x28a44ba46fb8df6 0x13642f44a298346)) (q (w 0x2afe25386c2957b 0x2b0602b84a70b81 0x2b0e24381d706ed 0x1fb62e18a8b0fd9) (w 0x1a2a55fcabf0dd5 0x1a32562c68d0942 0x14ac3484ac78a56 0x2b2e0cd89429593))))))) (q (q (q (q (q (q (w 0x2b3637784a10dd1 0x2402567c145093d 0x166c2e78ad184ea 0x33c4e7826095a7) (w 0x6ec3d449cf843e 0x1dc0f1848706ee 0x164256ac1a50696 0x250256bc59b0942)) (q (w 0xa5c156494190c6 0xa9c10f8144852f 0x1fdc3fc4ad98552 0x2b6e29486be8ff3) (w 0x18b2033c0671235 0x87c1564add8a5a 0x1cc3964adf8346 0x2b8e067876e95c3))) (q (q (w 0x1692572c52d0d21 0x102573c0f501ee 0x1f0c0bb40418092 0x122417d814682ef) (w 0x2ba656f81a3055a 0x282a40dc81b0629 0x2bae4f988050366 0x2bb618783831035)) (q (w 0x77a577c2b713b1 0x8f2578c20302d2 0x6cc4f9423d8926 0x15cc56c49f3900a) (w 0x1a2c25386828ae7 0x2bd615a89b895e7 0x15c2547ca8f0da1 0xb2a57bc047007e)))) (q (q (q (w 0xdb41a64af9847e 0x2bf61c8806695f7 0x1c1a19bc071066d 0xadc4dc4aff84ea) (w 0x79c0c48aca9603 0x20ec3d84acb83ca 0x123c062874e8f63 0x21fc4fa838d1092)) (q (w 0x9d428187db0e1a 0x4ac094887b0bf2 0x21c4367812d0b7a 0x13e412387830eb2) (w 0x107430c4b038832 0x2c1e20e8620960b 0x1af230bc41d0c2d 0x14145814b098836))) (q (q (w 0x155c4f285f29607 0x250603f894093cb 0x2762585c1a10559 0x162a4f2c9e50f16) (w 0x107430d4b0d883a 0x182620e8608961f 0x10aa588c41d0b99 0x2a4c2da4b138eaa)) (q (w 0x1872549c2e70e1a 0x85e20e8619042e 0x18724f2c55713c9 0x14143c14b15883a) (w 0xbe417d8372962f 0x4c00b8b0c9633 0x97415680c2961b 0x2bdc2b881230092))))) (q (q (q (q (w 0x2c5c03a84191606 0x30c10f82969637 0x14403788790df2 0x10642ad812315c6) (w 0xa5c07a80c2852f 0x2534581874510fe 0x141458b8b1b0832 0x157c2a88a92852f)) (q (w 0xa5c28288708ab7 0xf741ef881a852f 0x279237cc38d07c2 0x2bb449149e589b2) (w 0x68c1044a939226 0x20144bd818d15c7 0x10240618a75116e 0x13e45498837025a))) (q (q (w 0x1d6458b8297071a 0x13fc3fb84190d36 0x21ec13a87aa9527 0x1a6c3ac83d71132) (w 0x17e23d5c74f0832 0x20dc09483ff13c6 0x1b3c50288870f56 0xa5c1c6855709f2)) (q (w 0x13fc20c86cd162e 0x12d214bca930e9e 0xa5a3d5c43f0882 0x97415642978a0a) (w 0xa5e14b887084bb 0xa5a549c41b0d85 0x1d448d42978a0a 0x16ee20d85ba9237)))) (q (q (q (w 0x164c20dc41b0bed 0x21341ab890295db 0x140c14b490387c2 0x144426b88f8852f) (w 0x151a581c55f0aa2 0x208258bc483053e 0x10743054b1b816e 0x1fcc5884b1d852e)) (q (w 0x154441b83d707c6 0x136458e8a330f06 0x85a3f9cb150f2e 0x1e0c3f985010afa) (w 0xd2442642178f2e 0x1244426457d85f6 0x1d4c432884905f2 0x1fce41b83df0afa))) (q (q (w 0x2c1a20ec41d0c19 0x14043c14217842e 0x2c7e1348b1c9623 0x11842a88b218a22) (w 0x2c1c26c8b11160a 0xe345878797162a 0x1e0c27b8a33042e 0x2c360068b0c842f)) (q (w 0x10ac1ee83df0805 0x2c7c5814b23832a 0x1e5c5888b0508c2 0x2c34591838d161e) (w 0x28cc3c18617042e 0x10ba10bc78309ee 0x13f43c1442f9276 0x1d4c4244217842e)))))) (q (q (q (q (q (w 0x2c1a3a9c35106b2 0x15443aa859f10aa 0xe3410b83ff0aae 0x28cc3c18b0d0c2e) (w 0x67c0d18a908b3f 0xadc20e82a908fa 0x1364086813313b2 0x155c5838965082e)) (q (w 0x21341c6821707fe 0x21141858b0d0c2e 0x202422ca330f06 0x29d440281d7010e) (w 0xc2c18e8379108a 0xe343be884d0b3e 0x2c5458686171466 0x2c82040c783086a))) (q (q (w 0x15443aa8b0709b2 0x11845868617042e 0x2164583459f961e 0x288a30bcb1f0aa2) (w 0x68c24188458a7e 0x24ee5158b1c90b3 0x24ec30480710ab5 0xc741bc8b1f083a)) (q (w 0x167c30b84111466 0x14045828b0f08c2 0x1e5c58a87830102 0x2404587441d842e) (w 0x24ec42c86089277 0x2c7c30b8411083a 0x85c2cf831d06e6 0x118421a8b151466)))) (q (q (q (w 0x14045828081161e 0x85c21387970f06 0x1e0c27b878309fa 0x17fc405868c8103) (w 0x85e2ad80810252 0x10762af894f1525 0x34009801710d1 0x157c24c89de8ab7)) (q (w 0x18263868b088b3f 0x106c3e2841d0b3e 0x1fbc09685bb0252 0x2041f1829710da) (w 0x1076433855b109a 0x197a20dc9550835 0x20414b859f8256 0x157c4788aec8c2f))) (q (q (w 0x1f1414b886d04d2 0x10742ad8b131526 0x20220ec87110ce 0x197c2c941f383e6) (w 0x20414b855f0256 0x1e0e37b86030ab7 0x210c192847d1161 0x20414b807f043a)) (q (w 0x17244f185aa8f2f 0xf522abc557133e 0x202e040832501aa 0x21243cb870702f5) (w 0x155c28085510ea6 0x197c20e81f31626 0x4a409682970256 0x13f421583ff0102))))) (q (q (q (q (w 0x4a4096821682f7 0x1fc45881a30102 0xa5c040812b0cbe 0x89c17e880b0f62) (w 0xa5c32f812d02f6 0x1fdc21580810256 0x7cc58984fd0a02 0x4a45898783083a)) (q (w 0x5ee20e81f30102 0x1eac2df870d1539 0x5ec0ae815702b6 0xa5c095812d0cbe) (w 0x15f41e8417b8102 0x1f0436a4227883a 0x177c54e850104d6 0x56c37086730f56))) (q (q (w 0xf8c113815d02ae 0x5ee14b817b07ae 0x1b42113c14f159d 0x17e434d8b130ab6) (w 0x4a40bd84190eb2 0x156c2fc42fd8102 0x5ec20c80810252 0xfcc1de88f887a3)) (q (w 0x1d543af855f0256 0x1a6c3ac83d10e9e 0x154404082970eae 0x5ee17e817b0832) (w 0x4a420b84fd0cb1 0x5ec1ef80810856 0x4b42dd860910e2 0x250a17ec6170102)))) (q (q (q (w 0x11b415385130586 0xc3439e8aeb100a 0x10d41d780a10e26 0x197c20b83d509fa) (w 0x4a40968121023e 0xc74215821d06f2 0xa5c2af855107be 0x20409582fd0616)) (q (w 0x1c1c43c43af82f6 0xbf42a8831f043a 0x1d5c095887b04d6 0x1b3c0bd812d0b7a) (w 0x20414b8419075e 0xa1e143887887a3 0x82407a82c3054d 0x11b4430872b043a))) (q (q (w 0x1cf44fa8a75066a 0xa5c20c8113060a 0x21fa20ec081025a 0x246c20e85138e1a) (w 0xbf420b83d10a0e 0x5ec095887b04d6 0x4a436782970eae 0x10641d7812d0b7a)) (q (w 0x87414343d18102 0x16f41e8842b0666 0x21ec13582fd025a 0x1d5c0bd80810256) (w 0x10641d786cf052e 0x89e0a4822682f7 0x21c2143c65f05d5 0xebe0bd82fd89ee)))))))))) (q (q (w 0x12d40c681b115c5 0x1d3a0d8c4b90906 0x157c0d8848f0b26 0x17e414b8113025a) (w 0x144c20c80810252 0x169c40a85bd04ce 0x4b40bd841909ee 0xf46040812b0a7a)) (q (w 0x106409489550bf1 0x21ec14b875704ce 0x5ec1e881950256 0xd4c48c441d8102) (w 0x1b4428c84f50a82 0x1d6434d8851083a 0x10ac0ca83af0832 0xbdc17b07a2))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14942159955973048975366),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,810742502202146832),(19,69521130771167260737863874),(23,95663820357678),(32,114363102224523),(38,797222905616375946),(39,130302598029450),(45,122406174417886809864421391),(51,114363102011531),(52,842269348726972551),(64,1294431),(73,282270278373146871828672757766),(76,10603716638),(85,65289853400927223210492040),(94,117570471175457090184601610),(95,129755929501835),(97,14362820694),(98,68727597850653),(108,14564114495),(112,819754099772031030),(125,102265185861787),(126,1026937277300465858),(137,117660227911766),(139,34086941048846),(141,72846377841457033391915177),(156,80273610948643),(157,10846928735012546469894),(159,932341341543014539),(160,27112915043),(161,873790146729820294),(162,873792345753075846),(163,873796743799586950),(164,124804368777350),(165,14905419600110645796898),(166,873791246241448070),(167,873793445264703622),(168,873797843311214726),(175,107214464712872),(177,576527276918145079),(179,33853944681719847509622818),(186,119309226336310),(187,467997858884264306003884032134),(188,1035927981128999046),(189,1704031),(195,128104850071694),(204,1342097980676988938),(212,837765199746654346),(214,16616688737389691836617105506075492358),(216,8892393617298837430416),(218,1067478468093370536),(220,1085481323207401670),(223,932341339932188702),(225,68723436544031),(226,34760712756848120325087279),(233,33249260347934903093248014),(234,113263389532303),(236,1094478076094660755),(245,102816485294234),(246,8597119600884155211944),(249,13893132383),(263,13557440685),(265,11289668611578937106450),(266,3800470679781707800623),(267,8855274910682847109176),(268,1085497268072161425),(270,936862535235526815),(272,1094478076094898346),(273,6862900434533848842270),(274,109413622153383),(275,9298239983722609852550),(276,1089973376620331187),(277,1103514961828012178),(278,1089973376486105234),(286,1117025214175502509),(288,139104060121269),(290,9187568547375361794232),(292,75264524556531677361733805),(299,1040418383730794526),(302,842273747041992855),(322,14429921343),(323,9150404799263593185328),(324,846779546565165203),(326,139104060145821),(329,549472143847866410),(330,73450139567777776748970044),(331,1499231),(332,549471593488007194),(333,851278747542053002),(334,1135039062660751530),(341,1139547611097333961),(363,75264044950195160064000194),(364,3959676942),(369,8892357580805304238225),(382,16711794783),(385,1085494517279621265),(401,69823878775441777262977166),(403,1040445877024710791),(404,1035945575865450695),(405,1035941177416278150),(406,96768768655375),(407,68723637968952),(408,132506990485703),(411,1085481321395208337),(412,8855486620551492485288),(417,247613398214211335395356065798),(418,391845605254864921),(419,1486230763086635018),(422,113263389532298),(429,7600770212331275804806),(432,6752292044734167334958),(436,33249260460538089728892942),(450,8412670175645416308881),(453,102816082608270),(458,1026937277300359313),(461,96768768532615),(462,5132046388157954950503711359869073),(464,68724979916829),(468,9335079443521531822237),(470,133055269994707),(472,133055269986450),(474,103366643802266),(475,133055739748507),(476,76472675617400455199965240),(483,517970587902730319),(489,1049465169229701254),(492,1139544860908806301),(500,9187505488733100589209),(504,1026942225639678146),(512,1094492369409720377),(513,76473708765682323615711426),(514,53199193063047703353057306),(521,6973711533059362496566),(522,1022384193340588082),(523,138553297805468),(525,927827293534675000),(527,463918595744325646),(528,391847254522273806),(529,43433863667734),(535,7896026205551489114135),(536,3959676950),(537,124807925784691),(538,1859799),(539,136355079839911),(540,1121528813668868272),(541,37178785752499914044407826),(547,4058752127208774099023),(548,4058752127206894788655),(553,128106460790951),(556,1139544860908757149),(557,1040428282691272873),(562,66524144853009),(568,1117024664621465768),(569,1080992019110232245),(570,1117020816129196200),(571,1117024664621220008),(573,132506721845421),(582,96218408804491),(586,139102114128042),(590,563016480250617881),(591,1135039062660710570),(608,544965794837291033),(612,522480786143371314),(621,13724918087124272185396),(625,64684246680382504069873798),(629,247603725590029681966163705866),(630,1135043461982863540),(631,9150688575525389566132),(632,1135041812513923252),(647,927841586246377526),(650,5030636814202585928514251344511032),(664,103366643761299),(669,83020846137431),(690,563012083211026491),(695,1139543212379472041),(696,8486466158039661658246),(697,58639839069354977142194310),(698,14315123789751604543522),(699,15089887040847405711394),(700,14499591230488700059682),(701,932341340804661275),(702,1026940026482188491),(703,963869287847886934),(704,3219763),(705,12215107647),(707,1139544862318362829),(708,2711851),(709,711649014735487006),(710,16980418748),(711,1085494517682217105),(712,1035908187906162790),(713,68723637944349),(714,139102986543292),(715,50582501416991),(716,1089951383434608754),(717,1080944184179867760),(718,1026919683100868776),(719,136351656960057),(721,702641815480746012),(722,1116972981198831736),(723,2040035),(724,819738704729284624),(727,1859767),(728,517964540521439261),(733,113259362115600),(743,684627416971264024),(758,68723436617776),(771,47832447049754),(785,1090003616613032137),(786,63228093325386),(788,819735405792378934),(790,837749804301860922),(792,355818457503342609),(793,139104395952309),(794,927821796849270862),(796,1135006073687965820),(798,41377110013896601807282030685923639490),(800,4612235524110098858013),(802,1085489020191482032),(804,8389091376),(805,716150965162065966),(812,9335142504911968256201),(815,136351656902713),(834,9150548933144977547322),(892,626470506145563414439608836290),(893,131956832059503),(894,60480119693379),(895,132506722140365),(896,113813011112078),(897,131956831797359),(898,33247747651866065744683025),(899,70372502659089),(900,9297978736457355091994),(901,68727597391927),(902,62128782770193),(903,132502896615566),(904,12215238719),(905,8855220860889174884408),(906,51679127060494),(907,4722915984153504366654),(908,66524144877606),(909,1933507),(910,68916778559838786648817806),(911,33249260347934903160397866),(912,66528037232687),(913,1080949679992578107),(914,9298240001318688735419),(915,12483739711),(916,63227824889926),(917,8965991420966902775942),(918,968374535870169230),(919,1085497266528559277),(920,9335174030106943537182),(921,8892294512816187367510),(922,72846340956976084891861126),(923,129754184671371),(924,139104596893867),(925,9298001285247925452954),(926,139104396050640),(927,132506990739663),(928,139104396001482),(929,70372771102751),(930,963850593868234838),(931,932356186829086859),(932,70372771192880),(933,117654052954134),(934,16912957563),(936,1134987379708313724),(938,1139536064882999490),(941,16980418780),(942,596757225045801650684908077250),(944,1117010367546572857),(945,932341891634380959),(946,563016481592803357),(947,102816149790886),(948,842269348257251467),(949,1022377595532795974),(950,129755929600175),(951,932341340804694166),(952,8486322025257252348046),(953,136350046101534),(954,968388282987126926),(955,4501523519625499435034),(956,136353804197974),(957,549502383035179058),(958,132506319446221),(959,1035945575462789254),(960,131956831969391),(962,1040432130981970062),(963,1035941174596984862),(964,1089997560506671187),(965,138548934582331),(966,9335169527061703000269),(967,1035930179346415677),(968,1089973374874959933),(969,1135002774078464046),(970,810742502202212376),(972,783706608773414958),(973,1035945575864721494),(974,842269899086766219),(975,9150670557827942449320),(976,8486340030308973068315),(977,846779546565255338),(978,132505715417264),(979,13557538989),(980,1135039063399211180),(981,16175112400),(982,66524614721592),(983,517946946456313882),(984,1080959577744990264),(985,102265051635847),(986,833263249520951440),(987,770182610516664346),(988,968387732895285383),(989,131949046661206),(990,7651246166),(991,16913416315),(993,102816753819802),(994,136353267253343),(995,8929066404873044705419),(996,8892375592454631850127),(997,9298275992726473170974),(998,1094492364644991023),(999,752161617823416390),(1000,136354944974934),(1001,8053899350),(1002,16710942806),(1003,8053997654),(1004,136355750281302),(1005,7651115062),(1006,806178421851078678),(1007,936862532081139847),(1008,4612235524110098776114),(1009,4464503913093844484121),(1010,4501523500931586908186),(1011,97315369500732),(1012,103912439267384),(1013,8892393607397863047224),(1014,72541305209608672157089823),(1015,136349642858551),(1016,76473745654666871944446146),(1017,74962293173692212585300175),(1018,8892357580805304344770),(1019,16242229475),(1020,1089997565070631051),(1021,15167873163),(1022,932341341542989959),(1023,1049431081818857606),(1024,15167774859),(1025,8120623152),(1026,139104396001450),(1027,126457662529583),(1028,576494841123766301),(1030,102816149790862),(1031,132506722099376),(1032,47832447049757),(1033,139104597450972),(1035,136352528539703),(1036,4501523521823851372599),(1037,5132063720829625326867595944067266),(1038,1022417731398590602),(1039,563013182722654270),(1040,517946396499173398),(1041,139104060407989),(1042,130303873360014),(1043,103915594293390),(1044,6899902026121131114550),(1045,96218677321870),(1046,139102986395821),(1047,1085481323139809415),(1048,1085497268072218825),(1049,103912439267376),(1050,96218878623886),(1051,132505916866767),(1052,932332543839166510),(1053,131953073455153),(1054,131951059410991),(1055,932336942758183047),(1056,9297969755651815989363),(1057,936862535503962271),(1058,626469296887589799997283221660),(1059,1080963428250878096),(1060,74962293209726508034818248),(1061,139104395796656),(1062,1026940026482163906),(1063,851282596235452572),(1064,1121521666105114818),(1065,4612235524110098907218),(1066,71633577741666679998275676),(1067,1121528814205788361),(1069,7711671377345536802966),(1070,522480784532529207),(1071,76473745654662473696542925),(1073,113812541137055),(1074,132505044336838),(1077,1085492868750647490),(1078,113261912252470),(1079,113259898986520),(1080,14362984543),(1081,1094477526070542490),(1082,139104060383445),(1083,67623992090649),(1086,102816284008602),(1087,131955757547615),(1088,70372703993885),(1089,8254881848),(1090,423368603623178265),(1091,1035945575999725773),(1092,69521647307025671484145858),(1093,6715263390866586460175),(1094,6715398548333900587023),(1095,391847254522282009),(1096,810743601982406719),(1097,549501284328915006),(1098,1139547609687875765),(1099,423388947474243613),(1100,1026940025743884441),(1101,134702725243050),(1102,8929070911221921120426),(1103,114363102093451),(1104,9187564043776204415170),(1105,11678228543),(1106,139103389212877),(1107,797232803033186448),(1108,3468343704314898989073),(1109,117109666349102),(1110,544999334170386520),(1111,9335174030110903369933),(1112,8486322025257252274310),(1113,1049399193229869126),(1114,36573806464478319221088278),(1115,9335137996365880787138),(1116,846779546028318867),(1117,1139544862318100653),(1118,1085482419764977679),(1119,544997684231815238),(1120,139104597410005),(1121,932332544376094859),(1122,783675267658203182),(1123,139104530301141),(1124,102816283836555),(1125,576529479162904638),(1126,4612203994514325225534),(1127,576527829425578046),(1128,132505044336775),(1129,47832447049742),(1130,4722911482202070376473),(1131,68723436568605),(1132,70372435558425),(1133,391847254522306585),(1134,62126098341913),(1135,626470506182420868841535291536),(1136,6457126115808912064572),(1137,544983389170819097),(1138,563013181178634269),(1139,1022384193407967314),(1140,129757540491469),(1141,8486479672687237652682),(1142,1026942224498704541),(1143,4381495706021261461097490666356870),(1144,8412688189493700214941),(1145,7158129430352400441490),(1146,124258639757450),(1147,1121528812259319953),(1149,549502933931933783),(1150,544997683694346257),(1151,1139540462862213293),(1152,7583760431),(1153,626470808303195313005045358786),(1154,132506990485680),(1155,1017924578943811722),(1156,139104395796679),(1157,1139544312227061948),(1158,1089975025887764626),(1159,73146911988722182323912850),(1160,8929066404872709161106),(1161,139104395927753),(1162,569517707961641409315949715604),(1163,64383048328715367900954771),(1166,1085495067505434827),(1167,1040440927074992270),(1168,76473265980768111952462018),(1169,9335137994166119268546),(1170,47832715681823),(1171,1094477525197996179),(1172,936862535436583047),(1173,63227824889878),(1174,896312544523829383),(1175,8892398110452433166478),(1176,34086941073422),(1177,968388282986668167),(1178,70372771160089),(1179,1135011021960085660),(1180,1135011021960126620),(1182,873796744135131270),(1183,752135226322731030),(1184,7637740263871517638790),(1185,1026919682631098536),(1186,74961296842296063217352752),(1187,15235178663),(1188,15369633904),(1189,97315370016827),(1190,824246153117778006),(1192,1049465171377447046),(1193,1035947225669755014),(1195,1121528814205796553),(1196,15168282794),(1197,391843957598109727),(1198,7600896314770914394139),(1199,132506319167658),(1200,8855148785700199391258),(1201,138554572284028),(1202,9298131907231318900891),(1203,102266863288378),(1204,100616991817774),(1205,1089970077414260850),(1206,8412526042313250930856),(1207,837768498281513018),(1208,927840490828922958),(1209,846779545692659851),(1210,7158183480145401471146),(1211,7158183480145401471149),(1212,6973711525362110013470),(1213,1139547061408456877),(1214,9335169527061367193780),(1215,846779546699489450),(1216,12416393279),(1217,851276548451590279),(1218,4058747620859629396006),(1219,1026933977020448906),(1220,102816753819818),(1221,101716571013289),(1222,76473487157030168680571050),(1223,9335169526511208620205),(1224,139103389049005),(1225,139103388950701),(1226,842269349196808334),(1227,1117025214175510701),(1228,563016481660272696),(1229,8486430115490425069607),(1230,139104396050608),(1232,963870387493060671),(1233,1139547611231781052),(1234,1017926778034184330),(1235,126456051843135),(1236,124258371461295),(1237,8892141388779454971934),(1238,1017916331868340363),(1239,132506319184045),(1240,138549069307934),(1241,133051511169054),(1242,9335115476166841483452),(1243,1139547610761617589),(1244,549472143847800858),(1245,139104597450940),(1246,8892357585203820658882),(1247,113813010899089),(1248,9150422813659485626426),(1249,783709904019308590),(1250,83568655515672),(1251,9150548930945954291766),(1252,74959009283906837427200087),(1253,69520097334598938997153850),(1254,86869069840414),(1255,6899911046515867771027),(1256,56523739179598271273353350),(1257,52896666536813259746492494),(1258,117659958689855),(1259,70372704059421),(1260,563017031415988284),(1261,549502382296875034),(1262,78619242389533),(1263,8892393607397393285176),(1264,129757540368588),(1266,623978000606390906284755640412),(1267,1049465170437791912),(1268,114912791191690),(1269,1876174),(1270,16175112368),(1271,9298194954321929101383),(1272,69521130766643865874161798),(1273,9335137993064728445102),(1275,58639654547857848767987850),(1276,517961790869987354),(1277,103366643605651),(1278,936862533691826311),(1279,563016481592795165),(1280,4624869764775942602002249773301894),(1281,1116991675178483832),(1282,9298249001915302977622),(1283,711654513434615946),(1284,96768768712870),(1285,9335169527061702738093),(1286,1139543211641249949),(1287,131953677680751),(1288,8412710712440646025373),(1289,100616991866926),(1290,76171477310752275358351477),(1291,86871888846983),(1292,124806650757288),(1293,8412557571359201657000),(1294,1026919682631073959),(1295,1116978477884440669),(1296,1089956880120168541),(1297,7490224873471770607772),(1298,517962341498150937),(1299,873801694353686703),(1300,9298239980426826743983),(1302,544998782669103126),(1303,963853886832238615),(1304,86871888060443),(1306,963870386016215063),(1307,1035926881885814886),(1308,8928935786188119097391),(1309,9150620988537844391975),(1310,1085495067438088337),(1311,1134992876326314011),(1312,549472143847866394),(1313,4722875423716425531439),(1314,36573806464468972835561497),(1315,423364205576634385),(1316,1294399),(1317,9298240007367478976682),(1318,576527829895462971),(1319,16644964481),(1320,837755300987248698),(1321,423388947474243610),(1322,792729753027199111),(1323,11879292987),(1324,95667712679960),(1325,9597050911),(1326,7895918079570966880271),(1327,623994927707701334441653354552),(1328,932341891634380939),(1329,68915413320611903885770907),(1330,626470506071704371203474423965),(1331,8389091384),(1332,66524614680624),(1333,109409125204055),(1334,1139543211641364653),(1335,132505044361386),(1336,103908010033200),(1337,1049465169229701263),(1338,139104395854000),(1339,131955220668463),(1340,62126568177712),(1341,8412706208291061620930),(1342,576523981604765755),(1343,9187577559522083152025),(1344,1116992772810154000),(1345,74960116079538558355341359),(1346,8855256872091256086554),(1347,73148498516796158119698478),(1348,711654513434574991),(1349,1080949679992332315),(1350,8412557569709464420506),(1351,1135040161366630486),(1353,138552290541663),(1354,64684505060910222651138134),(1355,1117005969499996217),(1356,9150404814659709632569),(1357,70372771102767),(1358,1080962878159519856),(1359,1049464069583937707),(1360,102265185591326),(1361,138554706968699),(1362,8855274924977437933655),(1363,16241868923),(1364,133051108515864),(1365,102266796204086),(1366,8855473044873370263623),(1367,1135009369000501275),(1368,12281905238),(1369,124258371461259),(1370,8338775100862409982108),(1371,1035913683047768091),(1372,842273747444818089),(1373,7158178974346951868550),(1374,9297843626821280489496),(1375,1135033563760001135),(1376,8486150853280932290575),(1377,8707800065326412341423),(1378,1080990366889271354),(1379,1080966173405634672),(1380,1116994970424639603),(1381,68915671633582329186009230),(1382,1117024664419237999),(1384,66528037167129),(1385,72541157644677579078049839),(1386,1135039061385666699),(1387,8855473063568490938479),(1388,58639839069354975732777094),(1389,133054732394574),(1390,837749804301860987),(1391,842273747377537171),(1392,7932924206644854997131),(1394,136351925100664),(1395,9150427321111833264248),(1396,68311208714765065155330182),(1399,563017031415988283),(1400,1085468127255675049),(1401,1035941176476033082),(1402,549471592951029786),(1403,8486466158036507517062),(1404,851282596570955932),(1405,941364485930737802),(1406,132505043869835),(1407,576527275911225361),(1408,563017027590373402),(1409,9335043359742488207416),(1412,131955220676703),(1413,842270998598467723),(1417,9335079440773289672898),(1419,9335115475068671975579),(1420,13960339651),(1421,4243016880121228550169)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574920,get4 s2574920 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574920 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5ea0cac4f5004d 0x4ac0404353884e 0xf461d583d4875f 0x107607a80f70b35) (w 0xc52289c1a11161 0x208229ec6d90d4e 0x99c38645578176 0x9ac20d8a928ab7)) (q (w 0x204094829710da 0x51220dc86f0f8a 0xa5c48682ad034e 0xbf617e841a8b7f) (w 0xa5c27e84190225 0x168c20389e48837 0x18262cc85a50ea2 0xe3c1c68ad50f61))) (q (q (w 0xa5c32f817b05fa 0x204094841b0c12 0x1a2424e85de8c13 0x1ea224ec6e10dc6) (w 0xdac276848102b2 0x25404f83d50786 0x44c1c680ff023a 0x4a421382970832)) (q (w 0x27e0bd84290102 0x354276c07b0245 0xeac42d83d48c2f 0x20430b860901a2) (w 0xa5c20c811305fa 0x27a304c17b0852 0x106c17e86090ff6 0x27c24e8314813f)))) (q (q (q (w 0xe1c1c081f3086a 0x1064089817b05fa 0x106408984f7052e 0x3441e8409f852e) (w 0xa7440643d18102 0xdb4389841b8346 0x10d427b87250cbe 0xe0414b855f0aa2)) (q (w 0xbf40bd838d071e 0x156c2de409f813e 0x27c2ee866f10fe 0xbf41c7838d052e) (w 0x27e1d7841902f6 0xe4c17ec48f13c1 0x13dc3e288fd1612 0x21c404f817b086a))) (q (q (w 0x21bc040812d0b76 0x9a4581449d875e 0x1d543de87d708c2 0x1a6c363866f10fe) (w 0x27c14b84bf09fa 0x5ec24e8387071a 0xe3410b45bb8832 0x4a40bd849d071e)) (q (w 0x13dc14b865f0102 0x2c5c04f4217875e 0xdac1dc83d48c13 0x3f42af85510912) (w 0x13dc48182970cbe 0x1d6c0bd811d075e 0x127404f84350102 0x11f43dc8144823b))))) (q (q (q (q (w 0x47c07a8609023a 0x127421a80810ff6 0x16fc1b583d0823b 0x10d40bd82a90912) (w 0xebe040849d0c2e 0x514068885b07a1 0x47430b83af034e 0x20448180fd042e)) (q (w 0x1d6c2dd849d02f6 0x12740f9809f06a6 0x21fc2ad866e813f 0x5ec1c785bd071a) (w 0x4ac2ee8297093a 0x20620c809f0102 0x20444b409f8ac2 0x5ee0408564823b))) (q (q (w 0x12e20f9c0b70861 0xd54322421794ae 0xd541ac8848852f 0xd560408a4c86a7) (w 0xfe21acc1fd0b81 0x15ac36043af8102 0x45604081148773 0x1bda1e8c3df0ea9)) (q (w 0x22121fcc5670ad6 0x180c30f867b01d2 0x16ca20cc0810bce 0x23ca24ec5c102ca) (w 0x154607980f1028a 0x11da1fbc08107ed 0x3c40a44187830e 0x159c4b1447781e6)))) (q (q (q (w 0x157e0d081448ab7 0xb9c0f482af12e9 0x1b940b286768ac3 0x16ee02b85b48acb) (w 0xbaa2dfc063022d 0x123c4da45618ac2 0x20408c458d8b1a 0xf2604083c88233)) (q (w 0xf321fdc08107f5 0x2041e743cd8102 0xf2e04083ca879f 0xd921fec08107f9) (w 0x2041b343658102 0xd8e040836286cf 0x207a2eec0810e29 0x20453e46098102))) (q (q (w 0xbe040802e8c8b 0x232a386c08114a5 0x20446647138102 0x1c960408a468e2b) (w 0x224a3a7c0811151 0x20438b47538102 0x1d5e04087768e2f 0x79a040c0810e95)) (q (w 0x87c12c81470046 0x1d541cc82aa8e97 0x2142155c6ab0dba 0x159c37a475990be) (w 0xfac41b82ab0ebf 0x214428d891c8eef 0x1d543af4783871a 0x1ddc0138783106e)))))) (q (q (q (q (q (w 0x1aac36e84f709ea 0xaac2154777871a 0x1aac58942ab87d6 0x154c44747978dba) (w 0x1d543ac87968f53 0x1d7c35586dd0556 0x1b9c20f87d68557 0x4a430e805709ea)) (q (w 0xdf43bb86bf0a12 0xba3acc39f0b8a 0x107c02880591596 0x8fc4b582cb0306) (w 0x1514257849b0a42 0x14242a987d70a82 0x1b9c1be86bf0dba 0x1ddc3aa84e509ea))) (q (q (w 0xf941cf85c50732 0x1d6435586dd10d6 0x39c08b41838556 0x60e0c1875e8557) (w 0x107e51a842f0c15 0xf2a217c5670da1 0x159c33e44af883e 0x1d7e2b385e88eb3)) (q (w 0x21aa3bbc5670dd5 0x1b8a3cbc2ff087a 0x159c35946e38ace 0x1ee6203811c8f63) (w 0x1b0a3e0c0bb0799 0x83c25c47c58ace 0x159c31047d78926 0x205627981829017)))) (q (q (q (w 0x17f430c83450d15 0x940bc481f8bc2 0xc6c3e0485983c6 0x2186450852090b7) (w 0x219e0ef8a7303c5 0x16f2434c34107ed 0x298c546486d94ba 0x21c647286ca90df)) (q (w 0x1d0a43cc1a31569 0xe4c457487b83fa 0x22162c9860090ff 0x6b2449c7070cc1) (w 0x23c01c801d02fa 0x46408b81d1039e 0x7617582e9046a 0x27a047c49b0e5d))) (q (q (w 0x3dc464417d8956 0x8d61ab8486835b 0x1d4a1abc4a3013d 0x2404376472f85a6) (w 0x225e56886f28ea7 0x1794157827505c9 0xf941f385450de6 0xeec169856d03e2)) (q (w 0x204c37648a1877a 0x22861dd83bd1142 0x1fda454c34f15f5 0xb0c4f0896b0ade) (w 0xe5c4da8391057e 0x1bb42478a751096 0x7a40f781f10b8a 0x2a9c3df86ab0dba))))) (q (q (q (q (w 0x22be27a86f2872f 0x1cba464c5010d99 0x27c40f3472f894a 0x140c12f80d313ee) (w 0x232e1be836284bf 0x51a466c16f0715 0xf3a472c7fd00ee 0x95415648f9874a)) (q (w 0x77649c81dc84ab 0xfda47ec1a31161 0x265400843f7874a 0xab2481c1a11056) (w 0x2ec51649199436 0x2b640bb873a9237 0x2bc051491d843e 0x5bc4e840a3875a))) (q (q (w 0xeb62138378815f 0x24ee192811f06f1 0x27a4a7c4351349 0x119c40d49558a52) (w 0xc2418783930dfe 0x46e08d88b692c7 0xba4cfc7310c3d 0x1ec43c149d18406)) (q (w 0x6541fc855b0dc6 0x21441c983eb07c2 0x156c37183f90f62 0xf5c3948814832b) (w 0x156c1fc83e1085e 0x6541f0842f13de 0x159c1fc84f507f2 0x6242788860832b)))) (q (q (q (w 0x75c45344f182aa 0xddc24480870acf 0x15341d283ff10d2 0x1fdc40787b109e2) (w 0x12fc371883709ea 0x6541c683f9102a 0xd041fb44f18ab6 0x13d42788469004e)) (q (w 0x15341c6883707fe 0xfe42ad88150f62 0xd320cac42f032a 0x4ac40543f786a2) (w 0xf3c05d80c70ebe 0x1ddc18d84f90eb2 0xe940ca87c509ea 0xfe42ad8815085e))) (q (q (w 0x10be0728298832b 0x46008800b1401 0x154c3a744f18e1e 0x22c01e804e8ab7) (w 0x13dc0ca403d86ee 0x159c241404f87f2 0xde4247811b1096 0x10242068755063a)) (q (w 0x1eac58c86f9106e 0x140427b8a4f071a 0x1fda045c04f086a 0x824402808f1216) (w 0x199a0cac04f114e 0x165c1fcc6911006 0x16bc2668543057e 0x1dcc40287f71432))))))) (q (q (q (q (q (q (w 0x6544c7821d03ae 0x11b448281e907fe 0x21941bc8341096a 0x20dc3aa88310662) (w 0x293c1c687ab1632 0x15ac3484195809e 0x165e2b586f28acf 0xe8e1d183a509aa)) (q (w 0x13c527848f0329 0x13562b6853c832b 0x1b2a371c56d0dd9 0x1a32387c56d074a) (w 0x1a32386c56d0e1a 0x15b438685ff01d6 0x10441ff88430682 0x15b4552470d809e))) (q (q (w 0x1c360d180c30e1a 0x19da394c0bb079d 0x20f42b686e50e3e 0x13d427c870d005e) (w 0x22c2a9854f0856 0x1c7a386c197032a 0x154c2a7802f1076 0x8fc19c85208e3f)) (q (w 0x1c7c0d182cb02aa 0x13e427a86770dca 0x13c39c8197032a 0x2494346471f8ada) (w 0x4a4162861b0e73 0x15b4365871f0cee 0x13e42a0847d0116 0x13c27284090a8a)))) (q (q (q (w 0x1c341c3838109aa 0x1fd431e470d832a 0x1d54409463d90ae 0x215c31e84e50e3f) (w 0x123c38d808b032a 0x1eaa3acc04f0e1a 0x1c343ac875f871a 0x1d6642c81de8e1b)) (q (w 0x65402785a71009 0x169c24147778e1a 0x65438684970f07 0x15b454e47b1809e) (w 0x19dc42e868c8f8b 0x13e412284d7113a 0x1b2c29e846f0a42 0x1c343d887c50ada))) (q (q (w 0x13cc371840d0812 0x1ddc215804f032a 0x21a419c42458116 0x554273852109ea) (w 0x13cc371870f048a 0xffc0ca808b0a9a 0x9163bb804f0856 0xa9437185b10d19)) (q (w 0x65411c823f09e6 0x1b2c12283ff0e1a 0x10442b685ff0116 0x8e63bb804f0856) (w 0xc5c371870f079d 0x178c19f84f30176 0x9fc0c781910cee 0x14f411c8a9d04f6))))) (q (q (q (q (w 0x654045856d0d96 0x1ddc215840d0812 0x6520c7c245009e 0x204430d423989f2) (w 0x4ac075896084ff 0x263433b82810d1a 0x56402784f909e6 0x15b436585ff02a6)) (q (w 0x10ac2088245031e 0x1c340ca808b009e 0x1d8c41d418f8eee 0x1514538824583d2) (w 0x654272870d0aa6 0x4ac2f182670812 0xe1c1c084d5009e 0x1ddc2b68677031e))) (q (q (w 0xce61a089da8503 0x8e433b828104fd 0x15b404586cb0bfe 0xb1439c42398eee) (w 0x13c27c85450cee 0x8e4094861b0ada 0x1394045856d0d96 0x13540278409032a)) (q (w 0x1ddc0c783870702 0x2b605683c2831f 0x293a0cac27d0a41 0x15ac501423987d6) (w 0x13c489823884fb 0x15ac2d24239831e 0xa062b585e684ff 0x151416280c30842)))) (q (q (q (w 0xc5444c83bd026e 0x1dc03a88df0ee6 0x1440c7808b0aa6 0x8e40278b190eaa) (w 0x19ea03ac38d0ebe 0x13ec28186f3144a 0x15ac1eb83e70bce 0x4c402684b8867f)) (q (w 0xc541f9849906ba 0xcfc367404d8eaa 0x63c03a804d0ad6 0x2c641bb808b004e) (w 0xe343af8239009e 0x9c43f8314809b 0x1341c683e51632 0x22c0c782390ebe))) (q (q (w 0xe0426a404d809e 0x8e41f288eb00eb 0x134527818f0116 0x1360268a4f09ea) (w 0x248c26a83e5149d 0x8e40c7804f0692 0x1b84026c04d05f6 0x2524026408b8ad6)) (q (w 0xe3403a404d8ada 0x8e40c783e5009a 0x15ac301404d8116 0x22e27d859680eb) (w 0x186a0c7c56d0bfd 0x15b42f142398ada 0xd762b686ca867f 0xcfc07483818f52)))))) (q (q (q (q (q (w 0x214443f818f0472 0x4b4215804f07c2 0x2c6402681350266 0xfcc04383228843) (w 0xc2418784990972 0x11be41889208647 0xccc26ac0870e39 0xa02181c3150606)) (q (w 0x30c2b380ed0f52 0xc0c1de8545057e 0x2134237849b04fa 0x293c3b9858f0646) (w 0x13c3ad8b190842 0x13409a812d0856 0x2c6418789228607 0x10ac527804f0eb6))) (q (q (w 0xccc26a87a48647 0x2c6437c832307e6 0x10ac027875b149e 0xc0e181804d026a) (w 0xc8e42f8b1910a1 0x8e419f88db06b9 0xc0c1f08323031e 0x10ac0968133026a)) (q (w 0x13c3ad804d0aa6 0xc8e1c7804c8607 0x12e4198808706f1 0x2c643aa848f0667) (w 0xc8c181804d0ebe 0xe0419f43bd809e 0xef427b8a4e867f 0x4b411c80e9067e)))) (q (q (q (w 0x10441de818f026a 0xc8c026804f0606 0x1a5c42883b8809b 0x60c2cb418f809a) (w 0x1ba435188508307 0x5c13f43038ad6 0x19ea13fc00d0026 0xc8e2b585e70176)) (q (w 0xc0c18d833f879a 0xf9c1eb84fb09fe 0x1de4189830f031e 0xc8a1c0c3e507ba) (w 0xf9c191c92b0a06 0x1de40c783c70606 0xe040c183d707ba 0x63e187831307ca))) (q (q (w 0x1de21c0c2b50f5d 0xf5c4268303078e 0xef613f804d0772 0x5740ab815b04f9) (w 0x11be206878c8843 0x1de226ac56b0cf5 0xef442688990646 0x13c13f842108de)) (q (w 0x1c7a0c1c18307ae 0x1cf438d843f0a3e 0xfac214804f091e 0x111440d41838306) (w 0x108413f818f009e 0x10a40c184bf102a 0x15ac374418f8676 0x119c047827c8647))))) (q (q (q (q (w 0x2054214818f0646 0x60c2a38823097e 0x28ec0e8418f809e 0x10a40c784b483a3) (w 0x216c27d8302831f 0x135402683b907ae 0x9fc210884d0ef2 0x179c0c184bf102a)) (q (w 0x205413f84211132 0x126427f8183097e 0x15ac0c1804f031e 0xc0e27d8182831f) (w 0xcfe3bc84ff067d 0xcfa1dec5390969 0x1de418183230636 0x63c3aa83d107da))) (q (q (w 0x20541dc827f0842 0x1340278183097e 0x15b4372418387ae 0x60c27a8a4e831f) (w 0xf1c27986e28607 0xd741eb8303031e 0xc0e0c18a4f07c2 0xcfe026856d0d79)) (q (w 0x19da0c1c1830606 0xc6c2b684f90e52 0xd741d284f5031e 0x293c27986e309ee) (w 0x4c43f68238831f 0x63c2f1812b026a 0xbf20c7c56d0aa6 0x13c27b843508de)))) (q (q (q (w 0x8e625f818f009a 0x120417e834f0361 0x169c026804f091e 0x8e43bc80c3025a) (w 0x26f211cc3a5031e 0x139428b886b077a 0x8ec3b583a28607 0x263c13e84e10a86)) (q (w 0x117c2368449005e 0xc6c27f84b509aa 0x13f441887790646 0x231c43589bd0eaa) (w 0x9fc2cb85530a9e 0x205402781830842 0x13c247818f0472 0x123c0c74239831e))) (q (q (w 0x1394460423b809e 0x110c38d89bc84fb 0xbf21aec27d0a82 0x205425f87f7009a) (w 0x63c11d835d081a 0x8ee27a804f0306 0xe8e3aa84270cb1 0x63c210827f009a)) (q (w 0x204c11d84bf009e 0xbf21dec04f031e 0x8e4026854d11ce 0x63c11d84bf08de) (w 0x8e61de84d7009e 0x1de2045c23b0116 0xbf427e842d088e 0x26f445b840d08be)))))))) (q (q (q (q (q (q (q (w 0x22c191848f118e 0x1342a782390b2e 0x63c11d842104fe 0x171a045c04f0306) (w 0x1dcc215839f0ab6 0x8e60c781830116 0x13c11c84110831 0x1dcc26a8281016e)) (q (w 0x24c211cc56b0116 0x22c3b980570aa6 0x15ac2e381310c06 0x3a4301423b826a) (w 0x8ec282823884ff 0x8ee2b585c68473 0x2e4140813100e9 0x1dcc2a981191262))) (q (q (w 0x1d611c87790116 0x8ec1cf820514e9 0x1d40318057005e 0x63c02785530ee6) (w 0x11a425d40758116 0x8e61be83648117 0x278211dc48f06b9 0x10fc39e42818f2e)) (q (w 0xc8c4ab83148647 0x1034204871b0502 0x63c03a848f0476 0x1d6027804d0306) (w 0x1a5c35c87f10771 0x60c03a833f009a 0x205425f83a3009e 0xcfc35c86970772)))) (q (q (q (w 0x1360268075009e 0x27a027c055022d 0x18943474075809a 0x1dbc398841f0862) (w 0x254401589150f66 0x30c4f981d706f2 0x20141e08943136e 0xffc1d4808f062a)) (q (w 0x15042a1834106a2 0x145c28e84b1004e 0x13cc3d5846908d6 0x13dc53a85a709f2) (w 0x60e58c84f50e7a 0x60a0c7c04d05cd 0x1c6c4da4183871a 0x1c44017423b891e))) (q (q (w 0x12041a789e08503 0x201c4d786548647 0xd760ff8976867f 0x13e433682d1013d) (w 0x204a1dcc04d0306 0xef6247848107ee 0x25c423582031339 0x20140d283bd09ce)) (q (w 0x201c32a85a7067e 0xcfe27a81830772 0xcfc0c184f315b5 0xcfe169809e8307) (w 0x15821dcc5250dd5 0x63423843bd8346 0xd1c2c481988783 0xd1e1c884b88333))))) (q (q (q (q (w 0xba1e8c4ff0801 0x10660268707077a 0x116c227847b0afd 0x10860d1873303be) (w 0x45a0bec17d0d69 0xb0454a442980a2 0x13cc3b08900888f 0x195c39785290d9a)) (q (w 0x119e20f85dc8893 0x144223dc9550d99 0xbac0fd81f70876 0x24427986cf08c2) (w 0x92c12786c90d9a 0xa2c36484a1013e 0x19bc36684fb07a2 0x2464ea804d0226))) (q (q (w 0x9a43e984a112a9 0x7de02689d50cde 0x10ac2a284e501f9 0x2460fb809083f7) (w 0xef20fbc1730ff9 0x1344ea80910d36 0x2272048c1130892 0x13444a84f31066)) (q (w 0x68c0ef81e913aa 0x112404881610226 0x12b42d3829c8497 0x58408981a303be) (w 0x26921e8c4490122 0x14fc298874500fa 0xe2c0d18483135a 0x11241e8824b0b4e)))) (q (q (q (w 0x24604881610226 0x275404887610779 0x1a6c0898449009a 0xafc44d85428123) (w 0xf460d188048497 0x10ee04886cb0226 0x2512224c4450fa5 0x2662230c1e913aa)) (q (w 0x1356284845f0ec2 0x203428bc80115f5 0x120c4ac84890966 0x1424230451d8346) (w 0x147425d44618ac6 0x1b2c089846109aa 0x7a440144618122 0x281423044d58cde))) (q (q (w 0x10ee21d86d10892 0x112621d85090a0d 0x262444d84b110c1 0x1ccc363869b0906) (w 0x118636786cb0346 0xd0435a879b06c9 0x144244837d06da 0x1b2c43381e30976)) (q (w 0x44c23081a30122 0x10ee224843b0122 0x2762224c4d50d9d 0x111c2fc8461880e) (w 0x28142248975055e 0x55434d86d1151e 0x1fdc21084f50d9e 0x10ec0d180910d96)))))) (q (q (q (q (q (w 0x123c12544498226 0x1fdc21081a30892 0x24436581130876 0xb8c104884a8843) (w 0x139c3b087eb136a 0x2684363869b0afe 0x150c2a383bf009a 0xafc04886cb091e)) (q (w 0x1eb221dc1130afe 0x11942de444984d2 0x195c4d0817c89ab 0x244365838d0842) (w 0x11ea0bec6cd0a52 0x2512273c4211342 0x1b2427a84211342 0x12ec0f484e70952))) (q (q (w 0x108432b80910d96 0x123c52f44e782fa 0x10844d087610fd6 0x118c367845f02fa) (w 0x5f604886cb09ce 0x5f436484a908f5 0x13421086571342 0x13843998a2682fb)) (q (w 0x44c0be89bb0d36 0x5f2210c0910d96 0xabc4ea804d052a 0x1352210c421052b) (w 0x1b1c34d87eb05c6 0x7a417184ba88c7 0x11b423282eb0b7a 0x1d842318499062a)))) (q (q (q (w 0x1a6c26e84df0d9e 0x24436586c70cde 0x195c4ea804d02fa 0x1fa44dd42e38842) (w 0x244365804d13aa 0x5f42bf82e30802 0xb8c0aa843a85c7 0x1d8423142e38842)) (q (w 0x268c26f86570d9e 0xb0c24d88bb06ba 0x1b2c337869b05c6 0x134089817d0122) (w 0x1f34389409193aa 0x244368804d02fa 0x289c017409193aa 0xa54089869b0122))) (q (q (w 0x13cc0be409193aa 0x275404881e9128a 0xaf44b64091809a 0xcc43aa41138582) (w 0xa5627d87be82fb 0x15642a685a71505 0x11e4125889d055e 0x2a9c2d7837308fe)) (q (w 0xb8e27d8455052a 0x153422b87e70ecd 0x92c44e82af0ab2 0x16bc1b9847f08f2) (w 0x13ec22a8295154e 0x4d432f82e686bb 0x15341ae802f05c6 0x22742d382af0ab2))))) (q (q (q (q (w 0xdcc23f84790496 0x115414a8aa70b5e 0xa449e429589f6 0xde2171c38b10fa) (w 0x213441b435d83ae 0x1f1c27d87708803 0x1dbc17184218342 0x10ee03f866b1052)) (q (w 0x1fc3b7866b05c5 0x118e026828685c7 0x17c413e87b90cf9 0x19cc231812901fa) (w 0x11f416781e90cd6 0xdec1a082e30cce 0xac1cd89fd0ffa 0x1fc3b7883f0192))) (q (q (w 0x4a407f40c9800e 0x324004800701ff 0xa9213ec07f0716 0x209c44e841b09a6) (w 0xe341058159105a 0x68c4068089084e 0x9f4016821d02d6 0x2400380ff00fe)) (q (w 0x247c45840c98192 0x22410540ff80fe 0x120c25988251056 0x8740f388b108ae) (w 0x32403f80ff0ec6 0x17c40758af484fb 0x9f40cb8aab0252 0x326064843b0cce)))) (q (q (q (w 0x20ac0bc845711e9 0x202213ec0c903ce 0xb8e026812b0cbe 0xad407587b704f9) (w 0x9f600786671556 0x13d433c8a2d0cf5 0xe6e04885d309f6 0xf3604889c70799)) (q (w 0xf3427988f90cf1 0xe6e1cd86750636 0x48c05880d10122 0x19b413e88290256) (w 0x65c458427d8192 0xad455580eb1372 0x115c3fd43cd8cce 0x1404271804503ce))) (q (q (w 0xf3613e8629079a 0xf3441484210ed1 0x19b213ec27d0c52 0x35404880b10736) (w 0x9f406481230256 0x3543d9827c81ab 0x261404840d58be2 0x129c4d2842d086a)) (q (w 0x19b40b081730cea 0x9f406a838b000e 0x19d206ac5f10192 0x47c06a427d919e) (w 0x19d425386448737 0x19e427982e2879b 0xf36167804d079a 0x19b41e684f505c5))))))) (q (q (q (q (q (q (w 0x140413e42e3859e 0x1cd213ec0c90cda 0xcac19a86770616 0xbb41ea81e903fa) (w 0xaa415682af0142 0x68c33340a18a02 0x28406485f105c6 0x1cc314827d01b2)) (q (w 0x199c026812100f2 0x1b42d9839b05c6 0x13dc32f85f101aa 0x1f6c29480c90256) (w 0x68c493406d878a 0x36629486790143 0x8341d284151349 0x364036809110fa))) (q (q (w 0xe6c2f882e30cce 0x35403980790c52 0x199c05086790192 0x1e4314839b05c6) (w 0x3242f880d500e6 0x123c3b6406d8252 0xffc54583fa8143 0x8843fc859a8193)) (q (w 0x1a9c2b981710a62 0x2a7206ac1a302de 0x5a406a82bf0586 0x21f414f849e81ab) (w 0x5a436c8a1b0b5e 0x277441340d581aa 0x186c52482c10bfe 0x48606a816f083a)))) (q (q (q (w 0x48443987f70905 0x5c406a81bd0366 0x5bc353857281ab 0x96c152412181aa) (w 0xa92110c0d50336 0x68c144425b808a 0x88450d825b0b36 0x48406a81690db2)) (q (w 0x1fdc4d640d582de 0x48606a84ff0a06 0x77c4c581b71539 0x1e41c54221847e) (w 0x9f64bf826084b7 0x186c35e86fb06d1 0x14403c807d0682 0x1b941c581a30912))) (q (q (w 0x140c28286cb0fee 0x87c2cd80d509fe 0x88413e41218242 0x68c06a812104c2) (w 0x9dc13c8a9c81ab 0x166c20e8b0a8243 0x88606a80cf01a6 0x39430d8a490229)) (q (w 0x3540588221055a 0x1343a1861a8443 0x77c3a581e900e6 0xabc110825903ce) (w 0x1d2a110c0d50d4e 0xaa412c81e7007e 0x3543538221054a 0x9a434840d58346))))) (q (q (q (q (w 0x9de07483fa8443 0x9e633c88d30c39 0x243a13ec0ed0d19 0x1e7a144c1ad034e) (w 0x116a171c1530936 0xf6c3e042ed8406 0xda649181828657 0x22ba1cdc4910c79)) (q (w 0x31c46443cd84d2 0xd2c0d28488882b 0x11961e682e68837 0xf3a1e6c3cd05d5) (w 0x1aac1d1446d818e 0xb7404c44798dba 0x11fe3c882e888f7 0x1fdc25088050dd9))) (q (q (w 0x5c433c44998dce 0x29d40c6873c82e3 0x120c29f8530893f 0xc8418f85990fee) (w 0x2b6c1ca837900ce 0x14402a80630b8a 0x1d542048197154e 0x24c436e86ab0f7e)) (q (w 0x1efc20886010ab2 0x188c40240678a52 0x1aac3aa8409116e 0xabc2ca431f8dba) (w 0xe5c45082e9062a 0x1b743df85590a9a 0x1b743aa842b0d56 0x225a1cac7bf0d56)))) (q (q (q (w 0x1bb41f68aa907d6 0x198226ac7bf1226 0x2aa413a84d5077a 0x15341f583ed0de6) (w 0x13563558aa70ab2 0x153433c82670779 0x137655386ab0ab2 0xf6c13a85150dd9)) (q (w 0x16bc3ed86f307a2 0x1374123850309f2 0x13763df8aa70a9a 0x120c09888450855) (w 0x137e09580fd0912 0x1c12271c12b1471 0x19e2aa855900ce 0x68c26f82950fed))) (q (q (w 0x10ac0fe80670cc2 0x2a9c09580fd1366 0xc2436e88990616 0x1efc09a85c50d56) (w 0x18c456d40678dda 0x1cf214ac5590b8a 0xf461e887f7089a 0x125403388991625)) (q (w 0x4d40988601052a 0xf440d186ab0dba 0x82a033caa70f7e 0x13541ca43d19056) (w 0x19e427c86f2872b 0x240446e84d584ea 0x127c4538a7489bf 0x4c427144e7863e)))))) (q (q (q (q (q (w 0x137c55444e3826a 0x8ea26fc6ed09c6 0x15642a683991066 0xe5e3df83970dba) (w 0x1d5423c833309cd 0x123c1cb83950856 0x1efc35586dd09be 0x11543a343958382)) (q (w 0x3e451182950fee 0x14c41da89b310f2 0xa563008aa70346 0x20ac4a389930415) (w 0xe5e0d1811f0716 0xa5409884dd1551 0xa941da87bf072e 0x19840d186ab144e))) (q (q (w 0x151a14acaa7072a 0x1fda18fc48f063e 0x21c43c838b08ae 0xc7c14a812d0266) (w 0x19840d186ab144e 0xa563df8aa7072a 0x2aa455c89350cf1 0x19842a681350402)) (q (w 0xb0c4b582af072a 0x2a9c3df8295057e 0x256428b8488863f 0x68c406845b0fee) (w 0x26cc09b80670fce 0xe5433085590a9a 0xb0c4b582c5055e 0x2a9c3df8295057e)))) (q (q (q (w 0x21dc06c4067863e 0x1fc08f814d130e 0x20ac554807300f2 0xb0c4b580670256) (w 0x1b7414a82af057e 0xe5433081a30d56 0xe2a033caa70f7e 0x3660d181e30302)) (q (w 0x19a0a6c84b0475 0x27454440678a52 0xc7e02188a8852b 0x100a1cac1e90add) (w 0x25ca1cbc3e707da 0x27ec09143e7834e 0x11562b6887a87db 0x27a23cc1ff0b39))) (q (q (w 0x1c0c04f44dd80ce 0x17a429185e489bf 0x139e18d88f889c7 0x8d2284c04d09b9) (w 0x24ac32b4235869e 0x13419f434f8cc2 0x145615d85aa867f 0x1a5a28bc1a30905)) (q (w 0xd044fc451d9632 0x222228fc0e506ee 0x195a294c0fd1252 0x20e43cc893b0a3e) (w 0x3f433080f701ea 0x196c32985531156 0xd3a28fc2cf0c9e 0x13e432b866307b6))))) (q (q (q (q (w 0x20e4091872d0162 0x1744153834f843e 0x147c167864f0256 0xb3c1a7864e8a73) (w 0xdd418b88f8869f 0x48c05883610092 0x28a024c6570cc2 0x124325883906c2)) (q (w 0xb141a78505055a 0x3f428f8539057e 0x154c09588ab0ba2 0x193c329865b0caa) (w 0x195a024c4ff059e 0x101c2ac85050eae 0x17bc27f86610cca 0x193c32680e501de))) (q (q (w 0x14ea051c099059e 0x193406b86571386 0x1cea07ec64d12d2 0x2b6410f81771146) (w 0x230c091807b1072 0x194c167864f01fa 0x247441c40fd8c9a 0x32c461812300f6)) (q (w 0x12405180fd024a 0x193c32686550ca6 0xb4c1688099059e 0xb4403680988093) (w 0x2bc1c540a38092 0x218c06b825e81fb 0x1fc07e40d780fe 0x4a43d9876e824b)))) (q (q (q (w 0x30c19c857084bf 0x140c12f834f8a0a 0xb3c09284ff0d1e 0x1dbc072807f0ab2) (w 0x68412e412581ae 0x494051425f81ee 0x2bda092c0490132 0x12cc1054361800e)) (q (w 0x1143c28af686eb 0xb3c07e8682808b 0x49404c80490146 0x87c43e80488a3f) (w 0xb3c092868301ea 0x1e431a80990146 0x12404c81250a3e 0x1a0c02480990ed2))) (q (q (w 0x18d228fc2cf024a 0x147c06980cf04be 0x12405181250d06 0x2922024c2cf0132) (w 0xdea024c049021e 0x263204cc2f905f6 0xb0c4b540a382b2 0x97e23584ba824b)) (q (w 0x1bfa0dac4410369 0x67c4af446b861e 0x10e618684388a3f 0xaaa29cc2d5111d) (w 0x1eac42442ab859e 0x150658c80268a77 0x1222a2c8c5005d 0xb7c0e7454d916a))))))))) (q (q (q (q (q (q (q (q (w 0x15661c687f285bf 0x4520e9c4a903a5 0xc241a942dd85ba 0x46e0ab811a86a7) (w 0x422adc31112c5 0x4f4275401182be 0x57e1f78396827b 0xcca022c03f0089)) (q (w 0x3dc48143338722 0xa260078288872f 0x721f7c00d0a51 0x15ac04f42d585aa) (w 0x14a602682e889d7 0x1c5a2b3c5230fc1 0xb6c0e9456b8ad2 0xd4e188835283a7))) (q (q (w 0x112183c3070ab5 0x1cc1cb4045800e 0x156e03e8a54872f 0x28622b8c6070cf5) (w 0x182a2bfc2c3057e 0x7f453c458984d2 0xcb60f4832c8b1f 0x159e30f83a50acd)) (q (w 0x16564d2880101b1 0xc8c25c8a9f0969 0x1a422cbc9590922 0x1a0a2d8c5d504ea) (w 0x1d62311c61301da 0x3c041419d833a 0x162430f46258012 0x88611086668c7b)))) (q (q (q (w 0x192e33b82690ddd 0x63a2cbc59705f9 0x7cc346464f9492 0x17cc15d869283e7) (w 0x138422c46538f16 0x11e6101847888b3 0x195636084a70dd1 0x79a32dc4fd00cd)) (q (w 0x11f40f0466591ca 0xcd423a8849031a 0x1440e9418d886e 0x12040da8488886f) (w 0x14ec1ef842a836b 0x19be535837888eb 0xe2c07a802d13a5 0x1a9e51086f48d47))) (q (q (w 0x19e235acaad0d79 0x1aaa363c6670a56 0x1d72371c6810a56 0x17521ddc3bb07e2) (w 0x97a1f8c5e90a4e 0x13cc033425f8406 0x4f237fcae50df3 0x290414980390356)) (q (w 0xa4e0b981e68073 0xba382c21111ad 0x1404048470d8e5e 0xd6625083588e1f) (w 0xad43c784a10bfd 0x128436a471d958a 0x10243aa853d0dab 0x178238fc781081a))))) (q (q (q (q (w 0x18642fe86c911b6 0x32430d47298aba 0xc7409687290942 0x26fc09a83790682) (w 0x1c0c2aa841100e2 0x1cb637d871f070e 0x3262aa84110191 0x1bbc37683db0cdd)) (q (w 0xca2337c4f909fe 0x24243aa43299212 0x1cce17c85e30bbe 0x1eac3aa83350e79) (w 0xca61948735871a 0x1a3239cc3c505f2 0xfec07f80eb0346 0xdac1b883210cde))) (q (q (w 0x1c7c2ff80c90c36 0xffc39c86fb0e06 0x3fe1a085550822 0x326064812b0c35) (w 0xf1407f87330652 0x1cd207fc34105f2 0x13f43fb432985f2 0xca43cd836b85fa)) (q (w 0x19be20684ad01fe 0x19bc1a080c90e65 0x9de13b86188193 0x12842fe85e10256) (w 0x155420883ff0192 0x273c21d40c98682 0xbac38e826304ce 0x1bec2ae854f05d2)))) (q (q (q (w 0x128439483590e06 0x1b2a06dc0db15ae 0xc8406480db01fe 0x1c7c396834b063a) (w 0x326208866f0df6 0x36e2ff89310c35 0x1fc028855d0822 0x1bec38180c90e02)) (q (w 0x181c33a40ff8e3e 0x3a41d7878909fe 0x12842fe86c90c32 0x1c0418e807f01fe) (w 0xffc37d87030e3e 0x32606485550822 0x27ac0be40ff8652 0xbe406480ff091e))) (q (q (w 0x15742a782e88193 0x5f625385da81ff 0x13842a182af01fd 0x29d411e81e91432) (w 0x1fdc3cb811b09e6 0xbc24782fd0e36 0x15742068409100e 0x22ec266880481ff)) (q (w 0x82445381b71416 0xe3424f8a75043a 0x155413b85fc847b 0x2c42ee822284ef) (w 0x29c2a180e3055e 0x52426682410496 0x201450c81370fee 0xbc03e81d703fe)))))) (q (q (q (q (q (w 0xccc11e82770952 0x248c1b4833d03d2 0xd041a580510eaa 0x1cf453a849f091e) (w 0x21941bc87ab0a3a 0xffc07f835f071a 0x15742a7840d0822 0x128406d40a78192)) (q (w 0x157420883ff04ee 0xdcc1a08703043a 0x1c7c1c3837900a2 0x29e05386fb0192) (w 0xeba064c0eb07f5 0xa5415240db81d2 0x28c42f940ff8552 0x17d43aa422381d2))) (q (q (w 0x17da120c4110bf6 0x205c44c4277856a 0x231c08d429582ea 0x80c2b7411b891e) (w 0x13fc27c897a8653 0x187c1ed85cc867b 0x1036235884c875f 0x68c17f82fb0911)) (q (w 0xf941f582d68877 0xe6e187839a85af 0xf9618a87f50115 0xfae53a849f0411) (w 0x112a235c72b10f9 0xbf2266c1650952 0x2b7a17ec48f11d2 0xb4c32e8a4901ea)))) (q (q (q (w 0x1644167868b134e 0x1a2c169865d0ed2 0x3f2270ca49059e 0x1974270851d80f2) (w 0x2924167868b05a6 0x64c3ff44e1934e 0x136410884c88327 0x157607683fc8993)) (q (w 0x23322b7c0d309d9 0x15416a466f80fa 0xaec2fe470183de 0x11f44c4471d8dd6) (w 0x6e428f81b10016 0x1fdc4f383210712 0x140c0c8843f09fe 0x2c27c84708017))) (q (q (w 0x137a005c5030322 0x13e423883c10ab6 0x13fc033804d0092 0x12a400e419186be) (w 0x1a6431b861503de 0x762de86c90d8a 0x17f20d8c5670c41 0x3140dcc5e10262)) (q (w 0x1e2437588e30783 0x11c630c86e70dd2 0x742adc4dd0952 0xfac1bc805100f6) (w 0x147c27c804d071a 0x13fc28187f70322 0xd7c024866f005e 0x76436801c8acf))))) (q (q (q (q (w 0x1b3436884a90c11 0x1a9c1fd45bd8d92 0x1baa31bc06713b6 0x18dc2de46c5818a) (w 0xa8440284890682 0x1fdc2b780e501de 0x19bc01784ff0a06 0x156a2b7c35f0092)) (q (w 0x16322adc35f0092 0x3400388050536 0xa6c2ad801c8537 0xb401582610ade) (w 0x19bc01785670642 0x134024819109f2 0xd7c27f85030fee 0x12426f400b8016))) (q (q (w 0x15430d401d809a 0x19bc26f41918b86 0x140c033804d0092 0xde214dc35f09fe) (w 0xa6c011802b071a 0x156e1c6829a8643 0x142425484710d91 0x9842b784ff0092)) (q (w 0x82427c8181093e 0x12ec25a81bb0f6a 0x12401783210ab6 0xa6c005850306be) (w 0x6ee1c7800b8cde 0x13fc033835f0039 0x11f41038918803b 0x4cc50b803d0a3e)))) (q (q (q (w 0xde43d5853b0042 0x1ac468812d105e 0x1fdc0dd801d0016 0x1a200ec50309fe) (w 0x13e4005801d02de 0x9f429c85e28017 0x2abc447401d8c36 0x1f7a010c5e90c42)) (q (w 0x70c30c403d8046 0x98427f822c80d7 0x70e27f80668377 0x2fa103c5250bd1) (w 0x10424340bf8696 0x1dc28940418696 0x24dc1da422d800e 0x554423429b90fa))) (q (q (w 0x128428085fc8643 0x132626485f888e3 0x17c425085030bf9 0x1992264c5f30992) (w 0x28a4298829d128e 0x120a289c1a3054a 0x148c47d455b9496 0x144c2ad842d09b2)) (q (w 0x11c42fc84c90346 0x129425185ef0bee 0x180c25685f50e2a 0x2b0c0d444718a5e) (w 0xd2424887d70972 0x25a20d4c38314de 0x1b438844c985a6 0xb4452485030a27))))))) (q (q (q (q (q (q (w 0xe2c03c81468acf 0x123643e8adf091a 0x48a2b7c1291491 0x20744d2458d81a6) (w 0x16f6524804906be 0x15cc156825903b9 0x4c03981a101ee 0x14bc2de8a4901a6)) (q (w 0x1fdc4d241dd8ade 0x29243b4835f09fe 0x1b42b381dd0092 0x259a0eec2d11492) (w 0x1c9c27f868f09b2 0x1a1212cc2cf03ba 0x96429a45678256 0xb3c52885530a4a))) (q (q (w 0x15bc29781dd0ca6 0x17bc3b28a1283bb 0x14bc27f86610f26 0x7760ee82d30502) (w 0x96616984c90501 0x20320eec56f03b9 0x13dc04844c980a2 0x15be280841e8aa7)) (q (w 0x136a2b9c0770b49 0x15dc0b385a10602 0x9d413685370a6a 0x1a9c36d864305ce) (w 0x40c37a86010576 0x12b455185e5009a 0x40c1ab86ec8207 0x28a2081c04d1546)))) (q (q (q (w 0x59e0d1855b053a 0x198214eca4905d1 0xb3c34782d310fa 0x1e4039859885cf) (w 0x1bcc2a685e48603 0x48c27c80b10196 0x1b3428186e70602 0x198433c8505043e)) (q (w 0x1a3c52482d305a2 0x3f2173c2e7059e 0x19e42cc830101a6 0xb4407b80f50cc2) (w 0xb3c3478a4905a6 0xb9e04f80fd85ce 0xb9a180c47d10c9 0x9d445744ad809a))) (q (q (w 0x136e33084a90dce 0x14d62e2804d1125 0x136c33c81c3013d 0x13407e853504ce) (w 0x3f417544db8bca 0x4cc4424535809a 0x14d40f48a750dea 0x1d4c26d80fd073e)) (q (w 0x99c26a44db8cc2 0x1c9226ac5e509b6 0x18742818679082a 0x171425486e70256) (w 0x105626a8661026a 0x105426ac0670959 0x29d447f83ea882b 0x23c50544db891e))))) (q (q (q (q (w 0xf9c3c843eb87d6 0x1afa093c2af024e 0x125c25680bf0946 0x20ac093820b00ce) (w 0x10540d2807303c6 0x4a43c840bf8dda 0x5cc24c809e824f 0xed407a80670b32)) (q (w 0x105407e81e7024e 0x1bb42b680bf055e 0x49c0d183b5023e 0x24a05fc2af082a) (w 0xd411b801b051e 0x181c06e80df049a 0x31c07e86a904f2 0xf6c135861d0cf2))) (q (q (w 0x3fc1e8401b8cf2 0x1e440d18a270146 0x6c2f281350262 0x13d437985030f7a) (w 0x105435584a10dce 0x6e05f86ed055e 0x1bcc033856905cd 0x6e00d86ed09ea)) (q (w 0xe2a05fc7170dd9 0x1afa014c0290046 0x115c4d740dd919e 0xae4202841481bf) (w 0x2a8c300861d01ce 0x1bd452b868f0dea 0x14415541278d1e 0x1a3c300861d024e)))) (q (q (q (w 0xd0435380c8824f 0x180420a807f06ee 0xcc0258198846f 0x41c4dc83fb035e) (w 0x3ac1af81c10067 0x2242e286a7082a 0x1bd430082b9046e 0x65c07589b88097)) (q (w 0x105403f804b03c6 0x1a3c30082b91546 0x40a025c1270dea 0xba407e81f503f2) (w 0x3f4095812d0b8a 0x49c02586bf009a 0x180437a868f0572 0x40e0d1889a8097))) (q (q (w 0x14408f81170c39 0x5540a982cb01b2 0x424072841501fa 0x42615f8124820f) (w 0x1f9a092c4c9022d 0x134157812781fa 0x39407e861d024a 0x24bc4d24125882a)) (q (w 0x5cc3fb81670a2e 0x79c0f18599005a 0x49408f80f501ee 0x41c20a81a30212) (w 0x4962938b00820f 0x66615786dd0299 0x1fd41d484e90a95 0xf3433c41af8712)))))) (q (q (q (q (q (w 0x1afc25386e70a06 0x1aac36e84b3035e 0x7fc4b581e901fa 0x29920d7c4150406) (w 0x26ec373883109d2 0x1b7435f84a7091e 0xd7424c41e38d56 0x18cc1d488310662)) (q (w 0x25ac0f186ab0dba 0x123c20a820303fe 0xabc0cc8791035e 0x49437a828b1372) (w 0x6be13a86f28333 0x19c026819906a9 0x1b9c25082e68333 0x3f40b141e38dda))) (q (q (w 0x66c19e80a282c7 0x8de07e84ea83f3 0x65c0d181250d1d 0x299c3474125882a) (w 0x105407e86ab077a 0xde213cc26904d7 0x2362147c1e508a6 0xae60f482ab809a)) (q (w 0x6660cb80eb0331 0x1f22147c28f0975 0x20344d4802507a6 0x3b430e42e78ece) (w 0x1a60b9806885d3 0x15a428181630cf1 0x6c37684f50de6 0x58e13c86f28037)))) (q (q (q (w 0x6c02686f509ea 0x29a200dc5030cf2 0x3f43558a2703d2 0x13413c433d882a) (w 0x19e419e81090dea 0x13d428182ed0de6 0x42600d84150346 0x13415780fd08c9)) (q (w 0x121213cc5030cf2 0x113c1c9838d03aa 0x12a0eac4b70972 0x6c08486dd029a) (w 0x664347433d84f2 0x7a4026847e8333 0xcf608480fd067a 0x3f428184f5050d))) (q (q (w 0xa1e19e804d0262 0x49449a817103bd 0xadc02681310bca 0xa1c0f4814d0dea) (w 0x1b7420a82790036 0x3b419e81090d1e 0x1a3c19e81290c3a 0x13449a401b8212)) (q (w 0x26f41bc83a28213 0x1cf448981d7066a 0x5c61858a75100a 0xba213cc10b0769) (w 0xe3420a847d1086 0x128437684a70d7e 0x1bd400d81250dce 0x63428d88f0824b))))) (q (q (q (q (w 0x6641bc86010662 0x12e425a8ac303ae 0x105435586dd024a 0x1bb425386bf071a) (w 0x1a3c00d86e70942 0x153c09384b8824b 0x1bb425386bf071a 0x6c37384d50942)) (q (w 0x6662588866831b 0x91c0cc894b0975 0x129c35f838d082a 0x6c37384a10dda) (w 0xadc092818d0a9e 0x49634784d50dea 0x40c4c4886102c5 0x664173820312d6))) (q (q (w 0x4940d185170a3e 0x105435586dd0dea 0x1afc2a782470fee 0x135425086ed094e) (w 0x25aa081c01b0dce 0x29c4c98633093e 0x1bb435f838d0206 0x105426a84a1094e)) (q (w 0x40e00d87f70dce 0x123c0b884f90a75 0x1b741c681258fee 0x19e420a801b0d56) (w 0x3f40e180bf0206 0x19e4026801b0dce 0x129c11b41638206 0x6c37381630d7e)))) (q (q (q (w 0x40c33c84f90de6 0x6c0f1410380ce 0x1afa0b1c067009a 0x6c37384a7110e) (w 0x21441f084d5031b 0x9aa0f1c6ab0dba 0x63444c85e504ea 0x27c25386bf0ab2)) (q (w 0x1b740b181e30de6 0x6c37380fd0d56 0x19c08186f5009a 0xe3406e418d884a) (w 0x1b9c07e818d02c6 0x376033804d0036 0xadc30082790d1d 0x1bd420a82af0576))) (q (q (w 0x129c35f88370206 0x37400d86e709aa 0x17941f281ae82c7 0x1aac36e81310816) (w 0xa5c08186f504d6 0x20dc0268163024e 0x1b9c26a84a70d7e 0x289a06ec0dd0036)) (q (w 0x374025829b020e 0x1aac09384b90926 0xe3420a8103009a 0x1b9c26a84a70d7e) (w 0x1b9c05f81630036 0x19c07e804d0036 0x100c55e88ac8037 0x2fe27e801a8097)))))))) (q (q (q (q (q (q (w 0x17642ef804b0035 0xf7c1eb84fd0bce 0x12e1f085e107ba 0x21ac1a9849108e9) (w 0x21341f0804b0bc6 0x14041ee85df0bb2 0x32620380c88097 0x3761e282d11389)) (q (w 0x158c27e84e3013d 0x174c16885e70bd2 0x215428b40fd8a0a 0x13f421a83ff0036) (w 0x129c01785db106e 0xb4407e85550952 0x178402585050ba6 0x3f62f485e70ac6))) (q (q (w 0x12c41b83ff15dd 0x40c46785da8207 0xb3c2f385e90ac6 0x3f42ea83f10bc2) (w 0x3f426c80be81fb 0x140427b85e70bd2 0x1d54435865881fb 0x177c02589bd09fa)) (q (w 0x1732081c0fd0bb2 0x65c0f485d105be 0x5c40288087047a 0xde424784831096) (w 0x29c27b8103063a 0x3f443589bd0eaa 0x1fdc02585d90bbe 0xc3c1b5408789fa)))) (q (q (q (w 0x3f40438409106e 0x1422025c5010096 0x14042f084a109fa 0x12e06e804b0bc6) (w 0xfca043c0eb0f5d 0x376247891310ea 0x6a075c4fb0035 0x5f42f040fd89e6)) (q (w 0x16cc02b866c8207 0x171c02b86c0820f 0x274267822a824f 0x58e27d8066813b) (w 0xb72025c0b70095 0xe341bb417181d2 0xbec432869682fb 0x12c517418d85f2))) (q (q (w 0x12cc38b86ee8097 0x10d427e851700ce 0x1ba435781a311e6 0xde4004835f0092) (w 0x6be026832500fa 0x1c3d981290201 0x10a2080c1af0012 0x238430f835f0092)) (q (w 0xabc026835f0092 0x6be07a80e50a62 0x187c02285710d9d 0x7dc57385a50a02) (w 0x2c2b8404581ca 0x3941e283610b4a 0x1fdc4d441e3808a 0x11e023822d09fe))))) (q (q (q (q (w 0x169408081e30d9d 0x187a022c045008e 0x124028807f0232 0x124470404786be) (w 0x11c02682af06be 0x1bbc3d184f083c7 0x1ba435786e10942 0xd7c024809f0f0a)) (q (w 0x8ae02681e30386 0x16940d7821f0545 0x78c115807700fa 0x11c49f81e680ef) (w 0x1dc33d835f0092 0x8ae0f182a3041a 0xd7c02487dd0549 0x58403b867b03c6))) (q (q (w 0x1ff42b981e680ef 0x1de11581af00ee 0x1372023c0471055 0xd7c02486e90942) (w 0x77c10186ef124e 0x4fc03e85a5035e 0x1f420f1c04d1056 0x78c281867b018e)) (q (w 0x20ac03f861f008e 0x179c1f180e2808f 0x25c06380b70d9e 0xab4106893d04a2) (w 0x262c1af80490d5e 0x6140b0807f0c3e 0x20ac03e85a5035e 0x11c0b4867b027e)))) (q (q (q (w 0x1dc06386ce808f 0x6dc30f87590a02 0x24f4501867b0ede 0x14c415681eb043e) (w 0x1abc004800f035e 0x1f40a7413f808e 0x280c0db882714c2 0x11c35781eb0552)) (q (w 0x4fc02241af827e 0x4ac2f34045835e 0x1b3c33d80770176 0x79c0fb810102de) (w 0x11430f81bf15ce 0x11609f8047035e 0x11e42e384550ddd 0xab40f381df00ca))) (q (q (w 0xe5c30f82a9055e 0x1f62023c6e103d6 0x187c360874f018e 0x1b840f5839708f6) (w 0x6043ce85c70cf6 0x11c439800702f2 0x7a40ef4047808a 0x77c012880c80cb)) (q (w 0x19ec23d82af0fce 0x9602688730552 0x1e44c1882b1405 0xaa4023872b004a) (w 0x9635782ad03d6 0xa74023c0790b19 0xabc486816f00ca 0xaa40268009004a)))))) (q (q (q (q (q (w 0x11432a809e80cb 0xb440128067009a 0x1942d2821f0cf6 0x1b3c05884e680cb) (w 0x1f1c5248ae10ed2 0x6c37480450d82 0x195426e802500ca 0xab40268025008a)) (q (w 0xaa41618a02804b 0x774389406583d6 0x113c25e4077809a 0x1e9c39b851713d2) (w 0x77c03b84a30dde 0x1b0415481b7037a 0x149437b409f808a 0x3644ca8a028203))) (q (q (w 0x1bda09fc1a303d6 0x940328a03013e 0x2432032c1a303d6 0x137204fc6250a06) (w 0x27c246867b05a2 0x4fc15482ad0d5e 0x1bbc251816d09f6 0x9422d820105da)) (q (w 0x68c02286c100ca 0x45c30f4025809a 0x19601280e500a2 0x19404fc07915cd) (w 0x9404f8a49004a 0x27e493801a80cb 0xd5a09fc04d1485 0xadc3d74179809a)))) (q (q (q (w 0x29244d880748303 0xadc0a68abe835f 0x28220f1c6fb055e 0x1341aa421f83fe) (w 0x8de16d80748457 0x16624e80591335 0x6a11ec04d0c89 0x86c00d426b89fe)) (q (w 0x9e6395801a8437 0x6a143c4d10035 0x134175429789a6 0xa8e02682e4853b) (w 0xec216dc04d0a21 0x13429b42dd897e 0xb96026853285bf 0x8a2174c4bf0a0d))) (q (q (w 0x1343a44229897e 0xc3e25f87f685d7 0x235218ec8c70035 0x12fc3e3433d809a) (w 0xd56026888086a7 0xeda1abc4bf09dd 0x76400d435d897e 0xd8625f8a0a83b3)) (q (w 0x6a1b5c4bf1429 0x12fc4be43899346 0xe5e02687068727 0x2a6a1d4c4bf150d) (w 0x12fc55143b1809a 0xef60268560876f 0xb521e2c4bf08dd 0x1344aa42d5809a))))) (q (q (q (q (w 0xf46439801a879b 0xe8a1e9c4bf1139 0x1344eb43a3897e 0xa2625f828887af) (w 0x2442033c4bf00cd 0x12fc0af43dd897e 0x28e25f80a282bf 0x6a08dc11b0035)) (q (w 0x12fc36343df88b2 0xf9625f86e287c3 0x2bfa1f8c04d0e01 0x13426f43f3809a) (w 0xfae25f83ea809b 0x7e200dc46b0035 0x12fc09241f9897e 0x2aac13486fe824b))) (q (q (w 0x1016391868c8807 0xd2429e86d50629 0x1d2203c6fb036a 0x2241ba441585a2) (w 0x269428b821d104a 0x96c016816b101a 0xb603c8007086a 0x2260ec855f0551)) (q (w 0x26920b5c6fb00e9 0x3d407b81491282 0xf7400d41d9805a 0x76401681a30876) (w 0x1dbc4a7402d848e 0xb601680d103b2 0xb6016850500d9 0x2b843b480730841)))) (q (q (q (w 0x22c2016c1d9005a 0x6960038073034a 0xa620ecc04900e9 0x272c024425b81da) (w 0xd7405f4299859e 0x144c2c1437587aa 0x109624582e48843 0x108621081750799)) (q (w 0x22a141c23f0505 0x107c218408b840a 0x104c1da44298c16 0x14444680e501b2) (w 0x10a43338119022a 0x124099860b083e 0x197c197441386be 0x2aac1af81d8865f))) (q (q (w 0x104e094841283b3 0x19da214c421017d 0x16cc21488370b1e 0xba214c35f0092) (w 0xe5c0868453876a 0x102c508838712ca 0x10a420888ed081e 0x19cc209865f03b2)) (q (w 0x12409985b30cd6 0x12a432641d986be 0x104e2808675076a 0x104c20f872508a5) (w 0x104e305835f0092 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14942159955973048975366),(5,963884132261617799),(8,8412526041763293757582),(10,1026919682631073939),(12,810742502202146832),(13,58639802121807688792850546),(14,8855274911782895747159),(16,76169189536169370290151486),(18,1116995523670392952),(19,69521130771167260737863874),(20,102816082485383),(22,118210050777247),(23,11677450286),(25,2474681776188999659203928877383697),(28,2474701577789425112011351532093480),(30,114363102060679),(32,129756332417163),(34,9150517408498885935224),(35,824254949747802247),(36,639039),(37,83566574952471),(38,1080990366084055102),(39,279249017500811281),(44,69520835506133846053937167),(45,122406174417886809864421391),(50,1116995523670302840),(51,1007731),(52,1040434330005020807),(53,8486213911373840605231),(54,100067303481398),(58,8188182590),(59,1024110),(64,14361845782),(67,517946946456313885),(68,58639839069350577686233202),(69,9187564030580252598417),(71,1139543210836074669),(72,14362787926),(73,282270278373146871828672757766),(76,13893132430),(78,134702389682331),(79,842266599142613106),(80,1139543210433405103),(81,9334894774494520754291),(83,139103657762927),(85,65289853400927223210492040),(86,4949452702198146668784348896100498),(87,56524034363536646295699598),(94,117570471175457090184601610),(95,1761394),(97,14362820694),(98,68727597850653),(100,563017028597145629),(106,1080966727188471920),(107,932345739924988055),(108,102816082632846),(109,549489737577259037),(110,9335169526510336524440),(111,1085494515534766247),(112,819754099772031030),(117,1892466),(125,102265185861787),(126,2039922),(127,6936818038314202529935),(128,138555109105784),(129,1035941174194331672),(131,7600878292668978028559),(132,4026982425),(137,68915745429563624255717533),(138,34086941048854),(139,34086941048846),(140,34086941016078),(141,9335137980970435944562),(142,50582501416989),(144,8855270421928506237040),(146,5132046386344455450545332457693299),(147,9150512881256066441231),(156,80273610948643),(157,10846928735012546469894),(158,30225064158939170161885194),(159,508940846780317743),(160,27112915043),(161,873790146729820294),(162,873792345753075846),(163,873796743799586950),(164,124804368777350),(165,14905419600110645796898),(166,1139543212178243760),(167,873793445264703622),(168,873797843311214726),(175,9335079441322105577587),(177,1892475),(179,1135039062660833455),(181,1080990368231538750),(184,30238650376214),(186,119309226336310),(187,467997858884264306003884032134),(188,67077793243198),(189,68727060938811),(190,132505044336782),(192,563013179299782682),(193,1139547611097399374),(195,9150666052577034363022),(198,16174833742),(199,4161241144),(200,8855148803294063091727),(201,128102769434758),(202,9187577554574280925337),(204,72846525437937515333279914),(206,8486322025807343886504),(210,1035927981598695563),(212,1085481323408605322),(214,102816283877515),(215,138549069201438),(216,76171476932414166826106910),(218,124258371403944),(220,126450682527768),(221,56221839838157080735432850),(223,932341339932188702),(225,1499259),(226,34760712756848120325087279),(232,5030607089134238046538736750419982),(233,463901001343385614),(234,72846488535412481040113807),(236,74961038587894978631811126),(238,1024063),(241,69521647270977076812292155),(245,102816485294234),(246,8597119600884155211944),(249,8855274886487618084889),(251,1040445325121503367),(252,1139513521807401075),(253,626472923923379638055808286908),(259,138548666654744),(263,13557440685),(265,11289668611578937106450),(266,3800470679781707800623),(267,1085497266528034875),(268,1085497268072161425),(269,102816485367922),(270,936862535235526815),(271,132502896615590),(272,1116994974383554617),(273,837756402578743323),(274,109413622153383),(275,9298239983722609852550),(276,837769598330101875),(277,8188182587),(278,8486434621845811880075),(282,14027432106),(283,67077591719983),(284,941312800562167822),(285,1139543212178342076),(286,7718420539),(288,139103053611036),(290,8855369493972610318385),(292,75264524556531677361733805),(293,1139540460647653546),(298,842274847426166938),(299,1040418383730794526),(300,11677876287),(301,549471593488007199),(302,842273747041992855),(303,1121528812326477993),(309,1499250),(315,927827290380279867),(316,7158178972145177116786),(318,1080966172666748955),(319,1116978477548167195),(320,12215238702),(321,1116996623853338792),(322,14429921343),(323,134705409581170),(324,6899902026121064046707),(326,139104060145821),(327,72845455409661261185933454),(329,1040427732599685255),(330,614087176264072412592679542841),(331,15235178610),(332,8486340006664909545535),(333,9298001282498743730330),(334,4161208368),(337,34088887451696),(341,3691380761),(348,11878719513),(362,272377034223460442559754788878),(363,9187505488733771784386),(364,3959676942),(365,66528238960696),(366,117661905338483),(367,563017030879117372),(369,9335169526511208628397),(370,563017031416119356),(371,596756620509041802935058956463),(372,1117019165787865203),(373,4027015216),(374,1085494515534741673),(382,1139543212044296398),(384,1085497816217338027),(385,76473745672688417816379586),(387,1139547061341495465),(391,15436898419),(398,139104060350578),(399,14027415695),(400,131953543487632),(401,129757540393166),(403,1040445877024710791),(404,1139543212379463849),(405,544983388365709337),(406,96218407903247),(407,9150404799263391858747),(408,132506990485703),(409,1085497266461548689),(411,1085481321395208337),(412,914297802283737114),(414,544999332425162777),(415,8188182575),(417,247613398214211335395356065798),(418,391845605254864921),(419,1085497266461343889),(422,113263389532298),(423,4665466772237951104937732906835994),(425,6899902034917157068915),(426,3959816221),(427,9150688572223633391731),(428,1035907086716624945),(429,7600770212331275804806),(430,121510196109427),(432,9335169526508390031475),(433,495439944778072134),(434,495439944778072078),(435,495439944778039310),(436,76473745654666870870523982),(437,76171477031524700146016371),(442,8154433776309922652310),(448,517946396431851546),(450,8412670175645416308881),(452,1139547610761625714),(453,102816082608270),(457,9335169523759611019379),(458,1139543212379414577),(459,3758481425),(461,75264524628592570807197890),(462,5132046388157954950503711359869073),(464,68724979916829),(465,76473450448211048205402227),(468,69520835470089108868227118),(470,121509928026254),(471,9150296712869919252510),(472,4026925103),(474,103366643802266),(475,138550948356211),(476,138553901146214),(477,72846340947973834647601346),(478,7158178969948300755000),(480,8486065290387986890776),(482,1139547061341495411),(483,517970587902730319),(484,48384350765126),(485,48384350765078),(486,7718420542),(487,47834259308566),(488,842273747041992818),(489,6936818044912748806259),(491,3959881757),(492,1139544860908806301),(494,6899902032168378056819),(495,1139531664151781490),(496,837769594504372278),(498,107214866964595),(499,103366643671179),(500,9187505488733100589209),(501,76473708761167726321467507),(502,6936818032266620067982),(503,69521647307025671483670663),(504,33249149685480460426403857),(505,66523607801873),(507,121509860958346),(508,1116994974383554608),(509,67076383916058),(510,67075712827418),(512,72846193337989148746285250),(513,102266796204089),(514,1080966175620202557),(515,4868347825606603305214185309536367),(518,8892375604000443785410),(521,34397587946984771372815163412883882001),(522,8188182583),(523,138553297805468),(524,873801136208281617),(525,124258706907275),(526,8855279415932480438384),(527,963870386419859479),(528,119309226369078),(529,43433863667734),(530,1067421839351775292),(535,698125016411553834),(536,3959676950),(537,124807925784691),(538,1859799),(539,644071375254183978),(540,136905372541104),(541,13087760559),(547,7896057746692873887830),(548,66524614721591),(557,1040428282691272873),(560,563017031415726109),(561,1116992773347065904),(563,7896026205551488917518),(566,391858252256043039),(568,74959156763271189135605788),(569,1080992019110232245),(571,1022419930287661190),(572,8892357563211104788655),(573,10603716663),(586,139102114128042),(591,139104395853993),(599,64684246675877801038110802),(608,544965794837291033),(614,463924642386993199),(621,9335137989767468531856),(624,126453904359487),(630,932332544376094855),(647,927841586246377526),(649,100066228953142),(650,702640715096104976),(651,129757540212911),(654,6899906538517120073863),(655,132506319282349),(660,4161241136),(664,103366643761299),(668,47830836396057),(669,9150670557827942711496),(672,8486466158589753508040),(674,95663484747822),(680,58639802126322834567553158),(681,16711598166),(683,4243142982560129671193),(684,9150670553429225169103),(685,1135039062660849834),(686,549484239482478623),(687,7158178969948368552070),(690,8855473083357954695207),(691,9150548933145447309370),(693,549505682576826430),(695,1040431580085157911),(698,14315123789751604543522),(700,14499591230488700059682),(701,932341340804661275),(702,1026940026482188491),(703,1139535512979595432),(704,3219763),(707,1139544862318362829),(708,819742001720664094),(709,711649014735487006),(712,1035908187906162790),(713,68723637944349),(714,1017926778034184361),(715,9335137994166723264692),(717,1080944184179867760),(718,1026919683100868776),(719,136351656960057),(721,702641815480746012),(723,2040035),(724,819738704729284624),(727,1859767),(728,1116994972370288697),(733,6862837357200896417807),(735,355818458577100826),(743,684627416971264024),(750,2080555022),(758,68723436617776),(771,47832447049754),(772,68727195156542),(779,968387730009702535),(785,927843788423544859),(786,927828394523099279),(788,819735405792378934),(790,837749804301860922),(792,355818457503342609),(793,139104395952309),(794,927821796849270862),(796,1135006073687965820),(798,1116992773749678110),(800,4612235524110098858013),(804,8389091376),(805,1117024661197946937),(807,10603692088),(809,138550948626493),(810,1117019165250486383),(813,1761403),(815,136351656902713),(818,62569069307998211073687698),(834,9150548933144977547322),(849,492756659374724916684545671246),(858,8855473096552094556231),(866,9298194907592081063965),(892,2039931),(893,131956832059503),(894,60480119693379),(895,12483256440),(897,131956831797359),(898,563013179299782685),(900,9297978736457355091994),(901,68727597391927),(902,95665699823678),(903,15503638614),(908,66524144877606),(909,1933507),(910,1135033560404377661),(912,66528037232687),(913,1080949679992578107),(914,25840603807761),(919,8188207151),(920,9335174030106943537182),(925,9298001285247925452954),(926,139104396050640),(927,132506990739663),(928,139104396001482),(930,963850593868234838),(934,16912957563),(935,355818457503285265),(936,1134987379708313724),(938,1139536064882999490),(939,549502382632525850),(940,8486322025807343861928),(941,16980418780),(943,16175112399),(945,932341891634380959),(947,102816149790886),(948,842269348257251467),(951,932341340804694166),(954,968388282987126926),(957,549502383035179058),(958,132506319446221),(959,1035945575462789254),(961,16712040618),(963,1035941174596984862),(967,1035930179346415677),(970,810742502202212376),(971,132506386596049),(975,9150670557827942449320),(976,8486340030308973068315),(979,13557538989),(982,66524614721592),(983,517946946456313882),(985,102265051635847),(989,131949046661206),(993,102816753819802),(997,9298275992726473170974),(999,752161617823416390),(1002,16710942806),(1009,4464503913093844484121),(1010,4501523500931586908186),(1015,136349642858551),(1018,8892357580805304344770),(1021,15167873163),(1024,15167774859),(1025,8120623152),(1026,139104396001450),(1027,126457662529583),(1030,102816149790862),(1031,132506722099376),(1035,136352528539703),(1036,4501523521823851372599),(1037,5132063720829625326867595944067266),(1039,69520097528291110731694167),(1040,517946396499173398),(1041,139104060407989),(1043,103915594293390),(1044,6899902026121131114550),(1045,96218677321870),(1046,139102986395821),(1047,1085481323139809415),(1048,1085497268072218825),(1050,96218878623886),(1051,132505916866767),(1053,131953073455153),(1054,131951059410991),(1056,9297969755651815989363),(1063,851282596235452572),(1064,1121521666105114818),(1065,4612235524110098907218),(1073,113812541137055),(1075,8597218666330316988586),(1077,1085492868750647490),(1079,68915671611059932532818076),(1080,72543444946354481026818077),(1084,8338775100862745526428),(1086,102816284008602),(1089,8254881848),(1093,6715263390866586460175),(1095,391847254522282009),(1096,810743601982406719),(1098,1139547609687875765),(1100,1026940025743884441),(1103,114363102093451),(1106,139103389212877),(1107,797232803033186448),(1112,8486322025257252274310),(1113,1049399193229869126),(1115,9335137996365880787138),(1116,846779546028318867),(1118,1085482419764977679),(1119,544997684231815238),(1120,139104597410005),(1125,941312800562167878),(1129,47832447049742),(1131,68723436568605),(1134,62126098341913),(1137,544983389170819097),(1142,1026942224498704541),(1143,4381495706021261461097490666356870),(1145,7158129430352400441490),(1146,124258639757450),(1147,1121528812259319953),(1148,63227757641750),(1150,8486344547104015368326),(1152,7583760431),(1154,132506990485680),(1155,1017924578943811722),(1163,64383048328715367900954771),(1165,544998782669348889),(1169,9335137994166119268546),(1170,47832715681823),(1173,63227824889878),(1174,896312544523829383),(1176,34086941073422),(1177,968388282986668167),(1179,1135011021960085660),(1180,1135011021960126620),(1184,7637740263871517638790),(1187,15235178663),(1190,824246153117778006),(1193,1035947225669755014),(1196,15168282794),(1197,391843957598109727),(1198,7600896314770914394139),(1202,9298131907231318900891),(1207,837768498281513018),(1212,6973711525362110013470),(1216,12416393279),(1219,1026933977020448906),(1220,102816753819818),(1221,101716571013289),(1223,9335169526511208620205),(1224,139103389049005),(1225,139103388950701),(1226,842269349196808334),(1227,1117025214175510701),(1228,563016481660272696),(1230,139104396050608),(1231,9335137963375833579550),(1234,1017926778034184330),(1237,8892141388779454971934),(1239,132506319184045),(1240,138549069307934),(1244,549472143847800858),(1245,139104597450940),(1246,8892357585203820658882),(1248,9150422813659485626426),(1252,74959009283906837427200087),(1254,86869069840414),(1255,6899911046515867771027),(1256,1085464828317253678),(1261,549502382296875034),(1262,78619242389533),(1263,8892393607397393285176),(1264,129757540368588),(1270,16175112368),(1277,103366643605651),(1279,563016481592795165),(1281,1116991675178483832),(1283,711654513434615946),(1286,1139543211641249949),(1287,131953677680751),(1289,100616991866926),(1291,86871888846983),(1292,124806650757288),(1294,1026919682631073959),(1295,1116978477884440669),(1297,7490224873471770607772),(1298,517962341498150937),(1299,873801694353686703),(1302,544998782669103126),(1304,86871888060443),(1307,1035926881885814886),(1310,1085495067438088337),(1311,1134992876326314011),(1314,36573806464468972835561497),(1316,1294399),(1320,837755300987248698),(1323,11879292987),(1324,95667712679960),(1325,9597050911),(1331,8389091384),(1334,1139543211641364653),(1335,132505044361386),(1339,131955220668463),(1341,8412706208291061620930),(1343,9187577559522083152025),(1344,1116992772810154000),(1346,8855256872091256086554),(1349,1080949679992332315),(1355,1117005969499996217),(1356,9150404814659709632569),(1360,102265185591326),(1365,102266796204086),(1367,1135009369000501275),(1368,12281905238),(1369,124258371461259),(1371,1035913683047768091),(1373,7158178974346951868550),(1375,1135033563760001135),(1376,8486150853280932290575),(1377,8707800065326412341423),(1378,1080990366889271354),(1379,1080966173405634672),(1380,1116994970424639603),(1382,1117024664419237999),(1384,66528037167129),(1385,72541157644677579078049839),(1386,1135039061385666699),(1387,8855473063568490938479),(1388,58639839069354975732777094),(1390,837749804301860987),(1395,9150427321111833264248),(1396,68311208714765065155330182),(1400,1085468127255675049),(1401,1035941176476033082),(1402,549471592951029786),(1404,851282596570955932),(1406,132505043869835),(1421,4243016880121228550169)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574920 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x434209832f0ccd 0x19f41c389650252 0x1044476840f0816 0x4cc2d9866b0ce6) (w 0xcbe0ba835f0092 0x20dc33b81fd08c5 0xd7c02481330b66 0x5d60ec832f02ea)) (q (w 0x766326806d0c15 0x19dc197c4a10799 0x103e33a81291492 0xd941b383190685) (w 0x129c08c80b50166 0xdf433681070766 0x10442158837137a 0x19ac33986270ce2))) (q (q (w 0x4cc0948a490c16 0x129c03a40b38ba6 0x199a05ac8370cda 0x5d41da843914ae) (w 0x129c254866d0c9a 0x23b4085810d00ea 0x4c4059867d016a 0x4a4524866b0ce6)) (q (w 0x103c03386750842 0x4c427a81748167 0x43628080b2816b 0x4c4086841f0e9d) (w 0x19b409985b31492 0x2ca086c1290c16 0x5d2059c10d016a 0x2fc23340b58262)))) (q (q (q (w 0x2d408381310166 0x3f4094860b0266 0x3ac17140b58166 0x5641618392820f) (w 0x5d60db8106821b 0xa36164849b0519 0x1d62171c3d70bed 0x105218cc1530336)) (q (w 0x2644345434380ce 0x12a44d7828086cb 0x91c1a1836506cf 0xe042fe4343861e) (w 0xa341238367156e 0xd0a146c343061e 0xd82146c28d047a 0x230418a434389ea))) (q (q (w 0x10b4263823509ae 0xb44224423585fe 0x241411a880486cb 0xd0c0db81b3011e) (w 0xa3424d815b0422 0x8840c7408f80ce 0xd84157808f046b 0xb4414684f5021a)) (q (w 0x1eba047c2470936 0x23c083410d9462 0x1d2083c08f01fa 0x277a146c2d1014e) (w 0x3ac14686ff0806 0xa2c04782d1048e 0xe6411d428d8936 0x56c08381b7051a))))) (q (q (q (q (w 0x41c0ba8546820f 0x41e04780fd0936 0x5d607e8a6d0469 0x4ac54083f10c79) (w 0x63c12387ef026a 0xd9432386ad0dbe 0x20c44c780a70502 0xc740ad875510d6)) (q (w 0x41c0ba80fd0936 0x41e12382d1011e 0x3f40838817031d 0x1c6a083c08f05a2) (w 0x7a414e41758936 0x1d5441882d1132e 0x150c1df817510d6 0xabc1c4815b0a8e))) (q (q (w 0x8d6047849b020e 0x91c13482e103a1 0x4ac540863d00aa 0xa0411a87ef026a) (w 0x21ac418898f014e 0x56c12381750eaa 0xefc047838905a2 0x41c15785470a86)) (q (w 0xabc175408f8936 0x5d618788f4820f 0x19da0e8c4d90679 0x3dc1a942358946) (w 0xa3603c82928477 0x2692149c267072d 0x140c14042e18292 0x3d40f58a1c8503)))) (q (q (q (w 0x10ec28b81430882 0x5b40b984570346 0xa8a0a1c5030476 0x14c415782d104d2) (w 0xb8403281a303d2 0x68c1c5828d00fe 0x1b427a823b0ece 0x50e14081430a06)) (q (w 0x129c203873f0d71 0x10fc189830d087a 0x56c51b869f0882 0x1d40b6c15d02ae) (w 0x210403a423b9082 0xa060ad815702ba 0x3f2146c2d10ce5 0xa3427a816d079a))) (q (q (w 0x4c42ef428d89f2 0x1a244ff833d0bf6 0xdac33980910a2e 0x3ac2818501005e) (w 0x110421e816d094a 0x55c31c828d0dc2 0x5b6140815d02b6 0x1494146856b0dc1)) (q (w 0x18e40b680eb146e 0x5b60ae815b02ae 0x57413585030475 0x1a2211dc15b02ae) (w 0x82454c85170bda 0x18e4146843d0476 0xe7c0ae815b02ae 0x7a4220843f096a)))))) (q (q (q (q (q (w 0x7740b686d913da 0x56c0ab815d0c72 0x1241af89e082db 0x7762208311087a) (w 0x1b6434485170e19 0x27841a0875f023a 0x10f40ae8067036a 0xc34120831102ae)) (q (w 0x5b43ad83ff0882 0x2a6409f423b83ba 0x1b643448517005e 0x27841a0875f023a) (w 0xa34188843d036a 0x150c157830d0482 0x1d6c1ff84410886 0x55c0ad81dd02da))) (q (q (w 0x47611d826b02ba 0x164209fc4a100e9 0x1a2a0abc4a90696 0x20ec294415b8862) (w 0x73402c81ce82bb 0x47418a4059900e 0x6d608e875482db 0x21420e6c11d10d5)) (q (w 0x47444c41cf823a 0x5608e801483bb 0x22da11dc11d1245 0x4741f44241823a) (w 0xa3608e859c8503 0x1fd2151c11d1379 0x4744c342e1823a 0xc3608e839c85d7)))) (q (q (q (w 0x1562188c11d1035 0x4742be4313823a 0xd0e08e88ec862b 0x21ba008c11d0021) (w 0x4741814367823a 0xdae08e83a28607 0x7ea089c11d0225 0x4741c241fb823a)) (q (w 0xda608e8368870b 0x57a1c4c11d07dd 0x4741dd415f823a 0xb5e08e82d68733) (w 0xa521cec11d0819 0x47423c4295823a 0xe6e08e839a8747 0x29ea1d9c11d0b2d))) (q (q (w 0x47409243bb823a 0x78e08e81e2824b 0x10020a6c11d0299 0x12a44e6411d823a) (w 0xfbe063808087d3 0xbdc42944018d32 0x175a203c6b105ea 0x31c05d860f0256)) (q (w 0x20628086990102 0x103617a82f71031 0x532207c4010c1d 0xa7422481e9055e) (w 0x19c40c441384d2 0x157220ac2f505ee 0x175a214c2f505e6 0x3f4356812b0656))))) (q (q (q (q (w 0x14b4214443185e2 0x10c41f7860e8853 0x183a1f7c0bf0d32 0x10a621483fd0af6) (w 0xe2a1f7c41507dd 0x89603f821d044a 0x19fc0d182ef0779 0x129c1b143bd87de)) (q (w 0x145c25982e70d2a 0xc3c35082f305e2 0xbcc21442e786fa 0x1334328437d85ea) (w 0x1a8417b82f1077a 0xbc426643bd8102 0xfbe04086a105ee 0x234c17380bf0d31))) (q (q (w 0x1d8c02884bb0c1e 0x204123880d10ce 0x12cc3c142e78346 0x13dc112840e882b) (w 0x9a43568415048e 0x19440d182e70406 0x1312112c3bd07de 0x148407e84d70a4a)) (q (w 0x99c35685d70502 0x12d4358849104d2 0xbd417b82ef0e7a 0x22ca140c3bd04c6) (w 0x1a8425382f705e2 0x232c14042e78102 0x129c17982f105ce 0x89434a80810d42)))) (q (q (q (w 0x19fc20680fc844b 0x1ab2112c2250df2 0xb441de822504d2 0xa0645f86ac844b) (w 0x89435284a5046d 0x3f411bc65100ce 0xbdc17888be85cf 0x1a821dec2250d4a)) (q (w 0xb9c35683bd01d6 0x14b403a4237846e 0xf3c058837c85cf 0xdf617a82f10a5a) (w 0xdf433f87cf0715 0x1a8425082f705e2 0x2fc34c82250d4a 0xa021bec23700fe))) (q (q (w 0xdf420742818df2 0xcbc352437d817e 0xdf41af8049044a 0x4b4307432f8d42) (w 0x1284115437d8802 0xa0411286a50d42 0x1a8417b82f10cfe 0x1a82140c2250d4a)) (q (w 0x196c11286a5027e 0xa0411b802d08f6 0xdfc1be85b6827f 0x128417982f106c6) (w 0x1a5411286a50d42 0x132a09fc13f065e 0x4fa112c2f505ee 0x9ac33440818102))))))) (q (q (q (q (q (q (w 0x1414334413f8102 0x89409f42378102 0xa06033813e844b 0xbce04085030cd1) (w 0xcb614e832d0231 0x13141e4850b0df9 0x1a6427c86ad0502 0xbcc35084a9046e)) (q (w 0xbd417b82f10ca2 0x8de09f80810cd2 0x15e410982b3031d 0x4ec28685850b02) (w 0x8cc22586fd02fe 0xbdc1788225098a 0xc000862f0d3a 0x8dc0e0808105ea))) (q (q (w 0xbbc0924001827e 0x8dc09f80810cd2 0x1a942538695071a 0x1ab420386a10942) (w 0x4ac5244003827e 0x175c1ed83c88277 0x428286990276 0xbd417886a10006)) (q (w 0x140c35680810cd2 0x19a427c80810cd2 0x609f80670102 0x3644ca81eb0021) (w 0xeac48b40038346 0x4ee1c889328103 0x1bea09fc1530339 0x1320bfc80713a2)))) (q (q (q (w 0x71c14e404d8382 0x84e063870e833b 0xcfc0ce81190cee 0xb9208cc04d0c96) (w 0xbf4319422589b2 0xb3c28286668467 0xb3c2b3423785a2 0x30c14c84f91492)) (q (w 0xb3c1688667046e 0xb44167866704d6 0xb4416786670a06 0xa060d38804846f) (w 0x12412c8545078d 0x1974282865705a2 0xf1a12cc50305a6 0x12409582999392))) (q (q (w 0x1644282874504d6 0x273c3b4850309f2 0x9645248079046e 0x79c1508260859f) (w 0xb3c0918259046e 0x292416780af1492 0x24aa057c259046e 0x9740d0894d1392)) (q (w 0x2c411b8259139e 0x9ac52480cb01a6 0x16420d0c0af09f2 0x68407b894d0532) (w 0x34c065826b09f2 0x140c12c89cf015e 0x2be11b8a490092 0x3dc222830f1349))))) (q (q (q (q (w 0x1241af82371492 0xf6c50940cb84d6 0x2bc4c08a5905a6 0x124065826b078e) (w 0x34c28184e08197 0x140c2c841a19492 0x292411b80f501ee 0x1472065c0cb0342)) (q (w 0x32c32b8745129a 0x8dc16980f701ea 0x32e0578a49050a 0x11e06580471491) (w 0x68652480cb0245 0x33c129855f0559 0x1a6c06582370342 0xa141698657008e))) (q (q (w 0x2ba20d0ca49015e 0xc3c06581a100e6 0xb4c32b8047088a 0x29240578285046e) (w 0xa1428186c904d6 0x68c11b4047815e 0xd7c1d4826a80e7 0x12616980470092)) (q (w 0x22441ed827b0cc5 0x11c11b819f0092 0xb4c057898114b2 0x8dc28187c300e6) (w 0x8dc12a80cb015e 0xb4428980cb015e 0x12603a80479492 0xeca039c1ff0491)))) (q (q (q (w 0x39400140af8466 0x32e469860700a2 0x24c20d0c0470499 0x67c1e94237808e) (w 0x12a4024419f8582 0x11c56380748493 0x9361338b1a80eb 0x5aa129c5030df5)) (q (w 0x1dbc0ae416b808e 0x95646b86f082bb 0x283a122c1970489 0x11c0ae425981aa) (w 0x33c12c840504a6 0xf5a0aec129025a 0x9ee33b825984ce 0x1a3413380170831))) (q (q (w 0x57433b85ff04f6 0x178c09685c30252 0x26e20aec0470256 0x11c2aa8529048a) (w 0x96433b8253080a 0x574072841d0d1a 0x2409485ff025a 0xb9c0aec12b0bc6)) (q (w 0x141433b4245808e 0x9660238a4484a7 0x19dc13a84f90ddd 0xa9c1578109031e) (w 0x1a3407a812b0bc6 0x9e213dc047048a 0x5c004827b079a 0x914346815d001e)))))) (q (q (q (q (q (w 0xabc084415d808e 0x5c00480f10112 0x170c2f18725005e 0x9ac33b804b0266) (w 0x11c0ae861b0262 0x178c135867703e6 0x2260ae861b0262 0x1b2c44781310bc5)) (q (w 0x57430d827d0a0a 0x4cc2e141f3808e 0x436b863f07e2 0x7cc06a802f141e) (w 0x7ce023815d0c36 0xfc2122c5050d95 0x4023802f0e06 0x1404187816684f3))) (q (q (w 0x3c416283b484f7 0xa66410868c850b 0x1c94017828504f5 0x99c14c81330b86) (w 0x19dc098804b0bc6 0x57430d808903e6 0x32c30d427b808e 0xa64392802f02ba)) (q (w 0x12c09985c304ce 0x186c04481f30cee 0x1b2c09885e302ba 0x452044c04704f6) (w 0x57430d80891516 0x4d402541f3808e 0x9ee0ae861b03e6 0x1af413d86310b85)))) (q (q (q (w 0x57430d80890bfe 0x3ec040427b808e 0xdbc27488fd0452 0xeac05483d50786) (w 0xf8c280842b0776 0x23f207dc009002e 0x29c498807500a2 0x1b5c31f827901f6)) (q (w 0x9ec28080b1048e 0x7cc06386cb0096 0x17fc0ae861b0012 0x24c207dc0470112) (w 0x11c30d802f0322 0x1c140b3868c8453 0x8a407d830f0de2 0x140404485ff0b86))) (q (q (w 0x186c0f980c70d96 0x7cc025813502ba 0x94c07dc15d0c36 0x186c2ff86f110e2) (w 0x7920f9c15d0112 0xc40b4818b13ba 0x4841c380a901c6 0x57c4c9842b0776)) (q (w 0xbc281830f0df6 0x17fc0048075009e 0x3ec33b875707fe 0x2c40448a8b00ce) (w 0x2e42f181350b86 0x7cc00b815d0c36 0x140c13c404f808e 0x4d42e1804f01aa))))) (q (q (q (q (w 0x1b5c31f80b90bc6 0x57407d86770c36 0x22430d8a8b022a 0x19dc122804702ba) (w 0x9ac542404f81f6 0x186c0448a8b0f76 0x45203ac04f02ba 0x11c0e54089808e)) (q (w 0x2e6023829c8153 0x45a06ac0470a51 0x11c12740fb808e 0x45e023818e822b) (w 0x1822090c04704a1 0x11c3d6415f808e 0x72e0238592831f 0x120f9c04713bd))) (q (q (w 0x11c01740058002 0x8a602387e2805f 0x2f202dc00100b5 0x404940bd8002) (w 0x916023856a8127 0xb52127c04708c5 0x11c1e642518002 0x86023802084a7)) (q (w 0x11c2000c00107e1 0x11c0bc4279808e 0x9ee02385be82f3 0x104a02cc04700b1) (w 0x11c1964285808e 0x5fe023817e853b 0x672026c0470099 0x11c08c419d808e)))) (q (q (q (w 0x4660588088808f 0x88a150c4470185 0x13dc16b4223821e 0xb3e2508048854f) (w 0xa0cfc159033d 0x37c10f42d18d46 0xb4e37c804881bf 0x6a216ac4ab0091)) (q (w 0x1061c184910082 0x3ea0d4c0e501f5 0x7a405c42d780a2 0xbbe51685e285cf) (w 0x122178c8070091 0x16bc4d242f38f0e 0x5aa17ac07d000e 0xbde033807d0a06))) (q (q (w 0x2bcc32a81e3031d 0x5540dd826304a6 0x78c11242fd89f2 0x19c55f8af30caa) (w 0xbf43cf848b04a6 0xbac0eb82f7015e 0x24003830f09f2 0xbd4281807d02de)) (q (w 0x2572003c26b0046 0x42011c7a1094e 0x6260f281bb0312 0x207c02484a10039) (w 0xc8409681350266 0x79400488350312 0xe2c28280c30a06 0x5bc1358067000e)))))))) (q (q (q (q (q (q (q (w 0xe342598322803b 0x2bcc3248abe8377 0x79428181e904a6 0x5bc003838b04d6) (w 0x20bc23e853a83af 0x6ec0eb81e382fa 0x140c27c81e5061e 0x5bc0f3801d04d6)) (q (w 0x6ec0f18233000e 0x20d40c481e503ce 0x9ac27c8503061e 0x1c1c58009003a) (w 0x16c414e401d82de 0x6260b7860d09f2 0x5bc00382e703c9 0x17a413a86f68377))) (q (q (w 0x6240dd84f90c92 0x7405880d3019a 0x1c1c581e503d2 0x18cc00840cd82de) (w 0x151a0bfc6fb02fe 0xe3423e8ac5020e 0x29c0bf837906f6 0x20d4066850304a6)) (q (w 0xac0f281e903ce 0x5bc003838b003a 0x2dc14c400784d6 0x1404061401d84ce) (w 0x9f4066c6070057 0x9f43d7868c820f 0x14c09785c282df 0x18fc07d8089017a)))) (q (q (q (w 0x18fc36b82650aea 0xac400e85e304fa 0x1a340b784050566 0x18d4251859a80a7) (w 0x4be22f82da817b 0x5be22e84f5030d 0x2c406381230c21 0x65c0b08121085e)) (q (w 0x12020b0c1450422 0x5bc22e81e50962 0x58417d82f9060a 0x3ac0a283e50292) (w 0x26620b0c62d0c52 0x1d043a884d9102e 0x52417d86af08be 0x2f605e804882df))) (q (q (w 0xf9405e825b037d 0x13d40b7862d0422 0x65c0b081db08ba 0x91c0a282f90292) (w 0xbec0a489070056 0x140c335402b828a 0xae07581450056 0xbc3a0872f0b35)) (q (w 0xbec0a481630876 0x168a015c1450056 0x7442ec83a10262 0x13d43a286af074a) (w 0xac3a881450a02 0x2f607585030c52 0x1abc0e8812b0bb1 0x1d44280874509ea))))) (q (q (q (q (w 0x3ac05e86110c52 0xae0158503028a 0x94a05ec1c30091 0x164401781618952) (w 0xe9c1e741638056 0x17403080050182 0xc6c10a81410272 0x9ac31480bf0e8a)) (q (w 0xac2c8802f02c6 0x58c135862903a6 0x65c0158591005e 0x65c21b8098800b) (w 0x16440b1826b0c52 0x1434b802f0056 0x296c1bd4005828a 0xbec17c81a30c5a))) (q (q (w 0x51434b88630b16 0x8ac316405d800a 0x26621d8adc80c3 0x164402e84a700c1) (w 0x140a280990056 0x1600281450876 0x1302015ca970171 0xadc0c7405d8422)) (q (w 0x2660f8825080c3 0x122060c1650229 0x1404403413994ee 0x58e25282528283) (w 0x5be30282790bfd 0xba0bfc337005d 0x814017418780e2 0x6ee13381148313)))) (q (q (q (w 0x2620dfcaab0091 0xc5c1954099894a 0x66e0cd802e83a7 0xba0ebc995005d) (w 0x16ec2ee40d981b2 0x32e065802e83b7 0x1772001c003005d 0xba0cec267033a)) (q (w 0x143c33a41e384be 0xbec002848883cb 0x2b140244005802e 0x7c60ff8318802f) (w 0x17c20ffc2450c35 0x27fc3d78205816a 0x128433a4215856e 0xb3c30d42258cee))) (q (q (w 0x129c33a42338c32 0x9463298116848b 0xc341ab81550411 0x123c1b0814d1376) (w 0x3541ca8a02829b 0x53415782c70592 0x94c075414d8d5e 0x19ec0c086f68413)) (q (w 0x96e098804a8303 0x23c50c836b0c65 0x76a132c0af0652 0x76e098804b0266) (w 0x76c2f98a510c81 0x1a4433382650d26 0xbc2aa835f0d02 0x76e28182090956)))))) (q (q (q (q (q (w 0xd34021844f03c1 0x213c0d987a7133a 0xdac319854701c2 0xf1438d8265016a) (w 0xd7c24780af0652 0x38610484ab005e 0x19f20c0c0ed0301 0x6ce0768269042a)) (q (w 0x2d4108825b0341 0x3840c081b304a2 0x386075850303b6 0x22406380bf0185) (w 0x10aa0edc0ed0367 0x8ec41881e1836a 0x19b2104c3c5071a 0x1b0a128c6c1050a))) (q (q (w 0x1a0c360866d0e16 0x188c066866c84b7 0x822070c0e1021e 0x140c070848f0e36) (w 0x175409885f281c3 0x30c1d2833d0742 0x199c34984d90a02 0x82628180e10d22)) (q (w 0x30c07682150e11 0x140c10481810a02 0xf7c4b740e181c2 0x3840754181941a) (w 0xadc212821681c3 0x8561c6820989b2 0x85e34181790d19 0x85c07680cd0ced)))) (q (q (q (w 0x5e407080670a06 0x4c42ed417980ce 0x1ebc02e827704cb 0x3b40bc86c10cda) (w 0x19c0708503042e 0x384083867682f3 0x3b406640e18a06 0x41e0fe80b8819b)) (q (w 0x33633d80cd0d21 0x11b20d0c04b0341 0x140418b80c3074a 0x16d41c7807106f2) (w 0x884390802f020e 0x140c07080cd0cce 0xd542f840cd82f2 0x8440d0421783fa))) (q (q (w 0x2cc10b85b28343 0x3b428080c30c0e 0xddc19c80c28167 0x3b416c80510a02) (w 0x38406680b3071e 0x3ac281817900ce 0x3360a583b08167 0xd92070c3b70091)) (q (w 0x8d4336414b8ca6 0x85e0738af482f3 0xb7a11ac30f015d 0x8e4360427787fe) (w 0x4cc41b842b024e 0x49e10b86030822 0x49c32a80a7106d 0x12040cb823b0682))))) (q (q (q (q (w 0xc3c2478805078a 0x1a440598ac90d5e 0x2b3402441278dee 0x49e0598ac9024e) (w 0x29c21588370645 0xf1438d823b0092 0x85e059830f091e 0x4c428280210185)) (q (w 0x1a4c08781a10cfa 0x4c42f482750262 0x6860ee80e28043 0x414052811901c5) (w 0x77441b83ff01ce 0x203c25c81930922 0x17a409a80d503d2 0xe34359826304ea))) (q (q (w 0xbc00386930c0a 0x39c3d7867d022e 0x12a401086530c0a 0x1a4c3758049157e) (w 0x8609380b3042e 0x1c2f1801d0ced 0x1d43918ad70262 0xc3c381841b158a)) (q (w 0x1414112401d8df6 0x3b429c805d0186 0x12840dc405d958a 0x7656282b5003a) (w 0x4d403ac35901a9 0x2b5c02784a10bc2 0x743d78225000e 0xc3c20d80ed00ba)))) (q (q (q (w 0x12456287030df6 0x19c09380b30042 0x2ac2010c15f003b 0x1762f38603068a) (w 0x4f4261803b07f9 0x148c01c89b905ca 0x4cc24585c703ea 0x3b432481e90972)) (q (w 0x1b7c136827100ba 0x93433d838d056e 0x1a4400e8a670bce 0x2cc37484a90caa) (w 0x9dc41b40398042 0x12e4245849103ba 0x4c4301835503d2 0x195415b838d0072))) (q (q (w 0x148c05986af0d22 0x203a01cc021003a 0x16c405c81e9025e 0x3142f9403b89b2) (w 0x2cc579803b0262 0xee00e80390042 0x178425382150bb5 0x176030852304ea)) (q (w 0x4f2052c5230411 0x2b0401b81ab0d6e 0x201c01180fb1372 0x2941c6839f021e) (w 0xec15b85230c92 0x9bc059801d0042 0x4c4030803904e6 0x8401c803b00ba))))))) (q (q (q (q (q (q (w 0x5ea011c01d0166 0xde34886ef159a 0xd6200bc523002d 0x12842f08649026a) (w 0x1c56a8ad7009e 0x14bc1348275044a 0x18438186fb006e 0x8c01b80170042)) (q (w 0x46a00bc0b3003a 0x10440c0801d860e 0x86340874d002e 0x16d40fe850507f1) (w 0x4c44e040238266 0x9ac33380c70796 0x8413e80230186 0x124111801707ea))) (q (q (w 0x9ac20188828043 0x12400b80210522 0x8e0d986668043 0x1dd40b6403784d6) (w 0x41c2da4039870a 0x5c01080368077 0x1cf419a853a8043 0x14b40244037891e)) (q (w 0x74c1bc40218042 0x4c41c680510baa 0x88c05f80c311a6 0x2b14579826b0cce) (w 0x8413580230d22 0xa8a011c0b3002e 0x2a5a027c0a7063a 0xc4202ec269048a)))) (q (q (q (w 0x13c0e682410676 0x13e247871b063a 0x38e01080170166 0x9ac07181db0449) (w 0x2cc00b80210046 0x2fc38480c281c7 0x5c071826b155e 0x38e25385f68187)) (q (w 0x1954135805d14cd 0x30c01080170166 0x12a4035405d8046 0x287c01985c680d7) (w 0x179c09881350c06 0x155433d80ed0212 0xd7c087806b056e 0x3241a085408067))) (q (q (w 0x4c441b85f1082e 0x155432f829504d2 0x2fc533838d0a5e 0x5c13580410066) (w 0x2cc01080230186 0x1c2c112403380ba 0x2b3401180c304d6 0x5c01080b30066)) (q (w 0x8609885e8802f 0x5a011c2d3002d 0x16e4039403389ea 0x17fa00cc25f0032) (w 0x128c360404184aa 0x24b4458405d8dde 0x1c4147407386f6 0x8c404940718722))))) (q (q (q (q (w 0x59402f8121022a 0xd604485dd006a 0xbfc00680130009 0x36033816a800b) (w 0x122009caa10091 0x1b4017405f82f2 0x24e07185fc80db 0xba061cab70fc9)) (q (w 0x68c01740e382d2 0x1f603e802e81cf 0xba076c173005d 0x704042407980f2) (w 0x4160ef802e810b 0xba084c203005d 0x704381410f83ce 0x1fe03f802e8233))) (q (q (w 0xba08dc201005d 0x20ac0174121904e 0x4be458802e824f 0xba09ec353005d) (w 0x26ac017416988b6 0x5ce479802e82d7 0xba0bdc98b005d 0xe2c0174181934a)) (q (w 0x68e3b7802e8327 0xba0d5c21d005d 0x2b0c01741b39172 0x76e578802e83a7) (w 0xba0bbc1c102ed 0x154401741df95d2 0x7d60e088a683cf 0xba0fec867005d)))) (q (q (q (w 0x21e401740118022 0x80e1da802e8403 0xba10ac87d005d 0x145c01741138226) (w 0x8764c9802e842f 0xba118c41b005d 0x1d640174239944e 0x286050802e8483)) (q (w 0xba122c2ed005d 0x203401741f783ee 0x35e06b802e849b 0xba12ac595005d) (w 0xe8c017425f8cca 0x9b6168802e84c7 0xba137c1c109b5 0x7041f540df81be))) (q (q (w 0x6e00d802e84e3 0xba116c22d005d 0xa6c017416782ce 0xa6014802e84e7) (w 0xba0fcc1f9005d 0x6640174125824a 0x1a6034802e8333 0xba012c025005d)) (q (w 0x114017406580ca 0x87e10f802e808b 0xba0f8c1f1005d 0x694017408b8116) (w 0x9d64a0802e834b 0xba016c02d005d 0x4fc017427791fa 0x9e60e08a0e827f)))))) (q (q (q (q (q (w 0x532003c007005d 0x1c4017414d8382 0x1ce039802e80e3 0x4a00cc019005d) (w 0xdc0d540138f0e 0x1bc01b8378805f 0xa140ff40378722 0x1c2c310406f8c32)) (q (w 0x2a8400b860d00de 0xe34017406f802e 0x1245628af3005f 0xf5c2ff41c180de) (w 0x7fe13484a10252 0x7fc094878f06c9 0x13c017823483ff 0x1bc0e0804903fe))) (q (q (w 0x4b41c6826e809f 0x1240538119100e 0x52a027c06f009e 0x13e037804f0252) (w 0x16aa01dc03b0d19 0x45c39182b5020e 0x1bc094812d0076 0x7340f9403b84d2)) (q (w 0x140338403063a 0x13c123803b091e 0x45a01dc04f0e9a 0x180c027c2b50b3e) (w 0x187c34882470252 0xb4c01dc0170076 0x244063815a80df 0x41e123803b09ee)))) (q (q (q (w 0x41c25080530531 0xec27b8091018e 0x128430d4053848e 0x14c07e41078c32) (w 0x14e03781070076 0x41a0adc2670aad 0x91c0488ac5124a 0xb2c23985208383)) (q (w 0x13940e0812915f2 0x10ac0fd83bb070e 0x1bec27b88a5039e 0x1401d806f014e) (w 0xec07e830f043a 0x70601d86f9009a 0x1020e6cac500dd 0x4a4329812d00ea))) (q (q (w 0xec0e086f90092 0x3f40e6821100a6 0x22941b440418076 0x12e2029c00506be) (w 0x12441c1834903a6 0x1884557860680eb 0x1c60c480708383 0x73637584a90455)) (q (w 0xd0c2ea82b90871 0x31c04482230262 0x91c27b80910c1a 0xd0c52b843883a7) (w 0x74c0e082b7021a 0xda412384f70122 0x63403a81cf106e 0x43601d804106be))))) (q (q (q (q (w 0x70601e87b309d9 0x105c0e084f70efd 0xe3408681290356 0x1d40e7883706d2) (w 0x10401d835f031a 0x1752086c03b01fa 0x16d409a804b0376 0x183425481650002)) (q (w 0x12e31586870d16 0x12c0e6806b0091 0xec02080530df2 0x57a025c10d061e) (w 0x1ae34586930952 0x1ac02484a90185 0x14c02581290ca6 0x10408686f9061e))) (q (q (w 0x12e01d80fd0076 0x14e3298a3f0f5d 0x6e425382650bed 0x13dc048815b11ae) (w 0x2bcc10880af157e 0x10401d824700de 0xec07e830f0096 0x12ba020c5010077)) (q (w 0xe940488131075e 0x17aa025c2470122 0x18340258a310702 0x12e020803b0166) (w 0x4ac3428a250ba9 0x12c12380410122 0x1be13482e280d7 0x68c2e580e50701)))) (q (q (q (w 0x4ac41080b10176 0x1c8c04385fe8187 0x30c02e806f0946 0x1fba02ec23d0252) (w 0x12c035805d0256 0x10612380410122 0x162403082850c41 0x2cc30682470c3e)) (q (w 0x52a025c0410076 0x4a4025405d850a 0x1a44142804080d7 0x1bc329818e80df) (w 0x91c348822100d6 0x8648d802080d7 0x104025812900b9 0x180c123804e8083))) (q (q (w 0x12c03581290082 0x1a44390868c8083 0x714115404b8082 0x104134852b0172) (w 0x1cbc377404f8096 0x12c2958041009e 0x1a4414280e08097 0x96a027c04b047a)) (q (w 0x9c202ec4ab048e 0x1752035c38d025a 0x1ac34981d10256 0x183434185010122) (w 0x12ac01d80b3048e 0x1be0258041009e 0x244052802100a5 0xa1402e8501071a))))))))) (q (q (q (q (q (q (q (q (w 0x10401d824700de 0x180a010c04f0096 0x56c46b85e70262 0x140403580910dee) (w 0x1a4430f86c10422 0x91c02784ab0042 0x12c020803b0166 0x84075803a8043)) (q (w 0x93a010c03b09ea 0xe642c3403b83d2 0x8403640418612 0x84281860a8097) (w 0x8a029c017009f 0x840ec8021044a 0x70c00b823280bb 0x1be02e84f900ba))) (q (q (w 0x1fc00381c3069d 0x17406b81a301ca 0x17602e826b00de 0x8402e80330c15) (w 0x174281802100da 0x13dc1a080268067 0x1be433384170192 0x10ac1af83690cfa)) (q (w 0x19ac0e7838d0be2 0xcc305801700ea 0x840368021016a 0x5c0ec402789ea) (w 0x492013c021004e 0x294310405d871a 0x1834308838d00ba 0x9c01980170c3e)))) (q (q (q (w 0xbc02ec02709f2 0xc2c4b2402f8066 0xd2428289530efe 0xe34003817d0356) (w 0x9c01980d70346 0x13e4017805d00fe 0x140c013826b004e 0x2aac19f4027804e)) (q (w 0xbe01381190042 0x9c01781c30099 0x186425480bc805f 0x5c010860b004e) (w 0x17612486748067 0x2aaa037c0270042 0x2f4037c06f0042 0x1ac10486ea80eb))) (q (q (w 0x1a2c374838d04d6 0xbc01380750952 0xbe019806f0386 0xba019c2490c31) (w 0x1cba027c017009e 0xba03ac02107c2 0x18433e40878a06 0x1d433b806b0b3e)) (q (w 0x84333804f004e 0xbc281802f01d6 0x9c043867a804f 0xe6c1b440278042) (w 0x13e4037402f86be 0x4b42d9404f804e 0x13d4027406183de 0x19c09c4027804e))))) (q (q (q (q (w 0x2aac013805e809f 0x9c006405f8042 0x1bec01081be801b 0x34135406f804e) (w 0x140c02f400d80de 0x5c179400d801a 0x14c00b8aa1004e 0x4e0138012802f)) (q (w 0x14e013802103c9 0x5c011805f89f2 0x4e00b84f50026 0x4a00bc80704a5) (w 0x27fc55f40238252 0xc3c5798093015e 0x12c281800d004e 0x3601182530026))) (q (q (w 0x3433d85030ca9 0x3612980270042 0x201c25585030cd9 0x9c0108253001a) (w 0x13d402f82d3001b 0x140c178400d801a 0x8402981be8027 0x84006826a8043)) (q (w 0xa2c006c00d01d6 0x8e10d800c8043 0x32013c2bf0019 0x69c006404b857a) (w 0x17e073800c80a7 0x32037c0f70019 0x3bc006407581e6 0x24e07a800c810f)))) (q (q (q (w 0x32052c0f10019 0xaa400640b3854a 0x30e162800c8173 0x32064c2ad0019) (w 0xb0c00640d78336 0x39e160800c81c3 0x32077c29f0019 0x225400640f1905a)) (q (w 0x3d6414800c81e7 0x3204fc09f0019 0x4f400640f78a62 0x4960c0800c821b) (w 0x3209ec1930019 0x2624006414b83ae 0x5f64fd800c82b7 0x320c0ca230019))) (q (q (w 0x25e4006418d8366 0x5de0bb800c8327 0x320cdc1df0019 0x2b9c00641a395b2) (w 0x6ce23b800c834f 0x320ddc1e70019 0x107400641bf8e76 0x716559800c8383)) (q (w 0x320e6c3d10019 0xf4c00641d186ce 0x75e100800c83a7 0x320ecc2030019) (w 0x85400641ad835a 0x79612e800c83bf 0x320f3c24b0019 0x85c00641138226)))))) (q (q (q (q (q (w 0x7fe11c800c83f7 0x32050c0a10019 0xa2400640d981b2 0x80e1f3800c8403) (w 0x32104c57f0019 0x93400642119322 0x85e1f6800c842b 0x3210dc3dd0019)) (q (w 0x28c006421d8a3e 0x88612a800c8147 0x3207fc0ff0019 0xf64006422384da) (w 0x6e00d800c844b 0x32115c22d0019 0x9cc006416782ce 0x2e005800c845b))) (q (q (w 0x32014c0290019 0x1a400641f983f2 0x96012800c80d3 0x320f5c1eb0019) (w 0x114006406580ca 0x7c60f8800c808b 0x32016c02d0019 0x2aec00641438286)) (q (w 0x8d613b800c8467 0x32001c0030019 0x32c00642398502 0x360cf800c8197) (w 0x42010c0210069 0x52e0a58035824e 0x5aa0cfc5050015 0x8820b5c03505ae)))) (q (q (q (w 0x1f40a5423d852e 0x27c0f580c9028e 0xa3414b8210813f 0x285c06180b30046) (w 0x3ec028823501b2 0x1fec092414b81ca 0x91e401860a8423 0x59a065c0cb0121)) (q (w 0x19c4ed424b886a 0x434092424d8122 0xa40d942558422 0x1440014029940e) (w 0x6ce04485dd01ca 0x286401a831f093d 0x201424780a103ce 0xc3c12a403580be))) (q (q (w 0x7b60f683728143 0x95603a80a502a1 0x63600a80e10319 0xa016c02d05d1) (w 0x6e0d2801b00f2 0x125c10783f70a91 0x2cc01182871432 0x1fc001420f8412)) (q (w 0x96c050801a84b7 0x10ac18a82e884b7 0x7f4407425d8a7e 0x9740b3826303fb) (w 0x12240fd81eb063e 0x28400181df03b2 0x352132c30f00be 0x2d42f8867d0576))))) (q (q (q (q (w 0x91e123861e84db 0x3ec46980e90409 0x200404f40e98122 0x38414682970442) (w 0xc05c80c903d6 0x2e414b81668173 0x2e6132805f0192 0x90204fc22b013d)) (q (w 0x27c05c8263047a 0x99402f81eb0192 0x1f41928378813f 0x285c099820a80fb) (w 0x2e611a8127042a 0x974215841103ad 0xba418a80b9063e 0x7ec244816703f2))) (q (q (w 0x281c1ea40e1861e 0x4bc1ae810b06e2 0xba403e839d0626 0x7ec070838d0332) (w 0x27c115830f0912 0x41203ec0a100be 0x892070c18b030a 0x2cc07c809d0822)) (q (w 0x1624327409d81ee 0x27c04e82af0296 0x17c022822b00fa 0xd240ee80aa808b) (w 0x7c1c480110506 0x1cc09e8121083e 0x1441258235024e 0x17c07281b301f6)))) (q (q (q (w 0x27c02281670052 0xc84166401f8456 0x7c14b80b28053 0x1140b3805f00fa) (w 0x7c08381ae803f 0x105c018401f808a 0x4dc0ee81a1106e 0x12c1218a17140e)) (q (w 0x424011815b0166 0x29bc03881fd02d6 0x17c00f81f1006a 0x8ac03e809f01ca) (w 0x4d432f864e803f 0x285c06c803f0106 0x2cc15780c30412 0x84402f807d052e))) (q (q (w 0x2fa00fc01f013e 0x554166402380fa 0x7fc0b98241014a 0x91a018c05f027e) (w 0xc40f4826d0196 0x7e04f801f0046 0x8e1b6853f0855 0x272018c00303b2)) (q (w 0x125c01880b90046 0x2840b3834b039e 0x17c244895903f6 0x102011c30f003e) (w 0xc60e7851b0a32 0x441cf8a7f026d 0x46079842b044a 0x11a400c8195026d))))))) (q (q (q (q (q (q (w 0x6d420484270116 0x14402b80110822 0xc40c1830301d2 0x7c400f873109ee) (w 0x7ac13140118046 0x6602f81df03fa 0x14840c0823f03a1 0x66441b840b077e)) (q (w 0x7ec153801912ca 0x78c02f848912b2 0x7c4187801f071a 0x3f405080110046) (w 0x660168011803e 0x4840b389470165 0xeb41c6820b01e2 0x4f406c82150356))) (q (q (w 0x1fc1af805f0446 0x44115801f825a 0xb615581028047 0xb402482ab040d) (w 0x7a406c812b041e 0x24c0a4817300f2 0x694036801b024a 0x8c00c801100be)) (q (w 0x6e12d80108033 0x169c00d801f0421 0x4600c8011034a 0x744071817b04c1) (w 0x2cc0618027140e 0x105c477401980be 0x744215809502b6 0x77409a8a0701f2)))) (q (q (q (w 0x1e5200dc38d0262 0x12c0c982a10a72 0x6c0bf813701ca 0x640b381db0a0a) (w 0x8cc0cd80b3037a 0xc3c0fd89590462 0x17c008800704d6 0x8cc18788008033)) (q (w 0x1c00181df039a 0x9aa00fc05f0022 0x640088211061e 0x39c1054019803e) (w 0x14408740238226 0x9d4108402d81f6 0xc3c049806f000e 0x64008801f04d6))) (q (q (w 0x12540d08136800f 0x5ec070811b0c4a 0x1c061818d02d2 0x25c0f581d90006) (w 0x77c02f821b0136 0xd94062867c8023 0x66157802302de 0x54c11683650169)) (q (w 0xc01281870032 0x41200cc1d9055e 0x8e0db801f88ae 0x86c0f581d9002a) (w 0x1c02f801102ce 0x5408d8168802b 0x2400880190106 0x1c001810d0436))))) (q (q (q (q (w 0x4600380eb00be 0x98c10f849303a9 0xc0ef81eb051a 0x17c0038011048a) (w 0x1f2c23085ea8007 0x30c0e940118c42 0x29403a8151044e 0x97c219837a802b)) (q (w 0x2cc07b80ff0302 0x7a406a401983ae 0x28c01381d102d2 0x7dc00a8019055e) (w 0x9602f8003000e 0x4140c381b70051 0x942ad8457021e 0x1c0fb80150032))) (q (q (w 0x36200cc05f0006 0x960b4811b06b6 0x3fc013c4570279 0x5410882090053) (w 0xc02f8019004a 0x115c0164025800e 0x19c07282af0022 0x17c00c80150422)) (q (w 0xa401280070006 0x84402f8007002a 0x74a008c0030032 0x5e200ac0c30642) (w 0x96157804906ca 0x2cc10680fb0361 0x14040488015004a 0x5cc087805100ca)))) (q (q (q (w 0x2403480ed142e 0x1c00c80670022 0x4602f800301ca 0x5aa00ac0a30069) (w 0x29403a81bb02a2 0x1c0fb80e5001a 0x227c00d8136801b 0x5fc122838d01be)) (q (w 0x17c00381f714de 0xc00a800d0006 0x2862006c05f0022 0x56402848f03ce) (w 0x17c006801f0421 0x9a00cc0070006 0x84400c818906b6 0x440038003001a))) (q (q (w 0x834033877a8033 0x2864048804b0166 0x3b450b821f0a02 0x34108842d0032) (w 0x17c00882450006 0x140c00380eb000e 0xe9406d4003800e 0x1c27a8002801b)) (q (w 0x460a180ea8007 0x66001800701ae 0x28c0b3802303a5 0x1c00180190286) (w 0x4200cc00701d6 0xc003801902b2 0x1c06f81428023 0x1c07580110006)))))) (q (q (q (q (q (w 0x132001c0070a06 0xa003c00300ce 0x2dc0dc4011809a 0xc25485dd046e) (w 0xe404085908033 0x2c42f08afd0276 0xaac2e0820d0122 0x15438c895b022a)) (q (w 0x6402881c9038e 0x12a43be86e904d2 0xc3c0018049100e 0x1740018033000e) (w 0x22f41bc401b8006 0xa00fc0510006 0x234c2a940238492 0x1aec47b85c0804b))) (q (q (w 0x94013c06300aa 0x8740018023146e 0xcc18780070036 0x19c001805d0006) (w 0x15409a85c0800f 0xc15585e10152 0x72446987d48037 0x12430c80030036)) (q (w 0x8e0aa81ec8037 0xd1c011847d03d5 0x7a44038391147a 0x12400181ef0b82) (w 0x4600880070036 0x1c008819703d5 0x1c40186e8800f 0x1240e38018800f)))) (q (q (q (w 0x92430c8003000e 0x19c001805d0006 0x462ad81d2800f 0x33200cc1a9000d) (w 0x954046871d00b6 0x181c048813b0b22 0x8bc00c80550b82 0x1b4c31d830f0ff6)) (q (w 0x394001827b0d76 0x2dc1e04019800e 0x6a401386e90112 0x8743758019146e) (w 0x1c0728003061e 0xc01980030492 0x9341ff811c8033 0x1441bb834107f6))) (q (q (w 0x16cc3be839101f6 0x12a413d80010cda 0x189c33886750c16 0x39418780030032) (w 0x19c001804d000e 0xf40ab80488033 0xba4198837502fa 0xda411d816d05c2)) (q (w 0x150c1a883f7077e 0x8e43a080ef0a8e 0xc3c0018805091e 0x394001827b009a) (w 0xcc0338019000e 0x1c3a003c0670006 0x84c2ee40198c0e 0x8e39780028037))))) (q (q (q (q (w 0x960478285133d 0xc01281630c35 0xc16a8250804b 0x9e00384f500ce) (w 0x9c03381390005 0xa627a8006804f 0x11a016c501000d 0x9c2018c0670e5e)) (q (w 0xa01ac38d026a 0xc601480250062 0x224142814d04fd 0xb404880c70062) (w 0x1c00180250052 0xc63978676804b 0xa01cc4230005 0x19c4313860b0132))) (q (q (w 0xd42b7403f804a 0xc01f86770bba 0x1c01380290c16 0x8640f04035804a) (w 0x8c33b848f0722 0x9c01a888b00ce 0xc01284210c16 0x95c0244023800e)) (q (w 0x9e00d8006804b 0x1c01180250c41 0xc01386130956 0x8c0af86c2804b) (w 0xd6012800300c6 0xa401a81c70055 0x96001802500c6 0x1884309825705a9)))) (q (q (q (w 0x8c0038003004a 0x2240998a8a804b 0x6442808091018e 0x6c0018253094a) (w 0x23e4048401b800e 0x44400f802d062e 0x1c012801b0032 0x18f40e54019804e)) (q (w 0xcf42e681310bd6 0x185427a87cb0c3e 0x1c0118621005a 0x42d940198032) (w 0x12ac0af867c8003 0x8c00c80030cda 0x19f429180308037 0x7e00c80230006))) (q (q (w 0x20dc2f883ff0019 0x24433e8523016a 0x6c00f84210a02 0x1c01180190c16) (w 0x1a006c503000f 0x13e400340198a0a 0x3400b80028037 0x8e05e8006803f)) (q (w 0x1a012c34b0389 0x9e001802304f2 0xa6053823b106d 0x1bac1d088e30371) (w 0x1b243be83a50052 0x6c006830f0dd2 0x9c00180230952 0xca00cc01f0032)))))))) (q (q (q (q (q (q (w 0x640e18003001a 0x51410d4007800e 0x70446e85ce801b 0x66049806f01ea) (w 0x3600382010019 0x9c200dc5af015d 0xdc091874106da 0x7e28080d1086a)) (q (w 0x20f2011c12d000d 0x9e1878059015e 0x2a5c014c18f0d81 0x94c255880709ea) (w 0x8c0428217055e 0x1c001800d0402 0xb613c80488057 0x6e03380030036))) (q (q (w 0xc611981450191 0x121c02181e50245 0x6b41018937037a 0x1c00d803100a6) (w 0x33c04281228037 0xac011801b001e 0x1c09480070006 0x442498936801f)) (q (w 0x7ac06481d30906 0x17f400f86c48023 0x94c25481190dd2 0x1c001850109ee) (w 0xc01782708037 0xa4c2f0401f871a 0xc27a86750b82 0x24e4226880e8057)))) (q (q (q (w 0x7ac06481d30022 0x12e422883008023 0x4401d838d101e 0x57400f802b05d2) (w 0x6c12984a9094a 0x1c007812d0006 0x360038129001a 0x460128503061d)) (q (w 0x5dc0df806b0059 0x68c0188129019e 0x70c27c80110466 0x1c001800f001a) (w 0x45c28a85c8801b 0x504129400f872e 0x3400380030c2e 0x6e41e80588023))) (q (q (w 0x16400781ef0b51 0x4a400d80af003f 0x13d4187812d0006 0x34004821b032e) (w 0xe340264009800e 0x242768067007a 0x1c006800309ea 0x12425580288013)) (q (w 0xdac2a382af00ce 0x2432f804f091e 0x197c007401b8006 0xc094801b001f) (w 0x6e0038009025a 0xe3439782ef0ddd 0x13b4058803d00ce 0x3400380030036))))) (q (q (q (q (w 0x2600480110122 0x34c2768503002d 0xc003800d0012 0x2ca004c0070256) (w 0x53c0a28151059a 0x24c043806f028e 0x5d2006c0070012 0x1c004806f09ea)) (q (w 0x65c27c80268023 0x4627a80030022 0x1bc47a8197003d 0x4400184f5061e) (w 0x8c0038009010e 0x3bc243401189f2 0xdac1a688230726 0xc02783c5091e))) (q (q (w 0x44003800900de 0x4c043800e802f 0xc0118011002e 0x4ac003800900ce) (w 0x3cc056400f800e 0x641c4840909ca 0x13e4153811f05ba 0xc27a84f7005e)) (q (w 0x3c0048093010e 0x2b4c0d34011800e 0x93a009c09300de 0x5e096883d033e) (w 0xc008806b0026 0x46003800f0012 0xc27c81610055 0x89a009c007025a)))) (q (q (q (w 0x24c0378003002e 0x4400780070012 0x2c17440098026 0x1ec1938379064a) (w 0x4c0088007001a 0x4ac0078009071a 0x2607e8007800e 0x3aa005c007017d)) (q (w 0x99c336400d800e 0x99c305400f8bb6 0x81c02440118b9a 0x1aea00bc0b70027) (w 0x1c211866d0042 0x30430c40198006 0x6600180190c16 0x6400780390021))) (q (q (w 0x3e006800b083e 0x19f405a81cb0be1 0x1c135800e8023 0x1ad419586ee801f) (w 0x178a00cc0031202 0xc00c801b9202 0x1e7c09681f48033 0x123c00e808f002a)) (q (w 0x1c7200ac0070006 0x45c08a812902ca 0x4c00ec0030176 0x2c0488019002a) (w 0x1c00180eb100e 0x3e004800f0cbe 0x19ec2e98ad10005 0xc743cb81f28027)))))) (q (q (q (q (w 0x19dc008848f015e 0x197c007867b0026 0x1c13580070012 0x1bbc2b28228801f) (w 0x24448086770bc6 0x9ac00180090cbe 0x46005800d000e 0x14ec1998411026d)) (q (w 0xbc06e838d106e 0x34008848f0016 0xfa40244011801e 0xc01083b88027) (w 0x19f200ac049000e 0x4400a801980ee 0x56003826b001a 0x4400a80170031))) (q (q (w 0x67200ac00704d6 0x12a433a85e1016e 0x9ac0068003002a 0x4c0014015800e) (w 0x4400a89b1000e 0x1b9412c86ee8023 0x24006865f1202 0x9ac00580910006)) (q (w 0x197c001801b000e 0x4e003826b0012 0x5614282930b8d 0xdc00a82850bcd) (w 0x3400480110006 0x16ca009c013001e 0x240433b803707e6 0xc00985d30cf6)))) (q (q (q (w 0x34004865f0022 0x3e003800f04d6 0xee410382590201 0x24001800b0122) (w 0x3c003826b001a 0x2c00e80908027 0x2432f800f0022 0x56003826b001a)) (q (w 0x4c00a82490bc1 0x9b2006c00d0006 0x44001800d00c2 0x36007800704d6) (w 0x4d439281710b55 0x2c04880c70262 0x2005c00d0006 0x19c4313800d026a))) (q (w 0x2c00186750952 0x91a000c00701d6 0x4d42d681ef0012 0x9ac0018001001a) (w 0x4ac0064001800e 0x50002 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h45 h80 h95 h96 h109 h112 h117 h123 h128 h184
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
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
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u179 := (R Z3784 u205 205)
  have good : Claims4 f s2574920 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z1214,(R u45 Z2335 45),Z3958⟩,⟨Z347,(R Z1441 u96 96),(R (R (R u117 Z2747 117) u119 119) u125 125),Z4052⟩,⟨(R Z670 u109 109),(R u34 Z1723 34),(R u127 (R u123 Z3061 123) 127),(R Z670 u109 109)⟩,⟨(R u82 Z997 82),(R u112 Z2039 112),Z3495,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z118 65),Z1274,(R u63 Z2401 63),Z3980⟩,⟨(R u65 Z452 65),Z1490,(R u63 Z2811 63),Z4091⟩,⟨(R u80 Z755 80),Z1779,(R Z3123 u128 128),(R u80 Z755 80)⟩,⟨Z1063,Z2060,Z3849,Z1063⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1329 82),(R u98 (R u82 Z2586 82) 98),Z4010⟩,⟨Z528,Z1534,Z2919,Z4112⟩,⟨(R u18 (R u1 Z840 1) 18),Z1852,(R (R Z3224 u125 125) u128 128),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1129,(R u98 Z2161 98),Z3912,Z1129⟩⟩,⟨⟨Z319,(R Z1388 u95 95),Z2652,Z4031⟩,⟨(R u80 Z598 80),(R u32 Z1617 32),Z2998,Z4150⟩,⟨Z917,Z1971,(R (R u63 (R Z3247 u59 59) 63) u191 191),Z917⟩,⟨(R Z1178 u119 119),(R u112 Z2255 112),Z3934,(R Z1178 u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1229 u96 96),(R u112 Z2367 112),Z3963⟩,⟨(R u80 Z399 80),(R Z1446 u96 96),(R (R (R u117 Z2752 117) u119 119) u125 125),Z4058⟩,⟨(R u80 Z700 80),(R u98 Z1735 98),Z3071,(R u80 Z700 80)⟩,⟨(R u82 Z1007 82),Z2043,Z3525,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1283,(R u112 (R u80 Z2479 80) 112),Z3984⟩,⟨Z489,(R (R Z1497 u95 95) u125 125),(R u63 Z2824 63),Z4097⟩,⟨(R u112 (R u80 Z807 80) 112),Z1793,(R u63 (R u45 Z3136 45) 63),(R u112 (R u80 Z807 80) 112)⟩,⟨Z1070,Z2088,Z3895,Z1070⟩⟩,⟨⟨(R u65 Z239 65),Z1344,(R (R Z2619 u59 59) u179 179),Z4014⟩,⟨Z543,Z1546,(R (R Z2935 u59 59) u185 185),Z4118⟩,⟨(R u82 (R u65 Z866 65) 82),(R u117 Z1881 117),(R Z3228 u125 125),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1148,(R (R Z2191 u59 59) u171 171),Z3917,Z1148⟩⟩,⟨⟨Z332,(R u32 Z1401 32),Z2690,Z4036⟩,⟨(R u45 Z622 45),(R (R u32 (R Z1630 u16 16) 32) u160 160),Z3010,Z4156⟩,⟨Z948,(R Z1984 u167 167),(R u63 Z3269 63),Z948⟩,⟨Z1182,Z2265,Z3939,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1248,(R u112 Z2371 112),Z3968⟩,⟨(R u1 Z420 1),Z1457,(R u117 Z2782 117),Z4063⟩,⟨Z735,(R u98 Z1740 98),(R (R Z3093 u59 59) u188 188),Z735⟩,⟨(R u82 Z1011 82),Z2047,Z3613,(R u82 Z1011 82)⟩⟩,⟨⟨(R Z190 u66 66),(R u18 Z1290 18),(R Z2513 u53 53),Z3990⟩,⟨Z512,(R u32 Z1501 32),Z2898,Z4101⟩,⟨(R u112 (R u80 Z816 80) 112),(R u98 Z1826 98),(R Z3198 u190 190),(R u112 (R u80 Z816 80) 112)⟩,⟨(R u82 Z1103 82),(R Z2116 u109 109),Z3900,(R u82 Z1103 82)⟩⟩,⟨⟨Z300,(R (R Z1367 u59 59) u155 155),(R u123 Z2628 123),Z4020⟩,⟨Z551,(R u63 (R u32 Z1560 32) 63),Z2947,Z4123⟩,⟨(R u82 Z903 82),(R u98 Z1936 98),(R u63 Z3235 63),(R u82 Z903 82)⟩,⟨(R Z1154 u151 151),(R u123 Z2204 123),Z3922,(R Z1154 u151 151)⟩⟩,⟨⟨Z336,(R u32 Z1411 32),Z2695,Z4042⟩,⟨Z650,(R u34 (R u1 Z1663 1) 34),Z3016,Z4164⟩,⟨Z961,Z1997,Z3318,Z961⟩,⟨(R u32 Z1191 32),Z2269,Z3944,(R u32 Z1191 32)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1264,(R u63 (R u45 Z2394 45) 63),Z3975⟩,⟨(R u65 Z443 65),(R Z1473 u157 157),Z2793,Z4081⟩,⟨(R (R Z749 u16 16) u143 143),Z1752,(R u123 Z3100 123),(R (R Z749 u16 16) u143 143)⟩,⟨(R Z1046 u53 53),(R u112 Z2054 112),Z3756,(R Z1046 u53 53)⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1316 82),(R u34 (R u18 Z2560 18) 34),Z3996⟩,⟨Z519,Z1510,(R (R Z2909 u119 119) u128 128),Z4107⟩,⟨Z830,(R u98 Z1837 98),Z3220,Z830⟩,⟨(R u82 Z1114 82),(R u98 Z2151 98),Z3905,(R u82 Z1114 82)⟩⟩,⟨⟨Z310,Z1381,Z2636,Z4026⟩,⟨Z562,(R u63 Z1569 63),Z2966,Z4146⟩,⟨(R u82 Z910 82),(R u98 Z1948 98),(R u63 Z3240 63),(R u82 Z910 82)⟩,⟨Z1161,Z2231,Z3927,Z1161⟩⟩,⟨⟨Z343,Z1428,(R u117 Z2732 117),Z4047⟩,⟨(R Z666 u109 109),(R u98 (R u65 Z1689 65) 98),(R u127 (R u123 Z3051 123) 127),(R Z666 u109 109)⟩,⟨Z967,(R (R Z2009 u111 111) u119 119),Z3488,Z967⟩,⟨(R u32 Z1199 32),(R (R u45 Z2299 45) u173 173),Z3950,(R u32 Z1199 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1215,(R u45 Z2336 45),Z3959⟩,⟨Z348,(R Z1442 u96 96),(R (R (R u117 Z2748 117) u119 119) u125 125),Z4053⟩,⟨Z671,(R u34 (R Z1729 u2 2) 34),(R u127 (R u123 Z3062 123) 127),Z671⟩,⟨(R u82 Z998 82),Z2040,Z3496,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z125 65),Z1277,(R u63 Z2402 63),Z3981⟩,⟨Z455,(R Z1494 u95 95),(R u63 Z2814 63),Z4092⟩,⟨(R (R Z776 u95 95) u111 111),Z1789,(R u63 Z3125 63),(R (R Z776 u95 95) u111 111)⟩,⟨(R u117 Z1064 117),Z2064,Z3854,(R u117 Z1064 117)⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1331 82),(R u98 (R u82 Z2587 82) 98),Z4011⟩,⟨Z529,Z1535,Z2922,Z4113⟩,⟨(R u82 (R u65 Z859 65) 82),(R u45 Z1854 45),(R (R Z3225 u125 125) u128 128),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1132,Z2166,Z3914,Z1132⟩⟩,⟨⟨Z320,Z1394,Z2678,Z4032⟩,⟨Z615,(R (R u32 (R Z1627 u16 16) 32) u160 160),Z3001,Z4152⟩,⟨Z922,(R Z1979 u167 167),(R u63 Z3265 63),Z922⟩,⟨(R (R Z1179 u95 95) u119 119),(R u112 Z2256 112),Z3936,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1234 u96 96),(R u112 Z2368 112),Z3964⟩,⟨Z402,Z1447,Z2753,Z4059⟩,⟨(R u80 Z701 80),(R u98 Z1736 98),Z3085,(R u80 Z701 80)⟩,⟨(R u82 Z1008 82),Z2044,Z3555,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1285,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3985⟩,⟨Z501,(R Z1498 u125 125),(R u63 Z2826 63),Z4098⟩,⟨(R u112 (R u80 Z810 80) 112),Z1795,(R u63 Z3137 63),(R u112 (R u80 Z810 80) 112)⟩,⟨(R u18 Z1077 18),Z2094,Z3896,(R u18 Z1077 18)⟩⟩,⟨⟨Z262,(R (R Z1363 u59 59) u155 155),(R (R Z2620 u59 59) u179 179),Z4016⟩,⟨Z544,(R Z1547 u96 96),(R (R Z2938 u59 59) u185 185),Z4120⟩,⟨(R u18 (R Z900 u2 2) 18),(R u117 Z1894 117),(R Z3229 u128 128),(R u18 (R Z900 u2 2) 18)⟩,⟨(R Z1150 u151 151),(R (R Z2193 u59 59) u171 171),Z3918,(R Z1150 u151 151)⟩⟩,⟨⟨Z333,Z1404,Z2691,Z4037⟩,⟨(R u45 Z628 45),(R (R u32 (R Z1631 u16 16) 32) u160 160),Z3012,Z4157⟩,⟨Z949,Z1985,(R u63 (R u32 Z3271 32) 63),Z949⟩,⟨(R u32 Z1184 32),(R u112 Z2266 112),Z3940,(R u32 Z1184 32)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1256,Z2374,Z3969⟩,⟨(R u1 Z423 1),(R Z1469 u157 157),(R u117 Z2783 117),Z4064⟩,⟨Z737,(R u98 Z1742 98),(R (R Z3094 u59 59) u188 188),Z737⟩,⟨(R u82 Z1012 82),(R u112 Z2051 112),Z3632,(R u82 Z1012 82)⟩⟩,⟨⟨(R u1 Z200 1),(R u18 Z1297 18),(R u117 Z2525 117),Z3992⟩,⟨Z513,(R u32 Z1502 32),Z2901,Z4102⟩,⟨(R u112 (R u80 Z818 80) 112),(R u98 Z1827 98),(R Z3199 u190 190),(R u112 (R u80 Z818 80) 112)⟩,⟨(R u82 Z1107 82),Z2117,Z3901,(R u82 Z1107 82)⟩⟩,⟨⟨Z302,Z1370,Z2630,Z4021⟩,⟨Z555,(R u63 (R u32 Z1562 32) 63),(R u123 Z2953 123),Z4141⟩,⟨(R u82 Z906 82),(R u98 Z1937 98),(R u63 Z3236 63),(R u82 Z906 82)⟩,⟨(R Z1155 u151 151),(R u123 Z2206 123),Z3923,(R Z1155 u151 151)⟩⟩,⟨⟨Z340,(R u32 Z1412 32),Z2696,Z4043⟩,⟨Z652,(R u34 (R u1 Z1666 1) 34),(R u127 (R u123 Z3045 123) 127),Z4165⟩,⟨Z962,(R (R Z2005 u111 111) u119 119),Z3324,Z962⟩,⟨Z1192,Z2273,Z3945,Z1192⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1268,(R u63 (R u45 Z2396 45) 63),Z3977⟩,⟨(R u65 Z446 65),Z1478,Z2794,Z4082⟩,⟨(R Z750 u143 143),Z1763,(R u123 Z3105 123),(R Z750 u143 143)⟩,⟨Z1051,(R u112 Z2055 112),Z3765,Z1051⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1319 82),(R u34 (R u18 Z2561 18) 34),Z4005⟩,⟨Z522,(R u32 Z1516 32),(R (R Z2910 u119 119) u128 128),Z4108⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1839 98),Z3221,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1115 82),(R u98 Z2154 98),Z3906,(R u82 Z1115 82)⟩⟩,⟨⟨Z314,(R u123 Z1382 123),(R u123 Z2640 123),Z4027⟩,⟨Z565,(R u63 Z1571 63),Z2989,Z4147⟩,⟨(R u82 Z912 82),(R u98 Z1950 98),(R u63 Z3244 63),(R u82 Z912 82)⟩,⟨Z1167,Z2233,Z3928,Z1167⟩⟩,⟨⟨Z344,Z1429,(R u117 Z2733 117),Z4048⟩,⟨(R Z667 u109 109),(R u98 (R u65 Z1692 65) 98),(R u127 (R u123 Z3055 123) 127),(R Z667 u109 109)⟩,⟨Z969,(R (R Z2010 u111 111) u119 119),Z3489,Z969⟩,⟨(R u32 Z1200 32),(R (R u45 Z2300 45) u173 173),Z3954,(R u32 Z1200 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1218,(R u45 Z2337 45),Z3960⟩,⟨Z349,(R Z1443 u96 96),(R (R u117 Z2749 117) u119 119),Z4054⟩,⟨(R (R Z694 u16 16) u142 142),(R u98 Z1730 98),(R u127 (R u123 Z3063 123) 127),(R (R Z694 u16 16) u142 142)⟩,⟨(R u82 Z999 82),Z2041,Z3500,(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z126 65),Z1280,(R u112 (R u80 Z2474 80) 112),Z3982⟩,⟨Z459,(R (R Z1495 u95 95) u125 125),(R u63 Z2815 63),Z4095⟩,⟨(R u80 Z804 80),Z1790,(R u63 (R u45 Z3127 45) 63),(R u80 Z804 80)⟩,⟨(R u117 Z1065 117),(R u45 Z2076 45),Z3866,(R u117 Z1065 117)⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1332 82),Z2594,Z4012⟩,⟨Z530,Z1536,(R (R Z2933 u59 59) u185 185),Z4116⟩,⟨(R u82 (R u65 Z862 65) 82),(R u45 Z1867 45),(R (R Z3226 u125 125) u128 128),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1136,Z2170,Z3915,Z1136⟩⟩,⟨⟨Z329,(R u32 Z1399 32),Z2679,Z4033⟩,⟨Z618,(R (R u32 Z1628 32) u160 160),Z3003,Z4154⟩,⟨Z935,(R Z1982 u167 167),(R u63 Z3266 63),Z935⟩,⟨(R (R Z1180 u95 95) u119 119),(R u112 Z2261 112),Z3937,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1235,(R u112 Z2369 112),Z3965⟩,⟨Z406,Z1452,(R Z2776 u53 53),Z4061⟩,⟨(R u80 Z713 80),(R u98 Z1737 98),Z3086,(R u80 Z713 80)⟩,⟨(R u82 Z1009 82),(R u112 Z2045 112),Z3559,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1286,Z2488,Z3986⟩,⟨(R Z506 u66 66),(R (R Z1499 u95 95) u125 125),Z2859,Z4099⟩,⟨(R u112 (R u80 Z812 80) 112),Z1796,(R u63 (R u45 Z3140 45) 63),(R u112 (R u80 Z812 80) 112)⟩,⟨(R u18 Z1081 18),(R Z2111 u109 109),Z3897,(R u18 Z1081 18)⟩⟩,⟨⟨(R Z294 u66 66),(R (R Z1364 u59 59) u155 155),(R u123 Z2622 123),Z4017⟩,⟨Z546,(R Z1552 u96 96),(R u123 Z2940 123),Z4121⟩,⟨(R u82 Z901 82),(R Z1900 u109 109),(R u63 Z3232 63),(R u82 Z901 82)⟩,⟨(R Z1151 u151 151),(R (R Z2195 u59 59) u171 171),Z3919,(R Z1151 u151 151)⟩⟩,⟨⟨Z334,(R u32 Z1406 32),Z2692,Z4038⟩,⟨(R u45 Z634 45),(R (R u32 (R Z1632 u16 16) 32) u160 160),Z3013,Z4162⟩,⟨Z950,Z1988,(R u63 (R u32 Z3273 32) 63),Z950⟩,⟨(R u32 Z1187 32),(R u112 Z2267 112),Z3942,(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1260,Z2375,Z3970⟩,⟨(R u65 Z437 65),(R Z1470 u157 157),(R u117 Z2787 117),Z4079⟩,⟨(R (R Z747 u16 16) u143 143),(R u98 (R Z1745 u66 66) 98),(R (R Z3096 u59 59) u188 188),(R (R Z747 u16 16) u143 143)⟩,⟨Z1021,(R u112 Z2052 112),Z3670,Z1021⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1299 18),Z2538,Z3994⟩,⟨Z517,(R u32 Z1503 32),(R (R Z2906 u119 119) u128 128),Z4103⟩,⟨(R u112 (R u80 Z821 80) 112),(R u98 Z1828 98),(R Z3200 u190 190),(R u112 (R u80 Z821 80) 112)⟩,⟨(R u82 Z1109 82),(R u98 Z2145 98),Z3902,(R u82 Z1109 82)⟩⟩,⟨⟨Z308,(R u123 Z1371 123),(R u123 Z2634 123),Z4022⟩,⟨Z556,(R u63 (R u32 Z1563 32) 63),(R Z2963 u125 125),Z4142⟩,⟨(R u82 Z907 82),(R u98 Z1942 98),(R u63 Z3238 63),(R u82 Z907 82)⟩,⟨Z1156,(R Z2218 u111 111),Z3924,Z1156⟩⟩,⟨⟨Z341,(R u32 Z1413 32),Z2697,Z4044⟩,⟨Z656,(R u34 (R u1 Z1668 1) 34),(R u127 (R u123 Z3049 123) 127),Z4166⟩,⟨Z964,(R Z2006 u111 111),Z3325,Z964⟩,⟨(R u32 Z1196 32),(R u45 Z2295 45),Z3948,(R u32 Z1196 32)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1271,(R u63 (R u45 Z2398 45) 63),Z3978⟩,⟨(R u65 Z449 65),Z1479,Z2795,Z4087⟩,⟨(R u80 Z751 80),Z1777,(R u123 Z3106 123),(R u80 Z751 80)⟩,⟨(R u117 Z1053 117),Z2056,Z3773,(R u117 Z1053 117)⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1323 82),(R u98 (R u82 Z2577 82) 98),Z4006⟩,⟨Z524,Z1532,(R Z2911 u128 128),Z4110⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1841 98),Z3222,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1120 82),(R u98 Z2157 98),Z3907,(R u82 Z1120 82)⟩⟩,⟨⟨Z316,(R u123 Z1383 123),(R Z2643 u119 119),Z4028⟩,⟨(R (R Z588 u16 16) u140 140),(R u63 Z1572 63),Z2992,Z4148⟩,⟨(R u82 Z914 82),Z1955,(R u63 Z3245 63),(R u82 Z914 82)⟩,⟨(R Z1176 u95 95),(R u112 Z2250 112),Z3929,(R Z1176 u95 95)⟩⟩,⟨⟨Z345,Z1436,(R u117 Z2736 117),Z4049⟩,⟨(R Z668 u109 109),(R u98 (R u65 Z1694 65) 98),(R u127 (R u123 Z3056 123) 127),(R Z668 u109 109)⟩,⟨(R u18 Z972 18),Z2011,Z3491,(R u18 Z972 18)⟩,⟨(R u32 Z1202 32),(R (R u45 Z2302 45) u173 173),Z3955,(R u32 Z1202 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1227,(R u45 Z2339 45),Z3962⟩,⟨(R u80 Z387 80),(R Z1445 u96 96),(R (R (R u117 Z2750 117) u119 119) u125 125),Z4057⟩,⟨(R (R Z695 u16 16) u142 142),(R u98 Z1731 98),(R u123 Z3068 123),(R (R Z695 u16 16) u142 142)⟩,⟨(R u82 Z1000 82),(R u112 Z2042 112),Z3521,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1282,(R u112 (R u80 Z2476 80) 112),Z3983⟩,⟨Z488,(R (R Z1496 u95 95) u125 125),(R u63 Z2823 63),Z4096⟩,⟨(R u80 Z805 80),Z1791,(R u63 Z3128 63),(R u80 Z805 80)⟩,⟨(R u117 Z1069 117),(R u45 Z2077 45),Z3868,(R u117 Z1069 117)⟩⟩,⟨⟨(R u65 Z238 65),Z1341,(R (R Z2615 u59 59) u179 179),Z4013⟩,⟨Z531,Z1545,(R (R Z2934 u59 59) u185 185),Z4117⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1875 u53 53),(R (R Z3227 u125 125) u128 128),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1139,Z2179,Z3916,Z1139⟩⟩,⟨⟨Z330,(R u32 Z1400 32),Z2680,Z4034⟩,⟨Z621,(R (R u32 (R Z1629 u16 16) 32) u160 160),Z3004,Z4155⟩,⟨Z938,(R Z1983 u167 167),(R u63 (R u32 Z3268 32) 63),Z938⟩,⟨(R (R Z1181 u95 95) u119 119),(R u112 Z2262 112),Z3938,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1247,(R u112 Z2370 112),Z3967⟩,⟨(R u1 Z417 1),Z1453,(R u117 Z2781 117),Z4062⟩,⟨Z724,(R u98 Z1739 98),(R (R Z3092 u59 59) u188 188),Z724⟩,⟨(R u82 Z1010 82),(R u112 Z2046 112),Z3560,(R u82 Z1010 82)⟩⟩,⟨⟨(R Z189 u66 66),Z1288,(R Z2511 u53 53),Z3989⟩,⟨(R Z511 u66 66),Z1500,Z2897,Z4100⟩,⟨(R u80 Z814 80),Z1799,Z3177,(R u80 Z814 80)⟩,⟨(R u18 Z1082 18),(R Z2115 u109 109),Z3899,(R u18 Z1082 18)⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1366 u59 59) u155 155),Z2624,Z4018⟩,⟨Z550,(R u63 (R u32 Z1557 32) 63),(R u123 Z2942 123),Z4122⟩,⟨(R u82 Z902 82),(R u98 Z1932 98),(R u63 Z3234 63),(R u82 Z902 82)⟩,⟨(R Z1153 u151 151),(R (R Z2196 u59 59) u171 171),Z3921,(R Z1153 u151 151)⟩⟩,⟨⟨Z335,(R u32 Z1407 32),Z2693,Z4039⟩,⟨Z647,Z1659,Z3015,Z4163⟩,⟨Z960,Z1991,Z3317,Z960⟩,⟨(R u32 Z1190 32),(R u112 Z2268 112),Z3943,(R u32 Z1190 32)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1262,(R Z2380 u109 109),Z3974⟩,⟨(R u65 Z440 65),(R Z1471 u157 157),(R u117 Z2788 117),Z4080⟩,⟨(R (R Z748 u16 16) u143 143),Z1746,(R u123 Z3099 123),(R (R Z748 u16 16) u143 143)⟩,⟨Z1023,Z2053,Z3697,Z1023⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1305 18),(R u34 (R u18 Z2551 18) 34),Z3995⟩,⟨Z518,(R u32 Z1504 32),(R (R Z2907 u119 119) u128 128),Z4106⟩,⟨(R (R u80 Z824 80) u96 96),(R u98 Z1836 98),(R Z3201 u190 190),(R (R u80 Z824 80) u96 96)⟩,⟨(R u82 Z1113 82),(R u98 Z2148 98),Z3904,(R u82 Z1113 82)⟩⟩,⟨⟨Z309,(R u123 Z1376 123),(R u123 Z2635 123),Z4023⟩,⟨Z557,(R u63 Z1566 63),Z2965,Z4145⟩,⟨(R u82 Z909 82),(R u98 Z1943 98),(R u63 Z3239 63),(R u82 Z909 82)⟩,⟨Z1158,Z2223,Z3926,Z1158⟩⟩,⟨⟨Z342,Z1423,Z2699,Z4046⟩,⟨Z658,(R u34 (R u1 Z1669 1) 34),(R u127 (R u123 Z3050 123) 127),Z4167⟩,⟨Z966,(R (R Z2008 u111 111) u119 119),Z3328,Z966⟩,⟨(R u32 Z1197 32),(R (R u45 Z2297 45) u173 173),Z3949,(R u32 Z1197 32)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1273,(R u63 Z2399 63),Z3979⟩,⟨(R u65 Z450 65),Z1481,Z2805,Z4090⟩,⟨(R u80 Z752 80),Z1778,Z3111,(R u80 Z752 80)⟩,⟨(R u117 Z1058 117),(R u112 Z2057 112),Z3813,(R u117 Z1058 117)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1325 82),(R u98 (R u82 Z2583 82) 98),Z4009⟩,⟨Z525,Z1533,Z2912,Z4111⟩,⟨(R u18 (R u1 Z838 1) 18),Z1850,Z3223,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1121 82),(R u98 Z2160 98),Z3911,(R u82 Z1121 82)⟩⟩,⟨⟨Z317,(R u123 Z1387 123),Z2647,Z4030⟩,⟨(R (R Z590 u16 16) u140 140),(R u63 Z1573 63),Z2997,Z4149⟩,⟨(R u82 (R Z916 u66 66) 82),Z1958,(R u63 Z3246 63),(R u82 (R Z916 u66 66) 82)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u112 Z2254 112),Z3933,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z346,Z1440,(R u117 Z2745 117),Z4051⟩,⟨(R Z669 u109 109),(R u98 (R u65 Z1695 65) 98),(R u127 (R u123 Z3057 123) 127),(R Z669 u109 109)⟩,⟨(R u18 Z974 18),Z2021,Z3493,(R u18 Z974 18)⟩,⟨Z1212,Z2329,Z3957,Z1212⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
