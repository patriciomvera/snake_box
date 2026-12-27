import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2577763 : Store4 := (node (node (node (node (node (lf 155655) (lf 58827026554891) (lf 1744981) (lf 3424615)) (node (lf 43432789794823) (lf 4094074931) (lf 63229100089443) (lf 133051108442136)) (node (lf 100615985504407) (lf 35738221977629) (lf 134706483716275) (lf 102266258800686)) (node (lf 10604478608) (lf 14564335817) (lf 3326245) (lf 868419))) (node (node (lf 2617368583) (lf 15906218155) (lf 48934106488855) (lf 3309941)) (node (lf 113811198697607) (lf 1396146674501828646) (lf 1612345848116297798) (lf 10603487262)) (node (lf 1253401) (lf 1630403) (lf 66527500640313) (lf 12214362166)) (node (lf 1417379) (lf 7315529805) (lf 3473719) (lf 13825409102))) (node (node (lf 84122371432583) (lf 96768768655502) (lf 66526426882121) (lf 10939924496)) (node (lf 3422773267) (lf 35737953558569) (lf 66528037642281) (lf 133051511095326)) (node (lf 10537361547) (lf 56630687899719) (lf 3195139) (lf 117660227125306)) (node (lf 127005338443943) (lf 114363102478534) (lf 3293509) (lf 15436914790))) (node (node (lf 10403045515) (lf 97318457376912) (lf 14765670554) (lf 10200834072)) (node (lf 1237015) (lf 4094124059) (lf 13429720636300764741676) (lf 14362632278)) (node (lf 121508719730837) (lf 7896134315035445444742) (lf 3326229) (lf 15435874368)) (node (lf 3825606697) (lf 114912858284177) (lf 3359063) (lf 16241279088)))) (node (node (node (lf 1335431) (lf 102816082649227) (lf 7852466261) (lf 3309929)) (node (lf 113809185431691) (lf 4094074901) (lf 1089996469384528034) (lf 95667980976156)) (node (lf 118209782161559) (lf 12685107373) (lf 134156727894194) (lf 113261375242286)) (node (lf 352291) (lf 8560262142083443769480) (lf 3326247) (lf 16241279043))) (node (node (lf 4765048839) (lf 8707709976289488486540) (lf 1540278906820018198) (lf 3424633)) (node (lf 7600842263877932630150) (lf 101717107957927) (lf 128108608643271) (lf 102265185058846)) (node (lf 14564139161) (lf 696397) (lf 1693419987324829752) (lf 12214599734)) (node (lf 1876137) (lf 15906480331) (lf 3350935) (lf 126458199326806))) (node (node (lf 92919001391241) (lf 35737416622121) (lf 66526963769369) (lf 9664200720)) (node (lf 10403111059) (lf 66524279136281) (lf 128108541542600) (lf 12214255651)) (node (lf 102815008776331) (lf 98531217785703672605851654) (lf 3326211) (lf 126456320278586)) (node (lf 100617059360903) (lf 113813011087502) (lf 3293511) (lf 1876080))) (node (node (lf 13624369291) (lf 102816619602099) (lf 1810525) (lf 102264782405656)) (node (lf 47832447000599) (lf 103916399648923) (lf 1657386792527921232) (lf 1335397)) (node (lf 157232243359766) (lf 5436416071) (lf 3244315) (lf 983104)) (node (lf 11879653543) (lf 1728595) (lf 3539287) (lf 11879653543)))) (node (node (node (lf 1597579) (lf 4094009387) (lf 14832804051) (lf 3285391)) (node (lf 96217938927759) (lf 12685058227) (lf 893029) (lf 13087506460)) (node (lf 100615985488007) (lf 175926223011896) (lf 66528306159701) (lf 15369355310)) (node (lf 1400995) (lf 13893214411) (lf 3506479) (lf 117661569302606))) (node (node (lf 11208351879) (lf 1360113478899417102) (lf 972895731106496662) (lf 3539321)) (node (lf 10035389090457605750792) (lf 828762948696850582) (lf 127558852821158) (lf 113260301500446)) (node (lf 17044376608779) (lf 1745091) (lf 207815348928570) (lf 12214681654)) (node (lf 1026919682631073954) (lf 8707854109071898132620) (lf 3473729) (lf 14362280022))) (node (node (lf 2885787659) (lf 35737416605713) (lf 119311374647448) (lf 9664462864)) (node (lf 14161240211) (lf 66524816023577) (lf 7315742795) (lf 524323)) (node (lf 12550627467) (lf 113812943986823) (lf 3514795) (lf 12483231802)) (node (lf 6715398561535624495238) (lf 53331750412305) (lf 3440975) (lf 1876088))) (node (node (lf 918828892453707914) (lf 102816619585683) (lf 1810645) (lf 113259898847256)) (node (lf 30238650327047) (lf 103366643826842) (lf 1990771) (lf 1335402)) (node (lf 10671579287) (lf 7047094345) (lf 3473695) (lf 14362894422)) (node (lf 12416589993) (lf 133605092925651) (lf 3440993) (lf 12416589993)))) (node (node (node (lf 1105927) (lf 7315365933) (lf 16443449557) (lf 3482023)) (node (lf 113810124955787) (lf 16443187381) (lf 1941733) (lf 10469851164)) (node (lf 6715326495144419672198) (lf 581699) (lf 16443662549) (lf 133052584837166)) (node (lf 434217) (lf 1679437) (lf 3309875) (lf 126457662455886))) (node (node (lf 13356032135) (lf 97318524477583) (lf 1777753) (lf 3416479)) (node (lf 3422724115) (lf 101167352037526) (lf 127008761233574) (lf 15369224222)) (node (lf 10404224881745549475850) (lf 1745101) (lf 16443482301) (lf 12482773050)) (node (lf 88859811084653856798556166) (lf 1504246261309030414) (lf 3178821) (lf 868448))) (node (node (lf 2885902347) (lf 62126769446929) (lf 14832787611) (lf 133050571571216)) (node (lf 10182981059645284720658) (lf 101716906541208) (lf 7181262891) (lf 1597603)) (node (lf 33537051025421) (lf 127008023109831) (lf 3326217) (lf 14362001472)) (node (lf 1384489) (lf 62128917192777) (lf 3211601) (lf 15436021862))) (node (node (lf 43433863553039) (lf 6863008549520194945170) (lf 193520556802136) (lf 15369175064)) (node (lf 87421443301523) (lf 1548349) (lf 64329148555347) (lf 16241680498)) (node (lf 10671595665) (lf 14027399367) (lf 3195173) (lf 1597541)) (node (lf 8560118009301034123400) (lf 14430134419) (lf 3539297) (lf 8560118009301034123400))))) (node (node (node (node (lf 9518817198302440800262) (lf 102816082665643) (lf 6241820755) (lf 3457383)) (node (lf 43433863667727) (lf 7852171315) (lf 106994141352965631956762658) (lf 10201530392)) (node (lf 118208171548823) (lf 35738221912093) (lf 134706483585203) (lf 11677466670)) (node (lf 10470228112) (lf 15638077641) (lf 3162407) (lf 1597546))) (node (node (lf 4764852231) (lf 12685025453) (lf 1540279456911474758) (lf 3342709)) (node (lf 113811198828687) (lf 1396146674501828630) (lf 1612345848116297766) (lf 10940039198)) (node (lf 10330573028832560988180) (lf 1663171) (lf 1693419988130267224) (lf 13087719478)) (node (lf 1482915) (lf 7315628109) (lf 3506487) (lf 14362083414))) (node (node (lf 110510650499207) (lf 96218677297294) (lf 66526426882073) (lf 95667175669776)) (node (lf 5570256915) (lf 35737953558553) (lf 108807456308923179341512744) (lf 10604183582)) (node (lf 12550643867) (lf 56630687948871) (lf 3227907) (lf 12483035194)) (node (lf 100616656707719) (lf 936862535504150670) (lf 3342661) (lf 868453))) (node (node (lf 11476787339) (lf 97318323159184) (lf 14765605018) (lf 10939990040)) (node (lf 17044108140563) (lf 3959840795) (lf 15906480301) (lf 786467)) (node (lf 8117414155484147122316) (lf 8486430125394151096454) (lf 3424537) (lf 868416)) (node (lf 3288670217) (lf 114912791199888) (lf 3424599) (lf 983152)))) (node (node (node (lf 1597575) (lf 783720904639398026) (lf 7852499029) (lf 3342697)) (node (lf 87420906365063) (lf 7852236853) (lf 1876069) (lf 100066027552796)) (node (lf 100615985488019) (lf 12685107357) (lf 134156727763122) (lf 117659421818926)) (node (lf 417827) (lf 1663051) (lf 3359023) (lf 16241942642))) (node (node (lf 11208302727) (lf 1433647) (lf 119311441748119) (lf 3449251)) (node (lf 7600842271574514024582) (lf 101717107957911) (lf 128108608643239) (lf 10603724830)) (node (lf 7969822186296669536392) (lf 11953940565911115726914) (lf 942187) (lf 12214640694)) (node (lf 1482925) (lf 13758980237) (lf 3375425) (lf 14362165334))) (node (node (lf 110511187435657) (lf 35737416622097) (lf 119311441764505) (lf 13087408144)) (node (lf 12013723795) (lf 35737953542169) (lf 128108541542568) (lf 12215148598)) (node (lf 10671579275) (lf 98531217821732469624815622) (lf 3350935) (lf 12483117114)) (node (lf 127005875364007) (lf 1712209) (lf 3342663) (lf 16241279077))) (node (node (lf 13624500363) (lf 133602945179827) (lf 53332555767837) (lf 10201071640)) (node (lf 30238650327059) (lf 103916399583387) (lf 1657386792527921200) (lf 1876131)) (node (lf 157232243359758) (lf 7047028807) (lf 3391773) (lf 13825065027)) (node (lf 12416524455) (lf 47834460741651) (lf 3244381) (lf 12416524455)))) (node (node (node (lf 1335443) (lf 7315234859) (lf 16443416787) (lf 3375473)) (node (lf 113810124972175) (lf 12148170901) (lf 958565) (lf 113260167282716)) (node (lf 118208171532423) (lf 175926223011888) (lf 66528306159669) (lf 126455514972206)) (node (lf 1466531) (lf 13758980235) (lf 3522863) (lf 13825212494))) (node (node (lf 13355835527) (lf 1360113478899384334) (lf 118761685926038) (lf 3187075)) (node (lf 7674638247921714299016) (lf 101167352135846) (lf 1044962122311188646) (lf 117658348077086)) (node (lf 32437673631771) (lf 1679561) (lf 2007261) (lf 12214730806)) (node (lf 1368103) (lf 1695823) (lf 3506497) (lf 827488))) (node (node (lf 5033271307) (lf 62126769446957) (lf 119311374549144) (lf 126453501706256)) (node (lf 14161436819) (lf 101717107974297) (lf 7315742763) (lf 1335360)) (node (lf 6862900449933387776138) (lf 127008023060679) (lf 3547567) (lf 548928)) (node (lf 8486322024707362447522) (lf 62127843434513) (lf 3457359) (lf 15435907174))) (node (node (lf 1171471) (lf 133603213631667) (lf 1810637) (lf 117657945423896)) (node (lf 47830836371463) (lf 103366643761306) (lf 7852679267) (lf 917539)) (node (lf 87421577519247) (lf 7047159881) (lf 3490079) (lf 786499)) (node (lf 11879653513) (lf 16309199059) (lf 3473761) (lf 11879653513)))) (node (node (node (lf 1006706695) (lf 11879686315) (lf 16443482325) (lf 3506545)) (node (lf 113811198697611) (lf 12685058197) (lf 2007269) (lf 10469900316)) (node (lf 7895918115861830975622) (lf 614467) (lf 16443662517) (lf 11677925422)) (node (lf 434221) (lf 6241755211) (lf 3326259) (lf 13825294414))) (node (node (lf 7305658333200028598407) (lf 792729753094504590) (lf 53332287348809) (lf 3383707)) (node (lf 1812127763) (lf 100617260679318) (lf 1908841) (lf 126454441230366)) (node (lf 102815008792731) (lf 1876181) (lf 134156258083004) (lf 12482797626)) (node (lf 88859811120682653817520134) (lf 1504245711217672206) (lf 3195205) (lf 917600))) (node (node (lf 5033517067) (lf 97318524526737) (lf 14832722075) (lf 9664659472)) (node (lf 10182981059645553156114) (lf 1531963) (lf 1941613) (lf 13825064995)) (node (lf 51131384569877) (lf 118211393151111) (lf 3457297) (lf 786496)) (node (lf 3288670247) (lf 62128917192721) (lf 3162451) (lf 917610))) (node (node (lf 25840603750411) (lf 8929043885775664726162) (lf 193520556802128) (lf 126454038577176)) (node (lf 100615582834835) (lf 35738222026805) (lf 7718330451) (lf 983075)) (node (lf 10671562897) (lf 14564270279) (lf 3227941) (lf 1876163)) (node (lf 1400875) (lf 133605092909203) (lf 3309923) (lf 1400875))))) (node (node (node (node (lf 1138823) (lf 96218878664843) (lf 7852433491) (lf 3539303)) (node (lf 87420906365067) (lf 4094107701) (lf 106994141370980030466244642) (lf 86871887822876)) (node (lf 100615582834823) (lf 11658617006051033448476) (lf 133605898215603) (lf 11677491246)) (node (lf 1335331) (lf 15638143177) (lf 3211559) (lf 917571))) (node (node (lf 2617434119) (lf 15906250925) (lf 1540279456911474710) (lf 3252619)) (node (lf 6420178585566483398790) (lf 1396146674501730326) (lf 1612345848116068390) (lf 95668115193886)) (node (lf 10330573028832560988168) (lf 1728707) (lf 1693419988130267192) (lf 113261912113206)) (node (lf 1417385) (lf 14027432139) (lf 3522871) (lf 14362124374))) (node (node (lf 92919001325703) (lf 1450033) (lf 66526963769429) (lf 100065222246416)) (node (lf 5570453523) (lf 66524816023607) (lf 108807751456828358694338600) (lf 11677319203)) (node (lf 102815008776339) (lf 47834057990151) (lf 3285391) (lf 12483076154)) (node (lf 127005875314855) (lf 114363102478478) (lf 3162439) (lf 1876074))) (node (node (lf 13624270987) (lf 1466419) (lf 120960373571738) (lf 95667712540696)) (node (lf 30238650343447) (lf 3959775259) (lf 130307430383788) (lf 1335392)) (node (lf 1302559) (lf 8486466154191170060422) (lf 3490073) (lf 917568)) (node (lf 7046832169) (lf 114912791167120) (lf 3473751) (lf 16241328242)))) (node (node (node (lf 1204363) (lf 837764100167843978) (lf 7852433429) (lf 3244397)) (node (lf 96216999387271) (lf 7852171285) (lf 827491) (lf 102265050841116)) (node (lf 118208171532435) (lf 35738222010417) (lf 133605831098546) (lf 11677728814)) (node (lf 811043) (lf 58829174300683) (lf 3440943) (lf 983107))) (node (node (lf 13355786375) (lf 26941189316623) (lf 118211661586583) (lf 3473785)) (node (lf 1187857) (lf 101717107859607) (lf 127008828350631) (lf 10603749406)) (node (lf 1269787) (lf 1646787) (lf 942139) (lf 15369420854)) (node (lf 1876141) (lf 14832771277) (lf 3408193) (lf 14362214486))) (node (node (lf 110512261243017) (lf 62126769446959) (lf 119311441666201) (lf 113259361976336)) (node (lf 14161207443) (lf 66524816023605) (lf 128108407095464) (lf 12482723875)) (node (lf 12550660251) (lf 118211393167559) (lf 3449251) (lf 12483166266)) (node (lf 127005338427527) (lf 53331750412361) (lf 3342667) (lf 16242221170))) (node (node (lf 24740957888523) (lf 102816485367955) (lf 53332555702301) (lf 10201096216)) (node (lf 47830836371475) (lf 102816351084699) (lf 1657386792527724592) (lf 15436374118)) (node (lf 157232243326990) (lf 4899528713) (lf 3359007) (lf 13826023502)) (node (lf 11342766217) (lf 12470512450370236071954) (lf 3318163) (lf 11342766217)))) (node (node (node (lf 1597587) (lf 4094042157) (lf 14295916693) (lf 3441009)) (node (lf 113811198713999) (lf 16443154611) (lf 1876195) (lf 10469769244)) (node (lf 118209782210711) (lf 175926222979120) (lf 66528305913909) (lf 11677810734)) (node (lf 1859747) (lf 13893197963) (lf 3162419) (lf 13825253454))) (node (node (lf 11208417415) (lf 1360112928808026126) (lf 118761685827734) (lf 3219847)) (node (lf 1204243) (lf 101167352135830) (lf 1044962122311188646) (lf 10603986974)) (node (lf 32437673615379) (lf 1745097) (lf 2007229) (lf 133053121708086)) (node (lf 56628540203047) (lf 1504246261309063238) (lf 3522881) (lf 1876064))) (node (node (lf 1812062219) (lf 35737416572945) (lf 119311240331416) (lf 9664544784)) (node (lf 29139004497941) (lf 101717107875993) (lf 7181459531) (lf 1597475)) (node (lf 1286173) (lf 118210990497927) (lf 3383707) (lf 1597504)) (node (lf 8486285992611741450374) (lf 62128917192781) (lf 3490127) (lf 15435956326))) (node (node (lf 25840603766799) (lf 133602945163411) (lf 1810589) (lf 10201333784)) (node (lf 47832447049751) (lf 846779546229620890) (lf 7852679251) (lf 1335408)) (node (lf 87421510402190) (lf 5973286921) (lf 3522847) (lf 1597536)) (node (lf 15637815465) (lf 14295916691) (lf 3490145) (lf 15637815465)))) (node (node (node (lf 2617319431) (lf 12684992683) (lf 14832803989) (lf 3539313)) (node (lf 96217938911367) (lf 16443220149) (lf 1892455) (lf 133051376877596)) (node (lf 7896026202252887867526) (lf 680003) (lf 16443416757) (lf 102266795671606)) (node (lf 10773348927599370633250) (lf 7315497035) (lf 3359031) (lf 13825343566))) (node (node (lf 9740205152083120300038) (lf 96768768688294) (lf 66526963769431) (lf 83572547584016)) (node (lf 3422740499) (lf 1515577) (lf 66528037642343) (lf 10604068894)) (node (lf 10671595675) (lf 1026937276964864194) (lf 3162371) (lf 13087752250)) (node (lf 100617059377319) (lf 114912858300615) (lf 3227973) (lf 16241279072))) (node (node (lf 10403029131) (lf 97318524493969) (lf 14161633435) (lf 85772107743256)) (node (lf 954862087250813074) (lf 4094124083) (lf 62129722712141) (lf 13825761358)) (node (lf 10478020865789331144716) (lf 127007486173319) (lf 3522833) (lf 827456)) (node (lf 3825541159) (lf 101553901283135817486237712) (lf 3277139) (lf 16241279082))) (node (node (lf 43432789794827) (lf 8929061900174174208146) (lf 193520556769360) (lf 10201415704)) (node (lf 118207768879251) (lf 35738222026797) (lf 7718199347) (lf 1335416)) (node (lf 10537345169) (lf 15638012103) (lf 3260709) (lf 15435874371)) (node (lf 58827026571307) (lf 16309182611) (lf 3342691) (lf 58827026571307))))) (node (node (node (node (lf 1204359) (lf 102815948431499) (lf 6241853525) (lf 3211625)) (node (lf 96216999387275) (lf 7852204085) (lf 1035953273856082082) (lf 10940022812)) (node (lf 118207768879239) (lf 12685107381) (lf 134156727894226) (lf 13087653934)) (node (lf 319523) (lf 14564270217) (lf 3309863) (lf 1597552))) (node (node (lf 4764917767) (lf 12684992653) (lf 1540279456911376406) (lf 3375481)) (node (lf 7600770206283894702214) (lf 1396146124410372118) (lf 1612345298024710182) (lf 100066161770526)) (node (lf 12416393353) (lf 1859779) (lf 1693419988130136120) (lf 117659958689846)) (node (lf 1482921) (lf 14832738507) (lf 3277117) (lf 15369683030))) (node (node (lf 110511187370119) (lf 35737416622125) (lf 66526963769417) (lf 102264245534736)) (node (lf 12013707411) (lf 66524279136297) (lf 128108608430249) (lf 11678277678)) (node (lf 10671579283) (lf 98530627489893313900199942) (lf 3293443) (lf 15369453626)) (node (lf 127004935774343) (lf 114363102445710) (lf 3211591) (lf 917605))) (node (node (lf 11476885643) (lf 92487031319405306755432466) (lf 14094516378) (lf 100065759117336)) (node (lf 47830836387863) (lf 103916399648939) (lf 62129454063665) (lf 1876003)) (node (lf 17044242358287) (lf 1646665) (lf 3522841) (lf 16241279040)) (node (lf 7046897705) (lf 114912656949392) (lf 3490135) (lf 7046897705)))) (node (node (node (lf 1335435) (lf 837765199679471754) (lf 14564368595) (lf 3342701)) (node (lf 113809185431687) (lf 12416622771) (lf 860261) (lf 10469507100)) (node (lf 118209782145171) (lf 1441187618913452080) (lf 2007157) (lf 11677769774)) (node (lf 1368227) (lf 12175328511995280900106) (lf 3457327) (lf 1597560))) (node (node (lf 10134610055) (lf 1360113478899417126) (lf 118761685926086) (lf 3506553)) (node (lf 10035389090457605750796) (lf 100617327796375) (lf 127558852821190) (lf 13087522846)) (node (lf 17044376608787) (lf 1679555) (lf 876603) (lf 126456051843126)) (node (lf 1876149) (lf 15906513101) (lf 3440961) (lf 133055269191766))) (node (node (lf 1138699) (lf 62125695688721) (lf 119311374647496) (lf 117657408552976)) (node (lf 12013756563) (lf 66524816023593) (lf 7315742819) (lf 12483584058)) (node (lf 12550627475) (lf 127007486189767) (lf 3482023) (lf 133053390143546)) (node (lf 127005875298439) (lf 62128917192783) (lf 3359055) (lf 983141))) (node (node (lf 918828891648401546) (lf 133603213615283) (lf 1567303803253391388) (lf 13087473688)) (node (lf 47832446984211) (lf 103366643826858) (lf 1657386792259289136) (lf 868387)) (node (lf 1288046537603203086) (lf 5973352521) (lf 3440927) (lf 14362001475)) (node (lf 15637749927) (lf 14430150867) (lf 3375457) (lf 15637749927)))) (node (node (node (lf 873787397950750854) (lf 7315267629) (lf 14832836821) (lf 3457393)) (node (lf 96217938911371) (lf 12685090997) (lf 1908965) (lf 126454307012636)) (node (lf 118209782145159) (lf 1597507) (lf 13724904574675183108148) (lf 11677859886)) (node (lf 434211) (lf 927853687049044106) (lf 3277107) (lf 15369617486))) (node (node (lf 13355901063) (lf 97318524510351) (lf 118211594469526) (lf 3342715)) (node (lf 1812111379) (lf 828762948696850582) (lf 127558852591782) (lf 10604027934)) (node (lf 32437673615371) (lf 1876169) (lf 1810621) (lf 12214796342)) (node (lf 88858040197222780681601030) (lf 1504246261309063182) (lf 3547567) (lf 15435874400))) (node (node (lf 5033287691) (lf 62126769446953) (lf 14832787659) (lf 9664593936)) (node (lf 46731190542357) (lf 101717040857256) (lf 7181459499) (lf 1335363)) (node (lf 33537051025429) (lf 127007083520135) (lf 3211529) (lf 13825065024)) (node (lf 8486322021408760414342) (lf 53331750395921) (lf 3539279) (lf 133056342933606))) (node (node (lf 43432789811215) (lf 133603213598867) (lf 1585320401323098192) (lf 10201374744)) (node (lf 47832446984199) (lf 102816283967642) (lf 7852679219) (lf 16241279011)) (node (lf 10671595673) (lf 7047028745) (lf 3178789) (lf 1876035)) (node (lf 15637881001) (lf 16309215443) (lf 3514795) (lf 15637881001)))) (node (node (node (lf 1543626759) (lf 11611234445) (lf 1761367) (lf 3277173)) (node (lf 113810124955783) (lf 1499191) (lf 57731273252903) (lf 10469965852)) (node (lf 7896026205551422750854) (lf 811075) (lf 1103514964915290292) (lf 12214337590)) (node (lf 1384611) (lf 6241787981) (lf 3424567) (lf 133054732320846))) (node (node (lf 9740205152083657170950) (lf 96768768688270) (lf 53332287348761) (lf 85771570872336)) (node (lf 5570224147) (lf 35737953558581) (lf 66528037642313) (lf 10604118046)) (node (lf 10537361555) (lf 1630279) (lf 3187075) (lf 113262180548666)) (node (lf 96218610196615) (lf 113813078204559) (lf 3260741) (lf 983136))) (node (node (lf 13624254603) (lf 97318457409680) (lf 14765670602) (lf 86871619387416)) (node (lf 954862087519248530) (lf 4094124075) (lf 62129722712109) (lf 14362001443)) (node (lf 10537361557) (lf 127008023044231) (lf 3277077) (lf 1876032)) (node (lf 2751782921) (lf 114912858316945) (lf 3342675) (lf 983146))) (node (node (lf 25840603750407) (lf 3825639475) (lf 1859683) (lf 10201464856)) (node (lf 87421443301511) (lf 35738222026781) (lf 134706483716307) (lf 100067235512366)) (node (lf 10604478616) (lf 13490512009) (lf 3309861) (lf 15436636262)) (node (lf 58827831894059) (lf 8929188018558074372242) (lf 3359079) (lf 58827831894059))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13823f3c3f7085d 0x96438147e98922 0x93432447eb849e 0xed23f6c7eb0c86) (w 0xc7c25047ef879e 0x63425147f18632 0xe0419e47f3830e 0xf241bc83c48feb)) (q (w 0x1fe63f684ee8fef 0x17fa3fdc0750461 0x18ec2b645ff8c76 0x5a43fec5ab0adb) (w 0x2006315858c8fff 0x1efa401c22f0c02 0x16aa402c7b7097a 0x112433f48078c76))) (q (q (w 0xbc2404c7e30f76 0xf7c1e2480b8192 0x14942a7862c901b 0x154c2da462d8c06) (w 0x16ca408c315101f 0x204e2b983150aa2 0x18a240ac12d05e1 0x20662d788178c56)) (q (w 0x113419e481b8a4a 0x207e31d858a903b 0x17c2410c56d0c4d 0x11f4314c6290c56) (w 0x148a412c5271047 0x15b42f74827897a 0x20ae23e816d1053 0x17ba416c63b0c4d)))) (q (q (q (w 0x20a423e482f8c76 0x20ce2ff86269063 0x20d63ea83db0ca5 0x20de29388190629) (w 0x5a2301c54f0c05 0x201c2c548399062 0x20b6416859c900f 0x1332316c62d0945)) (q (w 0xfdc22f483b83de 0xf1c1d287f4907b 0x210631d8612907f 0xf7e1ef83e10679) (w 0xaea421c2750569 0x211613a850d095a 0xf2c2aa85ef08f9 0x154c2ba48478bc2))) (q (q (w 0x15ec312860c8aeb 0x8ba270c19d09c2 0x9cc15a457b836a 0x212613982ee8c1b) (w 0x15c2425c24d0629 0xad2426c58f0c32 0xf6c23e484f81c2 0x214e083843490a3)) (q (w 0xf2242ac14708c1 0x184231483f907e 0x21661ca83c910af 0x71425b81f70565) (w 0x1fe625e87f890b7 0xc5423e852109dd 0x14862d585ef0c26 0x5a42ec1cd096d))))) (q (q (q (q (w 0x165242fc19304ee 0x4540ba45958c66 0x218e16282a090c3 0x2052432c84d02d5) (w 0x15c4188816b05f2 0x163c2aa854f0b56 0x3940b6458b8b16 0x153c2c78232902b)) (q (w 0x21a60b6857110cf 0x5b2435c1cb0961 0x21be189886d8ffa 0x21c63b886e1002d) (w 0x21ce37f80a30e49 0x1c8c3658097002d 0x17dc2fa48758dfe 0x174a43cc5b310ef))) (q (q (w 0x17dc2ea487b8c32 0x15342cf45d58b22 0x21f6414847a8a9b 0x1b4e3aa86d3002d) (w 0x1b963728775002d 0x1b3e39e86cf002d 0xf0243fc54b0b85 0xe44231488186b2)) (q (w 0x112c40e488388e6 0x207643c83128897 0x16c22c7c54f0b1d 0x540a9486790ce) (w 0x1bac00b48858022 0xc8c192845e8dd7 0x222631d859c910f 0xc4a445c8190a4d)))) (q (q (q (w 0x22242d5488d901e 0x168a448c2a5111f 0x15cc15288938aa2 0x178e31585e2912b) (w 0x226621388978ade 0x189c2f0c63b0bc1 0x22762a6856e9137 0x227e27785530c39)) (q (w 0x224c15345b58b6a 0x1b2c00b48a18ae6 0x154c2c946cb8e46 0x228e2f185d08aa7) (w 0x1d6439382c50f61 0x229e0e582ba914b 0x1cda454c4730679 0x22ae3948727087a))) (q (q (w 0x15ca456c5e10bdd 0xb143df45518aa2 0x8fa2b9c7290eb6 0x15142cb48af8146) (w 0x6c22a2c57d04ce 0xcaa2cbc7a70dc2 0x152c2c046e18b72 0x184121454b833a)) (q (w 0xbbc06782a9002e 0xee2154c20305e6 0x126c28445818b9e 0xbba459c4951163) (w 0x5d245ac2f100ce 0x82437248b7829a 0xfe421948b98e1a 0x22f604c86d29177)))))) (q (q (q (q (q (w 0x22fe0c781930575 0x524460c09702e9 0x22f645e87569187 0x23161908325086d) (w 0x15562f785550b01 0x173a2c0c0a302e9 0x231e2f7863b8c76 0x1792464c87b0ae1)) (q (w 0x20042cf48cb8c06 0x10740b080de8b3f 0x19405241618536 0xd92052c3c70782) (w 0x22640b6429b8642 0x200631585d0883b 0x12da466c39508bd 0x72c12148cf8396))) (q (q (w 0x1d2417f869691a3 0x2356104824291a7 0x235e19083270971 0x5b246cc4bd0949) (w 0x1c1c00b48139026 0x22fc00b46c78d8e 0x1b7400b48bf918a 0xa4c06f46dd8eda)) (q (w 0x125424d850691b7 0x237e104823e91bb 0x63c0ea48e18136 0x1aec099869683ab) (w 0x9c415a46978e92 0xe941f348e381f6 0xf9e1e383c90702 0x1c6a472c54f0c2d)))) (q (q (q (w 0xf1a473c70b087a 0xd6c01d48e986ba 0x23b61f7833c91d7 0xbc2477c3cb078d) (w 0x14f2478c28f052e 0xc2bb88f38c66 0x7f410088f5833a 0x23de22485268403)) (q (w 0x1d8a47cc5ab0625 0xc4a47dc7df058a 0xa47ec231100e 0xa6a29ec53f0a7a) (w 0xdc1e3453f86f2 0xa94416852891ff 0xf2429f83c49203 0x240e10d820c8a7f))) (q (q (w 0x16ac482c2f90621 0xb14341490785e2 0x63c0e949098586 0x1bfc162870283a7) (w 0x24360a684609217 0x149a487c06b05ed 0xb2447b49118592 0x244e0da84a691ef)) (q (w 0xc5448ac88f10c5 0x24661628314922f 0x246e1ed824f09dd 0x173a48ec4bd0a51) (w 0x153c2d845cf9082 0x210601c82408a9f 0x7ce0f481f311d5 0xc542a7c54f0c2d))))) (q (q (q (q (w 0x247e1ed84ee91d7 0x1e3a490c2c50d55 0x22a2491c755058a 0x249622f88a988e2) (w 0xa8a493c4190a3d 0x24ae1888929911e 0x22a2496c14f08c1 0x88c11f492f869a)) (q (w 0x7a411f4931843a 0x24d620983fe9267 0x90249bc3e10305 0x53417b493984ba) (w 0xc8c19284669277 0x176e31985da927b 0x1b1a49fc50f0a4d 0x14a24a0c09f0146))) (q (q (w 0x241417849438976 0x12ce1ae84b2920b 0x251638b824b0cad 0x25124a3c22b049a) (w 0xb243b449458fda 0x252e1fb84669293 0xf224a6c62b0c01 0xe421b494f86b2)) (q (w 0x105c19e4951806a 0xc401c83c292a7 0x1d5c04f88bc92ab 0x255e1d38460917b) (w 0x10da4acc1ab04c5 0x167c117495b86b6 0x25760d282d88b3f 0x97a4afc4430a4d)))) (q (q (q (w 0xf2212fc261034a 0x227c2c942618146 0x227e0f581d48b27 0x258e15d8961856a) (w 0x198e3378663002d 0xcac00188f30b71 0x67e0cf80168b73 0xaea479c47f0a11)) (q (w 0x9cc17b496584e6 0x121e24a848692cf 0x186a40ec81d08f1 0xfdc219461b8bee) (w 0x214e225885292d3 0x11844b5c41b0a0d 0xdec219496d87e6 0x223c18a496f886e))) (q (q (w 0x1d432249718546 0x15162a2819c92e7 0x10924bac28309ee 0x11e24bbc169112e) (w 0x11a40b488299052 0xfdc4a5845f025a 0x255e4ab846692f3 0x14324bdc0e702d1)) (q (w 0xde425b497d84e6 0x1a41cb497f8706 0x5b24c0c46108be 0x147a4c1c2a3113a) (w 0xc42281c2950a06 0x534178488b9116 0x261e456847c930b 0x8140d84989884e))))))) (q (q (q (q (q (q (w 0x8160e681c1002e 0xf44418c83102d5 0x208c294498b80ee 0x10da4c6c4bd0892) (w 0x24cc121498f86b2 0x1a403083c49267 0x17d630d85f49323 0x142230dc3911019)) (q (w 0x994285480d84e6 0x265646383b49327 0x224c2f3499788fa 0x143c4c948938546) (w 0xa8a4c9c5270546 0x266e0b48999913a 0x5a24cec3cf09d1 0x267e07a88999132))) (q (q (w 0x222a4d0c1e903a9 0xb5415c49a3857a 0x13a24d3c1c3134b 0xcaa4d4c4790bea) (w 0x4b40b445c38b86 0x26b623484789357 0x5b22cec82f0b39 0x17dc2f3482f81ea)) (q (w 0x26be1e789968bcf 0x16dc2d249b18686 0x10bc01b84328b4b 0xf1401983c09367) (w 0x26de07a86a4936b 0x26e64d98363085d 0xd924ddc3cf08f5 0x13b21b2c3c1136a)))) (q (q (q (w 0xd40ea49bd879e 0x11f24dfc2b3056a 0x13a430b86190be6 0x270607a81688c2f) (w 0x18824e1c3f30679 0xcac28b85c10bda 0x271e25e84a0938b 0x27262f885e30849)) (q (w 0xd822dec5bd0655 0x272e25784b10072 0x12e24e6c35d0971 0xf1a41dc4af1076) (w 0x21f44d549cf8062 0x10dc084845493a3 0x170419549d3885e 0xcac43f85888b83))) (q (q (w 0x2756168831090ff 0x148a4ebc90b0621 0x3f433249d98c52 0x276e21c84490866) (w 0x11ea4ebc9d70e05 0x1dc4eec3b7118e 0x15c40b549df87a2 0x11f22e9c5d30c32)) (q (w 0x54423345558aaa 0x278e234847a93c3 0x26324f2c0f50545 0x271c38b49e785a2) (w 0x206418849e98e26 0x200430049eb8a52 0x180638b89e90fde 0x10ba400c3430fdd))))) (q (q (q (q (w 0xcfc1dc49e986b2 0x27be161831493db 0x121a063c0c711b5 0x64c13e4487832a) (w 0x7460c781d084fb 0x122228fc49b0a3d 0xc841b04489832a 0x9ee0c9827a86c3)) (q (w 0x82a106c1910419 0xc941ff420b8322 0x75e0c781d687ff 0x9e21b1c32106c5) (w 0x64410742798326 0x139624c84e4841f 0x132a1cbc323072d 0x125c26444cb892e))) (q (q (w 0x133624b84cc8993 0x24d246dc0991281 0x126c4934935864a 0x240e0c88902924f) (w 0x130a281c49b0a05 0x124c28b44c3891e 0xd2e18c834a8a2f 0x13121c7c31b071d)) (q (w 0x62c13344c5891e 0x6de0c381b684cf 0x6ea1f6c31d07d9 0x61c0dc41bb830e) (w 0xd2618c83488373 0x120a1a3c319068d 0x6342424483831a 0x121608289a6831b)))) (q (q (q (w 0x8124a0c49312e9 0x62410042058322 0xaa60d082a88403 0xa2a3c5470005) (w 0x150400145498a92 0xe2a180028a83 0x6722a1c5770339 0x15f40ce45778af2)) (q (w 0x6762bf819c8af3 0xcaa2bec5bb0655 0x18dc298432b8b7e 0x15ae31c856a8a63) (w 0x156a2b1c62b0ac5 0x17dc2b2455b8c32 0x15762db855c8acb 0x17122b3c5b70acd))) (q (q (w 0x18cc2c1457f8c66 0x150631a85408b07 0x15f22bbc6350aed 0x1894001457d8c6a) (w 0x16de31285bc8007 0xcaa2bcc6110af1 0x17b42e4432b8c22 0x151e2f685468b77)) (q (w 0x15622dec5ed0b81 0x16a42b045598b52 0x16262d485888ac3 0x15222cdc5a90b35) (w 0x63c00b45498b52 0x68e0d18016831f 0x5a0cac195002d 0x64400b4185830a)))))) (q (q (q (q (q (w 0x64e0c980168323 0x5a0d0c1a1002d 0x1ba400b45a98dae 0x170635180168b7f) (w 0x5a2e2c6ed002d 0x1bd400b45c98df2 0x17de34380168bdb 0x5a308c6fd002d)) (q (w 0x190400b46198de2 0x2600481b0802f 0x6c2007c00f0361 0x1b640d840138026) (w 0x120e18f84828363 0x120a0c6c31f0319 0x12340c64483891a 0x18963bd86ea831b))) (q (q (w 0x1222315c327090d 0x104c2814489892a 0x65619381948a07 0x16a20c2c6d50309) (w 0x1de42df45a9862e 0x6c63bd81b08b7f 0x1702319c3af09c9 0x1dfc2e245c18d5e)) (q (w 0x17263c585c88b8b 0x17da2f6c7870bd9 0x1e3c30845f78d22 0x18663c186188c23) (w 0x250200bc64b002d 0xa4c06e46358316 0x18de01c818e81bb 0x18e600780090325)))) (q (q (q (w 0x82a320c2ff0621 0x3344b1464b80ce 0x8741054687800e 0x344348c2f705e2) (w 0x153c27646a3801a 0x151c2cc46d58626 0x1b5e1c984628b33 0x1b66293889b0849)) (q (w 0xd92374c52f0e01 0x10444b543658722 0x1bb62e983ba8dd7 0xbc2378c16b0d49) (w 0x239427646f58276 0x1bf6031820a8df3 0xc4a3bcc50f1019 0x2064294477f848a))) (q (q (w 0x6cc25b4819862a 0x25ae19f89418976 0xf4c2e9c5d3076d 0x994479497580ee) (w 0x9d408582b491e7 0x27c60e786c6934f 0xedc4f9c4d109d9 0x16ac31d807707a6)) (q (w 0x1b1a4fac5b111ca 0x10da4fbc10f022e 0x3a436c49f986be 0x13a42e783b48db3) (w 0x27f6070843493f7 0x63a4ffc0e90849 0xb2436c4a018062 0x15dc30384c28db3))))) (q (q (q (q (w 0x280e0a684628c0f 0x1b1a502c52b0e29 0x1a421989b30192 0x1b1a503c45f08c2) (w 0x282622e8991136a 0x282e0a581470d8d 0x118a506c12d08c1 0x28461c58a0f825a)) (q (w 0x2702502ca050e31 0x16d418a4a13825a 0x1a1e06986868b6b 0x141a50ac033086d) (w 0x21dc23e4a178a32 0x22b42114a198b66 0x286e011834a915b 0x28761e783b70fde))) (q (q (w 0x10ca50fc1b30961 0x203c2eb4a218206 0x289608184349447 0x286e1db8a1b0769) (w 0x145a513c2450629 0x141a514c529050e 0x148a515c51907e2 0x146c2844a299452)) (q (w 0xe7c1cd83b4945b 0x15c00f85488737 0xfb200fc3b9076a 0x28be2118427017e) (w 0x2fc1f6801f0bbd 0xe5a05fc423084e 0x17ac2374a318752 0x41c21b446f8b6e)))) (q (q (q (w 0x15c1c745b786be 0x11f202bc3b9076a 0x45c4fc438f879e 0x27e61fb8a068bd7) (w 0x11e2305c54b0c15 0x14f2503c31110f2 0x238c4f84a33809e 0x148c15e84bb096e)) (q (w 0x7c2e649f18a4e 0xa5428f401f80ae 0x1736063812a80af 0x118c039838b076d) (w 0x3d4352814d02ea 0x26ac3524a3581c2 0x10941f48461029a 0x15d431d85e1146a))) (q (q (w 0x11f451ac5f90bde 0x28e627a8424946f 0x118a4c3c9870849 0xdf42584a3b8296) (w 0x73c4b24a3d8972 0x20e451a80e10dfe 0x1a9438b83cf08fa 0x5440a6814f0d8e)) (q (w 0x14bc3808461025a 0x15d40b44a358e2a 0x28d43854a3f81c2 0x12da51aca0511ce) (w 0xacc01b82bd1286 0x250e13981cf12ca 0x1b1c0a8890f08c5 0x1bfa487c2731286)))))))) (q (q (q (q (q (q (q (w 0xf3c411890f146e 0x239c385871b0e2e 0xff438a852f0e02 0x2702411ca05146a) (w 0x4b40a686a51052 0xbcc03583969053 0x9cc37f882908ce 0xecc29985370a16)) (q (w 0x1c0450288e70e16 0x208c23984690a5e 0x14e417849438e2a 0x14dc1784a358a16) (w 0x11e2520c273146f 0x251418a49c99392 0x5ec381890b1487 0x3a407a86650d4a))) (q (q (w 0x17bc40785e1084a 0x1c5c1e784770bf2 0xfa422c8a410dfe 0x1c0441184691286) (w 0x1c2c38d87150a5e 0x1c52411ca0511ce 0x290638089438a5e 0x2916383848712f9)) (q (w 0x1a94522899f0dfd 0xd0c230812d029a 0x28144118a410e26 0x2902523c70b11ce) (w 0xbfc40e4a41948a 0x29260a182f0948b 0x1ac17985390a0d 0x20a42338487072e)))) (q (q (q (w 0x1bfc23989430e02 0x11a41d987071482 0x239c5028823148e 0xbe44eb48298e16) (w 0xe2c400871693af 0x29062f2887b08c6 0x11ac1e6807d0b71 0x11e423e816b0736)) (q (w 0x1a9400c89ab01da 0x50c0a686c70d12 0x1c04520812d02a2 0x1c1438787150a5e) (w 0x17a42ba83fd0d8a 0x178c2f885e510f6 0x1c4c1a183e90846 0x208c4738829140a))) (q (q (w 0x178c2f889ad0e16 0xd0c41483e90846 0x239c38588230e26 0xe6e1af843480fb) (w 0xbcc1e6c29104f5 0xd5421a45b985ee 0x265c1e787169047 0x11540838437067e)) (q (w 0x1b1c4c083330672 0xe2c4a18701029e 0x118422f843900d2 0x1c1c50283f713f2) (w 0x28a2414c07d0766 0x183c31187e90652 0x85c0f082870a96 0x205c27788270a52))))) (q (q (q (q (w 0x26a42f985f111ca 0x5a20f0c4bd08ee 0xb24151421790fa 0xa1e13282730dfe) (w 0xa1c307c5330a15 0x11dc33285f90b4a 0x10dc21c844d01c2 0xa1e1e78469085e)) (q (w 0x26a426884cf0c01 0xf3c362870f03c2 0x78638b8713097a 0x18044fd84cf0e29) (w 0x1b1c0a8894b0716 0x1c4c25e81e113b6 0xa1c19f835506a6 0xfdc38b83cf1152))) (q (q (w 0x250c3808a0509e2 0x1c44383882908d2 0x28a203ec07d0e36 0x9bc28441e1902e) (w 0x16ac18a42878a36 0x118c06883fe88ef 0x1b161a184228c03 0x118a351c0d30d45)) (q (w 0x34068870f872e 0xaca3f4c98107fe 0x1f4386482984e6 0x21f62a5862280fb) (w 0x12c4257803903a1 0xae4147827c9287 0x1cc4f649a98576 0x27024d5c175086a)))) (q (q (q (w 0xeb43fa49db941a 0x180422f47f5882e 0x27b609f84608c03 0x9ea4fdc14f0d8d) (w 0x283617782f3019e 0x1432520c2710575 0x3940b44a4787fa 0xeb61d6833c9497)) (q (w 0xbc2507c469141d 0x5341794a4d84e6 0x26fe13989be949f 0x12ba528c0050231) (w 0x236c3784a5386b2 0xe4430048db80e6 0x4b450586f094ab 0x1cc21183e908ce))) (q (q (w 0xf041e289b5067e 0x23c04486c68de3 0x27fe21f89fe9417 0xbc252ac33914a9) (w 0xb4095429d853a 0x13b2016c29b006e 0x9c1a44a578bea 0xf12013c4250846)) (q (w 0x140c29d4a5980c6 0x28260688a0894b7 0x171a314c62908f1 0x95c2a54a5d8afa) (w 0x4b40b54a5f84a6 0x298e1a886c694c3 0x141a532c03103a1 0xe9c4a94a6787ee)))))) (q (q (q (q (q (w 0xe544bc86a4874f 0x1f438489f7022a 0x242c4c9497981c2 0x17e42f885a5102e) (w 0x25e423c89938dfe 0x1c341fb898f01c2 0x1f43848a050e36 0x4b40a788da93ef)) (q (w 0x1bfc4db899294d3 0x1c1c42f8273013e 0x118451a807d0e12 0x247a4c9c52f0e02) (w 0x190c3f684b70976 0xff43638a0b0062 0xf1c1ca8a691326 0x17842fc85750de2))) (q (q (w 0x14bc38085f311ca 0x1f438487150bde 0xf2453484668de3 0x264e25d84b6923f) (w 0x242c43189410a51 0x1c0c13282730dfe 0xb444f886649283 0x142c28785271216)) (q (w 0x1f4384891f072a 0x564344491f8e06 0x1fb423a80af103a 0x282c46d84630c86) (w 0x1c0c1e4807314d2 0x1fb4485831482b3 0x25fc1f081cf0d13 0xe941ca833d0d8e)))) (q (q (q (w 0x247c1fe83f302b2 0x1c1c37883cb1282 0x15742ba880f0e22 0x17c440b85f90b4a) (w 0x1c5429787010e06 0x11820acc07d0e12 0x22a41f488cd13f6 0xcfc1ae834f0846)) (q (w 0x1784297870102b2 0x1c5438887070bde 0x1c2c23c807d0e12 0x1c6c38b870d13ee) (w 0x9cc4854159940a 0x14a4380850f0a12 0x17c440b852f104e 0x1c542438479097a))) (q (q (w 0x1c1c38d81590e26 0x56638b8a050e1a 0x236e1fd810f0865 0x247e1fe814f08cd) (w 0x1c1c3f3892f13f1 0x56421c88e70e22 0x2814386807d0e12 0x24be40885f882b3)) (q (w 0xbda4dbc29104f1 0x16f431049f184ee 0x27ee21e847c93ef 0x27b2477c33f11dd) (w 0xd7425b49ed87fa 0x3344f44a69839e 0x263a535c359086a 0x20ea536c0d10192))))) (q (q (q (q (w 0x11f2537c4af070a 0xf2c41c49d993b2 0xbc35283c714e3 0x29b407086c70226) (w 0x29ce0968359131e 0x1bfc0b4882111ed 0x44c07089790d4a 0x33c1a686c7086e)) (q (w 0x141c28684550a1e 0x199453984871456 0x1c6c1c8812d0896 0x10e422f88cd08c2) (w 0x1c4438389f907ee 0x28140ac84690e1a 0x117a352c07d0e12 0x25e61c888831412))) (q (q (w 0xff4230814f0dd1 0x1bc442886431416 0x25e419e834f078e 0x11a438687110e0e) (w 0x1c54352870b02b2 0x1ba603e8709140a 0x1bc450588510c85 0x33c363835d078e)) (q (w 0xfcc46684610a16 0x564234870d0dd2 0x1c5c352871b0e16 0x1bc603e8709140a) (w 0x247c29d890f13ad 0x14bc3808391075e 0xef44a049798e2a 0x1a221dec45f0a16)))) (q (q (q (w 0xff419e890f07c2 0x1c044bc83bd07e6 0x203c2d288170a5e 0xf2c23e85f90be2) (w 0x1c3438887070de2 0x1c6c38a815908d2 0x1c2450287170e06 0x238c33243bd80fa)) (q (w 0xaf448582d1121e 0x205c29785270e02 0x1ba41e5847d0be2 0x1c5c1de850f0a32) (w 0x11a4386871b0e06 0x239c502871502b2 0x13ba1dec6a50e1a 0xf6c42885f58bea))) (q (q (w 0x190e32187ed0ccb 0x1fdc1e3839514c5 0x282c30d833d07c2 0x1c4438383f307fa) (w 0x1ba61a883c68d13 0xcf450586c707c2 0x14341c88519019e 0x117c46684610a0e)) (q (w 0x1c5c25e86430d12 0x1c4438384870e36 0x28140ac84690e1a 0xef4389807d0e12) (w 0x1f638686a511ce 0x13ba0acc44b1449 0xd3421743bd897a 0x295c428464387ee))))))) (q (q (q (q (q (q (w 0x17d423e468987b6 0x1b1e1d5806e8d4b 0x1bc601a80cd031d 0x121e12081cd090d) (w 0x1cba380c11302e9 0x22ac399839b077a 0xf4423e84390e6e 0x21dc2d888e50e4a)) (q (w 0x21421dec7290b66 0xd741f3839b1156 0x1ca439b84bd0e5e 0xd6c21a43e78c8a) (w 0xf6c1f384ee8e0f 0x16cc43b85b111ca 0x1ccc32283bd0e52 0x1cd21dec31302f6))) (q (q (w 0xfa423f84f90a0e 0x209c21184a10a1e 0x1c9c39b88ab097a 0xcfc1ae835b0e5e) (w 0x16ac2ff85e1078e 0xf9e39985af102e 0x13e627984cf0319 0x91412682410dfd)) (q (w 0x12f425b872e8e13 0x17cc47284ef0976 0x1ca439b88ab08fa 0x1c4e1e787328e23) (w 0x14ac39383f70e69 0x11f42f785e1084a 0x1cc439280e10e26 0xfa4032839502ea)))) (q (q (q (w 0x52c234846108c6 0x1c5e29b82f28e2b 0x252c230871b80d6 0x1c6c23348e787ee) (w 0x1c9c21283e908c2 0x14bc39a871d11ce 0x5d407087310a56 0x11e42f785e10296)) (q (w 0xbcc38e471b8e2a 0x242e16f82f911cf 0x191412582310626 0x1cc042887500c6) (w 0x17e440785530e36 0x1b2c0a5871508f2 0xb44497847c8e2b 0x243e10482f28e37))) (q (q (w 0x1c52497c14b0d95 0x1cca4a0c41f1156 0x1c443994979849e 0x1ca41e889790e23) (w 0xcc39286ff0c8a 0x27c04e808b0062 0x250439449d7883e 0x275c1d980a9001a)) (q (w 0x242a054c0ad0456 0x203c118831303f6 0x214429085f9103e 0x1cdc455873307b6) (w 0x1ca44bc841f00e6 0x1c9404c86cb028e 0x239a054c9d70152 0x8c417c82ff03f6))))) (q (q (q (q (w 0x17e440785530626 0x199c345843f08fa 0x9341e7817b02f2 0x21436581470e66) (w 0x1cc049872513ae 0x2a639480a90c8a 0xb3c10c805311e9 0xc4c0578345059a)) (q (w 0x15741dc83b7062a 0x14842fc863b101e 0xf6c12c847d0d12 0x1c8439b87330e52) (w 0x22ac05a872b0d92 0x275c43a841f00e6 0x1bfc048864510e6 0x1cda029c71f0152))) (q (q (w 0xa140ce40a985a2 0x13b42a38219059e 0x16c0148313062a 0xee41db880f11ca) (w 0x17e42f982310466 0x148423e881f0c76 0x1b243908725079e 0x23d2014c24d0e56)) (q (w 0xb3c1428051003a 0xc4c18a80af0162 0x8cc407855d0426 0x214440f85f90462) (w 0xf6c12685210d12 0x1c7c01480930c8a 0x1b2439087370e66 0xa605a80730e56)))) (q (q (q (w 0x1c9c08684391175 0xa6394802900a6 0x26ac028c1030ccd 0x1c5431d84390892) (w 0x1c9c39b87330a42 0xf444bc806100a6 0x191439480990e4a 0x1c7c01486cb010a)) (q (w 0x15fc3fc834a8053 0x7742a187370e66 0x8c41198211050a 0xdb438f8313062a) (w 0x18ec47280b10772 0x17cc40785530aba 0x1b2423e85f90bde 0x6411580730e56))) (q (q (w 0x1c9c01784350872 0x1c941e8803300a6 0x19144bc8729013e 0x1552014c0290116) (w 0x10cc21b8439067e 0x1cc1e883f900b7 0x434048864510e6 0xa437f809d10ea)) (q (w 0xa639480530e4e 0x1cdc455844900a1 0x203c054831080a3 0x1c7417f817b0cce) (w 0x191438f81790d16 0x11f4224873680a7 0x1c4c1f38724815f 0xf2c39b82d10622)))))) (q (q (q (q (q (w 0x24bc0bd8667015e 0x1c7417f8729028e 0xa438f81790d16 0x53402985f90c8a) (w 0x10d4207883e80a7 0x1cca057c95b06b6 0x84e38f80290e12 0xbfc1de82590e65)) (q (w 0x4f438e868b0306 0x5c40a3892f029a 0x1c7c02980ad0052 0x5c6389872480a7) (w 0x5d401b83cb078e 0x84c388802900a6 0x5d40898037006a 0x84e394802900a6))) (q (q (w 0x17bc23c846910a9 0x1c9c21f84270bc2 0x3e4066810d0cce 0x5d407083950d96) (w 0xcfc394821300a6 0xd1601483c5078e 0x434333843f0e4d 0x1224257434b81f2)) (q (w 0x12ec287872f0a16 0x14a4293898d067e 0x1c9c40b82d11312 0x32c08685f10cce) (w 0x1c5423e80f9019a 0xf2c39b80510e66 0x5d40708723068a 0x84c38f802900a6)))) (q (q (q (w 0x13d439a43458e52 0x1094293850f0a16 0x17bc2f885e1102e 0x1ccc16883cf08fa) (w 0x1c9438f80e10e6e 0xd2c06580cd068a 0x1c9c07c86670e52 0xa40298175021a)) (q (w 0x5d40288714868b 0x14c1a287290052 0x281a014c2130e3e 0x8c2028c44905a2) (w 0x4dc2a44053900e 0x25411f4213826a 0xbec1658310868b 0xbee0a684668597))) (q (q (w 0xbcc1a5c29105ed 0x4c00786ca877b 0x50c17943e78e5a 0xf9e00483e68abb) (w 0x1a2620c840f0a0d 0x90237fc30b05e5 0x70425b4709811a 0x1c560b389888e23)) (q (w 0x90a42ac09b0791 0x90a439c93303ae 0x107243ac2411206 0x704258441d81ce) (w 0x240e05183c691cf 0xeda43ec87d0a2d 0xcd422948c7918e 0x27dc514445188a2))))) (q (q (q (q (w 0xf9e39683e688a7 0x2062485c27705e1 0x129240cc24d097a 0x20ce25e85291066) (w 0x24be04780890d95 0x1c8c365885f148d 0x25e60e0823c9283 0x275e17980cf05dd)) (q (w 0x220c4fbc34f0679 0xa0c310851693f3 0x28264548460940b 0x10d2512c29504f5) (w 0x8ca514c42f0de2 0x51c0ba45938b26 0xb0c4954a57821a 0x2246448831494c7))) (q (q (w 0x64a539c1130dc9 0x10441d64a758196 0xeb61bc846708c6 0x1434283829504f1) (w 0x29e6033887494ef 0x10dc219837b06c5 0x29ee40b852486c7 0x143253ec3f70a19)) (q (w 0xa561fb8507052a 0x143253fc21111e9 0x2a061fb829504f2 0xae2541c2090b71) (w 0x63c1214a858396 0xc8c1304a878322 0x4a40c142618642 0x224616188909513)))) (q (q (q (w 0x12bc25c81ef03a1 0x256c207843483a3 0xe1425b4a8b86b6 0x19cc0868662951b) (w 0x2a461ac84b8951f 0xeb61e483ad0789 0x742549c3530679 0x9f415a4a9586b2)) (q (w 0x26a40ea81a703d6 0x2a661278646952f 0xd1e18c8a5d068d 0x1f0252ec553045d) (w 0x2a6e24a849714a6 0x8ba4f7c24d13dd 0xd6425b4807900e 0xe141be8434953b))) (q (q (w 0x16ac44482a0953f 0xc401984b89543 0x2a9617c88fc9547 0x2a9e0a380cd02e9) (w 0x2aa609e847508c5 0x2aae088810b10e1 0x27841ff841108c5 0x472557c395155b)) (q (w 0x60a558c005001a 0x209a0aac0ad02aa 0x44453a4ab38a1e 0x142255ac2b90566) (w 0x6d43db4ab78c56 0x2aee066850a9573 0x2af619e83f31411 0x5d255fc1b3045d))))))))) (q (q (q (q (q (q (q (q (w 0x27c4744ac180e6 0x2b161a183b89587 0x185a563c3d309dd 0x2ae43944617879e) (w 0xf3c463847c9573 0x10761a1841c918f 0x2242564c0f50849 0x1a4a565c24d036a)) (q (w 0x2b3639f86b10266 0xeda567c0f51305 0x20c3554ad1879e 0x13ec2504ad38eae) (w 0xd0c2f085ff0846 0x3c00485c889f7 0x243674ad58f9a 0x8f256bc747001e))) (q (q (w 0x3c0048191031e 0x1845004ad98362 0x2b5a500c23f047a 0x275c5004ad78026) (w 0x2b660098ad895b7 0x80c56dcadb05e5 0xaa618482a895bb 0x2456fc0130da5)) (q (w 0x2b863af82030412 0x1d7c004800f15bd 0x72408282ba95bf 0x2b9604e86d295c7) (w 0x2b9e07c814502e9 0x2882572c09715c9 0x18a42934a218252 0x5140a486d28c53)))) (q (q (q (w 0xbdc10e82f095d3 0x2bb6069846695d7 0xd82577c35d0075 0xd0c3ac4af1947a) (w 0xa5c1774af38ec2 0x7c40f5823c95eb 0x29e653c824295ef 0xe5a57cc3091419)) (q (w 0x2bee23389570146 0x2bf6101893105e5 0x8ea57ac28f15e9 0x1e7257fc1f103d6) (w 0x2882580c3d107b6 0x1c571827d07ee 0xf6c4c6427d85a6 0x2c1631d83b69607))) (q (q (w 0x18e2583c3fb06c5 0x2c263e2865504b6 0x2c2e2338957072d 0x44c586c09d02e9) (w 0xfe457d8a56961f 0x53449e8b0f0322 0x72415d4a578412 0x2c4603182f295f7)) (q (w 0x1c92589c27b05ed 0x1944a54b158686 0x2c6625d84b0962f 0x1c2258dc1cd0481) (w 0x23411d4b1d837e 0xc3a58fc25d037e 0xd4120430f9542 0x7401f4b21805e))))) (q (q (q (q (w 0xccc1f2401d86ea 0x12f4275403f87c6 0xed21f1c24d06eb 0x15721dac4231146) (w 0x1a40a943e58616 0x1b0429586bc8abb 0x1aa429786bc9147 0x204612288108d7b)) (q (w 0x8ca591c14308c1 0x110c36c4b258baa 0x2c9e19984cc8db3 0x2ca63a884430cd1) (w 0x2cae39b84430ccd 0x19d2596c3830999 0x1efa597c43d0886 0x1a0e5978683087e))) (q (q (w 0x2cc63d184490ce5 0x63a599c4490cbd 0x1ec259ac1470296 0x1e4259bc6831662) (w 0x21c259cc671087e 0xdf44dc4b3b917e 0x18ac28649b9885e 0x2cfe031823c967b)) (q (w 0x9025a0c43d0ed1 0x7bc1204b3f967e 0x51459d4b4383ea 0x2d1608a88610292) (w 0x2b625a3c57502d9 0x2b6624a862b0382 0xbc4179820914e9 0x2d2e23484609693)))) (q (q (q (w 0x1c925a6c05f00e1 0xc9c2444b4f8106 0x18ce11286328913 0x1b1a378c3250de1) (w 0x254505405f80be 0x282e08a8aaa8d8f 0xe9a555cb2f1661 0x77c00e43a78646)) (q (w 0x77e0098638803b 0x2bea31cc4f71409 0x2c0574a05822e 0x214e0058852815f) (w 0x27e24c0c8871301 0xccc1b249f98642 0x2bee3c18b0886cb 0x77a3f4c8870fd1))) (q (q (w 0x3454141df8362 0x121e00584869507 0x2b5a584c22109c9 0xbc50a47478e8e) (w 0xe361c6853c942b 0xaea56bc02f0571 0x2b94597c10b04ea 0x12c451e84cc9663)) (q (w 0x2af445486d696a3 0x182c26246d78022 0x2ad40e4818e898b 0x19441e987928c17) (w 0x2d5601b8a7496a7 0x1f925abc0a111fd 0x1f7a5acc7d7097a 0x2a1a5adc7d3097a)))))) (q (q (q (q (q (w 0xfc1c44b5d8026 0x3c0098610807f 0x12e25afc7d10012 0x14142334af195e2) (w 0x282c4624b618912 0x10ca505c00b10e2 0x192c1784b638826 0x2d9608482b48c97)) (q (w 0x65253dc50f14f5 0x1254004800f0026 0x2da613481de96cf 0x3c5b5c013031d) (w 0x15e42d34b6d8362 0x2cae59587268b4f 0xbc25b7c4bd0a49 0x26ca576c14f15da))) (q (q (w 0x4bc2a44b7187ee 0x50c2314b738262 0x2dde06482f696eb 0x9cc41480350569) (w 0x23141bd895296f3 0x1ad24a9c433086e 0xd7c25b4b7b871e 0xf6c4124b7d8c56)) (q (w 0x2b5e0188ad696ff 0x2e0617b80611261 0xbba5c1c1c90485 0x7d45a84b819702) (w 0x2e1e08782b4970b 0x2d2a5c4c1cb0565 0x7145b44b4b87d2 0x1ac25c5c2b50572)))) (q (q (q (w 0xd0c05f4b8d8686 0x110c0748900817f 0x45454249018592 0x2bd457b8b66971f) (w 0x2e2c5aa82b295ef 0x12c425c88d703ee 0xc1c1784b55838a 0xa7614e880c9723)) (q (w 0x2e4e033806b1295 0x2a3e20f8113151d 0x4c00780090c31 0x80c4eb4b958f8a) (w 0x4c0048190972f 0x3c00486dc9733 0x1c925cdc7970026 0x1e6a5cec799036a))) (q (q (w 0x128a5cfc73f0a5e 0x14bc5ca48039006 0x1d3a5d1c7471743 0x11e43de474f8a56) (w 0x14b43a34ba58a56 0x14bc29687dc8e8f 0x2e9c3a7874a974f 0x172429686ce8e9f)) (q (w 0x2ea629687d6974f 0x2eae07a80e50ce5 0x3c00980090dc9 0x199c0738726975b) (w 0x1ed45d64bab9756 0x4c00485c4975b 0x2b525d7c7c1001e 0x17541db4ad58026))))) (q (q (q (q (w 0x6d43ec45d58462 0x254c2304bb18e6e 0x1f9a5d9c3f712ae 0x1f9a5dac37d070a) (w 0x26e21bcc3790702 0x12a40658193072a 0x1bac5b887e70a16 0x2ed419e83a70836)) (q (w 0x255c49e8bb31296 0xeea20dc3f708c2 0x26e61a186eb8106 0x19d25dbc0f50549) (w 0x2ee616882b9020a 0xa825ddc52f0f71 0x22e40da824d0b3e 0x1ca42b9826503f6))) (q (q (w 0x1d6c3dd850905e6 0x1ef42998537101a 0x118c3dc862b0a56 0x2eec3a1849d02a2) (w 0x2eb22cfc00d000a 0x8fc1218afd03d2 0x22e617b82f30522 0x1ca42b981b5061d)) (q (w 0x14ac3dc430f8eb6 0x9341874bbd8f7a 0x2ef413987bb061f 0x99445c870d0eb6) (w 0x1ac17982f705f2 0x1d0c2cf806900ca 0xc3c3ad459f9776 0xc442a78ac6861f)))) (q (q (q (w 0x194405082590f26 0xc3c3868b1f1172 0x99417482e710be 0x12f43ad859f0eea) (w 0xbe42b987bf0f76 0x1d0c1838309175a 0x14d424e8ab71776 0x13cc251430f977a)) (q (w 0x153e40b894d0a4a 0x239427584d30f71 0xbbc13282a10b42 0x12f45dd874303f6) (w 0x93418785730f7e 0x1ca40da87bb0eb6 0x23ce28788f29173 0x253429288630946))) (q (q (w 0x163455bc8170a9a 0x6d45de88b9045e 0x1eec25e875b049a 0x22e62b987290f7e) (w 0x218c25188f30f79 0x15344a6854f0a4a 0x1eec25e875b102e 0x153e2b987290f7e)) (q (w 0x29f435a89c10f45 0x1ee429587bd029a 0x1e4a479c2f1025a 0x19441a1808d078e) (w 0x1f9c12c83cb0f46 0x1d6c26784eb09d2 0xcfc3df87bb097a 0x1dd427987bd10be))))))) (q (q (q (q (q (q (w 0x128c2cf8bbb0e86 0x10e430187b9094a 0x222431385290a4a 0x23cc13282a10b42) (w 0x1eec25e8bbb0e86 0xc3c2b987290f7e 0x18542b788b90e1a 0x129624e862b0a9e)) (q (w 0x1ad412c89f50629 0x23404e87930ca2 0x1e8a2a7c75b0142 0xa8c5b889c70842) (w 0x13ac1328439099e 0x205c47288f30a52 0x16c42b688890bfe 0x18ac39485ab0b5e))) (q (q (w 0x91429587bd093a 0xc3c3dc854f0482 0x2eec3a187bf097a 0x22e438687bb0ae6) (w 0x91418a84a50366 0x1ee43ad854f0482 0x1eec2b984a50366 0x242a210c8b90e1a)) (q (w 0x1ef421086e5029e 0x1d0c18787b90a56 0x25f2187c59f1776 0x14ac31587bd07fa) (w 0x7c45d644218f72 0x9041438b790406 0x14ac2a787bd0486 0x7243dd87b90c56)))) (q (q (q (w 0x2ee2252c4210dca 0x1b940e484a5057a 0x10863ad87bf0842 0x2cdc252c2d11031) (w 0xae408b81050cea 0xc3c210870d0eb6 0x1d0c2cf87bf0f76 0x20622a7c49d1776)) (q (w 0x45c08285a1966e 0x22e44b28bbc9173 0x1c343ad854f057a 0x1efc3dd830f0842) (w 0x12745dd87430b3e 0x163453d880c8a9f 0x21240fd822f0c56 0x11fc40148b98612))) (q (q (w 0x2eb457a8a2d03f6 0x2ef413989bf1172 0x12f4210870d049a 0x2eec3a1859f0f7e) (w 0x6cc3dd875b093a 0x153e187854f0386 0x153c15e8b791779 0x153e1878bbb0e86)) (q (w 0xaf416888e30ce9 0x238c5c385a09007 0x12743dd84210e1a 0x153c372880304e2) (w 0x1efc3ad830f0b3e 0x168245ccbbb0e86 0x227c52080fb021e 0x153c37288031172))))) (q (q (q (q (w 0x1eec18784210e1a 0x1d0c24e87bf0eb6 0xc4a187c59f1776 0xb0c1884421849a) (w 0x9d455d82b48a9f 0x168653a8aba8b3f 0x200e07e81070321 0x5b245cc08310d1)) (q (w 0x1d440948f38106 0x166c31149bf8496 0x251c3f687648b37 0x27d6139850a928f) (w 0x24a6161892913dd 0x1c6a4aec1ab12b9 0x19cc3d187b1166e 0x27be0df82408e37))) (q (q (w 0x1b1c4388841078d 0x188a363c22b11c2 0xa2c28b884194be 0xc442948525088a) (w 0x14d445a86f091c3 0x2034139860d12fa 0x29ee15e88a51052 0x291a475c8eb09d5)) (q (w 0x1b1c3c84abb84ee 0x13a6274899d0796 0x1854407881711c1 0x2aec274c4e90c3a) (w 0x93412c870b0c9e 0x1d0453d88eb048a 0x1e8c3ac852f099e 0x11fc36f87a5097a)))) (q (q (q (w 0x1eac24087af0f62 0x9742cb46158f5a 0x41415c499d84b6 0x27325c3c1cf15eb) (w 0x6945aa49cd839a 0x2d560e58b51167e 0x2d5443581cb1709 0x8c401081ba96ab)) (q (w 0x940dc41bb845e 0x2ee629787aa970b 0x9945c04bbd8e82 0x218c5dfc59710e2) (w 0x6cc0e081cd040a 0xa1c25d8abb0962 0x16ac3d788eb1112 0x229418a852b099e))) (q (q (w 0x1dc43d38b550e4e 0x1ec430a87a908fe 0x2f063d687ab177a 0x29ec0d98b1911d5) (w 0x133c26b87af045e 0x1ea423f881f0a56 0x1eb43d58bbd0c2a 0x1eba26bcbc10e16)) (q (w 0xc5458cca7b0a56 0x2ef423f84d70b56 0xd143c844d78f56 0x12fc2588a1d040a) (w 0x11fc3b887a70976 0x1eb43d186150f52 0x2aec2dd84e90f62 0x1ebc24182870bf6)))))) (q (q (q (q (q (w 0x18ec29584cf09aa 0x1e8c3d886df0f4a 0x96432782450f56 0x9343858b55114a) (w 0x1ea45de87ad09ae 0xd163d3847f0c2a 0x12ec55d82050961 0x14ac3d788e1050e)) (q (w 0x189c18882f915b6 0x2d5445283450b56 0x135c122824d0e16 0x1e9c3d28bbd0f56) (w 0x1ea423f87710dbe 0x1ec43d687a30c2a 0x12c45a18b50868b 0xd161a287588907))) (q (q (w 0x29d2267c2091701 0x2cfc54282b30066 0x2d440fa81f71686 0x135e43581cb0972) (w 0x203418a850f1035 0x14ac3a087af14f6 0x1ea425e87ab0a5e 0x1d643b887b109ae)) (q (w 0x193c4ce86c689d3 0xf2c1e783db0f22 0x8145df82a08bf7 0x12c40d981c1039a) (w 0x13bc25d84bd0f52 0x1ebc1438abb0bf6 0x1eac297852b0e82 0x16ac2d8888911ca)))) (q (q (q (w 0x1ec445287a3062a 0x1dc43d384e90e4e 0x5a435944e98eb2 0x185607089648bf7) (w 0x1acc11781690366 0xbbc4c2812d03f6 0x2034139853505e2 0x14bc29587410f5e)) (q (w 0x6ea363c81f0ada 0x1c2a4cec5430b06 0x186c4e146c78d8e 0xf6c3c885070c9e) (w 0x149427787ef0a1e 0x28f425c84bb067e 0x8c40d980730962 0x1e9c26884d3045e))) (q (q (w 0x270e29587af0ee2 0xd3c43889910dad 0x12bc2588791038e 0x12ec1e583cf1286) (w 0x1e9c4e188eb09da 0x1ebc55d87b10e16 0x23942d788170a56 0x14bc3a083150b62)) (q (w 0x6d425148eb8f46 0x229447587a9097a 0x18ec2ff86c70e4e 0x1c2c3ac8345103e) (w 0x1b1e3d587b109d2 0x1c9e2978b190e81 0x1eac36385ab1096 0x13a63ac84e90e16))))) (q (q (q (q (w 0x193a363c0e102d1 0xf2c1ed83c7012a 0xd1e1e7834691d7 0xb4c16a82a90b2d) (w 0x652154c771020a 0x1e441048b570b42 0xf2c1e78af70a1e 0x2aac38d895d0a4e)) (q (w 0xc542d788170552 0x72c4b28829057a 0x13a431584890ee2 0xaa63d187590f62) (w 0x12fc222887f0375 0x11f426e84d30982 0x239443b84ed09de 0x6520ddc5b10b66))) (q (q (w 0xaf445a8b7911c6 0x6ec189831505f2 0x12743d2876f0e36 0xa7c3d187b10c56) (w 0x1224297874104e6 0x130603983c68377 0x1c6e0d984ad0466 0x17ee096814d0bf5)) (q (w 0x2af41ca80890fed 0x3842fd86911106 0x1e44327871b12ca 0x6ec1e583cf07b6) (w 0x1e9c13982a90e16 0x122440f856d0ee2 0x14bc3a084e90c56 0x6ee3d187590f56)))) (q (q (q (w 0xefc04d891f0329 0x17ee1fe892c877f 0xd741df88d50329 0xefe3158489096e) (w 0x12b40e688590329 0x286c3c885fb077e 0x111423486e10afe 0x137426884bb097e)) (q (w 0x13b4277847d08f6 0x127424487a50ede 0x1c6e29787410c56 0xd3c55e814f077d) (w 0x25430d84ad0952 0xf6c3c8864f11d6 0x1dc43d3871b079e 0x1ec43d1862b0912))) (q (q (w 0x1b5a1dfc52f0e82 0xd741a7819502a2 0x15fc25b8a1b0f22 0x8bc37085fb0366) (w 0x12ec25f844508d2 0x11ec26e84d109a6 0x1dbc27684ef08fa 0x127424487a70f4a)) (q (w 0x1d043d887a30c56 0x12a61df870b0a5e 0x1a4226ec08f11d1 0x65442f861b829e) (w 0x2241d6471b8912 0x137438d8151072a 0xf3c1ed87910c9e 0x21dc1df84a90796)))))))) (q (q (q (q (q (q (q (w 0xc542d885b311ca 0x14bc3a081bb114a 0x1d643b887a70f46 0x1eac315863b103e) (w 0x32434841bb89d2 0x9cc45a8195077f 0xbe43068b790552 0xc5418982bd114a)) (q (w 0x6ec2d58759177a 0x21c20ddc4e90912 0xaa659f8241011a 0x12e4551809506c1) (w 0x1eba04ac241147a 0x205c29585250ef2 0x1eaa254c3110b5e 0x2c7443844e98e4e))) (q (q (w 0x1ebc1438abb0b2e 0x2b6c10482030a56 0x1d0427484a905f2 0x135c3d484bd1772) (w 0x93438582450ee2 0x1d640dd82590c9e 0x2b6a254c7b10f56 0x2aec2cb82050612)) (q (w 0x70429587af050e 0x9143b887a7012a 0x964327824d0e16 0x1d043d587590376) (w 0x189c47040959772 0x128c30285ff101e 0x1ebc55d82a90366 0x1ea425e87a30a56)))) (q (q (q (w 0x22945dc8741012a 0xd1436f87a50952 0x193c126870b048a 0x1eac3ac81bb04b2) (w 0x21c46f40958f62 0xaa40e68870840b 0x53c51a85fa8553 0x814154827707fa)) (q (w 0x12243158bb90e82 0x9343858245012a 0x1d640dd82590c9e 0x6ee04d823e812b) (w 0x21d2154caa315e1 0x2543d643458142 0x2840e48240812b 0x13a61ca86f08953))) (q (q (w 0xa9a306c259158d 0x3c429e464f8366 0x15b42d5854e8dbf 0x160c2a1454f9496) (w 0x1c2e1e7898c8b07 0x145a36fc0eb0dbd 0x1ec2a3461f8c3e 0x2eac359471b80fe)) (q (w 0x1de624484b48e4f 0x29d23d2c84d0461 0x2a141598b3f1642 0x3ec438487f8396) (w 0x23561358a2c914b 0x149429484090a2d 0xa4414b82b28813 0x238613a8a4691bf))))) (q (q (q (q (w 0x1a2a475c2c50621 0x166413349c3858a 0x246612589188b33 0xbcc2fc82f91119) (w 0x22745db488d88fa 0xc2b48138943b 0x4e60a882f68007 0x15a60b6884d0469)) (q (w 0x2ca426c3e913e9 0x14ac3ef4a478796 0x2aae3fe816a94f7 0x2aee18c831d0851) (w 0x8b4563c24100f9 0x2bc612280730366 0x16660c580c10b31 0x1f257bc0a11635))) (q (q (w 0x95418a4b199402 0x27025aac2c11637 0xc124ccc0f51332 0x26c49943058b4e) (w 0x244e1a189128b4f 0x1f25c0c0490255 0x2841214bb995fa 0x8f4132864e977f)) (q (w 0xf3c32b464f85ee 0x24aa580cb010c9a 0x8fa5e0c2c301d2 0x1a9a5e1c20304b6) (w 0x2a43334b4f969e 0x252433540a99212 0x3a432f49499212 0x9025e2c41f1756)))) (q (q (q (w 0x2e625e3c25d037a 0x6725ccc1b1001e 0xc4c16782cd0606 0x16625e4c24d1096) (w 0xcfc4c94bcb8506 0x2f3646e87cc9327 0x8d25e7c4690c51 0x225c417458b8b16)) (q (w 0x14ac3cf4bd19592 0x192c1774bd38f36 0x2f5629587e08c97 0x1f3456a4bd78fb6) (w 0x1d8a5ecc52b15ab 0x2f763b38bdb8a56 0x2f7e32d82c50c89 0x15c25f0c8791231))) (q (q (w 0x1ac51846f98df2 0x26f612689bc9463 0x2f8e2e4852b0c31 0xaca5f2c27317ad) (w 0x9cc5ee4be7831e 0x1d5c03c864897d3 0x2fb629587c497d7 0x1f4a53dca7b0fc9)) (q (w 0xd0c5f7c7d70a56 0xf3c2fa89ba97e3 0x26ec43c884a8beb 0x29862ba8a6090f3) (w 0x170a37cc4db0df1 0x14825f9c46d08d6 0x14ac3d54bf58ada 0x14bc3984bf78f5e)))))) (q (q (q (q (q (w 0x6d45928ac497f3 0x1ce42978762964b 0x2ff65dd874297f7 0x1a625ffc52f0ca9) (w 0x14bc3ef4c018a5e 0x124c24785229807 0x301615e82b88927 0x301e11983150366)) (q (w 0x30261938321095d 0x150a447c88f176d 0x73c5774c0b8606 0x2bbe0208105011e) (w 0x2e4252ec24d14b9 0x2f9a5b4c00f16d2 0x21dc4d64be78326 0x303e1408598981b))) (q (q (w 0x652608c4d9076d 0x2fa609c62b039e 0x14a205fc63b0bc2 0x1a7a60ac2c5087a) (w 0xb143d049c39386 0xb145af4c178e4a 0x4c2f643e787ce 0xa9a009c00f0012)) (q (w 0x86c5cc4c1984ca 0x1f6c5b787de9837 0x300c3a84b6f8fa6 0x18ec60882309807) (w 0x30462fc85ef0aa6 0x1f6a5fccbf90e39 0x2d9260ec74d03fe 0x1aa22e6c1090b9a)))) (q (q (q (w 0x1d3260fc73f0106 0x17bc4d64a999532 0x4e3e48012935b 0x1f6a610c3430fa9) (w 0x1e82611c74d0a5e 0x1d42612c6710892 0x12f43324c278892 0x30ae580847c9853)) (q (w 0x19a2616c4bd0ec1 0x1d40b64c27984e 0x30941e78808985f 0x2592404c47908f6) (w 0x20c20e4c31805e 0x1d2429787d2883b 0x10dc01c83629867 0x12b421b4c358572))) (q (q (w 0x30e65378434986f 0x263c1ac8a9b0a0a 0x23c0574c3b893a 0x30fe19c8454987b) (w 0x310608781170329 0x30e2621c083118d 0xf1a61cc3591536 0x13a44404c45965a)) (q (w 0x294c5378b2d13d2 0x2d4424e83591536 0x220624e8c3889d3 0x1a1c4d48039152d) (w 0x20ae1e7882a94df 0xf445824a978106 0xd6421a4a9b8bde 0x6c40048b6a960b))))) (q (q (q (q (w 0xf3c5cf4b6b801e 0x10dc1bd84549873 0xc8c41f4c478866 0x312e1ac894f1893) (w 0x147a3a3c74715a9 0x17ba493c92716c6 0x13ee1e7847d09f6 0x246a5b1cc490791)) (q (w 0xe40ea491b897a 0x19a4297867c9893 0x313e1278664989b 0x19f2432c8650461) (w 0x2f9a628c6810a56 0x2c02629c323072a 0x2ad262ac3cb078e 0x2eca55acbe7039e))) (q (q (w 0x23761fb814b11ba 0x315e32d80790f41 0x251a62cc09902e9 0x40c54749478456) (w 0x106e24b841a951f 0x282a5e2c29f1789 0x107c5a24a0b8022 0xcbe1978364968b)) (q (w 0xa721b2c0cb1015 0x1c2d0429d84d2 0x131624784c48b43 0x114a405c45b05e5) (w 0x5450544538926 0x168600a85a09417 0x2ab262dc3d1076d 0xce43874c5d80ca)))) (q (q (q (w 0x104658583ff0822 0x191c387c24f1851 0x30a63a687490ea2 0x82a62fcc5308c5) (w 0x173c5624c618436 0x2e3435d4ac589de 0x19642968646971b 0x3196192850698c7)) (q (w 0x7fc60e824f0ca9 0x319e594874083ff 0x19f255dcabb0edd 0x1d0a3d5c7ab0886) (w 0x19ea3a0c741087a 0x21fa634c7a90886 0x274a46bc1cb11ae 0x27f2198c3210662))) (q (q (w 0xf6c31e49d3867e 0x7bc27449fd8892 0x13a65298a911102 0x165c5af843d1759) (w 0x1eb421e87ba9103 0xf3c4c44bad8fc6 0x1d0c39f8c6b8686 0x1e6c63587b898db)) (q (w 0x1d42635cc6d0a5e 0x14bc3d54c6d8e82 0x2d22633cc671806 0x31be08d80150192) (w 0x80c5cc4c719642 0xcb4192833098e7 0x8fc5008b168663 0x43c45d4b179726))))))) (q (q (q (q (q (q (w 0x17b425286629177 0x75263ac5c50da6 0xe5451d41ed83da 0x212c61685289477) (w 0x17e42f8880f102e 0x25844b24c2d88fa 0x43c4b1496184e6 0x227c520496384e2)) (q (w 0x2cea63bc0fb11c6 0x14e42314c798212 0x18ac035880d18f7 0x2da263ec2f105ee) (w 0x2b8263fc2f30612 0x2a1a640c2f71722 0x82409c426184c2 0x31bc29a85a09907))) (q (q (w 0x31f61398c7c98df 0x42c3698c8597ba 0xf841e14ae995d2 0x119c231842d1152) (w 0xbda643c089072a 0x2f6c3b382731726 0x2f6e369811b02a2 0x341dfc271077d)) (q (w 0x2f72574cae917b6 0x2ba65748bdb92c2 0x3430dc2710c35 0x1b4c0a88c849913) (w 0x5840954c8581f6 0xe5444184630896 0x2f6e6428bda82c3 0x2da25c0c2d51701)))) (q (q (q (w 0x2ba2103cc7f040e 0xb4431e4ae997b6 0x2da625e8819189e 0x19ec41a82d11859) (w 0x2abc338483596d2 0x19cc006868109f6 0x13ee25e881905a2 0x19ce55683950f31)) (q (w 0x19ec1688c2d079e 0x3408a8c7d09f6 0x5d4042883489f7 0x13ee574807d09f6) (w 0x194c35d82d1137d 0x321a329cb690cf6 0x15b40b648358022 0xf3c0418521137f))) (q (q (w 0x20d43384aaf849a 0xb4433c865f155e 0x1e625b4c0e11032 0x1f0435d8aaf106a) (w 0x46c329c65316d2 0x14ea3e0c00d01c2 0xb446284b6989b6 0x1f044b08bef1032)) (q (w 0x13ee574807d09f6 0x5fa3e0c10b02fd 0x23f403987c102ea 0xbc40fd82f90616) (w 0x13ec63a827105ee 0x13ee03e8ae9049a 0x13ec0a8814f18e9 0x1d44df44fb80fa))))) (q (q (q (q (w 0x9344fe863d0a42 0x19e441a47c18892 0x197c3e08aaf184a 0x112459b81150f83) (w 0xbe447c49bf81c2 0x26fe0a889be91f3 0x21403186ff0305 0x2c2429d46ff82ea)) (q (w 0x220c19e49fd85e6 0x18ec290434d869a 0x30941e780830772 0x1bfc32f83ef069a) (w 0x112433c866f049a 0x2cdc21a833f0866 0x198c4df81510872 0x13ec2248b3712c6))) (q (q (w 0x22321a6cae900fa 0x13ee04c80631602 0xbdc17881fb1549 0x171438780168cdf) (w 0x1cc27d866f04e2 0x934080817502f6 0x26c45e944fb80fa 0x2ab41c5839517ee)) (q (w 0x42463e8679801a 0x2abc33946ff869a 0x42463e86ff0d76 0xd3427d807d01c2) (w 0x164227dc00d15d2 0x1ac1178463181a 0xe4c225467383f6 0x11a41f784630b9a)))) (q (q (q (w 0xbe40b0881d186a 0x6a433982f307ca 0xae40d981d503da 0x93440c82bd0cf2) (w 0x2584006801100fa 0x2fbc574834d09f6 0x6420b0c4fb12c2 0x13ee17982f104e2)) (q (w 0x206415e8c7717cd 0x19cc35185c48ce7 0xbe440e846908c2 0x9340b0893d09f6) (w 0x5861a6807d15d2 0x102c2de467382a2 0x17bc4138bc908f2 0xf541ec88170b56))) (q (q (w 0x5a441c856f0ada 0x3844b08be28cf3 0x16a42e085f70cf2 0x50c2e285bf030a) (w 0x4b4339814f029a 0x58603e8ae902c2 0x2ab455783950f21 0x4240808c7d0d66)) (q (w 0x118a0c2c00d01c2 0x5d403280630e2e 0x17de5f687cc8b7f 0x22a416a804d0b99) (w 0xfbc23a85f7040e 0x1ac55689e108c6 0x602026c00d0022 0x17dc10345cd9702)))))) (q (q (q (q (q (w 0x10cc1f780c70b9a 0x13417b83e517ee 0x1f40c289610b7e 0x10f421c834d15d2) (w 0x424452404d82c2 0xac440f8abe818f 0x2e6418982d50b56 0x1e9c17c830903f6)) (q (w 0x258c27d82f71722 0x31c59d801504e2 0x1f4574824d009a 0x1360b0843d069a) (w 0x544063814f1675 0xd340b0843d009a 0x13463e8bd6809b 0x11a4343846082c3))) (q (q (w 0x201c189418580a2 0x61463b867e869b 0x17b400a84fb05f2 0x586026876502c2) (w 0x6160a8814f0bd9 0x3132026c04d02c2 0x2fec619881905a2 0x13403e8115166e)) (q (w 0x1d5c569882a82c3 0x11246278649106a 0x1d8433586ab097a 0x1f022dfc0e10ebe) (w 0x16fc32980e10892 0x3403e81610236 0x291431f416181c2 0xe54231846908ea)))) (q (q (q (w 0x27222dfc6470c9a 0x119c23183e908d2 0x30cc21e8c6a8b9b 0x2ef421e85cd072a) (w 0x13407081610212 0x18fe407884a82c3 0x1fe43b088d30625 0x17e42f9880f11ca)) (q (w 0x2aa4231846908f6 0x26403287ed1602 0x2ef2329c175010a 0xcfc4a58479115a) (w 0xf0c3a783e908d2 0xe54044846708c6 0xf2c1e785bf173e 0x12f41268c4f0d4a))) (q (q (w 0x10d41fb8a6e8b7f 0x10f45de86738866 0x16fe03e85bf0872 0x11a423a88d31039) (w 0xe5462187988d0f 0x93434384630716 0x10cc1fb8ba88dff 0x1bfc21c843d177a)) (q (w 0x2fec2df87490d76 0x13403e81610ca6 0x16fe0268bfa82c3 0x5e00b89a718c5) (w 0x67c0d081a31741 0x194e49e80fb0d9e 0xade0c9818f056d 0x194c15b88430e9d))))) (q (q (q (q (w 0xaf4168893d189a 0x1d1a329c07d1032 0x6840d180c71766 0x22ec3318625033e) (w 0x10f42248bbd0662 0x2ef2312c6530872 0x1a1c21c843d11b6 0x14b43eb83fd08c2)) (q (w 0x13431287490b8a 0x1f42df824d02c2 0x10f42198bbc82c3 0x19e432e45bf8872) (w 0x19dc330866d0cbe 0x117a312c81905a2 0x5a41f4856d135a 0x4245de86bd12ee))) (q (q (w 0x30a2312c0e10c4a 0x7b4059465397fe 0x189432982b91342 0x313c35282bd0796) (w 0x93409684bd1032 0x5040a5805d00d2 0x1f40268bfb00c2 0x1760268c3302c2)) (q (w 0x2ef433981091899 0x17421c843d0892 0x14bc30c405d809a 0x7b606481418d9e) (w 0x51c00b817b0cc5 0x34459e874e802f 0xada0a9c153019e 0x54c09f8475110e)))) (q (q (q (w 0xaf416881ed002e 0x30cc25e8819189e 0x31c331401780fa 0xfdc5d340c78192) (w 0x2ef406385bf01a2 0x17400b843d0892 0x5e026816117f6 0x5e00b804d1845)) (q (w 0x2bea026c2bd0569 0x8ec056825d17b2 0xc1c18482af0306 0x31f45a482f70616) (w 0x17600680110412 0x17341ca8c6b1865 0x40459b805d177a 0x25c0ba886101c2))) (q (q (w 0x2fa417b405d802e 0x42431e40ad8412 0x8ec0438c5d0572 0xc4c15e824504b2) (w 0xbe400689d50622 0x82417b827305e6 0x118c0328242818f 0x21dc4dd846902a7)) (q (w 0x169c5e980c70b66 0x2b42fb8207037a 0x2b610482f704e6 0xc5414588410811) (w 0x13c415e85250622 0x6cc24689a90572 0x12f43f988d9138e 0x18f))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,163425615864559321056148537350),(4,1026919682631073927),(7,1026919682631073931),(9,98967590600816),(11,8486326528304707739745),(14,1188999232510689289),(15,55497418957532510145617503549334413330),(19,846849518089030855946956030024),(20,12215115830),(22,569517707961641409315949715604),(31,70125667458940372104904840),(38,100617260548153),(40,4464548965583463874585),(41,1445681871819456526),(43,134706416484531),(45,64987511112390551941013518),(46,4665407342954746199618716716376161),(47,111611974123661),(62,1425454),(74,1753174),(82,62871780463815627174445190),(84,100065759207481),(86,463044889506033648662152618081),(87,8412683685340961161351),(95,68623707732133345900019043124610875426),(99,4193027434846080747202703198225867269707710529),(110,954861537494999186),(156,102816283967627),(160,102264380407942),(169,8117355615836622241931),(170,10200784913),(172,68916704736828746720600217),(184,927841585306673206),(194,102814740168816),(198,194621209395299),(199,873790146729820294),(200,873792345753075846),(201,873796743799586950),(202,124804368777350),(206,14905419600110310195234),(207,873791246241448070),(208,873793445264703622),(209,873797843311214726),(216,107214464712872),(219,10846928735012546469894),(220,10847144907794660253702),(221,932341891634380939),(232,8523413684433464967302),(233,1035927981531660455),(234,1035923583082487942),(235,1035927981128999046),(239,1026919683100868776),(240,127253167437028794598883412),(249,64987400553562886739443847),(255,6862837346205176291371),(256,2170465435547780508135207559380998),(258,842269899086766219),(259,8412557571358463312011),(261,95669055742090),(262,102266125508746),(263,102266259726474),(265,123615100291544634567647238),(267,3579082725447916797974),(303,11879694480),(304,62568368241635472765436038),(307,11289920815357093109778),(316,837769598330101906),(317,1089971177462849682),(318,532370438769445160685529145479),(323,133605830910133),(330,133605831139509),(333,1035945575462789254),(334,8966135536155247419546),(340,8523413693231168536719),(357,1441187618846318617),(381,115462278439071),(386,247606446115881701997610811420),(391,843872),(405,14794739153262386675778),(407,1035945575999725773),(408,14430003383),(418,7637789812264853913735),(419,18777373921608664497711995048570707974),(420,12027736546106405347334),(421,851283146058317978),(422,2398346971951317467174),(432,963883583378350214),(433,8486470663288824971398),(434,103366643605651),(442,13577348635934797389872),(444,133605092892873),(454,963149692244623915106269544454),(455,1585329197751664719),(459,113263389532298),(461,1040450275608019079),(467,1026942225639629000),(470,8412647653798116016270),(474,26599578134329822517215302),(478,102816485294234),(479,6899906537966827364490),(486,1089975025887764626),(495,8412670175645416308881),(497,111225640025577860217970735),(498,12550750365),(499,6715425585332478287929),(502,1522279351851835410),(511,1089988771796639890),(516,113652751966364216383176756),(520,8929188015255713890442),(525,133606300901530),(526,31133086873890275574669337),(528,1441214007528095791),(549,8412692696941886718105),(552,14564376728),(553,7626485626920758319577906935300162),(567,30226576963107594317611036),(571,226503757856816),(577,1040455770481934478),(578,100616656593031),(579,1022413884181561479),(580,1982691),(585,206716307021912),(594,36574175471422335386771481),(596,932345739992227975),(601,8560329705973861367943),(608,114363102445583),(609,13282160193960348811304),(610,297137347494716228791800496162),(612,15638249672),(613,15638249640),(614,15638003880),(615,842270998598623371),(619,1040455771757142191),(622,1040445877024596103),(624,269902968788123804504984715298),(626,15906472108),(628,127008761372879),(636,194621410746467),(637,58639839069354975732777094),(641,16443400371),(651,1675403390463148084),(655,134706416484532),(656,124523824041332732282282032),(664,224308023345210),(670,14351864145614343323654),(671,8486466158039661658246),(672,14499438098204019736582),(673,14315123789751604543522),(674,2312442300355490579888528234397714),(675,14942159955973048975366),(676,15089733908562725388294),(677,15089887040847405711394),(678,3449143),(679,2398346975798534291481),(680,3514655),(681,3547439),(682,3579064711052628901902),(684,3350793),(685,3481873),(686,7490215850328657715346),(688,3350805),(689,3449113),(690,3514649),(691,3547417),(692,1734183115005848895502),(693,3416349),(694,3383583),(697,12214599737),(698,3547423),(699,14499591230488700059682),(700,14794739135668052885538),(701,11142297321521979711530),(702,14499591248083033849922),(703,3187015),(704,932341340804694166),(705,10884029392041627942946),(708,3350823),(709,3793251322183958780422254418452494),(711,3481903),(713,34155991687194967395319822),(714,3186995),(715,963869287847886934),(716,282270278373146871828672757766),(717,3055923),(718,2892087),(719,1099011912090706067),(720,1099011909875818634),(722,3547447),(723,932341341543014539),(724,80273610948675),(730,4169432579004432842800),(731,1040449725516685447),(732,8929066404872709161106),(733,3318087),(734,14942313105852063088706),(735,7748470262960195641433),(736,711649014735487006),(737,15052993570294320398402),(738,1035908187906162790),(740,1089951383434608754),(742,7453178213453494149142),(743,3023183),(745,2951834876848101343246),(746,24181431311148993462222862),(749,3187027),(752,3383639),(753,3449175),(755,3514711),(757,1040449725516931207),(758,80273610948720),(762,4169432588352093806640),(763,1982693),(765,133605428256915),(767,3383655),(768,1089992070465749194),(769,3481959),(771,2271889873848535090615370251567138),(773,58639691477383589835980938),(774,13577312602188029632529),(775,133605495554226),(776,80273610948728),(778,1094477526070509591),(779,4169450606599229603919),(780,80273610948714),(781,842273747310370954),(783,1801504180029521972),(788,4464634536726975152184),(789,1884387),(790,36574286156398625823326246),(793,15906513073),(794,4316799350066922192914),(795,896322989682999434),(796,222109201236019),(797,3383631),(799,1950120765420929071),(800,1441187618846343197),(801,1094493471136932041),(805,846779546229653676),(807,767579348133044891700750114838),(817,684627416971264024),(818,4169432588351825117201),(823,56523849801464234482458638),(833,10201276503),(836,133605831155925),(840,842270998531358858),(843,8486340030308973068315),(849,116011027513491),(850,4169432588351825379376),(862,12483543070),(866,12618036865563303231567),(867,157240296464410),(869,819735405792378934),(871,837749804301860922),(873,80273610948672),(874,4169450593402942357552),(875,1094500067199631499),(876,4464634531228745654297),(878,927821796849270862),(879,117570471175457090184601610),(880,14315123807345938333762),(882,80273610948704),(884,936862535436583047),(885,12322780866295170981919),(886,2914918868503522131982),(888,116009685147786),(890,846779546229530781),(892,1292663392767180848),(894,95669055742095),(896,968361341394993287),(899,972895730904776839),(900,792729752825897095),(901,36574175471427284128694297),(904,1044962120431952041),(905,819708463931842614),(906,240186967199489090452912824335),(909,122406174417886809864421391),(915,7896026205551489368087),(928,963872582959571002),(935,1982650),(956,1089998668676251814),(959,175933739245628),(978,1292559484488859662),(981,963853891262038105),(1011,133605160050886),(1012,8929215041255417430220),(1013,95665095319569),(1015,12322934001327489499206),(1016,196819561537603),(1017,196819561537571),(1018,1026942225639678146),(1019,113813011112078),(1021,11142049619144025038865),(1022,2629919),(1023,176473696845846),(1024,100949475365906288218857546),(1025,7932973744041330139274),(1026,126451421356128),(1028,1585380328733417564),(1029,995407130697097386),(1030,1099011914909311159),(1031,3547457),(1032,238056146214968),(1033,2398328957551734079502),(1034,1288059732078305294),(1035,3449209),(1036,36574175471422335386845231),(1037,1445722008624889912),(1038,3579082729848245289008),(1039,3383599),(1040,3088671),(1041,972895730502123655),(1042,4464634536726706651192),(1043,13872496542763753201752),(1044,1094477526137757862),(1046,3088695),(1047,1288077325875011598),(1048,3579064711049407315982),(1049,36574175471422335722389542),(1051,4464634531777360625712),(1052,3579064711049407315990),(1053,1040456873416392902),(1054,133605428486346),(1055,68916778559838786648817806),(1056,112736502093620529255030818),(1058,73450766883216111613165715),(1059,188580270710872),(1060,1094478076094898346),(1061,1441214007528063023),(1062,1099011912292032595),(1063,101167352135703),(1064,1585329197751664657),(1065,8412683683694915035271),(1066,932356186829086859),(1067,120959836217483),(1068,120960172212363),(1069,1040440377856114857),(1070,1044962120431952007),(1071,8965991420966902775942),(1072,968374535870169230),(1073,11437526296992653131814),(1074,1771099123350428139534),(1075,1445681871819423758),(1076,1771099121151404851214),(1077,1044962122311065775),(1078,176473696813070),(1079,2398346971950243561486),(1080,963850593868234838),(1081,8486322025257252274310),(1082,837765749099577482),(1083,3514721),(1084,34155733486838174628380719),(1085,3481935),(1086,289712427268365146958739079202),(1087,8523269561548874842287),(1088,963869287847886937),(1089,13893214362),(1090,878304192523108507),(1091,1802435),(1092,3383607),(1093,4464634531777360658488),(1095,11843201539279130247199),(1096,2398324453952576495638),(1097,1544765462205054998),(1098,1292563883072208918),(1099,2810143),(1100,3247018808625449877526),(1101,3088727),(1102,2547999),(1103,1035929630799093894),(1104,1292563332980850710),(1105,16241639454),(1107,1040432131183337622),(1108,125359158264002),(1109,117659958714422),(1111,932341891634380959),(1112,133606032556210),(1113,16309330098),(1114,103366643826827),(1115,102815008735374),(1116,2914801762269296582678),(1117,118761685704851),(1118,716152614697943104),(1119,7932924192900087103622),(1120,788217356300238987),(1121,842269348257251467),(1122,14430003350),(1123,4169401058206027431950),(1124,2744607),(1125,2941271),(1126,120960373612683),(1127,1044962120432017583),(1128,1040432130981970062),(1129,8486340029205837258813),(1130,133605830877365),(1131,1040432681274704047),(1132,13208413754460270542886),(1133,1094493471136735379),(1134,1094492917622554763),(1135,103916131229862),(1136,133605830877331),(1137,842274297670213779),(1138,3481969),(1139,1044962122311000233),(1140,1040445877024571527),(1141,1441218405574606903),(1142,8412683687543608770754),(1143,113808983597127),(1144,102816753819802),(1145,1288072927291629590),(1146,2028404384168011861222355525255174),(1147,13872496542762679066649),(1148,226512079429680),(1149,7114006583),(1150,2398346971951317467150),(1151,936862532081139847),(1152,4464580488031405129753),(1153,936862535235526815),(1154,11806758478171301486648),(1155,15200959387733858983992),(1156,83567246254135),(1157,1094478076094660755),(1158,120960373448863),(1159,846779546028163211),(1160,13872496542762075086873),(1161,108202661326189092844003375),(1162,11843354666614263267366),(1163,36572404372303933834919974),(1164,11806461178466844139537),(1165,111225640025575111036100625),(1166,13872496541113814548536),(1167,133604220297363),(1168,711635265403674654),(1169,13086695479),(1170,1026936177319018690),(1171,1103514964042612886),(1172,34154552728568326877552662),(1173,2398346976349900914710),(1174,120960373448851),(1175,7637771781922016583734),(1176,103915594293390),(1177,96218677321870),(1178,1103514963975757970),(1179,941366135064068248),(1180,788222854663643278),(1181,102816283967647),(1182,1597594),(1183,1693488158186602552),(1184,73450582312183234219262006),(1185,8560329705972183711912),(1186,95667175825457),(1187,9664077871),(1188,10201014327),(1189,133605092835482),(1190,3449191),(1191,1040449725315760270),(1192,118211594215559),(1193,8412710711340798935190),(1194,936862535503896711),(1195,14094540954),(1196,99517681959056),(1197,968389382498336903),(1198,12416557208),(1199,13872496542762007986201),(1202,1094477526070509718),(1203,1094477526070542490),(1204,133605160050838),(1205,127000640020519),(1206,133605831123098),(1207,118211594494102),(1208,2398328961401300058134),(1209,6715263390866586460175),(1210,4169319985712931749905),(1211,3247018815222519644182),(1212,1040428282691272873),(1213,1288077324264357913),(1214,1094498968359362743),(1215,127007620407462),(1216,120960373604556),(1217,2066283061724846407694),(1218,103366643826847),(1219,3579064714901121007638),(1220,3579064714900986707990),(1221,3579064710499651502097),(1222,36574175471427284195803161),(1223,1040449725517127830),(1224,114363102093451),(1225,127004733939783),(1226,1589814654229102662),(1227,3579064711052628934726),(1228,3209985700644520189978),(1229,2066283061724846440470),(1230,411078048925814595148352666896638757109794),(1231,3247018808627060531226),(1233,6825840306605026451516),(1234,824251651682672790),(1236,8929061901822569136274),(1237,827009236169709322316370542671),(1239,4169401058206027432006),(1241,118761685926023),(1242,114363102478471),(1243,851282596369686674),(1244,100949106358957323512569887),(1245,1585329197751697487),(1246,111225344855148633803726895),(1248,1288077325875011610),(1249,819740898450939932),(1250,289712427268365160154757873716),(1251,13208413754460270772294),(1253,70126220951341723301773506),(1254,1040455772629491847),(1255,936862535235461255),(1256,5718927562596719779862),(1257,118761684787223),(1259,103366643761299),(1260,4464634540575601393744),(1261,10552528517534444871711),(1262,3579082725451138416654),(1263,3579082724901046706193),(1265,193528878342224),(1266,11437373169657520209951),(1267,36574175471427284195876889),(1268,1040450275608510671),(1269,4464580488581832212536),(1270,133605428011155),(1271,792729753027199111),(1272,1094477525197996179),(1273,13577312603837364265008),(1274,1099011913835569335),(1275,69823878752919380542677186),(1276,8523422699330979029146),(1277,1585333595798167632),(1278,9003002012051086729370),(1279,12618009843415447429145),(1280,7158129430352400441490),(1281,120959836577951),(1282,968374537145409671),(1283,3579082729848245289016),(1284,1026936177184751770),(1285,107214665932886),(1286,8929070911221921120426),(1287,13556752411),(1288,14764564507),(1289,1288114711418036255),(1290,118211594018951),(1291,133605831123154),(1292,176478126538832),(1293,827042477460455760500823244872),(1294,10588822942266880737311),(1295,127558852821031),(1296,968389381022015641),(1297,2744641),(1298,1103514961828012178),(1299,175933739245624),(1300,7969961822627082592394),(1301,133605831139541),(1302,133605830860978),(1303,103375628089503363965288518),(1304,130305953980587),(1305,14352192925980401221638),(1306,8966113030801762697370),(1307,121508585685146),(1308,12618099930801560543254),(1309,120960171892875),(1310,127008761258150),(1311,238054401105946),(1312,842273746773524627),(1313,1441247547934384184),(1315,6493907013966452818001),(1316,103366643826845),(1317,1288059732078313497),(1318,1094478076094898330),(1319,103366643761311),(1320,6715326495144419672203),(1321,1044962122311327951),(1322,1089992070465708237),(1323,968376735967305887),(1324,936862535503929483),(1325,1062970472500002995),(1326,15975389310327646928934),(1327,123616834470152191827386402),(1328,238054669541390),(1329,2398346975799809351702),(1330,819750800968704143),(1331,134156727894231),(1332,1044962121035997319),(1333,1040450275608486035),(1334,1040449725315375251),(1336,7711175920355039723542),(1337,7932816107058786025568),(1338,873796744135131270),(1339,8966135548799832473746),(1340,837765749099683982),(1341,1982584),(1342,133605831139506),(1343,16616688737389691836617105506075492358),(1344,8966135551548611543186),(1345,8929066404873044705419),(1346,1040432681274695830),(1347,7158124910807975280774),(1348,119309428031632),(1349,968391031765778567),(1350,1040450824424702118),(1351,968361341193633816),(1352,1040455773166624934),(1353,69823878766432928203858114),(1354,69823804979453883109982342),(1355,34155733468823774910734358),(1356,837748699420827695),(1357,13023838208638473871374),(1358,1044962121573064870),(1359,128107534688406),(1360,1445686270402904102),(1361,127008760782983),(1363,116009148244110),(1364,13557293213),(1365,176473696845838),(1366,73147908202978552159813771),(1368,963870386017198219),(1369,13873054991866326212696),(1370,69822624248208381566926986),(1371,8539496118570289373311757392994342),(1372,1035927976296177703),(1373,188030850195478),(1374,8966144552701491953818),(1376,87421510402063),(1377,1040445877024710791),(1378,279805884750227058823260405774),(1379,96768164479022),(1380,12617969311018801094687),(1381,34155954726156673856249878),(1382,7600896314770914394139),(1383,3209985700644520189966),(1384,12322934001327489499150),(1385,927828388952268815),(1386,1089970077414260850),(1387,101167351849095),(1388,8375632554165831827623),(1389,7158183480145401471146),(1390,7158183480145401471149),(1391,98967590600768),(1392,6899893027719043416128),(1393,824256600088977543),(1394,788217355763310656),(1395,842260551761551502),(1397,102816283992218),(1398,111063292403859),(1399,8523328107792261324935),(1400,3288653839),(1401,1035945567341568064),(1402,828762947891437703),(1403,1040445325188653191),(1404,8929066404873380405418),(1406,842269349196808334),(1407,833262149740863630),(1408,113259362132049),(1409,36574175471427282584936465),(1410,1040450275608486038),(1411,73450730012249808406995078),(1412,15906472107),(1413,115462546604170),(1414,788217356300238983),(1415,968370137823658119),(1416,846779544618786955),(1417,73146911988722732079726738),(1418,7600878270131204579382),(1419,73450176515335513948962955),(1420,7158129427602614665262),(1421,1441187618644893713),(1422,792729753027223687),(1423,788223404620783751),(1424,96768768532615),(1425,120960373448861),(1426,255041945181199821217651351566),(1427,15638044840),(1428,837753099548024890),(1429,963870386016690230),(1430,15638077608),(1431,1094475325906346131),(1432,73448995838140904985714752),(1433,5829855740962542395422),(1434,873790147602374790),(1435,14362542169),(1436,7896134288640320413774),(1438,133606099534002),(1439,96768768655499),(1440,53332287348800),(1441,128104850071694),(1442,7932942225441410891910),(1443,238046347968526),(1444,58639839069350577686372486),(1445,10335526995),(1446,918845935957803149),(1447,7600878300365559554063),(1448,127008760987814),(1449,927820695659610193),(1450,1441187618577784849),(1451,936862533691826311),(1452,1089997561312190569),(1453,126451421364329),(1454,4624869764775942602002249773301894),(1455,98967590600824),(1456,124808127209626),(1457,8412692695292820635790),(1458,968375087236792473),(1459,124806650757288),(1460,134155184078957),(1461,1026919682631073959),(1462,8412526040113757872262),(1463,1693479911513997368),(1464,133605160050823),(1465,123615100178952994481725446),(1466,120959836577949),(1467,842270998262898835),(1468,1094477526137757831),(1469,12987219458760962072606),(1470,1044959922549473415),(1471,36574286196927723263688721),(1473,824254950485901447),(1474,10847144907794660253719),(1475,1040432681274515591),(1476,1040432681274720431),(1477,69823878640316744065187990),(1478,8486430102296889712670),(1479,8523364137141049614495),(1480,102816485359770),(1481,133605092581515),(1482,98967590600810),(1483,846779546028318867),(1484,1026919682631098536),(1485,927840490828922958),(1486,8486430115490425069607),(1487,13825949774),(1489,102266662387880),(1490,1585400116922777688),(1493,963870386016215063),(1494,14362214489),(1495,1035926881885814886),(1496,1035927977906790439),(1497,1094500068206264470),(1498,133606300901577),(1499,11437373169657520111647),(1500,842268248410013742),(1501,786491),(1502,14362820694),(1503,932341341542989959),(1504,3210026235790281293849),(1505,842269349196734606),(1506,711652309847171095),(1507,824254950418817166),(1508,8194885798074592952549515871928349),(1509,289712426013869455805281026054),(1510,15369650290),(1511,8154005879912718336056),(1512,3247018815224130297870),(1513,16242032718),(1514,16241262699),(1518,1982528),(1519,819734301381173264),(1520,13023946287331674546193),(1521,133050705985670),(1522,102816619585648),(1523,7158165463545855164550),(1525,927820692370874383),(1527,16242229350),(1528,1089997559499972679),(1529,123314123386407213708361757),(1530,86744892178375570572714032),(1531,16242098262),(1532,12483739702),(1533,1523776),(1534,1523808),(1535,9664159760),(1536,10469466140),(1537,1523832),(1538,100616455241785),(1539,792372905794208187097280798734),(1540,15571148995),(1541,960671696029296936800586317853),(1542,235860076011608),(1543,282270278483854357868694290438),(1544,106691651544554202632413198),(1545,1022417731935420554),(1546,113643491624268673533354039),(1547,927841584031473721),(1548,1396214294466838550),(1549,1026919682966642856),(1550,102262097961003),(1551,7600896314764337471503),(1552,1035889492785487943),(1553,1523824),(1554,927825092632322126),(1555,837753100084912186),(1557,1585380328196546648),(1559,1288055334031769617),(1560,8965959893569615552647),(1561,15436562534),(1562,69521167673662056447795350),(1563,8523418197380820164758),(1564,927843785403801681),(1565,8966158069548157657238),(1566,8412683685340961185927),(1567,119310770569368),(1568,1022435325195247754),(1569,34155733468823776722804767),(1570,1049452525919731854),(1571,968390482211307670),(1572,1035937327380496551),(1573,69823878775441777262977166),(1574,12483493912),(1575,4169432588351825109009),(1576,16241590296),(1577,7637866378407462453382),(1578,891791900586811473),(1579,927820696128970767),(1580,932332544376094859),(1581,12322861933837510909966),(1583,66498557859614067449282694),(1584,97318457401482),(1586,134156727894211),(1587,117660227666009),(1588,8486466127797655748697),(1589,62266542407912211098558486),(1590,117660227149882),(1591,40379641270664472124119984465029185670),(1592,529895163227539658547697746071),(1593,8412557569709665771688),(1596,64986515001748312434982998),(1597,134703731941530),(1598,8966153550553756680331),(1600,6899884020519587233856),(1601,102816284008587),(1604,102816619544723)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577763,get4 s2577763 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577763 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5862e6839518d5 0x94c25184f906e9 0x150c2c285fd036e 0x15042a482cf059a) (w 0x124c41385290a7a 0x239440b87f10fe6 0x17bc2f985f10bfe 0xe545cf41ed897a)) (q (w 0x11e41e7846908c6 0x3b40f642b788fa 0xadc027816101e6 0x12361fb874e82c3) (w 0x424063833f086e 0xb440b08bbd189a 0x8ac14f84bd0a52 0x17fc2fc880f001a))) (q (q (w 0xadc2f888170bde 0x31e5fd86bd1866 0x3134084848d0b7d 0x31c21e8449177a) (w 0x17600b805d015a 0x2fea056c3f10a15 0x30e423e40c782a2 0x7b412d8c2a82c3)) (q (w 0x235407980ed1746 0x18ac35e874f18d6 0x14fc0de822b053e 0x7b65de8a010486) (w 0xf2c46c85ff0a41 0x1a41e48991067e 0xabc1b142b780c2 0x18ac3a783f714fa)))) (q (q (q (w 0x90c12281b3056e 0x18400680111402 0x5c0a880c700ce 0x10f40f642b780ba) (w 0x31c0a582b7177a 0x1a4027800d0022 0x1740a8806700c2 0x1740a88c33002e)) (q (w 0x31e0878a4080bb 0xbda0f6cc790cc5 0x24f40c982b78322 0x68c09082d886c7) (w 0xcc40f68be7033e 0xd8c0a041ed883e 0x29040de8b988663 0x25f440680cd0936))) (q (q (w 0x11a40288c5086c7 0xfc607d80cd125a 0xfc415882bd13d5 0x6f45ee843d04e2) (w 0xd8c5fb85f71732 0x2e4431582f90612 0x5413884fb05ee 0x18ac470874e8563)) (q (w 0xac625e82b107e3 0x6f45cc83630bed 0xbdc5c8862b0612 0x5413884fb1482) (w 0x1f5a1f8c3f1021e 0x1f4c184852b06c6 0x13ec17b8b910c56 0x1182246c01504e2))))) (q (q (q (q (w 0x123461944a38a66 0x5c19883f10562 0x18544bb42b180ba 0x25f419283e9031e) (w 0x5342e08be3032a 0x5040968871087a 0x11fc31641ed83da 0x143428781b3057a)) (q (w 0x1d3c28582bb056a 0x143c4d14331897a 0x1f5c469850b056a 0x1d843a4852d027e) (w 0x3440a785bf0662 0xac40f680cf0192 0x11d4230405d80ba 0x8245f282f6827f))) (q (q (w 0xd8c5ea41ed9846 0xc2417b862b0fb6 0x5427d8271060e 0x5c0f68c230bda) (w 0x614611401780ba 0x58a00bc05d002e 0x25c430405d8526 0x300c63e8a7a83db)) (q (w 0xcc610582f68563 0x14ac3f2830706c5 0x874198862b0fbe 0x1e3c27d827105ee) (w 0x300c00b82b10c22 0x54430842b1802e 0xac400b814f0663 0x296200bc0171806)))) (q (q (q (w 0xb3c58d42b180d6 0x1ac0068aac86c7 0xfc649e8a4f09f6 0x1a42246c90f09f5) (w 0x16041cb44f98326 0xdfc095452d9182 0x2bcc3ab437f86f6 0x16fe1228a008a83)) (q (w 0x185603480610a7d 0x189606780d10a19 0xfc4527806310c1 0x18b6374833c87e3) (w 0x31ca31ec1c90689 0x194e120824303e2 0x2744d4814d10c1 0x197608b80070392))) (q (q (w 0x982331c14b18b1 0x146405642618146 0x340a88aac815b 0x19ce1c9845e8cdb) (w 0x19e61928321085d 0x1a1e19c83a90c01 0x2f9c15d810105b1 0x68c0cf818f0326)) (q (w 0xe4c0a884628dff 0xe544c884628e1f 0x212c12688668e2f 0x28a40ca8a908e8f) (w 0x24b23d3c35914d6 0x19cc4c047c187f2 0x1fb612684ea8ce7 0x16d2336c3950cd9)))))) (q (q (q (q (q (w 0x2f1439347f184b2 0x1fce52b82f68e4f 0x2d423fccab102e9 0x2a4a403c18f033e) (w 0x1952415c7e70cf2 0x9142da460d8c1a 0x210e1048872906b 0xc9c192801514ed)) (q (w 0x219e4a4871e90c3 0x2236019802f0869 0x11ea452c11314e9 0x22b61e880791536) (w 0x5a2429c35510a5 0xf3c35f48c1912a 0xb342a148d58d62 0x208e08b882291b3))) (q (q (w 0x77a487c0a90629 0xbcc178826f0406 0x258e0e6870892c3 0x21724d0c85f0d21) (w 0x73425c49a386be 0x39447949a786be 0x26b610481909353 0xc4412282f915b5)) (q (w 0x26fe1628ab69363 0x1cca2c5c0830b15 0x22424e4c7d5036a 0x2254479489181ca) (w 0x1dc12c8812912b 0x27862b185ae93ab 0x251c1e980790b25 0xc522c9c7650c92)))) (q (q (q (w 0x263433e49b19362 0x28a61e787d38fa6 0x290652680671091 0x2e0a3fec7fd0841) (w 0xc9c6324a45805e 0x2eac39386a694b3 0x29ae44b84288e4f 0x1ea435d8acf0e5d)) (q (w 0x2216442893c94df 0x5b253bc03103ad 0x1dc0b64a7b8aa2 0x13b410c84c49527) (w 0x9644374a9b89de 0x21fc03e4aa580ee 0x108418882bd048a 0xaf42da487f8626))) (q (q (w 0x2abe04483c6955b 0xee2383c1170e0d 0x1e940b64ab78106 0x14006811a8f4b) (w 0x2afe0ee822e8237 0x278642589e10245 0x16401281dd14fd 0x5ac11982310176)) (q (w 0xa142ba855302da 0x9402c854883bb 0x5ac11982310176 0x20c2b6881f11e6) (w 0x2ee0f384c480b3 0xc4a0f3cabf1339 0x776407831503ba 0x38c09180b702d1))))) (q (q (q (q (w 0x203c2a98c06816f 0x22c04285c881c7 0x267625d8c14898b 0x29fe07f80f90b91) (w 0x2afe2078b230e9d 0x1e7c22984dd16b1 0xf2c1e783d907aa 0x17bc428847d0cb2)) (q (w 0x1e242b7856d102e 0x5e403744538fca 0x15c29d406f82c6 0x58e1e78a1880af) (w 0x50c1ff80d305e1 0x1d3c50cc30b1646 0xc2c3a74ae9957e 0xbc4584805695e7))) (q (q (w 0x2afc3a7814307ca 0xb145bf4afb95e6 0x2d940be87350cb2 0x15c287851f0532) (w 0xccc1d484550a76 0x1f943f08af315f6 0x2afc21c87bd0ece 0x200c21b4abf95d2)) (q (w 0x1d3c55f8b7495d3 0x2bce0bd8680957f 0xb445794afb8892 0x26440a385c89637) (w 0x21dc23e83cb11d2 0x129442587d70b66 0x5d40bd868105a2 0xf544e240938126)))) (q (q (q (w 0x11e425f840b051a 0x21dc294852708fa 0x27842d785b3102e 0x2bcc146c2d11096) (w 0x1e243e5809301c2 0x2c6c42540938e32 0xf3c23e85f9101e 0x1c643f280930f3e)) (q (w 0x1ef2049c7e515f6 0x16447c4719879e 0x136c1ce85c30a76 0xedc27784ed06d6) (w 0x10042098719156e 0x20c0ee861d0bae 0x1f2c3c486f7049a 0x136e26887dc873b))) (q (q (w 0x5ac26c82e50a61 0x154c2ba80590462 0x136c276861d0c26 0x1661db86f70f12) (w 0x2da226cc3cf0aa9 0x239418989bd05f2 0x11f42fc85f3101e 0x99a26dc3cf049a)) (q (w 0xa32298c5170b36 0x12943eb898f01c2 0x1e243e587e508a2 0x114609087bd0872) (w 0x2f245ac81e10b5d 0x1c6c32c8aef0c42 0x3d407680750e6a 0x114c0b4816b0f5e))))))) (q (q (q (q (q (q (w 0x1a042e486c10896 0x24b4486869d025a 0x2afc50487e508a2 0x1e2c3e688cd0e9e) (w 0xcd437b87890f96 0x1e7c20784010672 0x10e420c841709b6 0x1fea0f0c7e10f7a)) (q (w 0x17842124401849e 0x2dda207c62707d2 0xbb4208441984e2 0x334585445184e2) (w 0x9c40c74453829e 0x155615c82b50392 0x3a2cdc5e1084d 0x184e1048afd1266))) (q (q (w 0x21322e7c5cf076d 0x1ebe212879f8a1e 0x1b4a3e6c5811615 0xffa3ebc113021a) (w 0x245ae47fb954e 0x3a438f484d801e 0x2a443348f98cd6 0xfa409689768153)) (q (w 0x24b6435807c90cf 0x2786006806b1625 0x28241c5812d0ba5 0x30244e54aa788be) (w 0xe2c09686ec9397 0x2afe443845f1412 0x5a2530ca6108c5 0x1d5a36fc07b0dbe)))) (q (q (q (w 0x39c2124af3982e 0x172c0134afb8886 0xc54273847c9627 0x205c2d585ef0a52) (w 0x1fe258dc56f0ada 0x21b237ec20b0dfa 0x80c5e189b100e6 0x13b426984008ff3)) (q (w 0x93c2b888e50b1e 0x212c04180528803 0x2bc41524053849a 0x8fc53b823c90db) (w 0xf1c1c889f694ef 0x1e8a4fbc3df078a 0x1512578c4691376 0x18c440783110502))) (q (q (w 0x95c12986350a4a 0x2d760e68bbe9677 0x5b2303c1e50c0d 0x10401d486d90da) (w 0x258422c850a96cb 0x6025bbc1a704de 0x3c45b94b7f88ea 0x2fca5c0c16b02da)) (q (w 0x1cc0b545598ab2 0x2e860b686a69707 0x8cc11a81ff1531 0x1cdc48e872e83ff) (w 0x101427a8a2e923b 0x9ea2efc5df0846 0x1cc254cc3f907ee 0x7a5d3c7350a56))))) (q (q (q (q (w 0x2fc211832907d6 0x17bc297863b0bc2 0x23d200fc34308fa 0x78c00d82150512) (w 0x49418a80b70246 0x95446c40bf82da 0x78e189831104a2 0xf141e3837b074d)) (q (w 0x117c2ae846084a3 0xae40e480168513 0x2fc1884329950a 0x2bfc03082f6817f) (w 0x1ffc18843a78412 0x1bc4315897c878b 0xfae10488290396 0x15763a882c50e71))) (q (q (w 0x1d9c3f282c51095 0x93411747ff8e6a 0xcfc535816891b3 0x117c1e4812d07d2) (w 0xb8447e4ba988c6 0x2aac1894bab90ca 0x2eac16f82e51557 0x13b25e2c24d0106)) (q (w 0x1a8c58545cf8b9e 0x2dd25eac00d029e 0x90c03e4bd788ea 0x5dc20a80dc97b3) (w 0x2c8c1d480d300de 0xbcc110847516ea 0x1d3c185813b05e2 0x15c209853a80df)))) (q (q (q (w 0x1bc18584751646 0x1d3c185813b05e2 0x26ec0ee85f880df 0x16206ec083049a) (w 0x1bdc04181dd0bae 0x245a02cc7cb0f12 0x2d64277413b858a 0x4b40fd88648827)) (q (w 0x5aa20ac66f05de 0x105409682f90ffa 0x7220ac24d0cde 0x11ec23e836d0ab2) (w 0x21dc11983b90162 0x16cc40f863b0ab6 0x761e885ab0b62 0x1b62058c30b0de9))) (q (q (w 0xa921b6c4f709fa 0x13dc29344fd8586 0x13ba2acc9e5087a 0x20c1e781dd0c3a) (w 0xb9c29d455b849a 0x1bd61c58a0e8cdf 0x15b456889bb02d6 0x38c29085d70bf2)) (q (w 0x1ff61268083079e 0x12f4184883515b9 0xb545f780170012 0x1f419484d7057a) (w 0x2f745e983cf0ffa 0x25408488c50912 0xb4c13482b4906b 0x219441a88a290cb)))))) (q (q (q (q (q (w 0x20d604a81090bee 0x2ae56b83290155 0x68a41ac8350e9d 0x2314219888d07f2) (w 0xe2c53085f890cb 0x112c463847d08e6 0x2c4248bc3cf0872 0x2196183886500c2)) (q (w 0x1f40968a83056d 0x2a642ba841502d6 0xcfc1dc88650bae 0xfe448b8435111a) (w 0x2f4c45183cf00b6 0x2314039874f17ba 0x904541863680b7 0xade122824d00fa))) (q (q (w 0x2a1c23988531151 0x1f41c58a8308c6 0x148431d8ab70fde 0xade19f83cf056e) (w 0x271c39a84810e61 0x14842da85ff058a 0x9345634481897a 0x2fbc2408637848a)) (q (w 0x2f8c19f839b0072 0x10d41fc82b702a2 0xf3c3a788c50866 0x14a41628ba6856f) (w 0x2a1c4d38bef097a 0x17c43e0807d102e 0x11f4239870f0106 0xadc21c844b122e)))) (q (q (q (w 0x2f745e988a3079e 0x16c46284890e9e 0x16943138558856f 0x11821cdc5e90bc2) (w 0x2b241f484f5179e 0x2c6c4e0812d0736 0x29ac417439b887a 0xeac5a6443581ea)) (q (w 0x2cc10f820a8903 0x23cc46486ea843f 0x2c045a987ba8ab3 0x140a88c5e90cb) (w 0x212c0b486be9193 0x1b1a48bc80f0aea 0xdc405d46c78ada 0x283e07681688177))) (q (q (w 0x29860f588f11731 0x1852543c0e9084d 0x234430a4ab7800a 0xe941e3406780ce) (w 0x31244e746158792 0x43c21b41d583aa 0x1eda4e7c35907f6 0x264417b4ac7861e)) (q (w 0x298415d42b18562 0x87413985a10b3e 0x17ea2cfca4d12ce 0x3442cf45a18a72) (w 0xdc4b240d193ea 0x25fc266459f8072 0x293256ec85b096e 0x25f4284845d0a6a))))) (q (q (q (q (w 0x2b74580c2730c56 0xd401783c70792 0xf2256ec59f04e6 0xaec01881cf1602) (w 0x2b762cf827315ba 0x192a580c0311861 0x146c29a895d0ca6 0x27d2588c2730a12)) (q (w 0x110c14c88f110ce 0x18ac42d87a105b2 0x3843cb82731622 0x1ac4338879112ca) (w 0x259408281170222 0x219e5808b790b3e 0x14940fd8a5d0c61 0x14d43d08849097a))) (q (q (w 0x1e6431585090a1e 0x6cc0e481cf00fa 0x2b743ce875710ce 0x219e1398b79057a) (w 0x297643380170f25 0x290414b830916d9 0x1e5c4fa86a30dba 0xab413988a703d6)) (q (w 0x2d3629a8a4095bb 0x1b7413988a717a9 0x297456e8b4d10ce 0x1f252ec867055a) (w 0x16ac21083130b7e 0x52435881690ada 0x106417b86dd025a 0x3843ab876d04e6)))) (q (q (q (w 0x1f4126834c8b7f 0xbe42df81fb07d6 0x6cc3ab879d10ce 0xd361398a5d056a) (w 0xfae45a83650db9 0x9cc52e82b5069a 0x110c445434d90ce 0x344087850f0f22)) (q (w 0xbe43ab87970dba 0x1b763d0827307d6 0x109a08dcb930235 0x46c08a87910886) (w 0x16ac42d85e1067e 0x1f458884210c56 0x1e8436e83a700c6 0x8745cd82d50ce2))) (q (q (w 0xfac17c82970b7e 0x259441480e1057a 0x1e5c3ce8757069a 0xa6a1a6c86704e6) (w 0x4245b384cd0962 0x6a41d6429b85aa 0xf243fb829b05b2 0xbac10e806300d6)) (q (w 0x290446f88290022 0x25f209cc2730272 0xf2429f862b085a 0xa7424d8b6c8537) (w 0xa6c0e284ad0a12 0x874031806b0792 0x9cc09c815112ce 0x2d9c45841399482)))))))) (q (q (q (q (q (q (q (w 0x259c10e8a610537 0xe9e14b81eb04e6 0xfae13985350a11 0x12b45b384cf113d) (w 0x1a403083c907d6 0xad40f58297074e 0x9cc52081390576 0x6540a783a68273)) (q (w 0x9cc15d82b50272 0x10b40a78a4c885b 0x63a216c139032a 0xfac1928a4d0c4a) (w 0x9cc15d842d12fa 0xc944be442d8272 0xd94266c191032a 0x257c33544cf9092))) (q (q (w 0x205c2d583110ed2 0x34229fc56f0ada 0xfac24a81950b42 0xd3409c842d099e) (w 0xe9c52640d190ce 0x4e613982b50576 0x1aaa1a6c79f15f5 0xe9e2ba891702d2)) (q (w 0x1fca1f5c81b1095 0x6ac57c442d829a 0x2e9421e87bc8b43 0x5442e445bf88d2) (w 0x1a0442980948dbb 0x1e4619980e501ea 0xa7c3cfc7ff0fc1 0x1e440b6856d0b56)))) (q (q (q (w 0x10f441347918bee 0xd441ef83c68fe7 0x20c03a8bd30cb2 0x1e2c2fb879100e6) (w 0xf1c5e94791866a 0xc3c4c683cb079e 0x1f8403987e51292 0x112458d481b98a2)) (q (w 0x2f743f28949061e 0x206c0b68c510fc2 0x17dc4298c5101ca 0x139240dc3550666) (w 0x2522d0cb090b42 0x269c5f7481b9036 0x1f424480951036 0x73451e481b8f22))) (q (q (w 0x16944368314904f 0x305458d8631101e 0x2d64187843d058a 0x3d43f08bdd0fca) (w 0x1224413885b97de 0x1e4640d879100fa 0xecc1e789d10821 0x271a40dc007000a)) (q (w 0xd5c4cb8bef09aa 0x1cc023803b067e 0x1f40b586810392 0x37409680e101ce) (w 0x2f4c20883cf1036 0x1f843e587890dee 0x11a45ee8007000a 0x17e42ba87bd087a))))) (q (q (q (q (w 0x2fdc2df85ef0bfe 0x1f743c887350fca 0x9141e5841286af 0x28412083c70972) (w 0x4bc50744138392 0x9345e481dd0e36 0xd5c1a8841300fa 0x17cc407857511ca)) (q (w 0x11d42df869d0bf2 0x1f2c3c486f70912 0x1f945fb87e10fba 0xd5e3c8873517ba) (w 0x23645f784d307c5 0x1f843ee81b3039e 0x1a0226ac58f11ca 0x1f9415e82d115ea))) (q (q (w 0x1cc023803a8b1f 0x5a40b5868101c2 0x212c2d5856d12f6 0x1c6a40dc7e10b1e) (w 0x2f240b4816b01da 0x206c26a85b10ae2 0x1f843e587890dee 0x204430e44d58fca)) (q (w 0x284209858f0482 0x4b426a807d0392 0x286423083510d3a 0xffc5ee83570fd2) (w 0x1c3f0848917ee 0x1e4439a83350666 0x2c0c32c43578e9e 0x269c01d8bef011a)))) (q (q (q (w 0x45c3f084890392 0x2fbc0e784b48827 0xb44209807d094a 0xe1c3f287bd17ba) (w 0x208c54f8c510872 0xd5c1aa811710a6 0x17dc24487910e6a 0x60a1aac3330fc2)) (q (w 0xe5c2088aa902b2 0x5d404f84c50066 0x1c002878b0222 0x6ac13d4357829a) (w 0x1c00286910416 0x2d5c09f8936870f 0x5d43fd841114fe 0x16e41c3809d14ae))) (q (q (w 0xd54360814d06ae 0x1d3c2fb8333066a 0x30521aac007000a 0x1ef45ac85af102e) (w 0x14ec17c89cd0622 0x12245048411126a 0x2fdc00380050fc2 0xd544548bdd058a)) (q (w 0xd5e3f2878b0bee 0x91412c87090cb1 0x15b40d985ab062a 0x228c07a89c11182) (w 0xb141ab812d029a 0x1f842d087e517ba 0xd5e3a78bf70e6a 0xc5442d824512c5)))))) (q (q (q (q (q (w 0x104e5ee87e5058a 0xc241758b1f15a9 0x15b42d58412898b 0x228c4ba89c10cb2) (w 0x1044486838b025a 0x29541ff860117a6 0x1f843a783570672 0xd544548007000a)) (q (w 0x2fdc39a878b0bee 0xe1e1c385b886af 0xe1a1ffc007029a 0x16ac3ff4387800e) (w 0xe1c09689c10ada 0xd5c03e83ff1146 0x1cd43f0874f17ee 0x16ac363843086af))) (q (q (w 0x2f743ff835b03c2 0x1f8419e83ef1302 0x1e2c2fb83551152 0xffc451807d06ae) (w 0xe441e141e18e9e 0x2f4c32c83df06b6 0x17dc039808300ea 0x15a1c3c3390f16)) (q (w 0x1d3c5ee8415079a 0x15b42d5879e80af 0xd5c0f0838702d6 0x1d3c1ff88a300fa) (w 0xea402b41e1825a 0x118c1f7833d070e 0xffc45181e11412 0x1c3f0874f00fa)))) (q (q (q (w 0x1e2c2fb83551152 0x14d4178405786ae 0x16a0f0c007144a 0x91434082411642) (w 0xb141e785b5131a 0x1ef40df8bef16b2 0xc1c56a89a70fca 0x2f4c5ee81e10a76)) (q (w 0x220c1d4820314ae 0x1f8424484630b72 0x17dc1aa88a9000e 0x15c1ab87350f16) (w 0x147c29d405b8e9e 0x41c15b41e1898a 0x2fbc1e7898d0d02 0x1f842fb89a30f7a))) (q (q (w 0x2f7439a82c517a6 0xe1c4d384c8870f 0xd5c1aa84890fca 0x16c3a7814d00ae) (w 0x2841ad861480b7 0x15c1ab805b070f 0x2c8461e865880b7 0xf2c2da824504b2)) (q (w 0x13a416283c716b2 0x26045ee80a106b6 0x16c19e83ef0fca 0x122439a835700ae) (w 0x17dc1aa88a90fc2 0x45c54540578f16 0xc1c28e853a80b7 0x199432c8bc71836))))) (q (q (q (q (w 0x135c3de8b59087a 0x13943f2805b17ee 0x22a43f08489067a 0x2efc101878b0bee) (w 0x2840e48241048a 0xe1c52a43578e9e 0x17dc1aa88a906ae 0x22321abc0570f16)) (q (w 0xc3c329883508aa 0x2814134841f0392 0x155432e83390fca 0x2fbc002878b022e) (w 0xd543f08489134e 0xd5c3a780570bee 0x14ec14c82b2879b 0x19640f0830704d2))) (q (q (w 0x5341c588a312ea 0x10443438601025a 0x143f08339079a 0x17dc1aa88a9000e) (w 0x15c0e4874f0f16 0x265a0f0c35717a6 0x10f41a1861709a2 0x135c3de8bef16b2)) (q (w 0x1f941f78bf70e32 0x1f74244833d1302 0x17dc1aa88a90fc2 0xd5c5e980570f16) (w 0x20c20a41e183c2 0x2d641e586a48673 0x1c1c27489b50872 0xd5e3f08a550722)))) (q (q (q (w 0x10444468a8915ad 0x4440ba806f0126 0xf3c02c86c1029a 0x9343de835717a6) (w 0x143f0848917ba 0x17dc1aa88a9000e 0x1f43a780570f16 0xe74451405983c2)) (q (w 0x2f4c1cb89811406 0x1f400287e10e9e 0x1645ee833d03c2 0x17dc3c583551152) (w 0xe4602881880df 0x13741e38bef006e 0xf6c32c8039811e 0x78403e87e10796))) (q (q (w 0x2fdc3de843d17ba 0x15c19e806f00b6 0x1e2c1aa80590fca 0xd7425740938bee) (w 0x24c35284bb16b2 0x16c5fb87bd087a 0x1f945ee824d00de 0x78403e8059067a)) (q (w 0x17dc244835500ae 0x8ba02bc7e10f16 0x23940d984ed09a6 0x11f425d85f30962) (w 0x5244d540598d4a 0x2c1445f8bd3106a 0x1a0404a81091176 0x16421c8449087a))))))) (q (q (q (q (q (q (w 0x1224290881f0c76 0x1f8412680570fba 0x186c2e440598e9e 0x2fbc00b830e80b7) (w 0x1d3c244866d09d2 0x5c1e7805880df 0x1bc5e987e50fc2 0x15c3a7822b00b6)) (q (w 0x53c36e40598f7a 0x1be550884a80b7 0x6cc0da8b5117dd 0x99413d813b034e) (w 0x15ec5f740938912 0xf8c269857a83c3 0x13a43364355849a 0x282438788ec86af))) (q (q (w 0x1fa21cec3531152 0xd842df8333066a 0x1e2c2fb839d17ee 0x1d3c02b805b0fba) (w 0x15c244835703a2 0x16cc43b822b0e9e 0x16c4472835517de 0x1f943ff85ab103e)) (q (w 0x1f743f080590e6a 0x1a8c1a78a0886af 0xd5c2e481d117aa 0x207c472835517de) (w 0x1f943ff85ab0b62 0x17dc24480590e6a 0x16c3f087dd0f16 0x1d9c115874f00ae)))) (q (q (q (w 0x1e2c29b848c80b3 0x81c0de815300b6 0x16c2fb8a830412 0x1d3c02c807d00ae) (w 0x20ec5f883b486ab 0x220c1b08bd30e32 0x1f842fb84890666 0x118c1c5846107d2)) (q (w 0x2fdc3de843d00b6 0xd542e4874f0f82 0x1cd21abc7e500ae 0xed602b801710b6) (w 0xed41e6c1c11479 0xd5c19e852d1146 0x2e441848ad50f7a 0xfd40668bf705e2))) (q (q (w 0x118423187c101a6 0x16c3c585f70912 0x17243a7805900fa 0x216a1abc05706aa) (w 0x2b544a98bf7079a 0x1cd413680d31146 0x12341788aed0a5a 0x122429b8b49172e)) (q (w 0x1d3c02c807d00b6 0x11cc02b83550b92 0x15e3c585f71152 0xd5a02cc25d1835) (w 0x10f423c405780ae 0xd5604181dc80b7 0x5c3ed816310fd 0x1e0c5fb87b9087a))))) (q (q (q (q (w 0x2f4c00287df05f2 0xd5e5ee80570a56 0x45425d855b1145 0x2e2c0e287db0ef2) (w 0x1f0c2fb8017073a 0x2e543c187810dde 0x14ac00283070612 0x1d3c5ee815100ae)) (q (w 0x14ac5e983570f72 0x23221cec07d00ae 0x1d3c644839d0a6e 0x222c2f08a38873b) (w 0xc445fb87ab0b56 0xae416880e1022e 0x67c24281c318a2 0x2f7417c8783073a))) (q (q (w 0x1f7c1838309172a 0x1d3c64480570a56 0xed604f8174873b 0xd5e3a7866d06ad) (w 0xcd619a83ef1411 0x14623480510f71 0xcfc25a80170f71 0x2d145e988a30dd6)) (q (w 0x118c1c58065072a 0x7dc03e848906ae 0xc442d5863b03d6 0xb546288051057a) (w 0xc1c1848b95073a 0x14ac17c8bdd0fbe 0x1d3c0a8800500ae 0x5341da8410879b)))) (q (q (q (w 0x2bec21288a301c2 0x2fdc3d5895f09ea 0x314402b852b0e9e 0x5d4045818287c7) (w 0x1ee456887da87df 0x15c2958bd30106 0x20643ed43f58716 0x1c1c548843917de)) (q (w 0x118c1f788a307ea 0xf8c08b82bb05d2 0x205c02883cd033e 0x16ac2d7863b0bc2) (w 0xb540f58c510622 0x1f4644839d057a 0x2f7417c87830912 0xc2c1838309172a))) (q (q (w 0x15c29587df0e9e 0x12f43068bd285d3 0xb9c5f78bbf163e 0x2f742448a05134e) (w 0x2e5417481bd0fbe 0xc1c02b852b0612 0x5440a942e78e9e 0x239417386190412)) (q (w 0xb4402883110b62 0x31c3ef8bdd05f2 0xc1c1848b95037a 0x14ac17487db0e9e) (w 0x4244d240c780ae 0xba40de80c70cfa 0x15c2958309172a 0x67a063c74f060e)))))) (q (q (q (q (q (w 0x1e0c1ab848511c6 0xc245ca82d5018e 0x1d3c18380570a56 0x21ac5f88bd28213) (w 0x228c25d814d0b02 0x109457d852901c2 0x16bc2f088170846 0x222c18884f50b56)) (q (w 0x42462887ab05a2 0xbe424480c717ee 0x14ac3ef874f17ba 0x1f7a063c2e900ae) (w 0x1cc45fb8bc106da 0xbe402b852b018e 0x23dc3dc410997ba 0x228c072892b09ee))) (q (q (w 0x1443e0827b085a 0x205c18381090fbe 0x1cc416183110b5e 0xbe402b852b018e) (w 0x1ee2028c74f17ba 0x1f7c02b852b0892 0x2fba084c0570a56 0x6cc0da81538962)) (q (w 0x14a427b84bb10c6 0x1f408487df1116 0x16bc444881700a2 0x122416183110b56) (w 0x31c3988bdd05f2 0x13e2028c0570a56 0x243450186a313c2 0x54a084c14d07fe)))) (q (q (q (w 0x14a40d981b50976 0x16bc444881710c6 0x222c18884f70b56 0x1cc416282f90912) (w 0x2f7402b852b018e 0x11a450387b882a7 0x15c2958bdd05f2 0x54e0a9807c837b)) (q (w 0x19545e98c5b0f71 0x5d40bd858100e6 0x16ac495863b01c2 0xbe4445831109ee) (w 0x5340a980510cfa 0xb140de8a030716 0x15c29580c70e62 0x5720a9c74f17ba))) (q (q (w 0x2dcc2a480d900da 0xdc45f985610a96 0x14a43dc847d08f2 0x205c43b80f101d6) (w 0x16cc451892b0ad6 0x144c28885ad0b5e 0x222c188815309ee 0x1bbc3e187df058a)) (q (w 0x1a645ee82f90f02 0xc245ca81d90616 0x31c398874f060e 0x1b602b852b00a2) (w 0x2fcc2e183d708f5 0x16cc2b688771702 0x111c22283110b56 0xf543ed40d9858a))))) (q (q (q (q (w 0x2e045f985c308f6 0x16ac2d9856d10ee 0xb1422384450622 0x1bbc3e187b90fbe) (w 0x1a645ee82f90f02 0x1b406387310616 0x54e3a780570a56 0x13dc25089d31255)) (q (w 0x2fbc5b784bd09e6 0x16bc2ff881711ce 0x10f418880950b56 0x2d0c3ed87df058a) (w 0x2e545ee82f90912 0x31c39883070612 0x1b421c80570a56 0x1ee40a980730e9e))) (q (q (w 0x67a0a9c0570a56 0x5760ba8ae701fe 0x1ee45fb843d0fbd 0x28c30c8b0b07f2) (w 0x534541815d013a 0x2e543c181531146 0x19f406383070612 0x1b402b852b00a2)) (q (w 0x1d406c41538e9e 0x1c4523847a81b3 0x1e6c1cc846d03e6 0x1cc04180e10dc2) (w 0x5ac0b486df0c32 0x1f0c096814f02a2 0x1cc434c87810dde 0xc2c0a9807d018e)))) (q (q (q (w 0xc1c1848b950092 0x14ac028867d0e9e 0x2784348404980ae 0x1954024827b08c6) (w 0x3642b688770f82 0x228c2d585b3012a 0x108421e8447088a 0x1f6c3ef87b90212)) (q (w 0x1b40a9807d0a6e 0x2f7434c80c70e62 0x1d3c17c83070616 0x1e0c3c086ef0f86) (w 0x782024c0570a56 0x16ac3cd881f09d2 0xe6c4258053012a 0x42416281fb1146))) (q (q (w 0x1d3c2448731141a 0x1ee43ef80490f06 0x1f6c5ee807d049a 0x1952028c0570a56) (w 0x5c48d8117187a 0x17dc24484e917de 0x14ac3dc87df0fb6 0x384479405380ae)) (q (w 0x1cc0ee406d8ffa 0x5c30e8117015e 0x17dc24484e900a6 0x1ee43c086ef0f86) (w 0x14ac3ed8bdd049a 0x2fd4036405380ae 0x12ca036c24d079e 0x12ec25e8bef039e))))))))) (q (q (q (q (q (q (q (q (w 0x14ac3ef87db0912 0xf2c01c40c780ae 0x31c62786a50caa 0x2fdc336843d0c32) (w 0x1d3c036879b00a6 0x2f7412687b90fbe 0xe602b852b0fb6 0x140c10582210a75)) (q (w 0x243450182f100d6 0xe4451814d149e 0x1d3c03e80511912 0x4440ba40518092) (w 0x1392029c14d013a 0x80c281853b0752 0xbcc178846108c6 0xaec0f88c70818f))) (q (q (w 0x2e545028ae30566 0x3660e4820305da 0x2f4c05583cf1559 0x2efc5228243048a) (w 0x72402980d915b6 0x2fbc00b84bd000a 0x2f743c1848909ae 0x14ac3dc87df0fb6)) (q (w 0x12402880c700ae 0xadc51440538e9e 0x14ec2d0838717a6 0x2544d385f7124e) (w 0x1cc445182c50736 0x2f743ef87b9029a 0x186424480530fb6 0x144063814f02a2)))) (q (q (q (w 0x15c295874f0092 0x1f4c12e8c548157 0x41c01b802f1642 0x2e5404a89a70156) (w 0x186416282030736 0x5443988a0d1146 0x31c029814f029a 0x1243a7848900a2)) (q (w 0x1ee43ef87db17ba 0x5a2028c0570a56 0x39409680539636 0x9ec62882f10892) (w 0x1243a7800710a6 0x1e0c2fb88a908e6 0x1cc4162839b012a 0x2f743ef87b900a2))) (q (q (w 0x2ae02b852b0fb6 0x67c1b283f912a5 0x17dc1cd80950156 0x1f6c02487830e9e) (w 0xb143dc805108e6 0x15c29587df0e62 0xd943e640ab97ba 0x534178827b01a6)) (q (w 0x80c5ca80ab1146 0x14ac3a78a0d0412 0x17d2055c04900ae 0x2345e9865504b2) (w 0x1ee423487db0142 0x3665ee80570a56 0x195408b8b370cc9 0x306c12e8555090a))))) (q (q (q (q (w 0x9043298243048a 0x12f400281c901b2 0x2ac26b8bef002e 0x1e0c3a785f70912) (w 0x1ee402887df0fb6 0xb62055c0570a56 0x2b5c019845102b2 0x82c0ba83b5034a)) (q (w 0x3660a680050222 0xbc406c83f109f5 0xe4451814d149e 0x1e0c3a785f71912) (w 0x11cc02480570a56 0xe6055807d00a2 0x15ec0d98a3d17dd 0x212c2d5881f045e))) (q (q (w 0x1cc450682c503f6 0x2ac03e824d0072 0x17dc24480511152 0x2f7402487830e9e) (w 0x15c29587df0fb6 0x192c13680928073 0x1243a7822b049a 0x1cc40d587df0fb6)) (q (w 0xd1a028c0570a56 0x14a41d084a106de 0x13cc28885b5182a 0x2fbc5b784bd06ea) (w 0xa8c0d9802516a2 0x1f6c3e184890276 0x205c2d585ff1112 0xc542d888e50b5e)))) (q (q (q (w 0x15c29587df058a 0x68c0e68b50804b 0xbc445a8b6f029e 0x205c012826509ee) (w 0x1d3c24483150b5e 0x69c3dc80490f06 0x14ac3ef8731058a 0x2f74028807d00ae)) (q (w 0xadc0728c50804b 0x2540d980af1182 0x2c84046839b0482 0x53c0a681a31146) (w 0xb143dc85f7025a 0x96432a87df0e62 0x91456d82090fb6 0x14ac3c18049004a))) (q (q (w 0x14403e874f00ae 0x5fa049cbdd0072 0x5d405987f50256 0x2c8404680710086) (w 0x64c23988a908ea 0x31c478826d0526 0x1954104809305e2 0x94122825915b6)) (q (w 0x1d3c2fb805100fa 0x1f6c5ee80490f06 0xe40d580570a56 0xaf458d897a804b) (w 0xacc5fb8c51166e 0x228c0e48a0515c6 0x4b40a7814d0346 0x9a4178864b116a)))))) (q (q (q (q (q (w 0x1ee401c81ab004a 0x1d3c5ee87db0fbe 0x12402b852b0f06 0x48c0ad8310804b) (w 0x2cc020817e8073 0x12663d85088087 0x290426740518c56 0x6540e583be80af)) (q (w 0x94378897d0c56 0xbac24a820680e3 0x714038802500ae 0xa7424d8b988127) (w 0x20a40e280930a12 0xad402b821d05d6 0x1ac028802516f2 0xad4038805705d6))) (q (q (w 0x1460128b791052 0x1c4028815112cd 0x945bc8829056a 0x17041e286d280a3) (w 0x4b417c814d02a2 0x14fc1a6876880e3 0x16ac188866b0eb2 0x5a42b7856d0bc6)) (q (w 0x1ebc2934093857a 0x16bc22185e1102e 0x1aac18886c30b56 0xaf4049865f0d66) (w 0x444028802505f2 0x4b40388117020a 0x9442489670832 0x1c60708051057a)))) (q (q (q (w 0x233c29d8b2709c9 0x28b4105862b16ee 0x69c0d581af0a36 0x24e012859f000a) (w 0x9040f8829b0ca5 0x144156820b0157 0x24c0128b01000a 0x1444ae807105d6)) (q (w 0x8740554093820a 0x24c52688f10d22 0xab401280051602 0x31ba049c07100a2) (w 0x2ae10484cd021e 0x15c175811b0d21 0x2ac03880250126 0x2ae012809300e2))) (q (q (w 0x2432063c29b1731 0x36601284ff0a72 0x21dc2128af10f59 0x4262d585b30bc2) (w 0xc443ac85cd0eb5 0x118c0688b370212 0x12406c89f507d2 0x45408584cd00d6)) (q (w 0xbe407082bd0156 0x87406382d505d6 0x1c40498057052e 0xfaa024c051004a) (w 0x1b0c35d86bf097a 0xf3c41240578b16 0x1da43ad8765087a 0x21240fd809500ae))))) (q (q (q (q (w 0x73c004807d0612 0x126c0c780d10392 0xa1c53e83250a1e 0x53c609897d0a12) (w 0x6cc09c82bd02a2 0x94024896503d6 0x12409c814d00a2 0x103c4af4009804a)) (q (w 0x1d0a024c50f0a1a 0x1cec3a2874d051a 0x1f6c14687b880a3 0x14429787c30f02) (w 0x38427881cb00fa 0x31345fd811518ce 0xacc60182b50202 0x142202bc009004a))) (q (q (w 0x15c31580498092 0x31346018c6705a2 0x38408a8101177a 0x240128bfb056a) (w 0x1cc3a387da80af 0x2cd402881750a5e 0x18ac0e581cf00fa 0xb6428d8a2d14b2)) (q (w 0x13c40d982ad03d6 0xaf4004802517f6 0x181a028c12100ae 0x1c620685171082) (w 0xc5409182cb05fa 0x13c43a586ef0622 0x24e1b38bfb004a 0x48c10a828b00e1)))) (q (q (q (w 0x14bc3668311062a 0x149c24985290126 0x178440785670c4e 0x2fec01284f10bd2) (w 0x128c285407186ce 0x1b5c038842507d2 0xaf424a81950296 0x2ef4085811100ae)) (q (w 0x9402882bb022a 0x124315849d0012 0x14415d8115177a 0x15c15e80250012) (w 0x21455481828093 0x304c59a817500ca 0x142c31583fd039e 0xb6428d8a2d14b2))) (q (q (w 0x15c01282bb03d6 0x454633804880a3 0x24090805101c2 0x10f45dd8c6c8093) (w 0x26cc45f4051977a 0x14446e83f711b6 0x1c608080250872 0x29f41fb8c370c55)) (q (w 0x73c59a84a28127 0x142c28683270c56 0x2b040ff40ab804a 0x72c0a5817b00fa) (w 0x143c284862b1826 0x17842a986270a4e 0x6cc02b82bd0bd2 0xaec05583fd00e2))))))) (q (q (q (q (q (q (w 0x240248c4d0202 0x12ac01f40c7804a 0xfc2998508807f 0x194093812908c6) (w 0x5d462c817b0dae 0xaec0e78b350dfe 0x724521403f8202 0x18c40c7817b101e)) (q (w 0x143c5cf85270cc6 0x18ac61985090686 0x31c211833f007e 0x2ac19283e907fa) (w 0x6b40388093177a 0x40416982bb1746 0x2fec0248c4d05aa 0x15c15e8009004a))) (q (q (w 0xa01fc0091806 0x6c0ab86cd0e76 0x48c17080550093 0xc440b680b7024a) (w 0x17a440785750ace 0x15e0738977084a 0x6c0ab86cd0005 0x49409182e100aa)) (q (w 0x159c0b4816d016e 0x149c44586310aea 0xc74285850f1806 0x94073805707d2) (w 0xe004803f0d7a 0x48c02782e10091 0x31040b4816d024a 0x159c05b82bb01c2)))) (q (q (q (w 0x149c44586310aea 0xa6416c8c0303d6 0x29f41fb850b0a1e 0x945fd8003177a) (w 0x24626803f0d7a 0x22a4339401b857a 0x18ac0ca835906a6 0x2dc43f38679092a)) (q (w 0x9453e83f711b6 0x6c21c8c670093 0xb44001401b8012 0x300c6268bbd18ce) (w 0x308a001c00917f6 0x91446b807d1096 0x149c318880f062a 0x18ac28584390a1e))) (q (q (w 0xc53e83f70092 0x946018bfb05a2 0xe00d8009189a 0x6e28c83f30a15) (w 0x307202bcaaf0149 0x1c611a8233049a 0x20c5cf8c530791 0x29ec2c840a580e6)) (q (w 0x38407d80a500e2 0xad40d98035095a 0x2fec01f86bd0566 0x2e2403e80090006) (w 0x2ffc32340718c56 0x10e40248050814b 0xf1a024c0091806 0x2604096834f1706))))) (q (q (q (q (w 0x4a41c440ab88c2 0xaec4a284ab0096 0x108c070833f114e 0xfa41fb8bbd084a) (w 0x1254193833d0156 0xf2c31484690c56 0x17842ba8bfd104a 0x18c440783150c4e)) (q (w 0xaf45fd80490a4e 0x1c460180250036 0x2401f86bd0006 0x384453820e8097) (w 0xe4c1d581690452 0x13fc5048925025a 0x12c19984e30a76 0x203c2ba8315048a))) (q (q (w 0x222c234863105f2 0x125419386290a4e 0xb4c5d18bfd0c56 0x1c415e8bfb05aa) (w 0x1af40018c03004a 0x12e0248009007e 0xaec1d883931825 0x109423e80e10796)) (q (w 0x16ac2d985e110ee 0x14ec17c82270622 0xb4c5d18bfd09c6 0x1c415e8bfb05aa) (w 0xff41f480490006 0x143c28583f7177a 0x31e00480250096 0x304c0368859173d)))) (q (q (q (w 0x229c15d807d095a 0x1af46018bfb17fa 0x143c28583fd007e 0x943158c230096) (w 0x17bc0b0406d8012 0x25fc0d085e10e2e 0x3841568105084a 0xc9c063833d00da)) (q (w 0xfa40248bfd092a 0x142c1fb8bbd07fa 0x2e8c611804b0a1e 0x1c400182d505a6) (w 0x24012801b0c56 0x229c425807c80db 0x17342fc80e1101e 0x11a422c845708f2))) (q (q (w 0xfdc5de8c2300da 0x18ac025850f0a16 0x1c415e8bfb17fa 0x1260248009004a) (w 0x2b8c453801717f9 0x11e2025c0090006 0x17bc0b583bb0dea 0x17942f0857510f6)) (q (w 0x2ff402884230bd2 0xfa46018c330686 0x12453e8bbd0a1a 0xfc35e8083004a) (w 0x1b6025807d0012 0x21ec0b58a110775 0x108c2f485e50aea 0x148c25d84ae80e3)))))) (q (q (q (q (q (w 0x310c61140c78c4e 0x5ac09684630716 0x1c419f80c70ada 0x2ff402885330106) (w 0xfa4284850f1806 0x12453e8bbd0a1a 0x2401f86bd004a 0x1b6036804b00fa)) (q (w 0x1b2038c04d0a4d 0x70c0ea406d81c2 0xaec38b818f039e 0x213c15e88250796) (w 0x1445fe804b0a1e 0xc94070806d173e 0x300c47085090a1a 0x24012804914fa))) (q (q (w 0x11a402686288097 0x3845fe80510096 0x143c0048a7d1806 0x12e01280490a12) (w 0x10942f0862700e1 0x14242878c0300a2 0x29f45de850d07d2 0x12c00480250092)) (q (w 0x27e4260816c809b 0x25dc2f4812d0aea 0x2ff40288017084a 0x1b60828bbd1806) (w 0x23cc1b0837d1259 0x17a42f08575018e 0x2ff40288017084a 0x2ef4601806d173e)))) (q (q (q (w 0x1444c3406d820a 0xf2c038cbbd17fa 0x1af4025804d00da 0x6c6018003007e) (w 0x126c287800914fa 0x12428683e90a12 0x6c0124003804a 0xfe600868c8013)) (q (w 0x19ca024c30b1491 0xccc429404b919a 0x1b60068452809b 0x2132063c33b0669) (w 0x123c30340d98362 0x19e030806681cf 0x2c5a02bc00500ad 0x52430940fb8022))) (q (q (w 0x7603c801c8213 0x2a9a08dc4490519 0xcdc02641279152 0x19e0028066809b) (w 0x42207dc00d01f5 0x92c5554109812e 0xd7c315415380ea 0xfdc53e8159886e)) (q (w 0x27040b4809501c2 0x2845d4415d804a 0x142c21c893e82c3 0xd220bfc3f716e2) (w 0x127c0dc84c3152e 0x15fc1f680c5054e 0x1b842c486090bba 0x100c5f985bd0656))))) (q (q (q (q (w 0x67e1b5847908da 0x68e178853908c1 0x279429380211795 0x10d20d8c055176e) (w 0x27ba0dec34300ee 0x3fc58641c58142 0x2b8412e81828393 0x10942f4880f0622)) (q (w 0x2e4420f8241166e 0xc05482f905ee 0x14d428583e905e2 0x38417880b1004a) (w 0x107c08e8175006a 0x142a058c1750006 0x5d405880cd0a6a 0x642058c2f1004a))) (q (q (w 0x27449e8b0b07fa 0x82401280b10146 0x2e429840b185ee 0x48c1518283081a) (w 0x110c07482c91222 0x189c2f485a50ace 0x53405841cf8bc2 0xbdc18486fc8163)) (q (w 0xc058814d130a 0x14dc23140b1883e 0xbdc4c2869100d6 0xff43e641d5829a) (w 0x8240e4819101f2 0x53449e82f703aa 0xe3a058c0b1004a 0x214461140f990ee)))) (q (q (q (w 0x10e45fe80a503ab 0x1c06f812b02f6 0x16cc43b817701fe 0x76612281f1062a) (w 0x78604e81bf0475 0x24642d9887703a9 0x2940f0807d03d7 0x7640bd8bfd00a2)) (q (w 0x2400281a5041a 0xc5fc8c03058a 0x1440f580a483b3 0x786601817b17fa) (w 0x30cc1a188331845 0x240c0d981cd173e 0x113c1bf83810076 0x5dc06f80510256))) (q (q (w 0x3fc003841f013a 0x78403e41eb9806 0x107c0ec82d703d6 0x2fe460182c50012) (w 0x2ff20ecc0030162 0x7562d9887703aa 0x75418a82591845 0xb140ec8041014a)) (q (w 0x300c028800317f2 0xc420ecc41f0162 0x5ec17c80a503aa 0x22a4012851b0a76) (w 0x2e7a0eac1af0016 0x206426d8c331586 0x5ec1318a0083c3 0x118c5fe81e100fa)))))))) (q (q (q (q (w 0x308c0ea83af0752 0x2c00388a9067a 0x69c0018bf9058a 0x834012851b035e) (w 0x191a0eac0050356 0x190412c81e182f6 0xe3c2fc880f062a 0x2e7c1cb8aa9007e)) (q (w 0x914457807c83d7 0x18e20f9c3151096 0xc64205839f0b7a 0x124c293847908fa) (w 0x205c43b88630846 0x16bc2d988890bc2 0xec0d981f30b56 0x2ff40f5809f06a2))) (q (q (w 0xccc1b380471846 0x83428583e903aa 0x1440ec81ab0a36 0x946018009058a) (w 0x2c40018bf9083e 0xfa004c0ff000a 0x159c2308039027a 0x18c41f48469101e)) (q (w 0x3a44af86d90c52 0xb7415140398586 0x73c40785a50622 0x142c1f484250bd2) (w 0x319c5fe80390a1e 0x313407482c31806 0x107c01284f10012 0x2600180b117f2)))) (q (q (q (w 0xdc40ce873b0b79 0xb74140839f0816 0x149c294818703b6 0xa9415184790926) (w 0x17842d285ef0c4e 0x107c03884250bd2 0x150a01cc215087a 0x1b3436780719466)) (q (w 0x1bbc038861883ab 0x292038c1d50a5e 0x76612a81d582f6 0x7ae1808177007d) (w 0x7ce3e1852f0e89 0x203c18880390629 0x10f416284250bd2 0x7fe297873a8073))) (q (w 0x102c4e242078f02 0x11e423e8369073e 0x205c43b84230a4e 0x16ac2d785b30bc2) (w 0x764038420b887a 0x82c1888315042a 0x81c0f9802509e2 0xe3))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1499314),(4,801728153906765889),(7,1026919682631073931),(9,98967590600816),(11,126456119214177),(13,16309199026),(14,53337301812014360908795231627752177681),(15,155185875094005305429377127046689518272535),(18,242),(19,846849518089030855946956030024),(20,12215115830),(22,569517707961641409315949715604),(28,460550268199265013346582585366),(31,12483526684),(33,515036254908655006599934476423),(36,12550815901),(37,14765670539),(38,118210990121095),(40,117660227412057),(41,2454451365810428662616239160639510),(43,7674777888649368551563),(44,8412526042863006736529),(45,1585333595798208599),(46,66497856869826268782346380),(47,111611974123661),(51,7896138809287613046923),(54,113262248255635),(55,34154552733074675485499430),(56,139196249305023277411020802643454747977971652647600134),(62,1425454),(73,1094492918897762454),(74,1753174),(82,12483428368),(84,12215058489),(85,708171526054833524793989996575),(86,133605092925618),(87,8412683685340961161351),(88,102816283877463),(91,86448526675474818955157523),(93,297137347494756763937762803746),(95,29233222134314316329596799643072931737703702249482),(99,118211795763354),(104,133603213631566),(108,8412526041763293757582),(110,18777373921610477701906416211834716191),(113,130872972157190267312922638),(115,277330306866150144393750085666),(124,1932106369059192911),(125,1094492918763610251),(132,8412557569709665673355),(141,20106885910746344471050343242298236950),(147,564564133899234545182970208270),(156,1094477526070411414),(157,4464404830053416173606),(159,14094147738),(160,102264380407942),(169,2398346971400487780369),(170,10200784913),(172,1022435327007178887),(174,10552339325116261589018),(176,544756186650005187951727992854),(177,1445717609303179343),(184,927841585306673206),(191,113647993129766750744682552),(194,102814740168816),(198,194621209395299),(199,873790146729820294),(200,873792345753075846),(201,873796743799586950),(202,124804368777350),(206,14905419600110310195234),(207,17678218866634086520540377054267893648052905503532632466702342),(208,873793445264703622),(209,1103497369977503898),(216,34348745257497599698115149610225852366472685510671),(219,10846928735012546469894),(220,10847144907794660253702),(221,932341891634380939),(222,31133049957884130555584529),(226,932341891634372743),(228,788217356300263559),(231,103669853657478479611355161),(232,8523413684433464967302),(233,1035927981531660455),(234,102265252945936),(235,1035927981128999046),(238,8782530966338704686193726175043598),(239,1026919683100868776),(240,837756952133451792),(241,960738189015586725194300145681),(243,411078048925822023393198867443441444667426),(245,6862904951877707210805),(246,7932924206644854997131),(249,1523813),(255,12483125315),(256,2170465435547780508135207559380998),(258,842269899086766219),(259,1523779),(261,53337727784712346934003832869163040820),(262,102266125508746),(265,123615100291544634567647238),(267,3579082725447916797974),(271,515036255499018370953050669192),(296,8412710712440176369806),(303,11879694480),(304,7637740263871517638790),(307,11289920815357093109778),(316,837769598330101906),(318,532370438769445160685529145479),(324,8117513250619136376978),(330,133605831139509),(340,8523413693231168536719),(344,936862534497353867),(381,115462278439071),(386,247606446115881701997610811420),(391,843872),(404,828762948495392865),(405,14794739153262386675778),(407,1035945575999725773),(408,842258352268427384),(412,56523849616824347482513439),(418,7637789812264853913735),(420,12027736546106405347334),(421,851283146058317978),(426,8782530970267750569991162705494047),(432,963883583378350214),(433,1441218405574451217),(442,13577348635934797389872),(444,133605092892873),(454,963149692244623915106269544454),(455,1585329197751664719),(467,15975591967363076145174),(470,8412647653798116016270),(474,932332544376094855),(478,102816485294234),(495,8412670175645416308881),(498,12550750365),(499,6715425585332478287929),(501,36574286196931570010882095),(512,86744597003439445391958033),(516,113652751966364216383176756),(522,56523849616816649693028366),(525,133606300901530),(526,31133086873890275574669337),(528,1441214007528095791),(538,3210102802481504575502),(549,8412692696941886718105),(567,30226576963107594317611036),(571,226503757856816),(576,111611974221965),(577,1040455770481934478),(578,100616656593031),(579,1022413884181561479),(585,206716307021912),(594,36574175471422335386771481),(596,932345739992227975),(613,15638249640),(614,73449143448125039587704966),(619,1040455771757142191),(620,4169401058206027399182),(621,604181234260745436961408819247),(622,1040445877024596103),(624,269902968788123804504984715298),(636,58639802117304089702383750),(638,11437274089914821189654),(641,16443400371),(651,1675403390463148084),(670,14351864145614343323654),(672,1035945575864393792),(673,14315123789751604543522),(674,2312442300355490579888528234397714),(675,14942159955973048975366),(676,15089733908562725388294),(677,15089887040847405711394),(678,3449143),(679,2398346975798534291481),(680,3514655),(681,3547439),(684,2914918868504595914774),(686,102258474164279),(689,3449113),(690,3514649),(691,3547417),(692,1734183115005848895502),(694,3383583),(697,12214599737),(698,3547423),(699,14499591230488700059682),(700,14794739135668052885538),(701,11142297321521979711530),(702,14499591248083033849922),(703,3187015),(704,932341340804694166),(705,10884029392041627942946),(713,5313130711024602046502),(714,3186995),(715,963869287847886934),(716,282270278373146871828672757766),(717,1860035030454681622),(718,2892087),(722,3547447),(723,932341341543014539),(724,80273610948675),(730,4169432579004432842800),(731,1040449725516685447),(733,3318087),(734,14942313105852063088706),(736,711649014735487006),(737,15052993570294320398402),(738,1035908187906162790),(742,7453178213453494149142),(743,34156139261164601313984526),(745,2951834876848101343246),(746,24181431311148993462222862),(749,3187027),(751,15054083459546891345990),(752,3383639),(753,3449175),(755,3514711),(757,1040449725516931207),(758,80273610948720),(765,133605428256915),(769,3481959),(773,58639691477383589835980938),(775,133605495554226),(776,80273610948728),(778,113813212414094),(779,4169450606599229603919),(783,1801504180029521972),(786,133605830647955),(788,4464634536726975152184),(789,1884387),(790,564564738657350872649505554567),(793,15906513073),(794,4316799350066922192914),(795,747675611052908593),(796,222109201236019),(797,3383631),(798,7637789816663504404615),(799,1950120765420929071),(800,1441187618846343197),(801,1094493471136932041),(807,767579348133044891700750114838),(823,9003074078441150505131),(828,14497276099),(833,10201276503),(836,133605831155925),(840,842270998531358858),(843,8486340030308973068315),(850,4169432588351825379376),(862,12483543070),(866,12618036865563303231567),(869,819735405792378934),(871,837749804301860922),(873,80273610948672),(874,4169450593402942357552),(876,4464634531228745654297),(880,14315123807345938333762),(882,80273610948704),(884,936862535436583047),(886,2914918868503522131982),(888,116009685147786),(892,1292663392767180848),(896,968361341394993287),(899,972895730905047175),(901,36574175471427284128694297),(903,120960037904523),(904,1044962120431952041),(905,819708463931842614),(906,240186967199489090452912824335),(907,120960239394955),(909,122406174417886809864421391),(915,963870386419859479),(928,963872582959571002),(959,175933739245628),(978,1771099123350428106766),(979,69823436044572409723961478),(992,120960708993171),(1003,968361341193633856),(1011,133605160050886),(1013,95665095319569),(1014,13577312604388730609711),(1015,12322934001327489499206),(1016,4169432579004432842769),(1017,113643491678320666228826199),(1018,1026942225639678146),(1019,113813011112078),(1020,3935250505580004629115792775176214),(1024,100949475365906288218857546),(1025,7932973744041330139274),(1026,126451421356128),(1027,8523413682232025497734),(1028,1585380328733417564),(1029,995407130697097386),(1030,1099011914909311159),(1031,3547457),(1033,2398328957551734079502),(1034,1288059732078305294),(1035,3449209),(1036,36574175471422335386845231),(1038,3579082729848245289008),(1039,3383599),(1040,3088671),(1042,4464634536726706651192),(1044,1094477526137757862),(1045,73450766964290252902662348),(1046,3088695),(1047,1288077325875011598),(1048,3579064711049407315982),(1051,4464634531777360625712),(1052,3579064711049407315990),(1053,1040456873416392902),(1054,133605428486346),(1055,68916778559838786648817806),(1057,69520134529876093897367686),(1058,73450766883216111613165715),(1059,188580270710872),(1060,1094478076094898346),(1061,1441214007528063023),(1064,1585329197751664657),(1066,932356186829086859),(1067,120959836217483),(1070,1044962120431952007),(1071,8965991420966902775942),(1072,133603750527158),(1073,11437526296992653131814),(1074,13825605713),(1076,1771099121151404851214),(1079,2398346971950243561486),(1080,963850593868234838),(1081,8486322025257252274310),(1082,837765749099577482),(1083,3514721),(1084,34155733486838174628380719),(1085,3481935),(1086,289712427268365146958739079202),(1088,963869287847886937),(1089,13893214362),(1090,107214867251356),(1091,1802435),(1092,3383607),(1093,4464634531777360658488),(1095,11843201539279130247199),(1096,2398324453952576544793),(1097,1544765462205054998),(1098,23878351220449002249248790),(1099,2810143),(1100,3247018808625449877526),(1101,3088727),(1102,2547999),(1104,1292563332980850710),(1106,7932973748439779303562),(1107,1040432131183337622),(1108,125359158264002),(1109,117659958714422),(1110,3579082724901046837265),(1113,16309330098),(1114,103366643826827),(1115,102815008735374),(1116,2914801762269296582678),(1118,716152614697943104),(1120,2066283055127776673814),(1121,842269348257251467),(1122,14430003350),(1123,4169401058206027431950),(1125,2941271),(1128,1040432130981970062),(1129,8486340029205837258813),(1130,927828391167139870),(1132,11142342363015744405542),(1134,1094492917622554763),(1138,3481969),(1139,1044962122311000233),(1140,1040445877024571527),(1141,1441218405574606903),(1143,113808983597127),(1145,1288072927291629590),(1146,2028404384168011861222355525255174),(1148,819738700904136727),(1149,7114006583),(1150,2398346971951317467150),(1151,936862532081139847),(1152,4464580488031405129753),(1154,11806758478171301486648),(1155,15200959387733858983992),(1156,83567246254135),(1157,1094478076094660755),(1158,120960373448863),(1159,1441251946517766192),(1160,13872496542762075086873),(1161,108202661326189092844003375),(1162,11843354666614263267366),(1166,113647513365766309310562358),(1167,133604220297363),(1168,711635265403674654),(1169,13086695479),(1170,1026936177319018690),(1172,34154552728568326877552662),(1173,2398346976349900914710),(1175,7637771781922016583734),(1176,103915594293390),(1177,96218677321870),(1180,788222854663643278),(1181,102816283967647),(1182,1597594),(1184,73450582312183234219262006),(1185,8560329705972183711912),(1186,95667175825457),(1187,9664077871),(1189,133605092835482),(1190,3449191),(1191,1040449725315760270),(1192,118211594215559),(1193,8412710711340798935190),(1194,936862535503896711),(1195,14094540954),(1196,99517681959056),(1197,968389382498336903),(1198,12416557208),(1200,73450656103665879947215002),(1201,1040428282691068039),(1203,1094477526070542490),(1204,133605160050838),(1205,127000640020519),(1206,133605831123098),(1207,118211594494102),(1208,2398328961401300058134),(1209,6715263390866586460175),(1210,4169319985712931749905),(1211,3247018815222519644182),(1212,1040428282691272873),(1215,127007620407462),(1216,120960373604556),(1217,2066283061724846407694),(1218,103366643826847),(1219,3579064714901121007638),(1220,3579064714900986707990),(1221,3579064710499651502097),(1223,1040449725517127830),(1224,114363102093451),(1225,127004733939783),(1226,1589814654229102662),(1227,3579064711052628934726),(1228,3209985700644520189978),(1229,2066283061724846440470),(1230,113647623771502378138214455),(1231,3247018808627060531226),(1232,73449401720558119835222150),(1236,10551893424772149927961),(1238,7158178969948368552070),(1239,4169401058206027432006),(1240,96721223748140282277273656),(1242,114363102478471),(1243,851282596369686674),(1244,100949106358957323512569887),(1245,1585329197751697487),(1246,111225344855148633803726895),(1247,1042418959786412277015595376678),(1248,1288077325875011610),(1249,819740898450939932),(1251,13208413754460270772294),(1252,1035927977369919527),(1253,8560329705974331457736),(1254,1040455772629491847),(1255,8966158069548157690003),(1258,34155069282441684479819793),(1259,103366643761299),(1260,4464634540575601393744),(1261,10552528517534444871711),(1262,3579082725451138416654),(1263,3579082724901046706193),(1265,193528878342224),(1266,11437373169657520209951),(1267,36574175471427284195876889),(1268,1040450275608510671),(1269,4464580488581832212536),(1270,133605428011155),(1271,792729753027199111),(1272,1094477525197996179),(1273,13577312603837364265008),(1275,69823878752919379871146126),(1277,1585333595798167632),(1278,9003002012051086729370),(1279,12618009843415447429145),(1280,7158129430352400441490),(1281,120959836577951),(1282,968374537145409671),(1284,1026936177184751770),(1285,107214665932886),(1289,1288114711418036255),(1290,118211594018951),(1291,133605831123154),(1293,827042477460455760500823244872),(1294,10588822942266880737311),(1295,127558852821031),(1296,968389381022015641),(1297,2744641),(1299,175933739245624),(1301,133605831139541),(1303,103375628089503363965288518),(1304,130305953980587),(1306,8966113030801762697370),(1307,121508585685146),(1309,120960171892875),(1310,127008761258150),(1311,238054401105946),(1317,1288059732078313497),(1319,103366643761311),(1320,6715326495144419672203),(1321,1044962122311327951),(1324,16376553667),(1325,1062970472500002995),(1327,123616834470152191827386402),(1329,2398346975799809351702),(1330,819750800968704143),(1331,134156727894231),(1332,1044962121035997319),(1333,1292580927314640918),(1334,1040449725315375251),(1335,569517102317950776764696772622),(1336,7711175920355039723542),(1337,7932816107058786025568),(1338,873796744135131270),(1339,8486322025807343861928),(1340,837765749099683982),(1342,133605831139506),(1344,8966135551548611543186),(1345,8929066404873044705419),(1346,1040432681274695830),(1347,12617969311017995788313),(1350,1040450824424702118),(1351,968361341193633816),(1352,1040455773166624934),(1353,1288072926217814033),(1354,69823804979453883109982342),(1355,34155733468823774910734358),(1356,968389930576674995),(1357,500915584819723041118006952914951292125218),(1358,1044962121573064870),(1361,127008760782983),(1362,34155069282443883503075345),(1364,13557293213),(1368,963870386017198219),(1369,13873054991866326212696),(1370,69822624248208381566926986),(1371,1035945575932190859),(1372,1035927976296177703),(1373,188030850195478),(1374,8966144552701491953818),(1375,564567156582745484277502435342),(1378,279805884750227058823260405774),(1379,1884256),(1380,12617969311018801094687),(1381,34155954726156673856249878),(1382,7600896314770914394139),(1383,3209985700644520189966),(1384,12322934001327489499150),(1385,927828388952268815),(1388,8375632554165831827623),(1391,98967590600768),(1394,788217355763310656),(1396,64987511328616666476257418),(1397,102816283992218),(1399,8523328107792261324935),(1401,113261912113209),(1403,1040445325188653191),(1406,842269349196808334),(1407,833262149740863630),(1408,1094477526070321287),(1410,1040450275608486038),(1411,73450730012249808406995078),(1412,15906472107),(1413,115462546604170),(1415,968370137823658119),(1417,1010262438977979510750339252296),(1418,7600878270131204579382),(1420,7158129427602614665262),(1421,86744892178375571109584952),(1422,792729753027223687),(1423,788223404620783751),(1424,96768768532615),(1425,120960373448861),(1426,255041945181199821217651351566),(1428,837753099548024890),(1429,963870386016690230),(1430,15638077608),(1431,1094475325906346131),(1432,73448995838140904985714752),(1433,5829855740962542395422),(1435,14362542169),(1436,7896134288640320413774),(1437,1349350272047873706670621774525914872199528466),(1438,133606099534002),(1439,96768768655499),(1440,53332287348800),(1443,238046347968526),(1444,58639839069350577686372486),(1445,10335526995),(1447,7600878300365559554063),(1448,127008760987814),(1449,927820695659610193),(1450,1441187618577784849),(1453,126451421364329),(1454,1040445325121503367),(1455,98967590600824),(1456,124808127209626),(1457,8412692695292820635790),(1458,59847953079089831810809991),(1459,124806650757288),(1460,134155184078957),(1461,1026919682631073959),(1464,133605160050823),(1465,123615100178952994481725446),(1467,604188189827517859368984289455),(1469,12987219458760962072606),(1470,1044959922549473415),(1471,14832353424),(1474,10847144907794660253719),(1475,1040432681274515591),(1478,8486430102296889712670),(1479,8523364137141049614495),(1480,102816485359770),(1481,133605092581515),(1484,1026919682631098536),(1486,8486430115490425069607),(1487,13825949774),(1488,10552357352159087607822),(1489,102266662387880),(1493,19647221500737045271928846),(1494,14362214489),(1495,1035926881885814886),(1496,1035927977906790439),(1497,1094500068206264470),(1498,133606300901577),(1499,11437373169657520111647),(1500,842268248410013742),(1502,14362820694),(1503,932341341542989959),(1504,3210026235790281293849),(1505,842269349196734606),(1506,4169319980767008645151),(1510,15369650290),(1512,3247018815224130297870),(1515,13557522589),(1516,93469629595694),(1519,819734301381173264),(1520,13023946287331674546193),(1525,927820692370874383),(1529,123314123386407213708361757),(1532,12483739702),(1533,1523776),(1534,1523808),(1537,1523832),(1541,960671696029296936800586317853),(1542,235860076011608),(1543,282270278483854357868694290438),(1544,106691651544554202632413198),(1546,113643491624268673533354039),(1547,927841584031473721),(1548,1396214294466838550),(1549,1026919682966642856),(1551,7600896314764337471503),(1552,1035889492785487943),(1553,1523824),(1554,927825092632322126),(1555,837753100084912186),(1559,1288055334031769617),(1561,15436562534),(1562,69521167673662056447795350),(1565,8966158069548157657238),(1567,119310770569368),(1570,1049452525919731854),(1571,968390482211307670),(1573,69823878775441777262977166),(1574,12483493912),(1575,4169432588351825109009),(1577,7637866378407462453382),(1579,927820696128970767),(1584,97318457401482),(1587,117660227666009),(1588,8486466127797655748697),(1590,117660227149882),(1600,6899884020519587233856),(1601,102816284008587)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577763 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12d42a4804f0329 0x12ec1cf8c330b86 0x6cc24f833f06d2 0x108c294847908fa) (w 0x178440b88770542 0x16cc28a82831112 0xc4444585ab0b5e 0x3134038819703d6)) (q (w 0xe407480ef01ee 0x7cc01283e907fa 0x13e21e82c5040e 0x51c01f82ff0d9d) (w 0x11a40258461027a 0x142c287888b0c52 0x24012843d009e 0x2c45fc8c03058a))) (q (q (w 0x2fec0588bfd0006 0x12f448040098162 0x10f4314404f836a 0xfa401c8bfc80e3) (w 0x2fe400486bd01ea 0x14201ccbfb0006 0xa0447a40b1883e 0x30c02a8023030e)) (q (w 0x2b24213821503b6 0x270441782a50546 0x15d42d285e1062a 0x149c3188627101e) (w 0x142c28780b11116 0x7cc01282c50072 0x1af407a8bfb040e 0x300c0018bf90012)))) (q (q (q (w 0xc241838b668073 0x196c03989388187 0x3de1a181bd086a 0xf7c47482b10329) (w 0x20c03a87a10cb6 0x65e3e8841500e6 0x2bdc0fa80a11889 0x27020dec35d10ba)) (q (w 0x2ddc096853b0df2 0x107c061888112c2 0x30c12e81808187 0x90412182450436) (w 0x602061c62b039a 0x1e841e780c3011a 0x1f46418611037a 0x1243f1862b032e))) (q (q (w 0xc9401c87bf0a12 0x1cdc00486c30fa2 0xfcc1fe87690006 0xcfc25c40c3804a) (w 0x178c07b84290fb2 0x5840df856f0f42 0x4b422e8b5f1382 0x14cc17782f10406)) (q (w 0x146c07a83e90a6a 0xff4641861109fe 0x14e403182f481ef 0x5441ca8463075a) (w 0x196c2008c2e80c7 0x1f441e583df0fc6 0xbd40af80de82c3 0x24240fd83090256))))) (q (q (q (q (w 0x22542b48b6b05ae 0x6cc0e386f10056 0x12e40e880050106 0x10d419f83430fb2) (w 0x1da43e883e90106 0xae03e873701ea 0x1844095c45d1369 0x58429a82b105e2)) (q (w 0x3dc03e802b0f42 0xfcc061851b09fe 0x1cdc3ef80f507fa 0xc01284390d86) (w 0xae19280390012 0xcf41ca83510c21 0x58444183ad078e 0x30e3e888f30f42))) (q (q (w 0x2d7c17c877f13dd 0x2bf45c882f10c22 0x1cc061807d1906 0x4b44078575105e) (w 0xff41f989770bd2 0x1da43ef80f51592 0xc01286c30e6e 0xfa419280390012)) (q (w 0x4b4482402b8056 0x3d42f48977101e 0xce439240c39592 0x2f4207bc0c30e66) (w 0x3de07b871f15a6 0x26040c7803116c5 0xdec199804b0bf6 0x94286862b096e)))) (q (q (q (w 0x1f44299837b070a 0xc601285190f1e 0x1cc32d8059090d 0x65c568897500fa) (w 0x1f443df87e305de 0x1140fc40598f1e 0x21ec29a8058808b 0x6543d089c10ae2)) (q (w 0x17ec1c58391025a 0xe422f84610096 0xc39b80090d86 0x1434315851b0ed2) (w 0x22a42858519067a 0x9401587d10f1e 0x57e12e896280b3 0xac28585331301))) (q (q (w 0xecc02c8333004a 0x6f40cb807c80b3 0x17ec0ca878f0fc6 0x94286862b0096) (w 0xe402c87a10a66 0x146400486c30ed2 0xae012802b0a16 0x2eb43ad83390d69)) (q (w 0x49a02cc41f087a 0x49e03e80830e26 0x53c25b8aeb15b1 0x19144b186cb06c2) (w 0x12ec189824504b2 0xf3c2fc89d9101e 0x143c1d98003071e 0x18ac20f850b0a36)))))) (q (q (q (q (q (w 0xac21e80250a1a 0x49c39980391906 0x14342b98327058a 0xc012850b0936) (w 0x1c4464041618056 0x262425d812d067e 0x1d941e789d91072 0x2a5c3b24197887a)) (q (w 0x3d40e8c19700fa 0x18ac28781610e3e 0x142c2868573087a 0xac00180250072) (w 0x76649086a682c3 0x262c0ca815f0c89 0x80c096814f16ce 0x49c64182ef05e2))) (q (q (w 0xb140e84127864e 0x58417c812701ea 0xc2b9843d03b2 0xe428d862b0a1e) (w 0xac285849b0012 0x23ca093c0250a1a 0x149c03e86310aea 0x1d6c07a843d032e)) (q (w 0xa04073415f8e3e 0x1494293831106e6 0x91c12688170b56 0x2b3c2b7856d030e) (w 0x20c47988951026 0x12ec59d40e781ea 0x204c56784b7016a 0x258c0398361032a)))) (q (q (q (w 0x2d9c0e0825d0482 0x1ecc4ea86510ff2 0x107c21e8bad0dc6 0x3d419383b305b6) (w 0xbc42ba8a12816b 0x222c29382f90c62 0x39c03e8c83016a 0x209205ac49d09e2)) (q (w 0x2d445587290e26 0x209205ac41f02be 0x2d435a843d11aa 0x18ac2878003024e) (w 0xecc285851b0a1a 0x9400480390056 0x2d41998980816b 0x9428585330766))) (q (q (w 0x39e1a18434816b 0xe2093c2f905e1 0x57e05a8459146e 0x20ba0b0c43d0eb5) (w 0xd0c0dc41978362 0x6645db84290b0e 0x166444485e10a8e 0x24ac2d5818b0182)) (q (w 0x4b417882f90622 0x20bc4e080550102 0x20607a82db11e6 0x264a060c41f1155) (w 0x108c294891d039a 0x320c2f088170d96 0xe3c03e85ef0be2 0xc39980f70e52))))) (q (q (q (q (w 0xecc01580390012 0x9405a83fd07d2 0x3de20f80031156 0x1b942d58a2712c5) (w 0x2754641856d0ca2 0x2eb43db807d0102 0xc3c02c875b0ee6 0x2420f84f1087a)) (q (w 0xff41f4802b0072 0x3dc07a8025016a 0x6c4061875280b3 0x15d42d28627105e) (w 0x2b244bb85e90bc2 0x13c407b80f500b2 0xac01c82db004a 0x1afa02cc0b507d2))) (q (q (w 0x652040c5ef16f6 0x1f425d8c8310ba 0x205c28484db0a52 0xe3c41285f10a1e) (w 0x2e3435f86b5079e 0x2042f08423067e 0x1aac1fe83e90766 0x20421e86b48103)) (q (w 0xac01c800900b2 0x1660af8025016a 0xe32040c2c50181 0x78c1db80f301da) (w 0x15d4093863b1526 0x4b42fc85ef101e 0x1dc1e8898b08fa 0x1c845ef80810e52)))) (q (q (q (w 0x206162872b0d92 0x1b2c0e6808d16c9 0x1cbc19c807d1906 0x109419f834301c2) (w 0xe3c2f785e10846 0x20439483fd0e66 0xfa400481d90e62 0x2d405480250072)) (q (w 0xc0158059058a 0x16420f82c51156 0x1d92040c0030056 0x2b242f085ef071e) (w 0x20438f875b087a 0x2d41f4805903b2 0x16601580090006 0x149c29182c7033d))) (q (q (w 0x15b440b854d0bde 0x27044cf80190ade 0x143c347812d0da6 0x142c59184610096) (w 0x1d743a984f107d2 0x10f4001871f01ea 0x9401c85fb0056 0x17bc42887648103)) (q (w 0x1c7c0408ac90bc2 0x1d6c21e86490006 0xfa430740b58056 0x16c2f785e11592) (w 0x1d6c21e80b508d2 0xc38f802b004a 0x1cc19f83c6816b 0x15d42f0882f084e))))))) (q (q (q (q (q (q (w 0xf7c21e85f90bde 0x11a4238875b00b6 0x3d43aa875f0056 0x1643ab80030e3e) (w 0x2043ad40c1816a 0x1ba436940818182 0x20bc1ca83e100e6 0x15d44418463157a)) (q (w 0x2b244bb85e9025a 0x1c7c07a87550ebe 0x3042fd80b50006 0x9402c87570072) (w 0x20601581610102 0x1f42da885d1009 0xe0c3288c2f04b2 0x2eb437483cb07be))) (q (q (w 0x10f42b9882f00e6 0xac00188ab01ea 0x241a05ac351083e 0xe5437280b50ada) (w 0x11842318abd07e6 0xe42fd80811106 0x10f401288870ae6 0xd2205ac02b0006)) (q (w 0x31421440c1893e 0x102413380c18182 0x150c2dd86230b2a 0xc0c0ed819d0a96) (w 0x16ac18883150502 0x15b400c88170bc6 0x230437286950ade 0x5440a189c11332)))) (q (q (q (w 0x15cc07a80b5025a 0xc3d986e31156 0x16416d841f09e2 0xac220843d0102) (w 0x1e4c01280390bf6 0x164015843d0f6a 0xfa458d89da816b 0x305c3c980c30f3a)) (q (w 0xac01c80030e4a 0x31605a808100b2 0x4b429388211381 0xfa428584610a1e) (w 0xac01c80250186 0x2aa061c0b50102 0x18ac412833d0796 0x117c286850f0722))) (q (q (w 0x22cc06288870a16 0x1ccc58d80250036 0xac05a80030186 0xf2c09540ab8102) (w 0x18c41282f10d96 0x1b2a031c50f0a6a 0xf6c38b864509ba 0x12fc58940f78796)) (q (w 0xc54294830114be 0x203c2f088170622 0x11f42fc85ef0be2 0x1424315849d01ee) (w 0x1a2c05583e900c6 0x30c364872b0e66 0x20402c802b0006 0x3142fd8887016a))))) (q (q (q (q (w 0xe402480251166 0x6f40f3807c80c7 0x22d417786cb03f6 0x1b2417c830d0606) (w 0x1b2a055c49d0e56 0x1f41228c8315ee 0x1ccc05584210626 0x1422055c553101e)) (q (w 0x2ac315872f1566 0x942fc85f1102e 0xe402489c3059a 0xc01582c50e66) (w 0x24bc31686ca8157 0x3dc3228717065e 0x2ac23e88510796 0x6c03182c50e66))) (q (q (w 0xac20f80031166 0x17ec44380b50102 0x6e0128039018a 0x20401582c50185) (w 0x6e001801b0e52 0x14f40f183011815 0x3cc076813106c6 0x24bc0b6816b0c8a)) (q (w 0x1c843fb891f00e6 0x183a031c72b0d92 0x203c2ba806308ae 0x1a2c454805b0bf2) (w 0x1cb439187250e52 0xac01c8003004a 0x11d4234808100b2 0x16940cb40638036)))) (q (q (q (w 0x17342f487730aea 0x116422b8ac912ee 0x149c287850b07d2 0xe416d802509e2) (w 0x18c16280f50036 0x303a055c02b0102 0x2aec21380550046 0xc4441789c113ca)) (q (w 0x203c2ba85a50bc2 0x13c405586310c4e 0xe416d841f004a 0x20403182c501ea) (w 0x842cc40238056 0x2edc4f2830100aa 0x1694188882f1382 0x28d2010c80f0aea))) (q (q (w 0x1cc09687f708ae 0xe4012882f1382 0x1dd43da88a900c6 0x6c0158023087a) (w 0x99c00080c08157 0x16ec31185950812 0xc0c0ce854b0a86 0xc4418a81db0502)) (q (w 0x15342d58bb713ca 0xb1407a856f0ada 0x842f486310156 0x1ecc3b986e30d2a) (w 0x13c4011843d0882 0x16401c82db004a 0x18c162801b08ea 0x17e2011c02b0102)))))) (q (q (q (q (q (w 0x1e4c349805b0042 0x18c16280230ed6 0x20400d846908ea 0xe416d802509e2) (w 0xc4200dc0590056 0xc04141849f122a 0xfa45178517004e 0x142c2bf85db0c42)) (q (w 0x143c37085bd08de 0x149c1cf840b06e2 0x18c402d847d0a52 0x9427885e90bf2) (w 0x1ab435586a700b2 0x2400d81d90d6e 0x8e015843d0006 0x152c2ec8b5507b9))) (q (q (w 0xe7c5f9857d14be 0xf6435f406388d6 0x1a8402d847d00c6 0x18e21e86b70d5a) (w 0x3bc24f863510c5 0xfa41b58425004e 0x152c28585cb0bbe 0x14a429381e50a1e)) (q (w 0x17bc2f885e1102e 0xb6c012830100c6 0x1adc35086a70072 0x8542d2843d00b2) (w 0x8c4078311062a 0xac00d81d90d56 0x1a1435a80030012 0xe4004801b0092)))) (q (q (q (w 0x143c1fb850a8013 0x189c011c5270037 0x9e0128009012a 0x6e424e862b14f9) (w 0x15142c282a1045a 0x2404a84f10aee 0x24c120402b804a 0x1cc015824900fa)) (q (w 0x5ac07080eb01e2 0x9c2b6888902d2 0xc541808303048a 0x9400480950622) (w 0x16bc40b8022804f 0x940048095004e 0x5440a781948047 0x5740b480e11766))) (q (q (w 0x18c42ba8a7d004f 0x22cc01187450926 0x8e0128009012a 0x25417f801b1115) (w 0x65200dc0250012 0x5440a7802b86be 0x5a40708bb3086e 0x143c29386310aea)) (q (w 0xfdc53e850b0c56 0x22cc00d80230e3a 0x940018009012a 0xe4c06481948047) (w 0xd4c4158a09124a 0x1f9c33c84330c56 0x2b41fb8a7d16e2 0x9400480951166))))) (q (q (q (q (w 0x8e01184390073 0x5440a7815d0329 0x1b345d9855114fa 0x218c29780e10b46) (w 0x61c36486ef1182 0x25445980230316 0x8e01280030012 0x1c3c3e085b70329)) (q (w 0x18ac226844b1152 0x1c8c1fb8a7d0072 0x22cc05482c517f2 0x940018009012a) (w 0x5441af85c080b3 0x18e1fb8bb3086e 0x42c283a70371 0xa8c0ed85450aee))) (q (q (w 0x1adc35085a5054a 0x2ecc0a780628003 0x2614353800101c2 0xaa000c49d09e2) (w 0x23745d98437028e 0x2e42a2402b87ee 0xa8c62681db0246 0xac0708103054a)) (q (w 0x2fe40f986bd0d9a 0x159c2d283150002 0xbe41808303101e 0x6c293888b0c62) (w 0x142c31584390a1e 0x13c41fb8a7d0072 0xc00480951166 0x602c8023004a)))) (q (q (q (w 0x52c00dc13f007d 0x43417c8195130a 0x143c015888b0226 0xe4285862b0872) (w 0x25445983f714fa 0x8e02c80250012 0x11d44f6804b0329 0x2fe435e803f02ba)) (q (w 0x2404a8a7d07ee 0x1a2a031c0250006 0x18c0248685004e 0x143c29386310aea) (w 0x29f401c850b0872 0x2404a88b307ee 0x8c02c80250006 0x2a40bf40018002))) (q (q (w 0x15bc21b88171006 0x53c369815d06be 0xbc417786ab02a2 0x18ac19383f7130a) (w 0x94004809514fa 0x14d400080030e3e 0x2404a83f70a16 0x60008bfb004a)) (q (w 0xd7c1778ae908a9 0x22a402587c10c22 0xe445980ad0062 0x29f431583270a16) (w 0x2404a83f71806 0xfdc2858535004a 0x8e0128009012a 0x55c18840018002)))))))) (q (q (q (q (q (q (q (w 0x203c2b381230eb6 0x18a431886950cea 0x10e409f80230a4e 0x11842348bb301c2) (w 0x255c459893d0896 0x143c01c8001025a 0x2404a83f70a16 0xb246264027804a)) (q (w 0x112c01381a317f2 0x8c4ab893d0a16 0x409683f70072 0xc00480951166) (w 0xb443a84001804a 0x7d44bc40038cd2 0x2284479402391ce 0xc65e1807c804f))) (q (q (w 0xe61fd82770a19 0x166003800d014d 0x1c72031c1d90d85 0xb143f140818aba) (w 0x1d92049c7330eca 0x1d843b4866b0e16 0x2d4a053c75b0eae 0x1292055c3b715a2)) (q (w 0x1e7433887a1184a 0x20c3ce40ad8f32 0xb1449540b58d7e 0x52c0a386d28183) (w 0x31609f81828187 0x1aea064cc210f39 0x19ea075c72f01ea 0x1b14212872f01d2)))) (q (q (q (w 0x1d941e7875681db 0x3c61e7874c81df 0x1f52079c20b0621 0x3aa07bc79d164a) (w 0x10942118ac9162a 0x2ef2075c423171a 0x49e21c843d16e2 0x9d41fd89cf1679)) (q (w 0x4c625e8ac48257 0x2c920abcb2b1239 0x20aec079049e 0xbb4000415f84ca) (w 0x5fe12684ec82c3 0x11ec23e843b17e5 0x62e0038b068307 0x65e012826f0001))) (q (q (w 0x67e39489990d69 0x68e07e81070da5 0x11ea09cc1390049 0x6c611587eb1822) (w 0x192404580850da5 0x3bc23487650362 0xecc039875b1406 0x2fec00082770716)) (q (w 0x16c3b441b1804a 0x6e6417856d0bde 0xfdc0328a150da5 0x23c07741c1907a) (w 0x1d6c21e818108fa 0x5bc2b687690bde 0x2c8c355812d01ea 0x1c7c039890d08c2))))) (q (q (q (q (w 0x9dc03286d304e6 0x2b220b7cbfb0002 0x20bc2b785e31682 0x1cc04f81d18d56) (w 0x7460e8875883b3 0x280c1c588c70ec9 0x1d5c3b481d1087a 0x9cc38f807303b2)) (q (w 0x9dc36981c10eb2 0x1d6c00083e917f6 0x1d640b7845e83a3 0x2fec00082770382) (w 0x744032885682df 0x6e4355416f82de 0x22f40d888ac8373 0x2b94042807d0c92))) (q (q (w 0x5bc234875b0372 0x9cc4a5871f0eb2 0x1cc3b1800117f6 0x2160308065001a) (w 0x920b7c3f71429 0x6e61d980d181a2 0x706125807503b9 0xae20e8cc61043d)) (q (w 0xf0c01b81d992aa 0x78e21e842283b7 0x7660ed802f03b1 0x1ea43ec89fb0f6d) (w 0x7ae01788fe83b7 0x7720f9c3f70049 0xb840c487450e76 0x5ac2a9881d0462)))) (q (q (q (w 0x7e623c85f90aea 0x54e17282df02a5 0x82e04780a104bd 0x300c02888191865) (w 0x2eac361420f9846 0x164443b805b0ea2 0x54c361421d8462 0x1aa20a9c65b0ea2)) (q (w 0x10f440e81f905be 0x2e8a0a9c21d02a6 0x285a0fcc1a9035a 0x87655e833d08ba) (w 0x9ac13984851745 0x319a10fc0250002 0x14a4110c4390e0e 0xb4442585af102e))) (q (q (w 0x2fec25d821f189a 0x41398c231806 0x9cc110421f804a 0x2064110c0250002) (w 0x300c5fd8c4d05a2 0x9400082731846 0x89c16a8044844f 0x1f410f8a691866)) (q (w 0x9cc5d181c30952 0x116012800104d6 0x89c0e1c93300f9 0x82c5348c33090a) (w 0x8345d1804503ea 0x4139826b000a 0x1431e4045804a 0x14a431f86308417)))))) (q (q (q (q (q (w 0x89c6198a690976 0x2fec626822105a2 0x82c03e8c231806 0x87e012800104e6) (w 0xaf42da83db17f9 0x2bbc25d80a5170e 0x82c03e824d14d2 0x41398c2317f6)) (q (w 0xe22110c21f004a 0x83a023c351008e 0x82c03e8bfb0e0e 0x884012800104e6) (w 0x4a610f82bd0252 0xf2c5fe80510d49 0x89e6118bfb049a 0x11c0ec83910439))) (q (q (w 0x1f40058707044e 0x694265862b0416 0x300c1108c33097a 0x6b410f81291846) (w 0x940008273008a 0x294047883e808f 0xcf41a88bfd189e 0x1f400581d90722)) (q (w 0x300c61984bd0416 0x1140d681291846 0x1a2421c800104e6 0x8843158025008e) (w 0xf2c3528bfc808b 0x12f40238439008a 0x1f412682211866 0x2fec6018c230416)))) (q (q (q (w 0x116012800104e6 0x2023c24d0d49 0x6e40a0812984ea 0x2920ecc025008a) (w 0xf2c1ef883100ea 0x1af438b8bfd00a2 0xfcc096807d1806 0x20f422f846300ce)) (q (w 0xe5400881b91476 0x25140a98bbc80cf 0x22404c8c3b00fa 0xd3c3fb885500e6) (w 0x2fec4548bfd002e 0x440dc80450002 0x940338469072a 0x6bc0fc40a583b2))) (q (q (w 0xf02052c1b9014a 0x2ff400b834f12fe 0xabc0dc80671152 0x11405282ab18a6) (w 0x44012800104ea 0x9d413581f90282 0x1140dc80250002 0x1404d8842808b)) (q (w 0x25e04b807c80cf 0x2562052cb2100f9 0x7342414153834e 0x7dc5a841a79546) (w 0x211421b41d98962 0x58c42541f787f6 0x51c0a68a8082c7 0xd2a105cbb30056))))) (q (q (q (q (w 0x8765a481090412 0x299410fc035015d 0x263a110ca91152a 0x2640ca83fb021a) (w 0x89e24a8c4b013e 0x44c086814b0329 0x12541fb820b12ae 0x9e44db805c8453)) (q (w 0x65404e887480bb 0x19d448087be845b 0x26c308422f8e52 0xd0c21e84268467) (w 0xe2c23489dc8497 0x117a127c46708c2 0x15b41c585ef13c6 0x93c096816b0ba6))) (q (q (w 0x9561d084e0849f 0x2a1a12cc2c90549 0xa3c453425f8886 0x109c477847c84cf) (w 0x15bc2b685e30bde 0x1b4c5808bfa84d3 0x9438181cb167e 0x88c4248bfa84db)) (q (w 0x9411b81f104c6 0x2cc402c826d0e06 0x11438181cb004a 0x8de4148bfa80b3) (w 0x9438181cb00b2 0x98c0f8823680b3 0x904468821b004a 0x16638181cb00b2)))) (q (q (q (w 0x97456f826b0001 0x164012870304b6 0x258c09486d28437 0x9402c821b167e) (w 0x306202cc7030396 0x2e4c01241298a9a 0x8de53e80248437 0x1de32d80770f41)) (q (w 0x1e4a131c5d70771 0x1ca432887bb02ba 0x576432870d0f6e 0x1edc3dd84bd045d) (w 0x1cca117c7bf1572 0x3da136c67f01d2 0xecc399865700f2 0x9ee286802481ef))) (q (q (w 0x1e72140c3e908fe 0x87c5df40f781ee 0x300c05087d102c2 0x87e5ae833082c3) (w 0xa1e1d980d100cd 0x27042b781290001 0x4b40a686c301ea 0x1ec40d981b90e6e)) (q (w 0x18445df812982c2 0x1b0a0b0c21f050e 0x6e60968169029a 0x1cc051816d0d85) (w 0x15b40dc82f6850f 0x2d7c18982910b56 0xbe411f8931048a 0x91432741b98ed2))))))) (q (q (q (q (q (q (w 0x15bc0a7886f0a9a 0x28414386110d86 0x6e4039809b0146 0x1143b482f90e6e) (w 0x21cc09481b985e6 0x28040228239043e 0x4a63c781b9029e 0x4a45df82330485)) (q (w 0x92094c1b9029e 0x18440a781b993e2 0x87e49985a70142 0x263c3d880f50251) (w 0x160411186c314ee 0x29d40698b5f0e6e 0x275c17b83bd04e2 0x1e3c003800d029e))) (q (q (w 0x2840d040d3843e 0x2d7c11189310376 0x87c3c783bd05e6 0x34e069816101a6) (w 0x4a607a894b0f61 0x196c3b487e3154a 0x1e84121808700ca 0x1b0c17982f901a6)) (q (w 0x1cdc3e883bd0212 0x2284549408792ce 0xbdc13287a10252 0x1f441de81090d86) (w 0x8fc03281b30e6e 0x75c0f482050cb6 0x34c0438967000a 0x426122823c810f)))) (q (q (q (w 0x4a60df830916bd 0x3d40a7cbb30f61 0x424039802f10de 0xef43e881290476) (w 0xbcc17c89670e6e 0x20bc070814e8213 0x2c7c2b6807702da 0x88c1898b5f0b56)) (q (w 0x34c3e88109048a 0xbcc39b86c305f2 0x34e3b48967077a 0x24c2084c09d1265) (w 0x4245af4129813a 0x21c42f80d30252 0x1e3c17b83bd05e6 0x242c0124087804a))) (q (q (w 0x42642f802481a7 0x3600680070002 0x1f6a094c18b0049 0x2ccc361414f96b6) (w 0x62e135802482c3 0x920d0c26f0049 0x141c01241bb8a12 0x75e2808024837f)) (q (w 0x92102c5050049 0xfcc012421f8a32 0x8e613980248467 0x9211dc2770049) (w 0x252c012423d84ea 0x9164b68024847f 0x92135ca2b0049 0x1a24012426f8fce))))) (q (q (q (q (w 0x9ce321802484e3 0x9213ac9ed0049 0xa5401242779502 0xa3655e8024850f) (w 0x92147c4f11505 0x2dc401242919282 0xa5653380248527 0x9214bc80d0049)) (q (w 0xde401242998836 0xa765d980248537 0x92155cbb50049 0x30ec01242ad8bf6) (w 0x3ee07d8024855f 0x92158c6250049 0x20ac01242b3907a 0xade4df8024856b))) (q (q (w 0x9215cc8610049 0x259c01242c79342 0xb4e52c80248597 0x9216ac4cd0049) (w 0xac01242d789e2 0x49e09380248057 0x92095c12b0049 0x82c01240398072)) (q (w 0x7de0fb80248417 0x92113c2270049 0x25a40124085810a 0x8a6114802485bb) (w 0x92173cb2f0049 0x2f7c324402582de 0xba60a68b0e82df 0x34e06989ad05e5)))) (q (q (q (w 0x32175c1f31615 0x98417542f1802a 0xbd60a682e905e2 0xba40f98bcd0439) (w 0x7b414788c30022 0x3a0f6c14d05ea 0x13aa007c25d04b6 0x30fa05dc4ed0176)) (q (w 0xf7c322421d8666 0x17e406e81c10e4a 0xa6c455847d0e3e 0x1b2439584711152) (w 0xf2c391872d0e42 0x1ca4353873308d2 0x7cc1d2898081bb 0x248c03841c18566))) (q (q (w 0x2f4141854480e3 0xa8205ec2a1054a 0x2a32141c2a3170a 0x434539428f86f6) (w 0x175426985ce8537 0x251c03987630362 0x19241e98ae50e06 0x1b4a045c8bd0116)) (q (w 0xa72042c08b010a 0x9dc11b82b10196 0x1ca405486288117 0x1c8c21c844b0e6e) (w 0x18ac39682950a1e 0x7cc230846912ae 0x1c4c4ca847a8197 0x9cc19f87250e52)))))) (q (q (q (q (q (w 0x11a41c580cb04de 0x118411f8957067a 0x18ac0f98723048a 0x14c39940cb8e5a) (w 0x1cdc353871f0152 0x9bc394843901c2 0xa44083890d025a 0x1cb4045846102a2)) (q (w 0x254a029c1f3086e 0x11e423985f9147e 0x1a9c14984390e52 0x7cc0a8814d0522) (w 0x6c6234872d0116 0x254401b84b50195 0x7cc396829d0532 0x1b2c10d880a8197))) (q (q (w 0xa5411f85390196 0x1cb404582370476 0x32c09681b08197 0x1ca438989968197) (w 0xa4c1ad84390e4a 0xe2c0a8833f0522 0x32c159846100a6 0x14e0f9872d0116)) (q (w 0x4b44c08a7111d1 0x7cc0ac40cb88c2 0x874065415980a6 0x44c35387290c56) (w 0x10e40ac80e1020e 0x7cc02980250526 0x1b2c1568bf88197 0xacc23080690196)))) (q (q (q (w 0x1cb445480cb83e6 0x25445be41598e46 0x4620d8c151032a 0x6c417580050052) (w 0x1134155805300da 0x32c0ac833312a6 0x5665fc872d03e6 0x654070810d1741)) (q (w 0x14c22d8395053a 0x1ca423c85f90aea 0x32c23484390e5a 0x436012807302b2) (w 0x5ac0ca81470d4d 0x43411f812d1322 0x14c1288073004a 0x11e42fc85750fea))) (q (q (w 0x10e4391872d0e52 0x4360ac80cb08d2 0x14c31583531151 0x32c396810d04de) (w 0x125c4e540538e46 0x90a065c495066e 0x1e4a086c09d039a 0xaf418a41599672)) (q (w 0x52c367416b950a 0x5342c04147828e 0x6d435c879700fa 0xa844f286c501c2) (w 0x189c2d285e10546 0x220425e85290c62 0x165c56f87d107ce 0x1cb40d481af035a))))) (q (q (q (q (w 0x413287c9175e 0xfa40d481ad052a 0x126c16b8297179a 0x6c60d781f9092a) (w 0x6644448a1f0179 0x222c07985ab0336 0x125c24582f911d6 0x14bc3da87770dce)) (q (w 0x2f341f485970f8a 0xf9c3e881b10e5a 0x22040fc829715be 0x126c16b8295035e) (w 0x2f60d481ad092a 0x32c4a189cd01a5 0x6c405e853b08b2 0x7e414a8bcd052e))) (q (q (w 0x6a424a81af05ae 0x1dec24c84970936 0x64417b8140817b 0xc94017809914ea) (w 0x226c29440cb819a 0xcf20ccc42501e7 0x7ac30a897f0466 0x66e05e802f064a)) (q (w 0x2c845df86330cdd 0x6a601a8005068a 0x6b64fe830b0301 0x6b439c8081041d) (w 0x14bc28181a900fa 0x11740f586150002 0xbc01b83c908ae 0xbe02280cd023e)))) (q (q (q (w 0x1f7c3dc843d130d 0x2541f480e1005e 0x33408f81eb0796 0x8cc1ef402f808a) (w 0x47c0f58325005e 0x66c05e8045019a 0x33408f8037006a 0x2017c1f3008a)) (q (w 0x55401e403594ea 0x15dc2af855701b6 0xddc20680b90af2 0xa8c0f282150516) (w 0x243c47581250246 0x17a440785670b4a 0x1efc21286d90332 0x1b8c1f480e10d06))) (q (q (w 0x19d43ad82c30f66 0x107c08e80190e52 0xa6a01ec045019a 0xbc01e8095072a) (w 0x7ac4238424807b 0x38404a811d166e 0x2e602280cd07d2 0x1b2c2e28acb00f9)) (q (w 0x1f5c3d38a8f04c2 0x33419280e10bda 0x10ac0178113008a 0x2e401e40db872a) (w 0x57c151403d81b6 0x3fc1ca80348173 0xd6017803d064a 0x32c05e8325075a))))))))) (q (q (q (q (q (q (q (q (w 0xd41e4403d805e 0xd601e802f02e6 0x52c01a80370281 0xbc066803d029a) (w 0xd605e833c805f 0x22a201bc0bd0895 0x2f441d403d817a 0x33605e8b628197)) (q (w 0xeb2057c0bd015d 0x2f40ef40db817a 0x47e05e828c823b 0x28220aac0bd1249) (w 0x2f414e4173817a 0x6a605e8b988337 0xad20d6c0bd1895 0x2f455f41af817a))) (q (q (w 0x36605e80d88363 0xf7a0efc0bd1835 0x2f401541e5817a 0x7e605e89f68057) (w 0x882105c0bd0415 0x2f4007420f817a 0x22e05e808a801f 0x6fa05ec0e904b1)) (q (w 0xbc58242158a1e 0x78c3b7421d93d2 0xc643f7876b055e 0x1e343c2831d0636) (w 0x8864e3878c83c7 0xa8c07081e30ee5 0x994444863b0bc2 0x1d4c12682c508ee)))) (q (q (q (w 0x78e000878d0f0a 0x18142d288630f19 0x78c3be81b5094e 0x9943a9831f0632) (w 0x1dca0f1c7050002 0xc7418c8423087a 0xa4c2d4423b8ede 0x78c14f80670072)) (q (w 0x332122c2070c56 0x9c42d480a106b6 0x18ac10380670072 0x19e12281e3053e) (w 0x1e344e388cb0475 0x1df43c2831f0632 0x2534110406780ce 0xc643b987ef0ba2))) (q (q (w 0x1e143be831f0636 0x36a033c0670ed6 0x26c0a880cd872a 0x1fba04dc1bd0212) (w 0x1dcc16289b11446 0xc6c18c89ad0ea6 0x36e0f18785062e 0x1ab412180730dd9)) (q (w 0x2c2c096814d05da 0x140e681a7040a 0xc6c18c878d01b6 0xc5c0f1809b0ed6) (w 0xc5c1038001001a 0x8e4000406780ce 0x1e04033872103fe 0x203c31b816a80cf))))) (q (q (q (q (w 0x20e42fc807301c2 0x8ac02c838f1062 0x1c0204dc3cf0396 0x44c1da40db829a) (w 0x2e62a680b882d7 0xd7c0c9806902a9 0x66c4b78437019e 0x1a6462800103e6)) (q (w 0x78e234805b0f75 0x7fe00082391845 0x308a067c0cf0001 0x20b4293420785e2) (w 0xf2c23d87ba8443 0x9160e582e68477 0x151a100c0670401 0x19c237425180ce))) (q (q (w 0x986033832a84b3 0x15f2138c0670b85 0x19c109427380ce 0x9de0338b728427) (w 0x1662146c0670e35 0x19c0ee429180ce 0x46e033811a83bb 0x7a05fc067017d)) (q (w 0x19c010401f80ce 0xa5e03383548043 0x60a00ec0670039 0x6140cd406780ce) (w 0x205402a81688307 0x203c2ba8567017e 0x19fc23c89090bf2 0x45c08384690e66)))) (q (q (q (w 0x1f1c0cd846101c2 0xa4c21c81f30de6 0x48c0ad84788537 0x15bc2b685630bde) (w 0xb0c072854f1496 0x8e408b82ba82b7 0x9741438012853b 0x10c315807d04b6)) (q (w 0x195c0d883ab016a 0x262c23981c102aa 0x10dc3ce833f06be 0x134083803712b6) (w 0x50c34d815b0cfe 0x1e1c0b2829b025a 0x10e401287bb0eca 0x254414e87330526))) (q (q (w 0x36c35f401383e6 0x298a009c0250026 0x293c33f826505f2 0x3843b281031276) (w 0x86c16587330306 0x4c0c282070bda 0xef400780fa8087 0x10bc19f855900fa)) (q (w 0x4644ef80370cae 0xb2c3ce80430d7e 0x86c1c5839508d2 0x119c230895701c2) (w 0x4c0c281830bda 0x81c0f987870f76 0x4e08781f6801f 0x2aa01bc1ed04f9)))))) (q (q (q (q (q (w 0x10fc20e40438766 0x3d453589c0809b 0x2d600880cc8157 0x2d404c808916fd) (w 0x2ada044c39508c6 0x2240a880450116 0x54435e40998c56 0x267a05ac0890296)) (q (w 0x4b45fc8c030162 0x1144a7809502a2 0xe5404c83c9067e 0x18605a808900c2) (w 0x1182044c0b90be1 0x4ac094409983e6 0x93414b40b18216 0x2d2c23c40b580fa))) (q (q (w 0x16cc2f08877084a 0xf3c12740cd8b56 0x38415340db8106 0x1c6287807081f7) (w 0x42e44384751109 0x6fc234807110e1 0x1e3c3728465047e 0x416a82ed0d96)) (q (w 0xc8c19281950282 0x99c54240718322 0x4660de807c821f 0xd4c07e803d0511) (w 0x3f60f9826f05ba 0x90412181f103bd 0x7a40fa84b68253 0x506083895a8257)))) (q (q (q (w 0x1a20adc3e908c1 0x98430f418381c2 0x35c06a8377073e 0x11f423c89110a52) (w 0x21dc3138123024a 0xa8c2d188890aca 0xb2400082d704ca 0x80c03e40d58892)) (q (w 0xa9c132828081af 0x2622091c1b51226 0x69c03e4125803e 0x15442d580be830b) (w 0x54404340bf8aca 0x8d20c8c6110412 0x2a120d3c189030e 0x178407541298252))) (q (q (w 0x26ec02d87a081d7 0x6f650e882e8363 0x43e0e5810f0251 0x1f2094c18f1521) (w 0x2244fd418f821e 0x23ac17089c08383 0xb1405c85af0ade 0x23ac05c85ae83bf)) (q (w 0x2344035887483e3 0x234410d887480d7 0x1cc60f807d0396 0x1cfc0b281f3049e) (w 0x72c035846683eb 0x1f4039812d07d2 0x2a5c0b68839130e 0x81412741f7879e))))) (q (q (q (q (w 0x72c08780730552 0x15d40fb80e1016a 0x31b44fd80010bf2 0x1d341e781f5177a) (w 0x1d14366873f0e86 0xa3c0d740b59806 0x12c239803d08e2 0x7cc00985eb032a)) (q (w 0x4b4099801a8027 0x40ff82050136 0x4c5de843d173e 0x59408581cb09ae) (w 0x64c0ca82368027 0x7cc23a82750096 0x2e7c5e281fe8037 0x2d4601801300fa))) (q (q (w 0x3d40ef401397fa 0x26e5de8bf9007b 0x3f205ac19b1779 0x10e40938c270036) (w 0x17c407080b88037 0x6c07ec38f00d2 0x6e040871d0572 0x6c5de80f50381)) (q (w 0x1c74040874d079e 0x4c60181650e7e 0x266c17081f08037 0x4034826501c2) (w 0x6c04d8053058a 0x4e5fe80131806 0x6e0c388d90de5 0x7aa04dc0450025)))) (q (q (q (w 0x29b441c81950796 0x38410e8439025a 0x11e42ce82a4821f 0x26454e84690366) (w 0x263c070810f0532 0x14c0f98439058a 0x61e030808b043a 0x30520d7c09b17f1)) (q (w 0x27ec44484e70c4e 0x16bc2f889e5062a 0x1d3400080b904ca 0x6bc07a82c5007a) (w 0x26c0098187177a 0x4e5fd8bfd1806 0xdd4277821904a9 0x12f416682cf061a))) (q (q (w 0x19fc33b86610cf6 0x45c00b403d85a2 0x26c315808a8137 0x45e096819b0e86) (w 0x10f41e7871509b1 0xd0c3a68743030f 0x2ef43a480450e7e 0x6be0098751022e)) (q (w 0xfa4010813f0d19 0x10f460a81990c62 0x1d3425e874301ea 0x2ef40d7871d0102) (w 0x4c3a88749022e 0x66a010c12d05ae 0x59c06641178136 0x666096831311fa))))))) (q (q (q (q (q (q (w 0x2b3434d8343030d 0x261a0c3c1650d2e 0x59e46383cf02ce 0x26e425382cf036d) (w 0x203c43d86030622 0x161c2f485e5031a 0x84c12886c50bfa 0x59c37987d50192)) (q (w 0x19c2064c135026e 0xaf41688329020a 0x1f41298198820b 0xb341678105033a) (w 0x1b6c25e825113d6 0x3243ce87990f2a 0x4fc23183e90716 0x645de818708ea))) (q (q (w 0x4b400b8117024e 0xa7c09a81370266 0xb842978c0317fa 0xb5c009804505ca) (w 0x3d405a40c98042 0x270c345892b01c2 0x4160b889fa816b 0x1cc40a782c513d5)) (q (w 0x2ef46018ac7087a 0x32405a84750132 0x14bc09982e305c2 0x86009812d0042) (w 0x16ba05ac3db0fe1 0x1d0a064c84b056e 0x26bc3a141178136 0x10e40aa833f0716)))) (q (q (q (w 0x45c16e896f086e 0x59408581f30e9a 0x26ba085c0450e7e 0x49c08bc61709a2) (w 0x12f43a58ac7002e 0x42c5de83430e9a 0x1143a887490e7e 0x49c1e789d88217)) (q (w 0xa542878bfd002e 0x2e7c0ff8c030c56 0xf3c00f4133808a 0x1441a1889917fa) (w 0x53c3778133177a 0x300c61981ff173e 0x84009810b0a5e 0x1f5200fc2d7008a))) (q (q (w 0x42e21e824b071e 0x99416289991779 0x300c0008bf90116 0x4c010801f0c56) (w 0x7e046807c8027 0x2fea010c09b0651 0x69c0ee40138026 0x95c18a408d8aa6)) (q (w 0x3c6078873e8137 0x4a204dc2c10135 0x1cc5a34129832a 0x105c23c81ad0bf2) (w 0x184087809908d2 0x263c070821d0872 0xc84065409983e6 0xa42087c327065a))))) (q (q (q (q (w 0x1fc15382a504fe 0x5b402ac055036a 0x1fe2ba85a502d2 0x14a2079c0f304bd) (w 0x11a440441338592 0xac11481031302 0xae04581f30c56 0x1d4209ac3430249)) (q (w 0x19c2099c6690266 0x201a076c9ff01da 0x8ac0e94137832a 0x286050807c82cb) (w 0x1f20b3c1cd00f9 0x82403e409d813a 0x61e0e5807c82db 0x1f2048c09100f9))) (q (q (w 0x97403e40a38146 0x6664bc807c831b 0x1f201bc03700f9 0x281403e419d95fe) (w 0x6b65a4807c834f 0x1f20d7c58100f9 0x2e3c03e41b78c16 0x72e26b807c8383)) (q (w 0x1f20e6c22b09f1 0x8ac34841d39186 0x77e11582c683bb 0x15a06cc0d900f9) (w 0x72403e40578456 0x7160e2807c8393 0x1f20f5cb1d00f9 0x8ac10740238046)))) (q (q (q (w 0x7de116807c83eb 0x5720e8c22b03a1 0x21c03e415d8456 0x34e069807c810f) (w 0x1f2086c10d00f9 0x29e403e41ed83da 0x80e122807c83ff 0x1f20c8c19100f9)) (q (w 0x1ac03e40218042 0x97c4b580bc80d7 0x1d443348b290266 0x14a407c862e80fb) (w 0x32439c40f9897a 0x1d4425e829f0102 0x1fc432840c9836a 0x2cdc079413390ca))) (q (q (w 0x4cc0bd87a30cea 0x4ce21e813481e7 0x1cfa103c3e908bd 0x6a104c74d02c6) (w 0x6cc31b420f8312 0x203c2d2831510c6 0x191c60a80910c62 0x12f404580b5012a)) (q (w 0x1d3439c8c330c56 0x20400082651806 0x24600986a9053e 0x31b403e885103c1) (w 0x178440b8877012a 0x16bc2d980691112 0x7c418880e10b56 0x20460187430e72)))))) (q (q (q (q (q (w 0x1f600986a9053e 0x2e403085f10055 0xa7c03480e1114a 0x51c0d7402b8002) (w 0x1cf4030811914ea 0x160a0a3c0130d52 0x26c18a828304a6 0x17e4145880f0b4a)) (q (w 0x1cfc078838f104a 0x1f40158c6d028e 0x2043548091093a 0x460182650026) (w 0x1d14366829f0e86 0x1f63a687390e7a 0x3a442881e11899 0x2e443b809518da))) (q (q (w 0x1d242d785b30056 0x20406486a91096 0x1f439e829f0026 0x1f63a187390e9a) (w 0xfa040c2270439 0x19544f582ff02f2 0x53c04580b500a2 0x308c29786bd058a)) (q (w 0x18ac5fd8c0317fa 0xfe009807d053e 0x17413c81ab00bd 0x4f4554827502f2) (w 0x21440ea405d88ea 0x16cc5e08877189a 0x17434c864105fe 0x99403e852f1846)))) (q (q (q (w 0xb1401580950002 0x14414f82b917f6 0x2ff435e82c50056 0xfc15c8bfb1806) (w 0x15ea015c29f0026 0x2fe201fc1fd048e 0x116022805d8056 0xb4c0ca81930375)) (q (w 0x27c08980ae80bf 0x4e00986bc80fb 0x29a045c0e304c5 0x5c01082bd006e) (w 0xac38f804500b2 0x2d0409240218026 0x1d840108bbd0a82 0x1d5c38f80ef00b2))) (q (q (w 0x11401587390da2 0xac029402185ae 0xb64106819c80b3 0x6dc0c5803712ba) (w 0x5c002809d034e 0xde20f8a0b0162 0x63c0ec809703ed 0xdc0c382030382)) (q (w 0xde0098059022a 0x12f462680b503a9 0x30cc60183cf13ce 0x6dc15e8045173e) (w 0x5c00280070016 0x8602e80210026 0x40434185cd1779 0x63c03581ff01c2))))) (q (q (q (q (w 0x2ef40e581f7012e 0x4c1018187006e 0x86010805d021e 0x7cc07c82bd1869) (w 0x1d840228757024e 0xde00b81150ed2 0x10e415e81630159 0x7cc16e8c351442)) (q (w 0x4c02c8037022a 0x4d201bc0450042 0x1c940b8872f1156 0x114015871d0d92) (w 0x1ae01b8bbd05ae 0x3bc3b081330ed1 0x11439c86d10eae 0x5ec43280468123))) (q (q (w 0x2b43cc843d097a 0x12f402340978f42 0x26e3a887410e92 0x10f459b817b18ad) (w 0x11c25e86fa813f 0xd0c045809f026a 0x22e1e7824d0222 0x108446981770079)) (q (w 0x17cc0b1880f11ca 0x76c21e852f0bf2 0xf3c04d808b0fb2 0xb5c00b8091012e) (w 0xdc5de80450042 0x1a200bc01300d6 0x5c0098059022a 0xf60228b9e806f)))) (q (q (q (w 0x17e4071807903c1 0x1d04104800313f6 0x9345de80450ea2 0x17401e83cf0026) (w 0x116010803717f6 0x2ad4039814b02e9 0x8f42fc82bd01c6 0x244fd878302c6)) (q (w 0x2ef4601852f00a2 0xf41e78013049a 0x5c01b8bfb00ba 0x79a022c0450042) (w 0x83c14282fd05be 0x123c40785530842 0xe3c02380030bf2 0x114080868302c6))) (q (q (w 0xac02e803d079e 0x2ef400b849d0026 0x845fd824d006e 0xb6c001cbfd1846) (w 0x4fc5188a5a8027 0xc2c5eb804908ea 0xa00bc0030286 0x42400140218342)) (q (w 0xde0a880028057 0xa01ec1430005 0x5240014045829a 0x166176800280a3) (w 0xa02ec1450005 0xbcc001406b85de 0x24618580028117 0xa04bc2390005)))))))) (q (q (q (q (q (q (w 0x5b4001409b81ae 0x2be1848002813f 0xa058c1b90005 0x2ee400140b5949e) (w 0x35e59180028193 0xa071c3e50005 0xab400140f1835a 0x43e00983048213)) (q (w 0xa018c0310005 0x74c0014111839a 0x4560ee80028227 0xa092c1df0005) (w 0x1b40014127921a 0x4ce501800280db 0xa09ac2fb0005 0x12400140d181a2))) (q (q (w 0x4e609c80028093 0xa09ec013039d 0xe40014143832e 0x3600680028073) (w 0xa043c0870005 0x34c0014145877a 0x51e0f6800281a7 0xa0a4c8b70005)) (q (w 0x644001400f801e 0x15600980548007 0x362009c01300fd 0x52e064807f8386) (w 0x220c09f8b0914b5 0xf4048804908ea 0x7140c681808093 0x340a180710352)))) (q (q (q (w 0x24604f809b0092 0x53611b805905d5 0x27ec21e80eb0bdd 0x1dc07387a081d7) (w 0x1de43280eb0fb2 0x1b0a073c18d03d5 0x2194075873700ee 0x2c2c1f48ac701ce)) (q (w 0x403881a900b2 0x25404d800d0286 0x18ac04f8091029a 0x1fc018818080e3) (w 0x50c000802b0142 0xc6030807101c6 0xac012895117b1 0x14e4069407783e6))) (q (q (w 0x1dc00280370096 0x1c431581f3052a 0xe2c103404b8002 0x1f641a188010156) (w 0x17bc0d8810b08d2 0x24c57985e310f6 0x26642b785710ada 0x45a03bc0f51382)) (q (w 0x1cc445584bd0686 0x1ccc39b872f0e4a 0x10f407c407f812a 0x1ac435d86c300c6) (w 0x15044cb40918d7e 0x3041c5875701de 0x22c21e82f90b9a 0x1dc07a812d010e))))) (q (q (q (q (w 0x4132807f0122 0x4b40454077812a 0x3d4060819f05f2 0x1ad43df875b0ae6) (w 0x413280770e52 0xc4038804b012a 0x12e02480e28063 0xc4038c0970001)) (q (w 0x1de17c808a8063 0x31202cc0590001 0x36405281c9031a 0xbc13d80210056) (w 0x28c03081af0192 0x21e01880450c56 0x10f459b81c90005 0x224a048c045028e))) (q (q (w 0x52405480ed01c2 0xac1f4809d0392 0x1140a380951616 0x15044c4409784ca) (w 0xbe4066886511d6 0xc07880e102f6 0x25c00281131562 0x244000808700fe)) (q (w 0x51c04a8045001a 0x201407940038062 0x15cc3c983430f76 0x1ca43db87bf0eb6) (w 0x51c04a80870006 0x52a001c0710062 0x55c3994005828a 0x6141028b0a8063)))) (q (q (q (w 0xc04f802b0232 0x2bc04540878002 0x1945b0408b810e 0x4ac0eb803300be) (w 0x22c08e81990046 0x1400080210162 0xc42002c003010e 0x3844c14021911e)) (q (w 0x17e02c80048047 0xdc06781370005 0x2dfc29d4037800a 0x88c112806b03ae) (w 0xcc0a9812b16ce 0x61458c8bd9003e 0x1401b800702ce 0x432003c00300be))) (q (q (w 0x14402e813700b2 0xe0038003000a 0x1b42002c1230851 0x27ea003c1890036) (w 0xb24110401b81de 0x7d200fc0bd0886 0xce5488a5303de 0x17e200bc01701c5)) (q (w 0x225c1254037811a 0x1fb43e3405191e6 0x23a202cc48f0922 0x2143b2405d965a) (w 0xbe40fd80b480bf 0x203c2a984210462 0x2e7427e867080cb 0x18453a811480d7)))))) (q (w 0xd0c00240858006 0x1ca40268666800b 0x58a043c98314de 0x1c92045c6b502c2) (w 0x1cca048c6710586 0x204c2b7824d0172 0x25e001808311e6 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,178),(1,1589294),(2,7261949482789720653150694150627350),(3,20267261987),(4,1458263),(6,1589395),(7,1761392),(9,130870426294833415283007510),(11,1687709),(13,12987435635941726412864),(14,6510901100099409209559073666826257),(15,4464634531226933575705),(16,26296534923594534450675743),(17,5571168942079342796814),(18,14429577351),(19,23878314304442856693293078),(20,12215115830),(21,106664641511558),(22,569517707961641409315949715604),(23,14161666199),(24,113647513509919434832543798),(25,8523413693780991590447),(26,116561924391106),(27,106691393222566133790662670),(28,15168364691),(30,1286299),(31,91277847448042775972798509),(33,12323073621712031006734),(34,1302683),(35,34155991763778153507987503),(36,13892935837),(37,1695901),(38,31133418915283602346598425),(39,36574175471421784959868953),(40,299612622925977310127934660630),(41,14429896758),(42,6287829258592844106737360927113231),(43,7674777888648294653999),(44,202316918038575),(45,1585333595798208599),(46,8597223183673302564999),(47,87420973473856),(48,1695883),(49,100066161795102),(50,130872086546841543041736718),(51,123323420558933362234490909),(52,15503909014),(53,51512250300960637877750685256005312534),(54,13825663123),(55,34154552733074675485499430),(56,183),(59,11409768509),(62,118211392823431),(63,8486466157488563298358),(64,8523418197380954710175),(66,932351785829589126),(67,21011472464119790680355752482219064720821250605070),(68,194067560849430),(69,391234995764645503543569408030),(70,130869909614858717284786190),(72,7600878297068635430969),(73,12214730809),(74,1753174),(75,58639617221972453698560022),(76,8523418197380618264607),(83,1035941174193946680),(84,12215058489),(86,69520835371000020790157359),(90,12617859231),(91,86448526675474818955157523),(92,231450956193814),(93,61146921975065661993044060364001869858),(95,583992998906572183929797398953037060554762),(97,87421577379904),(99,118211795763354),(101,127008761249990),(102,11843503302996367433750),(104,1499214),(106,36573695829036676816248854),(107,14765670557),(109,7748141471047520477215),(110,8154402232967904018479),(113,1392797),(123,4665464295147507733390974425366575),(125,1396198901304148006),(126,571993282082051031527563132983),(130,106393073004367394854592566),(132,1802387),(135,30225396227354094496661532),(136,7158030335215532032047),(141,2454453846526653377813211638865942),(143,112163609395354),(146,873782999367335983),(147,14765670559),(148,69823399115048315239088262),(152,299615645461887276137289482254),(153,14765605023),(154,14094516383),(155,1040438176349503622),(156,12282183830),(157,4464404830053416173606),(158,12655011432797665943577),(159,14094147738),(160,968389382498361479),(161,181),(164,10671538318),(170,115462278545602),(172,963883580156223566),(173,14765211731),(174,69520835506133849342664751),(175,51),(177,34155733468823776118898735),(178,1035927981128998959),(181,968387730009702535),(183,100065222270992),(184,927841585306673206),(185,115462144278682),(191,13577312604387119996975),(193,15503908887),(205,14429667478),(209,968358042658750528),(222,3209985700643714883598),(223,16376414418),(232,62870452059533946307805231),(241,1585388572990373975),(242,954878033860771985),(248,4464404832802597953558),(249,1761491),(252,8523350638987289174158),(256,264949393471234821048244518918),(258,15235440819),(261,1040449723637686422),(266,15168323701),(267,3579082725447916797974),(269,14429806731),(270,127008090284239),(271,2007253),(279,8486322012607902048303),(281,1745107),(283,15168364722),(285,193528073158748),(300,3689767695691845009436),(308,86748065148960638346387478),(309,15168364757),(310,819738702582046743),(312,1837523629186318408),(313,1769969634775760968),(315,15089589791726120427526),(326,14942074387581001416719),(330,16376414423),(347,127243907094936548807204902),(363,115),(373,118211325673610),(420,12027736546106405347334),(455,1585329197751664719),(474,932332544376094855),(501,36574286196931570010882095),(528,1441214007528095791),(576,111611974221965),(622,1040445877024596103),(677,15089887040847405711394),(678,3449143),(680,3514655),(689,3449113),(694,3383583),(697,12214599737),(713,5313130711024602046502),(717,1860035030454681622),(730,4169432579004432842800),(736,711649014735487006),(752,3383639),(753,3449175),(755,3514711),(758,80273610948720),(778,113813212414094),(789,1884387),(796,222109201236019),(797,3383631),(873,80273610948672),(874,4169450593402942357552),(915,963870386419859479),(978,1771099123350428106766),(1017,113643491678320666228826199),(1026,126451421356128),(1031,3547457),(1033,2398328957551734079502),(1035,3449209),(1036,36574175471422335386845231),(1039,3383599),(1051,4464634531777360625712),(1052,3579064711049407315990),(1061,1441214007528063023),(1064,1585329197751664657),(1074,13825605713),(1076,1771099121151404851214),(1079,2398346971950243561486),(1083,3514721),(1084,34155733486838174628380719),(1086,289712427268365146958739079202),(1089,13893214362),(1091,1802435),(1092,3383607),(1096,2398324453952576544793),(1102,2547999),(1106,7932973748439779303562),(1109,117659958714422),(1116,2914801762269296582678),(1120,2066283055127776673814),(1132,11142342363015744405542),(1138,3481969),(1140,1040445877024571527),(1145,1288072927291629590),(1148,819738700904136727),(1149,7114006583),(1172,34154552728568326877552662),(1173,2398346976349900914710),(1175,7637771781922016583734),(1187,9664077871),(1190,3449191),(1194,936862535503896711),(1197,968389382498336903),(1208,2398328961401300058134),(1209,6715263390866586460175),(1211,3247018815222519644182),(1217,2066283061724846407694),(1228,3209985700644520189978),(1229,2066283061724846440470),(1230,113647623771502378138214455),(1236,10551893424772149927961),(1246,111225344855148633803726895),(1248,1288077325875011610),(1252,1035927977369919527),(1266,11437373169657520209951),(1273,13577312603837364265008),(1277,1585333595798167632),(1293,827042477460455760500823244872),(1310,127008761258150),(1320,6715326495144419672203),(1355,34155733468823774910734358),(1356,968389930576674995),(1357,500915584819723041118006952914951292125218),(1361,127008760782983),(1372,1035927976296177703),(1380,12617969311018801094687),(1383,3209985700644520189966),(1401,113261912113209),(1430,15638077608),(1435,14362542169),(1447,7600878300365559554063),(1460,134155184078957),(1486,8486430115490425069607),(1496,1035927977906790439),(1520,13023946287331674546193),(1525,927820692370874383),(1542,235860076011608),(1544,106691651544554202632413198),(1571,968390482211307670),(1575,4169432588351825109009),(1588,8486466127797655748697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577763 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xc16180050cf5 0x164a685e30a9a 0x1ca4333804d0e5d 0xc479856f000a) (w 0x99405482a2800b 0x1534072804d8002 0x1c7c35589a90ade 0x26e001866b0eae)) (q (w 0x1a4132802300a5 0xc04180a90002 0x2760af89288047 0x1c94072809f8f3a) (w 0x8e00180230ce2 0x1c92050c0a9012d 0x1c9c0508671013e 0x8e04d80030046))) (q (q (w 0x66c175806d14a1 0x23cc44e804c80db 0x7cc623404d8006 0x18ac135804d01c2) (w 0x1b2026c0530046 0x24407288c1025a 0x1343388725173a 0x136011809b0006)) (q (w 0x140048265010d 0x1c9c04a80030106 0x222403d80be800b 0x56403581bd0b46) (w 0x19c43928b9d0122 0x1c9c00287950db6 0xc011804d012a 0x22c00740058136)))) (q (q (q (w 0x1a9c16186b10006 0x8e002865f0136 0x1c9c026c09d0d7d 0x1432f86a70046) (w 0x1603880030136 0x8dc0cd826501f5 0x3f40534023808a 0x1da42248757001e)) (q (w 0x1c7c054866b0eb6 0x1d6c044801a80d7 0x25447c80a90ed2 0x4e2035c71f00d6) (w 0x11a4099406d808a 0x1ae038806a80f7 0x1edc3df8805056d 0x21e00187291572))) (q (q (w 0x1ca4044c0e90139 0xe2c099408b8cea 0xdcc13985c71436 0x16d423483a3080e) (w 0xf3c43c89bd071e 0x16ac31d824d083e 0x239402c85b310ee 0x27202cc84b0b62)) (q (w 0x19d439480918306 0x244392409b8006 0x127404d80590ce2 0x2a4001806b000a) (w 0x6d402c4091801e 0x21c05680290046 0x16bc44480910c56 0x14007884b0b56))))) (q (q (q (q (w 0x16054800300d6 0x58c33880890e49 0x35434d40238116 0x9b43f187c7002e) (w 0x8c39987bb0cfe 0x2a40028095166e 0x2d2002c06b0006 0x384495821b05f2)) (q (w 0x40348265114a 0x2d410d82ea8047 0x14e40934059808a 0x50c54c829500b2) (w 0x1c400240598002 0x1d840278768800b 0x13e335871f0eca 0x204c05b828d0c71))) (q (q (w 0x1aec33d8425080a 0x2ec40da8c69106e 0x1c01882a3054a 0x22242f088170ac6) (w 0x16ac2d7856d103e 0x13c393824d1096 0x1d6a003c0950152 0x4a2018c6ab0132)) (q (w 0x15c1e38109004a 0x11f423c83cb08d2 0x212c04d85b310ee 0xc019800f0062) (w 0x2a410e843906b2 0x9600283b301a2 0x12f422486310a51 0x1d843b480e50026)))) (q (q (q (w 0x1aac335871f0eb6 0xecc06880a90006 0xa8a018c2d7000a 0x7cc4448c4701c2) (w 0x42d5826500a6 0x2a400180311096 0x9ac00283b301a2 0x9600780250c56)) (q (w 0x1a3c1f4803d027d 0x1da409e80d51592 0x1d74335871f0eb6 0xc61d980d10d56) (w 0xf1c234884b0475 0x1cc23088770b56 0xd7409685a31112 0x8144cd82a31306))) (q (q (w 0xc00482650056 0x46c39b403d80c2 0x1cac33387330e52 0x197a02bc2d70006) (w 0x131c596404d809a 0x2a8c25780cb078e 0x18401e802b06ba 0x15c02680098012)) (q (w 0x1c9c04a8b370062 0x34401280a90006 0xc616b80050766 0x2b24202828b10f9) (w 0x4f400f82470492 0x272444880210886 0x19fc3e386f30fc6 0x13c00386bf0e66)))))) (q (q (q (q (q (w 0x25400180310152 0x141d980d1004a 0x1374322400785ae 0x30c063401f8796) (w 0xc019807d0102 0x1400383b301a2 0x354025868e8043 0x1d6c010809511f2)) (q (w 0xecc06880070052 0x1da4335875d000a 0x1a6c02480b48043 0x1f1c0f880d505f2) (w 0x3a404e87e30f76 0x8401180950006 0x34400380290152 0xed2011c0050766))) (q (q (w 0x18405c811101c2 0x212c00685af008a 0x2a400180230cfe 0x1c1d980d10052) (w 0x442010c021000a 0xc0228061076a 0x1840b5802a8047 0x8ba012c001008a)) (q (w 0x49c2d18b37181a 0x8c070802f0546 0x254000800d04ca 0x2a40038003004a) (w 0x141d980d10042 0xecc06880288043 0x1600280070042 0x1d5c3b480510ec1)))) (q (q (q (w 0x8602a89c0800f 0x2d3c12681710261 0x1cdc39987250e5e 0x82012c71f0e52) (w 0x16342c8854d0aa2 0x8607a82d70006 0xa65d888b90f41 0x20c4448b9d0549)) (q (w 0xb1442588130b56 0x164a014c24d0052 0x2ec2018c765097a 0x204c4348033858a) (w 0x12606d8002807b 0x844269861d0175 0x21bc3d2808d057e 0x12e12680f5159e))) (q (q (w 0x137c43b854b00cd 0x1b542d982c1057e 0x13607a83131256 0x68c02480610ead) (w 0x13e002806903e6 0x9a41ed808f0c91 0x14607a89c11072 0x172c2f783490b35)) (q (w 0xd9c234827700b6 0x4fc0b984610d1e 0x156096843d0da2 0x2a8c25781c700b9) (w 0x15408f8205147a 0xd74028812d1106 0x1d5c03086d30032 0x25407a843d152e))))) (q (q (q (q (w 0x1274000800d009e 0x1d6c3b287690006 0xac0308af2809f 0x384083804912e2) (w 0x3c03481f3049a 0x14613280050006 0x1f3c37d80830095 0x25c447d82c515e6)) (q (w 0x3d40008265049a 0x1e74049809680ab 0x3d4001849d00aa 0x10ec4728a9a80ab) (w 0x270441c804d0ae2 0x47c06b812d0d3e 0x7941f0823308e2 0x23a430a865b0796))) (q (q (w 0x12c126807300ea 0x24c1ae87cf0df6 0x23ec16082bf058a 0x1540308009026e) (w 0x1274028809501ea 0x4132800d0006 0x3d403480948013 0x15cc126897101c2)) (q (w 0x413280090f76 0x412004c04f0006 0x9343958b4f006e 0x214400f40378e66) (w 0x2da40bf401f93f6 0x7e41e580dd043e 0x1cc4b982f911d2 0x203c04688e50842)))) (q (q (q (w 0x4dc00f85f90be6 0x1ccc126872b001a 0x14c04a803700c2 0x14c45580030e6e) (w 0x2600487290e3e 0x1d9200fc24d12e1 0x1b4a01bc1f30092 0x1d5c03081a312b6)) (q (w 0x7cc002875b006e 0x2bcc5ce806e806f 0x260a024c0030092 0x9e04180270066) (w 0x20143df857307d5 0x143c0f9800f0092 0x8dc01b8265052a 0x24001862b0072))) (q (q (w 0x1840a0802a801f 0x140f98237001e 0x2702007c0090c56 0x964138855104ee) (w 0x100c1a0839f0b46 0x16c4fd82a70032 0x9943698ac9084e 0x3403085e90bf2)) (q (w 0x10f40da80130002 0x1d6c3b48761000e 0xb5c00186d10eba 0x9c3ce400781ea) (w 0xc014800104ca 0x4bc100401381ea 0x23644e08421021e 0x842a885ab007e))))))) (q (q (q (q (q (w 0xb0415f85a31112 0x93403782a7007a 0x1bec3ef87e31762 0x3d400187cf0fb2) (w 0x56a010c00104ca 0x179c43b8ac903c6 0x25c42d1812d049a 0xb1421e89e51332)) (q (w 0x99407a80030042 0x401580190002 0x1bc3dd401980c2 0x2ae42b9800104ca) (w 0x25400380130032 0x1e0048003001e 0x25400180090049 0x47a007c00700a6))) (q (q (w 0xec09683511106 0x4e1f4802f12ee 0xc06680770841 0x205c10a87f28033) (w 0x6409681690ade 0x2cc0be84808033 0x5944aa81e9034a 0x8600280410006)) (q (w 0x37a009c0130031 0x8cc227802d01c6 0x87c0df4019800a 0x640aa8391006a) (w 0x4c070803b06a2 0x24bc02081d10042 0x313c15e83cb0c8a 0xc25e8819008e)))) (q (q (q (w 0x1cdc394862b000a 0x14c45580950e5e 0x4015800d0286 0x1c7c004873300c2) (w 0x7a003c00f000e 0xc03486bf01c2 0x58c35f40098d4e 0x3e21e80030d62)) (q (w 0x6cc40b899d096d 0x1afc425806f0b5e 0x3c03085c106ba 0x1a9c0018009012a) (w 0x1bc35f400984ca 0x99400486bb036a 0x1a9c0018001001a 0x1ad436180630d56))) (q (q (w 0x1ea003c071000e 0x17e4021847b0716 0x2612680650bae 0x3042007c0ff0769) (w 0xf6c00d875717d6 0x251c3248095010a 0x5240bd810301fe 0x1da43b2805f008a)) (q (w 0x14001875b0ec6 0x82a009c00d000e 0x10a00cc0050206 0x175c30e87b913e6) (w 0x2612680650012 0x19140b780e112e1 0x2403980790292 0x26126800104ca))))) (q (q (q (q (w 0x1e843928be113f5 0x219400487930c9a 0x4c002800302f6 0x660038019012a) (w 0x251c32b801d0629 0x1f1c34d879d02f6 0x5c00c80930f76 0x4c00281210006)) (q (w 0x3fc0424013800e 0x1402280130046 0x492006c00d000e 0x12007c061001e) (w 0x3a009c00702f6 0x3e0028003008a 0x1da43ab81b50061 0x4ea00bc71f0ec2))) (q (q (w 0x1fc00487a1173a 0x99404a815d01ee 0x219400b800100b2 0x251c006862b000e) (w 0x1c00780030026 0x4080806c8003 0x2c000c005000e 0x1619280008007)) (q (w 0x2003c3210001 0x5400040098022 0x3619180008017 0x38407a84370ee1) (w 0x1c8c0968469042e 0x1dd40388467110e 0x340008007000a 0x1db43ba83cf001f)))) (q (q (w 0x2400086af0bda 0x3409a800b0006 0x3409a4003800a 0x1c1e04005800a) (w 0x2001c00d0006 0xa000c0050d5e 0x800f0796 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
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
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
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
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  intro h55 h59 h61 h80 h95 h109 h117 h123 h125 h126 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577763 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1039,Z2117,Z3787⟩,⟨Z318,(R u18 Z1293 18),Z2499,Z3937⟩,⟨Z544,Z1512,Z2947,Z4018⟩,⟨(R (R (R u80 Z827 80) u96 96) u112 112),(R u98 Z1836 98),Z3496,(R Z4093 u117 117)⟩⟩,⟨⟨(R u1 Z100 1),(R u82 Z1109 82),Z2179,Z3848⟩,⟨Z345,(R (R Z1363 u31 31) u59 59),(R (R Z2615 u55 55) u59 59),Z3961⟩,⟨Z565,(R u98 (R u65 Z1689 65) 98),Z3091,Z4036⟩,⟨(R u82 Z902 82),(R u34 Z1917 34),Z3577,(R Z4112 u124 124)⟩⟩,⟨⟨Z172,(R (R Z1180 u95 95) u119 119),Z2231,Z3899⟩,⟨(R u1 Z423 1),Z1399,Z2665,Z3978⟩,⟨(R u109 Z653 109),Z1754,Z3319,Z4054⟩,⟨Z950,(R (R Z2005 u111 111) u119 119),Z3639,Z4142⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1233 u96 96) u120 120),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3920⟩,⟨Z512,(R u61 Z1457 61),(R Z2778 u62 62),Z3996⟩,⟨Z716,Z1794,Z3420,(R Z4073 u96 96)⟩,⟨(R u18 Z981 18),Z2044,Z3716,(R Z4162 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1063,(R u34 Z2131 34),Z3799⟩,⟨Z330,(R u18 Z1305 18),(R Z2539 u117 117),Z3943⟩,⟨Z548,(R u126 Z1535 126),(R (R Z2960 u123 123) u125 125),Z4022⟩,⟨(R u18 (R u1 Z836 1) 18),Z1850,Z3506,Z4097⟩⟩,⟨⟨(R u1 Z104 1),Z1126,(R (R Z2196 u47 47) u59 59),Z3860⟩,⟨Z349,Z1369,Z2623,Z3965⟩,⟨(R u80 Z610 80),(R u34 Z1723 34),(R (R Z3096 u59 59) u64 64),(R Z4041 u112 112)⟩,⟨(R u82 Z909 82),(R u98 Z1937 98),Z3613,Z4118⟩⟩,⟨⟨Z184,Z1187,Z2242,(R Z3903 u96 96)⟩,⟨(R u65 Z443 65),Z1404,(R (R Z2694 u120 120) u124 124),Z3983⟩,⟨Z658,Z1769,Z3327,Z4059⟩,⟨Z960,(R (R Z2010 u111 111) u119 119),Z3649,(R Z4146 u120 120)⟩⟩,⟨⟨(R u65 Z238 65),Z1262,Z2329,Z3924⟩,⟨Z522,Z1479,(R (R Z2880 u55 55) u64 64),Z4003⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u34 Z1800 34),Z3445,(R (R Z4077 u96 96) u124 124)⟩,⟨(R u82 Z997 82),Z2064,Z3724,(R u82 Z997 82)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u18 Z1081 18),(R u98 Z2148 98),Z3823⟩,⟨Z334,(R u82 Z1319 82),(R u34 (R u18 Z2560 18) 34),Z3948⟩,⟨Z555,(R (R (R Z1629 u16 16) u31 31) u64 64),Z2968,Z4027⟩,⟨(R u82 (R u65 Z862 65) 82),(R u109 Z1880 109),Z3542,Z4103⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1153 u31 31) u55 55),(R Z2218 u111 111),Z3864⟩,⟨(R Z378 u16 16),(R Z1388 u95 95),(R (R Z2642 u119 119) u123 123),Z3969⟩,⟨Z620,(R u98 Z1732 98),(R (R u61 (R Z3149 u45 45) 61) u62 62),(R Z4045 u117 117)⟩,⟨(R u82 (R Z916 u66 66) 82),Z1955,Z3617,(R Z4122 u124 124)⟩⟩,⟨⟨(R u1 Z200 1),Z1196,(R (R Z2272 u112 112) u124 124),(R Z3909 u112 112)⟩,⟨(R u65 Z450 65),Z1413,(R u61 Z2708 61),(R Z3987 u96 96)⟩,⟨(R u109 Z664 109),Z1779,Z3337,(R Z4063 u124 124)⟩,⟨Z964,Z2020,Z3683,(R Z4150 u124 124)⟩⟩,⟨⟨(R Z298 u66 66),Z1273,(R u126 (R u109 Z2361 109) 126),Z3928⟩,⟨Z529,(R (R Z1496 u95 95) u125 125),Z2912,(R Z4008 u117 117)⟩,⟨(R u80 Z751 80),(R u34 Z1811 34),Z3464,Z4082⟩,⟨(R u82 Z1007 82),Z2093,Z3760,(R u82 Z1007 82)⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1094 18),(R u98 Z2157 98),Z3830⟩,⟨Z341,(R u82 Z1329 82),(R u98 (R u82 Z2586 82) 98),(R Z3956 u117 117)⟩,⟨Z559,(R u34 (R u1 Z1663 1) 34),(R u126 Z2997 126),Z4031⟩,⟨(R u18 Z891 18),Z1905,Z3560,Z4108⟩⟩,⟨⟨(R u65 Z130 65),Z1161,Z2223,Z3875⟩,⟨(R u1 Z414 1),(R (R Z1392 u95 95) u123 123),(R (R Z2646 u119 119) u123 123),Z3974⟩,⟨(R Z643 u45 45),(R u98 Z1739 98),(R u126 Z3222 126),(R Z4050 u96 96)⟩,⟨Z940,(R (R Z1983 u47 47) u55 55),Z3632,(R (R Z4136 u112 112) u117 117)⟩⟩,⟨⟨(R u1 Z211 1),Z1202,(R u109 Z2309 109),Z3915⟩,⟨(R Z483 u2 2),(R (R Z1446 u96 96) u124 124),(R u61 Z2720 61),Z3992⟩,⟨Z679,Z1789,Z3359,(R Z4068 u96 96)⟩,⟨Z970,Z2028,Z3690,(R Z4156 u124 124)⟩⟩,⟨⟨Z310,Z1282,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3933⟩,⟨Z539,Z1500,Z2920,Z4012⟩,⟨(R u80 Z805 80),(R u98 Z1826 98),Z3489,Z4089⟩,⟨Z1021,(R u109 Z2103 109),Z3764,Z1021⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1051,(R u34 Z2122 34),Z3789⟩,⟨Z320,(R u18 Z1297 18),Z2512,(R Z3938 u124 124)⟩,⟨Z545,Z1514,Z2948,(R Z4019 u96 96)⟩,⟨(R (R (R u80 Z829 80) u96 96) u112 112),(R u98 Z1837 98),Z3498,(R Z4094 u117 117)⟩⟩,⟨⟨(R u1 Z101 1),(R u82 Z1113 82),(R (R Z2191 u47 47) u59 59),Z3849⟩,⟨Z346,(R (R Z1364 u31 31) u59 59),(R (R Z2616 u55 55) u59 59),Z3962⟩,⟨(R Z588 u16 16),(R u98 (R u65 Z1692 65) 98),(R (R Z3092 u59 59) u64 64),Z4037⟩,⟨(R u82 Z903 82),(R u34 Z1922 34),Z3578,(R Z4115 u112 112)⟩⟩,⟨⟨Z174,(R (R Z1181 u95 95) u119 119),Z2233,Z3900⟩,⟨(R u1 Z424 1),Z1400,Z2670,(R Z3979 u124 124)⟩,⟨(R u109 Z654 109),Z1763,Z3321,(R Z4056 u112 112)⟩,⟨Z951,(R Z2006 u111 111),Z3641,(R Z4143 u117 117)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1234 u96 96) u120 120),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3921⟩,⟨Z513,(R u61 Z1466 61),(R u126 Z2799 126),(R Z3999 u112 112)⟩,⟨Z722,Z1795,Z3434,(R (R Z4074 u96 96) u117 117)⟩,⟨(R u18 Z982 18),(R (R Z2061 u112 112) u120 120),Z3719,(R (R Z4163 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1072 u117 117),(R u34 Z2134 34),Z3800⟩,⟨Z331,(R u18 Z1306 18),Z2541,Z3944⟩,⟨Z550,(R u126 Z1536 126),(R (R Z2961 u123 123) u125 125),Z4023⟩,⟨(R u18 (R u1 Z838 1) 18),Z1852,Z3536,Z4098⟩⟩,⟨⟨(R u65 Z117 65),Z1129,Z2200,Z3861⟩,⟨Z352,Z1370,Z2624,(R Z3966 u96 96)⟩,⟨Z615,(R u34 (R Z1729 u2 2) 34),(R u63 (R u61 Z3135 61) 63),Z4042⟩,⟨(R u82 Z910 82),(R u98 Z1938 98),Z3614,(R Z4119 u117 117)⟩⟩,⟨⟨Z185,Z1190,Z2253,Z3905⟩,⟨(R u65 Z446 65),Z1406,(R (R Z2695 u120 120) u124 124),Z3984⟩,⟨(R u109 Z659 109),Z1770,Z3328,(R Z4060 u117 117)⟩,⟨Z961,Z2011,Z3651,Z4147⟩⟩,⟨⟨(R u65 Z239 65),Z1265,Z2342,(R Z3925 u96 96)⟩,⟨Z524,Z1481,(R (R Z2881 u55 55) u64 64),Z4004⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u34 Z1802 34),Z3452,Z4079⟩,⟨(R u82 Z998 82),Z2068,Z3745,(R u82 Z998 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u18 Z1083 18),(R u98 Z2151 98),Z3826⟩,⟨Z335,(R u82 Z1322 82),(R u34 (R u18 Z2561 18) 34),Z3949⟩,⟨Z556,(R (R (R Z1630 u16 16) u31 31) u64 64),Z2969,Z4028⟩,⟨(R u82 (R u65 Z864 65) 82),(R u109 Z1887 109),Z3543,(R Z4105 u112 112)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1154 u31 31) u55 55),(R (R Z2219 u111 111) u123 123),Z3866⟩,⟨Z402,(R (R Z1389 u95 95) u123 123),(R Z2643 u119 119),Z3970⟩,⟨Z621,(R u98 Z1735 98),(R u128 (R u126 Z3215 126) 128),(R Z4046 u120 120)⟩,⟨Z917,Z1958,Z3618,(R Z4133 u112 112)⟩⟩,⟨⟨(R u1 Z201 1),Z1197,(R (R Z2274 u112 112) u124 124),Z3912⟩,⟨(R u65 Z452 65),Z1423,(R u61 Z2709 61),(R Z3988 u96 96)⟩,⟨Z665,Z1780,Z3339,(R Z4065 u96 96)⟩,⟨Z965,Z2021,Z3684,(R Z4153 u117 117)⟩⟩,⟨⟨Z300,Z1274,(R u126 (R u109 Z2363 109) 126),Z3929⟩,⟨Z530,(R (R Z1497 u95 95) u125 125),(R u61 Z2917 61),(R Z4009 u120 120)⟩,⟨Z761,(R u34 Z1813 34),Z3465,(R Z4085 u112 112)⟩,⟨(R u82 Z1008 82),(R u109 Z2096 109),Z3761,(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u82 Z1103 82),(R u98 Z2160 98),Z3831⟩,⟨Z342,(R u82 Z1331 82),(R u98 (R u82 Z2587 82) 98),(R Z3957 u120 120)⟩,⟨Z560,(R u34 (R u1 Z1666 1) 34),(R u126 Z2998 126),(R Z4032 u124 124)⟩,⟨(R u18 Z894 18),(R u34 Z1910 34),Z3561,(R Z4109 u117 117)⟩⟩,⟨⟨Z139,(R Z1176 u95 95),Z2228,Z3881⟩,⟨(R u1 Z417 1),(R (R Z1393 u95 95) u123 123),Z2647,Z3975⟩,⟨Z647,(R u98 Z1742 98),(R u126 (R Z3228 u125 125) 126),Z4051⟩,⟨Z941,(R (R Z1984 u47 47) u55 55),Z3633,(R (R Z4137 u112 112) u120 120)⟩⟩,⟨⟨(R u1 Z213 1),Z1211,(R u109 Z2311 109),(R Z3916 u124 124)⟩,⟨(R Z484 u2 2),Z1447,Z2753,Z3993⟩,⟨Z690,Z1790,Z3395,(R (R Z4070 u96 96) u112 112)⟩,⟨(R u18 Z971 18),Z2031,Z3697,(R (R Z4158 u117 117) u120 120)⟩⟩,⟨⟨Z314,Z1285,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3934⟩,⟨Z541,Z1501,(R u61 Z2929 61),(R Z4013 u124 124)⟩,⟨(R u80 Z808 80),(R u98 Z1827 98),Z3491,Z4090⟩,⟨Z1023,Z2106,Z3773,Z1023⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1052,(R u34 Z2125 34),Z3792⟩,⟨Z328,(R u18 Z1299 18),Z2513,Z3940⟩,⟨Z546,(R Z1525 u62 62),Z2958,Z4020⟩,⟨Z830,(R u98 Z1839 98),Z3500,(R Z4095 u120 120)⟩⟩,⟨⟨(R u1 Z102 1),(R u82 Z1115 82),(R (R Z2193 u47 47) u59 59),Z3854⟩,⟨Z347,(R (R Z1366 u31 31) u59 59),(R (R Z2619 u55 55) u59 59),Z3963⟩,⟨(R Z590 u16 16),(R u98 (R u65 Z1694 65) 98),(R (R Z3093 u59 59) u64 64),Z4038⟩,⟨(R u82 Z906 82),(R u98 Z1932 98),Z3579,Z4116⟩⟩,⟨⟨Z175,Z1182,Z2235,Z3901⟩,⟨(R u1 Z426 1),Z1401,Z2671,Z3981⟩,⟨Z656,Z1764,Z3324,Z4057⟩,⟨Z952,(R (R Z2008 u111 111) u119 119),Z3642,(R Z4144 u117 117)⟩⟩,⟨⟨(R u65 Z233 65),Z1235,(R (R u109 Z2327 109) u125 125),Z3922⟩,⟨Z518,(R u61 Z1467 61),(R (R Z2802 u117 117) u120 120),(R Z4000 u112 112)⟩,⟨Z724,Z1796,Z3437,(R (R Z4075 u96 96) u120 120)⟩,⟨(R u18 Z983 18),(R (R Z2062 u112 112) u120 120),Z3721,(R Z4165 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1074 u117 117),(R u34 Z2137 34),Z3813⟩,⟨Z332,(R u18 Z1308 18),(R u34 (R u18 Z2551 18) 34),Z3945⟩,⟨Z551,Z1617,(R (R Z2964 u123 123) u125 125),(R Z4025 u112 112)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1868,Z3539,(R Z4099 u124 124)⟩⟩,⟨⟨(R u65 Z118 65),Z1135,Z2211,Z3862⟩,⟨Z353,Z1375,Z2636,Z3967⟩,⟨Z618,(R u98 Z1730 98),(R u63 (R u61 Z3137 61) 63),Z4043⟩,⟨(R u82 Z912 82),(R u98 Z1942 98),Z3615,(R Z4120 u120 120)⟩⟩,⟨⟨Z187,Z1191,Z2258,Z3906⟩,⟨(R u65 Z447 65),Z1407,(R (R Z2699 u120 120) u124 124),Z3985⟩,⟨(R u109 Z660 109),Z1777,Z3333,(R Z4061 u120 120)⟩,⟨Z962,Z2016,Z3670,Z4148⟩⟩,⟨⟨Z255,Z1267,Z2344,Z3926⟩,⟨Z525,Z1490,(R (R Z2883 u55 55) u64 64),Z4006⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u34 Z1803 34),Z3460,Z4080⟩,⟨(R u82 Z999 82),(R Z2089 u45 45),Z3756,(R u82 Z999 82)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u18 Z1087 18),(R u98 Z2152 98),Z3828⟩,⟨Z336,(R u82 Z1323 82),(R u98 (R u82 Z2577 82) 98),(R Z3952 u112 112)⟩,⟨Z557,(R (R (R Z1631 u16 16) u31 31) u64 64),Z2981,(R Z4029 u117 117)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u109 Z1893 109),Z3553,Z4106⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1155 u31 31) u55 55),(R (R Z2221 u111 111) u123 123),Z3868⟩,⟨Z406,(R (R Z1390 u95 95) u123 123),(R Z2644 u123 123),(R Z3972 u112 112)⟩,⟨Z630,(R u98 Z1736 98),(R u128 (R u126 Z3216 126) 128),Z4047⟩,⟨Z935,(R (R Z1979 u47 47) u55 55),Z3619,(R Z4134 u112 112)⟩⟩,⟨⟨(R u1 Z205 1),Z1199,(R (R Z2275 u112 112) u124 124),(R Z3913 u117 117)⟩,⟨Z471,Z1428,(R u61 Z2717 61),Z3990⟩,⟨Z671,Z1781,Z3341,(R Z4066 u96 96)⟩,⟨Z966,Z2025,Z3686,(R Z4154 u120 120)⟩⟩,⟨⟨Z308,Z1277,(R u126 (R u109 Z2365 109) 126),(R Z3931 u112 112)⟩,⟨Z531,(R Z1498 u125 125),(R u61 Z2918 61),(R Z4010 u120 120)⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1814 34),Z3467,(R Z4086 u112 112)⟩,⟨(R u82 Z1009 82),(R u109 Z2097 109),Z3762,(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u82 Z1107 82),(R u98 Z2161 98),Z3832⟩,⟨Z343,(R u82 Z1332 82),Z2594,Z3958⟩,⟨Z562,(R u34 (R u1 Z1668 1) 34),(R u126 Z3010 126),Z4034⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1911 34),Z3572,(R Z4110 u120 120)⟩⟩,⟨⟨(R Z164 u2 2),(R (R Z1177 u95 95) u119 119),Z2229,Z3895⟩,⟨(R u1 Z420 1),Z1394,Z2652,(R Z3976 u117 117)⟩,⟨(R u109 Z648 109),(R u98 (R Z1745 u66 66) 98),Z3317,Z4052⟩,⟨Z948,Z1985,Z3635,(R Z4138 u112 112)⟩⟩,⟨⟨(R u65 Z225 65),Z1214,(R u109 Z2320 109),Z3918⟩,⟨(R Z509 u66 66),(R u61 Z1454 61),Z2756,Z3994⟩,⟨(R Z692 u16 16),Z1791,Z3399,(R Z4071 u96 96)⟩,⟨(R u18 Z972 18),Z2034,Z3703,(R Z4159 u117 117)⟩⟩,⟨⟨Z315,Z1286,(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z3935 u117 117)⟩,⟨Z542,Z1502,(R u61 Z2931 61),(R Z4014 u124 124)⟩,⟨(R u80 Z814 80),(R u98 Z1828 98),Z3493,Z4091⟩,⟨Z1027,(R u109 Z2109 109),Z3774,Z1027⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1057,(R u34 Z2128 34),Z3794⟩,⟨Z329,(R u18 Z1303 18),(R Z2537 u117 117),Z3942⟩,⟨Z547,(R u126 Z1533 126),(R (R Z2959 u123 123) u125 125),Z4021⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1840 98),Z3505,(R Z4096 u120 120)⟩⟩,⟨⟨(R u1 Z103 1),(R u82 Z1119 82),(R (R Z2195 u47 47) u59 59),Z3858⟩,⟨Z348,(R (R Z1367 u31 31) u59 59),(R (R Z2620 u55 55) u59 59),Z3964⟩,⟨(R u80 Z608 80),(R u98 (R u65 Z1695 65) 98),(R (R Z3094 u59 59) u64 64),Z4039⟩,⟨(R u82 Z907 82),(R u98 Z1936 98),Z3602,Z4117⟩⟩,⟨⟨Z176,Z1184,Z2240,Z3902⟩,⟨(R u65 Z440 65),Z1403,Z2683,Z3982⟩,⟨(R u109 Z657 109),Z1768,Z3325,Z4058⟩,⟨Z953,(R (R Z2009 u111 111) u119 119),Z3644,(R Z4145 u120 120)⟩⟩,⟨⟨(R u65 Z237 65),Z1260,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3923⟩,⟨Z519,Z1478,Z2878,Z4002⟩,⟨Z735,Z1799,Z3439,(R Z4076 u96 96)⟩,⟨(R u18 Z985 18),(R (R Z2063 u112 112) u120 120),Z3722,(R u18 Z985 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1075 u117 117),(R u98 Z2145 98),Z3817⟩,⟨Z333,(R u82 Z1316 82),(R u34 (R u18 Z2557 18) 34),(R Z3946 u96 96)⟩,⟨Z554,(R (R Z1628 u31 31) u64 64),Z2965,Z4026⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1877 u45 45),Z3540,(R Z4100 u124 124)⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1151 u31 31) u55 55),(R (R Z2217 u111 111) u123 123),Z3863⟩,⟨(R Z377 u16 16),Z1381,(R (R Z2641 u119 119) u123 123),Z3968⟩,⟨Z619,(R u98 Z1731 98),(R u63 (R u61 Z3139 61) 63),Z4044⟩,⟨(R u82 Z914 82),(R u98 Z1943 98),Z3616,Z4121⟩⟩,⟨⟨Z194,Z1192,(R (R Z2270 u112 112) u124 124),Z3907⟩,⟨(R u65 Z449 65),Z1412,(R u61 Z2705 61),Z3986⟩,⟨(R u109 Z663 109),Z1778,Z3335,Z4062⟩,⟨Z963,Z2019,Z3680,(R Z4149 u124 124)⟩⟩,⟨⟨(R Z296 u66 66),Z1268,(R (R Z2354 u45 45) u62 62),Z3927⟩,⟨Z528,(R (R Z1495 u95 95) u125 125),(R (R Z2884 u55 55) u64 64),(R Z4007 u117 117)⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z1810 34),Z3463,Z4081⟩,⟨(R u82 Z1000 82),(R u109 Z2091 109),Z3758,(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u18 Z1089 18),(R u98 Z2154 98),Z3829⟩,⟨Z340,(R u82 Z1325 82),(R u98 (R u82 Z2583 82) 98),Z3955⟩,⟨Z558,Z1659,(R Z2990 u62 62),(R Z4030 u120 120)⟩,⟨(R u18 Z887 18),(R Z1901 u117 117),Z3559,Z4107⟩⟩,⟨⟨(R u65 Z129 65),Z1158,(R (R Z2222 u111 111) u123 123),Z3872⟩,⟨(R u1 Z411 1),(R Z1391 u123 123),(R (R Z2645 u119 119) u123 123),Z3973⟩,⟨Z632,(R u98 Z1737 98),(R u128 (R u126 Z3219 126) 128),(R Z4048 u124 124)⟩,⟨Z938,(R (R Z1982 u47 47) u55 55),Z3620,(R Z4135 u112 112)⟩⟩,⟨⟨(R u1 Z207 1),Z1200,(R u109 Z2307 109),(R Z3914 u120 120)⟩,⟨Z472,(R (R Z1442 u96 96) u124 124),(R u61 Z2718 61),Z3991⟩,⟨Z677,Z1782,Z3352,(R Z4067 u96 96)⟩,⟨Z967,Z2026,Z3688,Z4155⟩⟩,⟨⟨Z309,Z1280,(R (R Z2456 u47 47) u64 64),Z3932⟩,⟨Z532,(R (R Z1499 u95 95) u125 125),(R u61 Z2919 61),Z4011⟩,⟨(R u80 Z804 80),(R u34 Z1815 34),Z3488,Z4088⟩,⟨(R u82 Z1011 82),(R u109 Z2102 109),Z3763,(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1108 82),Z2170,Z3847⟩,⟨Z344,Z1341,Z2604,(R Z3959 u124 124)⟩,⟨Z564,(R u34 (R u1 Z1669 1) 34),(R Z3015 u124 124),(R Z4035 u96 96)⟩,⟨(R u82 Z901 82),(R u34 Z1916 34),Z3575,Z4111⟩⟩,⟨⟨(R Z165 u2 2),(R (R Z1179 u95 95) u119 119),Z2230,Z3896⟩,⟨(R u1 Z421 1),Z1395,Z2664,(R Z3977 u120 120)⟩,⟨(R u109 Z651 109),Z1746,Z3318,Z4053⟩,⟨Z949,Z1997,Z3637,(R (R Z4139 u112 112) u124 124)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1232 u96 96) u120 120),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3919⟩,⟨(R Z510 u66 66),(R u61 Z1456 61),Z2757,Z3995⟩,⟨(R u80 Z698 80),Z1792,Z3417,(R Z4072 u96 96)⟩,⟨(R u18 Z973 18),Z2041,Z3706,(R (R Z4160 u117 117) u124 124)⟩⟩,⟨⟨Z317,(R u18 Z1290 18),Z2488,(R Z3936 u120 120)⟩,⟨Z543,Z1503,Z2946,Z4017⟩,⟨(R (R (R u80 Z826 80) u96 96) u112 112),(R u98 Z1829 98),Z3495,Z4092⟩,⟨Z1038,Z2114,Z3784,Z1038⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
