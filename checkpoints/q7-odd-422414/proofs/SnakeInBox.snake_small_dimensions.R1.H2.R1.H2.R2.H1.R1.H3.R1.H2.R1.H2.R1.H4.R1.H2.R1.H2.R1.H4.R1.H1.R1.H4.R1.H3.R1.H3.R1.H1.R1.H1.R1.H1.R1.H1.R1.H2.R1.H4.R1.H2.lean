import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2242575 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 119857371365406) (lf 548875) (lf 548875)) (lf 58827831861259) (lf 15906480331) (lf 2039929)) (node (node (lf 96217938927759) (lf 126456320278586) (lf 96217938927759) (lf 96217938927759)) (lf 133603213631667) (lf 1745045) (lf 3482023)) (node (node (lf 7895918115861830975622) (lf 136355683172466) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 101717107875993) (lf 1859683) (lf 3342675)) (node (lf 87421510402190) (lf 4228309023) (lf 68727060930637) (lf 85771570872336))) (node (node (node (lf 10134610055) (lf 13825761358) (lf 10134610055) (lf 10134610055)) (lf 1417357) (lf 114912858300615) (lf 2072795)) (node (node (lf 9731956877) (lf 13825065027) (lf 9731956877) (lf 9731956877)) (lf 12685090997) (lf 2040021) (lf 3162407)) (node (lf 32437673615379) (lf 11584834534455803985946) (lf 57731273252903) (lf 3424615)) (node (lf 1368227) (lf 56630151028807) (lf 7449927759) (lf 136349106503696))) (node (node (node (lf 2885902347) (lf 100067235512366) (lf 2885902347) (lf 2885902347)) (lf 96218677297294) (lf 14027448521) (lf 14020102025498824769596)) (node (node (lf 10403111059) (lf 136353267253326) (lf 10403111059) (lf 10403111059)) (lf 93696104730989123407757334) (lf 12765570287955624935450) (lf 3473719)) (node (lf 102815008776331) (lf 68723570860085) (lf 62129454243913) (lf 3482023)) (node (lf 30239724199943) (lf 14027399367) (lf 13651122103080490647634) (lf 128653061865496))) (node (node (node (lf 95118293082253) (lf 12214362166) (lf 95118293082253) (lf 95118293082253)) (lf 16174817425) (lf 118211795902611) (lf 778303)) (node (node (lf 30238650327059) (lf 15435874405) (lf 30238650327059) (lf 30238650327059)) (lf 35737953558553) (lf 14832853197) (lf 3547567)) (node (lf 990895282651873420) (lf 139101174472877) (lf 1925227) (lf 3187075)) (node (lf 3825541159) (lf 129206509478091) (lf 64329148440629) (lf 10469810204)))) (node (node (node (node (lf 1335431) (lf 131951999451166) (lf 1335431) (lf 1335431)) (lf 102816082649227) (lf 14027432077) (lf 66528306077753)) (node (node (lf 113810124955787) (lf 136351925076026) (lf 113810124955787) (lf 113810124955787)) (lf 8929043885775664726162) (lf 14430134423) (lf 3227925)) (node (lf 10330428896601853558792) (lf 136902151184565) (lf 106994141370980030466244642) (lf 3473755)) (node (lf 2080579601) (lf 12953559225) (lf 132507057873101) (lf 95667175669776))) (node (node (node (lf 13355901063) (lf 1335397) (lf 13355901063) (lf 13355901063)) (lf 1433647) (lf 114363102478534) (lf 1990843)) (node (node (lf 14026940557) (lf 15435874371) (lf 14026940557) (lf 14026940557)) (lf 16443220149) (lf 2039961) (lf 3309867)) (node (lf 50031738707979) (lf 12685107371) (lf 108203214782563297027211302) (lf 3391851)) (node (lf 10773348927599370633250) (lf 118211393167559) (lf 62129722695761) (lf 10200834072))) (node (node (node (lf 10403029131) (lf 113261375242286) (lf 10403029131) (lf 10403029131)) (lf 12953444521) (lf 16174948557) (lf 16980353213)) (node (node (lf 14161240211) (lf 15436791910) (lf 14161240211) (lf 14161240211)) (lf 101717107859607) (lf 121510733373595) (lf 3359035)) (node (lf 6862900449933387776138) (lf 68723839311917) (lf 57731273269289) (lf 3424627)) (node (lf 127005338443943) (lf 1712329) (lf 16443662563) (lf 138548666662936))) (node (node (node (lf 25839664226315) (lf 12214640694) (lf 25839664226315) (lf 25839664226315)) (lf 32439284441139) (lf 1089990970954121427) (lf 8658067521)) (node (node (lf 87421443301511) (lf 128658296356966) (lf 87421443301511) (lf 87421443301511)) (lf 66524279136281) (lf 121510733389981) (lf 3293509)) (node (lf 2080595983) (lf 7084401006900703232156) (lf 13355938164705535475754) (lf 3416479)) (node (lf 11342766217) (lf 129207314800843) (lf 139104933028083) (lf 133051376877596)))) (node (node (node (node (lf 89070240874630) (lf 11677319203) (lf 89070240874630) (lf 89070240874630)) (lf 8633859947400709554314) (lf 44535523139599) (lf 13872528070710259417144)) (node (node (lf 113811198697607) (lf 14362869824) (lf 113811198697607) (lf 113811198697607)) (lf 3825639475) (lf 16711868629) (lf 3473695)) (node (lf 12416393365) (lf 9150418326558640242840) (lf 133056612294818) (lf 3318163)) (node (lf 4362313753) (lf 680003) (lf 1135039063399170220) (lf 9664225296))) (node (node (node (lf 84122371432583) (lf 15704809578) (lf 84122371432583) (lf 84122371432583)) (lf 61026049810447) (lf 113813011087502) (lf 1135040162709586106)) (node (node (lf 3422740499) (lf 16643981379) (lf 3422740499) (lf 3422740499)) (lf 65424767508531) (lf 52233044189259) (lf 3457327)) (node (lf 120407194837147) (lf 12550824091) (lf 127558852821190) (lf 3178861)) (node (lf 1417385) (lf 127008023109831) (lf 13577380161132323209296) (lf 102264782405656))) (node (node (node (lf 11476885643) (lf 126455514972206) (lf 11476885643) (lf 11476885643)) (lf 16174817455) (lf 16174948497) (lf 1056879)) (node (node (lf 86321931657363) (lf 16644751480) (lf 86321931657363) (lf 86321931657363)) (lf 101167352135830) (lf 990912328639266970) (lf 3506491)) (node (lf 8043618172539877081226) (lf 106115557187757) (lf 132506789404873) (lf 3342709)) (node (lf 127005875364007) (lf 15638012041) (lf 16309182643) (lf 95667980976156))) (node (node (node (lf 25840603750411) (lf 133053121708086) (lf 25840603750411) (lf 25840603750411)) (lf 63225878470707) (lf 1089990970954113170) (lf 3162371)) (node (node (lf 118209782161559) (lf 138553901154406) (lf 118209782161559) (lf 118209782161559)) (lf 66524279021593) (lf 14832738461) (lf 3244363)) (node (lf 52228882882575) (lf 4362592315) (lf 15772442827) (lf 3359103)) (node (lf 1908905) (lf 1053962173263995018) (lf 1135041812513849524) (lf 10940039198)))) (node (node (node (node (lf 4765048839) (lf 12482723875) (lf 4765048839) (lf 4765048839)) (lf 7315234859) (lf 100949364644900102929465414) (lf 16712016057)) (node (node (lf 7600842263877932630150) (lf 131954281152576) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 7852236853) (lf 1761433) (lf 3195173)) (node (lf 50029859676187) (lf 33539064422427) (lf 958565) (lf 3309923)) (node (lf 319523) (lf 1745097) (lf 7584210991) (lf 126453501706256))) (node (node (node (lf 900812294652559497) (lf 16241680498) (lf 900812294652559497) (lf 900812294652559497)) (lf 91277957943849737030778894) (lf 62127843418129) (lf 68727329235005)) (node (node (lf 5570453523) (lf 126457662455886) (lf 5570453523) (lf 5570453523)) (lf 65424633258007) (lf 52232909905947) (lf 3277107)) (node (lf 120407060603019) (lf 35738222026805) (lf 127558852591782) (lf 3375473)) (node (lf 1368103) (lf 963883583378350214) (lf 132506990739664) (lf 14362542104))) (node (node (node (lf 86321394720907) (lf 136351119769646) (lf 86321394720907) (lf 86321394720907)) (lf 16174653585) (lf 63228026183699) (lf 974943)) (node (node (lf 954862087519248530) (lf 131956025983066) (lf 954862087519248530) (lf 954862087519248530)) (lf 35737953558581) (lf 68725718556701) (lf 3408193)) (node (lf 121508719730837) (lf 103916399599773) (lf 136905372803241) (lf 3424633)) (node (lf 8486285992611741450374) (lf 50033081278475) (lf 68727597867123) (lf 10469531676))) (node (node (node (lf 96216999387275) (lf 12482797626) (lf 96216999387275) (lf 96216999387275)) (lf 100617462112403) (lf 1745107) (lf 3326211)) (node (node (lf 100615985488007) (lf 138554169589866) (lf 100615985488007) (lf 100615985488007)) (lf 136901614297269) (lf 6376087583) (lf 3490127)) (node (lf 87421510402190) (lf 4228341815) (lf 68727060930667) (lf 3473791)) (node (lf 32438747504683) (lf 7315529805) (lf 8121147447) (lf 105563719991326))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10604027934) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 90067113590792198824411146) (lf 13758980237) (lf 66528440393833)) (node (node (lf 113810124972175) (lf 128655343566906) (lf 113810124972175) (lf 113810124972175)) (lf 133602945163411) (lf 16443482325) (lf 3514795)) (node (node (lf 7896026202252887867526) (lf 138554706460786) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 136901614297257) (lf 63229100089443) (lf 3359067)) (node (lf 2080612377) (lf 4228243487) (lf 68727060930605) (lf 86871082516496))) (node (node (node (lf 11208351879) (lf 1753123) (lf 11208351879) (lf 11208351879)) (lf 1941677) (lf 114912858300559) (lf 2072763)) (node (node (lf 114908697059469) (lf 1753155) (lf 114908697059469) (lf 114908697059469)) (lf 12416622741) (lf 1745049) (lf 3326247)) (node (lf 32437673615371) (lf 11584834533905444192282) (lf 108203214782563847118798918) (lf 3457383)) (node (lf 1400995) (lf 56630151012359) (lf 7449927727) (lf 138548129792016))) (node (node (node (lf 5033385995) (lf 102266258800686) (lf 5033385995) (lf 5033385995)) (lf 12953444525) (lf 132505178595529) (lf 14020102025498287898684)) (node (node (lf 12013723795) (lf 138552290541646) (lf 12013723795) (lf 12013723795)) (lf 93696104730988573316399126) (lf 12765570287405265141786) (lf 3506487)) (node (lf 120407194820747) (lf 68723570860077) (lf 62129454243881) (lf 3539313)) (node (lf 56628540203047) (lf 1646791) (lf 13651122103080490647602) (lf 131951596797976))) (node (node (node (lf 918828891648401546) (lf 113261912113206) (lf 918828891648401546) (lf 918828891648401546)) (lf 1080959579624636560) (lf 133605361377491) (lf 14093888997944969642046)) (node (node (lf 30238650327047) (lf 15704342629) (lf 30238650327047) (lf 30238650327047)) (lf 66524816023607) (lf 16980353243) (lf 3178821)) (node (lf 990895282651824268) (lf 139101174472861) (lf 61030211084331) (lf 3219847)) (node (lf 7046897705) (lf 113813212455051) (lf 68727597867093) (lf 126454307012636)))) (node (node (node (node (lf 1204363) (lf 133051511095326) (lf 1204363) (lf 1204363)) (lf 129205167055019) (lf 15906611405) (lf 13872528070710259515496)) (node (node (lf 113811198697611) (lf 138550948364346) (lf 113811198697611) (lf 113811198697611)) (lf 8929061900174174208146) (lf 14430036119) (lf 3522841)) (node (lf 10268893333) (lf 106115288604825) (lf 133606435250403) (lf 3490139)) (node (lf 4362330137) (lf 12953551032) (lf 139104396091597) (lf 100065222246416))) (node (node (node (lf 13356032135) (lf 15435874339) (lf 13356032135) (lf 13356032135)) (lf 34637770743847) (lf 936862535504150670) (lf 1925339)) (node (node (lf 936828446616682632) (lf 15704342595) (lf 936828446616682632) (lf 936828446616682632)) (lf 9002857885867424759956) (lf 1117010369560772760) (lf 3359023)) (node (lf 87421711769747) (lf 12685107355) (lf 128108608643271) (lf 3457387)) (node (lf 1384611) (lf 127007486189767) (lf 111225898279995991999184976) (lf 10939990040))) (node (node (node (lf 10403045515) (lf 14362722350) (lf 10403045515) (lf 10403045515)) (lf 11745435793) (lf 14027432081) (lf 139104664395965)) (node (node (lf 14161436819) (lf 15705227370) (lf 14161436819) (lf 14161436819)) (lf 100617327796375) (lf 14832853147) (lf 3391803)) (node (lf 8043618172539944263826) (lf 68723839311901) (lf 66528037642313) (lf 3473779)) (node (lf 100616656707719) (lf 15638077641) (lf 134706483716275) (lf 86871887822876))) (node (node (node (lf 25840603766799) (lf 126456051843126) (lf 25840603766799) (lf 25840603766799)) (lf 63225610018867) (lf 981902380739747986) (lf 8658034801)) (node (node (lf 100615985504407) (lf 131956831289446) (lf 100615985504407) (lf 100615985504407)) (lf 66524816023605) (lf 16980353237) (lf 3342661)) (node (lf 2080563215) (lf 9298023808194401697948) (lf 13355938164705535279146) (lf 3441021)) (node (lf 15637749927) (lf 120410416439435) (lf 136905641320629) (lf 136349911810076)))) (node (node (node (node (lf 1105927) (lf 11678277678) (lf 1105927) (lf 1105927)) (lf 8633913990596238000266) (lf 52232104534087) (lf 13872528070710125199416)) (node (node (lf 113811198828687) (lf 119859653066816) (lf 113811198828687) (lf 113811198828687)) (lf 4094074931) (lf 14430150809) (lf 3490079)) (node (lf 828746454143238280) (lf 9150449853405299277976) (lf 827491) (lf 3514795)) (node (lf 4362313745) (lf 811075) (lf 7584211051) (lf 113259361976336))) (node (node (node (lf 92919001325703) (lf 16107044899) (lf 92919001325703) (lf 92919001325703)) (lf 11142328850567594852390) (lf 1712209) (lf 2072701)) (node (node (lf 5570224147) (lf 16912449603) (lf 5570224147) (lf 5570224147)) (lf 65424767508519) (lf 52233044189211) (lf 3506479)) (node (lf 102814874558611) (lf 12550758555) (lf 127558852821158) (lf 3244397)) (node (lf 1482921) (lf 118211393151111) (lf 16175177961) (lf 105563317338136))) (node (node (node (lf 13624369291) (lf 128654538260526) (lf 13624369291) (lf 13624369291)) (lf 16174669969) (lf 8855378520966094717072) (lf 1056863)) (node (node (lf 99516339626131) (lf 16913186940) (lf 99516339626131) (lf 99516339626131)) (lf 101167352037526) (lf 1810525) (lf 3522875)) (node (lf 1286173) (lf 106115557187741) (lf 136904835915977) (lf 3252619)) (node (lf 127005338427527) (lf 1663051) (lf 133605898215603) (lf 100066027552796))) (node (node (node (lf 25840603750407) (lf 136351656640566) (lf 25840603750407) (lf 25840603750407)) (lf 92484965266054652776169490) (lf 1744981) (lf 3187075)) (node (node (lf 100615985488019) (lf 131957099724906) (lf 100615985488019) (lf 100615985488019)) (lf 94298575369917379513745432) (lf 16980353181) (lf 3359055)) (node (lf 86441664369572064459407374) (lf 4362592311) (lf 129207851638955) (lf 3383707)) (node (lf 15637881001) (lf 1679437) (lf 1135043461982617780) (lf 95668115193886)))) (node (node (node (node (lf 9597689991) (lf 12483584058) (lf 9597689991) (lf 9597689991)) (lf 7315365933) (lf 100949364644900102929465358) (lf 136905574121656)) (node (node (lf 7600842271574514024582) (lf 133053792796736) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 12416622771) (lf 16711868617) (lf 3227941)) (node (lf 50029725442067) (lf 34638576050203) (lf 1892455) (lf 3342691)) (node (lf 352291) (lf 1745101) (lf 7449960551) (lf 128652524994576))) (node (node (node (lf 1138699) (lf 16643981347) (lf 1138699) (lf 1138699)) (lf 11745452199) (lf 14027448525) (lf 68726792364093)) (node (node (lf 10134659219) (lf 128656685744206) (lf 10134659219) (lf 10134659219)) (lf 65424633159703) (lf 50033349713947) (lf 3359031)) (node (lf 120409073885339) (lf 35738222026797) (lf 127008761233574) (lf 3408241)) (node (lf 30239724216359) (lf 1035941177416278150) (lf 1990771) (lf 119856968712216))) (node (node (node (lf 112709673787531) (lf 138550143057966) (lf 112709673787531) (lf 112709673787531)) (lf 12953395345) (lf 12470404363979179180050) (lf 974911)) (node (node (lf 1237015) (lf 133055537627226) (lf 1237015) (lf 1237015)) (lf 31339772813337) (lf 68725718491165) (lf 3440961)) (node (lf 846763051944411276) (lf 106115557138589) (lf 1080992019110232232) (lf 3449251)) (node (lf 8486322021408760414342) (lf 58829979607051) (lf 66528306159701) (lf 113260167282716))) (node (node (node (lf 113809185431691) (lf 113262180548666) (lf 113809185431691) (lf 113809185431691)) (lf 133602945179827) (lf 14832804051) (lf 3350935)) (node (node (lf 118208171532423) (lf 133057014022256) (lf 118208171532423) (lf 118208171532423)) (lf 106115288719529) (lf 6375989279) (lf 3539279)) (node (lf 10671571094) (lf 4228341807) (lf 62129722712141) (lf 3506559)) (node (lf 58827831877675) (lf 7315628109) (lf 7986896999) (lf 10603749406))))) (node (node (node (node (node (lf 1138823) (lf 126454441230366) (lf 1138823) (lf 1138823)) (lf 102816082665643) (lf 14832771277) (lf 66528440393785)) (node (node (lf 113811198713999) (lf 131953878499386) (lf 113811198713999) (lf 113811198713999)) (lf 6863008549520194945170) (lf 14832803989) (lf 3547567)) (node (node (lf 1253401) (lf 138555109113976) (lf 1253401) (lf 1253401)) (lf 136901614297241) (lf 106993846205060452603936802) (lf 3391835)) (node (lf 2080612369) (lf 1581121) (lf 110016382146554406048989228) (lf 9663963152))) (node (node (node (lf 13355835527) (lf 1753251) (lf 13355835527) (lf 13355835527)) (lf 12684992653) (lf 114912858267791) (lf 1990891)) (node (node (lf 9731956873) (lf 14630469699) (lf 9731956873) (lf 9731956873)) (lf 16443187381) (lf 2040009) (lf 3162411)) (node (lf 50031738740763) (lf 103916399648923) (lf 108203214782563847118798886) (lf 3506535)) (node (lf 1466531) (lf 12027628456416746422278) (lf 7449731119) (lf 85772107743256))) (node (node (node (lf 5033517067) (lf 105564793733166) (lf 5033517067) (lf 5033517067)) (lf 11745468561) (lf 16174948559) (lf 16980549821)) (node (node (lf 14161207443) (lf 14631485530) (lf 14161207443) (lf 14161207443)) (lf 101717107957927) (lf 121510733439131) (lf 3522871)) (node (lf 120409073901723) (lf 68723570860061) (lf 66527500755017) (lf 3359091)) (node (lf 88859811120682653817520134) (lf 15638012103) (lf 13651122103080490516530) (lf 133051108442136))) (node (node (node (lf 918828892453732493) (lf 14362787894) (lf 918828892453732493) (lf 918828892453732493)) (lf 1080969475229286544) (lf 120410953375891) (lf 8658067577)) (node (node (lf 87421443301523) (lf 16241279077) (lf 87421443301523) (lf 87421443301523)) (lf 31339772715033) (lf 14832853149) (lf 3195205)) (node (lf 1302559) (lf 139100905971869) (lf 59930564976683) (lf 3375485)) (node (lf 1384615) (lf 120410282221707) (lf 68727597867061) (lf 128653330300956)))) (node (node (node (node (lf 1335435) (lf 136350046027806) (lf 1335435) (lf 1335435)) (lf 129204361715851) (lf 14832738445) (lf 113643749955258445950943288)) (node (node (lf 96217938911367) (lf 12885450816) (lf 96217938911367) (lf 96217938911367)) (lf 8929061901273685835922) (lf 118211594469526) (lf 3408159)) (node (lf 10268893321) (lf 136902151184553) (lf 128658297348258) (lf 3539291)) (node (lf 4362330129) (lf 581699) (lf 1080994218401956012) (lf 102264245534736))) (node (node (node (lf 7305658333200028598407) (lf 15436374118) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 25841409253391) (lf 114363102478478) (lf 1925307)) (node (node (lf 1204243) (lf 16107044931) (lf 1204243) (lf 1204243)) (lf 1499191) (lf 1794139) (lf 3408175)) (node (lf 87421711769739) (lf 102816351084699) (lf 128108608413863) (lf 3506539)) (node (lf 1417379) (lf 113812943986823) (lf 13577380161132323242088) (lf 95667712540696))) (node (node (node (lf 11476787339) (lf 119858445107246) (lf 11476787339) (lf 11476787339)) (lf 16174669993) (lf 16174948553) (lf 1139544861982818492)) (node (node (lf 7748434236364146507923) (lf 16107880560) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 828762948696850582) (lf 120410684874907) (lf 3440955)) (node (lf 8043618172539944263818) (lf 68723570745373) (lf 66528037642281) (lf 3506547)) (node (lf 127005875314855) (lf 1908937) (lf 16309313747) (lf 10469269532))) (node (node (node (lf 43432789811215) (lf 128655075131446) (lf 43432789811215) (lf 43432789811215)) (lf 63225878454323) (lf 1089988771796639890) (lf 8658034753)) (node (node (lf 118208171548823) (lf 133056342933606) (lf 118208171548823) (lf 118208171548823)) (lf 66524279119897) (lf 14832803997) (lf 3211591)) (node (lf 17044242358287) (lf 9298023808194401632412) (lf 13355938164155175485482) (lf 3473789)) (node (lf 1515689) (lf 129206509461643) (lf 139104933028021) (lf 138548935098396)))) (node (node (node (node (lf 1543626759) (lf 12214255651) (lf 1543626759) (lf 1543626759)) (lf 1417261) (lf 61028197556239) (lf 16712114409)) (node (node (lf 6420178585566483398790) (lf 126456722931776) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 4094107701) (lf 1761481) (lf 3522847)) (node (lf 1269787) (lf 1531963) (lf 860261) (lf 3162467)) (node (lf 4362280977) (lf 11953940565911115726914) (lf 7584211047) (lf 14362476560))) (node (node (node (lf 900812294115631238) (lf 16107462768) (lf 900812294115631238) (lf 900812294115631238)) (lf 11142328850567594852366) (lf 62127843434573) (lf 70926889558077)) (node (node (lf 3422773267) (lf 14362984526) (lf 3422773267) (lf 3422773267)) (lf 30239992635415) (lf 51133398278219) (lf 3522863)) (node (lf 120407060603027) (lf 846779546229620890) (lf 1044962122311188646) (lf 3309933)) (node (lf 1482925) (lf 127007486173319) (lf 16175177937) (lf 10201096216))) (node (node (node (lf 13624500363) (lf 131953073193006) (lf 13624500363) (lf 13624500363)) (lf 12953428113) (lf 1728595) (lf 1056831)) (node (node (lf 99516339658901) (lf 126458467762266) (lf 99516339658901) (lf 99516339658901)) (lf 100617260679318) (lf 68725718605909) (lf 3350935)) (node (lf 103914386186389) (lf 139101174472891) (lf 136904835915945) (lf 3375481)) (node (lf 127005875298439) (lf 50033081294923) (lf 1099011914909499570) (lf 102265050841116))) (node (node (node (lf 43433863667727) (lf 138550679928886) (lf 43433863667727) (lf 43433863667727)) (lf 92487031301390908245950482) (lf 6241820755) (lf 3195139)) (node (node (lf 118208171532435) (lf 133056611369066) (lf 118208171532435) (lf 118208171532435)) (lf 106115288719541) (lf 9298154428528259072156) (lf 3408207)) (node (lf 87421577519247) (lf 4362592303) (lf 1062978719843958954) (lf 3408255)) (node (lf 15637749897) (lf 5436448843) (lf 8121147507) (lf 100066161770526)))) (node (node (node (node (lf 11208302727) (lf 12886237248) (lf 11208302727) (lf 11208302727)) (lf 1417387) (lf 100949364644900102929432590) (lf 2072819)) (node (node (lf 1187857) (lf 136352327729216) (lf 1187857) (lf 1187857)) (lf 12685058227) (lf 14430052505) (lf 3309861)) (node (lf 50029725442059) (lf 11584834534455804051498) (lf 65427989127267) (lf 3359079)) (node (lf 417827) (lf 14228750536) (lf 7449960527) (lf 131951059927056))) (node (node (node (lf 1812062219) (lf 16644333688) (lf 1812062219) (lf 1812062219)) (lf 11745452175) (lf 132505178595533) (lf 14020102025498824900700)) (node (node (lf 10403094675) (lf 131955220676686) (lf 10403094675) (lf 10403094675)) (lf 93696104730989123407855654) (lf 12765570287955625001034) (lf 3408183)) (node (lf 102815008776339) (lf 35738222026781) (lf 1908841) (lf 3441009)) (node (lf 30239321546759) (lf 1035945575462789254) (lf 64329148555347) (lf 10201374744))) (node (node (node (lf 95118293049483) (lf 102266795671606) (lf 95118293049483) (lf 95118293049483)) (lf 16174817449) (lf 120410953392339) (lf 909407)) (node (node (lf 30238247673875) (lf 136354072559706) (lf 30238247673875) (lf 30238247673875)) (lf 66524279136309) (lf 12839352759550854397980) (lf 3473729)) (node (lf 990878240020267148) (lf 139101174472885) (lf 1117020816129196200) (lf 3473785)) (node (lf 8486322024707295297670) (lf 99739700883462732043010058) (lf 66528306159669) (lf 14362574876))) (node (node (node (lf 87420906365063) (lf 14362820666) (lf 87420906365063) (lf 87420906365063)) (lf 102816485367955) (lf 1810645) (lf 3416479)) (node (node (lf 118209782210711) (lf 136355548954736) (lf 118209782210711) (lf 118209782210711)) (lf 106115288719513) (lf 1810641) (lf 3162451)) (node (lf 10671571086) (lf 4228341791) (lf 62129722712109) (lf 3539327)) (node (lf 32438747488267) (lf 14027432139) (lf 7986896951) (lf 113260301500446))))) (node (node (node (node (node (lf 1204359) (lf 128653464518686) (lf 1204359) (lf 1204359)) (lf 129204361732267) (lf 15906513101) (lf 66528440295481)) (node (node (lf 96217938911371) (lf 133053390143546) (lf 96217938911371) (lf 96217938911371)) (lf 8929061901273753084066) (lf 14430134471) (lf 3383707)) (node (lf 3825410071) (lf 106115288703129) (lf 106994141352965631956762658) (lf 3440987)) (node (lf 4362330141) (lf 11806492703664705601592) (lf 139104396091627) (lf 10939924496))) (node (node (node (lf 11208417415) (lf 14631067738) (lf 11208417415) (lf 11208417415)) (lf 15906218125) (lf 113813078204559) (lf 1990875)) (node (node (lf 14026940559) (lf 827459) (lf 14026940559) (lf 14026940559)) (lf 12685058197) (lf 1646745) (lf 3244331)) (node (lf 50031738707987) (lf 12685107379) (lf 108203214782563847118569510) (lf 3359083)) (node (lf 1859747) (lf 12027736542807803314182) (lf 1974385) (lf 86871619387416))) (node (node (node (lf 9597722763) (lf 11677491246) (lf 9597722763) (lf 9597722763)) (lf 16174669997) (lf 14027448465) (lf 16980484317)) (node (node (lf 12013756563) (lf 1753189) (lf 12013756563) (lf 12013756563)) (lf 101717107957911) (lf 14832853195) (lf 3211577)) (node (lf 120409073868939) (lf 68723839311925) (lf 66527500754985) (lf 3391859)) (node (lf 100617059377319) (lf 13490512009) (lf 13651122102529593851954) (lf 136349643374616))) (node (node (node (lf 1171471) (lf 119858981978166) (lf 1171471) (lf 1171471)) (lf 1466419) (lf 133605092909203) (lf 8658067569)) (node (node (lf 100615582834835) (lf 16643981413) (lf 100615582834835) (lf 100615582834835)) (lf 66524279136297) (lf 121510733455517) (lf 3227973)) (node (lf 2080595991) (lf 139100905906333) (lf 13355938164705535475786) (lf 3391869)) (node (lf 12416524455) (lf 129206375243915) (lf 112434676557187076642734132) (lf 131951865233436)))) (node (node (node (node (lf 1335443) (lf 138549069316126) (lf 1335443) (lf 1335443)) (lf 6862972516324592599178) (lf 1695823) (lf 13872528070710259515448)) (node (node (lf 113810124955783) (lf 113262583201856) (lf 113810124955783) (lf 113810124955783)) (lf 1482805) (lf 1761493) (lf 3440927)) (node (lf 12416393367) (lf 136902151184537) (lf 133056343859362) (lf 3244381)) (node (lf 1946361873) (lf 614467) (lf 1135037413930401964) (lf 105562780467216))) (node (node (node (lf 40134926082057) (lf 15704342563) (lf 40134926082057) (lf 40134926082057)) (lf 61026049810471) (lf 114363102445710) (lf 1794235)) (node (node (lf 1812127763) (lf 16241279043) (lf 1812127763) (lf 1812127763)) (lf 31339772796967) (lf 52233044189267) (lf 3440943)) (node (lf 102815008792731) (lf 12550824107) (lf 127008828350631) (lf 3539307)) (node (lf 1482915) (lf 127008023060679) (lf 13577380161132323242064) (lf 100065759117336))) (node (node (node (lf 13624270987) (lf 11677769774) (lf 13624270987) (lf 13624270987)) (lf 12953444497) (lf 14027399313) (lf 1056887)) (node (node (lf 10182981059645553156114) (lf 16242098290) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 101167352135846) (lf 14698569883) (lf 3473723)) (node (lf 8043618171440365453450) (lf 106115557187765) (lf 136905372803303) (lf 3539315)) (node (lf 100617059360903) (lf 1646729) (lf 16309313715) (lf 10940022812))) (node (node (node (lf 43433863553039) (lf 131953610063926) (lf 43433863553039) (lf 43433863553039)) (lf 32439284424723) (lf 1089990970819895442) (lf 8657969217)) (node (node (lf 100615582834823) (lf 136354877866086) (lf 100615582834823) (lf 100615582834823)) (lf 66524816023577) (lf 16980353229) (lf 3342663)) (node (lf 52228882915343) (lf 9298010295745849426076) (lf 130307900334283) (lf 3539325)) (node (lf 1384585) (lf 981897982156300426) (lf 1117027414004367540) (lf 10603487262)))) (node (node (node (node (lf 2617368583) (lf 12215148598) (lf 2617368583) (lf 2617368583)) (lf 4094009387) (lf 52232104501263) (lf 16712114361)) (node (node (lf 7600770206283894702214) (lf 128655746220096) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 7852204085) (lf 2040023) (lf 3178789)) (node (lf 32437673631771) (lf 33539064487963) (lf 893029) (lf 3260771)) (node (lf 1335331) (lf 1679561) (lf 7584211023) (lf 119856431841296))) (node (node (node (lf 900812294652502150) (lf 16241279011) (lf 900812294652502150) (lf 900812294652502150)) (lf 11142328850567594819598) (lf 62127843434513) (lf 68727329366077)) (node (node (lf 5570256915) (lf 119860592590926) (lf 5570256915) (lf 5570256915)) (lf 65424633258023) (lf 51133398212635) (lf 3162419)) (node (lf 102814874558603) (lf 1548349) (lf 1044962122311188646) (lf 3285391)) (node (lf 98967590600866) (lf 127008023044231) (lf 16175145169) (lf 113259898847256))) (node (node (node (lf 7453250302387237781643) (lf 133052584837166) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 16174817453) (lf 63228026200147) (lf 974959)) (node (node (lf 954862087250813074) (lf 128657491050586) (lf 954862087250813074) (lf 954862087250813074)) (lf 1515577) (lf 68725718605853) (lf 3375425)) (node (lf 121506572230797) (lf 103916399665309) (lf 136905372803273) (lf 3408249)) (node (lf 6715398561535624495238) (lf 58829979639883) (lf 2007157) (lf 105563585773596))) (node (node (node (lf 87420906365067) (lf 105565599039546) (lf 87420906365067) (lf 87420906365067)) (lf 102816619602099) (lf 7852433491) (lf 3293443)) (node (node (lf 118209782145171) (lf 136355146301546) (lf 118209782145171) (lf 118209782145171)) (lf 101717107974297) (lf 6376087631) (lf 3457359)) (node (lf 87421510402190) (lf 4362592287) (lf 1941613) (lf 3441023)) (node (lf 1400875) (lf 6241755211) (lf 8121147495) (lf 102265185058846)))) (node (node (node (node (lf 13355786375) (lf 1335363) (lf 13355786375) (lf 13355786375)) (lf 1548461) (lf 100949364644899552838074382) (lf 2072811)) (node (node (lf 5435957263) (lf 138551351017536) (lf 5435957263) (lf 5435957263)) (lf 16443154611) (lf 16711868569) (lf 3326245)) (node (lf 50031738724379) (lf 11584834534455804051482) (lf 57731273482279) (lf 3408231)) (node (lf 811043) (lf 1630279) (lf 7449960495) (lf 133050571571216))) (node (node (node (lf 5033287691) (lf 16912769148) (lf 5033287691) (lf 5033287691)) (lf 11745419407) (lf 114912858316945) (lf 14020102025498824900668)) (node (node (lf 12013707411) (lf 133054732320846) (lf 12013707411) (lf 12013707411)) (lf 93696104730989123407855638) (lf 12765570287955625000986) (lf 3424567)) (node (lf 120407194820755) (lf 68723839311931) (lf 66528037642343) (lf 3457393)) (node (lf 56628540153895) (lf 5436416071) (lf 64329148424243) (lf 126454038577176))) (node (node (node (lf 112710479093899) (lf 105565330604086) (lf 112710479093899) (lf 112710479093899)) (lf 16174620817) (lf 133605092925651) (lf 909375)) (node (node (lf 30238650343447) (lf 138553095848026) (lf 30238650343447) (lf 30238650343447)) (lf 35737953558569) (lf 14832853205) (lf 3522881)) (node (lf 990895282651873428) (lf 106115557073053) (lf 1117024664621220008) (lf 3539321)) (node (lf 1384489) (lf 120410416455883) (lf 68727329415221) (lf 119857237147676))) (node (node (node (lf 113809185431687) (lf 119859250413626) (lf 113809185431687) (lf 113809185431687)) (lf 102816619585683) (lf 2007253) (lf 3449251)) (node (node (lf 118209782145159) (lf 138554572243056) (lf 118209782145159) (lf 118209782145159)) (lf 136902151184567) (lf 1802448) (lf 3293523)) (node (lf 10671538318) (lf 4228309039) (lf 68726792478765) (lf 83572547584016)) (node (lf 58827831894059) (lf 14832738507) (lf 7986798647) (lf 14362591262))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x241e2ca85971171 0x24261c683930a45 0x148a485c3c90739 0x1664428490d8bee) (w 0x168c42a490f91d6 0x1c72487c90f0b2a 0x1d6c35749118ee6 0x1b5a48ac7211227)) (q (w 0x10fc21649178ee6 0x1d7248cc085087f 0x246e391860d0d02 0x1d6236fc6850dbd) (w 0x1d6c39e491d8eb6 0x24862d8891f8eb2 0x142c29849238c1a 0x127624e839c924b))) (q (q (w 0x2102493c7730d55 0x182a494c37506e6 0x198a495c53f0bee 0x183a496c6870ee2) (w 0x1dc2497c67f0eb2 0x24443aa49318ee6 0x165429f892b0a46 0x1dcc36449338bee)) (q (w 0x24de076817e926b 0x1d52391c6810e45 0x24e633189319262 0x24ee2fb892b0b2a) (w 0x149248bc9170d55 0xb5c168491b9236 0x24fe0f5855e927b 0x10bc4a0c3fd1215)))) (q (q (q (w 0x25163b987389287 0x1a1434a47718ee2 0x82e1058240928f 0x24aa4a4c1c30465) (w 0x249c39c49219242 0x1dee3bd86629297 0x1a5433186850ef9 0x25360dc82d48d2b)) (q (w 0x21124a7c0e902fd 0xe043fc495186f6 0xdcc42e495390be 0x17dc464495586e2) (w 0x164c2cd88ea92af 0x255e4ab88d092b3 0x256e46885f910c9 0x21aa4a1c9430861))) (q (q (w 0x23ba4aec5f70bf2 0x25764ae88730bfe 0x8d24afc53f0b61 0x1fcc3fb896183fe) (w 0xdd41b8884292c7 0x1e541d8879892cb 0x1ade3b086b692cf 0xaf24b4c0fd0301)) (q (w 0x14b42ae496b85c6 0xf8c214496d878a 0x25c619f838692df 0x18fa4b9c2a50be5) (w 0x25d633285e50682 0x1c724bbc54d0b59 0x247c2d64979928a 0x25ee2bc853f0c22))))) (q (q (q (q (w 0x25f62fb859b0cca 0x1b5a4bfc29b0509 0x260e18e8981926a 0x16e22c3c5870b71) (w 0x1d4c3444985888a 0x261e23c89408d13 0xe5438787530dcd 0x74429944dd89ba)) (q (w 0x217c44a854f0e1f 0x262644e8899108a 0x5ea4c5c307036d 0x3b4432498d81da) (w 0x22d24c7c17b01d6 0x5ec0be80ed0126 0x264e049817c9323 0x218a4cac8250021))) (q (q (w 0x424cbc8410126 0x210440b8999810e 0x20fc4cc885a9337 0x267e3438764933b) (w 0x1be237bc7410ded 0x268635986f98e26 0x1b624d1c67f0d7d 0x1fda4d2c7670ed2)) (q (w 0x1dcc38149a786f2 0x1b4634186d08e07 0x1a344d4c7690d95 0x1b46368870a9357) (w 0x1d92413c8270021 0x20fc00849ad8e06 0x26c640e8010935f 0xdba4d9c81b0021)))) (q (q (q (w 0x26de1c589b5843e 0xe544dcc67b0dd5 0x11041ce49bb8d3e 0x26fe1d88428937b) (w 0x198a4dec4e11379 0x10ec27f47778eee 0x129c251839d09de 0x13bc275839c9383)) (q (w 0x262e185898a9387 0x2312249c4930939 0x270445a449d89ee 0x1a0435849c589ee) (w 0x272636e8237138f 0x52a4e5c9270ec9 0xe720a5c14d0016 0x2736447814d8876))) (q (q (w 0x273e45a84fb0ffd 0x4fc4e8c1430021 0x1aee3b986ba93a7 0x1fe24eac0ed1329) (w 0x424ebc37106fa 0x1d043bc49d9902e 0x1ac611b86630d62 0x276e17e80eb0225)) (q (w 0x234235ac6850d69 0x2776448886505c6 0x1d9a4efc1d105a9 0x1a0c34949e18ed2) (w 0x2796049818093c7 0x279e1a78249036d 0x21024f4c4df0739 0x87c42e881713ce)))))) (q (q (q (q (q (w 0x279e044817c902f 0x270443a49eb8282 0x90c0db49ed90c6 0x27c641f885b13df) (w 0x262c1bf82431085 0x1aca40dc81b10ba 0x1a0e34982370d06 0x1a4e4f8824910b5)) (q (w 0x6da412c825036d 0xc2c311883f907e 0x166447f498b860e 0xdfc34949f18d26) (w 0x12a44ad49f390ea 0x17e440649f58932 0x19ec34f49f78fea 0x22c120467b8352))) (q (q (w 0x12c120469f8412 0x27ee1b987f493f3 0x21144fec08702f9 0x217c4d8837f0282) (w 0x3940bd49ff90ee 0x27fc501c13d1403 0x280c4d849ff90ee 0x9244f74a0590ee)) (q (w 0x281e1aa838a93df 0xb52504c0891361 0x209a505c1a1034a 0x28360a28141027a) (w 0x2112504ca09111d 0x217c0498a0f86fe 0xdcc4cb4a11911e 0x27624cbca1106ea)))) (q (q (q (w 0x50409e89b106e6 0x50409e80109423 0x217c2fc889c9427 0x285e4d486bc942b) (w 0x1bca50cc2c3063e 0x3d44cc499f933e 0x5ea4ccc17b02fa 0x1dcc3794a1b827e)) (q (w 0x1c163b48704943b 0x287e468866511a5 0x2272510c665101d 0x10ba511c6690cca) (w 0x19b44684a258762 0x19ac337889c944f 0x28ae22484fe9453 0x28b6466854f1191))) (q (q (w 0x8dc35fc9130d7d 0x10b41ff84fe9227 0xb3a517c0930876 0x252518c1a1034a) (w 0x2562178429009e 0x13fc21483ff0739 0x28d614e82ce9467 0x15a51bc43b1465)) (q (w 0x28e61ff84e10296 0x28ee3f9837d1085 0x28ec1c1837b0fed 0x74451a89ee9477) (w 0x55406c4a319462 0x12041538a35817a 0xe2c07589db02f6 0x13ec3f949db85fa))))) (q (q (q (q (w 0x13e44624a3d9092 0x164c4034a3f8ffe 0x74429c4a419012 0x29160e882409487) (w 0x291e3fe859d100d 0x292619f833d0fd9 0x1a7e3fb869f0021 0x292e42285a5111d)) (q (w 0x29363fc83750fe5 0x29341bb83831089 0x203427c88dc949b 0x294629f8526949f) (w 0x2302529c8051012 0x16c252ac80d09f6 0x165429f8a5312f2 0x42529c8051012))) (q (q (w 0x282c00848139026 0x208641080109417 0x295e4058503100d 0x294e40685f714a5) (w 0x23ca52cc1a103b1 0x233a52dc59b0b2a 0x1a0439f4a5d8bf6 0x23cc2cf885494bf)) (q (w 0x16642c9885294c3 0x101c2c84a6194c2 0x298e3b987268b23 0x247c3084a658eaa) (w 0x10ba534c5ab14cf 0x7fc1904a6b876a 0x6d41884a6d868a 0x1d6c3a44a6f8362)))) (q (q (q (w 0x1c9e4a287268e93 0x5ea3a2c7730e89 0x1c9c2b44773828a 0x29ce026817c94e3) (w 0x5ea53ac3b30059 0x298c3b24a7781ea 0x29ee3a2873894f3 0x29f63a387690d79)) (q (w 0x15aa53fc7550c21 0x1daa393c5af0e4e 0x19fe3ac86410cfe 0x1d6607d80f50021) (w 0x194c2bc853f14d1 0x3ec4e84a698cba 0x27460bf817d0182 0x286a540c9e10ead))) (q (q (w 0x1afc15e4a1b81ea 0x197413881ff0472 0x1d843384a838cc2 0x6a40018697150b) (w 0x2a262ec880c950f 0x1d523a3c7690e8d 0x29f415f4a8b8e8a 0x5ea53ec6610b86)) (q (w 0x3cc0bd4a8d81b6 0x2654548c13f151f 0x2a5624080d89527 0x203a54bc3cf0069) (w 0x19c40014a899512 0xf041de46718ce6 0x24be497876a8ce7 0x1cea54cc13102f9))))))) (q (q (q (q (q (q (w 0xa42174a9b93c2 0x2a7e2ec85c4953b 0x19ce21886730859 0x1ab2550c21d0425) (w 0x2a963658aa38ed2 0x2a9e17082e30f8d 0x2aa644481ff10b1 0x42555c4430739)) (q (w 0xc8a556c0210182 0x1b4a557c66104e2 0x3ec0bf46858d0a 0x2ac6014817e8da7) (w 0x1d92287c1a70a1d 0x23c0bf4ab3926a 0x2ade29f8610956b 0x1b72379c9450de5))) (q (q (w 0x16c239fc73f0d02 0x285c15e494594ce 0x2ae617487b894cf 0x171a55dc2e30ff1) (w 0x1445394abd84e2 0x17be23f85ee94e7 0x1caa55fc2511011 0x2b0e3678ac18e82)) (q (w 0x15aa562c271063d 0x2b0c1904ac783fe 0x1da43944ac38ad6 0x2b2e221842e9593) (w 0xc722dac5b50b19 0x15442dc4acd8d0a 0x252e4a58234959f 0x8d4394caa30e51)))) (q (q (q (w 0x2a8e330865d0ada 0x1bf2568c5770b71 0xe5422d86e30ec2 0x2b4e2ec88c28dfb) (w 0x204a4dec4df1379 0x253a56ac08f0126 0x14f43084ad7811e 0x19643298ab695b3)) (q (w 0x2b6e2bc8642956f 0x227256ec5b91131 0x123c1ce4adf85d2 0x2b8e24683a915c3) (w 0xfac1ef801108ca 0x2b963fc84f91126 0x26c427c83eb1125 0x2b9e07e80f70ff2))) (q (q (w 0x3f4574c9d302f5 0x13ec27b87f91126 0x224440e888f15d7 0x14c064801095db) (w 0x2b8c23c839c95df 0x2bbc2464af1892a 0x2b940bf817b084e 0x224440e8aed15ce)) (q (w 0xffc4a084fe95cb 0x11e424a8ae7873a 0x9c448802b091a 0x5fc3fc4ae595ca) (w 0x2bbe1e489cc95db 0x8c572840f0856 0x2244015848d08f2 0x13ec5764af3804e))))) (q (q (q (q (w 0x9c5798af5911e 0x15e42d74af38046 0x224440e8aea95ef 0x1d6c3904aeb95e6) (w 0x1d6e07e817a8e43 0x79c1684af99122 0x24c0638afb94b2 0x5fc07e888f1412)) (q (w 0x2bcc24683b115f2 0x224407e8aeb111e 0x324504817e95f3 0x3f45758af315f2) (w 0xec42184afd9122 0x79c4df81d895ff 0x118406589cd05a2 0x2bf40c08a090126))) (q (q (w 0x207407e849515f2 0x223c5798ae51122 0x121c21441d995d6 0x223c22e8af995de) (w 0x2c06270839c95fb 0x10a402583a909a2 0x138427f4b03885a 0x4407b8ae3160b)) (q (w 0x2bba581c48f1606 0x2bf45818b07891e 0x7643fc84f91126 0x2b945798aeb111e) (w 0x1f5a0ecc891103a 0x2c1c4484ae5868a 0xac2464aeb881e 0x11f41ce4af3804e)))) (q (q (q (w 0x2c0e049842c95fb 0x2074584c1e503b5 0x224457589bf03b2 0x8c015842a9617) (w 0x2742575caeb1616 0x12544484b0b8046 0x2c3e27089e9161b 0x224c58589d309a2)) (q (w 0x223c27d84f70ff2 0x2bae448881d15d6 0x26c454180871089 0x2274033802305d2) (w 0x126424b81810f66 0x22440dc86590912 0x13ec3fc81d910be 0x18ac44b84cf08ca))) (q (q (w 0x118c44d862f10ee 0x223a541c89115d6 0x2bac4488a8315f2 0x2c0c04781dc9507) (w 0x2bbc3fc842d137e 0x224c27b84f9111e 0x764448881d1506 0x223c0478a089507)) (q (w 0x2be61d88b089413 0x1fe450484310056 0x224c27b84f9111e 0x2074541845d08c2) (w 0x2a0e57581d91122 0x2be2575c3df15c1 0xac0ec8891103a 0xac4e9817895f3)))))) (q (q (q (q (q (w 0x1fe4449848b103a 0x2be444784fb09ee 0xf0c1dd4af99122 0x2c2e01584271613) (w 0x2c2c1d7848f15cd 0x2b9e541889115f2 0x13ec575caeb111d 0x119424680f50ff2)) (q (w 0x2be65738a831122 0xe741f085110a61 0x12340f5846708c2 0x1fe4049875903ae) (w 0x224c27b84f9111e 0x4457381d915f2 0x224440e8a83009e 0x224a585c891092a))) (q (q (w 0x224427c84fb15d6 0x4fc4cc4aeb9506 0x24c44784f71126 0x7745868aeb0ff2) (w 0x207402780111616 0x76654181d91122 0x10ba0eec13f0301 0x13dc4478999960e)) (q (w 0x22443ac81dd1126 0x207400881d915ce 0x13e457c889283bb 0x207400881dd0ff2) (w 0x26620eec891092a 0x26665738891081e 0xf9457041d983b2 0x2c3444884f71126)))) (q (q (q (w 0x223a0eeca8303ba 0x26620ecc1dd03b2 0x2b720eec1d90046 0x26663088ab70a7a) (w 0x13dc3fc89d11125 0x8c0ee888f09f6 0x76640e889103b2 0x77644984f915d9)) (q (w 0x27462dc81f10ab9 0xe72541c48d1121 0xda255bc48f092a 0xb4c42f4369843e) (w 0x123256ec2d705d2 0x2b8c4484ae18766 0x2bd40ee84cd07be 0x2b9e0bc87f883bb))) (q (q (w 0x29d2575c1dd09f6 0x11941ce89b1079e 0x2b8c1ef83eb08ba 0x2bac44783df03b2) (w 0x1afe35f823288cb 0x224253ac4a50739 0x13e4573446588ca 0x7760ee84651126)) (q (w 0x1704232ca8b0c1d 0xe5c1cd8a3695cf 0x2adc0ee842715d7 0x6c418944279122) (w 0x1234266817a95db 0x13dc44984fb0ff2 0x2bd6213888f1122 0x207457a802515d1))))) (q (q (q (q (w 0x224c27d87f903ba 0x776213888f09ee 0x13ec3fc84cf02f5 0x123422e84ff15de) (w 0x10ec55b44279122 0x10a257ac42b15d3 0x2bd4504846115de 0x13dc44781dd1122)) (q (w 0x109c44984f90ff2 0xe72213c891091a 0x101424683c908f6 0x7744478429084e) (w 0x2bd62708ab688c3 0x109c23084f71126 0x147c2b444279122 0x1ab439585ad0466))) (q (q (w 0x1a1c33e86810e72 0xc8436486cb0d9e 0x197432983450af2 0x2c02230c1ff0cc2) (w 0x2c3c449467d89be 0x194c4cc468189fe 0x15d444b46c98cb2 0x14a40fb81ff0a02)) (q (w 0x1a1c355871d0472 0x21dc56e86c90eaa 0x284c20587b3113a 0x5ec55b8499092e) (w 0x2074330865d0cb2 0x21141d9839f03b2 0x7744df88951606 0x13dc213888f00ce)))) (q (q (q (w 0x224427c87f909fe 0x31c0bd46878d02 0x217c364c2d50d57 0x76450486870386) (w 0x13e43fc8b03108a 0x13dc44789bf112a 0x5fc0ee86811122 0x1a0634084f90ff2)) (q (w 0x5fa343c4611089 0x223c3fc86cb884a 0x1c7644984f709f2 0x223c34086cb084d) (w 0x284e012817e9333 0x224c213881d13a6 0x13424e9c99909ee 0x224c44889d3090e))) (q (q (w 0x109c0ee899909ee 0x10ec22e8ae283bb 0x13ec449888f15de 0x7743fc889109f2) (w 0x137c38e41dd8d02 0xf040ee8405073a 0x5f20eec4270d02 0x285c15f44278286)) (q (w 0x27341ef842a8d03 0xa424a848f156e 0x207455680c11362 0xf7c55b471d911e) (w 0x13ec447871d09a2 0x77440e87590ff2 0xf9455b471d95ea 0x266638e8af509a2)))))))) (q (q (q (q (q (q (q (w 0xec444c86871129 0x223c2168431088a 0x13ec120889f112e 0x21dc3eb86210c56) (w 0x4e4028804b0ff2 0x4540298143028e 0x51e0ec871d1332 0x51e0a3848903b9)) (q (w 0x122c55b83e30855 0x282440e8759111e 0x13e43fc80f509ee 0x7660ee81471126) (w 0x776218805302f9 0x762343c20d0481 0x51c44984f7160e 0x766560856a828f))) (q (q (w 0xe720a3c1471121 0x11040a6471d8786 0x8d44e586428eb3 0x197432981ff0af2) (w 0x20c215481d8cc2 0x88c2c84999888e 0x272e04984308b23 0xb524e6c4450851)) (q (w 0x5ec06389d395f6 0x1eac0084a1781e6 0x1f7c0c787968f57 0x1a0256ec7bb155b) (w 0x198432c8aaf04e2 0x6cc0da82628d03 0x96c01b80aa95df 0x2a143714af980ee)))) (q (q (q (w 0x1f6a371c3950006 0xe2a542c793031e 0x25fc1428b01853a 0x9a41378a86960f) (w 0x192c15485f29617 0x230427b88dc8c97 0x6ae0d58010961b 0x2c3e41384f71041)) (q (w 0x2c461c581ed0621 0x5f2589c44d0739 0x13dc4314b1580ee 0x13dc3dd4b1790ce) (w 0x13dc5564b198f6e 0xa0416a4a85950a 0xe5c1cd84aa955b 0x2c7624e88b49637))) (q (q (w 0x2aba58fc53d0c35 0x3040bf4b21954a 0xe72592c17d1647 0xbec1c54b27889e) (w 0x26ee4dd81a89653 0x13fa595c21f0715 0x2cbe2718b2d8792 0x186c59581f104c5)) (q (w 0x231408f87dc9663 0x2cd626b86429667 0xee259bc6530af2 0x2240bf4b398786) (w 0x2cf61f484289677 0x27ba59fc52f0a1d 0x9e41684b4185ea 0x27be4f78b411687))))) (q (q (q (q (w 0x183a5a0c44b09fd 0x1764498c6631262 0x1c143ba4b458bea 0x2d2633184bd168f) (w 0xf561ea83d90dc5 0xf661e583c10a71 0x2d2e0ca84510f15 0x159a5a6c40b0b1d)) (q (w 0xda5a7c5930af2 0xe7200fc01f078e 0x29d21e3c4a70946 0x11245894a758942) (w 0xf5c08c84c09627 0x16e41118b4c96a3 0x1cac3a08708969b 0x1d062b684bd0e57))) (q (q (w 0x25041ce84070ae9 0x6143d24b538792 0xec42464b558efe 0x2d660f2824096af) (w 0x25621780230129 0x2d6e029804b0859 0x1c2c2e087130e99 0x2d7e041842e96bb)) (q (w 0x5da5b0c12f02f9 0x79452c4b6380ee 0x2d9e1b1838a96cb 0xe2a5b4c7750cc5) (w 0x1da43ba4b6b86a6 0x1da633187678ece 0x1bac1ca47758c7a 0x89e11381628dd7)))) (q (q (q (w 0x21025b6c7650c7d 0x3f40bf4b6f8702 0x26964d2864296e3 0x2dce33187670c85) (w 0xc8c5bac6850ef9 0x2acc3214b778cc6 0x1b1637086c496f3 0x2dee33182bf0efa)) (q (w 0x16aa5bec3450fa1 0xd145b94b7f8866 0x10b4012842896e7 0x198c3b3863e9703) (w 0x2e0e1a2831e8ecf 0x13fa5c2c4451701 0x1b141614b878866 0x10a45c083bc9713))) (q (q (w 0x24e649c892a9717 0xb3c168802714b1 0xe041408840971b 0x102c27f4b8f9476) (w 0x1dc63b886629723 0xb4a486c53f1219 0xbec1674b9383da 0x2e5e0e68532972b)) (q (w 0x18f2373c6e70729 0xee25ccc5ab1536 0x2e6e29885330056 0x14ea5cec3b50a75) (w 0x1e2249fc531127e 0x284c2464b9f831e 0x2e605c84be9427 0x216a5d0c1250645)))))) (q (q (q (q (q (w 0x2e963338ba38c3a 0x13025d3c1eb0ab5 0x1ba41ca4ba9824a 0x2eae17787ac8dd3) (w 0x26e61ca89b90d45 0x198a385c7130e15 0x243c49c471396ea 0x24e642885f710aa)) (q (w 0x210a5bacb8f0fe5 0xa044944b8f86f2 0x1c4c18f4bad92ca 0x293407e8928975f) (w 0x2dbe5b787f29763 0x2d1e3318b47097d 0x182a5d9c47d09fd 0x153c2dc4bb58a7a))) (q (q (w 0x2ee60dc8524976f 0x5ec5ddc04b02fd 0x14360d3850c977b 0x75a145c1a50515) (w 0x69c28841d78342 0xa260d282888a23 0x84a107c1a3041d 0x68c10842138346)) (q (w 0x76e0d081da8423 0xa1a146c1a50519 0x6941424287834a 0x25fe0d2897e850b) (w 0x2a8256ac08915a9 0x120c3254aa18346 0x2ec61c28bb08c97 0xe9a495c66b1255)))) (q (q (q (w 0xe3c1ee43a7871a 0x179e28c85e687bb 0x9ca13ac19d04e9 0x145c2c24273833a) (w 0x116e1c8845a8b0b 0x712101c19b0405 0xe341d241c58332 0x141e0cf8506874b)) (q (w 0x1422282c19f0a09 0x21c3434509833e 0x25de33589768d0f 0x24ca4b8c37112e1) (w 0xdcc4b549338cd6 0x206e17e881a92d7 0x28c2583c1a5160d 0x17f453e4a318712))) (q (q (w 0x27be00789ee94fb 0x257a4b1ca3b12c5 0x27fc4a9495f8b2a 0x28e62788a3893ff) (w 0x286234fc7f10d3d 0x19645344a1986f2 0xf561c783d494d3 0x28da529ca531009)) (q (w 0x19dc0014a37872e 0x19e633c80028cef 0x6a2001c6750005 0x1a640d446758d2e) (w 0x1a6634d81a88d2f 0xe520d4c69d0351 0x1df433143958dca 0x198e3bc86628d37))))) (q (q (q (q (w 0x1c52345c6e10d15 0x1d84350469d8ec2 0x1a963b086a48d43 0x1a5a001c7630005) (w 0x1d8c1ca46978ec6 0x1a663a98698872b 0x1c5a370c7530dcd 0x1c4437f46e58e6e)) (q (w 0x19de38886768dcf 0x1a8a374c7110dd1 0x1b5433c46a38daa 0x6860d080108cf3) (w 0x420d7c1af0021 0x65c00841a7834e 0x68e0d18010832f 0x420d2c1a50021))) (q (q (w 0x207c00841ad835a 0x1bfe41480108dab 0x42388c7f10021 0x20e40084715905a) (w 0x1cde41a80108e2f 0x423a9c7cf0021 0x20c40084761907a 0x463c380108ec7)) (q (w 0x6da004c009036d 0x3c0db400d801a 0x6de1c98506801f 0x1422282c3930a09) (w 0x144c0db45078726 0x14162898504836f 0x25b2283c5130a0d 0x101c2da450983d6)))) (q (q (q (w 0x1de62cc89768b6b 0x25aa3bec66912e1 0xdec53647878bf2 0x1fc6335895e8f9f) (w 0x5fa40fc40d1471 0x10cc3f848298046 0x20b61cf84288fe3 0x14fc2d585791745)) (q (w 0x20c631288530b36 0x163a41ac7050de9 0x20e64e8858f8446 0xde442282ff1081) (w 0x2e0a4afcbad107b 0x3f4420496b823e 0x2dd44b8c37912db 0x28e6163897e92ef))) (q (q (w 0xe74536c48f1095 0x7bc00e8a589707 0xbf407589db05a6 0x2b5401283ba977f) (w 0x12ac4bb817f091a 0xde44208283177e 0x2dd45d68843108a 0x189428685d50c52)) (q (w 0x28ea1ddcb830736 0x314064862902f6 0x204c01182d492ef 0xde40bd804b1082) (w 0x17444218a3b02fe 0x25dc23584890c52 0xeee5c1839b0776 0x2dd600680090349))))))) (q (q (q (q (q (q (w 0x9ec14181f1043e 0x257c420838b0c36 0x2eb4421884506f2 0x11aa4afc5d50c52) (w 0xeec24b895f12ee 0x2e0c1cd86250a1a 0x112441888548777 0x13c427f88318866)) (q (w 0x297c4d4896b0fa2 0x214c2cd866316d2 0x2b524afc5f70c4a 0x122c0bf817b018e) (w 0x21243f9843b1466 0xe6c4af84f709f2 0x216c421884b04ce 0x14342ea861d0c52))) (q (q (w 0xeec312884d1706 0x47c3e8495f90a2 0x13fc26984f1097e 0x1dec52f870b1062) (w 0x1894429859b0cc6 0x20c622a88590bee 0x10ec56a8487085d 0x13e442484670fe6)) (q (w 0x210c41884f71096 0x214442c895f0c52 0xeee1dd884d1706 0xeec418c4971095) (w 0x257e3328ba28777 0x257c4bbc83110b1 0x13dc42443bb8776 0x257e224843b1272)))) (q (q (q (w 0x2e8e4b2838b1089 0xd1459b8a811255 0x2d343e888551272 0x257c42d885109e2) (w 0x151c4dd4b3790a6 0x2cdc27f4bad8a8a 0xaa42ae8ba312be 0x17cc4b988430366)) (q (w 0xe6c42c861d0c52 0x175c312884d1706 0x19022f9c8310776 0x257e26984f116fa) (w 0x16ba59bc92d0dad 0x13bc5154b7d8ee2 0x1994335885b10aa 0x26da5d1cb8310b2))) (q (q (w 0x19a442284f10c2e 0x112431484ff10b6 0x17a442d866710aa 0x17cc5c18ba30bd6) (w 0x21521ddc6270776 0x2e2a2f9c449174a 0x4bc0af4ba387be 0x162c4e84bbf86a6)) (q (w 0x2f0e08a817c9783 0x13c1f84bc580ce 0x2f262178429178f 0x13fa5e5c58f0b71) (w 0xd2433d4bcd888a 0x2f3e4d684c08693 0xd1426b811f0c86 0x2ce40128ab097a3))))) (q (q (q (q (w 0x2f4e1cf893e9563 0x6824b6c96d0fe5 0xb54025812b03aa 0x5725eac17f02f6) (w 0x2f5e096817d008e 0x2f5407c80f3034d 0x1c145b44bd58b9e 0x2f6e26b8b5097b3)) (q (w 0x159c1cf8501127d 0x1ce450e8a630832 0x212a5eec4330b5e 0x2f7e21d83ff137e) (w 0x35a062c0c508d5 0x5740b080bb054e 0x19e438d446b82f6 0x2f8e2788b4097c3))) (q (q (w 0x16bc5f2ca9b0c7d 0xf5c4df884897cf 0x244094be987a6 0x95c5f5c00d001e) (w 0x2fb61c5830b060e 0x20c16981e90069 0x2e0407589db05fa 0x2fa44248b1b085a)) (q (w 0xeec312885307ae 0x2c6a0f4c40507fe 0x2d325f7c0fd01d6 0x215448e82d715b2) (w 0xa0c2bc870705a2 0x1f440a78bd10982 0x134c278840503d2 0x216c3128853095a)))) (q (q (q (w 0x211432d88590c3a 0x4540bf804b12ca 0xde44208bef02f6 0x18a451d8b831086) (w 0x53c5ea893e83d3 0x10ec04c8007004a 0x7a427f8b410892 0x2fbc0bf817b0096)) (q (w 0xeec51d83791082 0x18a442184ad1706 0xeec5f4884a83d3 0x2e0c202862510a6) (w 0x2f560c787ac95b3 0x9843c4884b0932 0x2b645e8857910aa 0x13c43e8862510a6))) (q (q (w 0x187442d86291086 0x2f7c4244ad99706 0x18145b44bdf87ae 0xc844af85630efa) (w 0x1c0c36f86850eca 0x2f44260870d0e0a 0x47c269885917be 0x158e27887d1068a)) (q (w 0xeec2b18ad91089 0x216c31288531706 0x7a431488430c3a 0x15e41eb8bdc83d3) (w 0x10ec42a8a611092 0x214c5c183bb0892 0x13fc30e885b0c4a 0x3cc16841e983d2)))))) (q (q (q (q (q (w 0x20c40f445638506 0x2b662a78b4c83d3 0x21325bec57916f9 0xb3a0f4c1e90c4e) (w 0x119c2464bdd83ca 0x10bc56a80f517bf 0x21243f9843b0762 0x213442584f709f2)) (q (w 0x2fc61db848c97d3 0x2e0c0f4862717d1 0x2b6442c41e98776 0x2e9442d88550cca) (w 0x17cc1dd86251386 0x13fa1ddc1e91706 0xeec0f48b830be6 0xeee22c83d483d3))) (q (q (w 0x12fa1eac9e10e3d 0x267c20c45f3935a 0x165c2bc83d70c7a 0x267e16b838a8e3f) (w 0x2faa392c70b0e49 0x16c24d6c309061a 0xd14320876d14be 0x15e4429862d1086)) (q (w 0x2144487853f1732 0x1c7a5ccc8550bb2 0x1764429851117a6 0x1c7e42a885710b2) (w 0xd1408f85f30c81 0x25c64b88a3a974b 0x15e4429862d1085 0x2f4e320863d068a)))) (q (q (q (w 0x25b24b8c9711085 0x25ac20a827102e6 0x1c0c2608971125a 0x1dbc3b289470d0a) (w 0x210c1a2811f0c82 0x105606d85d90bea 0x20f642189651079 0x19044b585bf097d)) (q (w 0x3e4079881292db 0x111c0ca878897d3 0xbbc5a285971092 0x19fc3074bf3908a) (w 0x176426b834b0cff 0x2f842824bf58bea 0x2fde03e817e97c3 0x140c4958a65169d))) (q (q (w 0x3e40bf4a658bb2 0x216c26b841497f3 0x5fa20ac61f0c5a 0x16044dd4bfb81b6) (w 0x18242d845818b06 0xe2c10f82628c13 0x1d54304861097fb 0x18263aa860b0e72)) (q (w 0xe2a546c1151519 0x300631f8bff866e 0x25b2601c7710b55 0x1c1a4b6c4d7023e) (w 0x2d7425e4c058e92 0x301e17e838a96bb 0x293451d884106a6 0x572604c1650702))))) (q (q (q (q (w 0x35a605c17b0216 0x183a606c161017a 0x53c48e80c7127a 0xde4025876b1082) (w 0x28ec0bd817f12be 0x213431684151086 0x13c43e885d90bea 0x14f45a68854927b)) (q (w 0x24743b2860b17a6 0x134c31987070e06 0x204c57c8b9e981f 0x2ec407d80f5108a) (w 0x13043f9811502f6 0x214c1eb8c0f16a2 0x212c24c87ad127a 0x13c4202840d0fa2))) (q (q (w 0x21344248b8309a6 0x7a442b85d90bea 0xe7c246493d90b2 0x19c22a841d16a3) (w 0x210c51d817f174a 0x1d943168415143a 0x212c5cc8bd30e3e 0x176432f884909ae)) (q (w 0x105642a885910ae 0xe2c10f81ef04c5 0x210438fc9db05fa 0x210c4b28379108a) (w 0x2e640978c0a9733 0x35a5cfcc090fe6 0x5841c580bd0546 0x293451d835302c6)))) (q (q (q (w 0x2ec6012848c974b 0x11bc4b88a131025 0x11ac095812f025a 0x1f445cf8b1b174a) (w 0x112c2048449082a 0x7a449e84ff0866 0x10564268b830736 0x1c012846f0919)) (q (w 0x5ec0bf804b0132 0x2e644208b1b17de 0x28ec225844906f2 0x13bc31184ff1086) (w 0xe6c0f4841510b6 0x14f42dc44159706 0x19045ff8844927b 0x2d144f082d705de))) (q (q (w 0x2e662ec85f516d2 0x210c3058a8112bd 0x214c2dc862d0a7a 0x2e642cb859d10aa) (w 0x17d4269840b080a 0x160c4dd495f8bb2 0xcdc320863f09aa 0xbc4176854b0716)) (q (w 0x2d1430489e105ae 0x165c5f98b69125a 0x13fc219844910aa 0x212c24c87ad12be) (w 0x2044423884f0bb2 0x17d44248b8307e6 0x20460f4885710b2 0xe7c49f87f110a1))))))))) (q (q (q (q (q (q (q (q (w 0x24b437c87390832 0x16741eb88550ef6 0x214c28884330892 0x21642fa861f09fe) (w 0x2e0c27781e910ae 0x212420a881110b6 0xf5c5a44415909a 0x6e429947f18b3a)) (q (w 0x17d43bd48118a7a 0xe7c22a848c92bf 0x2d262bc863c9503 0x18f4320821b0b09) (w 0xebc2a885308b0b 0x2b4629e8ad0875f 0x2faa5ccc5050b85 0x18ac4294b9f86b6))) (q (q (w 0x2f4e07f8bf0974b 0xfde1fd83f70acd 0x1cd637487350b09 0x14ca5a4c5d91691) (w 0x161a5f7c53b078a 0xb422c3c3c9079a 0x2c4c27f4bf1818e 0x30261e68bca97e7)) (q (w 0x2fca5d5cbab1689 0x12645d54c0f891e 0x212c31588530b3a 0x216442d8857108a) (w 0x3046607884a9757 0x103c609c4950829 0x7a25d5cbab1096 0x212c5d58c15892a)))) (q (q (q (w 0xe5c2a88bca9757 0x30442708c12982f 0x1254425840f1706 0x15e45d24c119096) (w 0xb5c1c583370c7e 0x278442a85d9168a 0x165c5d585f516d2 0x215442d885710b2)) (q (w 0x2e9620784151822 0x2e925d5c5050b81 0x212c60a884b092a 0x2cb43108414974b) (w 0x304624a884a882b 0x2e9420784151386 0x2e9660881e8882b 0xe72609c281059d))) (q (q (w 0x5ea273c4e909ce 0xac0eb44e98262 0xa2a60ac5330a62 0x306616a82d30536) (w 0xe7260dc0f903aa 0x2e6a24dc49b0922 0x242a5cdc5310786 0x16e2485c47d080a)) (q (w 0xc3c1c54c1d8b12 0x17b417c861a983f 0x19d435282029843 0x1ddc3a485c08d4b) (w 0x309613f82d49847 0x30721ddc4570775 0x20c420a4c279626 0x20c61e48c16882b))))) (q (q (q (q (w 0x5f24b6c34512d9 0x7c42ad4c298106 0x30b62eb861a9857 0x2e2a617c3b10a61) (w 0x56a618c4290786 0x1764320406180c2 0xe561ca86ec9867 0x30d61b0835d17d5)) (q (w 0x6fe2a381bf0a49 0x2bf22a3c02303ad 0x19c2164c3787fe 0x30ee1f6842c9873) (w 0x16e221fc3e1087d 0x153c4df8c3d8802 0xf842144c3f887a 0x2aae21e8aaa9883))) (q (q (w 0x2e2e1cb83e11715 0xec44df8bc7085d 0x310e1d48bc8978f 0x10042c74c45872e) (w 0x311e154838a8b1f 0x274261ecc3d1795 0xf4c218458f8b1e 0x2f241e28bca9893)) (q (w 0x110c1cb86270c4a 0x31362a78c2e9897 0x2e72627c0a50069 0x11e42374b9d83aa) (w 0x3240608b5698a3 0x14c41e6893e98a7 0x315e0f281d698ab 0x24e20bcc12b02f1)))) (q (q (q (w 0x2adc42549398bb2 0x29b43ac84fe98b3 0x316262dc4151092 0x24e262dcc5b09e2) (w 0x125c1d8885913a2 0x10544248a6d0eb2 0xe5c51b840b1096 0x29b43ac84ff09ea)) (q (w 0x316c42d84151092 0x1b4636883209273 0x1d6451bcb05156d 0x212c20a884914da) (w 0x2e9442b49399272 0x270c27f49399272 0x29b43ac8939174b 0x2f2220ac4151092))) (q (q (w 0x99c16749398786 0x1056608841498b7 0xe5c1e185871791 0x317627184fe9823) (w 0x25da62fcc350715 0x318642d84150cca 0x270a631c4a11625 0x25da632c4ff094a)) (q (w 0x105620a88550cd6 0x31624bbc3cd1749 0x31844bb85b90b16 0x29b4589458b882a) (w 0xc8220ac4150b16 0x102c2dc458b8d0a 0x2edc6184977873a 0x29d262cc3ff0816)))))) (q (q (q (q (q (w 0x10ec53a4b05960a 0x319e2718bcc98c3 0x31a61e681f10abd 0x186c635c47f0be1) (w 0x31be154861a98db 0x2f9e32f865517cd 0x2482638c0eb02fd 0x4440b149218a7e)) (q (w 0x19542ec867e98e7 0x178c2c04c758cb6 0xbc43084c778bca 0x31e632d86550a9a) (w 0x276263dc11f097d 0x31fe0258c7d8256 0x5ea640c2ef10e5 0x2cdc3be4c838042))) (q (q (w 0x321607d8864966f 0x250a643c3450c85 0x322657083b308f2 0x322e2a5854d0b01) (w 0x31f257bc59315ed 0x22c2164c7d825a 0x13c4276839c991b 0x32462fd892c991f)) (q (w 0x324e007800d13b1 0x1eba64ac5d90b81 0x8fc62b4c97832a 0x12544324c578046) (w 0x326e2338b569933 0x326464ecbb31465 0x327e436859d10c6 0xc2c649c0091925)))) (q (q (q (w 0x153c60e849a9943 0x30762d0886b10ca 0x1624651cbb30739 0x13fa652cc9f1932) (w 0x33c0844ca789a6 0x36c4b682f1005e 0x123439a82730d32 0x115422c84570526)) (q (w 0x1a2428285c10b86 0x1cc4399869d0d6e 0x12641f987af0b0a 0x21a440a8861156e) (w 0x86c32e86570cbe 0x19442ec86410c7a 0x33e1f089be805f 0x1d144f08ca7005d))) (q (q (w 0x1d5c34586850e06 0x146c305875f0eaa 0x17642dc89d10a7a 0x195c3288601194a) (w 0x21c42d385611932 0xbe64f861f10ea 0x126c60e8c4110c5 0x219464f802f10e6)) (q (w 0xbc3158866805f 0xbe64f8625193e 0xe7449f849110c9 0x218c21483e10ae2) (w 0x21bc2ca859710d6 0xbe64f8c99005e 0xbc2cb844910dd 0x9ce55b88648213))))) (q (q (q (q (w 0x21ba248c49310c9 0x1694420859704a2 0x124c5a5885e8927 0x12443d7859710de) (w 0x2192084c109005e 0x218c0178759091e 0x3940c0402f8212 0x22c2184109827e)) (q (w 0x124e1d888648923 0x9022c2c86b005e 0x21aa344cb5903b6 0x124e436859b0926) (w 0x2e2c2c4849713a1 0x146c64c8273088a 0x16162c2859510de 0x124a345caa10481))) (q (q (w 0x29d2017c02f0b0a 0x14ca249c4a1184e 0x126464b41c98392 0x94c432885f0f16) (w 0x21bc2d2884104a2 0xbe01788630b2e 0x3122c2c093085d 0xff41f840c588f2)) (q (w 0x50409e89d88d6f 0x1cce22384fe8e63 0xd6c39ac3070715 0x2d661ad838a9697) (w 0x7e05581ef003d 0x30761af835b1925 0x325e0b080bd02c5 0x324a64cc18f0f15)))) (q (q (q (w 0x274264fc351069e 0x8940314ca58816 0x1f3a112c15d02be 0xc1c6504ca7823e) (w 0x1f3c5598ada9943 0x12c2684ca9868a 0xfac21484311216 0x32b613885c29957)) (q (w 0x902657c4430851 0x1ad411a4cb18372 0x2bdc0ff894a9967 0x2abe0fb8aae9297) (w 0x10ba65ac0c30349 0x32de4e586b78d6e 0x10ba65cc0510d15 0x2b844e58987930e))) (q (q (w 0x15fc31f4cbb8766 0x32fe584848c997b 0xb4a660c91d0c19 0x6841204cc383a2) (w 0x3ec65d4cc58346 0x1543444cbb8126 0x331e217842d0762 0x209a0eec08903b9)) (q (w 0x75a664c0fb01ea 0x75e298853b03d6 0x2b82665caa50641 0x23c5fc4ccd88f2) (w 0x299e533831e97f3 0x8d4552caa50639 0xb4c17a828a999f 0x2c8411a4cd185aa))))))) (q (q (q (q (q (q (w 0x15aa590c65d0cc2 0xf3429c47298e52 0x1ee407a87aa99a7 0x335e1d8853a99ab) (w 0x75a66cc39f0a51 0xa2c1684cdb8762 0x306452c81b303ce 0x135c1a28b7899bb)) (q (w 0x17025bcc653194e 0x24d418f4cdf8a06 0xe341ca83a499c3 0x338e35a8232872b) (w 0x2d5a672c2710579 0x261e1d88aff130e 0x339e23c84871285 0x10b2674c9170465))) (q (q (w 0x144c5434ceb87c6 0xec429c4a878726 0x33be1e685b899db 0x33c636b86bb0579) (w 0x2c22679c1c30a09 0x306267ac48d004a 0x14ea66eccdd0046 0x333a67bc023004a)) (q (w 0x310a667c65d0cc2 0x171a67cc3970792 0x3cc4ca4cfb8e8e 0x10cc2d74cfd81f2) (w 0x14005810299ff 0x340e67e81809a03 0x8cc18e81b918b5 0x32d262dc6b50d0a)))) (q (q (q (w 0x341616982cf01f2 0x10ba565c3ad1595 0x341e2218bcb078a 0x2d92684c1b90465) (w 0x342e16882cf01f2 0xc72221c4430779 0x34361bc82690682 0x5ea687c57107e1)) (q (w 0x23c53540bd817a 0x334e1d58cd294d7 0x237a688ccfd147d 0x2d22689c8db0bb2) (w 0x318427f4d15925e 0x337e32c8cde9a2f 0x18fa1e2c3c50779 0x7c4cc4d198af2))) (q (q (w 0x34761e183bc9a37 0x1e0a68fc5030b85 0x1e4a690c06f00ea 0x348669087fd00d6) (w 0x273a691ca3d0829 0x10dc2d84d25892e 0x24a4507885e9a4f 0xe0c1bf87f4941f)) (q (w 0x34ae33e84fe9a53 0x1f6a696c12f02f5 0x34be43d87fd022e 0x1062566cacd0d35) (w 0x297c37b85b10a42 0x34c6330865f0caa 0x1aa610186770d51 0x34ce3cf824f1135))))) (q (q (q (q (w 0x34d600680090e2d 0x34de12482430011 0x34e6124824316e9 0x34ee00680091365) (w 0x26ca69ec62f104d 0x2340bf4d3f86f2 0x27626a1c0e91a83 0xde44334d3f9a7e)) (q (w 0x269c3fa4d4590fe 0x351e09f8a00934f 0x106a5c7c37f171d 0x198432f84c1106a) (w 0x35261eb8437106b 0x327c1a8837f17d5 0xe041be885c993f 0x35360078d3a9a97))) (q (q (w 0xdec65082431081 0xcd26a7c2fd06f2 0x5f411e8087034a 0x20826a8ca031a86) (w 0x1d8c03380931a92 0x1d4c26b862d198a 0x45450687370022 0x35446a1812f0282)) (q (w 0x354612782511406 0x34dc006800f0e21 0x324c4c583811aa2 0xc2c18382fd0486) (w 0x262e6a7881b0712 0xa225b7cd2916dd 0x2122144c3350c52 0x19c56a84d71a92)))) (q (q (q (w 0x18b40bf869310a6 0x204c3e880e90c46 0x5140a0812f109a 0x21545b78289022a) (w 0x9543c48a0317da 0x2fb65b78beb043a 0x14fc2818d310a49 0x21ac21b83d71222)) (q (w 0x33dc43187650eda 0x144404784d71692 0x5fc4f9886d10e2 0x1954311862d0c52) (w 0x1f4c074865f0cb6 0x514097873110ce 0x21bc3c58a030512 0x21cc10e825704aa))) (q (q (w 0x2dbc5f6837f1942 0xe246a7881b1316 0xc2c187830705fa 0x262e6a589a69037) (w 0x254e4a9837713f5 0x1316262847b08dd 0x269e004800d0e21 0x1ff429f84371245)) (q (w 0x195467b8091100a 0x106a491c65f0cb6 0x10dc1eb8af70de6 0x248c34f87fd13f7) (w 0x2024162824100ce 0x91412383350f06 0x197c32a89a7043a 0x144440382d70cc2)))))) (q (q (q (q (q (w 0x176431788010c5a 0x18a44058623101e 0x87419a469f8fee 0x1fdc34f800f04fe) (w 0x269e00789a68d3f 0x1c440e789230481 0x17640c987cb026e 0x18a440785111016)) (q (w 0x1f2a491c6230c5a 0x202449181330326 0x914123869f0f06 0x1fdc16b821d043e) (w 0x246a34fc9a7101a 0x18a44058a571512 0x197c32d86550c5a 0x2f3c56d491b901a))) (q (q (w 0x248e330865507ae 0x29344eb869f0ff1 0x254c180830505ee 0x3c4d8469f9036) (w 0x8141048009179f 0x240068bce97db 0x32863118876979f 0x206c34f837713ae)) (q (w 0x73c07782d49a53 0x1dac29f8cc081df 0x135c0e8863d112a 0x4dc02587d70482) (w 0x195419880ef1362 0x176431788930cb6 0x225c2bc86291136 0x19544fd40ef8c5a)))) (q (q (q (w 0x26c2660c6610cbe 0x330444780910116 0x90412280670f1e 0xb5c0778335058a) (w 0x29345f68305113a 0x254c17b8301179e 0x18b444b8d29113e 0x275c43b862f1126)) (q (w 0x3be34f83771036 0x3bc698c2471131 0x1a7c1bb8bcf149a 0x206c4a982f70602) (w 0x14a41cf8a8281df 0xddc32f865b1222 0x1d945a48d309507 0x135c44a85031506))) (q (q (w 0x224c3eb81b903a2 0x4cc16a88971136 0x18b4314862f0192 0x3bc073827f066a) (w 0x2fb4182889d0caa 0x2f3c52689d710ee 0x227c4a982f70602 0x1a7c1bb881b1a52)) (q (w 0x1a7c1bb8bcf043e 0x206c4a982f70602 0x1a7e04689b081df 0x3304541c62f1125) (w 0x19c4cb878f1132 0x2fb41208245048e 0xde443b8a0f179e 0x4f40c0499790be))))) (q (q (q (q (w 0x253c0774bed81ca 0x265c1208209035e 0xde443b80ef03da 0x253e40d8a0f10be) (w 0x34a6043808d035d 0x7b44cb8a0f129e 0x21dc501881b01de 0x206c077885f06f2)) (q (w 0x265e075817a929f 0xb52698c94f01de 0x3bc0758d31018e 0x21c34f4d31929e) (w 0x352607582d48d3f 0x13026a7c69f0301 0xf5c26b85c3180a 0x224c3eb85d90a06))) (q (q (w 0x2ab40a2812f1136 0x1a7c422837b10ee 0x454330865b1412 0x301463880ee980b) (w 0x3ac182889d132e 0x3524133881b01de 0x2254077894f1a62 0x32434f494f9036)) (q (w 0x2114602c17b02fe 0x1754314887706f6 0x175c07780eb058a 0x34c640d85d91136) (w 0xde46a4c62910ed 0x176444d8d3110be 0x253c2b0850d1036 0x283c6a181da9a63)))) (q (q (q (w 0x79c40d80ef03b7 0x2d3c44c4d51929e 0x134c3a58ac1181e 0x198432d8b5d0b82) (w 0x12345798b0896bb 0x140c4488b5d08aa 0x2c261eb840f112a 0x17545aec47f12e5)) (q (w 0xdec4228c051aa7 0x2c2444d862910ee 0xb1407780eb0c02 0x1434698894f1aa2) (w 0x2c26319881b0ac2 0x2ad4698c09314b1 0x8c6984d5582fe 0x2c246aa888e9a63))) (q (q (w 0x35440f380ef01d6 0x2112584c81b129e 0x21dc4d8837b039e 0x4240c081450286) (w 0x351c34f410981d6 0x224c084802314b2 0x206c0778d511612 0x76a084c94f03ce)) (q (w 0x79c084889d060a 0x42640d80ef129e 0x76e09e81411361 0x217c0e9837913fd) (w 0xdec43b4305941e 0x7440ea884503b6 0xde40ed8876929f 0x253c507885f03a6)))))))) (q (q (q (q (q (q (q (w 0x206c182810883a7 0x3bc40d81d3132e 0x254443b43058212 0xee65f783b8929f) (w 0x14ec01281db02f5 0xc142b08aad0a22 0x42640d80ef0212 0x424507808d13fd)) (q (w 0x42640d80ef10ee 0x217c42286c90d3d 0xc14084837906f6 0x283a084c81b01de) (w 0x42407580e50d3e 0x21da084c0ef1036 0x26c412083790412 0x3a40728a0f10be))) (q (q (w 0xc14084817f01d6 0x225a084c0ef1036 0x21dc08483058c5a 0x254640d884506f6) (w 0x3ba4ffc17b01dd 0x33d44484b0982fe 0x74c44a4d518a36 0xde442f82d51aa2)) (q (w 0x1a7c06380c9140a 0x2c24049808d010e 0x206c077895113fe 0xde4316887692a3) (w 0x225c4a880eb10be 0x426077881b0212 0x206c084861f113d 0x28161cf853a92a3)))) (q (q (q (w 0x1a7c6a78cb90481 0x353e65f88909973 0x73c5848093180a 0x211407780eb03a2) (w 0x32e2584c81b06f6 0xdec4228b090d92 0x3bc075862310ee 0x206c4a88109113e)) (q (w 0x217c1bc8ca092a3 0x206c084889f12a2 0x904103868a8213 0x3944cd817c840f) (w 0x3bc4ff80eb01d2 0x206e084837306ea 0x24a442e8d430e61 0x4241b9837101de))) (q (q (w 0x3bc63889299036 0x74467a887c92a3 0x3bc049892901d6 0x32416a810906e2) (w 0x24a4075813d018e 0x6b4077881b12a2 0x3bc4a8808d010e 0x27fe5e98cf492a3)) (q (w 0x204c03e81930f11 0x4bc3e8813d0282 0xdd440d80ef12ca 0x3ac0bf89510212) (w 0x282a4a8c0ef1252 0x3ac6388b09811a 0xc040078d3b0282 0xdc44a88beb05ee))))) (q (q (q (q (w 0xbdc40d810906ea 0x42607789290602 0xcb40d1882905a9 0xcb6231814e8603) (w 0x206e67a81d10131 0x3a4a8cb571a61 0x206c17a8c0584aa 0xb545b881e712a2)) (q (w 0x3f450580c9018e 0x206c4b281d29037 0x2dc44a88cf503a2 0x31c06482d503ce) (w 0x253a0e9c0fd1416 0x2eec0e9481b92ca 0xf342ae41d381fa 0x3f40e9817a929f))) (q (q (w 0x73c14d82d483a7 0x2546084881b0626 0x2ad40bf85d113fd 0x254400382d519a2) (w 0x20a407e81d303da 0x206a5ddc1d301fa 0x74c5dd82ff1a82 0xde442f41d381fa)) (q (w 0x34fa40dc95510ee 0x324a5ddc08d010e 0x90c65ccd3b06f2 0x74c40d8309061a) (w 0x3344121800e99a3 0x74c40d8309061a 0x34c60c787d299a3 0x31fe3c5817b18fe)))) (q (q (q (w 0x217269dc18f0fa9 0x33445c7883d06f6 0x32643e9483d83a6 0x3ec63e8c99849e) (w 0x1ebc40d817f02fa 0x74c1bd88410212 0x3d463f4cd186f2 0x3344046899b0102)) (q (w 0xdec42081090f5e 0x6da63fc37903a6 0x1062668c67b0e36 0x4ac53b4d3f87ae) (w 0x20f412483109aa3 0x31fc42e8b8f0212 0x58a41ec1d31036 0x355627884ff0812))) (q (q (w 0xa8c1508d57956e 0x1ec40c787d5107a 0x1e3241ecc7f0212 0x21745c7883d049e) (w 0x20f60e9881b18fe 0x441b9824f03b5 0x3d407d81410e62 0x31fe41e817f02fa)) (q (w 0x4253bc13d14ed 0x35660468081010e 0x35640bf80fd18fd 0x2bca63fc83d14ee) (w 0x3f45054d5b98a2 0x357e0e782d49abb 0x3586184830d0011 0x23434f83731335)))))) (q (q (q (q (q (w 0x3ec508499b8452 0x29dc4cd817f02fa 0x3f4584817e9423 0x358e0c787529613) (w 0x358c3d54d65825e 0x5f407d8141025e 0x29dc63f810902fe 0x359463f4d67907a)) (q (w 0x21c04681090f56 0x359641e8a771ace 0x33241288cc10e6d 0x18b431789af0ec6) (w 0x20840338c7f0c46 0x359c043808d0126 0x35940bd883d14ee 0x2c240a0817a98ff))) (q (q (w 0x29dc63f8a1101fa 0xa6c1444b09907a 0xcac0bd4c7f866a 0x5046ad8a0a8657) (w 0x3f453b832b066a 0x18bc5848a0f058a 0x282a195c83d0c52 0x356e07e807700fa)) (q (w 0x282c0478c5113fd 0x2ab40bd8141028a 0x283c07e832b184a 0x3f40bf883d1612) (w 0x20f2195cb09141e 0x1d6c5074d6594ee 0x5041804d679612 0x3f41958d651ace)))) (q (q (q (w 0xc06584883d141e 0xbfc649837f1359 0x11ba195c30d0612 0x9424684790c52) (w 0x18bc53b80fb02fe 0x1cc41bf8812935b 0x8741448141135a 0xd4418482ff14ee)) (q (w 0xc0441e8b090656 0x21341bf88668657 0x204c1bf89d89acb 0x2b4e56988be9acf) (w 0x1e7a6b4c5d911e9 0x236a6b5c7a30bb2 0x35746b34d6d8bb2 0x35c6311883c9adf))) (q (q (w 0x215c63ac4d718e9 0x35ce3e8885b10b2 0x21c24d6c9ad1079 0x1f4c439887518ea) (w 0xcdc1a98d7306fe 0xcac6b8830105ae 0x3f43178d650c52 0x26b46b7814102f6)) (q (w 0xc06584883d14ee 0x31fa195c29b0669 0x5f407e804d0602 0x26b46b7814102f6) (w 0xc0641e8b0914ee 0x215241ec62d0421 0x212a4d6c86f06fe 0xa22584c86506fe))))) (q (q (q (q (w 0x2c2263ac3350186 0x327a63fcb6f0602 0x2c2264fca0f069e 0x11f427a4d6f94ee) (w 0x2dbc6b78d669ae3 0x35ce0bd8b6e9adf 0x35cc584c0fb1611 0x63c3d74d7396de)) (q (w 0x1e2c5b787d3131e 0x283c64f825b06a6 0x330431688529aeb 0x35d41bf87891092) (w 0x26b40be80670112 0x2dbc4f9825d04b6 0x35cc6b7862f1aca 0x327c507834f06aa))) (q (q (w 0x35be63f8a0f0716 0x20541dd862510e1 0x21ca1ddc86310d2 0x175c63b8b319662) (w 0x297c3b285af0c82 0xeec25f87090e06 0x2184330865f0caa 0x33044368869102a)) (q (w 0x1e2c21b8835141e 0x5fc0338863135a 0x14e443543bb96de 0x152c59848358742) (w 0x1ce432085b10bae 0x107437a8a1d13c2 0x135c21b83bb106a 0x19543e9878b10c6)))) (q (q (q (w 0x26b450786610cbe 0xeee5b7817f00ce 0x29b406c811317a9 0xeec1bf87d10f12) (w 0x2dbc0bf8ab5004a 0x283c4f980131aca 0x97412d81f11612 0x45463f81e503de)) (q (w 0x50409e8d67025e 0xd5419b8b6f028a 0x77c6b78a0f069e 0x2a5408940d9993e) (w 0xe2a019c0e90066 0x3665078c7f01b2 0x350c0bf80fb0f71 0xd3c1c543bb811a))) (q (q (w 0xeee1dd80d8906b 0xe2a199c3330481 0x205e3d780ef102e 0x254c06c8229062a) (w 0x20d469b48698776 0x21a41c087a701de 0xeee06c83bb12a6 0x269a434c53d0a65)) (q (w 0x92412189ad906a 0x254c06c87a701de 0x3bc1c0881681df 0x364114831512a6) (w 0x205e0a0817c81df 0x2fb44f9c0d9198a 0x1d8c6608826952b 0xd544ce862d0c5e))))))) (q (q (q (q (q (q (w 0x94439b838b00ce 0x24c4108d590452 0x27540bd4b09810e 0x281c4ce49d5810e) (w 0x1cdc31687631982 0x20844ea8a0d04a2 0x24a4114899b1ab2 0x364049808700ce)) (q (w 0x1ee2494ca951406 0x9f419a499d94ee 0x90c124800f069e 0x26743d5427d847a) (w 0x3bc49480d9010e 0x4f40be499d8776 0x24a440b87aa93ab 0x27544ce83bb01de))) (q (q (w 0x324a077c0ef133a 0x18a1ddc9a70702 0x205e0ad815f081a 0x24a606c899b16c1) (w 0x5ea4cdc08d1611 0x2344cd83010206 0x364097892902fa 0x3562494c0ef020a)) (q (w 0x36404680871ac6 0x266e0be892901de 0x267606c8a1110c9 0x28444ce83731121) (w 0x10dc393499d81b2 0x1c9e32f865507ae 0x266c0bf80270665 0x3562503c0d9011a)))) (q (q (q (w 0x281c3a989f3031e 0x364494899b0282 0x266e4ea892981de 0x27561cb839909e9) (w 0x9f44cd49f3965a 0x24a409e899d01b2 0x21bc1c088089253 0x267631688069337)) (q (w 0x1e2a503c579100d 0x134c68a4a118312 0x176432d865509fe 0x3641278a10952b) (w 0x24a44a9838101de 0x16bc48f860e81df 0x196c32a8a950866 0x202c54485790cbe))) (q (q (w 0x203c40382d70c52 0xe2c184880d0c46 0x90c12483bb069e 0x3644a982511336) (w 0x366316892901de 0x14ca1ddcac9169d 0x24a631686290a22 0x2c9a4cdccf1070d)) (q (w 0x91c4d34b098896 0x18942874b27849a 0xf345d34b318aea 0x31fe6358bed8c36) (w 0x1c4264fc5990b61 0x16b203fc07b00fe 0x64c3c14cf18a7e 0xf5c2604d158f96))))) (q (q (q (q (w 0x35962a788049ac7 0x300e33385791805 0x7cc6b3c3cd0abd 0xf419046198c32) (w 0x167c4938935046a 0x7fc2b4403d83fe 0xf341e189249adf 0x16242a8839c924b)) (q (w 0x111c042842c9ae7 0xdac0da836c9aeb 0xdb61e5855e86d7 0x35de0bf823f05a5) (w 0x5f20e9c0fd03a6 0xb3c4ea84cb047e 0xe2c14e835b06ba 0x90c00644cb85ea))) (q (q (w 0x35ee0d08d049af3 0x1b226bec0fd1121 0xe6c22946c981e6 0x50c0d043998732) (w 0xf942684d7f827e 0xf5429243e589c2 0xb3c061828a87ab 0x16343264d8185a6)) (q (w 0x5fa6c1c39b09d6 0xd6c4d34d85810e 0x22c6634d8786be 0x36261cb83c6998f) (w 0x362e12e8257134d 0x1fd44fb85ff1ac9 0x11142288d209acb 0x360419382ce9b1b)))) (q (q (q (w 0x364609e8a0a9b1f 0x364e07e89690282 0x1d8a683c3971a0d 0xc246b0800d001e) (w 0x95c6494d61861a 0x96c6494d9584ba 0x12644324d9784aa 0x366e57484fe9b33)) (q (w 0x98a139c4e104e5 0x25826cecb131612 0x9cc58b49618b3e 0x39407489d884e7) (w 0x16d611185b49b3f 0x352a6d0c4890189 0x32426240ef81de 0x33f607e8cfc898b))) (q (q (w 0x367a03fc08300fd 0x13e45d44d4b81d6 0x2bde3338af69753 0x30ca5bac00f16e9) (w 0x199c56d4c338cca 0x367e0748bf695b7 0x357a5ddcbbb1315 0x3c65c4d5f81fe)) (q (w 0x2f6e27b8bda9973 0x30420dfc5f9037d 0x25a46814c118792 0x67e0cf8a869a07) (w 0x2fd2543c5971a4d 0x1c60d4bf58cca 0x331e0028cc69837 0x1aa2654c6671951)))))) (q (q (q (q (q (w 0x844ff46a98336 0xce0d9803293ff 0x2be249dc66b1275 0x19945a24af9800a) (w 0x2e8e1cb8ba2968b 0x322a2c0c5170b01 0x145c63b4c8b8a2a 0x2eb628a8bac98ef)) (q (w 0x252a601c5931805 0x19ac304494b8b3e 0x316e1bd8c5a8c13 0x2d22693c59f1add) (w 0x1c0194b498cd6 0x1fc627b87f08067 0x252a65bc093196d 0x13241f8494b8cce))) (q (q (w 0x845d843f180a6 0x35be0e78c189763 0x52600280070291 0xd6c069812b102d) (w 0x32e469880d38016 0x1e2c4c582430492 0x210418a881b049e 0x31f240bc37906f6)) (q (w 0x5fc0be8379190a 0x2eec64c83151316 0xdec42087af102e 0x36641bc83151036) (w 0x140c292437986f2 0x15ee2bd89ba902f 0x2d0a642c3d717a1 0xc044484c9981e6)))) (q (q (q (w 0x110c4e54d3185a2 0x25a444844439606 0x282c0658cbe9b33 0x21626d1c30105a2) (w 0x369616b82ff0c22 0x369e17d82f517d5 0x36a6145800714b1 0x212a6d5c29d05a1)) (q (w 0x841694dad8602 0xb3c0e88ba69b5f 0xaa414e861b0792 0x2e9e0958a8e8793) (w 0xb526d8c1d117d9 0x36ce34f80f30506 0x6826dac3711121 0x36c41694db7801a))) (q (q (w 0x14cc5f7855e9b73 0x36f607b87fe9b77 0xbce34b86c705e5 0x3a34bcc3709fd) (w 0x14fc48246c79932 0x2fc45474dbf91e2 0x4b40be4dc181e6 0x328a6e2c0871b87)) (q (w 0x2c6d14dc79636 0x196c5284dc981e6 0x35fc4b44a518cbe 0x368c23c808708de) (w 0x7440e780fd197e 0x295c30f8a889b97 0x8741074dcd9016 0x37464b8884a9b9f))))) (q (q (q (q (w 0xb4a6e9cda70715 0x36b26eac1e51ba2 0x375e18a8a3b06f6 0xe2a6ecc5110a61) (w 0xdc4422821f1b5a 0x376e1bd83151476 0x1f443c489db17a9 0x30d45b3825b03de)) (q (w 0xc5451d838b06f2 0x2f561bd8371108a 0x14e44f981cd173d 0xe2c0f483c30c4e) (w 0xf0c33e4b9f9b4e 0x2e7c28885310c62 0x297c2d7843309fe 0x214c2bc8adb0eda))) (q (q (w 0xe2c19b86550cbe 0x369c5ea885b062a 0xdec1bc8371108a 0xa746e882d0973f) (w 0x21146d3831506de 0x30d61bd837906e2 0x2fac6e8c1e51b1d 0x2e7c3128c3506b6)) (q (w 0x21146d38bd50716 0x2e7e1bd837906e2 0x6cc6eec1e51b01 0x13fc59681e91b3a) (w 0x376c6d38b9f09a6 0xdc4422831514da 0x7a629e837906f6 0x2fcc5e5862b09e9)))) (q (q (q (w 0x25c40758b1b1626 0xa741ad861b05a2 0x29b462f838b0552 0x369c29e83151476) (w 0x95c12e8beb06f2 0xdc442281e910aa 0x2f541b741e986f6 0x211418a838b043e)) (q (w 0x36924b8c37b06e2 0x21141bc865b0caa 0x30d25eac37b06e2 0x6cc0da838b18be) (w 0xdec1b8884512e2 0x31542638d0e92e3 0x13fc1e181dd0852 0x212458d84331706))) (q (q (w 0x215452f8a870b62 0x95412b875d0f12 0xbfc6d3830117aa 0x197c32a89710212) (w 0xdc442283151476 0x7a61bd81e906f2 0x35c2698bd717d1 0x7944ed8b9f05a6)) (q (w 0x87c5f581ef03e2 0xde45ac8dc10716 0x21541b8884503d2 0xdec53683151476) (w 0x2d645f549719bae 0x25c412b825d1b4e 0xdc4422837903d2 0x9e416641e986f6)))))))))) (w 0xe2c14e8d0a92e3 0x37541bc4b9f85ea 0x5eac37b062a 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14499438098204019736582),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(15,7674741834561635860620),(23,12214722614),(25,6789163014883785252999),(30,124825538757698402338070539),(48,6936754980772325261457),(63,932325396946477086),(74,62871780463815627778539664),(92,104575551798932477927702547),(94,87421241958547),(98,119861130453143),(103,8671010164368872169677),(105,58337349292467098156687504),(108,12550848575),(119,12214329375),(132,12416393279),(163,12885680192),(164,837756402579759239),(165,981886983952629915),(166,116562259992776),(188,716158662482223246),(203,80273610948643),(207,29922832695026112912244742),(208,91819019944070),(209,94018043199622),(210,98416089710726),(211,124804368777350),(212,14905419600110310195234),(213,92918531571846),(214,95117554827398),(215,99515601338502),(219,194621209362531),(223,108203325463027739284398121),(226,10847144912192706764806),(228,1044962122311000233),(233,7932937721842857402431),(235,8523413684433464967302),(236,15680227917992938782762),(237,7084391984856363483200),(238,113812742332555),(244,127005270466619),(257,10994520702001000833034),(259,6862977020473640075402),(261,1058448728514674830),(263,837765199746654346),(264,1053937981860438154),(265,1053944578930204810),(274,66498447057536491931697290),(275,8744747586222053105812),(313,995408779561132086),(314,11289920813158069854226),(318,7121285481799808606351),(322,837769598330101906),(323,1089973376620331187),(324,56826413423925238221193362),(325,1089973376486105234),(326,1089973376620322962),(377,2028399433919380983149711151349784),(384,118209916428351),(386,105565666492480),(405,6936818046562083356826),(406,601703846640862854327546560650),(409,842269348727054478),(420,1012672734756945604285477224482),(436,864795044787683484),(437,1135012671898730652),(438,1117024664621293736),(444,12214329403),(458,30226244894692669781499910),(460,1080981022584717456),(466,1468216364308684806),(467,1468229558448218118),(471,1085494518957662409),(476,69823804974949734867583110),(477,15385147569556775780426),(482,1049465171377447046),(483,1671321),(484,616566682824886558957763993775),(490,115154538245347964873359398),(492,127007620407462),(494,12175256455500821782538),(498,986403780873633931),(504,1053963822531436699),(507,13355938164155175641165),(522,95663820357678),(531,120407194714251),(543,1058459725644046478),(545,596756620066319953411897024646),(557,1522266157712302098),(560,2535581007247903430780451551420442),(562,13688060629973163999288),(565,66498742214450520209424524),(584,932356186829086859),(585,136905372819688),(589,16711868620),(590,119861129502799),(610,133055739748507),(613,66800567994121238686851231),(622,247616118703174372530829410332),(627,121510733349021),(628,120407194837142),(642,194620672491619),(643,194621209395299),(644,136355079839911),(646,15705358563),(647,16242229475),(648,16242262243),(675,819750800968704143),(689,1094475876803010707),(701,153825742750172195952898288667683769876514),(704,2535581007851665260734022372622370),(706,936862535235526815),(707,139104396075209),(709,15975159623998677270554),(711,623996742093032377856596467912),(712,138554573168849),(730,15906717905),(755,13724936103172250435636),(759,136355885498548),(761,14056842373115293614106),(772,124523824063859528525742160),(780,16108036281),(805,136355885326525),(817,15643415500136571977790),(824,14351864145614343323654),(825,8486466158039661658246),(826,14315123789751604543522),(827,14942159955973048975366),(828,15089733908562725388294),(829,15089887040847405711394),(830,14832853192),(831,316950433453563861907475497016),(832,284754923200821343185946230806),(833,10588926528356308271118),(834,3547451),(835,1058442130840871051),(836,8486322025257252274310),(837,8633913992245169733770),(841,1135013221050056750),(842,10589007623940154835006),(843,13960306888),(844,14647165183078376472610),(845,15938563405315924803646),(846,3187043),(847,7084337941660231131200),(848,3186983),(849,3350823),(850,2028384577127457100133599765872650),(852,163425616307353245215308726278),(853,98416962224275),(856,316948317427443050603918704654),(858,3547439),(859,70730204160228680669446282),(861,3383607),(863,11474370243894366781478),(866,3547447),(867,6789226072426199376019),(868,100616455315603),(869,941366134929875094),(872,12802319643320634392602),(873,118208171458695),(874,80273610948675),(879,3547457),(880,14647165200672710262850),(881,2028448957264014187361744988487686),(882,3285347),(883,3318099),(884,14942313105852063088706),(885,15052993570294320398402),(889,3023183),(891,3481935),(892,3514703),(894,247615211787444229074806390802),(895,80273610948709),(897,3383643),(898,3416411),(901,3514715),(903,1044962122311065775),(904,711649014735487006),(905,11622025292067889725502),(906,1035908187906162790),(907,1089951383434608754),(910,14228750535),(911,72542670444344602361274512),(912,3449191),(913,3481959),(914,2941275),(915,279807093823638639889791402001),(916,11179222364007808188458),(917,2974043),(920,6899902026121131114550),(921,14765645969),(922,106115490029721),(923,1080944184179867760),(927,3023169),(928,2231330005192241800838497230733354),(930,3383667),(931,3416435),(932,3449203),(937,702641815480746012),(940,14228791503),(941,118209782210714),(944,1116972981198831736),(945,1053922586415644778),(947,2596457949944826978045973162868796),(948,14056995509797550538814),(952,13614273652028521300030),(953,120409073901718),(954,2596457949944826978045973163114558),(955,15495841547546895564862),(956,13577348635934796931113),(957,15790989452726248390718),(958,1441220604597854264),(963,11437526296992653131814),(981,684627416971264024),(999,94905289007684416478355482),(1016,316948317316753594907674402878),(1032,127008760471591),(1033,783706608773414958),(1035,886400735683257500131486654502),(1037,105565600006207),(1038,2535581007247608269365023877750798),(1039,66800715536541482602315915),(1040,927821796849270862),(1042,117659825176744),(1043,981864992377716826),(1044,91819892457607),(1046,114363102478407),(1048,1135039612953878729),(1050,106115422945461),(1052,623996742093032377856596476104),(1054,842268799374024842),(1055,1135006073687965820),(1076,127008760971369),(1155,126457662546031),(1156,13208400242012188368963),(1157,1810641),(1158,108203325476542386793103430),(1159,131956831797359),(1160,3383655),(1161,11474370243894366748686),(1162,2941231),(1163,2629935),(1164,932357836364963985),(1165,41875712367843886710728734713403719710),(1166,3449209),(1167,3088753),(1168,38690090862213657866854480),(1169,2535581007247497584407427622076442),(1170,133606435250377),(1171,3383599),(1172,127558852501670),(1173,1693419988130340967),(1174,15237587130514961842238),(1175,14056995511447355031608),(1176,316949224417054772338388090936),(1177,4464634545523806453830),(1178,3383611),(1179,118208171548814),(1180,8634058125577939419337),(1181,4464634545523806421054),(1182,132506990542953),(1183,9150666051479267770566),(1184,14228791499),(1185,116562125701262),(1186,316949224417041261540177215544),(1187,3547423),(1188,91277958128505568962666538),(1189,309519165923712735831820460046),(1190,100617260548135),(1191,136355080093864),(1192,5030513006902576582803109593538623),(1193,105565331374143),(1194,102266795728959),(1195,136354878636151),(1196,131956831281259),(1197,136353804632183),(1198,136354878374007),(1199,129359785610246975551946814),(1200,11142315339769518088206),(1201,747772005199160333168063791118),(1202,102266258858047),(1203,932354533937168400),(1204,968374535870169230),(1205,94905288935628472513347613),(1206,517286693199637728055689100903967705489437),(1207,936862535705477259),(1208,6789226077373867409555),(1209,1135043461982617785),(1210,14020088512500382261301),(1211,8892375600151817486536),(1212,3023207),(1213,2596457950851595143245139148595256),(1214,4612231016111888195640),(1215,837771247731761298),(1216,2629947),(1217,11843088951487737774122),(1218,132506990739663),(1219,1040449725315334286),(1220,559606930624056423382736355374),(1221,102266796490815),(1222,118208171557017),(1223,87421510426678),(1224,788217356300263502),(1225,113811198828698),(1226,117657543196806),(1227,100615985512601),(1228,932356186828955793),(1229,2596440602764017399259756090507302),(1230,102814941265950),(1231,12953550905),(1232,2744623),(1233,3449143),(1234,11843386224800560807996),(1235,810742502202261534),(1236,3416379),(1237,2580767),(1238,58337570707446325763620894),(1239,1134987379708313724),(1240,864771402066083904),(1241,837749804301860922),(1242,1135011022429913244),(1243,9298028310144627409052),(1244,10884029409635961733186),(1245,2028448957264014187371642338213922),(1246,121510733422799),(1247,1040449725382910154),(1248,16980238489),(1249,16980353224),(1250,1139528363737342043),(1251,3481903),(1252,11843305125368557781006),(1253,932356186829086879),(1254,132505044336838),(1255,117661569892447),(1256,9150670557827942711496),(1257,8486326530506415587462),(1258,1135028616763613340),(1259,105563719983163),(1260,819735405792378934),(1261,869295344068010120),(1262,1117010368218447929),(1263,1040432131183337622),(1264,3416445),(1265,3514655),(1266,932341340804694166),(1267,113810125045899),(1268,121510733381832),(1269,113812004135051),(1270,819739253143093302),(1271,869295345141727379),(1272,9298239983175135625327),(1273,138553096478876),(1274,12215066743),(1275,1116992773750186014),(1276,788223404419539083),(1277,21270183513566808711825870972300435470),(1278,96217939001483),(1279,7933045820878834753671),(1280,87421510426771),(1281,102815008759955),(1282,127008760971335),(1283,8633787863964255625246),(1284,7084265876919165763648),(1285,824241204979908742),(1286,842260551895662682),(1287,105565331505215),(1288,819734300642762777),(1289,968389379277111431),(1290,1116998272918937664),(1291,8486326528306385674374),(1292,292171985335607490481387421718),(1293,120410952949907),(1294,3383631),(1295,138555109851265),(1296,1134993976173994014),(1297,136352327803005),(1298,1040449725382910094),(1299,136353804197953),(1300,136352327802993),(1301,16175038669),(1302,1121524414682103910),(1303,113813212225695),(1304,1040437629479739567),(1305,954877484105007302),(1306,954867036932235413),(1307,14698602704),(1308,837771247530205330),(1309,102266259619903),(1310,927837191353917486),(1311,119861130018911),(1312,1080992564033478686),(1313,1044962120432017583),(1314,1040432130981970062),(1315,1053955573106466846),(1316,1134992872366907451),(1317,927847088032440384),(1318,105564794503231),(1319,1117012564959494239),(1320,108203325476538536287526950),(1321,5030631862443535623144077128941598),(1322,1117005967889727583),(1323,8929278060856559296542),(1324,1035923583082487942),(1325,131957099716711),(1326,133055269232743),(1327,3481969),(1328,131957100232815),(1329,3383659),(1330,37783396492999086157127754),(1331,2393477855931832759431817549103130),(1332,309521583996834513707028054072),(1333,1040445877024710791),(1334,14295613486),(1335,1116994424628682904),(1336,13614192581737469198378),(1337,11476918411),(1338,2040012),(1339,118210050646163),(1340,3121515),(1341,3039601),(1342,287236849347511855567058911254),(1343,15200693644017347133496),(1344,118207566995527),(1345,105565666361408),(1346,8043708243432174247961),(1347,13577380161131920351249),(1348,9298275992726473170974),(1349,3088755),(1350,10670530583),(1351,100615985512595),(1352,120408805466259),(1353,8080637775221026275462),(1354,515020839739211193444192477240),(1355,92368641532038),(1356,120407194837134),(1357,3121521),(1358,936862532081139847),(1359,111830250545372059864285234),(1360,128655344099466),(1361,32342381664412427180392462),(1362,11179006164834193915946),(1363,1116976274834137143),(1364,9150422825756194070571),(1365,132505379938511),(1366,1094477526070509718),(1367,94906986144187786790887450),(1368,117661570228383),(1369,3121467),(1370,113810125013127),(1371,1761484),(1372,963853891261636663),(1373,7084261359569871495198),(1374,111829992263922432835280951),(1375,869290945954054174),(1376,3481963),(1377,2231332483791665460843981494894618),(1378,94904919870141509616984090),(1379,109411845445267745006903343),(1380,3416427),(1381,1085481323139809415),(1382,2596440616365613470554450263687210),(1383,1085497268072218825),(1384,132505110683753),(1385,9298248997517256466510),(1386,932332543839166510),(1387,113810125037703),(1388,76171514199766513923891408),(1389,14020088508102268911676),(1390,981870490875461722),(1391,9150449786876590481433),(1392,968389382498336903),(1393,968389382498779286),(1394,7084252354570109820987),(1395,316949224417054775087435759672),(1396,14430118095),(1397,13893214406),(1398,9150449853405299318936),(1399,131953543463056),(1400,118211393192086),(1401,118211594215559),(1402,14832853207),(1403,1657393389933256784),(1404,515043509754858294182025461899),(1405,69519986937908557633470598),(1406,14832730312),(1407,1040449725315760270),(1408,106115221594291),(1409,936862535503962271),(1410,16711901392),(1411,869296994879168658),(1412,14228791441),(1413,16616688732438838669006218255830958086),(1414,1117012568180719711),(1415,8043708237934213775455),(1416,9150454358654328406168),(1417,16174973137),(1418,87421510361227),(1419,981897980679020598),(1420,981897978665754648),(1421,136353804820632),(1422,119861130412127),(1423,136905573728361),(1424,284754923200816835188272349198),(1425,87421577486478),(1426,10671513742),(1427,1085466477988134942),(1428,106115490046121),(1429,12953518253),(1430,1802441),(1431,16980336841),(1432,1062978720112394410),(1433,981902376980406299),(1434,114852675792881974398910493),(1435,2596457949944605545035852962816056),(1436,117661570228358),(1437,113810125013131),(1438,1058466322915647686),(1439,133056142303399),(1440,14765629585),(1441,828762948898046099),(1442,37783396492997436016934968),(1443,2596440616365613605679483058634778),(1444,114852565094406983399596124),(1445,106115020071065),(1446,9298244509318241820880),(1447,13356005721448725102666),(1448,118211594076231),(1449,1058470171474796714),(1450,702645114417438744),(1451,1040449725517127830),(1452,106115221594269),(1453,114363102093451),(1454,138555110105273),(1455,936862535235395729),(1456,102815008792718),(1457,716157013214765195),(1458,126455515504774),(1459,139101174431901),(1460,15348267594957219151934),(1461,106115422945437),(1462,15200693646216236204092),(1463,100067236364351),(1464,118209782210702),(1465,21270183525946209141573162417326088221),(1466,98968060395688),(1467,2596440616365613470553899903827994),(1468,309517654766505787482681237533),(1469,2596440616365613470552250971996182),(1470,2596457949944716297580981149892670),(1471,111228886720091576758796392),(1472,114363102478471),(1473,112163609231406),(1474,132505044336775),(1475,1802321),(1476,130870573684138420438614038),(1477,8671005660219488985293),(1478,8486331036855090659496),(1479,102266258841655),(1480,15906504909),(1481,100616656699542),(1482,869295345343209638),(1483,1044962122311065769),(1484,916182623360171380288575553586),(1485,1044962122311319758),(1486,1040455772629557383),(1487,8486371569251938320543),(1488,94904034426425421198606367),(1489,8486488679886492393677),(1490,16980246728),(1491,100615985537171),(1492,12765561280205473407007),(1493,916182623360171380288575553618),(1494,2454431560583041301546289728946210),(1495,2596440616365613470554450263687194),(1496,118211594018951),(1497,1745104),(1498,13873000952519625457780),(1499,1121528814205984976),(1500,108205022599515166275854434),(1501,6863008546769201127487),(1502,10671538315),(1503,8117436689975294009492),(1504,76473708761179823231574216),(1505,10671472667),(1506,10670530575),(1507,70730683825120790760251596),(1508,8634058125577939419334),(1509,9298244509318241714380),(1510,16175038671),(1511,864790096045736000),(1512,316950432973840415854866948125),(1513,1040449725516931207),(1514,828758000289701947),(1515,990879339733221515),(1516,12802616912785301028926),(1517,104576695564619044209549341),(1518,101167352135849),(1519,1094492920239800467),(1520,262474119589653374185372729350),(1521,13758603409),(1522,13614273655877214765116),(1523,37783212016548399215534140),(1524,6752292044734167334958),(1525,810743601982406702),(1526,9187577558973266985127),(1527,127008761258150),(1528,828762947153215635),(1529,16175038676),(1530,37783396492986988710264861),(1531,87421241925767),(1532,113811735699591),(1533,10671472663),(1534,8855306451275415355536),(1535,12953518141),(1536,114855074135334932053917804),(1537,309520677302469803284835729470),(1538,869293695404499089),(1539,106115490046105),(1540,9298244509316631068873),(1541,8117283551094953418892),(1542,544757697290793402271456731276),(1543,16175038679),(1544,1139543211507310793),(1545,1094477526137757862),(1546,8560329705972183711912),(1547,9298244509318174605513),(1548,8929061901822569136274),(1549,8929264565456209174663),(1550,7121294492848293650486),(1551,136902151209113),(1552,1139547610493149365),(1553,2596440618179777179421165010698302),(1554,842273746773524627),(1555,1085496718383546573),(1556,113810125045905),(1557,131957033582792),(1558,136904768422005),(1559,1044962122311327951),(1560,1035945575999725770),(1561,14020088512500852293692),(1563,14832722120),(1564,114363102478351),(1565,1058460275534053515),(1566,9298244509318241714379),(1567,9187564043225576104141),(1568,1058460275534569670),(1569,70730204196260227071967433),(1570,8634058129426297249993),(1571,134703127920821),(1572,113812742193227),(1573,1135040712935071945),(1574,9187564043226314367183),(1575,900812294048522374),(1576,133055538421906),(1577,1040449725315375251),(1578,1117024664487215302),(1579,12215181455),(1580,75264524597067373482729677),(1581,1072111691360845350930693349418),(1582,16980336848),(1584,16711819471),(1585,16712081617),(1586,16980582608),(1587,139104395944143),(1588,16644964585),(1589,138554908754100),(1590,9298280542513306992820),(1591,1121523863249158325),(1592,100615985504398),(1593,8117414170877511278732),(1594,56826413423925238221193367),(1595,2535600817311215543840439949131810),(1596,13872496541111129808921),(1597,104575551798932480008347677),(1598,6715331001493094449206),(1599,623997044361407791257462669479),(1600,9150404751430072582169),(1601,87421510344839),(1602,2596457946922180315549132560752669),(1603,114852675792881974466011165),(1604,968387729405624455),(1605,2535600816102142132265419658395682),(1606,936862535503962251),(1607,14832697501),(1608,124826313759667769133744190),(1609,819754099772031030),(1610,111830250545372059864416338),(1611,990895282651816076),(1612,828762948898119827),(1613,8966158069548157419667),(1614,114363102462150),(1615,13577380161131920359471),(1616,139101106339898),(1617,13960315080),(1618,74962293182699961126068424),(1619,94905289007702009469853725),(1620,309519165923766777377276010522),(1621,986403781008212107),(1622,111829992268435379385229367),(1623,1085481323207401670),(1624,96218677100583),(1625,15975375797879497375758),(1626,98416425255046),(1627,70730204160225930347012234),(1628,6863008549519725232191),(1629,968387731083485319),(1630,114852675792886373519163437),(1631,8486470663288824971398),(1632,309519165923762284773838561294),(1633,1040432681274695830),(1634,788210208669253766),(1635,7933036814229268979851),(1636,8043748777478558138458),(1637,11179006164834193850394),(1638,968391031765778567),(1639,28714202090876157005479950),(1640,282281160255261575416230772770),(1641,127007486189734),(1642,5866749245605387747352),(1643,1040455773166624934),(1644,108206203191135883620007974),(1645,69823804979453883109982342),(1646,599232499111764944048062873743),(1647,111829918476951087208980562),(1648,15237289861050295271450),(1649,15975375797879497375782),(1650,767558491911644794567556259878),(1651,118211661652110),(1652,11843305125368557813798),(1653,936862535705018507),(1654,1044962121573064870),(1655,132506990543049),(1656,111225898316026438419841127),(1657,13060772240176380764199),(1658,8486470663288824971407),(1659,127008760782983),(1660,1053962174002225353),(1661,15385116045458291703858),(1662,100615985488010),(1663,13577744960948678803564),(1664,963870386017198219),(1665,824246153319137418),(1666,828762947891486858),(1667,9298244509316563935374),(1668,11142585582135640711210),(1670,11585118260682304167978),(1671,1022436975872401546),(1672,8043744287073070301279),(1673,9298249004114326233178),(1674,711654512695713822),(1675,16711909583),(1676,114852675792886373922201660),(1677,515045625707084013109853143180),(1678,126458200121478),(1679,111829992268435379989569586),(1680,927828394320977935),(1681,927837191353647150),(1682,136903023378527),(1683,13355929156955920621615),(1684,815247750492995727),(1685,14698545352),(1686,102815008792726),(1687,7600896314770914394139),(1688,58035191651561332994998335),(1689,1089967324742025232),(1690,8929034874177625145458),(1691,106114953109639),(1692,869293696142925970),(1693,837755296490397713),(1694,842253403929231450),(1695,826977195650700046106884694086),(1696,96217938968711),(1697,96217938993287),(1698,981886985562701887),(1699,120407194804371),(1700,133603548201018),(1701,716156463526002742),(1702,837768498281513018),(1703,69520983188199221979299904),(1704,118208171581587),(1705,76171477315281166303436978),(1706,112712559599764),(1707,118210117738644),(1708,788217355763310608),(1709,7932924197847889485967),(1710,7932924197847889428614),(1711,968374537145409671),(1712,9187532497135450030186),(1713,104576031423286146071388186),(1714,8892380082307343507486),(1715,136355549880488),(1716,8929278042715825545322),(1717,9298248963432396005392),(1718,8929205985121787617370),(1719,73146875099735434166681735),(1720,1135028616763637916),(1721,8892398125847945208020),(1722,113813010899089),(1723,828762948495466646),(1724,869293695874433163),(1725,6789226065277897228422),(1726,864791744440623168),(1727,986380138286637190),(1728,8929061902373466046630),(1729,76473561182725833286451372),(1730,96217938968715),(1731,7121294485151041167390),(1732,1646745),(1733,1085473625149259806),(1734,1085482419764977679),(1735,8929075413172348158118),(1736,56524034291472454583926918),(1737,7932942225441410891910),(1738,1085473625283657782),(1739,869294795721416758),(1740,7084373970457786957888),(1741,14765711567),(1743,87421443252359),(1744,14631461015),(1745,4665486585323208845665267998572607),(1747,7121276478999942758446),(1748,599232499111751435999570624679),(1749,851281496925184150),(1750,833261599245983790),(1751,828762947891355783),(1752,75264635363083714307678375),(1753,601696894284332867983982583872),(1754,117660629590075),(1755,6641602578041531416710),(1756,75264635363083714307678358),(1757,9150666051479267508390),(1758,824245603362037790),(1759,9298276032309361516649),(1760,101167351980179),(1761,87421711663243),(1762,96217939026059),(1763,1117010369292337304),(1764,569517405434962017292922175551),(1765,4908875500567028962819576310153279),(1766,74962329751871753722552350),(1767,102266259726474),(1768,8929075413172348158121),(1769,7121289989798824869934),(1772,1089999768255258822),(1774,8929061902373466046633)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2242575,get4 s2242575 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2242575 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e7c5ea8b2b17d5 0x28ec1b8884503d2 0x36b418a837b06f2 0x7a61bd83151476) (w 0x6821bdc0f91af5 0x25425cfcd05039e 0x275c1bc831501f2 0x3cc07c8cc492a3)) (q (w 0x24c61ac17f17ab 0x2c9407c801098bf 0x8fc3644d0b82fe 0x2082685cd0b1ab2) (w 0x234049823f0d92 0x2c9407c88209af7 0x10dc6bd8c5f02fe 0x342e0f483791a16))) (q (q (w 0x5fc07980f91361 0xdc4685824f0102 0xda685c1e906f2 0x1e3c12580ab079e) (w 0x3ac581888f086e 0x5f40bf80530092 0xdc404380050866 0x12aa6bdc1e906f2)) (q (w 0x132c1c5855b18de 0x35e423e824905ea 0x5f40758051148a 0xc540bf84ff03a6) (w 0x21c21985a706f2 0x7a46858d7b0492 0x132e17a82cc83a7 0x3cc547800f018e)))) (q (q (q (w 0x35e6040817e9a17 0x35ee048808b0e21 0x2bc254ec0911539 0x73c388842d07c6) (w 0xbd416989ef047e 0x27be1248243134e 0x3dc6bd848b085d 0x10dc3fe87ff13de)) (q (w 0x74c4eb824f0f06 0x7a41bc837d0866 0x10bc24587fe83a7 0x36f46bd49ef86fa) (w 0xde41be81e913de 0x186c14f82d093df 0xa7c5f68a5295e3 0x195416982d10372))) (q (q (w 0xbd466181d30b4e 0xdf41248243134e 0xe7c1bc81e913ae 0x35ea529c9ef085e) (w 0x27bc529823f12e2 0x92412189a705ea 0x275c1bc837d03d2 0x14fc30d880c92e3)) (q (w 0xd1461949ef8a7a 0x28c6518838a94a7 0x90c4d38d9d85ea 0xde41be81e90492) (w 0x311c4f74da593ae 0x269c17a8da5100a 0xde40f482490486 0xb3a4f7c9d706fa))))) (q (q (q (q (w 0x6e46e68dad84f6 0x197c32d85270a46 0x92412189a705ea 0x275c1bc837d03d2) (w 0x1c9c18d84c29b9b 0x201c63b845507ae 0x189440785d51002 0x187463c85010c4e)) (q (w 0x3c40dc87a70a4a 0x196c13d82d1059e 0x1e0c3f787fb0cc2 0x90c4d382f5049e) (w 0xe842eb870306f2 0x275c12487ff1b9a 0x2474406892b03d2 0x16c439c89110e7a))) (q (q (w 0x27bc32a865f03a6 0xc6e1be89710ffa 0x2a24393c35d0715 0x2034495831b1016) (w 0x92412189a705ea 0x16c439e891d06f2 0x275c32a865f13de 0xc6e0e9837d03d2)) (q (w 0xc6c3f7c4970ffd 0x28c4402431b86fa 0x90c4d382f50636 0xde41be81e90492) (w 0x3684168431b93ae 0x14042ea862712e3 0x9ec16781b90a4a 0x175c3938a891016)))) (q (q (q (w 0x1cf4488891d0c16 0x201429f85b10e72 0x197c32d86551b4a 0x90c4d382f503a6) (w 0x275c1bc81e90492 0xe2a4f7c37d101a 0xbd42d389ef0792 0x7a41248243134e)) (q (w 0xc6c4eb837906fa 0x23b429f89008637 0x23a429f88f68793 0x340078cc493df) (w 0x31e612182491a6e 0x74c32f86551241 0x3400787149243 0x9246d0c2431a6e))) (q (q (w 0x196c32a89449b4b 0x36924a2c1d30cbe 0x375644a8dcd85ea 0x1d826ebc2f5001d) (w 0x376e004800d001e 0x7b412182f505fe 0xee61dc853a9bbf 0xdc41808ddf1121)) (q (w 0x378618d81e906f2 0x19ca5f8c0f317e1 0x35da6f1c00507da 0xc6c0f4837901fa) (w 0x36d26f2c3711122 0x37846f24de781fa 0xde43638b9e9bcb 0x9241218de10636)))))) (q (q (q (q (q (w 0x186a363c1e91bca 0x28c42ad4c47988e 0x1b1c121800d188e 0x169c6f28de10492) (w 0x31ba518c37903d2 0x34518838b079a 0x379412482431bc2 0x1432518c6c703d2)) (q (w 0x28c44684c478c4a 0x28c618d837901fa 0x9241218b010019 0x7a43638de51bd3) (w 0x37841bc8a3105a2 0xc6c6c281e88d8f 0x7445ba82d49463 0xb5c4a2853f1baa))) (q (q (w 0x90c363837906e2 0x5da6f0c1e90492 0xb4c5cf823f17e2 0x7a418d83791bc2) (w 0xbd464c8b9e82ef 0xc6c1bc8a3102ee 0x35dc1bc417783d2 0x2252518c31b03d2)) (q (w 0xa6c29f82d503a2 0x4240f68313128a 0xdc40bb8a3105ae 0x1b1c30081e906f2) (w 0xc6c1bc8de702ef 0xe8463b8b349463 0x50c45a88d3118a 0x7743ee833706ba)))) (q (q (q (w 0xe7c5ac838b02fa 0xbc448889e114a2 0x16c44a287390e76 0x228c46489210a7e) (w 0x20944ca87b91046 0x6e411f81d10592 0x1b1c0e9865f0caa 0x3f407c80f301d6)) (q (w 0x90c18d837902ee 0x74e0f48a310492 0xbc646785d911a5 0xb5c1678b011461) (w 0x74c1bc86c7128a 0xc6c0bb80fd104a 0x7a451882490486 0x37a4518492186f2))) (q (q (w 0x74c1b88dd5059e 0x5dc07980f90e2a 0x14fc1bc831b03d2 0x1442490c6c71242) (w 0x3434382f51b5a 0x74c4908dbb034e 0x3e451882430492 0x1b1c300817701e6)) (q (w 0x7a41bc85a70636 0xee46308b0282ef 0x25a413d85111b76 0xbd402a8051059e) (w 0x21c343800d0482 0x34da0e9c1d1000a 0x94439b8b9f05ea 0xc6c6eb8d048637))))) (q (q (q (q (w 0x944121824903a6 0x3cc0d741d383a2 0xa6c17c82d512a2 0x91c5e783791a0a) (w 0x7a40bb8899049a 0x25a46da431b86e2 0xc6c043824100a2 0xde40e8817703a6)) (q (w 0x36641bc41d383d2 0xf5c2b646c786e2 0x272c0298c349243 0x251636381e906f2) (w 0xde42108b710885 0x7a40bb889903a6 0xb42221c94506e2 0x2d6c61a49458602))) (q (q (w 0x7a41bc888f0886 0x2242221c6c706e2 0xdc40e983791b46 0x34c24a8c443081e) (w 0x91c5e7837904f6 0x7a40bb8899049a 0x372c2384a3186e2 0x28c46a781e906f2)) (q (w 0x2c02881430482 0xdc40e981e912a2 0x35f4221840f0d8e 0x2242221c37106f2) (w 0x110c34f80931b92 0xdc40f481d306f2 0x140e7831a86e3 0xc6e0f4837906e2)))) (q (q (q (w 0xdc61bc8c5f03d1 0x140298b710ce5 0x7a404981d306e2 0x7a4049817d06f2) (w 0x21c4b488cc86e3 0x7a418d825106f2 0x9e4265444382ee 0x342c39b4471801e)) (q (w 0x110c0be808d047e 0x944124824306f2 0x110e0bb81e90636 0x8fc0ba84710e6d) (w 0x9441248243011a 0x1cdc6e488cc88e3 0x5dc128837103a6 0x74e18d837903d2))) (q (q (w 0xbd40e98007173d 0xc6c1bc847118f2 0x3614221817703d2 0x3f446641d383d2) (w 0xde418d825103a6 0xe2a0e9c17703d2 0x2afc4eb431b85ea 0xdf40f4817703a6)) (q (w 0x74e1e8803682ef 0x7a66c5838317d5 0x2c060883d0669 0xde61a7831a86e3) (w 0xdf61288b6f1476 0x7a21e8c0f105a1 0xdf4128825704ba 0xdf6395856c83d3))))))) (q (q (q (q (q (q (w 0x110e54a843315ed 0x363a238c4f1156d 0xd3c5f581e51826 0x132e084838b043e) (w 0xd4c1c582551b4d 0x6240c187890fa2 0x2dbc51d84cb0f5a 0xd441c544cb8fe6)) (q (w 0x18fa395c2ff0d8f 0x19542bc850307aa 0x34d21eac65f0cb6 0x3c3b089af0bb2) (w 0x132a3c4c009001a 0x8fc63c47d18486 0x1cdc4be8762907b 0x3400786931b4a))) (q (q (w 0xb5c0f4862d0012 0x1f446ef82fb05ea 0x3c0d349518996 0x36ea4ebc009001a) (w 0x7a44a88a3183a2 0x1f444eb82ff0996 0x2dd2265c2f505f6 0x3c0d047d184ee)) (q (w 0x23ea528c00d12a3 0x237254ac8ff0bb2 0x16b255fc7eb09ae 0x140c29f85c314f6) (w 0x29ee32f865b0caa 0x1832580c2170d49 0x3644c54b358a7e 0xd3c12d89a696df)))) (q (q (q (w 0x269a61ac38b06a2 0xf443ff4c5f848a 0x30d661a878298ef 0x2b6c54dca9b15ed) (w 0xd5c13b83349933 0xd4c09983349a17 0xbd417d89a69a63 0x2dbc194838b043a)) (q (w 0x304c01382d09a9f 0x1f441684d778502 0x1fda0e5c0270396 0x1a9c1014d7d8c5a) (w 0x1f4417c82ce8407 0x18b428846a7934e 0x19c20e839f0a76 0x198432f82050482))) (q (q (w 0x202421b8c349b0b 0x5dc3fb81e905fe 0x9dc2aa8c5e986b 0x15560e882cf0c36) (w 0x155418182450d4d 0x15560e884370f06 0x153c30d82f9164d 0x30d452685551012)) (q (w 0x36122aac1770fee 0x19542aa8a870de6 0x74431482450f06 0xcd22aac1770fee) (w 0x35ec13f8c250182 0x1a9e1028241043e 0x201c4078cc11001 0x19c31686230c5e))))) (q (q (q (q (w 0x1a9c3fe87830482 0x26b43fb4c35840a 0x5dc3fb86c702ee 0x2932363c61b03d6) (w 0x1ff24d6c1e9164e 0x5dc3fb85550d4e 0x1a9e17f838a8aab 0x5dc3fb872b1499)) (q (w 0x317e1e6855a8e57 0x202429e872b0aaa 0x188c54445558362 0x35ee31487f68e57) (w 0x36160bb80d90fed 0x20243ae8a5f0885 0x203c544860f03d2 0x202c3168623100e))) (q (q (w 0xb5c32d86550c52 0x5dc3fb82ff101a 0x12341e18afc8887 0x26ee2f289ba9b1f) (w 0xd646ccc1910f95 0x248e26b89229b47 0x1fdc1508da3134d 0x1fe408487a702ee)) (q (w 0x6d45934da38886 0x4cc09b87109b4f 0x9143c181930f96 0x1fe40e782c5066a) (w 0x110c52682051b46 0x30d26d6c1770fee 0x369c4048dad048a 0x5dc3fb8443149a)))) (q (q (q (w 0xcd40258a44986b 0x1ffc07b87110412 0x74416a853b0052 0xcd26d3c1770fee) (w 0x3dc388820913f2 0x357c0bb87f70592 0x12340dc8cd893f3 0x11543ff89f905aa)) (q (w 0x196c48887450b82 0x18b452b880b0cbe 0x27e60bb87f70c52 0x27e466cc7550c1d) (w 0x14445448da7100a 0x203431686291016 0x30d43e889a705f2 0x196c32a86331b46))) (q (q (w 0x293416b81770fee 0x188c40744438886 0x7b40bb87f70886 0x110e0bb87f701b2) (w 0x1ffa4fcc38b1499 0x36ba61ac2d301fe 0x188c3fb4da38046 0x12a40804da782ee)) (q (w 0xa046354dad892e 0x186c08082d115e2 0x17c2578c4970952 0x2bc22f8c28104ee) (w 0x1fdc2218d851b4e 0x73c1204af182ee 0x6d40e582ce9b5f 0x186c23f8c6b0be2)))))) (q (q (q (q (q (w 0x5dc3fb8af11aee 0x72e6d38d850886 0x7545f681e91499 0x7c44d345f1839e) (w 0x9dc52681e90aaa 0x110c30a85f1059e 0x15560bb87f71b0a 0x155452289ad1855)) (q (w 0x368c2f882cf04ee 0x361422181770fee 0x15560e583cd0c2a 0x36142218dad05a5) (w 0x1b1c52645f18aaa 0x72c2f886150886 0xb4413b8b268d8f 0x361422181770fee))) (q (q (w 0x30ae09b8d0a95e3 0x1b1c6d88dad15e1 0x72c30a85550be2 0xb420e5cd850886) (w 0x72c13f85559b7a 0x361422181770fee 0x9fc22185548397 0x15560bb87f71b0a)) (q (w 0x198426b85f31865 0xf5629f83d48be3 0x20244d381cd100a 0x1fdc0f48351069e) (w 0x6e419b8d8502ee 0x17641ea45f38bb2 0xbbc63b87a687ab 0x361416781b91236)))) (q (q (q (w 0x1fdc40686230886 0x80c2b646c782ee 0xfdc25a857f0dc2 0x2b244f08c330c7e) (w 0x17640bb865f0caa 0x1d5c307420388ae 0xf443d382ef0406 0x195440187fb0ffe)) (q (w 0x18bc40088070cb6 0x203c2ec84431b0a 0x295c1ba880b0c46 0x5dc3fb862d0c52) (w 0x1f2c1ab89ac8407 0x1d143b28c3309ae 0x1b1c2a282030b82 0x201452b83d51012))) (q (q (w 0x17cc3fc8a4d03a2 0x9c2ec87110076 0x203c40588010372 0xc9c16782d1100e) (w 0x18b431186290c5e 0x5dc3fb865b066e 0x72c4068d850886 0x8416643278aaa)) (q (w 0x73c593824104ee 0x361422181770fee 0x20021fbc1e9149a 0x18bc08a834b0be2) (w 0x9dc61583350f96 0x18a440581cb101a 0x5dc3fb8d85064e 0xfdc38881e90ff2))))) (q (q (q (q (w 0xd2c10144b58aaa 0x1f2c311880f096a 0x5dc3fb82771856 0x7a43fc85451b0a) (w 0x20241fb87110076 0x15540e5880d0a7e 0x20240f48a4d164e 0x80e0e5880d0a7e)) (q (w 0x1fe44d682770d8d 0x36140bb87f703d2 0x16b21fbc2030396 0x15e429289110e72) (w 0x201c52b880f0372 0x19543168623059e 0x18a4221865f0cb6 0x12d60bb87f71b0a))) (q (q (w 0x201c407857914f5 0x72c406862d0c46 0x5dc3fb86291016 0xfdc40484b504ce) (w 0x110c4fc42038406 0x7c46dd4327864e 0x169c19381d10e1e 0x144410188050396)) (q (w 0x5dc3fb8d850c52 0x2c9c13b82ce864f 0x1fdc0f48a4d03a2 0xfde6c2844302ee) (w 0xfdc404862d064d 0x5dc3fb8203100a 0x72c314880b0e56 0x30d20e5c1770fee)))) (q (q (q (w 0x110c2aa8711039e 0x1fdc52682091b0a 0xb42101c1cb02ee 0x744167432781ee) (w 0xb4c0e687d087ef 0x353c0e5444385a2 0x72e10181770fee 0x17d433287691865)) (q (w 0x12d631288068407 0x330a2a2c30d0c35 0x9c415f455581fa 0x151418489d68be7) (w 0x1be420f45458c36 0x332c11a46c792be 0x20743e08b3103ee 0x29dc3d88345023e))) (q (q (w 0x19c04487c30f56 0x19845c0842d13a2 0x2c0c3d689bf0cba 0x13c43d284f90f4e) (w 0x125455b8c370816 0x134c3dd8b190f72 0x2bd43dc46e189fa 0x1b8424b87b88e57)) (q (w 0x12544e146e18e56 0x1ee437087c90e57 0x1da607d8cd48dc3 0x1eaa3d6c9c9070d) (w 0x200e004800d001e 0x3c00680090ec5 0x8d448b8386903b 0x3c00481a2922f)))))))) (q (q (q (q (q (q (q (w 0x3400488209237 0x10b445d495f801e 0x168c2cf88e8935b 0x10540bb88429393) (w 0x295e08b87de93f3 0x167c0ff872912c1 0x153c60a472982ee 0x170c29e8c2c95e3)) (q (w 0x70c39187490a4a 0x1c5436786cd0a06 0x167c0ff8af1063a 0x17f415681770452) (w 0x9445f54b2784e2 0x187c40e8b27185b 0x34d41aa8d4d066e 0x3400489d70c3a))) (q (q (w 0xe2c1ae8361001e 0x2c9c1678c92964f 0x2dd400780090342 0xe2c1ae8361001a) (w 0x17a62f4861a964f 0x5dc0ff859f1585 0x5dc1bf885c9587 0x295e0928a56986b)) (q (w 0x8ca593c25d164d 0x271c2d18c6b83fe 0x70c13882bd0d82 0x358263bc37f0bfe) (w 0x188c6a68c770c3e 0xb5c38a861d1a6a 0xc2418682ff1926 0xc341848009164e)))) (q (q (q (w 0xc24186800d164e 0xc34184800f164e 0xbfc1148af1164e 0x2c9c184830d13ae) (w 0x2c9c1868309185a 0x1bc45f4b2784ae 0x31de06f87b8985b 0x335642e81ff10d9)) (q (w 0x58c0af804900c5 0x33960bb8ce480c7 0x342e08f81250f95 0x353e27b84f90ff9) (w 0x219269fc59d1a7d 0x340084c7798ee 0x3c00487149aef 0x3c69a4d85801a))) (q (q (w 0x8d44d0841a9a6b 0x338e671869a9343 0x15be5a6856f0b71 0x369e0bb86670cc5) (w 0x6a25d7c177175d 0x36d628c81e1052e 0x72a6dec2ff059d 0xe0c0e5437786ee)) (q (w 0x183428f8ce49b93 0x24b434d87550d8a 0x18844624dcb82ee 0x375e2fe88ce9bab) (w 0x258443681c311d1 0x19a44d24de1846e 0x167c45d49a58efa 0x19a459b4de58b4a))))) (q (q (q (q (w 0x19bc33688fc966f 0x37a62bc8d269bcf 0x1f746f5c4f1078d 0x36443d4ded8932) (w 0x6d45764def82ee 0x23c1d6842e95db 0x10dc5be43ad8eb2 0x1b442604df18cce)) (q (w 0x1c7638e89cc8da3 0xd226f9c09302fd 0x4b44ca4347868e 0x297449643499a86) (w 0x2a9655282329beb 0x7126fbc719036d 0x7161198235002e 0x19ea6fcc08116c1))) (q (q (w 0x26526fdc2e705ba 0x4bc6144dfd87da 0x380609989949bff 0x712500c12b1401) (w 0x2312350c6750d42 0xbc46564e038c56 0x11d437e4cad919e 0x181431f46fd895e)) (q (w 0x3816040817c8c0b 0x2df2703cac10ad1 0x4b458a4b7d8b26 0xfae1f5842c9c13) (w 0x186a705c1230ce1 0x381c6d34e0d8a9e 0x1a6a703c5930af2 0x29e431f458b8b16)))) (q (q (q (w 0x345c4e74a798ad2 0x273c1f48a3e9c1f 0x384e5f183c69c23 0x6340c387950fba) (w 0x1ffc70ac18b0f72 0x2eba70cc8911c2f 0x1ffc4628a3f024a 0x279608a89e49c37)) (q (w 0x32da70ec1151321 0x90434480050056 0x28043ee402b83ee 0x26540ca81930f72) (w 0x20404680870f2a 0x32de6a187b89403 0xc820bcc0e502f1 0x2c740498bc30056))) (q (q (w 0x166c0bb8935125a 0x219446485ff1196 0x28b411f85388057 0x106c4ad839f086e) (w 0x2c741eb892d083e 0x2040498795116a 0x287428d88c500ce 0x190c2b284c09c3f)) (q (w 0x1ee41a487dc8acb 0x5f406081950326 0x2bda1a4ca0102fe 0x1b742698a5f170e) (w 0x15e419f877d134a 0x2654096836a8dbb 0x1ee40858d430556 0xb5c4ee82e10bd6)))))) (q (q (q (q (q (w 0x92c46688250dba 0xd243ca8253048a 0x28040bf817d0182 0x18cc43286251196) (w 0xaae70c887d1122 0x1441708cb71329 0x6e44d182410be6 0x30418f8a190d9a)) (q (w 0x5fc0be80db022a 0x233c6eb82711402 0x224419f8e190556 0xaae43e886502ee) (w 0x18a1b5c35f1049 0x10ec5d149a58546 0xdae1ad836a970f 0xc844d5c9ab02e5))) (q (q (w 0x2d2c3ee4cb782ee 0x20940c481850f72 0x92412782430f2a 0x388e1558e218ffe) (w 0x164c712c6251195 0x38a652f8da69c4f 0x4b408180270d15 0x34c694817d02fe)) (q (w 0x28640dc86869c57 0x36c0728345029e 0x264470e817f0fba 0x22d4049887d1696) (w 0x264606d8a188d0f 0x2dec1ce83ad1639 0x18c06d810309da 0x34a458d817f1532)))) (q (q (q (w 0x34c16b83090546 0x2094432836b16b2 0x2ebc5468b7a875b 0x389c12888cc9c3b) (w 0x14e4184836c9c4f 0xa40138a9d16b2 0x3046808103029e 0x24c343817d02fe)) (q (w 0x232c46488b50c56 0x20942c985950b2e 0x9441248243119a 0x389c46782710cae) (w 0x21f443282ab1c46 0x12745998bae8d0f 0x24c69488b51a8e 0x28640288cb09c4f))) (q (q (w 0x2c9408a80db132a 0x350c713817d02fe 0x32c65a587dd068a 0x1ee40c783ad0fb9) (w 0x387c21643ad8f2a 0xac27f88b507fe 0x1d942198437078e 0xd1426b8adb1932)) (q (w 0x1e540bb8b4b0fba 0x9241218825049e 0x231412888cd0cce 0x38ac3ee402b9196) (w 0x189401587b9031e 0x1a1c711887d0c4e 0x90c412824f0f2a 0xeb2015c2ab0492))))) (q (q (q (q (w 0x233c6eb82711962 0x233441286670056 0x944124824f0486 0xaac43e886502ee) (w 0x19c2015c6871c46 0x10ec1e342ab81c6 0xd241298794875b 0x32c606186aa8d0f)) (q (w 0x21c65a428d851a 0x387e6a1817b02fa 0x350c0bf812d1969 0x2b6c7124e1f9c3e) (w 0x94c46288cd09ae 0x387c65a87dd0286 0x24d43b2817f1a86 0x5dc0be8115063e))) (q (q (w 0x2f8c53a4e1f84ce 0xafc3ee895b1c47 0x387c3dc82e10322 0x36c18f86cd1346) (w 0x5f40bf8795022a 0x21940bb8a010692 0x224419f802b04ce 0x38641468e1910fa)) (q (w 0xa6c412428d8056 0x387e1c582490486 0x389e09286271189 0xa12715ce210519) (w 0x38ac70f829d1962 0x2092015c02b051a 0x56a142c36506ce 0x7454b428d8442)))) (q (q (q (w 0x7615082a70226 0x232a1b3c4770bcd 0x2a5e2ce85e78c3e 0x2fca658c4e3147d) (w 0x23444668e1f8942 0x22d2715c66d0cde 0x265454b80e9156a 0x57c08a812d175e)) (q (w 0x23140bc80d5138a 0x2f0c67040d59532 0x1ee417083870dae 0xa14412827101aa) (w 0x91412588cf1bae 0x20471581770c3a 0x224470c83490f2a 0x21f4432802b11a6))) (q (q (w 0x5e60948b7681ab 0x2a4142c48102c5 0x1e5454bc4ff1612 0x224406a83370692) (w 0x5dc56240d59c32 0x13fc2518b08958b 0x22441a4879519c3 0x18845994e2b9c32)) (q (w 0x38ac0c887b89c5b 0x35644880d50fba 0x3042538d01029d 0x270c2718d7902fa) (w 0x20406a802b11a6 0x13cc4694e199c32 0x53a06ac0d50056 0x5f406084c916b6))))))) (q (q (q (q (q (q (w 0x1e52715c42d02fe 0x3543ee8e190326 0x187c2da40d59122 0x22d22dac4ff0c9a) (w 0x5fc260809307ae 0x2dec3bd80db0e16 0x233c46582710b26 0x23340bb861d0c3e)) (q (w 0x38aa70cc621118a 0x386458e80930882 0x134c27989c31666 0xe2c15286210b6a) (w 0x19ac1ae8e21133e 0x92412188cd104a 0x234c432887d04a2 0x256c46880d50056))) (q (q (w 0x3886184838a9c33 0x924121882506ba 0xac46980d51c32 0x3561b088248057) (w 0xc7270cce211049 0x124a715c233056e 0x23344658e2f945a 0x212c2cc859f0b46)) (q (w 0x24d40bb8e2a9c63 0xacc5524e2b924e 0x38ac36b877d0562 0x19fa158c33f02ee) (w 0x277417884ff09a6 0x234c448866911a2 0x22d43128e2f088a 0x168c2d288cd1196)))) (q (q (q (w 0x212c32b85990b3e 0x1c6428381be8567 0x5433886770cea 0x8cc16081fd03f2) (w 0x9bc49386bb1222 0x1eb436b827104d2 0x19a40bb877d1336 0x19e20dfc1c3067e)) (q (w 0x704057871b03fa 0x17cc5628505063a 0x233c656827119ca 0x19fe0bb88231146) (w 0x1aec49a87450c4a 0xacc0df877d0dae 0x158445188c71046 0xcfc468895b13ba))) (q (q (w 0xac42588d31122 0x1df20dfc87d10ca 0xe72552c17719d2 0x70c5524ce98816) (w 0x38ae46581ff11a6 0x38be2bf81b71a4d 0x19c433b86750e32 0xc74686827104de)) (q (w 0x6ec49a8a63007a 0x1df455286d70382 0xf60ff833f02ee 0x27740df88cb1c56) (w 0x219441188c71146 0x224419f82b31096 0x6fe43e802b11a6 0x14a42a484170749))))) (q (q (q (q (w 0x1c6437785070a4a 0x19c433b86790cea 0x1aec48882c1002a 0x7e4138826904de) (w 0x266c3d686d703fa 0x5dc59b877d154a 0x70c2ff833f0cd2 0xe960c987dc802b)) (q (w 0x105e17084a90f71 0x208c46388a3002a 0x124a00ac56111a6 0x189446745078a9e) (w 0x5dc18e82710a93 0x1b5c49a833f10ca 0x177c2e146ef8efa 0x19dc38d81a90a0a))) (q (q (w 0x7040dd80af0cf2 0x9c40bb8ce50be6 0x18944678ac51bae 0x1d1437781fd03f2) (w 0x1df436b86bb126a 0x219441188c71146 0x5420b8561067e 0x2a9200ac8d310ca)) (q (w 0x105c01e46ef882e 0x232c0ff86ef0386 0xcfc15981bf002a 0x208c46388a31122) (w 0x234c015884b10ca 0x167c712401590fa 0x3840718be0807b 0x278c3a38173195a)))) (q (q (q (w 0x208c45186c30d7a 0x6ec15e41bf82ee 0x5dc11942b385ce 0x2dda3d6c1ff0ddf) (w 0x2a960bb812104de 0xb0a5f0c1bb0f59 0x67a0b6c23902da 0xd0c0b681c10376)) (q (w 0x2a945bb831d0246 0x1a1436286b51a1a 0x386a552c1770d36 0x38c0cf4e2b8c56) (w 0x372c16182e701c2 0x5dc34d86c50386 0x6ec6724dcb84e2 0x141438d8dfb0cf6))) (q (q (w 0x158471583411b96 0x1a6c3628823118e 0x2a940fc81fd02ee 0x232a552c7ff04e2) (w 0xad40b94dcb83fe 0x48470542b58472 0x37ec4d583229bf7 0xaec15b81bb0cea)) (q (w 0x5ca4d5c1770382 0xae60bb83170572 0x19d218bc1ff1c49 0xd0c0e081bb1bf6) (w 0x2ddc18e8d0d02da 0x1a6c34286c50d6a 0x36d45cc416d82ee 0x15dc5da85b89733)))))) (q (q (q (q (q (w 0x24d448e87650c7e 0x11140bb831d0d9a 0x15bc04a8534976b 0x1c7413085510756) (w 0x13fc6f684f10956 0x168c46487dd1766 0x23342d288b5088a 0x67a2b7c84b0b32)) (q (w 0x38c65682dd05ce 0x28643a48ce501c2 0x7f40fc86cd037e 0x2ed45628231045e) (w 0xbc42b78345022e 0x19443ff88d311a2 0x168c2cf865d0cae 0x169445a8599119a))) (q (q (w 0x38c446782711096 0x21942cf88cb0c4a 0x189c51f41bf9096 0xc844d48b690463) (w 0x389c01581bf02ee 0x256c43e80150ffe 0xb9e46988d10cca 0x1c40398be11615)) (q (w 0x1ad431288cb056a 0x1dec34d8b7713c6 0x5dc41188c71146 0xac0df884b10ca) (w 0x19944ad87ff1c4e 0x234c173834311a2 0x232a15ac01510fa 0x18ac035856f9296)))) (q (q (q (w 0x111422388cd0f2a 0x28fc27284ff0866 0xd143ee82b5139e 0x212c43e817705ce) (w 0xad63ff88d30056 0xad2155c0e10555 0x21f4015884b062e 0x1ac1308794856b)) (q (w 0x2da433388cd046a 0x1ffc36789a9138e 0x1c7612b882485cf 0x5cc5f0c4a918ed) (w 0x8d435989e31a1b 0x1ac71187949c17 0xc841a287dd1c16 0x1ffc713817705ce))) (q (q (w 0xaec4e3823885cf 0x5dc1908cb70d9e 0x278c15c83228577 0x8e435686b31352) (w 0xaec1a183411356 0xffc53a42b982ee 0x1e54223842d09fe 0x19c03a806b116a)) (q (w 0x231c45182e70572 0x1ffc71388651046 0xaee2708a748573 0x139468b42e79a2e) (w 0x273c1738a3e9357 0x2c2a15cc2b905cf 0x7e40fe81c10376 0x389e60f8c769c17))))) (q (q (q (q (w 0x22d43ca843f14e9 0x38ce033807500d6 0x212c15a83170571 0xac00a81bf11a6) (w 0x9c466742b590fa 0x2334315856e8573 0x139427f8433088a 0x5dc15c83450fba)) (q (w 0x15be27083c68573 0xba422387b909fe 0x5bc03586810f2a 0x273c51f82b902e2) (w 0x231c451866502da 0x375c3ff88d31046 0x8d20b7c8cf04e2 0x5dc0b8c6cf138e))) (q (q (w 0x1f742728e1e8573 0x38d60928117118a 0x22d468386970859 0x19c03a8e331b1a) (w 0x233471a83230572 0x219413887ff02ee 0x199c173816c8573 0x228c0b788d10572)) (q (w 0x1ffc4698823118e 0x219446782711bae 0x2a943a48cac82df 0x375c46781770eee) (w 0xae617888d30cca 0xae4173c62b147d 0xc6471381728573 0x1dec4f18e2b066e)))) (q (q (q (w 0x9c46eb87ff02ee 0x17ca552c865119e 0x5dc7138d07933e 0x268c18f833710ca) (w 0x3434346868f1352 0x2a9433388cd1c6a 0x9c46eb88d302ee 0xae44688e33119e)) (q (w 0x5bc0ff88cb10ca 0xb9c42587ff037e 0xad40b781ff1196 0xac425887d037e) (w 0xdac70c416f802a 0x23340dfc25d04ae 0x1a43ca42b595b6 0x7040dd82551616))) (q (q (w 0xc341198235104a 0xcdc1a1838b0612 0x231c4518b770642 0x1ad45b489a91046) (w 0x3052034c1770d36 0x28b412e82570a8a 0x190456d85d7119a 0x7fc56642b99192)) (q (w 0x38ba173c1770b3e 0x6ec33c8b0b0e36 0xb9c11c81c30382 0x1ad431288cb03fe) (w 0x228c5b4869b1592 0x16ec0bb8823118e 0x2a960938129007a 0xe741e186251791))))))))) (q (q (q (q (q (q (q (q (w 0x2c6c11284ed0eb2 0x2244ca80bb01ca 0x2ccc5528b1d1852 0x19c4688665118a) (w 0x4540be817b0042 0x19c11b4aa58c4e 0xc82686c17d159b 0x2a945b489a9062e)) (q (w 0x256c46988d10cca 0xac425816f007a 0xc5e43e817710ca 0x299a70ccacd02fd) (w 0x12c43214a6782ee 0xc8449a87651586 0x30e2258c17703fe 0x11144b084ff186e))) (q (q (w 0x12c42bc88cd1062 0x1b3c4e388c5163a 0x5dc46581ff0642 0x232431384b191a6) (w 0xc8436789c71292 0xc5c31288cb03fe 0x21f44328177154a 0xac425816f007a)) (q (w 0x234c468866512b6 0x2c7455a8994862f 0x5fc02581310256 0xb0406d8aa582f6) (w 0x1abc4e389a30cc6 0x2c2c01f856c9587 0x36c34e82bf036e 0x7040dd817f0cea)))) (q (q (q (w 0x258411980670386 0x1a6c56486b50d8a 0x30e60ff817716d2 0xdb2713cac30465) (w 0xa45358539088a 0x5f4592812d132a 0x2b43384e2b82fe 0x23c551899507b6)) (q (w 0x6dc71580670112 0x189c34e88c5163a 0x7040dd88c90cea 0x30e471381b90386) (w 0x7b431288cb03fe 0xd044cf838b0fba 0xc5c19b83450686 0x228c468895b0cca))) (q (q (w 0x21940bb8823118e 0xf42dd887d11a6 0xac425816f002a 0x6fc3138b32862f) (w 0x26a46d38321119a 0xf6e0bb86ad138e 0x231459984b30569 0x26a44f083210c4e)) (q (w 0x7fc3d686ad07b6 0x5dc0e186251196 0x19c11a42b5807a 0xf6c0bb811502fa) (w 0xf431288cb03fe 0x14cc2e485448967 0x199c4668a2d04ae 0x1eb40dc84b300d2))))) (q (q (q (q (w 0x232c0ff803d07b6 0x1a615a88c90c4a 0x2ccc1edc4f114e9 0x189c58e84b11a2e) (w 0x232431280690ca6 0x3892034c8d3056a 0x208c46388a31872 0xad6333803d0b76)) (q (w 0x2c74258c3db1a2d 0x233415a86270967 0xe2c3ee82d7037e 0xcdc1a283430682) (w 0x1bba034c8d300d2 0x189446581ff007a 0xad6015884b10fa 0x10cc2248af71199))) (q (q (w 0xae426984ff14ea 0x1b3c49a8a5f0eca 0x340422580988a8b 0x13fc4fa8a7518c2) (w 0x1ab44f082b909a6 0x5f40bd82b50042 0xc8418e8115056e 0x193c46981770a8a)) (q (w 0x17fc31288cb03fe 0x54432831700d2 0xac425887d02de 0x17261ed84fe8573) (w 0xad408a82b70645 0x19c35a868502fa 0x10cc57b894b0e86 0x1f740df88cd0b92)))) (q (q (q (w 0x232c0ff82b9068a 0x5dc18b80690c4a 0x234c015884b10ca 0x1a60b7801510fa) (w 0x2ebc15ac1151a19 0x5fc5e18990856f 0x168c0bb82b9959a 0x2a3416143178386)) (q (w 0x1abc4d489a3158a 0x70c18b87ad8d5a 0x233c1388dd702ee 0x1a74282431790ca) (w 0xa3c1598cad0cea 0x1d9441286c50e8a 0x30cc12e82570ede 0x2ed427f81f909a6))) (q (q (w 0x169446688b5088a 0x5dc41188c70b32 0x199446782711bae 0xadc4c8c2f111a6) (w 0x9c46eb817705ce 0xade4698665119e 0x3862551c65d0569 0x19745518a1901b6)) (q (w 0x9c46eb8177056e 0x2dc0cf42b7919e 0x17140fe81f905ba 0x1b1418e867f195a) (w 0x1a6c5d789a90e8e 0x5dc173899116d2 0x199446782711bae 0x6ec0e082f111a6)))))) (q (q (q (q (q (w 0x26460938e028cff 0x1c6416e850514f9 0x264433886770cea 0x36c66781fd03f2) (w 0x4540be817b00ce 0x9c441188c71146 0x12bc7014a199196 0x1d243b285c51866)) (q (w 0x286456286cd126a 0x233c1388dd71196 0x183c2518ab8895f 0x15e427f88cd1626) (w 0x1d94619863f09a6 0xc743668935123a 0x1994138817703fe 0x5dc3d682b69547))) (q (q (w 0xade46782711bae 0x7040dd84af0cfd 0x233c18b8aa3056e 0xbc446988651bae) (w 0x1aec66c42b791a2 0x19fe0e184af99ca 0xbc419b899f095d 0x234c4678dd70cca)) (q (w 0x2dec5468b76895f 0x32b4282859f03fe 0x9c46eb817708ca 0xbc44698665119e) (w 0x25845e28680951b 0x1b0428289c703fe 0x2a9406d82bf14fa 0x6ec33d871b151a)))) (q (q (q (w 0x267c3ee867f095e 0xcdc1a283430682 0x234433282f1056e 0x234c0bb8823118e) (w 0x219446782711bae 0x9c40bb87ac856f 0x212c0348316895f 0xc5e015816f10fa)) (q (w 0x9c40bb84af0571 0x7e45cc8b7a8573 0x19dc18e80db0e32 0x4a4342874902f6) (w 0x1a6c3bb81151322 0x5dc41188a3175e 0x19fe46581c104e2 0x53a340c067199d))) (q (q (w 0x1a043d6c17d164a 0x116433b803b03fa 0x6a438d85050b8e 0x23342ef85830cf6) (w 0x1d9428386430c82 0x25ac36689350e92 0x345c26983db0fba 0x18ac462867f163a)) (q (w 0x208c46388a31196 0x6ec0e0827102ee 0x38c418b88c90572 0x1a44678dd7056e) (w 0x21f4469801502de 0x19fe015884b10ca 0x19fc0ff85450639 0x233c13888d302ee))))) (q (q (q (q (w 0x1a415b831710ca 0xac425801502de 0x124c288454590fa 0x199c4668a2d0a66) (w 0x232415c81b90a8a 0x375c46788d3062e 0x1a415b8e3110ca 0x540b7887d1096)) (q (w 0x12c445a42b98056 0x5dc561823700de 0x170c31b85ae862f 0x1ddc49687490e72) (w 0x141431584b30cce 0x124e2e484331196 0x252c0338a990c61 0x19d434e84930ac2))) (q (q (w 0x1e5418b81c30376 0x233421982550cce 0xc340df85c9104a 0xe2c3ee82d70612) (w 0xcdc1a283430682 0x9c415b8e310572 0x5bc03488cf1bae 0x208c46388d3002a)) (q (w 0x212c432887d02ee 0x1a630e80158056 0xe1a0b7c1291ba9 0x5dc11781bf9306) (w 0x170c1b385c6845f 0x19ec34e87510a0a 0x167c2f342b78cea 0x19dc0fe81788573)))) (q (q (q (w 0x171c2ed80b308b6 0x5dc5b487470b86 0x1afc3c341798dce 0x3561ae80d4862f) (w 0x170a1a0c3d9159d 0x1c640d485050bba 0x1cc038867686cf 0x1ce30e88ce80e3)) (q (w 0x19ea249c2d717fd 0x14142e2871b0bba 0x1d1c1b381790166 0x1ca0bcc17716d2) (w 0x2d9c3ee407384e2 0x12ce0bb899a8963 0x232a2a2c45109fd 0x271c30f863798d6))) (q (q (w 0x70c03987870d82 0x5233fc1770b46 0x1ce43e886500e6 0x7e433b83670a91) (w 0xc7c18e80af03fa 0x1aec49a8745057e 0x228c46583870dae 0x19fc0bb8823118e)) (q (w 0x19b425981bb0382 0x12cc0ff81be8967 0x2774336817700e6 0x54468895b1122) (w 0x21f4432802b1096 0x2bc0b78676837f 0x208c4518b7b16ee 0x2f3458e416f82ee))))))) (q (q (q (q (q (q (w 0x12ce27988cd0c42 0x19346dd81b30bdd 0x31dc3ff468189e6 0x1204113858c8d7f) (w 0x2cb420383c70956 0x12cc2d3868109fe 0x19fc464861d0a22 0x7fc18b81b90ac2)) (q (w 0x5dc46884f30b3e 0x6ec0d4816f10ca 0x167c0ff83170382 0xce43ee80730bce) (w 0x6fc19b833b067a 0x231c44889dd0cda 0x219443e81771046 0x234400a802b1096))) (q (q (w 0x6243ca416f92b6 0x27043dc8733037f 0x89e3ff89cf1962 0x233218bc075196d) (w 0x1a540b9433b84ae 0x232a259c7ff139e 0x188470d458d85ce 0x1a060928dd48cff)) (q (w 0xaf433b81c306cd 0x7fc0fe81f90566 0x1d1c36280e301c2 0x2da434d8b7b16ee) (w 0xaac33a469582ee 0x7f40fc828f0dcf 0x97412b8235104a 0x31dc4e088b500ea)))) (q (q (q (w 0x7fc2f34751857e 0x5dc4d483230bcf 0x1af415987508f0f 0x19ac46687870d5a) (w 0xae434082270d2a 0x208c46388a30ffe 0x256c468886502ee 0x5dc15a4227919e)) (q (w 0x179c37742b38572 0x5dc15e86c1138e 0x212c15c895b10ca 0x5e433b8366856b) (w 0x2ddc4b081fd03f2 0x5fc0bd8067022a 0x2dec3a386b501b6 0x188424e8b690d36))) (q (q (w 0x231c45189c1116a 0x233c46881771046 0x6ec0e081c30572 0x12760bb8e1c82f3) (w 0x5ec03381151641 0x268c15f80db02fe 0x21940bb831d0d9a 0x179e11388cf12b6)) (q (w 0xafc1b380dd0ced 0x6a206ec9a30e92 0x264450c86770bba 0x232c06e86cd158a) (w 0x179c0ff81fd03f2 0x208c46388a3093a 0x256c468886502ee 0x1ee411382b9119e))))) (q (q (q (q (w 0xf341e18538893b 0x209415285b51386 0xcdc1c58a6f03da 0x6ec4648179093a) (w 0xad40dc81c30382 0x212c113895b10ca 0x299c25782b282f3 0x264433b42b390ca)) (q (w 0x7f40fc88cb06ce 0x26a43a3831d03fe 0x5ec06d82bf0d7a 0x208c46388a3022a) (w 0x1cd441242b582ee 0x127612b825d01aa 0x25840fe81f901b9 0x19c24e87b9046a))) (q (q (w 0x268c15f80db02fe 0xc7c36786cd138e 0x70c0e081bb056a 0x208c46388a30566) (w 0x233c4ad886502ee 0x233442582270572 0x37646881790cd6 0x1ab44b0806f1169)) (q (w 0x161c3c388cb1822 0x16d427989c31c5a 0x20943ca82a50c42 0xe2c0f6825704c2) (w 0x19ac46680dd066e 0x2344425817702f2 0x7f40fc86e681bb 0x231c4518b770966)))) (q (q (q (w 0x273c2d281771046 0x5e645a87ff00ea 0x2ebc12e866b1199 0x2ccc19b80d5163a) (w 0x16945b3899f0c42 0xba43dc89c1116a 0x1cc03480dd05ae 0x21f4468895b02de)) (q (w 0x54015884b10ca 0x3194228879480e7 0x12e422d40dd832a 0x14142e185c70bc2) (w 0x19e415b87190e02 0x7fc0fe81f90cee 0x17cc562831d015e 0x1aec49a8745125a))) (q (q (w 0x70c0e081bb045e 0x5dc1c3899b0dae 0x17b406b40af84e2 0x10242038c970c9a) (w 0x29d425484a11aaa 0xcf43ee84f30b92 0x3743dc416f866e 0x2bc33788cd0952)) (q (w 0x18cc41188c71146 0x5bc432884b0c02 0x1a44678dd7082e 0xac432887d1122) (w 0x345a057c073002a 0x31dc5bd89cf1962 0x5dc33f8337183e 0x9c459388cd0b32)))))) (q (q (q (q (q (w 0x383a06ec7ff10ca 0x166470d8baf09c6 0x21941388b27119a 0x31920b7c7ff0d02) (w 0x5e40c48795088e 0xa5460f87b905ca 0x9c406e816f066e 0x3763ff868110ca)) (q (w 0x268c0bb8be10be5 0x21943408ac50d9a 0x1ee40c184b082df 0x1ffc0b782d70952) (w 0xc8c7198dca82df 0x1af44f189a902e6 0x31dc68381770d86 0x194c0b78337183e))) (q (q (w 0x5dc3ff868101ba 0x16d206ec86504e2 0x63c3ca416f8c2e 0x3543ee825b02f3) (w 0x12a43dc8363044f 0x5bc1ec89c2845f 0x70c464822f0716 0x319413882b30372)) (q (w 0x233c4328dd701ba 0x5dc4898ce481bb 0x70c29c88c8845f 0x22d4037822f0372) (w 0x11041e583c10f2a 0x5bc41289c304aa 0xcdc1c58309061a 0x2c9c466859901ba)))) (q (q (q (w 0x233c4328dd718ca 0x2d9c113838a81bb 0x12a43dc80dd05ae 0x21f403980af00d2) (w 0x5600a802b1096 0xae12f82591049 0x31fa034c5031c0d 0x233a039cbed053e)) (q (w 0x317c61040af8bea 0x5be0f98b9681bb 0x1ffa113c5a51169 0x8be033806b18e2) (w 0x327a12cc6070b59 0x255c12fc53f0ee2 0x234443e81771192 0x2584033817e8567))) (q (q (w 0xb3a15ac6b502ee 0x2b1a15cc29d0542 0x3602172c5a507ae 0x342429943d9838e) (w 0x16b220bc53d03fe 0x112c53a445b8a3a 0x113c4e1449d89fe 0xf1a227cc65093a)) (q (w 0xbbc29e87b9184e 0x1b7c48e877d0c16 0xbc4320876f0ed6 0x195c2cf803d1196) (w 0xf6469833f0cd2 0x10b40c980830f29 0x312c2558c371bda 0x234401e8203119e))))) (q (q (q (q (w 0x21f4469833f02ee 0x2ecc343884b09a6 0x38543ff844509fe 0x316453a403d9122) (w 0xf622284ff007a 0x128c257c1950f71 0x12c62a28bf30f2a 0x12ce70a86870ffd)) (q (w 0x19c3dc82ef122d 0x1b4408a8bc3131e 0x189446581ff07ae 0xab40bb8203119e) (w 0x231443e833f0cd2 0x544488e150ffe 0x30dc2ba44b98b4a 0x316c30d81f70aae))) (q (q (w 0x190416b85770bae 0x1d9459b869b0c86 0x23242878df514ba 0x21f419f866902ee) (w 0x1894283801509a6 0x212c2d284b111a6 0xf445a88910966 0x13b458985c88a0f)) (q (w 0x7fc1eb86d11666 0x12e446885071196 0x12c426984b31096 0x21f4469833f02ee) (w 0x231401e88b51122 0x7fc6658960807b 0x64425387b88967 0x13843ee839d0a0f)))) (q (q (q (w 0x12c42abc4e509be 0x1f7201ec891007a 0x141e27989c30a0e 0xf6448803d0962) (w 0x1ee409681910fb9 0x5fc0be8ce119fa 0x1ffc1a48a010f2a 0x189460d43499c2a)) (q (w 0x4b44a589951196 0x1f744c7822f174e 0x5dc0ca81930f72 0x1ffc46982ad10fa) (w 0x212c27f84331c2a 0x8be00a88910692 0x1b745a285491195 0x1e5467087b905de))) (q (q (w 0x5dc46882b3045e 0x10cc469866f10fa 0xd24425859909fe 0xf446680151122) (w 0x12a42578794845f 0x2244117849d893a 0x64c6f687b8845f 0x22d2257c891032a)) (q (w 0x5fc42580830972 0x38543ff80eb1af2 0x233a258c0151122 0x232c4f086251866) (w 0xbbc3be86dd0db2 0x12bc3ca84b10f72 0x21f419f803d119a 0x1722257c4d31122)))))))) (q (q (q (q (q (w 0x1e543ee84ed1612 0x12a43dc81950322 0x23442ab84ae8963 0x234c448822f0962) (w 0x12be08680aa845f 0x232c2888417193d 0x1a6c30f87390d6a 0xacc46785f5125a)) (q (w 0x212c46885990c3a 0x13fc1a4849d0866 0x19bc00a887d02ee 0x8bc448803d119a) (w 0xf6448822f0a0e 0x64c58e81310fb9 0x263c1e387950876 0x13fc70a87ff19c2))) (q (q (w 0x33f42748b1c845f 0x1e543ee8bd7088e 0x12ac0ca81910902 0x2cb424e822f0f72) (w 0x38543ff82ad09fe 0x1e545d383a4845f 0x2ad40258083132a 0xab4075898f02fe)) (q (w 0x155c58e8e150ffe 0x7c4a142b3845e 0x20c2768c2902ae 0x6443ca87dd088e) (w 0x2c7415987b9032a 0x38543ff822f0aae 0xf64488015007a 0xa740d9801d0599)))) (q (q (q (w 0x55e12a8824803b 0x5401e82f505f6 0xe2c12d836a845f 0x2e32159c03d045e) (w 0xd2617f854f04a2 0x8bc1c5825b01a9 0x17643f6422f807a 0x296c47444178fd2)) (q (w 0x1894520449d92b2 0x16742c988bc8963 0x16942d188b88973 0x2a9c64087ae89d3) (w 0x2a9c56f87b28a0f 0x155e006891a8a93 0x17fc2d181c30d61 0x17862fa869a8b0f))) (q (q (w 0x179e2d285991179 0x2eba303c1a1059d 0x47c3ed467984ce 0x7346c0467f916e) (w 0x146428a860a8d03 0x1f4c2fc87ea8d0f 0x1af609b8e008d2b 0x1b06004800f1aed)) (q (w 0x2082361c29f16e9 0x181a36ec139026a 0x2aa447b4607834a 0xbdc13d83d08dcf) (w 0x1c066458c9e8ddf 0x1d462fe8271175d 0x22f2057c0af11a1 0x5723b8c8bb0af2))))) (q (q (q (q (w 0x3c3a947879216 0x2012463c00d0012 0x2d8a489c80d0bee 0x3c39b4917825a) (w 0x19da48dc00d0012 0x2812093c1270252 0x7fc5d041298372 0x7fc1be8ba892b3)) (q (w 0x8742ab437d8b3e 0x3c2fe87169307 0x263e6498009001a 0x264640585fd0fe9) (w 0x22ea4cdc1c3102d 0x12ec2e349dd80ea 0x2cd444444bb8ada 0x275a500c881110a))) (q (q (w 0x219a502c36106ba 0x376a50cc8dd0bf2 0x1f3a516c36106ba 0x1fac4068a41822e) (w 0x23ca52ec889120a 0x2412533c88503fe 0x1cd253ec8750bf2 0x252c4044a8d86ba)) (q (w 0x27e2551c7f7101e 0x2092553c0d9186a 0x1bc3ca4aa9869e 0xd3c1a888249573) (w 0x21bc2fc88fc9587 0x2b1e17a8dda958b 0x3c0068009104d 0x954130891a959f)))) (q (q (w 0x7c46098c6c95bf 0x2c8617d81b303ca 0x21f43ee8ca71195 0x34d259bc8c511a6) (w 0xae46c04b63968a 0x2e5e0bb887c96cf 0x2e661eb8625112d 0x56c0b0848501ad)) (q (w 0xb440ea810082c3 0x2982080cb8d059e 0xd6c56744858c56 0x69c62a4ba186be) (w 0x2d5c1d880f71956 0xd7c1464ba997a6 0xe2c1ad8db6851b 0xbb584aa)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14499438098204019736582),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(10,14362820790),(14,57128534202868601499861136),(15,7674741834561635860620),(21,132505513918609),(23,12214722614),(25,6789163014883785252999),(30,14362869946),(48,6936754980772325261457),(49,66498447197157976588845200),(52,2535593389066516912761321021726762),(56,122406174417886809864421391),(57,623997044361407791257462661287),(63,932325396946477086),(74,62871780463815627778539664),(87,136355683942519),(92,104575551798932477927702547),(94,87421241958547),(98,119861130453143),(103,8671010164368872169677),(105,58337349292467098156687504),(106,1139528366422466728),(108,12550848575),(110,76473745650164369345388712),(119,12214329375),(128,4340891272430838562644104739750034),(132,12416393279),(147,122407096840672632358789126),(148,127008760193063),(163,12885680192),(164,837756402579759239),(165,981886983952629915),(166,116562259992776),(171,963876435210338449),(176,56826155056903920744022156),(182,95792390601553408898453790999291722044790856873164831),(183,1040455771153162409),(184,11621944196484043194382),(187,516155),(188,117657408086041),(203,80273610948643),(207,29922832695026112912244742),(208,91819019944070),(209,94018043199622),(210,98416089710726),(211,124804368777350),(212,14905419600110310195234),(213,92918531571846),(214,95117554827398),(215,99515601338502),(219,194621209362531),(223,117657408102425),(226,6126015642295127726079916491751464),(228,1044962122311000233),(229,10603716638),(233,1049431082355728518),(235,8523413684433464967302),(236,15680227917992938782762),(237,7084391984856363483200),(238,113812742332555),(244,132504104452159),(257,309521584070634995852744572988),(259,6862977020473640075402),(261,1058448728514674830),(263,837765199746654346),(264,1053937981860438154),(265,1053944578930204810),(274,66498447057536491931697290),(275,117661569507375),(279,139102583734417),(280,133605025366111),(300,911162559004915606782504435769),(303,21270102396308701303083687392406126639),(313,995408779561132086),(314,11289920813158069854226),(318,7121285481799808606351),(322,990909028627619980),(323,1089973376620331187),(324,56826413423925238221193362),(325,1089973376486105234),(326,869289846375661716),(341,117570471175457090184601610),(344,309520979423055066573893394474),(345,117660227707025),(346,15975596522643776823343),(347,33798608172834583449822855482210674324014432059426),(348,103916131229862),(349,16711917787),(370,109411771653779054783848495),(371,316948317316762585062955171887),(376,1135040161366614133),(377,2028399433919380983149711151349784),(384,118209916428351),(386,105565666492480),(395,1906742115405528331646885341380630),(397,106115490046133),(403,968375087236792467),(405,6936818046562083356826),(406,601703846640862854327546560650),(409,842269348727054478),(413,117660697600112),(416,1085497268072161446),(419,123617277192009961460531234),(420,75264524651099022461124776),(435,4505254168113195908854473693717504993710637090),(436,864795044787683484),(437,963876435814318237),(438,1117024664621293736),(440,56826413405907541311021203),(443,10603733055),(444,106115422937269),(445,6789226065278232838282),(446,264948790484262715057731133471),(458,30226244894692669781499910),(460,1080981022584717456),(466,117658213687313),(467,1468229558448218118),(470,14027448473),(471,1085494518957662409),(476,8523413693231168536710),(477,15385147569556775780426),(482,1049465171377447046),(483,1671321),(484,9150675058121249792105),(488,968375087236792473),(490,2535600816706752625042968336105510),(492,73146875104243433854066857),(493,16711917725),(494,12175256455500821782538),(498,986403780873633931),(501,986402681496125579),(504,1053963822531436699),(507,1040432681274720431),(522,95663820357678),(523,9298248970029465772060),(531,120407194714251),(543,1058459725644046478),(545,8523238036351483216022),(551,16980582545),(557,911162558931101607240500306019),(560,2535581007247903430780451551420442),(562,13688060629973163999288),(565,66498742214450520209424524),(568,14832820381),(578,131956093599855),(584,932356186829086859),(585,12952510521),(589,16711868620),(590,131957100691567),(599,7674534668429021003916),(600,1094506661450473502),(601,32341053341204886797369358),(602,133601266843678),(604,131955220668523),(605,503678053003407286058384147794367854493723),(610,133055739748507),(613,623980117370543614521191686190),(622,247616118703174372530829410332),(627,121510733349021),(628,126457662529583),(642,194620672491619),(643,1116992773347090489),(644,136355079839911),(646,15705358563),(647,16242229475),(648,16242262243),(674,16175038609),(675,819750800968704143),(676,1116998270905163831),(682,8523364137141049614495),(683,98967590625448),(689,1094475876803010707),(690,517286689427102108695301729244003095109658),(695,14832853145),(701,153825742750172195952898288667683769876514),(704,2535581007851665260734022372622370),(706,936862535235526815),(707,38689426680319771282890766),(709,2596440616365613470554450263621658),(710,4746613724281285104602196952367151),(711,623996742093032377856596467912),(712,138554573168849),(730,139104597278908),(740,16711811229),(752,130568711429861604726652990),(755,131955220668463),(756,1139547611231748280),(759,136355885498548),(760,2535600816705940855691743997435930),(761,767558491911644794567556259862),(770,940873120095347696467414843449),(771,828762946549137542),(772,124523824063859528525742160),(780,16108036281),(795,747786513784519035441310457894),(805,136355885326525),(817,15643415500136571977790),(824,14351864145614343323654),(825,8486466158039661658246),(826,14315123789751604543522),(827,14942159955973048975366),(828,443221224044320855583015526426),(829,15089887040847405711394),(830,14832853192),(831,8043708243427744768027),(832,73148535320217816925634729),(833,10588926528356308271118),(834,3547451),(835,1693423836756623461),(836,8486322025257252274310),(837,8633913992245169733770),(841,1135013221050056750),(842,1116992773615968284),(843,13960306888),(844,14647165183078376472610),(845,15938563405315924803646),(846,3187043),(847,7084337941660231131200),(848,3367562266169254648034747179188135930823508002),(849,3350823),(850,2028384577127457100133599765872650),(851,136902151209143),(852,163425616307353245215308726278),(853,98416962224275),(856,316948317427443050603918704654),(858,3547439),(859,70730204160228680669446282),(861,3383607),(862,963873135131844742),(863,963870386419859479),(864,810742502202146832),(865,134702188298408),(866,3547447),(867,21270102388880153782602787025580441614),(868,100616455315603),(869,941366134929875094),(872,1906774311216278323433512003518490),(873,118208171458695),(874,80273610948675),(878,8080601732130087682126),(879,3547457),(880,121506236194840),(881,2028448957264014187361744988487686),(882,3285347),(883,9150639005139001606187),(884,14942313105852063088706),(885,15052993570294320398402),(887,1094492919233421465),(889,3023183),(891,3481935),(892,3514703),(894,247616723276760140688046702610),(895,80273610948709),(896,4103511361873140064044612982703355929691545634),(897,3383643),(898,3416411),(901,3514715),(903,1044962122311065775),(904,711649014735487006),(905,11622025292067889725502),(906,1035908187906162790),(907,1089951383434608754),(910,1085485170893947048),(911,72542670444344602361274512),(912,3449191),(913,3481959),(914,2941275),(915,139101174431925),(916,3984978645767281827854),(917,16980353239),(920,6899902026121131114550),(921,14765645969),(922,106115490029721),(923,1080944184179867760),(927,3023169),(928,2231330005192241800838497230733354),(930,3383667),(931,3416435),(932,3449203),(936,316947410733078338533331492890),(937,702641815480746012),(940,14228791503),(941,118209782210714),(944,1116972981198831736),(945,1053922586415644778),(947,2596457949944826978045973162868796),(948,7932816107608877383704),(952,8855491110951476633678),(953,120409073901718),(954,2596457949944826978045973163114558),(955,15495841547546895564862),(956,13577348635934796931113),(957,15790989452726248390718),(958,1441220604597854264),(963,941338644119191692),(964,76171477310752275358351477),(981,684627416971264024),(982,8043618173089699971210),(999,94905289007684416478355482),(1000,842273747646120104),(1015,16711401502),(1016,316948317316753594907674402878),(1025,810742502202212376),(1032,127008760471591),(1033,783706608773414958),(1035,886400735683257500131486654502),(1037,105565600006207),(1038,1053941280395296874),(1039,66800715536541482602315915),(1040,927821796849270862),(1042,117659825176744),(1043,981864992377716826),(1044,91819892457607),(1046,114363102478407),(1048,1135039612953878729),(1050,106115422945461),(1052,623996742093032377856596476104),(1054,106114953109671),(1055,1135006073687965820),(1076,127008760971369),(1123,810742502202245148),(1155,126457662546031),(1156,13208400242012188368963),(1157,1810641),(1158,108203325476542386793103430),(1159,131956831797359),(1160,3383655),(1161,1117019162029252638),(1162,2941231),(1163,716158662482206859),(1164,932357836364963985),(1165,1080962878159519856),(1166,3449209),(1167,3088753),(1168,109411845440759198718222378),(1169,2535581007247460636867288379924506),(1170,133606435250377),(1171,3383599),(1172,127558852501670),(1173,1693419988130340967),(1174,15237587130514961842238),(1175,14056995511447355031608),(1176,316949224417054772338388090936),(1177,4464634545523806453830),(1178,3383611),(1179,118208171548814),(1180,8634058125577939419337),(1181,4464634545523806421054),(1182,132506990542953),(1183,9150666051479267770566),(1184,14228791499),(1185,116562125701262),(1186,7932924208294122405951),(1187,3547423),(1188,91277958128505568962666538),(1189,309519165923712735831820460046),(1190,100617260548135),(1191,136355080093864),(1192,6641602578041531351174),(1193,105565331374143),(1194,102266795728959),(1195,136354878636151),(1196,777458686794480180998057615391),(1197,136353804632183),(1198,136354878374007),(1199,927840490828922958),(1200,11142315339769518088206),(1201,747772005199160333168063791118),(1202,102266258858047),(1203,932354533937168400),(1204,968374535870169230),(1205,94905288935628472513347613),(1206,517286693199637728055689100903967705489437),(1207,936862535705477259),(1208,981900729593028786),(1209,1135043461982617785),(1210,14020088512500382261301),(1211,8892375600151817486536),(1212,3023207),(1213,2596457950851595143245139148595256),(1214,4612231016111888195640),(1215,837771247731761298),(1216,2629947),(1217,12080996520),(1218,132506990739663),(1219,1040449725315334286),(1220,559606930624056423382736355374),(1221,102266796490815),(1222,118208171557017),(1223,8929043885775195013239),(1224,1089971175985963038),(1225,113811198828698),(1226,117657543196806),(1227,100615985512601),(1228,932356186828955793),(1229,7261394826717245441077138673819695),(1230,102814941265950),(1231,12953550905),(1232,2231297813310500709282568720433166),(1233,3449143),(1234,544755279439176704206725947536),(1235,810742502202261534),(1236,3416379),(1237,136903896195229),(1238,8634013086278767951950),(1239,1134987379708313724),(1240,864771402066083904),(1241,837749804301860922),(1242,1135011022429913244),(1243,9298028310144627409052),(1244,10884029409635961733186),(1245,170161290407195015609613930756355599433762),(1246,121510733422799),(1247,1040449725382910154),(1248,16980238489),(1249,16980353224),(1250,1139528363737342043),(1251,3481903),(1252,128658296397871),(1253,932356186829086879),(1254,132505044336838),(1255,117661569892447),(1256,9150670557827942711496),(1257,8486326530506415587462),(1258,1135028616763613340),(1259,124806650757288),(1260,819735405792378934),(1261,869295344068010120),(1262,8634004026296579121167),(1263,1040432131183337622),(1264,3416445),(1265,3514655),(1266,932341340804661275),(1267,113810125045899),(1268,121510733381832),(1269,113812004135051),(1270,819739253143093302),(1271,9150639029324163661929),(1272,9298239983175135625327),(1273,138553096478876),(1274,12215066743),(1275,1116992773750186014),(1276,102266259095598),(1277,21270183513566808711825870972300435470),(1278,96217939001483),(1279,7933045820878834753671),(1280,62478746433753490595119764931848126520),(1281,102815008759955),(1282,1139535513248047272),(1283,8633787863964255625246),(1284,7084265876919165763648),(1285,824241204979908742),(1286,842260551895662682),(1287,105565331505215),(1288,819734300642762777),(1289,968389379277111431),(1290,1116998272918937664),(1291,8486326528306385674374),(1292,1117012566570098778),(1293,120410952949907),(1294,3383631),(1295,138555109851265),(1296,1134993976173994014),(1297,136352327803005),(1298,1040449725382910094),(1299,136353804197953),(1300,136352327802993),(1301,16175038669),(1302,9335169500120178032760),(1303,113813212225695),(1304,74962256293718160435437736),(1305,954877484105007302),(1306,954867036932235413),(1307,14698602704),(1308,837771247530205330),(1309,102266259619903),(1310,927837191353917486),(1311,119861130018911),(1312,94905289007684416478371869),(1313,1044962120432017583),(1314,1040432130981970062),(1315,1053955573106466846),(1316,1134992872366907451),(1317,927847088032440384),(1318,105564794503231),(1319,1117012564959494239),(1320,810742502202335366),(1321,114852565094406981989916701),(1322,1117005967889727583),(1323,981870484633411611),(1324,1035923583082487942),(1325,131957099716711),(1326,6369300612286688061334925932847151),(1327,3481969),(1328,131957100232815),(1329,3383659),(1330,37783396492999086157127754),(1331,8855491099955487432747),(1332,309521583996834513707028054072),(1333,1040445877024710791),(1334,14295613486),(1335,1116994424628682904),(1336,13614192581737469198378),(1337,11476918411),(1338,2040012),(1339,118210050646163),(1340,2596457949340142698302025318760490),(1341,2454458798891753094050231674724402),(1342,1135043457754038391),(1343,15200693644017347133496),(1344,118207566995527),(1345,105565666361408),(1346,8043708243432174247961),(1347,13577380161131920351249),(1348,9298275992726473170974),(1349,3088755),(1350,139101174407321),(1351,100615985512595),(1352,120408805466259),(1353,8080637775221026275462),(1354,9298249016208954138736),(1355,120958896808081),(1356,120407194837134),(1357,1715940185089073232),(1358,936862533691826311),(1359,111830250545372059864285234),(1360,128655344099466),(1361,41875550106091177529371463686063112206),(1362,963857741969014879),(1363,100067235840063),(1364,7896075762192170188968),(1365,132505379938511),(1366,1094477526070509718),(1367,94906986144187786790887450),(1368,117661570228383),(1369,3121467),(1370,113810125013127),(1371,1761484),(1372,963849490396471311),(1373,7084261359569871495198),(1374,111829992263922432835280951),(1375,9150566931049000927325),(1376,3481963),(1377,963876435814473896),(1378,1117024661198004336),(1379,74960522092586008640290936),(1380,3416427),(1381,1085481323139809415),(1382,11142477495744583819302),(1383,981883686357368922),(1384,132505110683753),(1385,9298248997517256466510),(1386,932332543839166510),(1387,113810125037703),(1388,76171514199766513923891408),(1389,14020088508102268911676),(1390,981870490875461722),(1391,869293695404482672),(1392,968389382498336903),(1393,968389382498779286),(1394,7084252354570109820987),(1395,316949224417054775087435759672),(1396,14430118095),(1397,13893214406),(1398,1116998273120706712),(1399,131953543463056),(1400,75264524642109965081100456),(1401,118211594215559),(1402,14832853207),(1403,1657393389933256784),(1404,515043509754858294182025461899),(1405,69519986937908557633470598),(1406,14832730312),(1407,1040449725315760270),(1408,2028392006581302911773276692037642),(1409,936862535503962271),(1410,16711901392),(1411,869296994879168658),(1412,14228791441),(1413,16616688732438838669006218255830958086),(1414,1117012568180719711),(1415,8043708237934213775455),(1416,9150454358654328406168),(1417,16174973137),(1418,87421510361227),(1419,981897980679020598),(1420,981897978665754648),(1421,136353804820632),(1422,119861130412127),(1423,136905573728361),(1424,9298280515572252205225),(1425,87421577486478),(1426,10671513742),(1427,139104932995265),(1428,106115490046121),(1429,12953518253),(1430,1802441),(1431,16980336841),(1432,1062978720112394410),(1433,981902376980406299),(1434,930969599633477189230731780152),(1435,777502515631912663149721124911),(1436,117661570228358),(1437,113810125013131),(1438,1058466322915647686),(1439,133056142303399),(1440,14765629585),(1441,828762948898046099),(1442,37783396492997436016934968),(1443,2596440616365613605679483058634778),(1444,114852565094406983399596124),(1445,106115020071065),(1446,9298244509318241820880),(1447,13356005721448725102666),(1448,118211594076231),(1449,1058470171474796714),(1450,702645114417438744),(1451,1040449725517127830),(1452,106115221594269),(1453,114363102093451),(1454,138555110105273),(1455,936862535235395729),(1456,102815008792718),(1457,40212798132124515466842117531096301624),(1458,126455515504774),(1459,8929075414271926919334),(1460,15348267594957219151934),(1461,106115422945437),(1462,15200693646216236204092),(1463,12215107647),(1464,118209782210702),(1465,21270183525946209141573162417326088221),(1466,98968060395688),(1467,2596440616365613470553899903827994),(1468,309517654766505787482681237533),(1469,2596440616365613470552250971996182),(1470,316950433342860874519413391422),(1471,111228886720091576758796392),(1472,114363102478471),(1473,112163609231406),(1474,132505044336775),(1475,1035948325181448397),(1476,130870573684138420438614038),(1477,8671005660219488985293),(1478,8486331036855090659496),(1479,102266258841655),(1480,15906504909),(1481,100616656699542),(1482,869295345343209638),(1483,14362820671),(1484,8965982360984378499136),(1485,1044962122311319758),(1486,1040455772629557383),(1487,6789226074074862731402),(1488,8043649714780571410522),(1489,8486488679886492393677),(1490,16980246728),(1491,100615985537171),(1492,614090803558107662684249514167),(1493,916182623360171380288575553618),(1494,2454431560583041301546289728946210),(1495,316948317427443049505212481562),(1496,118211594018951),(1497,1745104),(1498,477900471950717255278740512902),(1499,1121528814205984976),(1500,108205022599515166275854434),(1501,6863008546769201127487),(1502,10671538315),(1503,8117436689975294009492),(1504,76473708761179823231574216),(1505,10671472667),(1506,10670530575),(1507,70730683825120790760251596),(1508,8634058125577939419334),(1509,9298244509318241714380),(1511,864790096045736000),(1512,316950432973840415854866948125),(1513,1040449725516931207),(1514,6752296548333794738314),(1515,990879339733221515),(1516,12802616912785301028926),(1517,104576695564619044209549341),(1518,101167352135849),(1519,1094492920239800467),(1521,13758603409),(1522,13614273655877214765116),(1523,37783212016548399215534140),(1524,6752292044734167334958),(1525,810743601982406702),(1526,9187577558973266985127),(1527,127008761258150),(1528,828762947421692051),(1529,16175038676),(1530,37783396492986988710264861),(1531,87421241925767),(1532,113811735699591),(1533,10671472663),(1534,8855306451275415355536),(1535,12953518141),(1536,114855074135334932053917804),(1537,309520677302469803284835729470),(1538,869293695404499089),(1539,106115490046105),(1540,9298244509316631068873),(1541,8117283551094953418892),(1542,544757697290793402271456731276),(1543,16175038679),(1544,1139543211507310793),(1546,8560329705972183711912),(1547,9298244509318174605513),(1548,8929061901822569136274),(1549,8929264565456209174663),(1550,7121294492848293650486),(1553,2596440618179777179421165010698302),(1554,842273746773524627),(1555,1085496718383546573),(1556,113810125045905),(1557,6899906541816393212043),(1558,8929151935873978343439),(1559,1044962122311327951),(1560,1035945575999725770),(1561,14020088512500852293692),(1562,102266795712559),(1563,14832722120),(1565,1058460275534053515),(1566,9298244509318241714379),(1567,9187564043225576104141),(1568,1058460275534569670),(1569,70730204196260227071967433),(1570,8634058129426297249993),(1571,16309338339),(1572,113812742193227),(1574,9187564043226314367183),(1575,900812294048522374),(1576,133055538421906),(1577,1040449725315375251),(1578,1117024664487215302),(1579,12215181455),(1581,1072111691360845350930693349418),(1582,16980336848),(1584,16711819471),(1585,16712081617),(1586,16980582608),(1587,139104395944143),(1588,16644964585),(1590,9298280542513306992820),(1591,1121523863249158325),(1593,8117414170877511278732),(1594,56826413423925238221193367),(1596,106114953109646),(1597,104575551798932480008347677),(1598,6715331001493094449206),(1599,623997044361407791257462669479),(1601,87421510344839),(1602,2596457946922180315549132560752669),(1603,114852675792881974466011165),(1604,968387729405624455),(1605,2535600816102142132265419658395682),(1606,936862535503962251),(1607,14832697501),(1608,124826313759667769133744190),(1610,111830250545372059864416338),(1612,4612194984015327526972),(1613,8966158069548157419667),(1614,114363102462150),(1615,13577380161131920359471),(1616,139101106339898),(1617,13960315080),(1618,74962293182699961126068424),(1620,309519165923766777377276010522),(1623,1085481323207401670),(1625,15975375797879497375758),(1626,98416425255046),(1628,6863008549519725232191),(1629,968387731083485319),(1630,114852675792886373519163437),(1631,8486470663288824971398),(1632,309519165923762284773838561294),(1633,1040432681274695830),(1634,788210208669253766),(1635,7933036814229268979851),(1636,8043748777478558138458),(1638,968391031765778567),(1640,282281160255261575416230772770),(1641,127007486189734),(1642,8633913996085943459883),(1643,1040455773166624934),(1645,69823804979453883109982342),(1646,599232499111764944048062873743),(1647,111829918476951087208980562),(1648,14765203601),(1649,316948317427443050603918737446),(1650,93696104969681552993083430),(1651,118211661652110),(1652,130306960687304),(1653,936862535705018507),(1654,1044962121573064870),(1655,132506990543049),(1656,111225898316026438419841127),(1657,13060772240176380764199),(1658,8486470663288824971407),(1659,127008760782983),(1660,1053962174002225353),(1661,15385116045458291703858),(1662,100615985488010),(1663,13577744960948678803564),(1664,963870386017198219),(1665,824246153319137418),(1666,828762947891486858),(1669,711654509138894875),(1671,1022436975872401546),(1672,8043744287073070301279),(1673,9298249004114326233178),(1674,711654512695713822),(1675,16711909583),(1676,114852675792886373922201660),(1677,515045625707084013109853143180),(1678,126458200121478),(1679,111829992268435379989569586),(1680,927828394320977935),(1681,927837191353647150),(1682,136903023378527),(1683,13355929156955920621615),(1684,815247750492995727),(1685,14698545352),(1686,102815008792726),(1687,7600896314770914394139),(1688,7121285483450149871763),(1689,1089967324742025232),(1690,1089970077414260850),(1691,106114953109639),(1692,869293696142925970),(1693,837755296490397713),(1694,842253403929231450),(1695,100949253964441708053258310),(1696,96217938968711),(1697,96217938993287),(1698,981886985562701887),(1699,120407194804371),(1700,133603548201018),(1701,716156463526002742),(1702,837768498281513018),(1703,113260301639771),(1704,118208171581587),(1705,76171477315281166303436978),(1706,112712559599764),(1707,118210117738644),(1708,788217355763310608),(1709,7932924197847889485967),(1710,7932924197847889428614),(1711,968374537145409671),(1712,9187532497135450030186),(1713,104576031423286146071388186),(1714,8892380082307343507486),(1715,136355549880488),(1716,8929278042715825545322),(1717,9298248963432396005392),(1718,8929205985121787617370),(1719,73146875099735434166681735),(1720,1135028616763637916),(1721,8892398125847945208020),(1722,113813010899089),(1724,96217938968721),(1725,133601266450462),(1726,129203219939358),(1727,986380138286637190),(1728,8929061902373466046630),(1729,76473561182725833286451372),(1730,1035926881885814886),(1731,7121294485151041167390),(1732,1646745),(1733,1085473625149259806),(1734,1085482419764977679),(1735,995413729243398294),(1736,56524034291472454583926918),(1737,7932942225441410891910),(1738,1085473625283657782),(1739,869294795721416758),(1740,711654507393826841),(1741,14765711567),(1742,1040437629077069999),(1743,87421443252359),(1744,8486371567602268176486),(1745,101167351849095),(1746,1035934029248323686),(1747,128150749096656005726191675),(1748,599232499111751435999570624679),(1749,851281496925184150),(1750,1121483178768482438),(1751,824254950485901447),(1752,75264635363083714307678375),(1753,601696894284332867983982583872),(1754,14905496164052754554914),(1756,75264635363083714307678358),(1757,9150666051479267508390),(1758,1121502422369714342),(1759,9298276032309361516649),(1760,101167351980179),(1761,87421711663243),(1762,96217939026059),(1763,1117010369292337304),(1764,10603716655),(1766,8486371570351584174182),(1767,102266259726474),(1768,8929075413172348158121),(1769,7121289989798824869934),(1771,133055269232695),(1772,1089999768255258822),(1773,1116991675178483832),(1774,8929061902373466046633),(1775,869296445190430840),(1776,6125867125761139764114778331930638),(1777,8671005660219421343883),(1778,128656685785135),(1779,136355549028417),(1780,109412398870107956040917039),(1781,14832345241),(1782,14832312348),(1783,113261912113215),(1784,2535593388461943322484615368130577),(1785,113811198828694),(1787,222109000056931),(1788,842269348257308817),(1789,117570471193471488694116358),(1790,8670933598776824316038),(1791,932347937874485393),(1794,96217939001489),(1795,309520677302469799986300674090),(1796,87421711687819),(1797,2028404386284037923464322595741730),(1798,1121530463808970936),(1800,1058463573800632415),(1801,10537345169),(1803,14362591297),(1804,91279766121120363733966886),(1807,16712081628),(1808,136902151209141),(1809,16711393425),(1812,111528019076954854573981755)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2242575 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xec467c85cd127d 0x69a2e6c62516ae 0x2bfa5e6c0f701fe 0x2d8c6ed4be180f6) (w 0x17dc4764b63907e 0x297447b4c138bea 0x307e2fd890094bb 0x1e82034c5fb00d1)) (q (w 0x2aaa610c79f0bea 0x2d5c1d8809508f2 0x30e6178893a9557 0x312e47f8b4511f5) (w 0x23e262cc3b118a9 0x23f262fc88b03fe 0x23bc47b86e700d2 0x1a644489051202))) (q (q (w 0x2a02340c1b30d01 0x307c4774a8181b6 0x312c47e4c139826 0x312e52f8a86983f) (w 0x1b9c3f581170641 0x255c2c64c6b9112 0x244a8458d90fa 0x24b453f4951801a)) (q (w 0x335c1308aaa94ff 0x31c629f8a7e9557 0x335a4a1c3b11285 0x118c5d44c77812a) (w 0x2d2c1af891a9753 0x3c0d08dbc9903 0x324e0068b750012 0x325e014848b1671)))) (q (q (q (w 0x1a9a111c22304c5 0x17d46714ca78552 0x39c5a14cab83fe 0x1c0638085ae9687) (w 0x32b62bc85f50ecd 0x32c63d081850fd5 0x23dc52e859f0e25 0x166438047139b92)) (q (w 0x32de63f8d808e03 0x97a665c29d1719 0x36a46c0425f8bee 0x15e46784ccf971a) (w 0x33e63cd879d19b3 0x9ec5ba4d078f46 0x34361148b8d1a13 0x23ec4798a951a3d))) (q (q (w 0x35a62bc8d689a3f 0x23b447485d91a31 0x1dd268cc8eb11e2 0x7c42994d778af2) (w 0x181a6dbc1cd1b53 0x316c34d4dcb87da 0x173e2e78db69bab 0x181a107ca73041d)) (q (w 0x5ec0bf812d1b46 0x2cda1bdc56306f6 0x1dc21345638d0a 0x181c0ea8d0494e7) (w 0x341607c8bf68c0f 0x1f6a6facd5b16e1 0x38063ef87e505ca 0x282a2e9c5d30a6d))))) (q (q (q (q (w 0x314e025809918a6 0x380e0038a590d91 0x36ea707c04b029d 0x385607982c9034e) (w 0x1fac480896d11b9 0x5fa70dc889120a 0x387607e817b18a6 0x4b44eb805d02c1)) (q (w 0x1761648e151b76 0x380c70accdd02fd 0x3cc0d64e2581fa 0x1e8403788c09c4f) (w 0x30b6616879e9c57 0x33dc16a83310301 0xffc1f8433183aa 0x74e0fa81d287e3))) (q (q (w 0x1da20fac0fd1289 0x6646da476981da 0x2b7e12d8ade928b 0xc8218fc177063d) (w 0x5dc191432182ee 0xc760bb831c8647 0x25824b5c17712d5 0x17f4672496182ee)) (q (w 0x34fe27b8d3e99cb 0x32426dac66f150d 0x30c1b84c9182ee 0x34e0da80d286e3) (w 0xd222f9c5fd0be5 0x19ac67843498ab2 0x12ce0bb84b299e3 0x36aa265cdc90995)))) (q (q (q (w 0x66c3524dab8542 0x2c060cd8b008d4b 0x1b424a5c1771295 0xa8400e46d182ee) (w 0x1bf61c886fc803b 0x382a158c6570561 0xdfc2c34e0b833a 0x389e07c8e268b0f)) (q (w 0x26825bbc17716ed 0x5dc6f049a18b4a 0x6760ce8b0a9bc3 0x31b22c5c1770b15) (w 0x5dc4b64b0b85fe 0x31b62ce8df092db 0x2a8a363c4f70d8d 0x296c6834aa38396))) (q (q (w 0x341e2fb8d1e94b7 0xd9a380c6650e01 0x198455343678bea 0x24362ca890c954f) (w 0x33c22f9c1770be5 0x13dc6b14cf18b2a 0x25660bb89589a3f 0x2df26b1c9c91bc1)) (q (w 0xbd44124b7d8cce 0xcc40a08a0a9bc3 0xcc607e8a7702f6 0x22f445c8ad31255) (w 0x23f468388ea9be3 0x2ff41a78dd09a0f 0x8841314e2d8716 0x4bc1a98ba702c2)))))) (q (q (q (q (q (w 0x38be17e82f505f6 0x3742718cc511761 0xb32719c38b06ba 0x2ae445a42cd8372) (w 0x84610e82109573 0x2092393c2f50e4d 0x363a71ac25704ba 0xbec6e04d8f898a)) (q (w 0x3f40bf8e2519ba 0x37046d18a0a9c6f 0x3f40bd817f0096 0x182c645863e9c73) (w 0xbb448e89e109b2 0x2d143bb8b690406 0xbb62ec8177068a 0x25604a85710a75))) (q (q (w 0x140c2b4822b0a49 0x38ee30f8a608457 0x24b271ec3450965 0x1ce44888a630456) (w 0x8ae2cc857919e2 0x8aa71fcdc10c0d 0x99c19a4e418a7e 0x391631688ca9c87)) (q (w 0x2324466853f0456 0x2bc46988d1119e 0x14c416486ca8457 0x157c6e384530a66) (w 0x38b417d8e2f13e6 0x18bc115862d0a22 0x8ae114871f1636 0x2c6c365c4531b8d)))) (q (q (q (w 0x12045eb81aa9c5b 0x232a723cb2d0956 0x234c46488cd1c82 0x2ff45778ddc9c83) (w 0x3926114822b1bbb 0x390254dca9b1691 0x39061148069015e 0x53c0be4e4b8456)) (q (w 0x15d41f684231c06 0x114c2c88263043a 0x1c7c58d89f31b8e 0x2fe40d6442385f6) (w 0x584096857507de 0x98c1118221043a 0x392c2118ba706d6 0x143c115871f1636))) (q (q (w 0x392417a82fb0452 0x108e5cb820287df 0x8ac1f7862b1c81 0x1a045fe43ef919e) (w 0x5ec1648dba88a7 0x50c4ca4e4185f6 0x114c60d8a911c82 0x390628886310452)) (q (w 0x389c4f980890d95 0x2c6c0be817b02c2 0x25b2365c22105ea 0x1f7438586850eca) (w 0x4b43bd869b125a 0x23144ca859902ee 0x1b2c46988cd10fa 0x18ac60d871f015e))))) (q (q (q (q (w 0x114c17d82631c82 0x1b2e114822b07de 0x222c4f881770d61 0x1c7e26b82028d63) (w 0x16640bb89f1868a 0x233443e88c50fba 0x6e403386b111a2 0x1b2c3648ba7164a)) (q (w 0x8a422982f5015e 0x8ac1f78e410c56 0x16640bb871e8d63 0x21f4462836b0fba) (w 0xcdc46988d1119a 0x114c17d86b10d97 0xfbc720862b0452 0xe2a115c8cf0456))) (q (q (w 0x378412a83ef9552 0x8ac358c25504b6 0x276c052817e9553 0x47c3f640a581d6) (w 0x296415c8cce9c4f 0x2aa412d8d050452 0x38fa720c22b0716 0x1f52724c36f1c12)) (q (w 0x1c02725c87f09ae 0x369c5be8a5f1156 0x297c3804e4d82ee 0x240c47d8da71c9f) (w 0x22bc41b8901110e 0x179c1ce84730d96 0x27cc6e38433088e 0x3904724828f16b2)))) (q (q (q (w 0x2aa458d825b015e 0xe2c10f822b014a 0x2aa45398a929553 0x55a549c22b1a0a) (w 0x96c5498aa985ea 0x37841f7422b8456 0x6c052803487df 0x3ac6c489db02fe)) (q (w 0x95c1f74a9384ba 0xbd438e43ef84ba 0x974720c38b0e3b 0x262728c22b1c93) (w 0x368c0bf4e538096 0x11141134e5581f2 0x27cc26b8dc70846 0x2344462836b0fba))) (q (q (w 0x974467833711a6 0x394411583ef1526 0x12045eb8098844f 0x13fc59684450956) (w 0x2d32211ca9909ca 0x13fc6e383cd0c56 0x5f402784d09ca3 0x11e40d78e578286)) (q (w 0x137c5894e598956 0xdbc728844d1cb2 0x395410f82610846 0x2a4454982290716) (w 0x39465a288d28847 0xfbc113871d0845 0x34c2113c22b04ba 0x2d146df422b84fe))))))) (q (q (q (q (q (q (w 0x62440643ef94fe 0x1c763d087c70847 0xe2c16b82f11261 0x13b41424d31815e) (w 0x3724698871c850b 0xbd417d8157044e 0x18b453041578716 0x1e5c0c487ba9a63)) (q (w 0x6243c04e5b9002 0x135c3e587a51cbb 0x1c7472d88cf0406 0x209272dcdc911a6) (w 0xd3c72d8e5f84b6 0x55c19b835106a6 0x55e11382291a62 0x203c3d181850fd9))) (q (q (w 0x231426b87dc9cb7 0x39866e48e5b0406 0x398e3cf81850fd1 0x39844684e659016) (w 0xd4c1148d311cca 0x89c0ab8c07066e 0x301c1a783511cbe 0x6fc3ff415782ae)) (q (w 0x209412a81bf8f72 0x89c1c582fb05ea 0x399617d88249cc3 0x233a733c227037d) (w 0x3984733825b0d96 0x4942594e6182ae 0x37761148ddc9ccf 0x39a60ab8e6105fa)))) (q (q (q (w 0xe2c734825b0d95 0x233c0ab8e6105fa 0x1b2e5aa87a682af 0x2d5640781830fd9) (w 0x398640481830fcd 0x2aa612d8aa90715 0xe2c17a82551bb5 0xd3c6ed4e6984b6)) (q (w 0xd3c69a4e6b86a2 0x18bc0ab4e6d86a2 0xe2c16b8e509cdf 0x3772728c71d1b92) (w 0x2d543e44ddd9cde 0x39945a2835f1ce3 0x39446ee82d705ea 0x1c761138dc90e3a))) (q (q (w 0x54c2a586d509b9 0x246c004800d001e 0x1c0446644dd86de 0x137414788231146) (w 0x10cc255860b08e6 0x145c1fd84ff165a 0x1764101863f09a6 0x24b43b287550e72)) (q (w 0x234c10f83371b92 0x2bc0ab84ad1552 0x1c7412d82271cde 0x13761ad8dda87f7) (w 0xfec468451784aa 0x2bbc6e843fb919e 0xbf41c5821f04c6 0x15be2b78ce08e3b))))) (q (q (q (q (w 0xfec0ab82290e3a 0x55e1148157090a 0x1f2a1fdc1831005 0x1e0c6c38485831e) (w 0x55c12e82270f4e 0x1b2c0c18e5c8e3b 0x1c741b582271553 0x39240ab826104ba)) (q (w 0x128c5f9471d82ae 0x1e540c287dc9ba3 0x89c0ab82610ffe 0x1c7417e838b06d6) (w 0x324a0abc15704ba 0x89e10f834f1642 0x1c760d981f11615 0x3604004800f1769))) (q (q (w 0x16c57c4b2186de 0x12a467e8a751612 0x186c2a982d10942 0x2c8414e8b8d0552) (w 0x1a9c10f822717fa 0x55c11482ff0e3a 0x2bac04d80aa9927 0x29d45848b41081a)) (q (w 0x186c0e981010016 0x324c17f84a10952 0x2e3430d81d50a5a 0x2c8414e82a90572) (w 0x89c10f822917fa 0x55c17f871d0d4e 0xaa41a4861a8137 0x333a080c2ff053a)))) (q (q (q (w 0x26c0808b0b0a9e 0xbfc35382270e3a 0x5ea04dc22902ae 0x26a0abc17f1ca6) (w 0x26c1c580d51c66 0xd263118b9683a7 0x77238ec5ef0b69 0xb2470c4c938786)) (q (w 0x324c45a4ddd8372 0x2ccc46589c31a3e 0x1b2460c88c519fa 0x1c1427984d31bba) (w 0x21f433189c716d2 0x1c74271861f0692 0x74c04d87270c46 0x1d6449c4349815e))) (q (q (w 0x13ae27584e31386 0x209412a8349037d 0x1c9c0e982fb05fa 0xbec71d80d50136) (w 0x38d404d822903a6 0x25420dfc09b0e4e 0xd541b08d8103ca 0x1c9c0df82ff0d4e)) (q (w 0xe4c4dc409b8136 0x37a42b581c507ea 0x5dc2bc81ff15ee 0x74e49c8dc6837f) (w 0x14fc2a585e3037d 0x24c43438dbf0a9a 0x24b43aa873914fe 0x198c4e38b691592)))))) (q (q (q (q (q (w 0xd262bc8cf0837f 0x1de44ba851319a1 0x74a49cc5791bd2 0x158c3a141d39636) (w 0x10cc3ac8af7050a 0x232c469862703a6 0x10dc4a545638c4a 0x158c45a8ab91373)) (q (w 0x1894469887d1196 0x95411088cd0f2a 0xbf417a8b29104a 0x158e04d838b0c52) (w 0x158a55cc62514c1 0x16322b1cb291c82 0x18a40f28b9504ce 0x173c2b183370136))) (q (q (w 0x163604d81e5172a 0x27cc64c84331b8d 0x24b2594c88b1c96 0x2b6c05287651b92) (w 0xd6c3138e4b1652 0xcdc4458d4d1106 0x26c2b18629043e 0x10cc20889ac814b)) (q (w 0x19041e985e31c9a 0x19c26b811f0982 0x6e4313823711ae 0xa3c1ad82b90fca) (w 0x1b9c62f81ff103a 0x1c144e38c5b0336 0x2da4331869b0eca 0xcdc0528177125a)))) (q (q (q (w 0xe24314858d17fa 0x26c2b1821f0452 0x299c0bb8dd4814b 0x18a419b80a5110a) (w 0x29604d85630712 0x10460f285cf1729 0x271c31b458d92ae 0x6e43138b370d9e)) (q (w 0x173e412835b0572 0x29432d887d0b1a 0x26c2b18629043e 0x294312809a814b) (w 0x26c314887c814b 0x18de08f8ca88b1b 0x26c1148ab90149 0x158c10f85ce814b))) (q (q (w 0x29412e86290c4a 0x16362c681770136 0x87c28482b91039 0x13fc5d98b4d1466) (w 0x27246f28831088a 0x189412e858d0b3e 0x187404d8563014a 0x247c495409b8136)) (q (w 0x140c53c40a599e2 0x233446588c90af2 0x127417888d3119e 0x158e13f81a48a13) (w 0x241c47585a11179 0x15e45388cf08b1b 0x234c46788c90a06 0x241e1a48da48b9f))))) (q (q (q (q (w 0xf2653f83ef0791 0x346248fc5d90f91 0x2faa4d6c8f1068a 0x29c64fc834f06a2) (w 0x190c31f84d7082d 0x378220bc63f1ada 0x275a53cc2430492 0x90c1248a311b3a)) (q (w 0x2ca604d884a9573 0x90c1248de10715 0x2b0e59482491586 0x20742bc8be519e1) (w 0x246c19b8da50c5a 0x2ca610f834f0492 0x37c46e383c30b09 0x14fc3048a870866))) (q (q (w 0x2cce3aa8739015e 0x136c26c857f1759 0x2a54619863f0c16 0x22b447f87e711e6) (w 0x2bc59988fb1066 0x1d9468c8755093a 0x1b2c0c4848489b3 0x1d9468c8a5b09b2)) (q (w 0x21f40bb892d0e72 0x121619b80af093a 0x24b449d8b331ad5 0x2a4472c44d9815e) (w 0x25b426988d9165a 0x23fc3f388851866 0x26a438284d911f6 0x2bc4968b690eca)))) (q (q (q (w 0x2e5c121836f049e 0x29e41c58e55066e 0x2b0c04d89f91572 0x2c946f18cc489b3) (w 0x220226dc58d0126 0x23ac3df87e305da 0x20ac45488f111da 0x2bc72a84db09b2)) (q (w 0x90c1b7828f090a 0x93c55c8a790716 0xbb6561809b13f2 0x30e43f181831009) (w 0x93c17686cb1cc2 0x26c4fc8ab9172e 0xe2c1b588d11586 0x2b0c4fc824914f2))) (q (q (w 0x129c61b42ed8136 0x10cc6f884ff1862 0x1ce43aa8609150e 0x165449d892d1ad6) (w 0x61440444858a7e 0x5dc24287e70f3a 0x614402448590fa 0x3ac24287e30f32)) (q (w 0x90c127836f003a 0x24ea242c2fd0716 0x35346d2878902ee 0x2bc242835b1902) (w 0x27e455c82430492 0xbf41c5809b1586 0x614406448585da 0xd6c00e87eb01d6)))))))) (q (q (q (q (q (q (q (w 0xe2c2428ddb0f42 0x93c12182ed05fa 0x26c56189f90492 0xbb61e48c1e803b) (w 0x9741288a711ba5 0x26c00e8257090b 0x13660c48808803b 0x127226dc59518e1)) (q (w 0x18a45cb46cb8c4a 0x189c55f4833803a 0x1fac2bc8ac3990e 0x2072599c88911ee) (w 0x924121835b120e 0x136c6e649078716 0x26c4fc890705ae 0x2cde4ab892d0e72))) (q (q (w 0xe2c124824309b9 0x234a5cacddf09bb 0xd6c48d4b37966e 0x2e5e1c582490486) (w 0x189c0624a7994f2 0xaa413d82d10baa 0x14341c5824306de 0x26c31489f90c4a)) (q (w 0x136c46440c5803a 0x24b43b286251666 0x74314883312ae 0x23c2599c0c505ae) (w 0x255c599890509b6 0x255e06282d71066 0x255c599c2431235 0x27e406282f505f6)))) (q (q (q (w 0x31604d801d0c52 0x3145ca8833166d 0x7431489f90c4a 0x27e40628a790136) (w 0x1b2c00e809b0c52 0x26c31489f91572 0x9444fc40c5803a 0x74062809b0c52)) (q (w 0x24445dc82ce803b 0x24ea062c73904ce 0x1f0a365ccf11ad2 0x1b2c73848339cc2) (w 0xcdc68c8dc91066 0x24b43b287390716 0x2032365cd311b92 0x1b2c3e387eb0306))) (q (q (w 0x1b2e00e8c131c72 0x304c698830105d9 0x132c176495785ae 0x746988c1312ae) (w 0x63c3d0495785ae 0x1f1c3f58e6914f3 0x1b2e365838912ae 0x78402282951601)) (q (w 0x159c2b4863f0c1a 0x298c4f0891d0a4a 0x1ce439d873d1222 0x15e428185d90b5a) (w 0x214442b88530a7e 0x2154427885910b6 0x356c5b040459826 0x1cee17d8e2f1c06))))) (q (q (q (q (w 0xe7411580d71aa9 0x123c24a8b63043a 0xbd417d873b0996 0x1b2c1a9838b05ae) (w 0x34c418a801d008a 0x149400c8394808b 0x35e1808dc88033 0x1e821cac3010995)) (q (w 0x51462846cb8312 0x5fc0bd8a7719ea 0x11239dc01d01fa 0x364a022c6290c5a) (w 0xb4c5cf81cf010e 0x3f40fa830104fe 0x5fc049873a909f 0x1cee022801d01fa))) (q (q (w 0xe7c57b89790a51 0x214621684310866 0x1a4c73587891651 0x90c1c5834f0492) (w 0x1cec26580450452 0x20741a4891a8997 0x20d4429c2491b4a 0x90c24e892d0e72)) (q (w 0x9dc69c48559826 0x14940dc82cf04fe 0x23e44788dbf0a06 0x1ddc390890311fe) (w 0x1b2a42dcc13093a 0x21543e3880d049e 0x132c39d804510b6 0x214e12188528e77)))) (q (q (q (w 0x1e24306853f1b09 0x1141218c131236 0x1274265892d0eaa 0xbec17a82d71826) (w 0x11439d8ddf0e76 0x2ff2022c62d0c52 0xb4c0f287d104aa 0x11417e83d101e2)) (q (w 0x71c3e844cb803a 0x3c416984cb0486 0x7402282fd07a2 0x36040f28cce808b) (w 0x132c0d98cca8997 0x38a4429473b8716 0x12746a686931236 0x1a4e12182490452))) (q (q (w 0x15e453d80c519e1 0x22042ec85030a7e 0x222c44388851106 0x1f8a062c49d02ee) (w 0x1d8a429c881135a 0x15e43b8843307d6 0x14fc6788a870b62 0x240c28188f887d7)) (q (w 0xfae29f83eb0a4a 0x8fc52d86311066 0x34646af83270372 0xcdc14e835b0572) (w 0x1d943908e390716 0x31449687770e72 0x93c609849d0d26 0x215600e80450e76)))))) (q (q (q (q (q (w 0x18c437884ad07b9 0x7ec10085430d32 0x2b042d685670872 0x31b41478e070e72) (w 0x5dc6d3857916fa 0x376c3d085031922 0x23f4477888911ee 0x240441d88e7120a)) (q (w 0x924127824310aa 0x11439d8c13093a 0x32c5a885268403 0x360414581b90596) (w 0xfac52d43dd853a 0x1d1c39088531a0e 0x2da43bb87390eca 0x3145a18b4b125a))) (q (q (w 0x93c609849d0d26 0x73c0dc83d104ce 0x3c41698631047e 0x11400e873b0402) (w 0x376c14e8734818b 0x90c10083d1018a 0x11400e873b0492 0x389451d82ec818b)) (q (w 0x11424e801d0d26 0xbec17a82d71826 0x377c0344201818a 0x1a606280450402) (w 0x28ea062c3011475 0x11434982019c72 0x312443d43eb803a 0x392c08c8bdb0982)))) (q (q (q (w 0xe7c5ac887f0faa 0x1ce438189110a4e 0x15e429f823f19e2 0xb3c0fa81cb0372) (w 0x12741f5827b0c4e 0x5dc445888300d2 0x7d600e80450402 0x87c55b84f106dd)) (q (w 0x327c219838b09fe 0xfac0d98d0c87d7 0x1ce429f838b043e 0x203a1f5c49d125a) (w 0xb443e480fd0312 0x93c13d86ef0f46 0x62440344398d26 0x33e416887c101fa))) (q (q (w 0x1a4c127827b0dde 0x105421c8349093a 0x7d4496873907d6 0x1a4022849d003a) (w 0x24e41a18c5a83eb 0x624402434983fe 0x1e6416887bf01fa 0x3694127827b0dde)) (q (w 0x20ac2dd8349082a 0x297c560876502ee 0x5dc6d3869b125a 0x7d4478888111d2) (w 0x1a4022849d003a 0xd263018c0083eb 0x321c26b862711a9 0x10e60ff8c5a87d7))))) (q (q (q (q (w 0xd6c6d2852793f2 0xfac3f1838b066e 0x22041a485ad0e86 0x1efa1a4c5790bee) (w 0x93c3778799031e 0xd1421c84151b4a 0x149e19b852687d7 0xfac3f1838b120e)) (q (w 0xd243b7876d14be 0x17dc47488810cb6 0x740fa85f711e2 0x7d60348045093a) (w 0xb443e180fd09b1 0x93c13d86ef0f3a 0xd2647585f70d26 0xd244fc8bff0871))) (q (q (w 0x22140bb869b11e6 0x7d424e88eb0bee 0x7d60348045003a 0x136c44081bf11d1) (w 0xab434989f9018a 0xb5c022849d003a 0xc8a0dfc1f505ea 0x189c46a81270172)) (q (w 0x184c454882b0c72 0x6dc01f87190cee 0x298c48e8d270ad6 0x153439c873d0e06) (w 0x8cc00b86a10ef2 0x16ec35a868512c2 0x7fc47088a91056 0x5e1a1857912ea)))) (q (q (q (w 0x5c39787431271 0x5e41585bb0686 0x298c19084b70ad5 0x23543a187390d0a) (w 0x18fc30186270b5a 0x17dc32d801715b6 0x1c6a00bc1ff0af2 0x1de40db81c50d46)) (q (w 0x1ad45318a5f1a4e 0x5c3b787650eda 0x36942bc89f903fe 0x17dc478888111d2) (w 0x127415681bf0cb6 0xb5c03485bb008a 0x354a00bc1f505ea 0x25ac63d826708aa))) (q (q (w 0x1ac5b88808807f 0x90c4fc896100ce 0x1a6c35a82550f3a 0x221448d85f702ee) (w 0xbec00b88f311d6 0x127400e81f505ea 0x2b0c3f54017808a 0xe2c26e85268173)) (q (w 0x49e44481770d36 0x1b9c6f4851f19c5 0x376c12185ad13f2 0x2e409382f505f6) (w 0x24b452f8ac10eca 0x15e444481771b4e 0x49e48288fd11ee 0x1bbc3d0818f0f8d))))))) (q (q (q (q (q (q (w 0x87c635836f049e 0x5dc71c838b101a 0x1dbc34287eb068a 0x23f447b85790172) (w 0x6fe00e89051112 0x16b44fc851d1bd1 0x23720e2c5791bbe 0x6fc3138abf007e)) (q (w 0x1dbc3b286850e06 0x15e444487eb0172 0xfe48288fd11ee 0x1cbc3a1845b1bd1) (w 0x137419b89f90872 0x23f42bc88890716 0x2dc440640b9920a 0x7120dfc06700d6))) (q (q (w 0x1ab44938ac90e72 0x377c4fc81bf12c2 0xbec6ed82550f42 0x49c01f80b905ea) (w 0x23f4477888911ee 0x14340348017120a 0x5e022801d093a 0xf4401fc1830f61)) (q (w 0x1fdc10f836f053a 0x743ea8e390716 0xf9c55b4069808a 0x105c2bb8575035e) (w 0x18ac0bb892d0eca 0x2cc42c8842c8173 0x8ec05c858d1b96 0xc9c5c68d5f047e)))) (q (q (q (w 0x87c0f2836f053a 0x741c5833716ce 0x114609850f002e 0x1a600b862500d2) (w 0xf4405cc1830f91 0x38e41c5880f07ba 0x17dc3f687770e42 0x5dc47f88f10b2a)) (q (w 0x23fc6df86251116 0x5c022801d00d2 0x24b412180c480d3 0x35342ec8a010eaa) (w 0x49e60982d7110e 0xbb20e2c4d30405 0xb5c00e812702ee 0x304c03482fb05ea))) (q (q (w 0x16545994127808a 0xbd4093890f1b9a 0xfba093c06905f6 0x222c481859502ee) (w 0x304c09388ff11e2 0x1a603482d7008a 0x1a2093c5f709b5 0xf62034c0170c4a)) (q (w 0x20f426541f58366 0x1a41c58b6706b6 0x3140934233808a 0xb5c4408d4d0486) (w 0x49c0bb83c8824f 0xb5c00e80451826 0x49e11982fb05ea 0x49c48785951b41))))) (q (q (q (q (w 0x49e11982f505f6 0x2e5c119c35b0995 0x136211dc0450716 0x9543ce82431c6e) (w 0xbf417d891b0f86 0x74093823b05ea 0x1e72034c04500d2 0x3552093c7c30312)) (q (w 0x8ee55b84f1181a 0xd263e481890f45 0x1a600b862500d1 0x5c1e4c62b1c35) (w 0x24b43b2869b0d0a 0x16546098b690e0a 0x22240bb88fd11de 0xe2a1ecc069008a))) (q (q (w 0x108a119c4dd0466 0x95412187a11c6e 0xbf417d8ddb0f8e 0x741ec823305ea) (w 0x5c3128069008a 0x1e0c63687fc802f 0xe5420a4045900e 0xe5617d868080d3)) (q (w 0x1e0c3fe84371545 0x18da1eccd21100e 0x201c3e5880109ae 0x122c29b43dd8fee) (w 0x2ff40e681f10886 0x32b21f3c38b043e 0x96c69a881d0f12 0xcdc71c8dc907ce)))) (q (q (q (w 0xe2c1a78d31043e 0x7400b862d0a22 0xfbe12d83e687d7 0xf9a20bc38b14e2) (w 0x110e1c5834f15be 0x110c1f583ef107d 0x18b41a78511082e 0xe2c10f801d002e)) (q (w 0x201c655880a87d7 0xfc3ea43ef8fee 0x10e44ee8236882f 0x60c3f444398d6a) (w 0x1a6c2fa84438f8a 0x31641f784170872 0xfbe4fc851114c2 0x31646e58be11799))) (q (q (w 0x1f2c38f880088b7 0x22da25bc80f1016 0x1d446187db12da 0x1a143b28705046e) (w 0x1a6c4968b690d6a 0x12dc20b84430bea 0xfbc315845b0bce 0xa746d583d1064e)) (q (w 0x2d9c1b781b903aa 0xfac22989f90402 0x38e41c58337043e 0x27fa1e8c017003a) (w 0x37d40a28c5318a2 0x3f453b817b02fe 0x202c2fa804487d7 0x2aa4022c809101e)))))) (q (q (q (q (q (w 0x1a406b82fd07df 0x144462c83eb07a2 0x105e00e80170c5a 0x105c22dc25516c5) (w 0x74698806901ae 0xf4417d82f505ae 0x37d409f8630882f 0x306c07e817b1c3a)) (q (w 0x144462c83ee89b3 0x2a241a2876687df 0x202c3e585790bea 0x202440787f7100e) (w 0x147603a84b289bb 0x257c6a68345022e 0x147e12a88c7103a 0x147a293c44b156d))) (q (q (w 0x31644fc82fb05ea 0x95441f45378a22 0x13641f784dd0a6e 0xbf417a801714c2) (w 0x741e880c505f6 0x179c22d43ef882e 0x3f40bf8e1d0106 0xbec17a82d71836)) (q (w 0x105c4fc83d1018a 0x2ada26ec01d002e 0x15ae1d8853795d6 0x1fdc3e58345096d) (w 0x18ac55484b7901e 0x16462b585e68b1b 0x34d46a689f1159d 0xbec17a8255118e)))) (q (q (q (w 0x16b405c87ec8b5b 0x13742c884b70b1a 0x27e406283ef0c56 0x741e882fd082e) (w 0xf7440440b9802e 0x1ccc5758d70818b 0x14743db43d18762 0xfc08b81830f82)) (q (w 0x38042bc87e6807f 0x1f543f284390e5e 0xc5a01fc0c5007e 0x317c40788c3022e) (w 0xf4401f888b0fda 0xb4431381b901b6 0x9ec37782b915de 0x80419b821f06de))) (q (q (w 0x18945308e390716 0xcb45d8403f93f2 0x354a100c04b000e 0x1b24141848d0a5e) (w 0x12c1008a0b08ce 0x80607e817b02fe 0x2ea429c82c90b99 0x2aa406243178762)) (q (w 0x147c062432d9cb6 0x39c44fc82fb05ea 0x157c18b8627065a 0xbf417d8201092a) (w 0x189431489f9007e 0x5c00e80b9007f 0x31b205cc0171572 0x20843b187370bea))))) (q (q (q (q (w 0x11bc5e987170022 0x4ec09b8349050a 0x88410e822b02c2 0xbd46038263008a) (w 0x1a41f58dc905f6 0x116c1a9862d0716 0xbd417d80691b92 0x31641c583eb05ae)) (q (w 0x18a469883530a22 0x2e400b801d0c5a 0x5ec0968a0a808b 0x1a660d80fd174e) (w 0x1f12062cb451015 0x198c2fa8c210312 0xa1411d413b938e 0x275c1af82218442))) (q (q (w 0x6e411b422b9b76 0x114c17a82fd0456 0x27e41ca80691b92 0xb5c6e480c50276) (w 0x15ac69085e705fa 0x11403489f908a6 0x31600e80170172 0xbf40628349101d)) (q (w 0x5c05c806908a6 0x269a062c045003a 0x2d8a09dcd870636 0x2c82115c2d705ea) (w 0x9541ca838b06b6 0x17d42cc89308477 0xbd469a891b0f12 0x31412a823b05ae)))) (q (q (q (w 0x741ca80691b92 0x1144fc80b9002e 0x18642e982d480d3 0x282c5d881d5076e) (w 0x2e9c0bd812d02fe 0x2022062c0fd1c72 0x10445fe423b87b2 0xdb41cb8bc6850b)) (q (w 0x18945d483170abe 0x21ec4fd887e862f 0x2072196c8830f1a 0xcdc1af8ba11cce) (w 0xf44110826287a3 0xbf417a8a61065a 0xc5c11d86271a42 0x74062828505f6))) (q (q (w 0xd244fc80170c4a 0xbec18b823b05fa 0x189400e80c5050a 0x8ec09389f9002e) (w 0xa1417e82fb062e 0x5c062862513f2 0x2dd41674127803a 0x3fc07b835b176a)) (q (w 0x2ea418b85cd0716 0xf42110c25504b6 0x35344af80750c4e 0x98e12a838b06b6) (w 0x15e403a83d70e51 0x20fc40e895f159e 0xbd43138d4d1236 0x95409d822104c6))))))))) (q (q (q (q (q (q (q (q (w 0x1894062812704b6 0x7402289f900d2 0x5a022c0b9002e 0x1f1a022c0451572) (w 0x1e841f382fd0312 0x39a412d8e6a80d3 0x31641f5880d00d2 0x13fa034c62d0a22)) (q (w 0x306c70e40b98a4e 0xbf43e38423024f 0x5c03484530f42 0x38e2110c045003a) (w 0x12643e342638712 0x98c40687eb0306 0x145c022801d1cd2 0x1a41ca82211cd2))) (q (q (w 0x1a60228017003a 0x10cc1e989bf1181 0x6fc4a587291372 0x31410041bf8af2) (w 0xfc03440c59c72 0x96c28b801d002e 0x22240df87a11cd2 0x1a4312862911ee)) (q (w 0x241400b801d10b2 0x5c55c804511fa 0xbd406b8b62802f 0x2dd201fce3905ae) (w 0x8ac1c58b8d069e 0x12144e4803f03d2 0x74316825d04ae 0xbd45ac403f802e)))) (q (q (q (w 0xd140e28c0e808b 0x1fdc3e5880b101e 0x221c52088f480d3 0x98455440d78fd2) (w 0x38dc0f480690932 0x6fe01f801d002e 0x13fc2ae8c2709e9 0x18ac22289f3091e)) (q (w 0x27242d185a51172 0x7400b825d037e 0x333a0dfc03f13f2 0x2d8a0e2c38b06b6) (w 0xbd416b8e3703d2 0x95c00e803f038a 0x168c00b825d037e 0x95c0e282f51b0a))) (q (q (w 0xfc4fc825d037e 0xc6c6ed403f802e 0x6fe12e82571cd6 0x22240bb83c90e25) (w 0x95c5638232838b 0x1d943858685038a 0x5dc648877b0d36 0x9740df88891c6e)) (q (w 0x23bc42c89010b46 0x5c00e8c13007e 0x36345128d20807f 0xec44e641bf80ce) (w 0xec42228c76838b 0x2732110c5111bca 0x2561d88445012a 0xcc2115c4d714a5))))) (q (q (q (q (w 0x49a119c62d0a22 0xfea131c23304c2 0xde446389a70932 0x2aa2142c25d04ae) (w 0x7a414280690932 0x25455487fc80d3 0x98403485a50442 0x7401f82630932)) (q (w 0x21a43064069802e 0x1ad411b87550372 0x17840df82d7125a 0x9841c585f50b3e) (w 0x14443c48d35103a 0x74316837906a6 0x5c12b81e904ba 0x8862728c0e812b))) (q (q (w 0xe2c16883370cf1 0xa1416b8b44850b 0x1dec4f1817301b6 0x6fa142c1250bea) (w 0x88456741bf84c2 0x353409d81e9050a 0x28ca110c257008a 0x257c1d88445091e)) (q (w 0xebc0df82210b4a 0x11469a883f13ae 0x9740348257012a 0x7400b803f04c6) (w 0x1384418839c80d3 0x32c204ac62b09be 0xa1600b822184c2 0xa1412b80451bb5)))) (q (q (q (w 0x7a420a8069101a 0x7401f825d04c6 0x342c2c5403f802e 0x20042fb834503fe) (w 0x20143e5880f100e 0x383a034c9c90fee 0x5ec0bf8e030c4e 0x2aa4034426381fa)) (q (w 0x189c4fc849904c2 0x18a4312825d04c6 0x1a600e803f002e 0x98c03482211019) (w 0x97401f8629003a 0x3f415a4069802e 0xb52110c1770d36 0x34840dc842f0916))) (q (q (w 0x258467180671b1a 0x5c4ac826704c2 0x1a6c34286b503fe 0x98e00e822102ee) (w 0x4ec1318627159d 0x20746c285f70442 0x95c0228d4d1bb6 0x27e44e4825d00d2)) (q (w 0x7401f86250c52 0x271c4b04069802e 0x275c67b42638d22 0x4ac02582571416) (w 0x5ec0bf82f50402 0xa1612e80fd1c72 0x1f2c3d3818f0f05 0xc5e13082b59552)))))) (q (q (q (q (q (w 0x18ec1be432d8932 0x1ae43728729036e 0xc84058829304ea 0x2c609281ff12b2) (w 0x1bdc11c8129083d 0xf5c05886cf138e 0x5cc06d8aab12be 0x7fc0df812504c6)) (q (w 0x275c40e8acf0b3e 0x1146a6813b107e 0xa140f4832d04ae 0x18a412e862713f2) (w 0x16ec31280690a36 0x5c00e82ad007e 0xfe17d81f4803b 0x5e00b82510039))) (q (q (w 0x16fc306401d8c46 0x295c29f8959097e 0x376c69a89a7159e 0x353448d881d1b0a) (w 0x13bc27540699826 0x2aa44b188068163 0x1a412a80b11a42 0x1c7426984e309e6)) (q (w 0x1c2c35a8685123a 0xe243bd869b0eee 0x28ec16b82fd05f6 0x38ec3938e370996) (w 0x304c4fc809b002e 0x60c4634069803a 0x1a2058c803134e 0x2e32034c0170c3e)))) (q (q (q (w 0x1874034412997ba 0x6e440b4069802e 0x4ee6c0881d1a6a 0x14fc09d82d714fd) (w 0x35340bb87770e42 0x47c68f413b8bee 0x376c30e813a836f 0x1c9c12182491b0a)) (q (w 0x1a430f849d003a 0x1c9c599413b802e 0x1a409d861d007e 0x274a034c01d002e) (w 0x257c4e68b850916 0x2b3c4ac83d704ce 0x140c2b683d30c42 0x7fc6c289c91a6a))) (q (q (w 0x269c30e861f103a 0x2da411086851592 0x376c0bb85f70d36 0x95c6c2881d1a9a) (w 0x187c4e4825d0e4e 0x7400b89f90136 0x91c242401d80d2 0x76034801d0452)) (q (w 0x1c9c0938c051be9 0xe5400b89f90136 0xd8c38e4069803a 0x95415a412789e6) (w 0x1a409384990162 0x27e404d8727072a 0x187400b801d0c46 0xfc5184069802e))))) (q (q (q (q (w 0x1a430e86230a22 0x7600b801d0c3e 0x7600e825100d1 0x38e201fc27f064d) (w 0x8142ab40698602 0x2c66bf817c8137 0xcd209dc283064d 0x3dc4e941bf86b2)) (q (w 0x2ef4505420584fe 0xb540658c188443 0x98e2e882d48473 0x1f2a13acafb1849) (w 0x1d4a149c141026e 0x3572196c13d025e 0x18745ae4331827e 0x5043b043498baa))) (q (q (w 0x10f40324359827a 0x9d613f827480cb 0xe721bccc51197d 0x10044e8437d9782) (w 0xebe5e48429072e 0xf261cd843d06f9 0xf46029804b0ce5 0xc9a198c1430661)) (q (w 0xb5c16643278692 0x3064010868a859b 0x14313862f0c56 0x343c29d43dd800e) (w 0x29ac1da84310876 0x1451f8b1d011e 0x5221dac49703aa 0x189c60d41499356)))) (q (q (q (w 0xf9e1da862f0292 0x181c1f5c2ff0079 0xed431783e7139e 0xed60038005092e) (w 0x5221eec1cf07b9 0x1c70a414997f2 0x273c07c83b507cf 0x3e46a086270292)) (q (w 0x125c3178149139e 0x146888ab48293 0x5241dacb1d147e 0x3e40bd4149892e) (w 0x2e1c53a43ef8292 0x14445ce83ef139e 0xfbc4e786270c56 0x23c68143ef892e))) (q (q (w 0x5240028a3f163a 0x13ec45b414987de 0x5221f7cd4f1002 0x20a460c4149892e) (w 0xfee07c80070c4e 0xfea208c47908d9 0xc821fdc0f90ee6 0x18842c744179302)) (q (w 0x108e5c284451596 0x188446983450a11 0x21f431586530fba 0x234c16b8a688873) (w 0x13fc09384cb0866 0x7fc21c84e5008a 0x108c464887d119a 0x232c425814911a2))))))) (q (q (q (q (q (q (w 0xfec4e7803d0c56 0x189c2888b9d0c4e 0xfee1fd89cf0c56 0x8c01086271831) (w 0xf761ee800707f6 0xf72052c5790149 0x337421543dd8c5e 0x1c55b843b07be)) (q (w 0xf7407f83b30c4e 0x73c048868a8767 0x22e21d9c0050766 0x230a1efc80509f6) (w 0x22ec45e8ad3014a 0x29545a0823b09f6 0x35bc51e83df0292 0x18841d98ab709c2))) (q (q (w 0x189c1ee80ff000e 0x201c4bd880e814b 0x196432e86531012 0x2a542328d068293) (w 0x22f21d9c6590ca6 0x26a1fdc80909f6 0x29204dc24103da 0x5144b440a58c5e)) (q (w 0x1c0e7808d1832 0x3fc1f3442381fe 0x6021f3c3dd0846 0x2941f381451906) (w 0x29631383dd01fe 0xf9e3d384fb0f6d 0xf7455b84e11455 0x144429d40a5814a)))) (q (q (q (w 0x7545e983b708c6 0x29631583dd014a 0x295c23041d5876a 0x235c43f87df11be) (w 0xed60a484f911b2 0xf7646a84f91009 0x75407f826315c1 0x237c27c880e8847)) (q (w 0x108c0118ce68857 0x11bc0ea80ff15c2 0xfbc666800715c2 0x108e0ea80ff014a) (w 0x5fc01182631761 0x237a131c1d501fe 0x10e646c88d712fa 0x10f646a84f71171))) (q (q (w 0x5fa131c2630845 0x108e21181d501fe 0x108c22dc0071c61 0x2960ea80a504c6) (w 0x75646c84f71179 0x344a131c4f70f2d 0x3312211cad309ee 0x13ec46144618126)) (q (w 0xf440be449d901e 0x29468884b78112 0x53a25fcb1d147e 0x2a940448093142e) (w 0x12fc314817f02f6 0x12fe0528a3f163a 0x132e38884f9104d 0x137646c84f91011))))) (q (q (q (q (w 0x13ae42684f90fe5 0x123c24587590851 0x1eec27c87a68a13 0x122c4b78ab68a2f) (w 0xfbc05280f70996 0x3f41f78ae901fa 0x26da28ec627097e 0x13fc27883b505ae)) (q (w 0x117c57143b589d6 0x25ca275c43b0eb2 0x4ec2ea8497091e 0x323228fc28308ce) (w 0x17441ce89d307c6 0x13e40a4445f88be 0xed40a382ef0872 0x10b404589d304f6))) (q (q (w 0x12641f18a4f0a2e 0x132c22f8ae3092e 0x1874312850d0a3e 0x2941ee84eb0c52) (w 0x189c25f851d092a 0x147c59d8a0a8293 0x52430e86250a1a 0x189c25f851d014a)) (q (w 0x32fc23382208293 0xfbc052851d097e 0x182a0a4c6270292 0x1964329876b123a) (w 0x13e440342218a7e 0x8845a443b591ae 0x117e27d88be8873 0x132e40384fb1175)))) (q (q (q (w 0x24aa22fc45f1015 0x29542ec8cdf1516 0x176421c4517892e 0x14766cd83ee8873) (w 0x14be46d84f91015 0x1d746188a5f16fd 0x194c532892b07a6 0x233c29f85790cba)) (q (w 0x232c46988d105e2 0x5244e788c9119a 0x366a2abc6210c56 0x157e2ab84950cfa) (w 0x21ec36e83450fb5 0x115420983d309a2 0x140c28b893314ca 0x884269863f0bb2))) (q (q (w 0x29542ec84390af2 0xfec265845f093a 0x194c2ab855f07be 0x18ac3178149014a) (w 0xaec68b82218c42 0x8861108d250442 0x88415dc51d147d 0xad46ba8dce8827)) (q (w 0x102c2168b31009a 0x13f455b8c3709e2 0x10e41da862d0932 0x104c26989c30856) (w 0x125429784dd07ba 0x8840a48a3f07de 0x104c24b8a4e8827 0x2a44110c221147e)))))) (q (q (q (q (q (w 0x145e198817a8827 0x109c110451d81fa 0x109e0528413132a 0x232c466865d0b9d) (w 0x21f446581ff11a2 0x21c317884b0c56 0x2942098995084e 0x147431082210292)) (q (w 0x29d2209c221014a 0x26540a1841107ca 0x8840a480a51522 0x104620984970826) (w 0x104e11080a5096d 0x2940bf8093142d 0x104c67e80a5132a 0x2a3c11044138442))) (q (q (w 0x31c6f989d2884f 0x3f40528a0b084e 0x3f459d82210826 0x2a3a209c2210826) (w 0x3f465f83790192 0x8842088413163a 0x319c064c0a50292 0x3022110ca3f0293)) (q (w 0x13fc618867d1c22 0x104651f84451746 0xdf2110c0c90442 0x125c209c48f092a) (w 0x2e444e84427888a 0x125c25bc495156e 0x20e22abc4450a3b 0xebc1d489d10816)))) (q (q (q (w 0x8842ab80c88753 0x163c1e68c3c8443 0x52453a8c3107d2 0x5260648445170e) (w 0x188c01e8b2703a5 0x32422289c50c3e 0x2f2a2abc149118a 0xebc1e283bd072e)) (q (w 0x11f45d384f4877b 0x2e2c6188dfd09fe 0x32422280a5077a 0xef62ab81490442) (w 0x16144ca8d1104e9 0x29d46188d1d07c6 0x8840648445014a 0x12fc31883bd0292))) (q (q (w 0x29d20a4c5570292 0x11141de81491716 0x29428b41498192 0x8840a4827581fa) (w 0x81428f8630877b 0x10b44e98089034a 0x1624200850d1606 0x29424b8ab713a2)) (q (w 0x12542138445077a 0x3240a4822101fa 0x52462e8b1c8293 0x2d341e68838840b) (w 0x2c1458e84ff09c2 0x2c7406482050c56 0x395c4ca42058292 0x273c05284791522))))) (q (q (q (q (w 0x2c4c110cb1d09be 0x5260a480c9040a 0x81643d84f710fd 0xef646f84f71185) (w 0x1f6c43d84d7190d 0x191c67743c5916e 0x147406443e39386 0x2adc0a444278292)) (q (w 0x32606484270892 0xeac0a4c4c70851 0x138426f8427873a 0x3244e78a3f09fe) (w 0x138421380c8897f 0x21f2213c4ff09be 0x15e409e884b16f2 0x234c0258a0b0126))) (q (q (w 0x265c075817f1bda 0x29446581d3138a 0x109c25f84ff118a 0x145e0448c3a898f) (w 0x2e9c17e89d51b8d 0xf428b89951c7e 0x294263862d0c3e 0x109c25f80c909fe)) (q (w 0x2a3c09e83ea898f 0x10b404489951c7e 0x13fc26384a5186e 0xfae06484bf014a) (w 0x5fc01e804b1b21 0x294549899701d6 0x32bc2b88530898f 0x12ac0e985510756)))) (q (q (q (w 0x32425f8bb3098e 0xeae21383eb119a 0xeac5db840b14e9 0x3241f588cd09fe) (w 0x144459c8c548757 0x2c7406486270c56 0xe7425280a50756 0x2c7427f84e109be)) (q (w 0x25427f43eb8756 0xeac58e83eb0c42 0x2f345ef43ab8192 0x24fa1f5c511034e) (w 0x30dc62083eb181e 0x13c24b8495156e 0x2944df83b1085e 0x21ea027c3ab0192))) (q (q (w 0x13ec69787db1c7a 0x348426583fb07b2 0x144449f43d9893a 0x1fda1f5c463090e) (w 0xeaa213c87b09f6 0x13dc42644ab946e 0x98c3c944bf9092 0xf163b883c484c7)) (q (w 0x13642ba821d041d 0x1b2453b81d1167e 0x270c205848d1416 0x2adc262804b186e) (w 0x2940bd817f092a 0x13c25583ef01fa 0x131e27f80c90756 0x270c5058a770189)))))))) (q (q (q (q (q (q (w 0x5fc24b84950096 0x3f405284c702f6 0xeac02784ab07de 0x1f7a062c4ff0192) (w 0xeaa255c7db09ee 0x1b22263c0c5181e 0x12345058c270a5a 0x2adc262804b0c62)) (q (w 0x2ecc0bd817f0466 0x3f41f18095014a 0x3241d580c5098e 0x38e427882008467) (w 0x18943148ad9156e 0xeac26383e30466 0x252119c0c50192 0x8cc1f784c709c6))) (q (q (w 0x13e064804f018a 0x11142248ab7139d 0x13ec36e40c5809e 0x8ce1f7823b07b2) (w 0x348c38786191985 0x2c2424584d10466 0x123c1f58c551282 0x18ac2888b2d092e)) (q (w 0x13c06486610c5e 0x2941f789cf018a 0xfbc31383ef0c42 0x2ba4119c04f09fa) (w 0x4e415a423b809e 0x28fc0278233088e 0x265409a82b48273 0x11e421084d10272)))) (q (q (q (w 0x29463083c718aa 0x28fc21d84470192 0x8cc0278759018a 0x8ec51f862b0a22) (w 0x31427e804e818b 0x31411d8230818b 0x2c3a09ac275018b 0x387402581d10d92)) (q (w 0x123c584817b02fe 0x31407e804f014a 0x2ba409a81398192 0x50c2684135809e) (w 0x2a444a0846d132a 0x31402780a50442 0x3762110c135163a 0xe741e583c10c56))) (q (q (w 0x2c7411084e109be 0x88609a804f0192 0x2c416786190a65 0x24fc72c84250516) (w 0x2941ce84a30942 0x11040648445026a 0x144431782210876 0x3140278a910c56)) (q (w 0x8c60b786808163 0x10ec22089e90161 0x8aa058c04f0442 0x187c46982f1125e) (w 0xb5c16485330a22 0xf41ca845306da 0x1440a08a4510fa 0x2f5c0bf817d0fba))))) (q (q (q (q (w 0x111c32c86530112 0xe7424088cf118a 0x345c468843b0882 0x31402784450192) (w 0x8ce09a80b10442 0x1ab446989e10455 0x14c428882370c3e 0x21f403384251096)) (q (w 0x5fc3ee81b903a2 0x2a3c09586c9027a 0x38fc4ca8cfd0c32 0x198468b88d10466) (w 0x233c46280a50cba 0x111409a80b10192 0x13f4062804f0442 0x4d631380b1809e))) (q (q (w 0x4e609a81391639 0x172110c0fd09d5 0x391c1bd836b008a 0x1f745d38aa517ae) (w 0x120455c884b16f2 0x1d642bc8d17078e 0x2334465887d11a6 0x10ec110803d118a)) (q (w 0x18a430e8139088a 0x2c402780a50c4a 0x13f406480c5026a 0x13ec431404f809e) (w 0x273a02ec04f0fea 0x20442d540a5981e 0x1d2c3628a5f057a 0x194c1748a9f0e9e)))) (q (q (q (w 0x2c632c865d0cc2 0x2cc289854b0df9 0x17cc2e18b490b56 0x1b143a289e114be) (w 0x1d7c3aa87570eba 0x176417480b10c1e 0x2adc52a83e707e6 0x197432984970932)) (q (w 0x17413889cf0cb2 0x2941fd85790866 0x18bc213851109fe 0x127431584cb08be) (w 0xba453440b18c42 0x125c24c8a5507ce 0x2941fd80b107be 0x127426584ff0866))) (q (q (w 0x1744e786210c56 0x13fc574801480bb 0x176317805d009e 0x250a052c04f10c9) (w 0x219a058ccd718ae 0x2ce02787f509f2 0x2ada062c3e1156d 0x3144df89d10b12)) (q (w 0x3144df40c9892a 0x21fc27c87f6826b 0x17602e82ba8273 0x172058c5110161) (w 0x13f402ec2bb0c4e 0x10444664221946e 0x18f40dc857919a6 0x1d5c36289e10582)))))) (q (q (q (q (w 0xba4465860f0ebe 0xf0c37086bf167a 0x19643308653078e 0x234c05284d3009e) (w 0xe744e789bd09c6 0x88402e84df09c2 0x88402e84e305e2 0x29453a88d0814b)) (q (w 0x296110805d09c2 0xf1c30782e90dc1 0x292110c6590ca6 0x6440a340a58c4e) (w 0x26fc1ff8bc68467 0x111413ac3a90477 0x2941f78a3f00ba 0x316421c83dc8577))) (q (q (w 0xed428882bb09ba 0x10ac2978a4f09a6 0x28fc1f784951386 0x27421bdc0a500ba) (w 0x328c1ff840b137e 0xfbc02e8a3f088a 0x342c4004395814a 0x1a1415f832301be)) (q (w 0x1b843af82e90d8a 0x196433084991256 0x2940598a3f00ba 0x2cc409c81f704e2) (w 0xffc20584f10c5a 0x270c21585d90166 0x29426e83dd00ba 0xe5452781351946)))) (w 0x28fc1f7849506f6 0x17427e80a50a5e 0x273 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14499438098204019736582),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(10,14362820790),(11,9298276011972355948638),(12,3991994022093162792976896163989088157567615047),(14,1116998822741934174),(15,7674741834561635860620),(21,132505513918609),(23,12214722614),(25,6789163014883785252999),(30,14362869946),(31,968376736571383955),(34,106115154485405),(39,1499231),(46,14765244511),(48,6936754980772325261457),(49,66498447197157976588845200),(50,72845492303143909704466573),(52,118209782210623),(56,122406174417886809864421391),(57,623997044361407791257462661287),(63,932325396946477086),(74,1135039612752470235),(77,6899915548466227757198),(82,14698135647),(87,136355683942519),(88,73148646203361286791225526),(89,119857371406390),(92,14765711505),(94,87421241958547),(98,129207046365387),(100,9150670557277180264655),(103,8671010164368872169677),(105,7121258451406152687760),(106,1139528366422466728),(107,6369275849254661976053983750774815),(108,12550848575),(110,76473745650164369345388712),(119,12214329375),(128,9187564022333110149301),(132,12416393279),(147,9335169527058481447069),(148,1035929081647349934),(154,1058472920455184591),(156,136355683483743),(157,1094492919300546707),(163,12885680192),(164,995415928132460742),(165,981886983952629915),(166,116562259992776),(171,7600842272124739649670),(176,56826155056903920744022156),(182,95792390601553408898453790999291722044790856873164831),(183,1040455771153162409),(184,11621944196484043194382),(187,516155),(188,117657408086041),(203,80273610948643),(206,2028404386284037923462673126735878),(207,29922832695026112912244742),(208,91819019944070),(209,94018043199622),(210,98416089710726),(211,124804368777350),(212,14905419600110310195234),(213,92918531571846),(214,95117554827398),(215,99515601338502),(219,104576031414278396255363101),(223,6899884019420209848474),(226,1085494518219399370),(228,1044962122311000233),(229,10603716638),(233,74962034874235885373218968),(234,1080983771161690207),(235,8523413684433464967302),(236,15680227917992938782762),(237,7084391984856363483200),(238,113812742332555),(244,132504104452159),(250,8929061902373466005673),(256,41875712506515238102450342695869341852),(257,309521584070634995852744572988),(258,981897980947456058),(259,6862977020473640075402),(261,1058448728514674830),(263,837765199746654367),(264,128654538793098),(265,1053944578930204810),(272,113647181423456574266662967),(273,1080994214375129232),(274,66498447057536491931697290),(275,9298280515572386455735),(277,114852565094406981922807837),(279,139102583734417),(280,8929264587446643253417),(281,105559491846169),(284,8929174493463661822102),(285,70730683838633239379574991),(300,911162559004915606782504435769),(303,2596448044913134028023708074360879),(305,981897978128883728),(313,995408779561132086),(314,5111781311226121198874339982311631),(318,7121285481799808606351),(322,41875712506518261007425798414953537695),(323,1089973376620331187),(324,56826413423925238221193362),(325,1089973376486105234),(326,869289846375661716),(329,842258351797813276),(341,117570471175457090184601610),(344,37783322480813119646326826),(345,117660227707025),(346,86871888822416),(347,33798608172834583449822855482210674324014432059426),(348,103916131229862),(349,9298276038364057813087),(358,824256598410469415),(370,109411771653779054783848495),(371,316948317316762585062955171887),(374,2810231495336859307078945888352322437985583160),(376,1135040161366614133),(377,2028399433919380983149711151349784),(384,118209916428351),(386,105565666492480),(395,1085473623672848536),(397,106115490046133),(398,1414163272303001642),(399,1414163272303001626),(400,1414163272302936090),(401,1414162721943142426),(403,614091710067986915769934299283),(405,6936818046562083356826),(406,6899798441129537486876),(408,8080642278820653785222),(409,842269348727054478),(413,117660697600112),(416,1085497268072161446),(419,123617277192009961460531234),(420,9150679559528296947890),(428,9150427321111833264248),(435,549957784193497929607120731413282958934050),(436,864795044787683484),(437,963876435814318237),(438,1117024664621293736),(440,6936818040514165268627),(443,10603733055),(444,599232500292500697545736077446),(446,76473708761179823500034248),(460,1080981022584717456),(466,117658213687313),(467,1468229558448218118),(470,14027448473),(471,614091105900292572028834799814),(473,343045836833112709596349342164124491513906),(474,1053962170176192607),(476,8523413693231168536710),(477,15385147569556775780426),(478,1135026966690234463),(482,63143198157510212807455862315960737870),(483,1671321),(484,76473708761179823164465352),(488,8486466158036507517062),(490,2535600816706752625042968336105510),(493,16711917725),(494,1035947771666677855),(498,986403780873633931),(501,614090803668842172521394102472),(503,119860593147999),(504,128657693171867),(507,1040432681274720431),(521,9335169526511208947920),(522,95663820357678),(523,1445688469694529562),(529,76171255841751290015031391),(533,1135026963469008991),(540,309521584070648513799190732892),(542,1035947774887903327),(543,1058459725644046478),(545,1089956881932107807),(551,16980582545),(557,1089990971020664967),(560,7637740263871517638790),(562,13688060629973163999288),(565,66498742214450520209424524),(568,14832820381),(578,8892199938872943820846),(584,932356186829086859),(585,12952510521),(589,16711868620),(597,981897978934190108),(599,7674534668429021003916),(600,1094506661450473502),(601,3947873480190233624590),(602,133601266843678),(603,1117025214175830224),(604,131955220668523),(605,503678053003407286058384147794367854493723),(607,981897980142149678),(610,133055739748507),(621,316949224417041257691215282232),(622,1080983767940464735),(627,121510733349021),(628,126457662529583),(642,194620672491619),(643,1116992773347090489),(644,118211393175703),(646,15705358563),(647,16242229475),(648,16242262243),(659,14430118033),(667,14430101702),(674,16175038609),(675,819750800968704143),(676,1116998270905163831),(682,8523364137141049614495),(689,842273747645841542),(690,517286689427102108695301729244003095109658),(695,14698094737),(701,153825742750172195952898288667683769876514),(704,2535581007851665260734022372622370),(706,936862535235526815),(707,4722830405312002252814),(709,316948317427443049505212416026),(730,139104597278908),(740,16711811229),(755,131955220668463),(756,1139547611231748280),(759,136355885498548),(760,2535600816705940855691743997435930),(761,11437499272096421175318),(770,940873120095347696467414843449),(772,124523824063859528525742160),(805,136355885326525),(817,15643415500136571977790),(824,14351864145614343323654),(826,14315123789751604543522),(827,14942159955973048975366),(829,15089887040847405711394),(830,14832853192),(831,8043708243427744768027),(833,10588926528356308271118),(834,3547451),(835,1693423836756623461),(836,8486322025257252274310),(837,8633913992245169733770),(842,1116992773615968284),(843,13960306888),(845,15938563405315924803646),(846,3187043),(847,7084337941660231131200),(850,247605539200129040543652315146),(851,136902151209143),(852,163425616307353245215308726278),(853,98416962224275),(856,963876435680223377),(858,3547439),(859,70730204160228680669446282),(861,3383607),(862,963873135131844742),(864,810742502202146832),(865,134702188298408),(866,3547447),(867,21270102388880153671922322583323131918),(868,100616455315603),(869,1116971880478400537),(872,232760536037143348928926007322),(873,118208171458695),(874,80273610948675),(879,3547457),(880,121506236194840),(881,2028448957264014187361744988487686),(883,9150639005139001606187),(884,14942313105852063088706),(885,15052993570294320398402),(889,3023183),(891,3481935),(892,3514703),(895,80273610948709),(896,61147023406922231373257586619848187938),(897,3383643),(898,3416411),(901,3514715),(903,1044962122311065775),(906,1035908187906162790),(907,1089951383434608754),(910,9335169527060293451956),(912,3449191),(913,3481959),(914,2941275),(915,139101174423733),(916,3984978645767281827854),(917,16980353239),(920,6899902026121131114550),(921,14765645969),(922,106115490029721),(923,1080944184179867760),(927,3023169),(928,2231330005192241800838497230733354),(930,3383667),(931,3416435),(932,3449203),(936,316947410733078338533331492890),(937,702641815480746012),(940,14228791503),(941,118209782210714),(944,1116972981198831736),(945,1053922586415644778),(948,968361341193633816),(952,8855491110951476633678),(953,120409073901718),(954,2596457949944826978045973163114558),(955,15495841547546895564862),(957,15790989452726248390718),(958,1441220604597854264),(963,941338644119191692),(981,684627416971264024),(982,8043618173089699971210),(999,94905289007684416478355482),(1000,842273747646120104),(1015,16711401502),(1016,316948317316753594907674402878),(1025,810742502202212376),(1033,783706608773414958),(1037,105565600006207),(1038,1053941280395296874),(1039,66800715536541482602315915),(1040,927821796849270862),(1042,117659825176744),(1043,981864992377716826),(1046,114363102478407),(1048,1135039612953878729),(1049,1080950782457741424),(1050,106115422945461),(1055,1135006073687965820),(1063,7932942225442484772927),(1064,281787365697842301269304679598019429810214),(1123,810742502202245148),(1156,13208400242012188368963),(1157,1810641),(1158,13208413754460270772294),(1160,3383655),(1161,1117019162029252638),(1162,2941231),(1163,716158662482206859),(1164,932357836364963985),(1165,1080962878159519856),(1166,3449209),(1167,9297843626821280489496),(1168,109411845440759198718222378),(1169,2535581007247460636867288379924506),(1170,133606435250377),(1172,127558852501670),(1174,15237587130514961842238),(1176,316949224417054772338388090936),(1178,3383611),(1179,118208171548814),(1181,4464634545523806421054),(1182,132506990542953),(1183,9150666051479267770566),(1184,14228791499),(1185,1040449725651345550),(1186,1819518574713471015),(1187,3547423),(1188,91277958128505568962666538),(1190,100617260548135),(1191,136355080093864),(1192,98967590600871),(1193,105565331374143),(1194,102266795728959),(1197,136353804632183),(1198,136354878374007),(1199,927840490828922958),(1200,1360145915297783822),(1202,102266258858047),(1203,932354533937168400),(1204,968374535870169230),(1205,11585118278274758623261),(1206,63145348290971402350547985950191345693),(1208,981900729593028786),(1211,8892375600151817486536),(1214,4612231016111888195640),(1215,837771247731761298),(1217,12080996520),(1218,132506990739663),(1219,1040449725315334286),(1220,559606930624056423382736355374),(1221,102266796490815),(1222,118208171557017),(1223,8929043885775195013239),(1224,1089971175985963038),(1225,113811198828698),(1226,117657543196806),(1227,100615985512601),(1228,932356186828955793),(1229,7261394826717245441077138673819695),(1230,102814941265950),(1231,12953550905),(1232,232756908816962648371078971406),(1233,3449143),(1234,544755279439176704206725947536),(1235,810742502202261534),(1236,3416379),(1239,1134987379708313724),(1240,864771402066083904),(1241,837749804301860922),(1242,1135011022429913244),(1243,9298028310144627409052),(1244,309519165923708230582120095758),(1245,170161290407195015609613930756355599433762),(1247,1040449725382910154),(1248,16980238489),(1249,16980353224),(1251,3481903),(1253,932356186829086879),(1256,9150670557827942711496),(1257,8486326530506415587462),(1260,819735405792378934),(1261,869295344068010120),(1263,1040432131183337622),(1264,3416445),(1265,3514655),(1266,932341340804661275),(1267,113810125045899),(1269,113812004135051),(1270,819739253143093302),(1271,9150639029324163661929),(1273,138553096478876),(1274,12215066743),(1275,1116992773750186014),(1276,102266259095598),(1278,96217939001483),(1279,7933045820878834753671),(1281,102815008759955),(1282,1139535513248047272),(1283,8633787863964255625246),(1284,7084265876919165763648),(1285,824241204979908742),(1286,842260551895662682),(1287,105565331505215),(1288,819734300642762777),(1289,968389379277111431),(1290,1116998272918937664),(1292,1117012566570098778),(1293,120410952949907),(1294,3383631),(1295,138555109851265),(1296,1134993976173994014),(1297,136352327803005),(1299,136353804197953),(1300,136352327802993),(1302,9335169500120178032760),(1303,113813212225695),(1304,74962256293718160435437736),(1305,954877484105007302),(1306,954867036932235413),(1308,837771247530205330),(1309,102266259619903),(1311,119861130018911),(1313,1044962120432017583),(1314,1040432130981970062),(1315,1053955573106466846),(1316,1134992872366907451),(1317,927847088032440384),(1318,105564794503231),(1319,1117012564959494239),(1320,810742502202335366),(1323,981870484633411611),(1324,1035923583082487942),(1326,6369300612288459074867893543829551),(1327,3481969),(1331,8855491099955487432747),(1332,309521583996834513707028054072),(1333,1040445877024710791),(1334,14295613486),(1335,1116994424628682904),(1336,7121294488450246623278),(1337,120407194738827),(1338,2040012),(1339,118210050646163),(1340,1116971880478384153),(1341,2454458798891753094050231674724402),(1342,1135043457754038391),(1343,316949224417027747442088984632),(1344,118203070603287),(1345,105565666361408),(1346,8043708243432174247961),(1347,13577380161131920351249),(1348,9298275992726473170974),(1349,3088755),(1350,139101174407321),(1353,1085473625350594713),(1355,120958896808081),(1356,120407194837134),(1357,37783396492999086157037648),(1358,936862533691826311),(1360,128655344099466),(1363,12215238719),(1366,1094477526070509718),(1367,94906986144187786790887450),(1368,117661570228383),(1369,3121467),(1370,113810125013127),(1371,1761484),(1373,7084261359569871495198),(1374,111829992263922432835280951),(1375,9150566931049000927325),(1376,3481963),(1378,1117024661198004336),(1380,3416427),(1382,11142477495744583819302),(1383,981883686357368922),(1384,132505110683753),(1386,932332543839166510),(1387,113810125037703),(1388,76171514199766513923891408),(1389,14020088508102268911676),(1390,981870490875461722),(1392,968389382498336903),(1394,7084252354570109820987),(1395,316949224417054775087435759672),(1396,14430118095),(1398,1116998273120706712),(1399,131953543463056),(1400,75264524642109965081100456),(1401,118211594215559),(1402,14832853207),(1403,1657393389933256784),(1404,515043509754858294182025461899),(1406,14832730312),(1407,1040449725315760270),(1409,936862535503962271),(1410,16711901392),(1411,869296994879168658),(1412,14228791441),(1413,76171514204269011489185972),(1414,1117012568180719711),(1415,8043708237934213775455),(1416,9150454358654328406168),(1417,16174973137),(1418,87421510361227),(1419,981897980679020598),(1420,981897978665754648),(1421,136353804820632),(1422,119861130412127),(1423,136905573728361),(1425,87421577486478),(1426,10671513742),(1429,12953518253),(1430,1802441),(1431,16980336841),(1434,930969599633477189230731780152),(1440,14765629585),(1442,37783396492997436016934968),(1443,2596440616365613605679483058634778),(1444,114852565094406983399596124),(1445,106115020071065),(1446,9298244509318241820880),(1447,13356005721448725102666),(1449,1058470171474796714),(1450,1134993977985957913),(1451,1040449725517127830),(1452,106115221594269),(1453,114363102093451),(1455,936862535235395729),(1456,102815008792718),(1458,126455515504774),(1459,8929075414271926919334),(1460,15348267594957219151934),(1461,106115422945437),(1462,15200693646216236204092),(1463,12215107647),(1464,118209782210702),(1465,21270183525946209141573162417326088221),(1466,98968060395688),(1467,316948317427443048954852622362),(1469,2596440616365613470552250971996182),(1470,37783285803524145237590078),(1472,114363102478471),(1473,112163609231406),(1476,130870573684138420438614038),(1479,102266258841655),(1481,100616656699542),(1484,8965982360984378499136),(1485,1044962122311319758),(1490,16980246728),(1491,100615985537171),(1493,916182623360171380288575553618),(1494,2454431560583041301546289728946210),(1495,316948317427443049505212481562),(1496,118211594018951),(1497,1745104),(1499,1121528814205984976),(1501,6863008546769201127487),(1503,8117436689975294009492),(1504,76473708761179823231574216),(1505,10671472667),(1506,10670530575),(1510,1022435325195247754),(1511,864790096045736000),(1512,316950432973840415854866948125),(1514,6752296548333794738314),(1515,990879339733221515),(1516,12802616912785301028926),(1517,104576695564619044209549341),(1521,13758603409),(1522,13614273655877214765116),(1523,37783212016548399215534140),(1524,6752292044734167334958),(1526,9187577558973266985127),(1527,127008761258150),(1528,828762947421692051),(1529,16175038676),(1530,37783396492986988710264861),(1531,87421241925767),(1533,10671472663),(1534,8855306451275415355536),(1535,12953518141),(1537,309520677302469803284835729470),(1540,9298244509316631068873),(1541,8117283551094953418892),(1543,16175038679),(1544,1139543211507310793),(1545,136355684073591),(1546,8560329705972183711912),(1547,9298244509318174605513),(1548,8929061901822569136274),(1549,8929264565456209174663),(1550,7121294492848293650486),(1553,2596440618179777179421165010698302),(1555,1085496718383546573),(1556,113810125045905),(1557,6899906541816393212043),(1558,8929151952371149299727),(1559,1044962122311327951),(1561,14020088512500852293692),(1562,102266795712559),(1563,14832722120),(1567,9187564043225576104141),(1568,1058460275534569670),(1569,70730204196260227071967433),(1570,8634058129426297249993),(1571,16309338339),(1573,15680308985534809235473),(1574,9187564043226314367183),(1575,900812294048522374),(1576,133055538421906),(1578,1117024664487215302),(1579,12215181455),(1580,9150666051479267893455),(1582,16980336848),(1583,9298212957725321977899),(1584,16711819471),(1585,16712081617),(1586,16980582608),(1588,16644964585),(1590,309520677302469797786270810129),(1591,1121523863249158325),(1593,8117414170877511278732),(1594,56826413423925238221193367),(1596,106114953109646),(1598,6715331001493094449206),(1599,623997044361407791257462669479),(1601,87421510344839),(1602,2596457946922180315549132560752669),(1603,114852675792881974466011165),(1604,968387729405624455),(1605,2535600816102142132265419658395682),(1607,14832697501),(1610,111830250545372059864416338),(1611,13826056343),(1613,8966158069548157419667),(1614,114363102462150),(1615,13577380161131920359471),(1616,139101106339898),(1618,74962293182699961126068424),(1619,1121531010343166133),(1620,309519165923766777377276010522),(1625,15975375797879497375758),(1626,98416425255046),(1627,5111783787408652625982233968566452),(1628,6863008549519725232191),(1629,968387731083485319),(1630,114852675792886373519163437),(1632,309519165923762284773838561294),(1633,1040432681274695830),(1634,788210208669253766),(1635,7933036814229268979851),(1636,8043748777478558138458),(1637,69520208325863988654358696),(1641,127007486189734),(1642,8633913996085943459883),(1643,1040455773166624934),(1644,911162559152498566571435581543),(1645,69823804979453883109982342),(1648,14765203601),(1649,316948317427443050603918737446),(1650,11437499272096421175334),(1652,130306960687304),(1653,936862535705018507),(1654,1044962121573064870),(1657,13060772240176380764199),(1659,127008760782983),(1661,15385116045458291703858),(1662,100615985488010),(1663,13577744960948678803564),(1664,963870386017198219),(1666,100615985438855),(1668,1094475326778867880),(1669,711654509138894875),(1674,711654512695713822),(1675,16711909583),(1677,515045625707084013109853143180),(1679,12765628834750780792858),(1680,927828394320977935),(1681,927837191353647150),(1684,815247750492995727),(1685,14698545352),(1686,102815008792726),(1689,1089967324742025232),(1690,1089970077414260850),(1691,106114953109639),(1692,869293696142925970),(1693,837755296490397713),(1694,842253403929231450),(1695,12322906976431257542726),(1697,96217938993287),(1698,981886985562701887),(1699,120407194804371),(1700,133603548201018),(1701,716156463526002742),(1702,837768498281513018),(1704,118208171581587),(1706,112712559599764),(1707,118210117738644),(1708,788217355763310608),(1709,7932924197847889485967),(1710,7932924197847889428614),(1711,968374537145409671),(1712,9187532497135450030186),(1713,91282533493058972573622286),(1714,8892380082307343507486),(1715,136355549880488),(1721,8892398125847945208020),(1723,21270183525948022714842090940706553918),(1724,96217938968721),(1725,133601266450462),(1726,129203219939358),(1728,8929061902373466046630),(1729,76473561182725833286451372),(1730,1035926881885814886),(1731,7121294485151041167390),(1732,1646745),(1733,1085473625149259806),(1734,1085482419764977679),(1735,8929219545404263325846),(1738,1085473625283657782),(1739,869294795721416758),(1740,711654507393826841),(1741,14765711567),(1743,87421443252359),(1745,101167351849095),(1747,128150749096656005726191675),(1748,127008760996006),(1750,1121483178768482438),(1751,824254950485901447),(1752,75264635363083714307678375),(1753,601696894284332867983982583872),(1754,13577312602188029632529),(1755,127008761110697),(1756,75264635363083714307678358),(1757,9150666051479267508390),(1758,1121502422369714342),(1760,101167351980179),(1761,87421711663243),(1762,96217939026059),(1763,1117010369292337304),(1764,10603716655),(1768,16175038617),(1771,133055269232695),(1773,1116991675178483832),(1778,128656685785135),(1779,136355549028417),(1780,109412398870107956040917039),(1781,14832345241),(1782,14832312348),(1783,113261912113215),(1787,222109000056931),(1788,842269348257308817),(1789,117570471193471488694116358),(1791,932347937874485393),(1794,96217939001489),(1796,87421711687819),(1797,247607957310063223079140941863),(1798,1121530463808970936),(1801,10537345169),(1803,14362591297),(1806,69823399006950929938382982),(1807,16712081628),(1808,136902151209141),(1809,16711393425),(1811,9297861642867312123931),(1813,9150512881256066572303),(1814,74962256217145972794523792),(1820,118209849516191),(1823,1040432681274564746),(1825,846779545692618803),(1826,14362828906),(1829,8043618171438351753274),(1831,70617772876889756967697211924345643042),(1839,963876435210371217),(1841,1089956881395236895),(1845,9150454359204419666040),(1846,8929093430319905046642),(1848,1134993977986187388)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2242575 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaec4e184ef1885 0x2941f78a3f00ba 0xba44be83dc8577 0x126461b86e1137e) (w 0x28fc52780b307de 0x10ac15d84dd076a 0x3114052805d1386 0x13f405283ef147e)) (q (w 0x125c09c862500ba 0x26e202ec0a5147e 0x64c3bf40a580de 0x6543d240b38322) (w 0x2fda059c0b30f02 0xaee02e813981f6 0x174096805f08d5 0x5fc011853886f7))) (q (q (w 0xe5602e80fb076e 0xb2139c04f04e5 0x3ec22d83b715e6 0x122c0ab402d80ba) (w 0x94401c802d03ae 0x102c02789d104c2 0xcdc1c581ed156e 0x183c3ab89e10c82)) (q (w 0x126437082e90cb2 0x270c21183bd09a6 0x194c1398af5161a 0x235a016c05d09fe) (w 0x1dc42bc803989ee 0x278431e802d03aa 0x183c53b875708de 0x194c21185110c62)))) (q (q (q (w 0xba4269848f0cb2 0xef424c86e1161a 0x13fc1398af51386 0x3ec0bd402d80ba) (w 0x98e0c782628753 0x12ac24c86e104c2 0x21fa1d5cab709e2 0x21ea1dac8d71952)) (q (w 0xed427b88bb1952 0x5ec6bc8115097e 0x2be415d8b0f01ea 0x18a41d581d5150a) (w 0x126437084d3005a 0x12ac20689c3077a 0x13fc57a8ab709e2 0xd14102402d80ba))) (q (q (w 0x183c3ab89e10c82 0xb4312862d0846 0xba426986590ca6 0xef424c86e1161a) (w 0x2adc27884ab1386 0xb627f827315ea 0xaee6458adb105d 0x1264370802d0465)) (q (w 0x2bd455b84f10956 0xe445d402d89fe 0xb46958b1c8073 0x6440ca8780805b) (w 0x323c21680830467 0x1264370805d186e 0x192c1c543ab805a 0x53c06385d50692))))) (q (q (q (q (w 0x121c286817b0112 0x28cc4df8509085a 0x2ecc0168c8f186e 0xeac0a3805d0c52) (w 0x20c00f434989fe 0x1fb200fc05d1332 0x10e43b143ab8322 0x1c5c38a89af0e6e)) (q (w 0x2e04044863114ee 0x134c13a8c37085a 0x13c5d984ff0162 0x2c61a4802d00ba) (w 0x10343f5801f14f1 0x2adc61b86e1191e 0xb405884ff0932 0x6543e140b1974a))) (q (q (w 0x6543d042758f3a 0x8ca1dac7c70693 0x20c27f86e1191e 0xb4062805d085a) (w 0x29bc4db43c18932 0x102c2ba820f036a 0x51c31684ff191e 0x26fc581850f0782)) (q (w 0x13c0628ab70c3e 0x1264312802d00ba 0x2652058cd2b0162 0x1742168b810112) (w 0x371c27f8a03186e 0x13c00a802d00ba 0x6ac6dd402d8162 0x29ac0d38a6b0342)))) (q (q (q (w 0x22fc27b88da8163 0xb424a8b1c8783 0xf7624a802c87b3 0xf7400a862d03a5) (w 0xf64016804f094e 0xe5c110827287b3 0x9ce31383d88443 0x23345a4862b1195)) (q (w 0x278431e85770b72 0x233c2ec82210eae 0x2cb41e684d304e6 0x23441ec802d0ca6) (w 0xb459783dd11a6 0xd2c56d422187b2 0xf760ca801084e7 0xf6401683c30291))) (q (q (w 0x2172016c4ff0442 0x52643687d30f9e 0x2bc42a781e50a65 0x103400f81788443) (w 0xf6c61b8a750fba 0x1b842528497163a 0x7e01684a909fe 0x7e00f8b050059)) (q (w 0x303c58e402d89fa 0x123c584826282f3 0xe52131c01f163a 0x11ac0958b0f18d2) (w 0x10f413184ab06f6 0x123c55b8a690812 0x10cc02e810505d2 0x13c58b8b1d003e)))))) (q (q (q (q (q (w 0xb40bc81d5161a 0x126458c41058072 0xef458e810504c7 0x31a462b8532820b) (w 0x13c62a848b02fe 0x2a042e3437b80ba 0x24443a285f3121a 0x14fc28186090d76)) (q (w 0x814138837b087a 0x187428883c10c46 0x10cc32c865d05d2 0x13c58b8b1d003e) (w 0xb40bc81d5161a 0x2c7413181050072 0x175201ccb1d092e 0x366a082c47b0906))) (q (q (w 0x1ee20bcc039005a 0x1e5421d8195078e 0x75600f8039088e 0x135c3ee8481177d) (w 0x234c4678a9b09a6 0x7540a386230c52 0x5446588cd0eb2 0x13c0bc88d1118a)) (q (w 0xe4222843300ba 0x7c01c8c61003e 0x303a0bcc6270073 0x75600f844d0cfa) (w 0x13441db81430e6d 0xba41d983eb18aa 0x2cb424789410f86 0x2214138802d0932)))) (q (q (q (w 0x75443788fd11f6 0x286c00f804f0c5e 0xe402e86270a22 0x1e7c0ca87c483ab) (w 0x1d7452f8af684c7 0x194c2ec860f06f7 0xed400f84330cb2 0x1e6a1cac04f0a0e)) (q (w 0x98c1ca87c1032a 0x7c24c848f1612 0x1c5a131c1d502f2 0xfac1db84d10286) (w 0xba44be88ed18aa 0x21c448088f50f8a 0x126428885a7009e 0x123c00f8941165a))) (q (q (w 0xe402e8a1b005a 0x7c219837a872b 0xcdc5f28af686f7 0xdec30782d70716) (w 0x10cc32c86530af2 0x50c3b1437b803e 0x11540bf817b1762 0x1d142f985c501b6)) (q (w 0x183c3af87550d8a 0x220c3e0827105d2 0x194c2ec837b10da 0x18bc50d804f0cb2) (w 0x284a1bdc03900ba 0x50c3b083b381f6 0xed602e8a1b09a2 0xef6267848902f5))))) (q (q (q (q (w 0x25041ca837b076a 0x51c0168499091e 0xe400f805d04c6 0x26ba0a3c17903aa) (w 0x286c26881430766 0x123c4a083bd00ba 0x7c02e8147005a 0x125c01c86210072)) (q (w 0x13c3178014805b 0xe1a016c039005a 0x189401640398e7e 0x2d4c08a8aae828f) (w 0x170c06d850102f6 0x1b1434287450be6 0x123c307875f0eaa 0x51c1e0842304e2))) (q (q (w 0x19643298b0d05d2 0x2c64016801f00ba 0x8140278b17163a 0xb202ecb1d092e) (w 0x2c5202ec05d0c56 0x18b402e41478282 0x5400f8ae9005a 0x18b4016401f809e)) (q (w 0x5200fc499003e 0xb4027801f0c5a 0x7c30f802c803f 0x1ec40c887d4803f) (w 0x13e2fc886c805b 0x17634a834514f9 0x23fa0bcc54910bd 0x237a0eac66b0cca)))) (q (q (q (w 0x2f6468f42059c4e 0x2854332811f0b3a 0x1f5c44b888f113e 0x206c44e88771126) (w 0x165c4794263803e 0x199c5ec437b8972 0x22242fc837b17b6 0x220c44587d5110a)) (q (w 0x1fdc42e887f10f6 0x32121cac01f1316 0x227c1d9c5790cce 0x1f5c4498897111e) (w 0x20221dac01f1132 0x1ff440387cb0766 0x23f21d9c01f1002 0x741dec6650cce))) (q (q (w 0x61c3c043c1803e 0x199c45e43d9831a 0x15e464243c5878a 0x20cc3e087b70f76) (w 0xf6e00f83b30306 0x1d9425c85f91259 0xf1445d88631182 0x1df21e2c01f077a)) (q (w 0xd6c71043df8dae 0x15e439c85ae87c7 0x106c5e28d1e87cf 0xf5c2ce8a1d0e06) (w 0x80471c43eb803e 0x3d407d87528403 0x45408f817b13fa 0x1edc0c887da87df))))))) (q (q (q (q (q (q (w 0x223c24c8495191e 0x28640db869487f7 0x288c1ef8703125a 0x6de00f859d02ee) (w 0x241453e866d14fd 0x7c0bb859d036e 0xf7e0c887e4836f 0x98c28381b70f82)) (q (w 0x14f42d989d10402 0x126424a8b4d191e 0x187426984fd092e 0x6de1fd86290c4a) (w 0x1d945b48adb1589 0x80600f87030e0a 0x27e403385790e51 0x47c1f7817d0fce))) (q (q (w 0x9d2131c01f022a 0x3f44fc8adb1af2 0x1c0c10081ff0eca 0xf5c1318d1f0da2) (w 0x7c19f8de702ee 0x1eec0c887de84c7 0x12642698c8f04c6 0xeaa131c497092a)) (q (w 0x126413187c9191e 0x323c1da4263892a 0x1f0464783de84eb 0x126424a827504c6) (w 0x189430e81b706f6 0x1b420dbc3fb0c52 0x98e00f83d71a16 0x98c40081870fbd)))) (q (q (q (w 0x60c3fc42639492 0x98a1d5c7d70f66 0x61c3f2426383fe 0x348c1d58263100e) (w 0x125464782b504a6 0xfec0bb84d30932 0xed60c587a484c7 0x323c73883db0766)) (q (w 0x126424a82751bce 0x18740db8263092e 0x17e42c541b78c4a 0x218c0ff8665068a) (w 0x230c46087db0cfe 0x98e00f8de51176 0x7c08f83450da1 0xf7e1748a7e84eb))) (q (q (w 0x1fac3d286950fa6 0xf5c13a43fb803e 0x219c50c83de84eb 0xfec13a88dd0f76) (w 0x1faa1fdc01f02ee 0xfec33288dd04ea 0x1bc659870c84eb 0x237c10287a31a3e)) (q (w 0x9d60bb81ff04ea 0x19941efc5f907bd 0x23e447b87c110da 0xa146f2826304ea) (w 0x984128855d13f2 0x2d34647853d04ba 0x13f424b8499092a 0x18a4312861d09a6))))) (q (q (q (q (w 0x98e0db801f02ee 0x9d646183c10789 0x1c14100805d16d1 0x17600f83bd02ee) (w 0x2dca100c3ef1a3d 0x23643ef8a190af2 0xf1600f83bd02ee 0x7fc2bc81d91b4d)) (q (w 0x47c4fc87e70d2a 0xf141eb8d1f0402 0x76600f83c100ba 0x743828a7d16d1) (w 0x241410281d51a3e 0x7c0bb81d911be 0x178c15d864283b3 0x29fc498876504d2))) (q (q (w 0x17e4174892d175e 0xf041a2811f10da 0x23dc3e087e5077a 0x22ac47c88d711e6) (w 0x5dc13a837b03b2 0x126424a8c8f003e 0x187413184d3092e 0x7660db86290c4a)) (q (w 0x295c02e8d1f0789 0x1761bd83b30782 0x126424a8c8f062d 0x1741ed87e48403) (w 0x5dc13a8e71077a 0x125c24c8495191e 0x6dc0ec820109a6 0x17631486250c3a)))) (q (q (q (w 0xb2027c04f11ed 0x18a424c8495191e 0x6de07d8cb4805b 0x18a402e802d10ed) (w 0x217461a83de805b 0x27443d88665050a 0x222c24b84991112 0x18a45a683cd0a7a)) (q (w 0x27e400f86250c3a 0x18745a685b304a2 0x7c314890b0c4a 0x16741f583e683b3) (w 0x14041dd42638cce 0x96c5c78c1516d2 0x31a400f8667049e 0x220413184370f1a))) (q (q (w 0x21742fc82e912fa 0x126444483c10f62 0x16741eb84d3092e 0x21fc0ec888b110a) (w 0x18a4441859d0c3a 0xb410081d98c4a 0x80602e862910f6 0x125464783c10729)) (q (w 0x764100888b092e 0x187402e887b005a 0x3292016c6290c4a 0xdec45d405d880a) (w 0x30c51c41d98972 0x98e50388088403 0xed20eac1d51209 0x15e41724269830e)))))) (q (q (q (q (q (w 0xa161eb8b4e84eb 0xaee5148de71131 0x22f2172c0770155 0x23ca18bc8c10cd6) (w 0x23621bdc8f70cd6 0x20221cac8dd0cd6 0x23aa1d9c80d0cd6 0x1e821dac8ef0cd6)) (q (w 0x227a1ddc66b086e 0xf0651189050cda 0x1dfa1e2c5010509 0x6440c987ab028e) (w 0xa4c58a823287b7 0x5941ed87a50ea6 0xa4e6cc87a68467 0x3ec0bf807d0165))) (q (q (w 0xa4a119ca770466 0x752134c3ab04d2 0x4bc4c641d5877a 0x1c2456082848527) (w 0xef65778b108757 0x34521edc01f168d 0x17f448043d987b2 0x17d443943df8bf2)) (q (w 0x25aa1f3c3df10e2 0x68a115c22b1566 0xfae16a8d5f01ee 0x13020b9c01f02e5) (w 0x7c25e43ef803e 0x101600f84c287f7 0x1072208c01f0835 0x7c20c441b803e)))) (q (q (q (w 0x107600f841e8833 0x2dea20fc01f1689 0x7c4964421803e 0x109600f89308847) (w 0x1dda213c01f0d35 0x7c5b4442b803e 0x10f600f877a8873 0x2dda220c01f0cc5)) (q (w 0x7c4b6444d803e 0x117e00f8bd088a7 0x1d0220ac01f0829 0x7c601446f803e) (w 0x11ee00f8c2288f3 0x2682241c01f1275 0x7c3ba4487803e 0x122e00f89f88913))) (q (q (w 0x2eba101c01f0405 0x7c636449d803e 0x12e600f85648957 0x2df2173c01f05cd) (w 0x7c0b644bd803e 0x12fe00f8ce282db 0x162a260c01f0b0d 0x7c3a844c3803e)) (q (w 0xbb600f82ec898f 0x35da265c01f09b5 0x7c24244cf803e 0x136600f8a70890b) (w 0x7226dc01f14fd 0x7c00b401d803e 0x7e00f825e802f 0x233a12fc0211b5d))))) (q (q (q (q (w 0x19a446944dd892e 0x1752275c4971122 0x156412b8d0912e2 0x13de31382ff0c36) (w 0x5227cc1890f1d 0x2d34286861509ee 0x13ac312862915b2 0x13f424b84dd0c3a)) (q (w 0x384c3f444f79c3e 0x14261cf841a89f7 0x5fc07d80f50e2d 0x7fc243450f9b86) (w 0x125c6eb448787ae 0xd5411343df87be 0x29d42258af88a27 0x4ac6ad444b93e6))) (q (q (w 0x5fc0bd879f0fd2 0x12643e281950322 0x3f4327801d1136 0x137405783df10e2) (w 0x1b240e88e1c8a2f 0x7b43e8451d800e 0x74466182d515da 0x137424c80ae8a3f)) (q (w 0x145c0c5880a815f 0x7444d80af0f8a 0x13741ef88710c9e 0xf7e0f681f4815f) (w 0x367c0bd812b0e2d 0xce41c34517922e 0x7f433b81a905b2 0x8d40dd81c103f2)))) (q (q (q (w 0xdcc36f86b5046e 0x1f403b871685b3 0x14be07688ce8673 0x152607480e50e2d) (w 0x155e18583071a69 0x56a2acc53d0a71 0x58a050c0a10712 0x109a054c4ff0152)) (q (w 0x233a2aec173128e 0x233a2afcbe3156e 0x1c5a2b2c4ff08e2 0x4ac096813108b6) (w 0x2adc247840908d6 0x1f140c4880b0a1e 0x157c3cf85651216 0x14e4476450f919e))) (q (q (w 0x2a1c20d81b90a42 0x165c3cf8c2d046e 0x3644434521917e 0x123c467455f82ee) (w 0x63c3cf85659612 0x15ae3e2850f0fd2 0x6a437484350b5d 0x178c2c08643069a)) (q (w 0x1d942a6854b0bca 0x108c26d84250e72 0x74438855f05d2 0x20dc45788e51202) (w 0x134c26e8597015e 0x1f143f4856b09fe 0x233a1a6c8bf0a1e 0x1e7c2b284ff0e56)))))))) (q (q (q (q (q (q (q (w 0x1f1428787e9031e 0x240a1a6c34d1206 0x19ac3338901089e 0x250c68080b0886b) (w 0x157c17484cb11da 0x2bc480801d10e2 0x346a058c5a70f8a 0x2c453a83ff081a)) (q (w 0x1ccc592817f1766 0x10d41a68083088e 0x63c3cf84431016 0x2c63e2850f0fd2) (w 0x1e7c058826111f5 0x1f1428787e9031e 0x1ad470582368163 0x1694213849d0986))) (q (q (w 0x22bc47288bf185a 0x1524089434d815e 0x2b5c21680350112 0x39b4443811f069a) (w 0x202c1c58337054e 0x155c69a8857030a 0x95c12e82510f3e 0x74438855f04c2)) (q (w 0x1fa446d89030cca 0x19f461b89c31202 0x362427f84a9191e 0x128c58940358162) (w 0xbb201ac0b1006a 0x240433580af0a72 0x55c012871d11f6 0xdb41e3890b0876)))) (q (q (q (w 0x42416b81b1036a 0xbf462b8255061e 0x215c2cc817f0162 0x6c601a88fb0486) (w 0x11dc2a6854b1375 0xf6c48184db084a 0x134c4e183f311b6 0x129c27f83c70cfa)) (q (w 0x90c42b85990362 0x23940bd8115043e 0x8540578837115e 0x2404335810905ae) (w 0xd447d80b1061e 0x43e59580b1021e 0x313a0d8c52f0161 0x34d415381130036))) (q (q (w 0x7bc51a8112842b 0x129c25182150366 0xe2c0d8817f02f6 0x43e058810f0aae) (w 0x13441a6812511b5 0x11b4438843b1282 0x34400e888709fe 0x19ac5b5815902aa)) (q (w 0x61448083830fd2 0xf1c25188570226 0x7bc3cf84990952 0x23ec058825b0492) (w 0xcdc087880b006a 0x207c38b40d18716 0x52c26180cd03ee 0x215c270859908d2))))) (q (q (q (q (w 0x34cc10a8ce10062 0xf1c25384a30f3e 0x45c0c286670932 0x221c3f489030226) (w 0xd6c1ae829d054e 0x87c0688d351cda 0xe14057838b066e 0x202c01a88fb0162)) (q (w 0x355473140d1821e 0xf1c2ab838904aa 0x43c40580b10222 0xf1a068c0d10223) (w 0x19c03a88bf087e 0x278c342817301ae 0x10f42138903022e 0xe0c2cc835d110e))) (q (q (w 0x96c42b8d351cda 0x6143cf8d33086a 0x2c41c280af0fd2 0x43c405803511f6) (w 0xe2c10f80d101b6 0x4541a640d78222 0x13fc21d84090f0e 0x215c00e84f110e2)) (q (w 0x199c25483c70216 0x34d448181770492 0x2dac5a58363110e 0xcdc10f80d71c26) (w 0x2c406881110716 0x270a01ac03511f6 0x37ac3f440b1894e 0x1e7c01a889b0326)))) (q (q (q (w 0x145c704854881a3 0x1dc49b88ce81af 0xb34438410f81a2 0x1ad416c8387046e) (w 0x259444384270dbe 0x4f4063806710ae 0x5fc0bd8d79015a 0x165c08785490e2e)) (q (w 0x2bc41b88af11ca 0x1fa41a58d9f0cd2 0x2c448180d101ae 0x12ba06bc0351136) (w 0x5f40bf85490092 0x35c45f8083088e 0x61c27d40d781a2 0xd444d80d71016))) (q (q (w 0x38fc4e840d781a2 0x265c075817f0096 0x362416b82e310e2 0x12a448083c70816) (w 0x1fa40c3880b08a2 0x226c06b88fb1c26 0x1842075c0d1006a 0xe1c36d891d127a)) (q (w 0x3ac129885706ea 0xf1c1a589010816 0x114470987e90952 0x19a406880d711f6) (w 0x226c05780b11206 0x35e67080d1806a 0x63440584091815 0x35c3cf81930fd2)))))) (q (q (q (q (q (w 0xd444d80d1078e 0x1482075c0d109fe 0x36d420d853d073e 0x110439c89c70dee) (w 0x179c45f8c2d0846 0x112421d866d11f6 0x10cc25483c71202 0x5dc06880af09fe)) (q (w 0x350c42b812f110e 0x3ac095812d0e2e 0x63440581930fd2 0xd444d80d70f3e) (w 0x221c6fc885681a3 0xcd206bc17706ea 0xce4061823503ee 0x4bc5b08d2d00ce))) (q (q (w 0xe1c3be8337110e 0x108c22086d7138e 0x6443f480d7015e 0x62c40581950f3e) (w 0x226c33480d10f8a 0x2d7c45f40eb806a 0x240417780eb0b4a 0x323c58485c90786)) (q (w 0x1e7c0c5880b09da 0x1f140c887e9032a 0x43e01a889b01a2 0x166448082ef01d5) (w 0x43c2a288fb14ea 0x1fa40ca879f17c6 0x226c06887c50322 0x15dc32640eb806a)))) (q (q (q (w 0x1ce41c385af066e 0x240421182ef0dae 0x11fc53a866f0b32 0x13fc47d84331612) (w 0x3ac48184f30a8a 0x62c40580d7015e 0x1fa40ca879f17c6 0x226c06887c50322)) (q (w 0xd9454b40eb806a 0x105c3be410f89e6 0x34d40878903067e 0x904103824b03ee) (w 0x1c5c438802705c2 0x3045ea8887022a 0x2046bc8df91c0a 0x1fa406b80eb082a))) (q (q (w 0x202c0ca879f0322 0x226c06887c50316 0x16417240d7806a 0x323c27e83cf01ae) (w 0x6543cf81910fd2 0x3443e2818b1016 0x572075c0351136 0x120406b8059025a)) (q (w 0x1fa407584ff1612 0x6540c8880b0f3e 0x226c06887c50316 0x7fc2264035806a) (w 0x5e254801680b3 0x225c2ec850315cd 0x334316889b08aa 0xbe4151889d0c52))))) (q (q (q (q (w 0x254c13f865b0caa 0x33616b817710ee 0x227c06684970625 0x74444a81c70c46) (w 0x73c0d0803f0212 0x5dc43b8953149a 0x4cc0848268819b 0x21dc0d080cd007e)) (q (w 0x254c52681cf02ee 0x3460c487b2819b 0x13e206bc6b70861 0x1ecc52687f90496) (w 0x71c44882d301e2 0x1aa2075c953149a 0x171c1d1821908b2 0x1d2429489210ace))) (q (q (w 0x1c2438387231582 0x1f5c44a81b917b6 0x12c09b8a450482 0x1fe432f865b111a) (w 0x82401d89531b92 0xf5c526817710ee 0x2264129878e8077 0x4644918111830a)) (q (w 0x87c5e78c2b0fae 0x9041658335066e 0x21dc10489530ff2 0x226208bca4d02ee) (w 0x55612381339982 0x6143eb8c2b179e 0x45c03380790f1e 0x18bc44f88930076)))) (q (q (q (w 0x3ac4a987f90c46 0x29340bb88770412 0x6fc5e7403b9136 0x5dc43b8c2b026e) (w 0x4de0c2878e822f 0x1c2456082850221 0x5dc650411197b6 0x227c0888a8282b3)) (q (w 0x99c08b87d702b2 0x3ac4a987f90076 0x29340bb88770412 0x227c09988928077) (w 0x188c317878f048e 0xb3c03380790fa2 0x140c44a81d1148a 0x82407589530076))) (q (q (w 0x226c526817710ee 0xee0bb8877060a 0x2242088c3ab17b5 0x330c099c62f06f2) (w 0x1420789530076 0x29340bb88770016 0xec0bb8d488077 0x26c401f88908077)) (q (w 0x29340bb8877039e 0x26c20aec03b12a6 0x21dc01f81b181fe 0xfe4a9889102ee) (w 0x574169403b8076 0x31fa01dc9530076 0xf5444e8bed0552 0xcdc44f889b1132))))))) (q (q (q (q (q (q (w 0xcd20aec8950372 0x22640ae885100a6 0x5dc43b865f0cb6 0x226c281889f0372) (w 0x11145ad415d912a 0x18b444b862902ba 0x254c52282cb02b2 0x21dc104808b0482)) (q (w 0x223c01f8a4d02ee 0x19402b41bf8076 0x186c44e4057885a 0x1d942928c330a7a) (w 0xfbc38487030e46 0xcdc154805707a6 0x91c5e781bf066a 0x46426b815d04a6))) (q (q (w 0x18bc44d88930a06 0x1f5c31688970c52 0x22540ac8117113e 0x90452281b90596) (w 0x196c01f82090116 0x1fe40bb88770cbe 0x223c0758953149a 0x176453d403f8076)) (q (w 0x227c0398579113a 0x18b444c8623112e 0xb4413387d1048e 0x225407586291136) (w 0x9044a9803f1986 0x21dc104888f0116 0xee01d8a4d02ee 0xb440e7827f0341)))) (q (q (q (w 0x293401f803b05a6 0xee4a9817710ee 0x254c16a80cd1121 0x694317845a807f) (w 0x254c01f828104fe 0x26c448817710ee 0xec1628277149a 0x5dc43b8953007e)) (q (w 0x21dc28f8132807f 0x2c002895302ee 0x42401f8a4d0116 0x55444b40578076) (w 0x227c317862d1126 0xbe41818bcf0c46 0x223c3c7862900ae 0x254c033808b00f2))) (q (q (w 0x5dc43b803f0076 0x21444474057949a 0x226c02985030222 0x87c44c8629066a) (w 0x1fe432f865b048e 0x1f5c0dc8a45112a 0xb140ac889f022e 0x15c0f689530482)) (q (w 0x21dc01f82090076 0x2262032ca4d02ee 0xde44288b5b088a 0x226c02985031122) (w 0x341508629066a 0x197c32d889300ca 0x291444a800b000a 0xb140ac889f0372))))) (q (q (q (q (w 0x15c0f689530482 0x21dc01f82090076 0x21dc3178a4d02ee 0x5dc43b830502ee) (w 0x15e10f8bce807f 0x45c03c81370fad 0xfc1638a4d0ff2 0x15a032c03b12a6)) (q (w 0x26c406083350542 0x97c0f6824100ca 0xb24526817710ee 0xec4a9803f058e) (w 0x1961f5889080af 0x21dc02b80738412 0xb1c1648a4d02ee 0xee01d8953007e))) (q (q (w 0x2bdc01fc6f30821 0x26e0e8853a80af 0x362066c3330301 0x3d44d840eb80d2) (w 0x3ac448410981f6 0xee0bb88770076 0x1052075c4eb0781 0x19bc4664111846e)) (q (w 0x129415d41179122 0x304431080ea8233 0x2e9208cc0eb0232 0x4ce08c80eb088a) (w 0xaec250814d18c9 0x46608c80eb0266 0x2242099cc6501d5 0x1c2c68f414d944e)))) (q (q (q (w 0x318c55b814c82ab 0x5765d981598892 0x2e6a0bcc50702f1 0x6061ce8ab7079a) (w 0x6040d0c4ef09fd 0x3ac0ac815d0232 0xdf424a814c8233 0x3ac30f85110232)) (q (w 0x4ca08cc15d02b2 0x13fa08cc11902b2 0x1cac0a6413382b2 0x4642dd84f70266) (w 0x2c2427f40eb81d6 0xaec24b81168233 0x3044d840eb81d6 0x4ce2698d1e822f))) (q (q (w 0x21720a6cb130b71 0x5666b188810982 0x10520aec3770075 0x297c2204181941e) (w 0x6fe33388c2834b 0x232c46983d700ad 0x10dc2cb862d0c46 0xd5c1d2889080af)) (q (w 0x1cd43dc41cf869e 0x81e0c9818f1122 0x2652104c2610079 0x1ffc5018d9f028e) (w 0x22441048187028f 0x18b4604421584c2 0x17245f1810f1b8e 0x82401584511c26)))))) (q (q (q (q (q (w 0x64410a87b88057 0x984448802b0fba 0x60c00b87b88057 0x234c33387dd002a) (w 0x29cc225410f919a 0x37044ca8b150092 0x7400b8d0505fe 0x234c333810f0ffe)) (q (w 0x233400a82b3045e 0x826358810f8056 0x110421984731c9d 0x208c4f98dc7073a) (w 0x234433585991146 0x233431188d31636 0x212c14780d90056 0xc244ad8307049e))) (q (q (w 0xd3c31782090716 0x4bc0504215821e 0xe2c151821516c2 0x133a050c10f069e) (w 0x232c17888d309a6 0x18b431486230152 0x1ffc0c187dd0cd6 0x166415180d90142)) (q (w 0xac466824f1096 0x256c46883070f72 0x43c1a7838b0612 0x28612a8e5f0412) (w 0x6440c381470f71 0x2a60508891007a 0x43e1c384230dad 0x141c4258375066e)))) (q (q (q (w 0x1841b8414792b6 0x29d44ca80bb028e 0x212c03e85e719fa 0x2c546148d2d17c6) (w 0xac6fc8e1316c2 0x284448803d01d6 0x224470b80a90fba 0x4bc70b402b8142)) (q (w 0x284448803d0056 0x52015c0a90fba 0x6c097803d13b6 0x186074817f02f6) (w 0x541a98c7316d5 0x1024466866b003a 0x37b446884ff17e6 0x54c25484a3078e))) (q (q (w 0x1ffc0c688910143 0x186015879500c2 0x209412b80571199 0x1e541c587350616) (w 0x15e00a88b50056 0xd44412830b0065 0x5144628057039e 0x19c00d89db002a)) (q (w 0x3a456b817f02f6 0x64c0c288910ffe 0xac3ca80610fba 0x4bc6418b608037) (w 0x2094335833a8067 0xbec02bc8d1003a 0x54022838b0d4e 0x22440c487ff0066))))) (q (q (q (q (w 0x1ee40c787dd032a 0x18601587950036 0x1841b582fb1b45 0xcc00a8cfd02fe) (w 0x62444887dd0ffe 0x6c3dc8195031e 0x6e0158795000a 0x172427e839908d5)) (q (w 0x12c0238089003a 0x234c4ca86671b86 0x63c3ee8363174e 0xac3ca89db0f72) (w 0x7bc12e88cd0036 0x1f7405087b880c3 0x1843ff81850312 0x5a030c02b0f2a))) (q (q (w 0x1ee454984a903aa 0x1f740c2818f0ffe 0x1e54030836b01aa 0xbd402b40178056) (w 0x5c1c586a705f6 0x4bc63a817a802f 0x63c0c487dd0ffe 0xc3c18487b91306)) (q (w 0x5c00a802b0f2a 0xa2202bc38b03da 0x6c50189950282 0x2fc1444061802a) (w 0x1f7435e8335051a 0x260c03087ff030a 0xac3ca8b11104a 0x7b400b80150036)))) (q (q (q (w 0x40a02bc0570716 0x1af43ff817b01a6 0x81c3dc87dd0312 0x1e541c58057060e) (w 0x5c00a801b0056 0x22d42558e4480af 0x504466817d0112 0x280c4ca825d13ea)) (q (w 0x6140c787ff0f72 0xd543ee882511a6 0x15c1a981cf06a2 0x1e5400b801501b2) (w 0x374200ac01b0056 0x2f5a00bcd89191e 0x5ec4ca8ded0216 0x1f743ff86bd1406))) (q (q (w 0x6540c9818d0f72 0x6c00a803d1122 0x1e1a00ac02b0f2a 0xa84637401b8146) (w 0xf656084408057 0x15e4333842316d9 0x186284853880af 0x3052050c0b119c1)) (q (w 0x18b4494851103ce 0x2a62d189488147 0x2172058ca211019 0x5205dc17701b2) (w 0x3560bf80d381f6 0x1222074c08d0da5 0xf0c61b41038bb2 0x51e216842f0217))))))))) (q (q (q (q (q (q (q (q (w 0x10b4217810b09fd 0x125c39581d48217 0x2cac07541cf89fe 0x28e31480a283cf) (w 0x73e21981cf1199 0x2912103cdbd0039 0x57421c420999ee 0xd3c353421581d6)) (q (w 0x97e6538db0845f 0xf42b64277996e 0xa0624c8014807b 0x3f466385b7185d) (w 0xa265c48426850b 0xa862fe82710899 0xa9e3bf82e90f41 0x1e0a113c2270d4d))) (q (q (w 0x22aa154c77f0316 0xace1c783930ace 0x72a15dc5fb015d 0xfc2d742c58702) (w 0xb1e27984fe807f 0x89a166c0750839 0x91c5ba42278c46 0x158c07f8014859f)) (q (w 0xb966308c6485b3 0x52176c3750075 0xbb421e42f181fa 0x15f435242fd81d6) (w 0x1413f8dac8607 0x10aa13fc2f105b2 0x10dc20d42d9923a 0xc163ac85c885e3)))) (q (q (q (w 0xc260b282c50ab9 0x1443448aff0029 0x5fc0608029198a 0x272c04982ad1326) (w 0xab406c430b8396 0x26cc0138ab4861f 0x26ca199c17707da 0x264c0bf8053004e)) (q (w 0x269219cc09302ee 0x264c0a78b5906b6 0x15455083e907c2 0x31e412183390482) (w 0xdcc01d824f0126 0x24c59189928673 0x24c59283388677 0x14fc1f188888673))) (q (q (w 0x16c429e85351102 0x297c0148a9d0866 0x904384817f0ae6 0x53c4d9833307de) (w 0x132402983f110fe 0x134c19d8993022a 0x94463c88850672 0xdcc01d865f0caa)) (q (w 0xc3c0bb83d30126 0xab46f781cb0616 0x90406c88428483 0x9060bb82ad06fe) (w 0x4f45f48ad502fd 0x5dc42188410282 0x3f4425430b8396 0x2e0c3ac8cea8667))))) (q (q (q (q (w 0xccc420433994da 0x72c424830b02f6 0xc944d9430b8482 0x5dc6d1804b0d4e) (w 0xb440bf82ff17e2 0xc9632a801d05fe 0x2964577852d1331 0x6cc15c81010056)) (q (w 0xb940968053136e 0x1a9c289887b1366 0x5dc5f8832501f2 0xc9632a801d05fe) (w 0x89c43d89e71365 0x740bb80f901e6 0xc940bd83250caa 0x72c18580bb05da))) (q (q (w 0x90405d430b8482 0x14452283d08483 0x3e407e8bd51326 0x72c049817f0126) (w 0x22d207cc2410616 0x90407c887b109e 0x3e60bb81cb0616 0x90c4af822f0039)) (q (w 0xe0c32a8849038e 0x8be07c816502ba 0x9060ae82c91069 0x744409804b0671) (w 0x745858c7f0aa6 0x30412086230c52 0x5740f483830caa 0xb2411780f902ca)))) (q (q (q (w 0x74426c40c1804e 0x745858c7f03d6 0x3043148335069e 0x7a41c186550c46) (w 0xb2c07c816502ba 0xb241c583290592 0x30607c816502ba 0x5940ae8655040d)) (q (w 0x9fc00e41eb81f2 0x3e40b2815d0caa 0x81c06081ea840f 0x81e15c86a68183) (w 0x28ec0f580c31a72 0x57432a801d0182 0x97a061c0f902ca 0x57400e81e905fe))) (q (q (w 0x35320f5ca3b0caa 0x71c0f5822f8486 0x30451d81770186 0x2dbc07c816502ba) (w 0x3e2060c0f902ca 0x195400e40c381de 0x3e40b2815d0186 0x5940ae80c3044e)) (q (w 0x71c11740ef81f2 0x36e416982d1053e 0x3bc51d801d05fe 0x5740f480c10186) (w 0x5dc32a80f902ca 0xbfc0e882768183 0x2d9c35340c3803a 0x7417f80c301df)))))) (q (q (q (q (q (w 0x7417f80ee8187 0x8fc2f68c7881df 0xbfc06180ef1b62 0x17ac63c40c3803a) (w 0x34246de8db1047e 0xbfc12482430186 0xff421740c3803a 0x87c35340ef8862)) (q (w 0x9c00e81e514a2 0x14b4630842e81f3 0x296400e86a70056 0x3e601380f90366) (w 0x2ff20f4c02716c9 0x7360f482ff039a 0xf3429680a71939 0x9c0d98a590056))) (q (q (w 0x7407c81cd0d4e 0x96c10f8a5081f3 0x73435380f903d3 0x2d9a07cc01d004e) (w 0x96c12a86a71a12 0x73600e8dbd05fe 0x7ae32084d31a2d 0x232c57b84330b91)) (q (w 0x7ac3b68a5f119a 0xdbc24b88d3092e 0x189430d85e90bae 0x2d9c15c821f03e2) (w 0x7343538bfd066e 0x3e600e82ff01f2 0x7940e6c21f16e9 0xb4416986a7053a)))) (q (q (q (w 0x3e607c801d05fe 0x32720f5c1e517f9 0xa740e6422f888e 0x22d20e6c6a704b6) (w 0x7406180f9092e 0x1c9c0f486a68187 0x3e645e86671186 0x1294015852d045d)) (q (w 0x93c35381e90252 0x36f417f82d1004e 0x36f4168802701f2 0x376a015c0c305fe) (w 0x95407cc91b0cd6 0x4a60ea825b0e4e 0x30c09481cd0055 0xac0e381ea8057))) (q (q (w 0x7c42f441c785f6 0xbec0d981c71b02 0xc140df88bc838f 0x30c0e389b70942) (w 0x1faa0dfc2fb0366 0x18740fa41c7831e 0x18746c041cd85f6 0x6241d941e983d6)) (q (w 0x7540e681e883d7 0x30c0d982fb037e 0x11409341bf8056 0x13f439581d2839b) (w 0x188430e85ef0b6a 0x74e4e087270c3e 0x754393891b06c2 0x19ac51681d283d3))))) (q (q (q (q (w 0x30c18b81d503d2 0xbfc0f341d3837e 0x7d60c787e683d3 0x12a43e1879d008a) (w 0xac06181e91236 0x2ff20f4c1d3037e 0x74c17f81bf0056 0x7443938d80845f)) (q (w 0x3602120c61d05fe 0x90406e800914a2 0x6fc11782430c3a 0x20fa004c1d305fe) (w 0x1fb206ec2ff03ce 0x374022822f831e 0x243d184a90f92 0x6fc0e981e90cce))) (q (q (w 0x2dd2004c0c30056 0xbfc6de820703ce 0xbd415c838a8057 0x376332883e8187) (w 0x95c06181bf9bb6 0x2dd2015c0090056 0x746de80c304ae 0x16e2015c0090056)) (q (w 0x13d4519840b0a5a 0x294404a804513e6 0x13fc0a3802316ca 0xac12b84451766) (w 0xae004825d0012 0x317427f8c111385 0x240158095888a 0x95c393895e8057)))) (q (q (q (w 0x74e015800904ba 0x740f4c6651181 0x40412b895e840f 0x230c103825d0d4e) (w 0x944015800903a6 0x188c0ea40098012 0x24113802b803a 0x74e11380088203)) (q (w 0x3761a780dd1cd5 0x257a103c1bf0636 0x95c1038727012a 0x404004801d04ba) (w 0x3dc246400983a6 0x1fe2080c3b108ce 0x4de1ec87d7026e 0xcb20e9c39b184d))) (q (q (w 0x4a407542278282 0x2a61bf80a88253 0xbc2120c5a50599 0xd5406e425f8b2e) (w 0x9de66080c081bb 0x32213fc5f70995 0xe5c02e40c9888a 0xa7e0bb848680bb)) (q (w 0x40a164c59b1335 0x165c01f41038bea 0x81e10380ea807f 0x7a165c667099d) (w 0x20c216401f8cd6 0x167449042cd888e 0x37606e80ea85a7 0xb2213fc66b04fd))))))) (q (q (q (q (q (q (w 0x199408142c98bfe 0x15e2c980568207 0x7a165c5930595 0x2aec3fa401f8b32) (w 0x336c67b894285e3 0xc161a18cbc85ff 0x20c41c48ccb136d 0xc2e00e81d504ba)) (q (w 0xe2c17a8257037d 0x974185831b83aa 0x138426f839d09ca 0x18bc00e84e303aa) (w 0x7427181d504a2 0x303c468430b8c56 0xc9600e81d50616 0x19941858c0f11a5))) (q (q (w 0xc2e00e81d5064a 0x1e720e7c3bb039d 0xc2a192c7a10cd6 0x199446f430b8c42) (w 0x19943d0432991ba 0x984094432d8f46 0xcb439386c08667 0xccc004848500de)) (q (w 0x3e219cc25704ba 0x1c9c20a82490486 0xce419281d500de 0x7400486550666) (w 0x2224332888a8667 0x81433287ea8673 0x5ca102c329023e 0xb4406d81b90d06)))) (q (q (q (w 0x242d283330186 0x121454980b105ea 0x6fc18d829d0caa 0x9741038339040a) (w 0x30e185801d04ae 0x30c13081650569 0x2c471c8a1e8187 0x740df82f50186)) (q (w 0x4ca061c25704ba 0x10cc35684ff0e0a 0x2074099c29f12c2 0x188c6a6861f023e) (w 0x30c3938acf118e 0x121412e83330616 0x22061c00904ae 0x2b3c24283330266))) (q (q (w 0x97418580c3008a 0x6fc00e420784ae 0x30c022861f05a3 0x58217ac25d04ae) (w 0x2641b18161808e 0x5ec00e8021037e 0x269c5498ba702fa 0x20741038115024a)) (q (w 0x242078d4d05ea 0x2b3c242822904c2 0x97418580c3008a 0x188c168420784ae) (w 0x95c0618045040e 0xae015804584ba 0x30e3f5866b0fcd 0xc941d98207830a))))) (q (q (q (q (w 0x75430e81cc85a3 0x22220e6c045003a 0x234217ac8850cd6 0xeca18dc2fb1c72) (w 0xc94335831b030a 0x11409481cd0186 0x734168431b803a 0x73600e80450252)) (q (w 0xc6c0e68e391199 0xdea0e6c04505f6 0x90c245829f0c3e 0x1c9c17a81cd01f2) (w 0x4a41ca81d5039e 0xccc022802b003a 0x52004c0090616 0x26004801d892e))) (q (q (w 0x9a2015c15d16de 0x1240b1404582be 0x1092094c1510296 0x7220a5c5f905d2) (w 0x41c161415183e2 0x57e0f28b92820f 0x2032022c1290089 0x2cd4406412985e2)) (q (w 0x342c2614163900a 0x7361b18b108393 0x262a0b1c2d902c5 0x222a0e7c15d0012) (w 0xb4652487d50696 0xb32167c24d059d 0xb664f984470d2e 0x26c2178c49513a1)))) (q (q (q (w 0x16217dc143027e 0x242c4bb40598b3e 0xb43ff430b88fa 0x297c12c83868637) (w 0x1d943b686df0846 0x2f8c55b42598ede 0x4ec30b85d48667 0x40428683270506)) (q (w 0x1e9a09dc28308ce 0x1fc3c181950932 0xc9e27b80b080ff 0x2409d807f0ff1) (w 0x1fc24b89f680ff 0x242c217407f8c4a 0x1fc24b89130762 0xcee57a802c80ff))) (q (q (w 0x85203fc7ff00fe 0x12c403f827313c2 0x270c40784d31012 0x9ce3fc8c8f0f96) (w 0x1ffa1a1c54f0615 0x323c00482690932 0x43e075810e869b 0xf621a8cd650615)) (q (w 0x167c20a83ff1232 0xe143e5834b021e 0x72c64789c3101e 0x111456c812915fa) (w 0x9cc1a889c30c4a 0xd5e1a684b5070a 0x4a432085d71c19 0x85408789e105ae)))))) (q (q (q (q (q (w 0x9cc1a88357148e 0x72c1c286690696 0x1f2c4e1880f09a6 0x189425a834d191e) (w 0x167c1288414821f 0x1c1425c42158396 0x108c21c81c90eca 0x1fdc1a282151a16)) (q (w 0x72c19383510c52 0x203c33e880109a6 0xd3464787cb1386 0x43c3fc84b50b76) (w 0x7266438d7a821f 0x98c33384230eca 0x43c40484b100fe 0x203c26981cb0c4a))) (q (q (w 0x43e64787cb1386 0x201c165801d1511 0x264440584d30396 0x203c404834d021e) (w 0x9c411542159386 0x1fbc4068d7d0457 0x323c3e5867d1002 0xd34087880b0fea)) (q (w 0x85610a89c3101e 0x2a2405889910c1d 0x30cc3b5891d069a 0xd0c40684d31016) (w 0x270c4078215021e 0xc9e1a78d8a84e7 0x4a616b81290716 0x28a1a8c59f1339)))) (q (q (q (w 0x108c3aa860d0a7a 0xe2c128841506a2 0x1fe4094880d0396 0x4a413983370696) (w 0x2c4544822b0fee 0x264410a8343101a 0xd343fa810f1016 0x270c407867d1002)) (q (w 0x2742087cc8f0f96 0x10542d181030aee 0x3634260421584a2 0x72c1288215082a) (w 0x203c087880509a6 0x202c40689c30162 0x16540b142158fea 0xba413482151012))) (q (q (w 0xaec64781cb0f4e 0x2c4406810f100a 0x1fd440589c31512 0x18344cf87f882c7) (w 0x80c3aa83370696 0x72c2ca853f0846 0x362a10ac2bb1016 0x1fe2139c3270e6a)) (q (w 0x2024094827317ea 0x8ac3fb8163042a 0x19f440084d30fea 0x201464787cb101e) (w 0x2a24058880d021e 0xf1a094c80b1386 0x1654404826900ba 0x243fc834b0406))))) (q (q (q (q (w 0x134c0e5880d0252 0x323c3e589c3101e 0x1fbc08788051016 0x4a433e831a8253) (w 0x2ecc67489d082c7 0x1fbc0878163088a 0x58e3128128821f 0x134c0b182630391)) (q (w 0x108c3b28c8f0f96 0x203c40486670962 0x43c03f81cb1386 0x2adc00a407f8252) (w 0x4a630b864c821f 0x58e1e585b70ab5 0x20ec458857b11ed 0x145429f85430a82))) (q (q (w 0x5720e4c5b10b5e 0xf5c20841cb8602 0x95412b8324842b 0x73600481cc84c7) (w 0x1f9c3f584830fc5 0xaee560856684e7 0x36201cc0390b5d 0xec4521431b8012)) (q (w 0x16542cc87e3082a 0x6600c8522864f 0xbbc3e980090fad 0x159a177c7a505d2) (w 0x14921a1c3f507f2 0xb20f0c1e303c2 0xabc3be434d937e 0x108c17384bf0dae)))) (q (q (q (w 0xabe19f81ff0562 0x2ec2158cc8f09fd 0xbdc5e7435188c6 0x1041d186e286af) (w 0xefc22c845705a6 0x140c68f841d0686 0x1bdc1eb82150fe2 0x10f438584411582)) (q (w 0x127470584c28083 0x1e3c00b80d08687 0x63400b877e86cb 0x12421b2c3650316) (w 0x320c54c436b87da 0x24448436f8262 0xdd6092840486e3 0xdde2cc81a5193d))) (q (q (w 0x9a207fc0ff15c1 0xf1a1bcc0090932 0x36ea1becce1081a 0xd9a1c0c53303e6) (w 0x18ac3ef42918522 0xbbc24c87dc86cf 0x17642fa866b0c1e 0x123c3ac89be8707)) (q (w 0x1f6c3ee80c5818a 0xe0c3aa84230b2e 0x1f9433585a704e6 0x1fac2ec85f50596) (w 0x18ec67f84fe84e7 0x19ac211873909a6 0x1f7c26a8c8a8597 0x107c305862b05d6)))))))) (q (q (q (q (q (q (w 0xb2c02b863f0fca 0x1d943aa87d90f9a 0x1764139866b0846 0xd9a165c7eb0bea) (w 0x15e464587e509aa 0xb742d787d90f9a 0x13fc219841f0c16 0x108c3aa873909a6)) (q (w 0x1f4c2fa85d90cd6 0x9cc16587d70012 0x31a419342738fd6 0xb2e2cb87db0b4e) (w 0x1f5413884650b85 0x140416587d30c5a 0x19ac24c8c5905de 0x165c3ed87eb0bea))) (q (q (w 0x1f942ca87e30b4e 0x176413987dd0b26 0xeb427f42738fd6 0x2a40388df68597) (w 0x1c66f481ff12c2 0xb7607d80f50ec1 0xbae2fe8627015d 0xbbe2fe8625015d)) (q (w 0x4ae096812b0ec1 0x331c0f8828506d9 0xa1607d8c2f19b6 0xab44ae8c9718a9) (w 0xb74142802d181e 0x17f4057801502fe 0x17e415682eb12ba 0xc9e0168c0e850b)))) (q (q (q (w 0x5fc16e805315fe 0x25742fc82eb02fa 0xab400a85fd015e 0xdb630e8a7c86cf) (w 0xab42fe80af169e 0x2afc1b6438387ae 0xe0c396870b1a3e 0x4ac0298aff1182)) (q (w 0x5fc08a80fb05ba 0x14041b388fd02fa 0x17f40578015050a 0xab41758a1912ba) (w 0x4ae2fc82ef11ee 0xa162fe861d015d 0x22416e8c9b0ec1 0x4ac1938367811e))) (q (q (w 0x542fe80af12ba 0xdb615682eb0bf2 0x2b2413a86291111 0x12341cf841d0dea) (w 0x105416e876108ce 0x196c040807d00ee 0x23041eb80670cae 0x2bc4ae812b06ce)) (q (w 0xbbc47b80150bfa 0xa1453e82eb1432 0x17e41b688fd055a 0x1e8421b803e84eb) (w 0xdb447e857904ea 0x23041eb828514fa 0x23dc095806706ce 0x25741758a1905de))))) (q (q (q (q (w 0x542fc864f101a 0x4ae2fe80af055a 0x125c1b64275803a 0x63444e4285802a) (w 0xbae12982510f42 0xa142fc801d101a 0x242c273834c85df 0x29742b683d3181e)) (q (w 0x258435689a91592 0x98441887a100d6 0x187453e82af142a 0xab400a86570c9e) (w 0x23dc2808285101a 0x74373865b082a 0xc542fe80af0a16 0x52157c2ef0bf2))) (q (q (w 0x11f417f42ef981e 0x2bc1778627005a 0xab400a82af0bfa 0x17e400e880d05d6) (w 0x9c64440af850a 0x9e66b8cdb0a8e 0x30da077c0ef0739 0xec4214823b124a)) (q (w 0xabe4858285805a 0xab4057801d12b9 0x3be1d880ee815f 0xbae1ad835f001d) (w 0x9401480cd1835 0x3360e8809b0772 0x103c06681cb0aa9 0x52066c5110182)))) (q (q (q (w 0x72e06c802b109e 0x5217fc43315a1 0xac0e5895500d2 0x1a442541cb8076) (w 0x72c17681810056 0x72e5c780ba80d3 0x1a41a6c009154d 0x19c11f806086cf)) (q (w 0x1cd41808d0086db 0x312a1c1c0090716 0x2f9c3b684571916 0x19542ec8c330be2) (w 0x10dc0bb88791032 0x125c44443858182 0xe0c19b8015070a 0x31e4442878d051e))) (q (q (w 0x1f547258251049e 0x2c940bf89b3025a 0x1894443817d022a 0xd9c18d81770056) (w 0xac06a84ad00d2 0xe0e3798a8681ab 0xac1ccc3010029 0x3d40728e2c8747)) (q (w 0x27cc1c2811502f6 0xbac14787d51c96 0x90c19b88851a9a 0xe8c1c582510492) (w 0x1e34060840f1112 0x245dd8625110e 0x5dc06a802b0102 0x12b403483670636)))))) (q (w 0xfba06ac01d0c66 0x1c0c5ac8e4b1786 0x9dc57b80670e72 0x93c6a6878d086e) (w 0xac25682490486 0x220c1eb836700d2 0x356060817701aa 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,14499438098204019736582),(4,1581239),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(10,214),(11,16174522521),(12,487303957775044286252062520018199237984328),(13,7711446172624418381967),(14,249),(15,4464621029225822404655),(19,69823804979453883109982376),(21,1294399),(22,1094496220117393614),(23,12214722614),(25,102815008792711),(26,1982578),(28,2596428236965737206653307413037112),(29,12885426239),(30,316948317427501617192095957034),(31,38689795678261537472593934),(32,95791751161135959993888264363005722800511444966457358),(34,4462669912695872074098568789655698),(39,1117021362663121002),(43,37783285817038243526852668),(44,38689980141187128122269722),(46,1117025214175879373),(48,827014072463315092195213172750),(49,66498447197157976588845200),(50,475424290009662509040782098496),(52,1572927),(56,33069842127296783900039132347040072639563205697554),(57,475425499119963077405293461568),(63,121509457936414),(74,16980517071),(77,1040455772025577647),(80,16979796113),(81,8560329684531908362414),(82,37783101309046414865981457),(84,1360143716006092842),(87,132499137585207),(88,1135043456143466526),(89,85772108693569),(92,14765711505),(93,12214329398),(94,87421241958547),(96,639039),(97,1117024659453255708),(98,129208120172751),(100,1117025214511374543),(102,599233709697832062657223712831),(103,8671010164368872169677),(104,864774695634067473),(105,10671546503),(106,6863017526478450155583),(107,8634058125027579117706),(108,12550848575),(110,9150436343705391923329),(116,118209245339783),(117,1572993),(119,8523364152535823220878),(124,9150666023438097121409),(127,968389382498607239),(128,8966158069548157690003),(129,37783396492997436956704830),(130,1094498969097773234),(131,767558489956267402556780888089),(132,7932964730244871307328),(133,13960339598),(135,204),(136,11142617107333032230926),(139,7084247865269100265536),(140,14765686929),(147,9335169527058481447069),(148,9335174027361385939129),(149,136347428249630),(153,32342123337929554871402510),(154,1058472920455184591),(155,105563720745104),(156,118208171483271),(157,8966171580347039801491),(163,121509995208846),(164,6369256027706776000641441565368346),(165,38690090862212005377794073),(166,132506990739668),(168,127008761045161),(170,15827788350986566361114),(171,7600842272124739649670),(172,747786514375157185347024445454),(174,12886196287),(175,12282306710),(176,465519862226156918735029526667),(177,128108541386920),(182,11693407055853687609605208276125465695437935886367),(183,1040455771153162409),(184,11621944196484043194382),(185,10551816850382935736334),(187,516155),(188,1116998272919207993),(192,105565331505198),(203,80273610948643),(206,2028404386284037923462673126735878),(207,29922832695026112912244742),(208,16980246733),(209,94018043199622),(210,1661898639163637822),(211,124804368777350),(212,14905419600110310195234),(213,92918531571846),(214,95117554827398),(215,99515601338502),(216,64986847178252377344000064),(219,968372336846889098),(223,9298276004824792498305),(226,1085494518219399370),(227,1116978477548118033),(228,500936854921891544670908528438899238141996),(229,102266796621887),(230,9335169500119573962904),(231,12483543103),(233,132506923630797),(234,138555110064257),(235,8523413684433464967302),(236,131957100494959),(237,7084391984856363483200),(238,113812742332555),(240,108203214782563297027104809),(243,12349448321),(244,1117005965943611470),(245,9150666011340582363153),(250,1080949679992283153),(256,102266997989527),(257,37783396492997435882717244),(258,76171477202652687275352091),(259,9150666010241070784529),(260,8523413676186657964167),(261,1058448728514674830),(263,837765199746654367),(264,128654538793098),(265,1053944578930204810),(266,100949364703452945466384398),(272,9187564043226314096814),(273,1080994214375129232),(274,66498447057536491931697290),(275,842260551895662620),(277,37783396492986988307603485),(279,1134992876326035473),(280,8929264587446643253417),(281,7932942212247070113857),(284,8929174493463661822102),(285,70730683838633239379574991),(288,12322780866295170981919),(300,7727915008215518991832804810539068),(303,12322933991431280402446),(305,1116998822070853648),(308,105563720745112),(313,74959156763271189135605788),(314,7986405406),(318,7121285481799808606351),(319,544997684231520312),(320,153),(322,8966158072847431033040),(323,1089973376620331187),(324,316948317427298931567753478166),(325,1089973376486105234),(326,869289846375661716),(328,4505254168113135039341533031769144145050140706),(329,968376734893449369),(335,32342123342444150420529166),(336,38689869474233485082574874),(339,9150269686871960772624),(340,711652313672458256),(341,117570471175457090184601610),(343,1094501717876883671),(344,13960282269),(345,1630431715351429187),(346,86871888822416),(347,33798608172834583449822855482210674324014432059426),(348,103916131229862),(349,15680227917992938979402),(354,10603716663),(355,16980246685),(356,108203104088588605979025455),(357,14765645977),(358,113813010768017),(359,132503232209071),(360,1135009371148263485),(361,13355924648408021327914),(364,9298140911678505844881),(366,9150553421901131235448),(370,16980582607),(371,38689980141187678482087983),(374,12885418031),(375,1974492),(376,9150670557827942768848),(377,2028399433919380983149711151349784),(378,1117024661466521658),(381,8080538682834816122944),(382,1927646201550585903),(383,132498466873425),(384,118209916428351),(385,18777556488058128429460754557214982154),(386,114852675792886373519155245),(388,316948317427267393174611607566),(389,132506722214088),(391,12549873719),(395,1117024662808698958),(397,12953542719),(398,1414163272303001642),(399,1414163272303001626),(400,1414163272302936090),(401,1414162721943142426),(402,1117024658647949328),(403,1094507215233671374),(404,1135043460169998426),(405,6936818046562083356826),(406,1135043455203942416),(408,8080642278820653785222),(409,14429692049),(412,1135043458022514746),(413,133605495595214),(416,1085497268072161446),(417,174244180207770985161403851521226193559578),(419,123617277192009961460531234),(420,1116971880478679065),(422,12953436223),(424,1094495120403849351),(427,58035265461062774004326464),(428,9150427321111833264248),(434,1085473073849827359),(435,1425471),(436,864795044787683484),(437,1058459725174530187),(438,827014072463355642735814639695),(439,120407194837127),(440,14362796096),(442,12765556771658043711519),(443,38689980168233466911506479),(444,118209782202524),(445,1117024664687747178),(446,10268844173),(448,9150666051479267647654),(449,12359895052267089944593),(458,1117024663614005338),(460,12416442431),(467,1468229558448218118),(468,118208171556999),(471,614091105900292572028834799814),(473,1117024659587473438),(474,1117024664419311718),(476,8523413693231168536710),(478,614090802156015483349516877968),(482,109416162059945487457017935),(483,1671321),(484,76473708761179823164465352),(494,5387097863744825860121),(495,1089973376687399081),(498,986403780873633931),(499,136355683680375),(501,64986515114354248252702858),(503,1558296054712582170),(507,1040432681274720431),(509,1558296054712647754),(514,1558295504352788506),(520,12322920481182758551566),(521,9335169526511208947920),(522,11677450286),(524,12322920481182758551622),(525,12322920481182758518798),(526,12322920480632667160590),(527,4612231017211600814136),(528,316948317427298932117844934678),(529,1860057022767939646),(531,1945625415687979070),(533,1891582220159533118),(540,1873567821650051134),(542,1927611017178497086),(544,1909596618669015102),(553,7708172398800220013494626989596701),(557,1089990971020664967),(559,38690238400125353480118301),(560,7637740263871517638790),(565,66498742214450520209424524),(567,272379151024434571454303518762),(568,14832820381),(572,37783285803524145908678718),(573,316948317648898581472310083646),(577,544999334170386494),(581,12483674158),(585,12952510521),(589,16711868620),(597,37783285803524144230809617),(601,3947873480190233624590),(603,1117025214175830224),(604,63145347830456800377835441619514777626),(605,503678053003407286058384147794367854493723),(606,4612217505313005895742),(608,576517380843626510),(609,38689980154698477364133914),(610,133055739748507),(611,38689869474234035106930714),(621,38690090871219207451164728),(628,126457662529583),(635,136905371951218),(636,864770297587556377),(642,194620672491619),(648,16242262243),(654,8523364136589682958480),(659,14430118033),(667,14430101702),(684,127006881923177),(695,14698094737),(706,936862535235526815),(730,139104597278908),(740,16711811229),(755,131955220668463),(756,1139547611231748280),(761,11437499272096421175318),(770,940873120095347696467414843449),(824,14351864145614343323654),(826,14315123789751604543522),(827,14942159955973048975366),(829,15089887040847405711394),(830,14832853192),(834,3547451),(835,1693423836756623461),(836,8486322025257252274310),(837,8633913992245169733770),(842,1116992773615968284),(846,3187043),(847,7084337941660231131200),(850,247605539200129040543652315146),(852,163425616307353245215308726278),(853,98416962224275),(858,3547439),(864,810742502202146832),(865,134702188298408),(866,3547447),(867,21270102388880153671922322583323131918),(868,100616455315603),(869,1116971880478400537),(873,118208171458695),(874,80273610948675),(883,9150639005139001606187),(884,14942313105852063088706),(885,15052993570294320398402),(891,3481935),(892,3514703),(895,80273610948709),(896,61147023406922231373257586619848187938),(897,3383643),(898,3416411),(901,3514715),(903,1044962122311065775),(906,1035908187906162790),(912,3449191),(913,3481959),(914,2941275),(917,16980353239),(920,6899902026121131114550),(922,106115490029721),(923,1080944184179867760),(930,3383667),(931,3416435),(932,3449203),(937,702641815480746012),(940,14228791503),(941,118209782210714),(944,1116972981198831736),(945,1053922586415644778),(948,968361341193633816),(953,120409073901718),(958,1441220604597854264),(981,684627416971264024),(982,8043618173089699971210),(1016,316948317316753594907674402878),(1025,810742502202212376),(1038,1053941280395296874),(1040,927821796849270862),(1043,981864992377716826),(1046,114363102478407),(1048,1135039612953878729),(1049,1080950782457741424),(1050,106115422945461),(1055,1135006073687965820),(1063,7932942225442484772927),(1156,13208400242012188368963),(1157,1810641),(1158,13208413754460270772294),(1162,2941231),(1166,3449209),(1167,9297843626821280489496),(1172,127558852501670),(1178,3383611),(1179,118208171548814),(1183,9150666051479267770566),(1186,1819518574713471015),(1190,100617260548135),(1191,136355080093864),(1192,98967590600871),(1197,136353804632183),(1200,1360145915297783822),(1203,932354533937168400),(1204,968374535870169230),(1215,837771247731761298),(1217,12080996520),(1218,132506990739663),(1219,1040449725315334286),(1220,559606930624056423382736355374),(1221,102266796490815),(1222,118208171557017),(1223,8929043885775195013239),(1233,3449143),(1235,810742502202261534),(1236,3416379),(1239,1134987379708313724),(1240,864771402066083904),(1241,837749804301860922),(1242,1135011022429913244),(1243,9298028310144627409052),(1247,1040449725382910154),(1249,16980353224),(1256,9150670557827942711496),(1257,8486326530506415587462),(1260,819735405792378934),(1263,1040432131183337622),(1264,3416445),(1266,932341340804661275),(1269,113812004135051),(1270,819739253143093302),(1271,9150639029324163661929),(1273,138553096478876),(1274,12215066743),(1275,1116992773750186014),(1278,96217939001483),(1279,7933045820878834753671),(1282,1139535513248047272),(1284,7084265876919165763648),(1285,824241204979908742),(1286,842260551895662682),(1288,819734300642762777),(1292,1117012566570098778),(1293,120410952949907),(1303,113813212225695),(1304,74962256293718160435437736),(1305,954877484105007302),(1313,1044962120432017583),(1314,1040432130981970062),(1317,927847088032440384),(1327,3481969),(1331,8855491099955487432747),(1337,120407194738827),(1338,2040012),(1339,118210050646163),(1340,1116971880478384153),(1342,1135043457754038391),(1347,13577380161131920351249),(1349,3088755),(1350,139101174407321),(1363,12215238719),(1366,1094477526070509718),(1368,117661570228383),(1370,113810125013127),(1371,1761484),(1374,111829992263922432835280951),(1376,3481963),(1378,1117024661198004336),(1380,3416427),(1382,11142477495744583819302),(1389,14020088508102268911676),(1390,981870490875461722),(1394,7084252354570109820987),(1396,14430118095),(1398,1116998273120706712),(1399,131953543463056),(1400,75264524642109965081100456),(1402,14832853207),(1403,1657393389933256784),(1404,515043509754858294182025461899),(1407,1040449725315760270),(1409,936862535503962271),(1411,869296994879168658),(1416,9150454358654328406168),(1417,16174973137),(1418,87421510361227),(1421,136353804820632),(1423,136905573728361),(1426,10671513742),(1430,1802441),(1440,14765629585),(1446,9298244509318241820880),(1447,13356005721448725102666),(1450,1134993977985957913),(1451,1040449725517127830),(1452,106115221594269),(1456,102815008792718),(1463,12215107647),(1464,118209782210702),(1466,98968060395688),(1484,8965982360984378499136),(1493,916182623360171380288575553618),(1494,2454431560583041301546289728946210),(1497,1745104),(1499,1121528814205984976),(1501,6863008546769201127487),(1504,76473708761179823231574216),(1505,10671472667),(1510,1022435325195247754),(1511,864790096045736000),(1527,127008761258150),(1529,16175038676),(1533,10671472663),(1534,8855306451275415355536),(1535,12953518141),(1543,16175038679),(1545,136355684073591),(1546,8560329705972183711912),(1547,9298244509318174605513),(1548,8929061901822569136274),(1549,8929264565456209174663),(1550,7121294492848293650486),(1559,1044962122311327951),(1561,14020088512500852293692),(1563,14832722120),(1567,9187564043225576104141),(1568,1058460275534569670),(1571,16309338339),(1574,9187564043226314367183),(1576,133055538421906),(1578,1117024664487215302),(1579,12215181455),(1583,9298212957725321977899),(1586,16980582608),(1588,16644964585),(1598,6715331001493094449206),(1605,2535600816102142132265419658395682),(1607,14832697501),(1610,111830250545372059864416338),(1611,13826056343),(1620,309519165923766777377276010522),(1626,98416425255046),(1628,6863008549519725232191),(1629,968387731083485319),(1633,1040432681274695830),(1634,788210208669253766),(1636,8043748777478558138458),(1641,127007486189734),(1642,8633913996085943459883),(1643,1040455773166624934),(1644,911162559152498566571435581543),(1648,14765203601),(1650,11437499272096421175334),(1654,1044962121573064870),(1657,13060772240176380764199),(1661,15385116045458291703858),(1664,963870386017198219),(1679,12765628834750780792858),(1680,927828394320977935),(1684,815247750492995727),(1686,102815008792726),(1691,106114953109639),(1693,837755296490397713),(1694,842253403929231450),(1695,12322906976431257542726),(1698,981886985562701887),(1699,120407194804371),(1701,716156463526002742),(1704,118208171581587),(1706,112712559599764),(1707,118210117738644),(1708,788217355763310608),(1710,7932924197847889428614),(1711,968374537145409671),(1712,9187532497135450030186),(1713,91282533493058972573622286),(1715,136355549880488),(1721,8892398125847945208020),(1724,96217938968721),(1728,8929061902373466046630),(1729,76473561182725833286451372),(1730,1035926881885814886),(1731,7121294485151041167390),(1735,8929219545404263325846),(1738,1085473625283657782),(1739,869294795721416758),(1741,14765711567),(1745,101167351849095),(1748,127008760996006),(1750,1121483178768482438),(1753,601696894284332867983982583872),(1755,127008761110697),(1757,9150666051479267508390),(1762,96217939026059),(1763,1117010369292337304),(1773,1116991675178483832),(1778,128656685785135),(1789,117570471193471488694116358),(1791,932347937874485393),(1794,96217939001489),(1796,87421711687819),(1797,247607957310063223079140941863),(1798,1121530463808970936),(1808,136902151209141),(1809,16711393425),(1813,9150512881256066572303),(1825,846779545692618803)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2242575 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd9c06a82511109 0xac1cc817700d2 0x1a400480d901ab 0x65407287c684ef) (w 0x234043876102f6 0x16640d2870081cb 0x14ac6b98574834b 0x334c5198c370616)) (q (w 0x11145d984ff0c62 0x56e151815a85d7 0xd9e21980670821 0x35a085c4450215) (w 0x2f0206bc43100aa 0x76c3ad4385872e 0x12c08b41db8012 0x74415c815a822f))) (q (q (w 0xdb20adc04707ee 0x165c21b8a870a7a 0x56c5e782471132 0x297c37b84530fae) (w 0x1a444d4870513c2 0x224c09281730d1a 0xd430f862b113e 0x1e4447878f0c4a)) (q (w 0x1a7c4d887f90116 0x18b443b803b01d6 0x19c1fb81ed01b6 0x244ef8a45022e) (w 0x56e07b8890822f 0x45e4ef8009022e 0x74408b820d00c9 0x357c44841178012)))) (q (q (q (w 0x1eca08bc009022e 0x32d4078807909f2 0x34a460c8da30ff2 0x7445ba82790536) (w 0x243168625022e 0x2d5c28e809686db 0x804003800b0196 0x6d41228d810516)) (q (w 0x45c0e88a4506da 0x32e316862507be 0x260c13c81b11831 0x241ef80cb041a) (w 0x189408b862d03a2 0x32e004884506e2 0x211208bccd71121 0x36b20d8c009047a))) (q (q (w 0x45c0e883b912d2 0x21140e880cb0a22 0x8f600580050012 0x25a407880d10ff1) (w 0x94c3c781170772 0x14460c823d1b76 0x6c434580050016 0x32c28881d10462)) (q (w 0x3c61978009108a 0x2bb2039c00900e5 0x2410981ad01ce 0x25a40c487f88363) (w 0x1e3c08b87b30772 0x260c129804d05ee 0x5bc03983810362 0x3c44ef83f70052))))) (q (q (q (q (w 0x74406585110136 0x13e2109c009108a 0xbe44c14085810a 0x144407883f702de) (w 0x5be00488450196 0x5bc0d880510425 0x277c1fb802900e6 0x144404d81d101e2)) (q (w 0xa600488450196 0xee43fc836506f1 0x824522808b010e 0x14440a88dbb04a6) (w 0x21140e880290196 0x56c0d740518012 0x36ec1238bcf00a2 0x1444104815103a2))) (q (q (w 0x2442280290196 0x1ecc04287f880a3 0x3dc07380f30772 0x97a039c1d10012) (w 0x223c3c780858706 0x1cc4d8808b00f2 0xab402886011312 0x1c3c29e851b01d6)) (q (w 0x1444104809b073e 0xa452280670196 0x223a028c009108a 0x22643c78085022e) (w 0xa6c5e782cf048a 0x19c0288cc313be 0xe7c0148a4502a2 0x1444387809b0a7a)))) (q (q (q (w 0x32c42281d101d6 0x4ec44840298012 0x2114048808b1362 0x14601480cb0012) (w 0x91c00682f701a1 0x1e3c3fc8097001b 0x36ca039c0090042 0xa6c16740858012)) (q (w 0x1440f9807313be 0x21140e88029010a 0x93400640738012 0x1cc5218025012e) (w 0x74401480850ff2 0x243c78051108a 0xfdc13d82ce801b 0xa4422800d00e7))) (q (q (w 0x189c449400d8012 0x15e401f8b99010b 0x225c075861d113e 0x3444c84371132) (w 0xa40658051111e 0x212006c0090f1e 0x97c37a8ac905a6 0xec4448403f873e)) (q (w 0x1404521803f111e 0x22641328db703e2 0x1e3c01480cb112e 0x34522821d03ee) (w 0x224201fc009108a 0x303a028c05515fe 0x14444880858676 0xa40068a45007e)))))) (q (q (q (q (q (w 0x9ec0328009108a 0x87401f824d179e 0x21140e8800d148a 0x223a006c0090052) (w 0x7b41ab403f80da 0xec401f40658012 0x7c407e8a430ff2 0x1fe201fc00902be)) (q (w 0x14407e888f00da 0x2f3c13d89df07d6 0x291410e8371007e 0x7443c7800d00ce) (w 0x360148009108a 0x189c57f833b0089 0x18a403c8a4500aa 0xae407e80f7179a))) (q (q (w 0xe04151806513be 0x9ec1fb82f903a2 0x9141258bcf0052 0x34004884504a6) (w 0x1fe2006c0091122 0x5840be402989f2 0x1edc2cb87c2807f 0x1efa022c7591626)) (q (w 0x16742cd87b7038a 0x16e40e984010f82 0x167c11f841480a3 0x310428887c119ae) (w 0x1ec202ac3b101de 0x1ecc19f80658c5a 0x167420a87c104a2 0x274402a87b70b4a)))) (q (q (q (w 0x1d5c4f0863d0aee 0x1804028853d0c16 0x11455b84950cca 0x33c3df4051891e) (w 0x165c2ca87c10f6e 0x11402887c30b26 0x120a022c48f156e 0x1463e3861f123e)) (q (w 0x14402ac6250069 0x2adc1f089bf0f7e 0x1463db80c1092e 0x123c3db8759096d) (w 0x33643e14079892e 0x1994211873900f2 0x166c060861d0f92 0x1f1c3df85f70f82))) (q (q (w 0x20b44864079892e 0x30433584410e46 0x17dc24787b70eb2 0x2eb2048c4970f8e) (w 0x18fc2b48295042e 0x1d543b28ac10c16 0x11ec211844108ea 0x1764332841f0206)) (q (w 0xf244e887c90aee 0x166c1f987b50f52 0x1efc28187c70bee 0x8641df81c8812f) (w 0x6401e890d0ace 0xf4c39c87231582 0x108c22085dd0bb6 0x19ac29f84830122))))) (q (q (q (q (w 0xd428180970f86 0x1efc2cd85f700f2 0x125c3e384950f7a 0x1d640608ab707e6) (w 0x663e0848f0f6e 0x641d884951465 0x663db848f0eb2 0x6406480510f85)) (q (w 0x123c24b87b70eb2 0x14631587ba8033 0x1f242ec848304ee 0x18943e380350c3e) (w 0xbc203cc4970f7e 0x1e43e18b130b12 0x1e62478ab7092e 0x108c4f080451865))) (q (q (w 0x176430587550eae 0x199413b80350bea 0x19f43e487bb055e 0x14f460784d31386) (w 0x1f1c55b849503a6 0x1eca022c079092e 0x1a745d540918716 0x86c645867508ae)) (q (w 0x24204bc5d90bea 0x40c26a86eb068e 0x1ea419b8295012e 0x1d2416b87bd0f6a) (w 0x78c33585f50856 0x1ba414840918a96 0x18fc26a85831916 0x1ed43d480910c82)))) (q (q (q (w 0x108c3b285d90f7a 0x19ac2fa842b0e92 0x182c028854b03c6 0x176420f84230eaa) (w 0x2adc1f980350bea 0x19ac03c851b0ac2 0x1f0c2cb84970f8e 0x1163128019008a)) (q (w 0x116022861f0f91 0x116022817700c9 0x18bc3e482770f75 0x1460bb87b10c46) (w 0x1e9a032c1190efd 0x1e6033824102fe 0x5fc3bf806d0f4d 0x10543878179049e))) (q (q (w 0x325c363806700f2 0x182c29e8531073e 0x108c22087550dee 0x176420f866507ae) (w 0x14443e487bb0bea 0x18a4311862f006a 0x167420784970f8e 0x14400c80450f82)) (q (w 0x1f0c2bb814c80f3 0x182c02b863f0a7a 0x246313803480af 0x1f1c24780570bb2) (w 0x108c3b28755092e 0x1143e0859d00a2 0x12ac3e140578032 0x1e94199877f17e6))))))) (q (q (q (q (q (q (w 0x642478057068a 0x1ec402880450f82 0x15e24a867d00f2 0x1f1c02b85f50121) (w 0x18843e44057892e 0x25a02bc057012f 0x125c3e380570cca 0xe7c37b8d3e80af)) (q (w 0x19ac21b893f0882 0x19404bc59d0b4e 0x14442fa8c0f0f86 0x1f1c247861d006a) (w 0x15c3dd8051092e 0x270c02287c10032 0xd141014065892a 0xa143d280350197))) (q (q (w 0x2c4c60784d3191e 0x125c3e3848f092a 0x6402287c10b3a 0x15c03c87b100a2) (w 0xf12067c0650f92 0x167422080971582 0x181401c40978cca 0x1ebc006833f04b2)) (q (w 0x29421b80970bf2 0x117c3d283330efe 0x199406787c30af2 0x1eec1eb80650f92) (w 0x125403c87b100ae 0x1f042ce84970f8e 0x360288019008a 0x1dfc313802d1681)))) (q (q (q (w 0x103c55b8479086e 0x17dc02280190f82 0x1efc24b87c70a7e 0x18743e44039801a) (w 0xe602887c30072 0x120c2ec86230f91 0x125c3e387c300a2 0x343df8039006a)) (q (w 0x15f40fd856880af 0x24341d086eb0cf6 0xa5c0f085db1582 0x136c24184410e42) (w 0x15c3d881770856 0x14fc01c80350a06 0x1ed43d487c30cd6 0x167455b83f30f7a))) (q (q (w 0x17dc00c80450f82 0x125c3e3800d0f7e 0xcfc23a86408073 0x9c413682f3175a) (w 0x182c18281e10b86 0x1d543b287210e92 0x1764211842b08f6 0xe143e48665083e)) (q (w 0x1ed43d480350a06 0x1efc2fb83f30f7a 0x21202bc1770f8e 0x2c4c3d88057081e) (w 0x16740068039091e 0x2adc02287c10032 0x342094057892e 0x123c01c8b13092e))))) (q (q (q (q (w 0x140c1eb82ba80cb 0xd43dd84410aee 0x18a4317805113a2 0x1f043df85f70b3a) (w 0x12543e387c90cca 0xe4589800d0032 0x1940228057091e 0x311c082400d892e)) (q (w 0xe63b4817a8033 0x5b2022c6290069 0x1c2028c59f03fe 0x1ad4560827104de) (w 0x167c213844100a2 0x1e2c036886280a3 0x19600483bc80af 0x5cc092862111ad))) (q (q (w 0x319404a837a80db 0x1ac45d879b088e 0x187401a406b80ea 0x193c62f82b700e3) (w 0x1a343a381c30c02 0x19d46fd822d02e6 0x7040cd81f90376 0x7fc45588e31c16)) (q (w 0x195420a831519aa 0x13da03ac0eb0012 0x199c31a8a670b86 0x26a43a3831f00ea) (w 0x37ec28281730d1a 0x193c33d86750e36 0x6ec11681f90336 0x238c70581c30382)))) (q (q (q (w 0xc5466a81ff1156 0x3ac0048655082a 0x1e63958c0e80eb 0x199462f8085802a) (w 0x23cc114801d0dce 0x33e04288f2812f 0x95c40e8d611069 0x23e433288f704ba)) (q (w 0x3ac4798097019e 0x1d616d8074812f 0x24436827100e1 0x23e407586231106) (w 0xafa067c0970cce 0x268c06782c300ea 0x1ac06f806d0d1e 0x21b411486550c9e))) (q (q (w 0x23e431188830012 0x25c2d3837b0cce 0x125c558406b81d6 0x41c672406d8a72) (w 0x268c13886550c9e 0x23a46b181c30d5e 0x17a4037803500da 0x96c0f281f10f36)) (q (w 0x79c1c5835d103a 0xb9445d800910da 0x199c47c85a706f6 0x13f4094406d81d6) (w 0x35841b082550446 0x1ac403806d061a 0x188c44182290f82 0x169c1bd8c6501d6)))))) (q (q (q (q (q (w 0x12a404b866711f2 0x1ae04b85a706f6 0x1ac0ff808505e9 0x71a035c623003a) (w 0x984196822f0cca 0x75455b8c0f09e2 0x3ac24b8499001a 0x230a035c01500d6)) (q (w 0x19ac439406d83d2 0x1d6075800910de 0x25e3e486650f8d 0x2c7c05489150591) (w 0xe2c14d8b74819f 0x346075825d04ae 0x39e43a866510e5 0x25fa077c49703a9))) (q (q (w 0x3c600482010d56 0x344077c0ef0029 0x1874710828681e7 0x98a07bc0eb0012) (w 0x2fc07c828d040e 0x2c1c14d81ed018e 0x2407b83b30716 0x188c07980d101d6)) (q (w 0x188c07840bf81e6 0x3cc07580bf0716 0x38342e58510817f 0x187414340c78442) (w 0x2407780d186aa 0x3c605f829d01d6 0x39e075800901cd 0x13dc06380cf1b09)))) (q (q (q (w 0x36540df881d0d86 0x241c4821f04ba 0xa74035822901d6 0x342063c0f1017e) (w 0xa7407580c70012 0x199447740bf817e 0x140eb40c791e2 0x107419a839f0422)) (q (w 0x194468f83d7022a 0x23da067c0eb0012 0x33a068c8f90cca 0x1ab435987050df2) (w 0x9c036806f046a 0x16dc27f8dc709a6 0x195432888310146 0xe2c068832d0012))) (q (q (w 0x6fc39a806b04c2 0x18bc19486290a22 0x3ac12b825d01ba 0x9e00e80bf0452) (w 0x1b41cf8445075d 0x2b2439082d30a52 0x2a428186ad0d5e 0xca401380c70386)) (q (w 0x193c314862f006a 0x344073806b0ca2 0x2d3427f4027803a 0x52051c445129e) (w 0xb4c2818035064e 0x138408740bf895a 0x2fc19482ef019f 0x1ab456480a300da))))) (q (q (q (q (w 0x1ac12e80c70152 0x7406880eb01ce 0xca41028d1e8147 0xbbc269867d191e) (w 0x1bc11a86ad0e0a 0xcb403586550ca2 0xce406880eb04c2 0x28c418801d004e)) (q (w 0xc1c5ff84b2817f 0x8ec58d820500ce 0xe7433e8c8f028e 0x1b42228bb309fe) (w 0xce40518831017e 0x740df80d1004e 0x214075825d04ae 0x21613080ea804f))) (q (q (w 0x2b243a384bb0645 0x28e328864f1352 0xc9400a80a10019 0x740618183030a) (w 0x36a41da40bf804e 0x268c16181b90386 0x45406d83230d9a 0x193c033817d02fe)) (q (w 0x16ec288806b0caa 0x1c431182f504e2 0x346013801d00ea 0x1ac32a865102e1) (w 0x18841ca40d181a2 0xecc0688323023e 0x9c403580c3017e 0x1d4038862305ea)))) (q (q (q (w 0x6cc0938027003a 0x1c42dd801d01d6 0x28c35680a8817f 0xe541da82710a06) (w 0x188c3108c1505ea 0x1ac11480eb0012 0x16ec288837b00ea 0x9c00e8d6700e2)) (q (w 0xd7407c406b817e 0x3ba051c0eb06c2 0x152013c02700d6 0xe2c1a7833904e2) (w 0x193c16182c105ae 0x39c07580270caa 0x2ada035c9a3003a 0x75402ecc0f00ba))) (q (q (w 0x83c17581568153 0x1894316862b08b6 0x5fc00a8c570152 0x24357806b01b6) (w 0x2c40da80270452 0x754130832d0312 0x1ae00e809701d6 0x19c037810b00d9)) (q (w 0x984196806b046e 0x75407586550ca2 0x19ac3e1406b803a 0x2a630f802680df) (w 0x323c117406b80d6 0xcb404b86650682 0x70c06381b9003a 0xbbc042801d01ce)))))))) (q (q (q (q (q (q (q (w 0x2fe2c4810e8163 0x2a403580270162 0x2fe05f80268163 0x25c2db82b1038d) (w 0x70c0638551003a 0x74042832d01ce 0x19dc05b831e812f 0x7e40fe86350352)) (q (w 0x1d1c11a85c70b86 0x1bec37a86b50d0a 0x18432a86510c9e 0xce413886510a02) (w 0x2460a80e7006a 0x6ec0cc81b9051e 0x239c45889050382 0x39c0e180c70c4a))) (q (q (w 0x1b421980eb0452 0x25c2dc84451c56 0x2fc042806b0152 0x18b4058801d004e) (w 0x187c0ea4061804e 0x18600e8061004e 0xc4405481e7037d 0x74075800900c2)) (q (w 0x7412e81d480c3 0x1f1a030c0eb00c2 0x187c030406b80de 0x2c0a013c281004e) (w 0xf4c1eb83170eb2 0x18632a8027082a 0x36c0bd8d8f0029 0xfbc38686c50be6)))) (q (q (q (w 0x13cc061811f00c2 0x360c2da84d309de 0x1d41c582d7054a 0xbd4121824901f2) (w 0xd430f837b0c46 0x94431083950c3a 0x3ac32a8027082a 0x3e4546806b03d6)) (q (w 0x924121824f064a 0x1954013841504a2 0x58a030c01d01d6 0x34dc17284970772) (w 0x191427f861b12a2 0x281405183890c92 0x9c20a82510492 0x1841ae83610caa))) (q (q (w 0x944075406181d6 0x9c20a806103aa 0xd62013c01d0caa 0x1e840728061811a) (w 0x1d8413e889d0102 0x186046808700c2 0x222a035c28104d1 0x1b60bb8d4501aa)) (q (w 0xaa40ca818d0f4d 0x1d619f832080df 0x17f4138822d0511 0x216013837f0542) (w 0x29f465484d71431 0x2b143e9885d14e6 0x1cc44ec861d009e 0x3ec31282610666))))) (q (q (q (q (w 0x2c940bf878b022a 0x256c09589f702fa 0x118c01a404f8012 0x28e2dd8510812f) (w 0x183a054c027070d 0x9c30840b1804e 0x2fe013860a816f 0x18fa061c0270c85)) (q (w 0x9c32040c7804e 0x356141803481a3 0xd206ec0270841 0x9c21140e5955a) (w 0x3ae013842681cf 0x10e2077c0270855 0x9c21e40f1804e 0x3de013844081e7))) (q (q (w 0x306a07cc0270fe1 0x16ec26241038b76 0x41e013847a820b 0xb9a085c0270971) (w 0x9c3434117804e 0x4a601384c0824f 0x263a09dc0270985 0x9c263414d8b76)) (q (w 0x56e2dd8c1282a3 0x116a0afc02709b5 0x16ec11c41618b76 0x5b62dd823082c7) (w 0xd20b7c5bb07cd 0x9c0ac402d805a 0x5c601382a082b3 0xc2201ec0270079)))) (q (q (q (w 0x16ec6284173804e 0x4060808034830b 0x1620d4c33b0069 0x9c0a54059804e) (w 0x6c601383428297 0x102066c5bb0199 0x9c0d24041804e 0x6ce0138376834b)) (q (w 0xd20dac3510069 0x6401a407380e6 0x9e01380508033 0xea01ac04f0069) (w 0x85469e404f86e6 0x1cdc07984370df2 0x17e400887631042 0x36453b89d903b2))) (q (q (w 0x19c043809300c2 0x24074817d1c0a 0x14624b82510c5a 0x9dc26b815501e5) (w 0x188c4d740618b3a 0x89c08a85fd00c2 0x1d8c50680090e62 0x50423088210c5a)) (q (w 0x114028813d01d2 0x184505814c80a3 0x188c66289af02ea 0x20845068227022a) (w 0x6bc230862d0ec6 0x50407481ad0356 0x13fa09ec045027a 0x347c269817d06ce)))))) (q (q (q (q (q (w 0x35620a6c3d70b3a 0x1eac02889b1032a 0x4f40be80e90526 0xb7c0de82bc82ab) (w 0x16fc01e86a50d52 0x3442bf85df0b7a 0x47408d80c301f2 0x5543a9834b09ae)) (q (w 0x8a431189af029a 0x1b544d8813d062a 0x1be407387650dfe 0x3bc4d180f30e16) (w 0xf5c028804f0b3a 0x34f407484611042 0x1d8a028c04501d2 0x29dc07480510c5a))) (q (q (w 0x3e62fe804480a3 0x35744ec405180a2 0x27f4074805114ee 0x42c1904051827a) (w 0x42e08f84d7068a 0x14043820d0d11 0x4762d985328237 0x4f632f859f0829)) (q (w 0x73a061c9e10185 0x9c402c414d8602 0xb5c5ff817882ab 0x21cc43a841f0406) (w 0x51e0ba8146837b 0xcdc1a5838b10bd 0x21d420f820305ae 0x134c24b88730e56)))) (q (q (q (w 0x1e2a0bac7d3005e 0x340dfc18f1682 0x5d43e98ab70932 0x28420bac0150176) (w 0x5e41c5835b1b2e 0x107c16b82810f5e 0x1fd40ba802f0c02 0x7443941c596de)) (q (w 0xccc50841c5838a 0x1fd40ba87af002a 0x1be410a8866838f 0x188443680570866) (w 0xb2c16380f313da 0x2ec30f80a113ea 0x71443a84f3038e 0x15e0ba802f0fea))) (q (q (w 0x7161ce840908d5 0x1204680801b0449 0x5ec0e2839b091e 0x139459684ff02fa) (w 0x123c00a401b8262 0x5fc0b08014838f 0xa0400d8c7d01a6 0x71c0e2805702ea)) (q (w 0x5d402b8b2d09fe 0x17240de40578502 0x15c269890b09e6 0x5d405d802f0502) (w 0x34e5a0810e80af 0x1eba0bac05700e1 0x71e0c781bd8502 0x1ce402a8af710d9))))) (q (q (q (q (w 0x10cc43789f501ce 0x2fcc01780570f5e 0x21d405d81bf09fe 0x6fe3e9839b02ea) (w 0x1e2c0c783c70f5d 0x34e0df87d301a6 0xb6402b802d0029 0x6fe0ba80d309c2)) (q (w 0x29c0d2816f0069 0x13d42398bb30866 0x21d405d8861102a 0x2740b280d302ea) (w 0xa3c130886f037e 0x21cc12788411b2e 0x6fc53a80d3019e 0xd40e3878a806b))) (q (q (w 0x60c0de40358fa6 0xd601a87f50fa6 0x27643a80550291 0x33e07386d70151) (w 0xb5c05d802f13ea 0x6443d788750696 0x1f4c01a885f02ea 0x454398809c81a7)) (q (w 0x35e40bd86851082 0x15c4fa810d01d6 0x1e2c05d8031005e 0x1fd40c887af0326) (w 0x1f4c01a885f030e 0x2f4089403182ea 0x1dc03e8d4b13b2 0x64c3c581910f5e)))) (q (q (q (w 0xd442f81870fea 0x27601880d30fa6 0x274485837d0155 0x1ebc3c58ce10062) (w 0xd442f81910326 0x15443640318fa6 0xc41998014806b 0x1df4022885c813b)) (q (w 0x256a05ec17510ea 0x7c25e886b19da 0x21cc0ba88750176 0x134c06186ac81a7) (w 0x10cc04f84ff12c2 0x15e4052886301a6 0x210401a817510ea 0xd4c0f2824910ba))) (q (q (w 0x2c446348337183a 0x3654437803100ae 0x2743c5819510be 0xd600e82810f5e) (w 0x2d641518d55021d 0xd601a803106b6 0x5e407386d70179 0xccc711895b005e)) (q (w 0xd442f81950f16 0xa043d780310176 0x11c46cd402f80ae 0xd6272802c8063) (w 0x17f42cc808502e5 0x19d40dd823680af 0x2162cc816b0556 0x170a04ec3190469))))))) (q (q (q (q (q (q (w 0x45c0fc8505128a 0x19dc38c809d063a 0x5a409081c30382 0x15c06e82c30246) (w 0x1a1436286b504e2 0x1664077874901d6 0x33cc2e140578bfa 0x1c6414a829919ca)) (q (w 0x7e40fe8677010a 0x59c02c815102e2 0x1d2402b80e301c2 0x3ac07786b50d8a) (w 0x15e13885fd0b32 0x22443ad814502c1 0x86010802301ca 0x3da02cc1b51121))) (q (q (w 0x224c10a86f704ea 0x59402a889700b2 0x21142d280670076 0x1f43c784370d3e) (w 0x6ca02cc85f1412 0x225402c85fd0ab2 0x19c01d885f0252 0x1a7c4228023004a)) (q (w 0x282403e878f086e 0x76c44840218042 0x4440dc8928804b 0x3ac0d986b50a7a) (w 0x10dc42285a50076 0x217c0b282750f1e 0x844d88077004a 0xee0338a090d3e)))) (q (q (q (w 0x217c01d81291129 0x1a7c4228021004a 0x1843b1402180ce 0xee3a480ee804b) (w 0x26ca02cc70501e1 0x227a030c13f0286 0x3c2042c2d115ca 0x2762c98adb13c2)) (q (w 0x21da05dc6f701ed 0x2fca042c08505a2 0x2f61cd8397191e 0x3252061cbfb0581) (w 0x114069c3910726 0xf43a481ff10f2 0xdfc1c9838f01de 0x386114813d0bf2))) (q (q (w 0x22cc0708251108d 0x94457840e18c46 0x97415680450146 0x38607088b10ac2) (w 0x122c09e81ff0079 0x21e40bb8393071e 0x21e4057825101c7 0x27c20c40e181c2)) (q (w 0xe3407986f9083a 0x1674070804f071e 0x2bc07c8878813f 0x94c3c8809f015f) (w 0x22c417180c2813f 0x8b42198577176e 0x106415987fb00ce 0x1b145648241083a))))) (q (q (q (q (w 0x3ac078803d0df2 0xe4c1c7838d05fa 0x1674027888d0ac2 0x38404f82ad0302) (w 0x1e4204fc8a1015e 0x126a057c7fb031a 0x17e445888a3187e 0x34c54580b68187)) (q (w 0x313429e88b105c6 0x188c45988a3185e 0x27c06180e1111a 0x2de2b080450146) (w 0x223424c818b0f69 0x38645180e101cb 0x3843fd84450b09 0x2dc07188a30762))) (q (q (w 0x2af204fc09f0186 0x90205bc3910726 0xdd205dc5a50176 0x2ea061c391071e) (w 0x22aa05dc38f071a 0x3e604f80e180aa 0xfec2698c0f1145 0x1d34385862b114a)) (q (w 0x22ac1c8838f016e 0x3e607c85fd013e 0x3e4086c62d10f1 0x1fea04fc09f1156) (w 0x3e6061840513ca 0x36c450862b114a 0x1c2c07885f30b42 0x1d3c3a687470d8a)))) (q (q (q (w 0x17fc1c8838f016e 0x43404f80551152 0xe441c780f8821f 0x14a439180f681f3) (w 0x211c2d181118386 0xe4c1c6810f0227 0x43e04f88a90bfe 0x2232090c49f1145)) (q (w 0x4843da412384a2 0x48c17182e11162 0xe4c1c68113021e 0x43e04f88a90bfe) (w 0x43e08781770219 0x148c20c82ff0acd 0x3dc39086f71582 0xe4c1c7838d01de))) (q (q (w 0x17fc128804f0b36 0x43c455809f1152 0x148c29e8984809f 0x15dc1c680ef0e42) (w 0x17fc07b8ac10ace 0x22ac2cd83930182 0xe3c04f88a9021e 0x442027c04f1142)) (q (w 0x166c027884706fe 0x22a42ff810f1156 0x13e1c9838d013e 0x62c3c880a10f69) (w 0x188c459409f831a 0x3dc56080a1969e 0xe4c1c780450bfa 0x13c456859906fe)))))) (q (q (q (q (q (w 0xe4c2ec8106821f 0x18b445541078722 0x2da087c847021e 0x16641bf803b8076) (w 0x21e402788ad108e 0x125c45140b7821e 0x17e4089c8b10223 0x38c05b80e08243)) (q (w 0x30a05bc10f0242 0x21e404888a500b2 0x22b44548595008a 0x16620780c1009e) (w 0x3e408d80f50da9 0x3cc01e870b1156 0x21e40fb8091114a 0x24c0288cbb0d12))) (q (q (w 0xe4c1c780590ff6 0x22a42ca80b7055a 0x103c060804f115a 0xc0c01e40599146) (w 0x9ac31688ab0566 0x2b0429185c70a86 0x3bc07b87210e92 0xe4c1c7838d062a)) (q (w 0x8a41c88001114e 0x13c4568595016e 0x21e2000c40f0182 0x30402c80010076) (w 0x22b44548595081e 0x5dc01d4001809e 0x16a402a82b28077 0x1bdc56085230832)))) (q (q (q (w 0xe3407780f70e42 0x44508393071e 0x22a42ca803b02ee 0xf643c804f115a) (w 0x19c2d4820b0565 0x14a420e84190372 0x1c8437b8ac10a46 0xe3c1c680ef01ee)) (q (w 0x22a42ca80b70726 0x4450804f115a 0x2dc02882c5007a 0x21e2000c8a3007a) (w 0x228a01ec177061e 0x315202cc001018a 0xec402c80a3092e 0x6000804f1146))) (q (q (w 0x2b041c980a11155 0xec43c803d01ee 0x22b400088a10b2e 0x21e4316838f009e) (w 0x445085970076 0x1fea000c04f115a 0xe3c06184051786 0x402a403b8722)) (q (w 0x2d3c03888b280b3 0x22ac2c980f71582 0xe4c1c7800100b2 0x48401e804f115a) (w 0x1f6441882b08003 0xe4c1c7846f09ae 0x24445288b30722 0x4f40ff80551156))))) (q (q (q (q (w 0x21e402a88ab108e 0xac43ec403d808a 0x24d438189e10216 0xb5c05486d70db2) (w 0x21e419f803d00e6 0x244468045182e 0x22cc13b800110c2 0x1544558091114a)) (q (w 0x2c4c24788a2807b 0xec4451403d807a 0x1c401e404f9142 0x16603c88a2807b) (w 0xf4088805d1145 0x21845b888a2807b 0xdac06b405d8002 0x243445483b1148a))) (q (q (w 0x1fec06187090e46 0xe4c1c6808b00ba 0x244452800110c2 0x11443c803d115a) (w 0x7445888a31142 0x3f406187fa80e7 0x22a439689870e16 0x38c0ff85f70ada)) (q (w 0x44308393071e 0x244452804510f2 0x7445888a31142 0xf445688470b32) (w 0x22a4219801e8117 0x22ac1f68aff085a 0x11443c81770116 0x7445888a31142)))) (q (q (q (w 0xf44568073108e 0x22403d80ae803f 0x2184004888d003e 0x39200fc8a10002) (w 0x228c00088610012 0x35408089d280e7 0x3f4049808f0daa 0x443080730ff6)) (q (w 0x1ce00f88a31142 0x22a420287251219 0x3f44b48987022a 0xe441c9838f071a) (w 0xf4456800110c2 0x228c4508091114a 0x1ee039801d1162 0xec44c38bcd18a9))) (q (q (w 0x1c24391890d1152 0x1cc03d87fb0186 0x228c00e88b1003e 0x21841c9838d1142) (w 0x22b404888a50002 0x760228879007a 0x291445981f700e9 0x494004888d00e2)) (q (w 0x904423870d0d0a 0x229406187090dee 0x7402288790122 0x4430838f071a) (w 0x22a44868112803f 0x30c3848723003e 0x2444528393071a 0xf4456804510f2))))))))) (q (q (q (q (q (q (q (w 0x7c02e87fa803f 0x5ec07e88a2803f 0x1fec1c88405022a 0x107437a87050186) (w 0x742cb801f00ce 0xe3c1c6803d115a 0x11443c8091114a 0x3c200ec00110c2)) (q (w 0x741c8839319f6 0xf648589be803f 0xb540bf81b91599 0x223404f87fb01fa) (w 0x4430800905da 0x1ce24b88b080bb 0x1ad402e88b3020e 0x7400f80eb04ce))) (q (q (w 0x4430800905da 0x7424b88b10bea 0x228a02ec8471146 0x22ac4508445026a) (w 0x16642cf85a5115a 0x2ada02ec84700ba 0x16e42bb82b303a6 0x24340394075888a)) (q (w 0x242429e8075115a 0x3c40778ac90e42 0x241768393071a 0x22a42d1801d0bf6) (w 0x4430884700ba 0x14a407e894c80e7 0x2ec13387210ff6 0xe4c1c6801f01de)))) (q (q (q (w 0x742fd800905da 0x211c02e88a90b46 0x1cc450800110c2 0x164456401f9146) (w 0x41c39088b3121a 0x17d41c9838d01de 0x3244514059803a 0x168445688ab1142)) (q (w 0x17645485950b36 0x57443c884f1145 0x22a402e805902ee 0x7c00088610012) (w 0x43406640599162 0x74004817702ba 0x1760008861003e 0x26c083859d009d))) (q (q (w 0x188c45580a31166 0x7445885f50c5a 0x17400f800110c2 0x1b2436a404f80b2) (w 0xec3fd8087011a 0x7c00088610186 0x17d4069874d0e16 0x14f405f403b803a)) (q (w 0x229431580a30e1e 0x34c3a287550076 0x74400e85f50bb2 0xee0008861003e) (w 0x3c42ce80951141 0xda2039c8ab0e8e 0xfdc15c8313002e 0x171c2eb82670c9a))))) (q (q (q (q (w 0x28c408e80730b82 0x28c5f7816d1386 0x21e401d88b30c3e 0x1640e8805d009e) (w 0xe441c988b10bea 0x218400f801d0012 0x26ba000c1110002 0x1eca00bc0fb01ea)) (q (w 0x1e8a00ec06f0052 0x203c5aa81890666 0xa60a68014803f 0xee0048251154d) (w 0xae1a680510055 0xe2c1ae82491971 0xd34027c2430012 0x2eea02cc02b029a))) (q (q (w 0x244c589371a8e 0x1dac48e80b080bb 0x22242ec82e9018e 0x18ac4418579092e) (w 0xec442865b066e 0x164445800910ba 0xac1a6805d0f62 0xac0a6838b02ee)) (q (w 0x534027806c8057 0x36401580090396 0x1b2015c0150012 0xc6c01580090122) (w 0x72c014804e8057 0x1a418d80090056 0xae0d08ab68053 0x8d201dc029046d)))) (q (q (q (w 0xa415f404f8052 0x17601482c080b3 0x372034c029083d 0xa4073406d8052) (w 0x1ce01480ea80df 0x3ca03ac02901dd 0x4338407b8052 0xe0008002810f)) (q (w 0x80a045c0290829 0xa425540938052 0x26e01484bc812b 0x9fa04fc0010339) (w 0x438040a18052 0x2a6014815e8147 0x6c2057c0290295 0x402040b18002))) (q (q (w 0x40d240418052 0xa413940b78052 0x401480268177 0x2fe01480ca804f) (w 0x33a04ec0290139 0xa402b40c18052 0x3fc4ff40018002 0x15e0048b068053)) (q (w 0xfa061c5fd02a9 0x1674020403f8016 0x20842cb87368083 0xd7c1ad86c0818b) (w 0x22c0408cc4818f 0x2ba040c8210b4a 0x124c03640c98bb2 0x32e2fe827102a2)))))) (q (q (q (q (q (w 0x2e2066c16100a9 0x146433a40cf8e56 0x7e40fe85c3010e 0x222a043c19b04e2) (w 0x21a064c8890192 0x3240fc81fd033e 0x13c01d81c10376 0xa3c01686b50e92)) (q (w 0x3c27f807300ea 0x96c12a80a70bce 0x125c09580cf04c2 0x53c0338083015a) (w 0x1d8a007c1650f5a 0x18404880c30c56 0x13e08a802f1436 0xbc0278333001d))) (q (q (w 0x3e09c800d0012 0x20c01680a709fd 0x47c1998752809f 0x36c664804f0196) (w 0x1d607a81391366 0x1b417484970ec1 0x1d404885fd04e2 0x20c4d988210b4a)) (q (w 0x5ec0be80db01ea 0x34004802f001e 0x6dc0bd400f8272 0x1cdc110876080eb) (w 0x10404e8c330e2a 0x1bc3b184d70eca 0xd4c2fe862d0ea6 0x1d419a804f066e)))) (q (q (q (w 0x20c4d788210b4a 0x240be862300ce 0x209c0d381970dfe 0x29dc11481a30c5e) (w 0x17f401240418272 0xb6441080450c5a 0x18bc4138623135e 0x89c097811514ee)) (q (w 0xbc00781390082 0x149c57c400f8012 0x2c54067804913e6 0x3e0078e0914e6) (w 0x772012cd3b0f19 0x1f6a020c79312ce 0x1040c787e315fe 0x12c09685a50b46))) (q (q (w 0x125c095404180a6 0x2bbc03889b68093 0x303c24b80650712 0x13e06d80cb0452) (w 0xf400c8759028d 0x104065804f005a 0x14c0bf80db004a 0x454096804b0286)) (q (w 0x3c0068009005e 0x13a005c00b00ae 0x2440d48add023e 0x2240bd8009005e) (w 0x54c012800b02fa 0xa9a00cc00d001e 0x17f4138806d092e 0x54c0c780250032))))) (q (q (q (q (w 0x3c0068009005e 0x66005817b01b6 0xa7c01ec0550fc9 0x71401287df0fb6) (w 0x2cb427f848f0866 0x19c00680910352 0x2c0be80890032 0x125c3f54041801e)) (q (w 0x94138806d05d2 0x12e004802f0bfa 0x13e247847108d5 0x3400c80410096) (w 0x11c0bd80db001e 0x1f6a00cc00b02fa 0x1e4c607818f08e2 0x22400c85a50bce))) (q (q (w 0x3c006800b02fa 0x1f8c22281348017 0x663ed87e70fca 0x37941b780cd0da5) (w 0xc46a885a51042 0x1e4c4b385368083 0x168c0208019031e 0x8a42d28599027a)) (q (w 0x9744df894e8033 0x125424b830b186e 0x1e72020c445181e 0x2843cc404783ea) (w 0x125c4df87a1054e 0x2ba455b84ff07fe 0x1f8c17480a08097 0xffc24b89bf0fd6)))) (q (q (q (w 0x63c5748ab709fe 0xbc02080470096 0x12e007800d0012 0x1fb405280bb0079) (w 0x187c08b87e4807b 0xcdc01e807104e2 0x8a424b812b00ca 0xbc2d387db0f02)) (q (w 0x3c01281650012 0x26d201ec04b001a 0x1e6a029c06515de 0x1c4138861f022e) (w 0x4ac032833700a6 0x169c01e818f092e 0x8a40b28009005e 0xf6006800f004a))) (q (q (w 0xb4029c1610131 0x11c6078af50f5a 0x8a4006804b007a 0x28a01ec00b001e) (w 0x12e44285e50bc6 0xec0cc80b11116 0x2ff40d586d300ce 0x1ad403787390452)) (q (w 0x7f404f405780e6 0x1a1418f813b03f2 0x2064025407580e6 0x6ac00980751116) (w 0x2bc02b831103be 0x19419b8009024e 0x1bc3aa87390452 0x1d2025c1650256))))))) (q (q (q (q (q (q (w 0x239c6ed801303be 0xd7c02587611112 0x45419b836306b6 0x2f421981c500ca) (w 0x2adc23882b10256 0x5942478495092e 0x6401e8d510452 0x34004802f0016)) (q (w 0x8bc3d1400b801e 0x24c26b80ba8027 0x179405b40198c02 0x135426b87cd015e) (w 0x28a01ec5990bf2 0x1543cd404b8f9a 0x17942f1804b031e 0x1ce401e809d01a2))) (q (q (w 0xbc2fc806f0eca 0xf62cc80190012 0x27431689ef0151 0xffc269802d137e) (w 0xf42198ab709fe 0xba42fc8add0032 0x166419b8009005e 0xd4c1aa8013008e)) (q (w 0x2c114860100ca 0x4a00cc00d001e 0xcd419b83530126 0x1346f2806d04ce) (w 0x5f406d84d30c5a 0x55c03c8c0f005a 0x8a400289eb0282 0xbc17485f90c5e)))) (q (q (q (w 0x2640be40058012 0x8a4029403d8752 0x440c782268097 0xf4025817f01f6) (w 0xb43178a770452 0x640028041181e 0x2c317800f001a 0x6653c87ea800b)) (q (w 0x14007800d092e 0x134195803e800b 0xcc018838b0132 0x145b0812f06a6) (w 0x16005800f0452 0x73441f80951039 0x6bc0d580110aea 0x1cdc0d381a31042))) (q (q (w 0x2f420383fd01d2 0x125c55b82b10256 0xc46a88165092a 0x2ea005c2431b8a) (w 0xb4007cadd0456 0x9440098af5008e 0x144012802b09fe 0xbc00584970032)) (q (w 0x2adc517800d0012 0x542019c0050116 0x175c038864d066e 0x17ca01ec1d9015e) (w 0x1b140bd807101b6 0x76401e8073022a 0x59424b812b0c3e 0x63c3f2403d85d2))))) (q (q (q (q (w 0x18ac007403f8f36 0x4c04d803f00aa 0x242c2038047007a 0x28bc01984330892) (w 0x125c55b812b0032 0x24017800b004a 0x22c0288165001a 0x14045824f000a)) (q (w 0x2e12480c6800b 0x355a007c47100c5 0xe2c12486c10546 0x3412181890016) (w 0x2e002824f056a 0x269c1518d55001d 0x3e121838b0492 0x2c00782491b0d))) (q (q (w 0x2e002824f056a 0x1f340048001005d 0x1f52000c0550fc2 0x340c180010c5a) (w 0x6005808b0666 0x125455b807f1681 0x60028001001f 0x2ec01380450fa9)) (q (w 0x1f3401789c3003e 0x1a54005808b0fc2 0x3c0c187e50012 0xccc000800d000a) (w 0x624a80b9092e 0xccc00082611065 0x11c415a4001800a 0x2032007c0050002)))) (q (q (q (w 0xc37640138d96 0x152c0e083a70086 0x2d420d84110142 0x1e4c3ce805900ba) (w 0x62406f81730f0a 0x1ec37c82e90152 0x179c2fc80730d8a 0x20140dc85388007)) (q (w 0x97c050803b073e 0xc3c188090ffa 0x1cc29e86f90d6a 0x179c69080a900f6) (w 0x10cc00982e90bf2 0x3c27f8c0f092e 0x22c00082b50062 0xbc00680050016))) (q (q (w 0x1232000c4990012 0xd2444e4003830a 0x14f40bc85e70152 0x3457a8497181e) (w 0x8c047808b0a72 0x17f40bf807d011a 0xc24c8001005e 0x1600380fb076e)) (q (w 0xc002862f0205 0xe1db80fb000e 0x303c1198021008d 0x5ec016812f001a) (w 0x409c8ab502fe 0x1624c80fb000e 0x224c44b8437053d 0x282443b878f1132)))))) (q (q (q (q (q (w 0x4cc3cd400980ce 0x6543c687930f2e 0x34607808b0012 0x5fc0168067011a) (w 0x1c0008139156a 0x454002849901f6 0x123404b8055000b 0x5ec00180fb076e)) (q (w 0x18ac0b0400381f6 0x5640b18028800f 0x22c011806701f6 0x1ad407d8773011a) (w 0x23c274800700e6 0x125c0ad808d0116 0x1f5a001c1610006 0x1e059878f031e))) (q (q (w 0xe07d800302fd 0x3ec02a800502f5 0xe00180910006 0x9a4002c3330039) (w 0xc004c0010932 0x2e24c801c8007 0x1600084990009 0x4134856f026d)) (q (w 0x2cc4d84005800a 0x2adc57a811907ca 0x6c50d8003091e 0x40bd80ed01fa) (w 0x64424c800c801f 0x50c09882fb0ea6 0x286c0018001001e 0x54416680c4801f)))) (q (q (q (w 0xbc19e81930d82 0x6bc0d681ab181e 0xcc417d80610ea6 0x50c0988105099a) (w 0x286c0018001022a 0xe2009c00f012e 0x286c00187530322 0x263453980b28033)) (q (w 0x29cc3c740198032 0x26c44c6800d031e 0xc00080190fae 0x71415840199436) (w 0x644c684e5165a 0x14007845d0026 0x2ac0f78036800b 0x1e003800c801f))) (q (q (w 0x1264096805f009d 0x4c1ee89b08027 0x46a88499001a 0x126400340138006) (w 0x400340198002 0x640098ab6800f 0x1a401a84fe8027 0x1d4c16380170102)) (q (w 0x42416e81790322 0xc00080f501fa 0x13fa00bc497001a 0x292c05f4019805a) (w 0x21dc3eb889d113e 0x1fb42d280928037 0x6c0c887eb0fb6 0x13fc2698471010a))))) (q (q (q (q (w 0x22c24b80010056 0x3400b8d790032 0x100c00740178932 0xb340018495156e) (w 0x149c24c80170106 0x4a002c013000a 0x16c00740178a4e 0xc24c8495156e)) (q (w 0x4c002801700ee 0x4199806a800b 0x4002800b000a 0x1b419b8e42800b) (w 0x3f401780db0182 0x2e004800502f6 0x3f401781650091 0x24002814102f6))) (q (q (w 0xbc170800a801f 0x2e004817b01fa 0x3c00580211131 0x5ec02680ed001a) (w 0x29dc000814102fa 0x24028808b0bce 0x24dc401400b800a 0x6bc0d581ad032a)) (q (w 0x26c402880110132 0x4002800914ee 0xccc119400d8006 0x2453b89b10932) (w 0x340018001000a 0x2ada005c00b001b 0x5ec0768007017a 0x2c0068141162a)))) (q (q (w 0x1da2003c0050012 0x26c46968dff07ba 0x2453b800713d6 0x2e0018001000a) (w 0x26c400584990465 0xc000800713d6 0x54002800914ee 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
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
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h16 h43 h88 h95 h97 h108 h111 h112 h114 h123 h125 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u24 := (R u88 Z1182 88)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2242575 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3971,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1043,(R u98 Z1937 98),Z3071⟩,⟨⟨Z334,Z4059,Z334,Z334⟩,Z1274,(R u108 (R u98 Z2158 98) 108),Z3335⟩,⟨⟨Z560,Z4165,Z560,Z560⟩,Z1428,Z2488,Z3706⟩,⟨(R (R Z776 u95 95) u111 111),(R u63 Z1572 63),Z2767,Z3896⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3994,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u88 (R u82 Z1114 82) 88),Z1985,(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨(R u88 Z382 88),Z4079,(R u88 Z382 88),(R u88 Z382 88)⟩,(R u82 Z1325 82),(R u112 (R u108 Z2261 108) 112),Z3498⟩,⟨Z630,(R Z1471 u61 61),Z2604,Z3787⟩,⟨(R u82 (R u65 Z859 65) 82),Z1752,(R u63 Z2823 63),Z3916⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4017,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1181 u95 95) u119 119),(R u112 Z2042 112),(R Z3200 u61 61)⟩,⟨⟨(R u65 Z443 65),Z4112,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1366,(R Z2300 u61 61),Z3577⟩,⟨Z658,Z1507,Z2653,Z3830⟩,⟨Z934,(R u98 Z1826 98),(R Z2933 u61 61),Z3935⟩⟩,⟨⟨⟨Z287,Z4036,Z287,Z287⟩,(R u88 Z1228 88),Z2094,(R u63 Z3246 63)⟩,⟨⟨Z524,Z4141,Z524,Z524⟩,Z1400,(R u112 Z2357 112),Z3620⟩,⟨(R Z721 u80 80),Z1541,Z2700,Z3866⟩,⟨(R u18 Z972 18),Z1881,Z2975,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3977,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1063,(R u98 Z1944 98),Z3086⟩,⟨⟨Z341,Z4063,Z341,Z341⟩,Z1285,(R u108 Z2200 108),Z3415⟩,⟨(R Z589 u44 44),Z1433,Z2513,Z3738⟩,⟨(R u16 Z782 16),(R u88 Z1643 88),Z2782,Z3900⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4003,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1129,(R (R Z2005 u111 111) u119 119),(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨(R u88 Z395 88),Z4091,(R u88 Z395 88),(R u88 Z395 88)⟩,(R u82 Z1332 82),(R u112 (R u108 Z2268 108) 112),Z3524⟩,⟨Z638,(R u125 Z1482 125),Z2620,Z3803⟩,⟨(R u18 (R Z900 u2 2) 18),Z1777,Z2871,Z3920⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4022,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u88 Z1213 88),(R u112 Z2051 112),(R u125 Z3213 125)⟩,⟨⟨(R u65 Z450 65),(R Z4118 u43 43),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1375,Z2311,Z3589⟩,⟨Z665,Z1515,Z2657,Z3837⟩,⟨Z950,(R u108 (R u98 Z1836 98) 108),(R u125 Z2943 125),Z3939⟩⟩,⟨⟨⟨Z303,Z4042,Z303,Z303⟩,Z1236,(R Z2111 u97 97),(R u63 Z3268 63)⟩,⟨⟨Z543,Z4153,Z543,Z543⟩,Z1404,Z2364,Z3639⟩,⟨(R u16 Z726 16),Z1547,(R Z2722 u61 61),Z3875⟩,⟨(R u82 Z999 82),Z1892,Z2992,Z3958⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3981,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1072,Z1962,(R Z3096 u44 44)⟩,⟨⟨Z345,(R Z4068 u43 43),Z345,Z345⟩,(R u18 Z1290 18),(R u108 Z2252 108),Z3464⟩,⟨(R u108 Z607 108),Z1444,(R (R Z2539 u97 97) u114 114),Z3756⟩,⟨(R u16 Z789 16),(R u34 (R u1 Z1668 1) 34),(R Z2805 u114 114),Z3904⟩⟩,⟨⟨⟨Z172,Z4008,Z172,Z172⟩,Z1145,(R (R Z2010 u111 111) u119 119),(R u125 Z3175 125)⟩,⟨⟨(R u1 Z420 1),Z4099,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1345,Z2278,Z3540⟩,⟨Z648,(R u125 Z1492 125),(R (R Z2641 u119 119) u123 123),Z3810⟩,⟨(R u82 Z906 82),Z1789,(R Z2884 u24 24),Z3924⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4028,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u88 Z1217 88),(R u112 Z2057 112),(R u63 Z3234 63)⟩,⟨⟨Z486,(R Z4122 u43 43),Z486,Z486⟩,(R (R Z1390 u95 95) u123 123),(R Z2324 u111 111),Z3595⟩,⟨Z670,Z1528,Z2679,Z3849⟩,⟨Z961,(R u98 Z1841 98),(R u125 Z2957 125),Z3943⟩⟩,⟨⟨⟨Z314,Z4047,Z314,Z314⟩,Z1248,(R Z2116 u97 97),Z3317⟩,⟨⟨Z548,Z4157,Z548,Z548⟩,Z1414,(R u112 Z2370 112),Z3665⟩,⟨Z742,(R u63 Z1557 63),(R u125 Z2743 125),Z3880⟩,⟨(R u88 (R u82 Z1009 82) 88),(R Z1903 u97 97),(R Z3016 u114 114),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3985,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1083 18),Z1979,(R u108 Z3117 108)⟩,⟨⟨Z349,Z4075,Z349,Z349⟩,(R u18 Z1306 18),(R u112 (R u108 Z2256 108) 112),Z3489⟩,⟨Z622,Z1455,(R u34 (R u18 Z2561 18) 34),Z3773⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1736 98),(R u63 Z2815 63),Z3912⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4012,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1155,Z2027,Z3196⟩,⟨⟨(R u1 Z426 1),Z4108,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1357,Z2289,Z3559⟩,⟨Z653,Z1501,(R (R Z2645 u119 119) u123 123),Z3826⟩,⟨Z917,(R Z1794 u97 97),(R (R Z2906 u119 119) u128 128),(R Z3929 u43 43)⟩⟩,⟨⟨⟨Z275,Z4032,Z275,Z275⟩,(R u88 Z1224 88),Z2083,(R u63 Z3242 63)⟩,⟨⟨(R Z510 u66 66),Z4129,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1395,Z2348,Z3615⟩,⟨Z716,Z1534,Z2691,Z3860⟩,⟨Z966,Z1867,Z2966,Z3947⟩⟩,⟨⟨⟨Z329,Z4051,Z329,Z329⟩,Z1264,(R u108 (R u98 Z2145 98) 108),Z3327⟩,⟨⟨Z555,Z4161,Z555,Z555⟩,Z1424,(R u63 Z2398 63),Z3686⟩,⟨(R (R Z772 u80 80) u111 111),(R u63 Z1566 63),Z2755,Z3884⟩,⟨Z1025,(R u34 Z1917 34),(R u63 Z3025 63),Z3966⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3973,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1044,(R u98 Z1938 98),Z3073⟩,⟨⟨Z335,Z4060,Z335,Z335⟩,Z1277,(R u98 Z2160 98),Z3337⟩,⟨⟨Z562,Z4166,Z562,Z562⟩,Z1429,Z2499,Z3733⟩,⟨(R u16 Z778 16),(R u63 Z1573 63),Z2768,Z3897⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3995 u43 43),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u88 (R u82 Z1115 82) 88),Z1988,(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨Z383,(R Z4081 u43 43),Z383,Z383⟩,(R u82 Z1328 82),(R u112 (R u108 Z2262 108) 112),Z3506⟩,⟨Z632,(R Z1473 u61 61),Z2615,Z3789⟩,⟨(R u82 (R u65 Z862 65) 82),Z1765,(R u63 Z2824 63),Z3917⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4018,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u88 Z1210 88),Z2043,(R Z3201 u61 61)⟩,⟨⟨(R u65 Z446 65),Z4113,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1367,(R Z2302 u61 61),Z3578⟩,⟨Z659,Z1509,Z2654,Z3832⟩,⟨Z935,(R u108 (R u98 Z1827 98) 108),(R Z2934 u61 61),Z3936⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4038,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u88 Z1231 88),Z2102,(R u63 (R Z3247 u61 61) 63)⟩,⟨⟨Z529,Z4143,Z529,Z529⟩,Z1401,(R u112 Z2358 112),Z3632⟩,⟨(R Z723 u80 80),Z1542,Z2704,Z3868⟩,⟨(R u18 Z985 18),Z1882,Z2977,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3978,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1064,(R u98 Z1948 98),(R Z3092 u44 44)⟩,⟨⟨Z342,Z4064,Z342,Z342⟩,Z1286,(R u108 Z2205 108),Z3439⟩,⟨(R u108 Z595 108),Z1437,Z2525,Z3739⟩,⟨(R u16 Z783 16),(R (R (R Z1655 u80 80) u95 95) u128 128),Z2793,Z3901⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4005,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1140,(R Z2006 u111 111),(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨(R Z401 u80 80),Z4093,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1337,(R u108 Z2273 108),Z3536⟩,⟨Z645,(R u125 Z1483 125),Z2623,Z3806⟩,⟨(R u82 Z901 82),Z1778,Z2880,Z3921⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4023 u43 43),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u88 Z1214 88),(R u112 Z2052 112),Z3222⟩,⟨⟨(R u65 Z452 65),(R Z4119 u43 43),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1381,(R u125 Z2312 125),Z3591⟩,⟨Z667,Z1516,Z2664,Z3839⟩,⟨Z951,(R u98 Z1837 98),Z2947,Z3940⟩⟩,⟨⟨⟨Z308,Z4044,Z308,Z308⟩,Z1239,(R Z2112 u97 97),(R u63 Z3269 63)⟩,⟨⟨Z544,Z4154,Z544,Z544⟩,Z1407,(R u112 Z2367 112),Z3641⟩,⟨(R u16 Z729 16),Z1549,(R Z2724 u61 61),Z3876⟩,⟨(R u82 Z1000 82),Z1893,Z2995,Z3959⟩⟩⟩,⟨⟨⟨⟨Z88,Z3982,Z88,Z88⟩,Z1074,Z1969,(R Z3097 u44 44)⟩,⟨⟨Z346,Z4069,Z346,Z346⟩,(R u18 Z1293 18),(R u108 Z2253 108),Z3465⟩,⟨(R Z612 u80 80),Z1446,(R u34 (R u18 Z2551 18) 34),Z3763⟩,⟨(R u16 Z791 16),(R u34 (R u1 Z1669 1) 34),(R u63 Z2808 63),Z3906⟩⟩,⟨⟨⟨Z175,Z4009,Z175,Z175⟩,(R Z1151 u24 24),Z2011,Z3177⟩,⟨⟨(R u1 Z421 1),Z4101,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1350,Z2280,Z3542⟩,⟨Z650,(R u125 Z1493 125),(R (R Z2642 u119 119) u123 123),Z3813⟩,⟨(R u82 Z907 82),Z1790,(R u88 Z2898 88),Z3925⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4029,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u88 Z1218 88),Z2060,(R u63 Z3235 63)⟩,⟨⟨Z491,(R Z4123 u43 43),Z491,Z491⟩,(R (R Z1392 u95 95) u123 123),Z2329,Z3596⟩,⟨Z671,Z1529,Z2681,Z3854⟩,⟨Z962,Z1852,Z2958,Z3944⟩⟩,⟨⟨⟨Z317,Z4048,Z317,Z317⟩,Z1256,Z2117,Z3318⟩,⟨⟨Z550,Z4158,Z550,Z550⟩,Z1415,(R u112 Z2371 112),Z3680⟩,⟨Z750,(R u63 Z1560 63),Z2745,Z3881⟩,⟨(R u82 Z1011 82),Z1905,(R Z3017 u114 114),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3986,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1094 18),Z1982,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z352,Z4076,Z352,Z352⟩,(R u82 Z1316 82),(R u108 Z2257 108),Z3491⟩,⟨Z625,Z1461,Z2594,Z3774⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1739 98),(R u63 Z2817 63),Z3913⟩⟩,⟨⟨⟨Z194,Z4013,Z194,Z194⟩,(R u88 Z1156 88),(R u112 Z2039 112),Z3197⟩,⟨⟨(R u65 Z434 65),Z4109,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1361,Z2294,Z3572⟩,⟨Z654,Z1502,(R (R Z2646 u119 119) u123 123),Z3827⟩,⟨Z922,(R Z1795 u97 97),Z2912,Z3930⟩⟩,⟨⟨⟨Z277,Z4033,Z277,Z277⟩,(R u88 Z1225 88),(R Z2086 u43 43),(R u63 Z3243 63)⟩,⟨⟨Z512,Z4130,Z512,Z512⟩,Z1397,Z2349,Z3616⟩,⟨(R Z718 u80 80),Z1538,(R Z2696 u114 114),Z3861⟩,⟨Z967,Z1872,Z2968,Z3949⟩⟩,⟨⟨⟨Z330,Z4053,Z330,Z330⟩,Z1265,(R u98 Z2148 98),Z3328⟩,⟨⟨Z556,Z4162,Z556,Z556⟩,Z1425,(R u63 Z2402 63),Z3688⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u63 Z1568 63),Z2756,Z3885⟩,⟨Z1032,(R u34 Z1922 34),(R u63 Z3029 63),Z3967⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3975,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1051,(R u98 Z1942 98),Z3075⟩,⟨⟨Z336,Z4061,Z336,Z336⟩,Z1282,(R u98 Z2161 98),Z3339⟩,⟨⟨Z565,Z4167,Z565,Z565⟩,Z1430,Z2511,Z3735⟩,⟨(R u16 Z779 16),Z1606,Z2776,Z3898⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3996 u43 43),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1119 82),Z1991,(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨(R u88 Z385 88),Z4083,(R u88 Z385 88),(R u88 Z385 88)⟩,(R u82 Z1329 82),(R u112 (R u108 Z2266 108) 112),Z3517⟩,⟨Z634,Z1479,Z2616,Z3791⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1768 u43 43),(R u63 Z2826 63),Z3918⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4019,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u88 Z1211 88),(R u112 Z2045 112),(R u125 Z3210 125)⟩,⟨⟨(R u65 Z447 65),(R Z4114 u43 43),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1369,Z2309,Z3579⟩,⟨Z660,Z1510,Z2655,Z3833⟩,⟨Z941,(R u98 Z1828 98),(R Z2935 u61 61),Z3937⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z4039 u43 43),(R Z299 u66 66),(R Z299 u66 66)⟩,(R u88 Z1234 88),Z2103,(R u63 Z3265 63)⟩,⟨⟨Z539,Z4147,Z539,Z539⟩,Z1402,(R u112 Z2359 112),Z3633⟩,⟨Z724,Z1545,Z2710,Z3873⟩,⟨(R u88 (R u82 Z997 82) 88),Z1887,Z2978,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3979,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1065,(R u98 Z1949 98),Z3093⟩,⟨⟨Z343,Z4065,Z343,Z343⟩,Z1287,(R (R Z2222 u111 111) u123 123),Z3462⟩,⟨(R u108 Z600 108),Z1438,(R (R Z2537 u97 97) u114 114),Z3741⟩,⟨(R u16 Z785 16),(R u34 (R u1 Z1663 1) 34),(R Z2802 u114 114),Z3902⟩⟩,⟨⟨⟨Z139,Z4006,Z139,Z139⟩,Z1141,(R (R Z2008 u111 111) u119 119),(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨Z406,Z4095,Z406,Z406⟩,Z1341,Z2276,Z3538⟩,⟨Z646,Z1490,Z2630,Z3808⟩,⟨(R u82 Z902 82),Z1779,(R Z2881 u24 24),Z3922⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4024,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u88 Z1215 88),(R u112 Z2054 112),(R Z3229 u128 128)⟩,⟨⟨Z455,(R Z4120 u43 43),Z455,Z455⟩,(R Z1388 u95 95),Z2320,Z3593⟩,⟨Z668,Z1520,Z2665,Z3840⟩,⟨Z952,(R u108 (R u98 Z1839 98) 108),(R u125 Z2955 125),Z3941⟩⟩,⟨⟨⟨Z309,Z4045,Z309,Z309⟩,Z1242,(R Z2114 u97 97),(R u63 Z3271 63)⟩,⟨⟨Z545,Z4155,Z545,Z545⟩,Z1410,(R u112 Z2368 112),Z3644⟩,⟨Z735,Z1550,(R Z2726 u61 61),Z3877⟩,⟨(R u88 (R u82 Z1007 82) 88),Z1894,Z3004,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3983,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1076,Z1974,(R u108 Z3111 108)⟩,⟨⟨Z347,Z4073,Z347,Z347⟩,(R u18 Z1299 18),(R u112 (R u108 Z2254 108) 112),Z3467⟩,⟨Z618,Z1447,(R u34 (R u18 Z2557 18) 34),Z3765⟩,⟨(R u16 Z794 16),(R u34 (R Z1729 u2 2) 34),(R u63 Z2811 63),(R Z3907 u43 43)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4010,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1153 u24 24),Z2014,Z3190⟩,⟨⟨(R u1 Z423 1),(R Z4103 u43 43),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1355,Z2281,Z3543⟩,⟨Z651,(R Z1494 u95 95),(R Z2643 u119 119),Z3816⟩,⟨(R u82 Z910 82),Z1791,(R u88 Z2901 88),Z3926⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4030,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u88 Z1222 88),Z2064,(R u63 Z3236 63)⟩,⟨⟨Z497,Z4127,Z497,Z497⟩,(R (R Z1393 u95 95) u123 123),Z2335,Z3613⟩,⟨Z703,Z1530,Z2682,Z3858⟩,⟨Z963,Z1854,(R Z2962 u123 123),Z3945⟩⟩,⟨⟨⟨Z320,Z4049,Z320,Z320⟩,Z1259,(R u34 Z2122 34),Z3319⟩,⟨⟨Z551,Z4159,Z551,Z551⟩,Z1421,Z2380,Z3682⟩,⟨Z761,(R u63 Z1562 63),(R Z2749 u119 119),Z3882⟩,⟨(R u82 Z1012 82),(R u34 Z1906 34),(R u63 Z3019 63),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3988,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u88 (R u82 Z1103 82) 88),Z1983,(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨Z353,Z4077,Z353,Z353⟩,(R u82 Z1319 82),(R u108 Z2258 108),Z3495⟩,⟨Z627,(R Z1469 u61 61),Z2596,Z3784⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 Z2820 63),Z3914⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4014,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u88 Z1158 88),Z2040,(R Z3198 u61 61)⟩,⟨⟨(R u65 Z437 65),Z4110,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1363,(R Z2297 u61 61),Z3574⟩,⟨Z656,Z1503,Z2647,Z3828⟩,⟨Z925,(R Z1796 u97 97),Z2920,Z3932⟩⟩,⟨⟨⟨Z281,Z4034,Z281,Z281⟩,(R u88 Z1226 88),Z2091,(R u63 Z3244 63)⟩,⟨⟨Z515,Z4131,Z515,Z515⟩,Z1398,(R Z2351 u48 48),Z3617⟩,⟨(R Z719 u80 80),Z1539,(R Z2697 u114 114),Z3862⟩,⟨Z969,Z1874,Z2969,(R Z3950 u43 43)⟩⟩,⟨⟨⟨Z331,(R Z4054 u43 43),Z331,Z331⟩,Z1267,(R u108 (R u98 Z2154 98) 108),Z3331⟩,⟨⟨Z557,Z4163,Z557,Z557⟩,Z1426,(R u112 (R u108 Z2472 108) 112),Z3697⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u63 Z1569 63),Z2757,Z3886⟩,⟨Z1037,(R u98 Z1932 98),(R u63 Z3031 63),Z3969⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3976,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1053,(R u98 Z1943 98),Z3080⟩,⟨⟨Z340,Z4062,Z340,Z340⟩,Z1283,(R u108 Z2198 108),Z3341⟩,⟨(R u16 Z571 16),Z1432,Z2512,Z3737⟩,⟨(R u16 Z780 16),(R Z1628 u24 24),Z2781,Z3899⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3998,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1121 82),Z1997,(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨(R u88 Z389 88),Z4087,(R u88 Z389 88),(R u88 Z389 88)⟩,(R u82 Z1331 82),(R u112 (R u108 Z2267 108) 112),Z3521⟩,⟨Z637,(R u125 Z1480 125),Z2619,Z3801⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1770 u43 43),Z2859,Z3919⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4020,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u88 Z1212 88),(R u112 Z2046 112),(R u125 Z3211 125)⟩,⟨⟨(R u65 Z449 65),(R Z4116 u43 43),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1370,(R u125 Z2310 125),Z3582⟩,⟨Z664,Z1513,Z2656,Z3835⟩,⟨Z948,(R u98 Z1829 98),(R Z2938 u61 61),Z3938⟩⟩,⟨⟨⟨Z300,Z4040,Z300,Z300⟩,Z1235,Z2106,(R u63 Z3266 63)⟩,⟨⟨Z541,Z4149,Z541,Z541⟩,Z1403,Z2362,Z3635⟩,⟨(R u16 Z725 16),Z1546,(R Z2721 u61 61),Z3874⟩,⟨(R u82 Z998 82),Z1888,Z2991,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3980,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1070,Z1958,(R Z3094 u44 44)⟩,⟨⟨Z344,Z4067,Z344,Z344⟩,Z1288,(R u112 (R u108 Z2250 108) 112),Z3463⟩,⟨(R u108 Z601 108),Z1439,(R (R Z2538 u97 97) u114 114),Z3745⟩,⟨(R u16 Z788 16),(R u34 (R u1 Z1666 1) 34),(R Z2804 u114 114),Z3903⟩⟩,⟨⟨⟨Z161,Z4007,Z161,Z161⟩,Z1142,(R (R Z2009 u111 111) u119 119),(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨(R u1 Z417 1),Z4097,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1343,Z2277,Z3539⟩,⟨Z647,(R u125 Z1491 125),Z2636,Z3809⟩,⟨(R u82 Z903 82),Z1780,(R Z2883 u24 24),Z3923⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4026,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u88 Z1216 88),(R u112 Z2055 112),(R u63 Z3233 63)⟩,⟨⟨(R Z484 u2 2),(R Z4121 u43 43),(R Z484 u2 2),(R Z484 u2 2)⟩,(R (R Z1389 u95 95) u123 123),(R u125 Z2321 125),Z3594⟩,⟨Z669,Z1527,Z2678,Z3841⟩,⟨Z960,(R u108 (R u98 Z1840 98) 108),(R u125 Z2956 125),Z3942⟩⟩,⟨⟨⟨Z310,Z4046,Z310,Z310⟩,Z1247,(R Z2115 u97 97),(R u63 Z3273 63)⟩,⟨⟨Z546,Z4156,Z546,Z546⟩,Z1413,(R u112 Z2369 112),Z3651⟩,⟨Z739,Z1551,Z2732,Z3879⟩,⟨(R u88 (R u82 Z1008 82) 88),(R Z1900 u97 97),(R Z3015 u114 114),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3984,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1081 18),Z1976,(R u108 Z3113 108)⟩,⟨⟨Z348,Z4074,Z348,Z348⟩,(R u18 Z1303 18),(R u112 (R u108 Z2255 108) 112),Z3488⟩,⟨Z621,Z1453,(R u34 (R u18 Z2560 18) 34),Z3771⟩,⟨Z830,(R u98 Z1735 98),(R u63 Z2814 63),Z3908⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4011,(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z1154 u24 24),Z2021,Z3195⟩,⟨⟨(R u1 Z424 1),Z4104,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1356,Z2285,Z3553⟩,⟨Z652,Z1500,(R Z2644 u123 123),Z3823⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1792,(R u88 Z2904 88),Z3928⟩⟩,⟨⟨⟨Z244,Z4031,Z244,Z244⟩,(R u88 Z1223 88),Z2070,(R u63 Z3241 63)⟩,⟨⟨(R Z509 u66 66),Z4128,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1394,Z2339,Z3614⟩,⟨Z706,Z1532,Z2690,Z3859⟩,⟨Z964,Z1866,Z2965,Z3946⟩⟩,⟨⟨⟨Z328,Z4050,Z328,Z328⟩,Z1262,(R u34 Z2125 34),Z3325⟩,⟨⟨Z554,Z4160,Z554,Z554⟩,Z1423,(R u63 Z2396 63),Z3684⟩,⟨(R (R Z771 u80 80) u95 95),(R u63 Z1563 63),Z2753,Z3883⟩,⟨Z1023,(R u34 Z1910 34),(R u63 Z3023 63),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3991,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u88 (R u82 Z1113 82) 88),Z1984,(R u127 (R u125 Z3152 125) 127)⟩,⟨⟨(R u16 Z362 16),Z4078,(R u16 Z362 16),(R u16 Z362 16)⟩,(R u82 Z1323 82),(R u108 Z2259 108),Z3496⟩,⟨Z628,(R Z1470 u61 61),Z2598,Z3786⟩,⟨(R u18 (R u1 Z840 1) 18),Z1746,(R u63 Z2821 63),Z3915⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4016,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u88 Z1161 88),Z2041,(R Z3199 u61 61)⟩,⟨⟨(R u65 Z440 65),Z4111,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1364,(R Z2299 u61 61),Z3575⟩,⟨Z657,Z1504,Z2652,Z3829⟩,⟨Z926,(R u34 Z1800 34),Z2922,Z3934⟩⟩,⟨⟨⟨Z282,Z4035,Z282,Z282⟩,(R u88 Z1227 88),Z2093,(R u63 Z3245 63)⟩,⟨⟨Z518,Z4132,Z518,Z518⟩,Z1399,(R u112 Z2356 112),Z3619⟩,⟨(R Z720 u80 80),Z1540,(R Z2699 u114 114),Z3864⟩,⟨Z970,Z1880,Z2972,Z3951⟩⟩,⟨⟨⟨Z333,Z4055,Z333,Z333⟩,Z1273,(R u108 (R u98 Z2157 98) 108),Z3333⟩,⟨⟨Z558,Z4164,Z558,Z558⟩,Z1427,(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),Z3704⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u63 Z1571 63),Z2762,Z3895⟩,⟨Z1038,(R u98 Z1936 98),(R u63 Z3036 63),(R Z3970 u43 43)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
