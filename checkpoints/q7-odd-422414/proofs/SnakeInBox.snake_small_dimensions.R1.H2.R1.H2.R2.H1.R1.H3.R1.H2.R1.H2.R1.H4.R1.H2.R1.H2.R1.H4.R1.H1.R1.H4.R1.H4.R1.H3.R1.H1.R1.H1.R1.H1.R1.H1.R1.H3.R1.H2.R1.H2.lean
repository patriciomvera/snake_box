import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2576238 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 8855234388183685070992) (lf 133606435250403) (lf 126455514972206)) (node (lf 114910844559497) (lf 32439015923739) (lf 1892527) (lf 13825163342)) (node (lf 121506840682651) (lf 15638012103) (lf 139104664527069) (lf 121506840682651)) (node (lf 6715398561535624495238) (lf 1761367) (lf 10939990040) (lf 6715398561535624495238))) (node (node (lf 11208417415) (lf 6863008549520194945170) (lf 531481387455791142) (lf 131953610063926)) (node (lf 86321931657363) (lf 68723839311917) (lf 134706483716275) (lf 138552827412566)) (node (lf 2214830105) (lf 14832771277) (lf 8658034801) (lf 2214830105)) (node (lf 58827831894059) (lf 1777753) (lf 10940022812) (lf 58827831894059))) (node (node (lf 10403045515) (lf 531455546046693398) (lf 549498535348551722) (lf 138550948364346)) (node (lf 118207768879239) (lf 680003) (lf 1135041811574325428) (lf 128658296356966)) (node (lf 106113677861009) (lf 936862535504150670) (lf 3342661) (lf 106113677861009)) (node (lf 1062946280693907596) (lf 4501428942383386017818) (lf 11678277678) (lf 1062946280693907596))) (node (node (lf 5301739535) (lf 66524279136281) (lf 139104127639757) (lf 14362894422)) (node (lf 7969822190145161560200) (lf 1026937276964864194) (lf 4722911483302723125304) (lf 7969822190145161560200)) (node (lf 1482921) (lf 133605092925651) (lf 95667175669776) (lf 1482921)) (node (lf 62126769446959) (lf 6376054863) (lf 15704809578) (lf 62126769446959)))) (node (node (node (lf 1597575) (lf 32439284441139) (lf 860261) (lf 11677925422)) (node (lf 7674638256168252850316) (lf 102816283967642) (lf 576522881959002192) (lf 131955220676686)) (node (lf 121506572181645) (lf 14027399305) (lf 16980476124) (lf 121506572181645)) (node (lf 11879653543) (lf 4353854988144777674774) (lf 105563317338136) (lf 11879653543))) (node (node (lf 84122371432583) (lf 4094107701) (lf 1044962122311188646) (lf 105565599039546)) (node (lf 954862087250813074) (lf 576496490458316832) (lf 134156727894194) (lf 15704342618)) (node (lf 4362346521) (lf 14832738445) (lf 3187075) (lf 4362346521)) (node (lf 102816082649227) (lf 14564384969) (lf 105563585773596) (lf 102816082649227))) (node (node (lf 13624369291) (lf 101717107957911) (lf 15906726091) (lf 117660629778496)) (node (lf 819738705199775878) (lf 1728707) (lf 8121147447) (lf 138553901154406)) (node (lf 864779649611399312) (lf 14027448521) (lf 3260771) (lf 864779649611399312)) (node (lf 26391433527310) (lf 68725718605853) (lf 12483584058) (lf 26391433527310))) (node (node (lf 43433863536647) (lf 101717107974297) (lf 139104127393965) (lf 15435874371)) (node (lf 3959660571) (lf 127008023060679) (lf 8389615675) (lf 3959660571)) (node (lf 1876149) (lf 963886882651390098) (lf 13087408144) (lf 1876149)) (node (lf 62126769446929) (lf 14832836769) (lf 1335416) (lf 62126769446929)))) (node (node (node (lf 1335443) (lf 102816619602099) (lf 1908965) (lf 12214362166)) (node (lf 10403094675) (lf 102816283967642) (lf 16175177961) (lf 14362034262)) (node (lf 990879889489084556) (lf 1663051) (lf 1056863) (lf 990879889489084556)) (node (lf 11879653513) (lf 119311441649815) (lf 10201284632) (lf 11879653513))) (node (node (lf 756688309946753158) (lf 12416622741) (lf 108807751456828358694338600) (lf 117660227125306)) (node (lf 5838675991) (lf 106115221553312) (lf 2007157) (lf 16912449626)) (node (lf 35736342700049) (lf 423382350740144198) (lf 3178785) (lf 35736342700049)) (node (lf 8633859947400709554314) (lf 14564270233) (lf 10469720092) (lf 8633859947400709554314))) (node (node (lf 112711552835723) (lf 101167352135846) (lf 1062978719843958954) (lf 128655746220096)) (node (lf 963870385950048390) (lf 1679555) (lf 7986798679) (lf 138554169589866)) (node (lf 1368227) (lf 14027432081) (lf 3260781) (lf 1368227)) (node (lf 11879702699) (lf 14832738461) (lf 13825761358) (lf 11879702699))) (node (node (lf 113809185431687) (lf 106115288703129) (lf 1974507) (lf 16107044931)) (node (lf 6107127819) (lf 127008023044231) (lf 8255266907) (lf 6107127819)) (node (lf 56628540203047) (lf 14832804051) (lf 15369109520) (lf 56628540203047)) (node (lf 106114751783057) (lf 14765719712) (lf 105564793733166) (lf 106114751783057)))) (node (node (node (lf 11208302727) (lf 102816619585683) (lf 65427989127239) (lf 12214550582)) (node (lf 14161207443) (lf 68723570860077) (lf 132507057660081) (lf 128657222615126)) (node (lf 51679194202126) (lf 927853687049044106) (lf 70376932425822) (lf 51679194202126)) (node (lf 8560118009301034123400) (lf 118761685926038) (lf 131951596797976) (lf 8560118009301034123400))) (node (node (lf 9597722763) (lf 31339772796951) (lf 1080992018976014504) (lf 128655343566906)) (node (lf 5838921751) (lf 106115221553312) (lf 139104664576213) (lf 16108003440)) (node (lf 10805813401) (lf 14027448523) (lf 3326245) (lf 10805813401)) (node (lf 15906218155) (lf 4501428942933745877066) (lf 131951865233436) (lf 15906218155))) (node (node (lf 918828891648401546) (lf 1515577) (lf 68727060930605) (lf 138551351017536)) (node (lf 6789122479188201341064) (lf 1876169) (lf 66528440295481) (lf 16241328242)) (node (lf 10773348927599370633250) (lf 8855378520966094717072) (lf 3219847) (lf 10773348927599370633250)) (node (lf 1450033) (lf 1135028616360984732) (lf 1335386) (lf 1450033))) (node (node (lf 114909770817679) (lf 864792845361676440) (lf 1925351) (lf 1597560)) (node (lf 85772310036618) (lf 1646665) (lf 4722929499901061333084) (lf 85772310036618)) (node (lf 127005875314855) (lf 16443449557) (lf 133050571571216) (lf 127005875314855)) (node (lf 106114751733905) (lf 1859683) (lf 117659421818926) (lf 106114751733905))))) (node (node (node (node (lf 1138823) (lf 8855301943827497320592) (lf 8634112179769926238370) (lf 128654538260526)) (node (lf 6493974569610265067656) (lf 549472143847866394) (lf 1695919) (lf 15369617486)) (node (lf 86322065875085) (lf 13490512009) (lf 139104597410012) (lf 86322065875085)) (node (lf 8486285992611741450374) (lf 65426781003799) (lf 95667712540696) (lf 8486285992611741450374))) (node (node (lf 13355901063) (lf 8929061901273753084066) (lf 15504007367) (lf 133053121708086)) (node (lf 99516339626131) (lf 68723839311901) (lf 134706483585203) (lf 827482)) (node (lf 2214830097) (lf 15906513101) (lf 8658034753) (lf 2214830097)) (node (lf 102816082665643) (lf 66526426882073) (lf 95667980976156) (lf 102816082665643))) (node (node (lf 11476787339) (lf 531455546046595094) (lf 549498535348355114) (lf 12885450816)) (node (lf 118209782161559) (lf 811075) (lf 8121147507) (lf 131956831289446)) (node (lf 10805780625) (lf 1712209) (lf 3277139) (lf 10805780625)) (node (lf 1433647) (lf 1810525) (lf 12214255651) (lf 1433647))) (node (node (lf 43433863553039) (lf 66524816023593) (lf 139104127639725) (lf 737347)) (node (lf 1269787) (lf 1630279) (lf 8389615731) (lf 1269787)) (node (lf 1876137) (lf 118211795902611) (lf 100065222246416) (lf 1876137)) (node (lf 62125695688721) (lf 778327) (lf 16107462768) (lf 62125695688721)))) (node (node (node (lf 1204363) (lf 32439284424723) (lf 893029) (lf 138550143057966)) (node (lf 7674638256168252850312) (lf 12550815914) (lf 576522881959002160) (lf 133054732320846)) (node (lf 720662262378037388) (lf 15638143177) (lf 139104597410012) (lf 720662262378037388)) (node (lf 12416524455) (lf 4353854987594686316566) (lf 13087473688) (lf 12416524455))) (node (node (lf 92919001391241) (lf 12416622771) (lf 66528037642343) (lf 12482797626)) (node (lf 954862087519248530) (lf 576496490458251296) (lf 134156727763122) (lf 16107044954)) (node (lf 4362346513) (lf 8707854109071898132620) (lf 3285391) (lf 4362346513)) (node (lf 129205167055019) (lf 14564384921) (lf 13087506460) (lf 129205167055019))) (node (node (lf 13624500363) (lf 101717107859607) (lf 15906726059) (lf 12885639232)) (node (lf 963853893275631750) (lf 1859779) (lf 7986896999) (lf 131957099724906)) (node (lf 319523) (lf 16174948559) (lf 3309923) (lf 319523)) (node (lf 26391433494542) (lf 16980353237) (lf 12886237248) (lf 26391433494542))) (node (node (lf 5301985295) (lf 106115288719529) (lf 8855504637150434525356) (lf 15436636262)) (node (lf 6107144219) (lf 118210990497927) (lf 8255332459) (lf 6107144219)) (node (lf 1026919682631073954) (lf 1089987672217763986) (lf 113259361976336) (lf 1026919682631073954)) (node (lf 106114751783085) (lf 14832771233) (lf 16912769148) (lf 106114751783085)))) (node (node (node (lf 1597587) (lf 133602945179827) (lf 1941733) (lf 13087719478)) (node (lf 12013707411) (lf 35738222026781) (lf 16175177937) (lf 14362124374)) (node (lf 990879889489035404) (lf 50033081294923) (lf 1007735) (lf 990879889489035404)) (node (lf 15637815465) (lf 118211661586583) (lf 15369175064) (lf 15637815465))) (node (node (lf 900803498022609030) (lf 16443187381) (lf 1080992019110461640) (lf 12482986042)) (node (lf 47832447000599) (lf 12953518256) (lf 68727597867123) (lf 15435874405)) (node (lf 10625612834976674545680) (lf 423382350740144142) (lf 3178789) (lf 10625612834976674545680)) (node (lf 7315234859) (lf 977398781112287384) (lf 15369207836) (lf 7315234859))) (node (node (lf 95118293082253) (lf 101167352135830) (lf 1941613) (lf 131954281152576)) (node (lf 1253401) (lf 1745091) (lf 7986798647) (lf 133057014022256)) (node (lf 1400995) (lf 16174948553) (lf 3309933) (lf 1400995)) (node (lf 11745452199) (lf 16980353181) (lf 14362001443) (lf 11745452199))) (node (node (lf 927837190414786698) (lf 106115288604825) (lf 1974503) (lf 16107724912)) (node (lf 6107389979) (lf 8486466157489772093634) (lf 8255266875) (lf 6107389979)) (node (lf 88859811084653856798556166) (lf 16443416787) (lf 126453501706256) (lf 88859811084653856798556166)) (node (lf 132504104607919) (lf 14765654176) (lf 11677491246) (lf 132504104607919)))) (node (node (node (lf 13355786375) (lf 133603213631667) (lf 531481937547378758) (lf 15369420854)) (node (lf 12013756563) (lf 68723570860061) (lf 1085497268139327664) (lf 131955757547606)) (node (lf 51679194169358) (lf 1053954476615417994) (lf 8658067577) (lf 51679194169358)) (node (lf 1400875) (lf 972895731106496662) (lf 133051108442136) (lf 1400875))) (node (node (lf 10403029131) (lf 65424767508503) (lf 1925227) (lf 131953878499386)) (node (lf 100615582834835) (lf 1597507) (lf 139104664576181) (lf 16242221170)) (node (lf 106113677893777) (lf 14027448519) (lf 3211559) (lf 106113677893777)) (node (lf 11879686285) (lf 3468402267056396386330) (lf 133051376877596) (lf 11879686285))) (node (node (lf 918828892453707914) (lf 35737953558553) (lf 110016824868412175078228012) (lf 13825065027)) (node (lf 7969714099905612644488) (lf 1745101) (lf 4722911483303528562776) (lf 138554706460786)) (node (lf 1384611) (lf 1728595) (lf 83572547584016) (lf 1384611)) (node (lf 35737416622121) (lf 6376087639) (lf 1876131) (lf 35737416622121))) (node (node (lf 114908697043081) (lf 1531963) (lf 1925327) (lf 16912449603)) (node (lf 102265051635858) (lf 7047094345) (lf 4722929499901061333052) (lf 102265051635858)) (node (lf 100617059360903) (lf 14564368533) (lf 9664659472) (lf 100617059360903)) (node (lf 132504104607913) (lf 63229100089443) (lf 11677679662) (lf 132504104607913))))) (node (node (node (node (lf 1204359) (lf 8855301943827497287824) (lf 8929260084949279064226) (lf 131953073193006)) (node (lf 7674566190327676371080) (lf 549472143847800858) (lf 1080992568866095278) (lf 126457662455886)) (node (lf 121506572230805) (lf 14564335817) (lf 16980541676) (lf 121506572230805)) (node (lf 3288670247) (lf 4353854988144777773126) (lf 100065759117336) (lf 3288670247))) (node (node (lf 13356032135) (lf 8929043885775664726162) (lf 15504007335) (lf 12214796342)) (node (lf 99516339658901) (lf 1581121) (lf 133605898215603) (lf 1876058)) (node (lf 4362346525) (lf 14027432077) (lf 8657969217) (lf 4362346525)) (node (lf 102815948431499) (lf 14564384981) (lf 100066027552796) (lf 102815948431499))) (node (node (lf 13624270987) (lf 531454995955236886) (lf 549497984988561450) (lf 13087801408)) (node (lf 118209782145171) (lf 1630403) (lf 8121147495) (lf 133056342933606)) (node (lf 12953329817) (lf 62127843434513) (lf 3318163) (lf 12953329817)) (node (lf 26941189316623) (lf 51133398294557) (lf 12215148598) (lf 26941189316623))) (node (node (lf 3154239495) (lf 66524816023577) (lf 139104396091597) (lf 1597530)) (node (lf 1946378259) (lf 56630687948871) (lf 8389615723) (lf 1946378259)) (node (lf 1482925) (lf 133604958691475) (lf 102264245534736) (lf 1482925)) (node (lf 62126769446957) (lf 778319) (lf 16241680498) (lf 62126769446957)))) (node (node (node (lf 1335435) (lf 63225878470707) (lf 958565) (lf 102266795671606)) (node (lf 1204243) (lf 12550815898) (lf 576522881958805552) (lf 13825409102)) (node (lf 8117288054694580748428) (lf 14564270217) (lf 1056891) (lf 8117288054694580748428)) (node (lf 11342766217) (lf 119311441748167) (lf 113259898847256) (lf 11342766217))) (node (node (lf 110511187435657) (lf 12148170901) (lf 66527500754985) (lf 13087752250)) (node (lf 1237015) (lf 576496490189815840) (lf 1099011914909499570) (lf 16241279066)) (node (lf 35736342732825) (lf 1695823) (lf 3293443) (lf 35736342732825)) (node (lf 129205167022219) (lf 119311441666201) (lf 113260167282716) (lf 129205167022219))) (node (node (lf 7453250302387237781643) (lf 100617327796375) (lf 130307900334251) (lf 15369502784)) (node (lf 963870386017198226) (lf 11953940565911115726914) (lf 7986896983) (lf 133056611369066)) (node (lf 417827) (lf 14027448465) (lf 3342691) (lf 417827)) (node (lf 25841342136334) (lf 14832803997) (lf 1335363) (lf 25841342136334))) (node (node (lf 113809185431691) (lf 106115288719513) (lf 9298226494919463764140) (lf 15704342595)) (node (lf 50031738724379) (lf 127008023109831) (lf 8255332443) (lf 50031738724379)) (node (lf 1368103) (lf 7852466261) (lf 117657408552976) (lf 1368103)) (node (lf 106114751783081) (lf 14564335777) (lf 100067235512366) (lf 106114751783081)))) (node (node (node (lf 873787397950750854) (lf 102816485367955) (lf 2007269) (lf 113261912113206)) (node (lf 10403111059) (lf 68723839311931) (lf 16175177905) (lf 15369683030)) (node (lf 423355958903881742) (lf 58829979639883) (lf 1007711) (lf 423355958903881742)) (node (lf 12416524425) (lf 118761685926086) (lf 126454038577176) (lf 12416524425))) (node (node (lf 900812294115631238) (lf 1499191) (lf 1080992019110461608) (lf 15369453626)) (node (lf 3691175955) (lf 12953518240) (lf 68727597867093) (lf 15436914790)) (node (lf 88521223381137) (lf 423382350740111374) (lf 3195173) (lf 88521223381137)) (node (lf 7315267629) (lf 67626072694811) (lf 126454307012636) (lf 7315267629))) (node (node (lf 112710479126669) (lf 101167352037526) (lf 68727060930667) (lf 133053792796736)) (node (lf 101715094462613) (lf 1679561) (lf 7986667575) (lf 16107110512)) (node (lf 1466531) (lf 14027399313) (lf 3285391) (lf 1466531)) (node (lf 11745452175) (lf 139103053717661) (lf 14362632278) (lf 11745452175))) (node (node (lf 927837190414786694) (lf 864792845495992488) (lf 1974479) (lf 16241942642)) (node (lf 102814874558611) (lf 8486430125394151096454) (lf 8255135803) (lf 102814874558611)) (node (lf 100617059377319) (lf 14295916693) (lf 128652524994576) (lf 100617059377319)) (node (lf 106114751766673) (lf 14497218720) (lf 13087653934) (lf 106114751766673)))) (node (node (node (lf 10134610055) (lf 133602945163411) (lf 531481937547378726) (lf 126456051843126)) (node (lf 14161240211) (lf 35738221977629) (lf 1990771) (lf 133055269191766)) (node (lf 51678791516174) (lf 14832738507) (lf 8658067569) (lf 51678791516174)) (node (lf 32438747504683) (lf 118761685827734) (lf 10201530392) (lf 32438747504683))) (node (node (lf 11476770955) (lf 30239992635415) (lf 67627280851019) (lf 133053390143546)) (node (lf 118207768879251) (lf 581699) (lf 1135041812513980596) (lf 1876088)) (node (lf 10805813393) (lf 13893198023) (lf 3277107) (lf 10805813393)) (node (lf 15906250925) (lf 4501428942933745877018) (lf 10469965852) (lf 15906250925))) (node (node (lf 1171471) (lf 66524816023607) (lf 110016824881924623227781164) (lf 13826023502)) (node (lf 7969822190145161576596) (lf 1876173) (lf 4722911483303528562744) (lf 16912449656)) (node (lf 1417379) (lf 63228026216531) (lf 85771570872336) (lf 1417379)) (node (lf 62125695688745) (lf 6376087631) (lf 15435874339) (lf 62125695688745))) (node (node (lf 114910844559501) (lf 67624059232299) (lf 1925295) (lf 16913031292)) (node (lf 102265051635850) (lf 14027399367) (lf 4722929499901061201980) (lf 102265051635850)) (node (lf 127005875364007) (lf 16443482325) (lf 138548129792016) (lf 127005875364007)) (node (lf 132504104607889) (lf 106994141352965631956762658) (lf 11677769774) (lf 132504104607889))))) (node (node (node (node (lf 1335431) (lf 1466419) (lf 827491) (lf 133052584837166)) (node (lf 7674638247921714299016) (lf 102816351084699) (lf 1974385) (lf 128656685744206)) (node (lf 121506572230797) (lf 15638077641) (lf 16980541660) (lf 121506572230797)) (node (lf 7046897705) (lf 4353854988144777773078) (lf 102264782405656) (lf 7046897705))) (node (node (lf 7305658333200028598407) (lf 8929061900174174208146) (lf 127008828350631) (lf 138550679928886)) (node (lf 117108525703317) (lf 576496490458316848) (lf 134156727894226) (lf 15435874394)) (node (lf 2214797329) (lf 15906611405) (lf 3162371) (lf 2214797329)) (node (lf 129205167038635) (lf 119311441764505) (lf 102265050841116) (lf 129205167038635))) (node (node (lf 11476885643) (lf 101717107957927) (lf 15906726115) (lf 113262583201856)) (node (lf 118209782145159) (lf 1663171) (lf 8121147479) (lf 15436021862)) (node (lf 12953329809) (lf 14027448525) (lf 3162467) (lf 12953329809)) (node (lf 26391433527334) (lf 51133398229021) (lf 12482723875) (lf 26391433527334))) (node (node (lf 5301723143) (lf 106115288719541) (lf 139104396091565) (lf 1876163)) (node (lf 1946378251) (lf 118211393167559) (lf 8389615707) (lf 1946378251)) (node (lf 1876141) (lf 133605092909203) (lf 105562780467216) (lf 1876141)) (node (lf 62126769446953) (lf 14832836817) (lf 983075) (lf 62126769446953)))) (node (node (node (lf 1597579) (lf 92487031319405306755432466) (lf 1876195) (lf 105565330604086)) (node (lf 10134659219) (lf 12550750362) (lf 576522881690370096) (lf 138552290541646)) (node (lf 990879889489084564) (lf 8560262142083443769480) (lf 1056887) (lf 990879889489084564)) (node (lf 12416589993) (lf 119311441748119) (lf 117657945423896) (lf 12416589993))) (node (node (lf 110512261243017) (lf 16443154611) (lf 66528037642281) (lf 113262180548666)) (node (lf 3691192343) (lf 106115288670369) (lf 133605831098546) (lf 983130)) (node (lf 35736342732817) (lf 44535523139655) (lf 3350935) (lf 35736342732817)) (node (lf 8633913991695816810658) (lf 14564368537) (lf 117658213859356) (lf 8633913991695816810658))) (node (node (lf 86321394720907) (lf 828762948696850582) (lf 15772442795) (lf 126456722931776)) (node (lf 963870386017198214) (lf 1646787) (lf 7986896951) (lf 15704457322)) (node (lf 811043) (lf 16174948557) (lf 3342697) (lf 811043)) (node (lf 97318524510375) (lf 16980353229) (lf 1597603) (lf 97318524510375))) (node (node (lf 96216999387271) (lf 101717107875993) (lf 9298240007367613317292) (lf 15705071722)) (node (lf 6107127827) (lf 118211393151111) (lf 8255332411) (lf 6107127827)) (node (lf 56628540153895) (lf 14564368595) (lf 9664413712) (lf 56628540153895)) (node (lf 97318524493969) (lf 14765719760) (lf 102266258800686) (lf 97318524493969)))) (node (node (node (lf 10134560903) (lf 133603213615283) (lf 1892455) (lf 117659958689846)) (node (lf 12013723795) (lf 68723570860085) (lf 16174948529) (lf 126458199326806)) (node (lf 51679194202134) (lf 113813212455051) (lf 974943) (lf 51679194202134)) (node (lf 15637881001) (lf 972895731106496662) (lf 128653061865496) (lf 15637881001))) (node (node (lf 900812294652502150) (lf 31339772796967) (lf 1049465172316979368) (lf 126456320278586)) (node (lf 3691175943) (lf 12953452704) (lf 68727597867061) (lf 15705350250)) (node (lf 106113677893785) (lf 423381800648753166) (lf 3260709) (lf 106113677893785)) (node (lf 11879686315) (lf 67626072629275) (lf 128653330300956) (lf 11879686315))) (node (node (lf 112711552966797) (lf 100617260679318) (lf 68727060930637) (lf 12885884992)) (node (lf 119309428007061) (lf 1745097) (lf 66528440393833) (lf 138554572243056)) (node (lf 1859747) (lf 16174948497) (lf 3187075) (lf 1859747)) (node (lf 792729753094504590) (lf 139103053652125) (lf 737315) (lf 792729753094504590))) (node (node (lf 114908697059469) (lf 833265998702641304) (lf 1974447) (lf 983107)) (node (lf 102814874558603) (lf 8486466154191170060422) (lf 2072701) (lf 102814874558603)) (node (lf 100616656707719) (lf 14832836821) (lf 131951059927056) (lf 100616656707719)) (node (lf 132504104607917) (lf 120960776274080) (lf 113261375242286) (lf 132504104607917)))) (node (node (node (lf 11208351879) (lf 133603213598867) (lf 531481937547149350) (lf 128655075131446)) (node (lf 14161436819) (lf 35738221912093) (lf 134706483716307) (lf 14362280022)) (node (lf 1318945) (lf 15906480331) (lf 8658067521) (lf 1318945)) (node (lf 32438747488267) (lf 118211594469526) (lf 138548666662936) (lf 32438747488267))) (node (node (lf 13624254603) (lf 531455546046693414) (lf 549498535348551754) (lf 12483231802)) (node (lf 100615582834823) (lf 614467) (lf 1103514964915290292) (lf 16913309820)) (node (lf 12953329821) (lf 13893165199) (lf 3293509) (lf 12953329821)) (node (lf 15906218125) (lf 4501428942933745811482) (lf 138548935098396) (lf 15906218125))) (node (node (lf 3154255887) (lf 66524279136297) (lf 139104396091627) (lf 14362001475)) (node (lf 7969822190145161576584) (lf 1876181) (lf 4722911483303528431672) (lf 7969822190145161576584)) (node (lf 1417385) (lf 102158438002440724053245970) (lf 10939924496) (lf 1417385)) (node (lf 35737416622097) (lf 778331) (lf 15436374118) (lf 35737416622097))) (node (node (lf 97317584773257) (lf 67624059232283) (lf 1892559) (lf 117661569302606)) (node (lf 1286173) (lf 14564270279) (lf 4722929499900524331068) (lf 1286173)) (node (lf 127005875298439) (lf 14832803989) (lf 85772107743256) (lf 127005875298439)) (node (lf 8855301943827497320616) (lf 106994141370980030466244642) (lf 15369355310) (lf 8855301943827497320616))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x17c222dc40b08b5 0x159a36fc1e303d2 0x1b7e36f856103c2 0x106a370c30505c1) (w 0x1b7c247441b898a 0x1b9602f81c88dc7 0x1082373c1df0559 0x3cc08b442182e2)) (q (w 0x1bae071828c8dd3 0xb82376c1e90559 0x131426d43ad875a 0x99415646ef8856) (w 0x1bce0f4848e8de3 0x94a37ac4f50a31 0x131428c46f78316 0x1bee12e823e8df3))) (q (q (w 0x71a37ec25904a5 0x78415646ff82e2 0x1c0e060839c8e03 0x1c1627884f30c65) (w 0x1c1e26284c70d2d 0x1c1c36384d10d3d 0x1c2e07981188e13 0x1c3630484c70bf1)) (q (w 0x1c3e26384d50c49 0x1c3c34f84c90c2d 0x1314264861c8e23 0x189426986c68e27) (w 0x10ac37147138e26 0x1c560d081c88dc7 0x1c5e0aa821f0029 0x13ea38cc2330981)))) (q (q (q (w 0xa5e28d84b7052e 0x7760ee842f0915 0x10be17e83050739 0x46a38dc42b09c1) (w 0x6e4282471d815e 0x1c8614a82a88e3f 0xfd2391c27102d5 0xd2c1fa47258762)) (q (w 0x19842ea80148e4f 0x1cae0fd82b88e53 0x1902396c35307e9 0x52397c63309ce) (w 0x3dc2ecc6650bb2 0x52398c63301ea 0x522e5c6450b96 0x15022e4c62d0b92))) (q (q (w 0x150629c82cd0a5e 0xf3c1e5834905c1 0xfca399c3f107ea 0xebc17083cf068e) (w 0xb8239ac7330762 0xada39bc3cf0796 0x1c8a39cc509037a 0xe9c1d6472384e6)) (q (w 0xf741f08690875b 0x104c20a85048e77 0x1cfe12c82428e7b 0x3ee07e800b01f5) (w 0x19fa07ec34705c1 0x5239dc73b07c6 0x81c14145db8bb6 0x104c20a85028e83))))) (q (q (q (q (w 0x1a8426386dc8e87 0x1a3426486148e8b 0x184c2e280148e8f 0x1d260f582b68b8b) (w 0x192430b825d0d3d 0x1d3626a86268e97 0x14dc107852b0a79 0x1a542ea816a8a57)) (q (w 0x54c0aa828a8a6f 0x175439e87228bab 0x1afc2f5816a8bab 0x9c413985d50bd7) (w 0x1d3e263863e8e47 0xeac38847518c62 0x56429785388ea7 0x14e620a84a88a5f))) (q (q (w 0x55412b4755881e 0xb241cf475782a2 0x130c32a4759858a 0x132432b475b8cae) (w 0x7cc159475d8c1e 0x147c28d86568ebf 0x1d8e291869e8ec3 0x1d96347834b0dad)) (q (w 0xd4c32e86830e6d 0x149432b47678696 0xc741f947698a42 0x1db60fb82b68ed7) (w 0xbda3b7c3e30bf1 0x13d435442f7858a 0x17da382c7050c72 0xf7c348477187ca)))) (q (q (q (w 0xa4c2df477387c6 0x138c28c4775852a 0x18dc14985b48eef 0x168c151860a8ef3) (w 0x1df61ef86ae8ef7 0x1dfe2e085f50029 0x1d5e3ac87570029 0x2441bf81050155)) (q (w 0x19742e880148f03 0x8b611680aa8ba3 0x1e0e2078415094d 0xe9e1d383630731) (w 0x1a720c1c1510305 0x16d23c2c4d10996 0x1e2631b878781d2 0xada3c5c2110515))) (q (q (w 0xa8c154478d831e 0xa6c0d082848f1f 0x57c0b282768f23 0x1e561d184de8f27) (w 0x12223cbc4550881 0x59413a47998856 0xbbc013427582be 0x18640b886a68f37)) (q (w 0x1e7e22a84f88f3b 0xadc3d0c1d90391 0x1e960f1848c8f47 0xa32142c29b0509) (w 0xa6c27f47a78456 0x14cc2ab85268f53 0x23d5c1590002 0x13fa293c5290a4e)))))) (q (q (q (q (q (w 0x984121452988aa 0x96c12e859c8f5b 0x18fc0d0860884b7 0x1ec60b882428f5f) (w 0x73226fc26109bd 0x103c20247b382e2 0x974156440582ae 0x1ede14982a88f6b)) (q (w 0x12fa3dcc1e30391 0x5c40e547bb86f2 0x1efe05782408f7b 0xaca3e0c453087d) (w 0x126423547c384d6 0x1f16103823e8933 0xfba3e3c37d0a11 0x77c2bb47c98696))) (q (q (w 0x70c0f087cb8c0a 0x1f2e36f87ca8f9b 0x1f3e28b85110e35 0x195a3e8c4b109b9) (w 0xe9417047d384c2 0x1f561cf839905ce 0xe723ebc3df0c95 0x12323ecc3a905ce)) (q (w 0x1bdc0c147db88aa 0x1f761bb82e08def 0x1f7e00f80250681 0xe623f0c0250739) (w 0x145414247e3812a 0x1f961bc82e0850b 0x1f9e1d283a905c1 0x9e23f4c2ef073d)))) (q (q (q (w 0xdc417047eb82be 0xa160d082848fdb 0x80e102815f0405 0x902102c0630391) (w 0x10ac24547ef84b2 0x1fce0ec848e8fe3 0x12223fac3f9087d 0xd2407e47f788aa)) (q (w 0x1fe637b825681fb 0x16062c585810029 0x1fee1fa833b0729 0x5840b28201056d) (w 0x120423e84028ffb 0x82410587aa8fff 0xe641b883f08413 0x56e0ad80148417))) (q (q (w 0xadc15a818f04ed 0x20061a982e08f57 0xfc2401c21b04ad 0xecc402c3f50642) (w 0x1daa403c2d505b6 0x1dae23d831b0672 0x72a404c42b091d 0x20362b6880b83c6)) (q (w 0xad2407c21b0521 0x15040ac481184d6 0x204e1a2848c8a83 0xd14404481583c6) (w 0xfcc18283f0902f 0x1a4407685ae9033 0x15ac0ef85f69037 0x13fa3e5c7cb08ea))))) (q (q (q (q (w 0x103c201481d8792 0x1c0e1d687028807 0xaa240fc37d094d 0xbfc1cc48218a1a) (w 0x17c2b14823873e 0x562413c5ed104b 0x13d4355452b8a56 0x20ae27886aa9053)) (q (w 0x45a28ac515022d 0x12ba416c3e30162 0xd441f9482f8436 0x130c28c4831828e) (w 0x1e3e28f878e9067 0x20d611784a3097d 0xd6241bc5230551 0xb5c1f783f1027a))) (q (q (w 0xc9c236483985b6 0x20ee292851888db 0x10fa41ec4b109b5 0xda41fc4e508aa) (w 0xad200dc01b0606 0x3cc1df4037826e 0xec41d782e09083 0x20061a788009087)) (q (w 0x13c418a80eb077d 0x111618a8444908b 0x462423c22f0515 0x3a408b484980c2) (w 0x156c091857e9097 0x213e176839e909b 0x12a2428c1950069 0x139c2fd48538436)))) (q (q (q (w 0x1584030833690ab 0x2166075811690af 0x182a42dc0610235 0x148428d860508be) (w 0x217e05c838890bb 0x203a430c0b9022d 0x6240c14863835a 0x219e071882c90cb)) (q (w 0x21a60bb826f04a9 0x182c435c4e90a31 0x20bc2f784c50972 0x1812436c4a70c12) (w 0x106a377c7c90dde 0x1804302886f8856 0x21ce0a2873490e3 0xde443ac447094d))) (q (q (w 0x146243cc39510ef 0xf7428c487b89ce 0x13441ee885e90fb 0x17b442fc5f705ca) (w 0x13400a487f8c02 0x87407d81bf00f2 0x20bc41c846f06b2 0x112c1f883ef095e)) (q (w 0xde416d844708e2 0x17fc2e0837d0972 0x17e443f88750bea 0x11ec2fa82f510f2) (w 0x50c1ac40798bf6 0x6fe23883ef07e2 0x21d4237c2db06fa 0x1e41d083a30b06))))))) (q (q (q (q (q (q (w 0xbd443c85f90c12 0x46a03cc47b0bea 0x1bbc30045c18172 0x1e622480788ddf) (w 0x11261ca80230731 0x12c4377487790ee 0x1bbe304837d06f2 0x21b630084a110d9)) (q (w 0x21b443cc447095d 0x1e443b876f10ea 0x21c417285f690db 0x1804377885e90ff) (w 0x17e443685ed10ea 0x1bbe03c85fb10ee 0xe8c2c1847b08dd 0x17e443a83a10c12))) (q (q (w 0x1e6377807910ee 0x1222237c1970571 0x7ec15b46ef8686 0x21b60a282b490bf) (w 0x1e243bc26109c1 0x2174304407988f2 0xbd41ca407980f2 0x8bc26048818892)) (q (w 0x118443a85ff1107 0x1e42ff85f505c2 0x21d6010818280f3 0x21e2442c25104a6) (w 0x2c41c4407980f2 0x58443a48798b06 0xef243ac25104a6 0xb941c2488781e6)))) (q (q (q (w 0xc9c19183ee9113 0x215443e85fa9117 0x17dc3058609098a 0x1184304885d08f6) (w 0x22360a1858290fb 0xfba43ec87d0c01 0xb841b7888f86e2 0x1e443e85ff0bea)) (q (w 0x114c302842b0dde 0x11c4300860910ba 0x2176135825080f3 0x1e243ec09904a5) (w 0x1bbc1f7407988f2 0x224607183bc8ddf 0x45a449c47b1101 0x4f42b04895815e))) (q (q (w 0x225e1a1834507e6 0x1462166c53f0599 0x12ba29fc4e707be 0x14fa441c4a71106) (w 0x181430484c50a42 0x106a44cc5fb0c02 0x20f4282441b85ca 0x1e423d88810742)) (q (w 0x10ac26285210bea 0x182c30086050c12 0x4b4154483d9132 0x148426d489b84ca) (w 0x182444ec42b098a 0xd440a286e2913f 0xfbc1f885830686 0x148444f83a10746))))) (q (q (q (q (w 0x140c25885f90c12 0x2264305883d0e6e 0x17d4170860100f2 0xcca41ec6050bfe) (w 0x11c441e489980c2 0x210627a8840907b 0x136a449c5f51125 0x18142c1842b0746)) (q (w 0x131423d8471037e 0x182416d88930bf2 0xdf41bc84b10c02 0xe9441e41bf907a) (w 0x11ec238887e9127 0x17e425383f90c02 0x21fe0df86091126 0x18142fc842b0835))) (q (q (w 0x11ec23885f71102 0xfe430486010bea 0x6fe43f81bf094e 0x140a20dc3a51101) (w 0x182c43fc4b90796 0x18240df88938a36 0xfd20dfc079107a 0x140a41ec3f306ee)) (q (w 0xbb41ca489f8e6e 0x6fe23c81be9143 0x17e4268853f0bf5 0x1cdc28448a38c02) (w 0x17fc451860b114b 0xef2451c0790bea 0x139c2d183dd01d6 0xf441e1835b0c16)))) (q (q (q (w 0x17d41b082e1079e 0x17dc2fd88a30bfe 0x18220dfc1bf08f6 0x182a451c601098a) (w 0x228c28c84e70a12 0x11ec2fb85fb07ba 0x182203cc079037e 0x181403c81bf8a42)) (q (w 0x1842b0407988e2 0x101616584049147 0x100a116c0930459 0x554113440382ae) (w 0x6060a88180844f 0x12fa1b4c2c906d1 0xb1417944bf882a 0x8960aa822485e7))) (q (q (w 0x6ba1b5c2c906d5 0x54c0d841af82a6 0xc6616383188363 0x12f217ac2c505e9) (w 0x55411144bd882a 0x8860aa82208447 0x130238cc4150e31 0xb1c18d44c1882a)) (q (w 0x11ae209846a8637 0x10ca21ac4110869 0x104421c44338822 0x10de20884368873) (w 0x1ffa3ddc4150f75 0x105441a47ff82ae 0xa5e2748296906b 0x83a218c4090861)))))) (q (q (q (q (q (w 0x102c22e420f829a 0xd7e160835e8817 0xff20b9c14b02e5 0x53c1ff43fd829e) (w 0xe9e05e83a687ff 0x1ba222ec4130931 0xa943e5449987be 0x1f2e05f88688dd3)) (q (w 0x1e420eec52103b9 0xf3441c479189d2 0x1f563ac87d49073 0x2122434c4e70771) (w 0x135428c48a787ca 0x22ae09384989153 0x562000c52d0001 0x14d40ac452d8a66))) (q (q (w 0x14ce2ab854682b3 0x15220acc55902b1 0x15542a845358aaa 0x62a280008a8f) (w 0x52166c5450599 0x55c00a415182a2 0x54e0a9801482af 0x520aac1550029)) (q (w 0x173400a415d82ba 0x15262ef80148a8b 0x522a8c5e50029 0x168400a45558bc6) (w 0x15662f480148aaf 0x522d0c5e10029 0x1c0b540158abe 0x36006816a800f)))) (q (q (q (w 0x5aa008c01102d5 0xb0c1fe416b8b9e 0xffe16183fe87fb 0xffa1fec40707f9) (w 0x199c2ed43ff880e 0x173616584028abf 0x20d22e7c40f0ffd 0xb2c0ab45db86e6)) (q (w 0xaee15d854482af 0x11720b5c66702d5 0x19ac2a4445d8646 0x152633a85508a8b) (w 0x155a2a8c6730aa9 0x19e42ac45558b56 0x156633785a08aaf 0x1bea00ac5690029))) (q (q (w 0xf8c43045a18992 0x1786163876a8bbf 0x1b8a2f1c3df1081 0x1be430445e58a42) (w 0x1e623c80788bd3 0x17ec278876f0a31 0x146c30084c50c06 0xe5419d88808ccf)) (q (w 0xfbc30586090cce 0x129c1bc84b906fa 0x199e03c85f50806 0x180c371c4f10a31) (w 0x17e426886fb80f2 0x17d42ff82e106c2 0x124c302476b8c02 0x1dac30488930a42))))) (q (q (q (q (w 0xd841b7876f07de 0x17fc170866706e2 0x552333c5fb0bea 0x1bea3b5c00d000e) (w 0x18042fd83df098a 0x1dbe1ef85fa8df7 0xee237dc6fb0c11 0x27c25447ff862a)) (q (w 0x11c0d8483586d2 0x1404c87f89083 0x224e02380f890c3 0x1bac1de48ad851a) (w 0x22c614a82aa915f 0x1422459c0f30505 0x22de1e788b588ca 0x146c290860b0c0a))) (q (q (w 0xf02333c6670c12 0x199c37d48b9862a 0x6fe0df86048ccf 0x207a37dc0eb0bbd) (w 0xdcc257481f86e2 0x146c30448bb8952 0x22fe05c8240917b 0x20fa42bc14710ad)) (q (w 0x17dc30288c1862a 0x1c32461c47f08e6 0x108c1ca48c58702 0x17ec4618602918f) (w 0xf2c40f83f90c16 0x231646285189187 0x13c446388c98bf2 0x231c1d288c8918f)))) (q (q (q (w 0x131c28c48c789e2 0xe5417183309197 0x17ea198c8cb0bf2 0x17fc1708603118e) (w 0x231e03c86670bea 0xcc2465c47f0bed 0x18242fb85fb062a 0x230c1bc83ef0686)) (q (w 0x129c25c860b09ca 0x17fc1708667118e 0xcc603c86030bea 0x139419888a11191) (w 0x129c1bc84b90c16 0x17fc1708603118e 0xcc603c86670bea 0x1b8a461c0b11095))) (q (q (w 0x17ec463c6030e1a 0x17fc170833106c2 0x1dc2198c0790bea 0xcc6333833108fe) (w 0xaaa466c3f9107d 0x2072467c6df0ef6 0xf24422481d8536 0x228e451833291a3)) (q (w 0x204a469c8450c05 0x1812409c5610dbe 0x4f440948d588e6 0x160c36f86f09027) (w 0x235e04c83688de3 0xfca44cc3451131 0x23661e88351027a 0x168c1e888971146)))))))) (q (q (q (q (q (q (q (w 0x180c18a860511a2 0x199c46580790662 0x232e18a88ca912f 0x1dfa46dc4c90a31) (w 0x1dfe0068011000e 0x2376103835b0955 0x225e3338473112d 0x210246fc079118d)) (q (w 0x1424146828b08d2 0xc5445148e1879e 0xd0c1a883470bee 0x228e19880790c06) (w 0x11fc2fb889911a9 0xf3c46588310ac2 0x182c1e785089197 0x238246ac331112e))) (q (q (w 0x1edc2f748e18436 0x168c46d85ed11c2 0x17dc46a84531026 0xfcc08f84f108fe) (w 0x199c46585f104ca 0xeac2c186090c06 0xcc41e788a307de 0x181446f88970c16)) (q (w 0x182c1e788b500f2 0x20b203cc331112e 0x4a4416433181d6 0x1bf610386fc9027) (w 0x17ea44bc21b0519 0xbc41cf407980f2 0x6fc3b780789147 0x229a03cc66708e6)))) (q (q (q (w 0xc5443441bf8246 0x21a607683bc8ccf 0x1e430384ed0a31 0x182403c86070986) (w 0x4e437885f09197 0x20cc30446f1827e 0x13b441948d589da 0x1804132871a91bf)) (q (w 0x238607581188e37 0x11cc44048e380c2 0x22261ae888891cb 0x452473c4b31139) (w 0x138c41948e980c2 0x232e46585fa91d7 0x3ac08a48ed8ede 0x21264248560822b))) (q (q (w 0x115e22c84570a81 0x177a22cc0b10235 0xf241de454181c6 0x27c43048ef81d6) (w 0x181423888d290c3 0x4f408f86f091a7 0x23c627683b88de3 0x2a2479c26d006d)) (q (w 0x180a048c1110122 0x6cc20548f58ffe 0x17fc3bf41b3887e 0x10fe1ad87fe8817) (w 0x1dfe1ea83d705c1 0xdaa1dcc35b0771 0x23de1ce83950132 0xada47cc35b0779))))) (q (q (q (q (w 0x11e430148fb83fa 0x94a47fc45511fb 0x11cc300490184d2 0x129a481c519098a) (w 0x12a2482c4b906c2 0x242610989078976 0x153a451c0c71145 0xba41ca454f8a5e)) (q (w 0x2436259879e9217 0x21d2487c4b11139 0x23f243ac4c10e32 0xb8247ec5fb09e2) (w 0x3dc147491185d6 0xfca48ac1ad1227 0xec443c49179002 0x233c2f848798742))) (q (q (w 0x168c3bd889a919f 0x17c409788ce8ef7 0x223244dc5610b46 0x1dee2f8889b0ef6) (w 0x1b7c30088ff0919 0x1e41a183550bca 0x98c0f382a6911b 0x13f425b84b508ae)) (q (w 0x1bc43bd426389fe 0x182c42a88c8854f 0x12d60d3828e88af 0x1bc648b83a507e1) (w 0x1dee16b82fd11ed 0x182430588eb0c0d 0x232c1d4872c9137 0xb5c17488f69197)))) (q (q (q (w 0x181444683f4919f 0xea430586090e5a 0x223622b889b00f2 0x18242fd84e71205) (w 0xa9c30248eb8c16 0xa9e304888d11d6 0x1be4300847911e9 0xe541ad88550bf6)) (q (w 0xfc41fa83c305fa 0x1e41d4860b0c12 0x17ea22bc4571136 0x51c2d1856111c6) (w 0xa9c22b811f027e 0x181c46a85fa854f 0x2156471856088af 0x17ec4658471118d))) (q (q (w 0x226e10d8250911b 0x10ac2f287f3056d 0xd0c1aa84790c02 0x18123f9c60500f2) (w 0x964270471b8e36 0x10ac38d85f1056a 0xec42c184790c02 0x180c3f983f50742)) (q (w 0x17ec304851909e2 0x2234302845700f2 0x180c18a88988e37 0xfd41aa84790ac2) (w 0x131438686010752 0x17ec44686050e36 0x1c3622b80790c12 0x2aa38dc2e510f1)))))) (q (q (q (q (q (w 0x23e06f80e1011e 0xcca3f9c3a91191 0x180c0308879862a 0xd5423c888d8ac2) (w 0x131430083ef0686 0x115c03c86090a32 0x115c03c87f30bf6 0x50c42a85a28fe7)) (q (w 0x2156386811f0272 0x47c1c383b51059 0x18241d185130e1a 0x17ec42a85830162) (w 0x2b442d48558fe6 0xfbc1aa842f0ac2 0x115c03c88550bf2 0x1c6a42ac70d023e))) (q (q (w 0xea42fc87f30a26 0x1c6e22b807910aa 0x1fcc38d88fd0c01 0xe7405688588e37) (w 0x1464262860105d2 0x1e430488c50bf2 0x1c341f4811f08ae 0x1c6c2fd83d30b46)) (q (w 0x50c42447f3854e 0x6d422d4855823e 0xb3424784890aa6 0xeec4388313065e) (w 0x12ac254835b07f2 0x137427084b106da 0x99444a85ed0436 0xbe427b85f30bfa)))) (q (q (q (w 0x160c28983c3023e 0xf4c2d180eb10aa 0x1c3423886050856 0x13c430184790c02) (w 0x1fcc27a85ef00f2 0xa9c22b871b0bf6 0x51c42441b58c12 0x17ec07581b50be2)) (q (w 0x47c38d83d30b46 0xe720dac2a70e1a 0x38c08c42a785d6 0xddc19086e0859b) (w 0xdb623185088627 0xa2c147809b0449 0x101623c84048777 0x142222bc21904ad))) (q (q (w 0x132c444445b88d2 0x86c0d3828a8913 0x1386233850489bb 0x22122a9c835094d) (w 0x118c28245ef8436 0xae40c880348bfb 0xb8423085088dc3 0xb5c17388f68e1b)) (q (w 0x10b40b7841c8e37 0x10b609d82b482df 0xe623f9c31d0fb9 0x102a41ac367018a) (w 0xc743f6440b83f6 0x212616d846a8fdb 0x146242ac35d070d 0xd9c1ca48598e12))))) (q (q (q (q (w 0x1c5c146487185ce 0x133405888549113 0x231e1e484fc918b 0x17a2464c7370e19) (w 0x11fc301860109e2 0x17ec0da85f708f6 0x17a607588a6836b 0x1412465c4bb0a0d)) (q (w 0x22f40da48d58976 0x238e45a87e6917b 0xfcc42b82e50bf2 0x148c2f885ff0bea) (w 0x6d430485210c0a 0xc541ae88f090af 0x126c0fb840a91d7 0x181c2a984bb0a02))) (q (q (w 0xea418585f911d6 0x215c1e183cb0e6e 0x18043018403062a 0x17c4302847308e2) (w 0x17d430485230a42 0x6d445e860b0bfe 0x234a201c5fb0bee 0xf4c2d186090a42)) (q (w 0x182c20183ef0786 0x6d42fb85fb117a 0x11c41ab888c8807 0xd0c30485210c0a) (w 0x17ec0da85f70806 0x148423a86048807 0x6d60da86090806 0x44a201c1bd0a09)))) (q (q (q (w 0x2640a8440b81ae 0xbbc1ce45a38042 0x180e27386188bff 0x722305c4f10c3d) (w 0xeac1ce48578336 0x22f61328624911b 0x189a469c04702a5 0x139429448eb8546)) (q (w 0x23c60f082aa8a53 0x607780f10001 0x3be1e883cd05c1 0x342e240f187de) (w 0x142247ac61b0022 0x23ac2d248fd8796 0x23d2475c3d1079e 0xdbc25348f5800e))) (q (q (w 0xdbc46b48ff86f2 0x240e10b828a91af 0xfca47ac61b11e9 0x9cc15c4919869a) (w 0x9c415a491b83f2 0x247e0fa82b6923b 0x43a490c21f0519 0x64400d492381ea)) (q (w 0x248a00dc0850112 0x26c14540a38146 0x133442a4191851e 0x248e23c861e90ab) (w 0xefa492c0ed0f21 0x9cc47a4927862a 0xf7c08c492984e2 0x684220492b81d6))))))) (q (q (q (q (q (q (w 0xbbc03883408883 0x24be0b681ca925b 0x24c63eb82650e01 0x24ce1ca85a30739) (w 0x88249ac09702a9 0x24de25784a7045e 0xe7c1cc82ff05e9 0x1fa41b7839c9273)) (q (w 0x63c15a493b85de 0xba4170493d8402 0x25060f18564927f 0x71a4a1c22f0a09) (w 0x5c420f494583b2 0x25260fb82b2928f 0xc0618583010739 0x110a4a5c0630395))) (q (q (w 0x176c282494d88aa 0x253e147828d0896 0x7224a8c2e90739 0x1444155495383c2) (w 0x255e1e680fc92ab 0x2cc3d6495987ea 0x256e0ef82aa8f5b 0x20da0e0c1c10019)) (q (w 0xd1437948378526 0x147443546f38a4a 0x1ac02f856a92bb 0x1dc63b881b492bf) (w 0x46a4b0c345091d 0x3a42d6496380d6 0x16e24b3c62f12cb 0x1a424b4c63b01d2)))) (q (q (q (w 0x191a4b5c61909aa 0x1c2a4496d80d6 0x1a2a4c6bb001a 0x1daa4b7c1ed03d6) (w 0x17224b8c1ed03d6 0x25ce31a800d000e 0x25d600680070bb1 0x154a4b9c01112e5)) (q (w 0xdaa4bbc41505be 0xdf425f497986e2 0x14cc1ff497b8a0a 0x3400885ca8a67) (w 0x1c624bec64d000e 0x19224bfc4a91176 0xdb24c0c64f05ca 0xda24bdc46312f6))) (q (q (w 0x1f1c25f498386e2 0xc9c23b846a8f8f 0x1c7c28385050362 0x261e115828a930b) (w 0x12a225ec7c70979 0xc0421b47c78b9e 0x262624089388603 0x14be297854d07f9)) (q (w 0xf441f983250225 0x262e1b389388a9b 0x95a45cc35b1171 0xd8c170498d82f6) (w 0x1e9c112828c86c7 0x15f42598578931f 0x264e1bb85069323 0x265623884730b99))))) (q (q (q (q (w 0x265e1f8880507b1 0x6ac4ccc32708d5 0x261c4cdc5070a0a 0xb5c1ec499d8466) (w 0x268640c899f85aa 0x268e490809d0955 0x266628289990a0d 0x3224cec99d0569)) (q (w 0xb824d2c3990892 0xfd24d3c35106aa 0x26a6247811f0686 0x14224d5c1e10fe1) (w 0xf7446f49ad88be 0x21a627a8868935f 0x10de24d8473086d 0x14124d8c80107dd))) (q (q (w 0x257c0e449b388be 0x23dc00282f4936b 0x14743fb49b786d6 0x26e64bf82528fef) (w 0x21c09d803d00b5 0xf616a83030116 0xc0e31f83a30b0d 0x26ee31283a30b09)) (q (w 0x26f62c083a30aad 0x7b44dfc26b0571 0x270e0f582b29383 0x9541288097044d) (w 0xf2c235850a938b 0xc2401a450b85b6 0xb54421872c806b 0x27260f4848c938f)))) (q (q (q (w 0x48444a49cb8a4a 0x3a40908118912b 0x16e01f805a939b 0x3f24e7c06b0239) (w 0xfd24e8c3f3074a 0x1c4428c49d38fce 0x8024ebc4e913ab 0xa0a4ecc801134e)) (q (w 0x18524edc29b01d2 0x2b408e49dd80d6 0x173e16585ce93bf 0x168a22ec1bd08b9) (w 0xe3c46b45a38592 0x25e604e897891af 0x24a2236c41308d9 0x4dc48e492984da))) (q (q (w 0x246e0a0891a93c3 0x1fb23f9c2c70fe5 0x147c45847ed8592 0x1f6e28e87da9163) (w 0x14a23b5c0110ed5 0xf6c42a45298a3a 0x2156063898c87b7 0x23ba422c3dd1089)) (q (w 0xf7446848ef87be 0x1dee182877a91a3 0x1222385c3df0e15 0x13240b7448987ba) (w 0xcc6090833082df 0x25ea2e0c3e30b81 0x13cc220497b82ca 0x263629089aa8883)))))) (q (q (q (q (q (w 0x220a381c0090e05 0x13a440e48838f06 0x2436275890c903b 0x20ca4cec1651339) (w 0xf9444c49ab8a36 0x23161ef88c49133 0x14fa1f1c3e308b1 0xf8447449e38992)) (q (w 0x27961f2851891d3 0x1d24f3c51b0a31 0x33a039c0730006 0x1daa03ac0cd000a) (w 0x139c47740cd82d6 0x1dae2418988819f 0x2432477c21f1345 0x138c4d5490d8a42))) (q (q (w 0x268e1ee86e29313 0x278a4d5c51f10d5 0x149438049e38a36 0x27ae0dc846a93d3) (w 0xaca4f6c2330565 0x12418d49ef8f26 0x25ce31a897293e3 0x130645d84c10951)) (q (w 0x60a4f9c2670565 0xe72113c227000a 0x27425749f585ea 0x1b2421586dc93ef) (w 0x10c62a7843093f3 0x25bc00680110a89 0x155a2a7c1ed03d6 0x1af4003800d0022)))) (q (q (q (w 0x7ac4fec26713f7 0xdcc1cc49ff831e 0x280e04a80f89403 0xa32502c0950191) (w 0x21041464a07812a 0x93a504c1650f16 0x93e00280950306 0x94a505c1fb0f85)) (q (w 0x86c4bf4a0d8186 0x13040bc85cc941f 0x119c25e84e09423 0x28561e887e69427) (w 0x226a50bc3450fb5 0xa2a50cc5ef0312 0x10450dc1d7048e 0x287e00280f8943b))) (q (q (w 0x1c006801102ad 0x8440664a21881e 0x289600881509447 0x289e2bc83450d15) (w 0x28a62de83c90d5d 0x1e2e3c581cf0565 0x644147804901f1 0x26ee4dd86168093)) (q (w 0x14a2515c3c90a51 0x10142284a2d8546 0x7d40fc8a22880b 0x28c610d828a945f) (w 0x94a144c0f50511 0x8610d889b0042 0x1412519c2330951 0x25e428344bd897a))))) (q (q (q (q (w 0xbfc3ee49798bb6 0x1f761cc839f0eb2 0x28d60d38a3112f5 0x12fa51bc3d301f1) (w 0x21264cc84bd1092 0x40407c4a398466 0x28f623e89989477 0x258251fc0950521)) (q (w 0x6f425e4a4183c6 0x3141294a439092 0x291e0a282b8948b 0xf7c2c84a4984e6) (w 0x3400885809497 0x29362c980070b26 0x4400680070ab1 0x1843854a4f8d6e))) (q (q (w 0x44003815294a3 0x9ac51084c094a7 0x3400385d094ab 0x185252bc6830022) (w 0x16c252cc68502e2 0x4643858a5b81d2 0x297e1fd844094bb 0x110a530c05f0395)) (q (w 0x296a221c4f30342 0x1cdc1f84a5b81e6 0x178e18a85e294c7 0x1a2a532c4770369) (w 0x2bc2c74a6780c6 0x134c20f4a698172 0x297c353441f82e2 0x43c01d805894bf)))) (q (q (q (w 0x3ac2d3403b8226 0x161c058863080b3 0x1614058861694d7 0x21e430a4a6d94d2) (w 0x3400a48798c3e 0x44003854494df 0x6d2538c6b5001a 0x442a44a738ede)) (q (w 0x29d602f892a8a93 0x1c52462c3a31189 0x5c43634a7780be 0xf9419b4a798c4a) (w 0xb94035833694f7 0x29f605c8242866f 0x54a53fc217120d 0x72a540c0bd0182))) (q (q (w 0x49408d4a8380d6 0x2a1e02f811a950b 0x10e02180390381 0x1b7e3e686df0ca5) (w 0x1b520ffc18f03fd 0x11023e6c5250a46 0x1984421444188aa 0xeac34a85af07a2)) (q (w 0x2a2e09485949513 0x220a546c1f1056d 0x2a3e16582c905a6 0x12aa548c1a51461) (w 0x25c1cc4a938436 0x2a5e1bc83b2952b 0x2a662e7844f0361 0x1faa54dc2e50669))))))))) (q (q (q (q (q (q (q (q (w 0x13d41df47eb82ca 0x2a7e5368116953b 0x3cc550c05f0231 0x12cc25b852e9547) (w 0x2a9607a828c896f 0x2a9e24584d709f5 0xaa2554c4e70d21 0x26aa555c2950a3e)) (q (w 0x1dcc28c49ab8ee6 0x22ce4598690955b 0x269a557c34d07e9 0x2ac61fa83f1079a) (w 0x26aa559c8d91086 0x192430b869709a6 0x15b455985ae9357 0x18c424089aa956b))) (q (q (w 0x4ac0928ab49357 0x163c3308695023e 0x22ec1b44ab58252 0x22e434c4ab7895e) (w 0x19fc2e7847d095e 0x1dcc07984e90906 0x4dc15b48b98d22 0x201c118803a9573)) (q (w 0x22e43184807856a 0x22ce27488b29173 0x27840f681eb0a6d 0x16bc54f8abb9572) (w 0x1dcc07988b30536 0x1a7430b820d0d22 0x8364d588b90c62 0x48c2c789e10b5d)))) (q (q (q (w 0x7ac2b68537024e 0xadc459c1ed03e2 0x836106811f1356 0x210a45cc29b1455) (w 0x12643484a2b868e 0x8ac29b4abd94da 0xadc15a81ed03d6 0x18c455d8abc957f)) (q (w 0x276c2d74abd9356 0x81c31884e9157a 0x47c55f49db841a 0x8364d5820d13b6) (w 0x1a424d5c84307e1 0x14944ea49db89ea 0x1a443b984f50c92 0x275631884770d36))) (q (q (w 0xab255ec5230a31 0x3f41f74abf8a4a 0x2b0e23b869a9583 0x44a562c1b90a11) (w 0x269c03e8ac786f6 0x269a03ec3f107e6 0x2b261f883f3075e 0x201a565c73b0a31)) (q (w 0x2a7a403cabb027e 0x141c11982b5028a 0xad40a2858e9577 0x2aea566c25904c2) (w 0x201c2d780e90ee6 0x7b429b88b303e2 0x9c4436480783d6 0xf4c40d8a9f1577))))) (q (q (q (q (w 0x14dc45988070ee6 0x1a8431881eb03da 0x2252106c9d5041a 0x225430b480781d2) (w 0x16bc07481450b1e 0x275410682b7027e 0x22c2106c7730c62 0xc54221489583c2)) (q (w 0x90a459c4550887 0x146c4eb49d594da 0x1dcc31886a10d3e 0x2a7e0fb853693af) (w 0x1f6a567c4710d35 0x1ac0e64ad18686 0x2b5625c850695a7 0x2ab2567c1e1159d))) (q (q (w 0x1c4434f86490a46 0x24660a3891895af 0x2b6639d887314d9 0x185a56dc3a107dd) (w 0x9cc54f49d593aa 0x51415a8abb056e 0x2a7c38889d4953f 0x5c4239869693ab)) (q (w 0x2ab4290869b13aa 0x275630b87110d3e 0x51412c89450571 0x4724a2c2610b1e) (w 0xa0410480690e76 0x197c4a2819f033a 0x8dc12f85d30d26 0x163c439867f0472)))) (q (q (q (w 0x2754330869504c2 0x8342fc86170c62 0x1a656b869f13ae 0x1464330869515b1) (w 0x9020cec6170482 0x1a6c54f861714da 0x185c566819d0a42 0x2b5c388869f13ae)) (q (w 0x1a631889db00d2 0x2a720cec8950d35 0x11fc42c419f862a 0x83611985048413) (w 0x263211bc4c30d39 0x1ac38a423988a6 0x97e035870a8483 0x2acc22f846106b1))) (q (q (w 0x142439a83f31032 0x16bc2c783d30272 0xaac156829304ca 0x2b3c29186610d2a) (w 0x174e3848aca8503 0x120c23a819d0bf1 0x1a4e23985d2833b 0x18c40ce851f09d2)) (q (w 0x120447885f88e77 0x174c31882950a3e 0x13a40ce873b0d36 0x1a8432486310a3e) (w 0x13d423a8692833b 0x1a7c29186310d22 0x120424185d28d27 0x1a7c291869109ea)))))) (q (q (q (q (q (w 0xa06140869e8ba7 0x82634f85230411 0xf4c28484530885 0x19fc47882930b5e) (w 0x17e414086990412 0x148c349869b0ba6 0x13d40ce86490d3e 0x2b220cec6310d22)) (q (w 0x1dcc0ce42098286 0xa0655a8648833b 0x139c354419d833a 0x138c356444389ca) (w 0x131c26686d88ba7 0x1cee0ef87b48d27 0xe2a44ac1a91225 0x15ba1c5c2bd0582))) (q (q (w 0x11544e5494580be 0x174e27385d29397 0x275627284e30d99 0x22fa4ebc2a30b59) (w 0x1ac2e049db89aa 0x1b6c27686b0953b 0x2ab6273864a953f 0x15724a2c9450b81)) (q (w 0x251437d85c100be 0x174e2e98a9e928b 0x1872000c0650001 0x1612032c4d509a2) (w 0x162245ec25b117a 0x294a12dc25b0fa6 0x3e23e9c16b001a 0x1b32529c011001a)))) (q (q (q (w 0x22fa54fc4ed09e2 0x97438048bf84ba 0x2c0d88190956b 0x152635d85489593) (w 0x1a1a565c5c10c41 0x812566c68109e2 0x544128420583be 0x191c0318566959f)) (q (w 0x2b66035892a95af 0x24ac2d44add8b72 0x16e415186d695bf 0x2b8e02080f895c3) (w 0x2b962dc80eb0d55 0x2b9e06687d30521 0xaa2574c92b0b79 0x268c2db4aeb853a))) (q (q (w 0x2bbe49586ae95db 0x2bc6147819101f1 0x149e2938aeb0a59 0x14b633189a30cd9) (w 0x1ac575caef0b79 0x251e172894695df 0x2712579c4e90d61 0x1c1428c4af582f2)) (q (w 0x103420484da95ef 0x169426485bc95f3 0x1a4405c861895f7 0x1aa427586ac95fb) (w 0x237c34e4a9f953e 0x287a57fc6910d3e 0x1c045704a1f8006 0x4453747018552))))) (q (q (q (q (w 0xa8c36e4a6f800e 0x174c28c4b018b7a 0x2c160ef8a769607 0x2bca567c155159d) (w 0x1ebc3674af389ea 0x2c1e261868a8f5f 0x2ad2584c25f0d19 0x131c45f4ab58a46)) (q (w 0x2c2e2a0828c917f 0x362552c2191549 0x5c42d0402b8056 0x1a4c11b869e961b) (w 0x2c3e54f8518846f 0x110c35884f10da1 0xddc1bf80da8887 0x2c4e41586ca9623))) (q (q (w 0xa32305c60b0c31 0x4c2a24b15842e 0x139c3554b17801e 0x11543444b198dae) (w 0x9743464b1b8d0e 0x1d343504b1d8c2a 0x1a5c26986168e9b 0x442aa406580ca)) (q (w 0x1b1258fc00d000e 0x1e163c28697099a 0x3400380110aa1 0x2c8e278864a9643) (w 0x2adc592c09d0519 0x2ab432c4b27895e 0x1d763ae8518955b 0x1f4a594c4ed0c95)))) (q (q (q (w 0x13cc5274b2b836e 0x7ec0664b2d92e6 0x1b42597c73d1092 0xc5444c4b3189d6) (w 0x3340088ab69667 0x18e45518574966b 0x2cde38985189547 0x9cc49484c913f5)) (q (w 0x132430c4b3984e2 0x38c08e4b3b8d5e 0x2cfe0b28998967b 0x2d0636784f10d5d) (w 0x2d0e36084f10d4d 0x1aba5a2c49f0735 0x1b3c36e85bd124a 0x13a431c49258c7e))) (q (q (w 0x2d2607488a6968f 0x2d2e27984e50c81 0x2d3631d81a10d95 0x1b725a7c4430a31) (w 0x14625a8c6270992 0x2d242bd4b53846e 0x5840b2820096ab 0x2d66035862e96af)) (q (w 0x15aa4a0c9410c75 0x18ca5adc68903c6 0x1cba5aec5a71256 0x2bce28c872f95e6) (w 0x1b6a435c86b0dad 0x18f25afc4ef09d2 0x2d7e5af864109c6 0x15ba5b0cb3b0a31))))))) (q (q (q (q (q (q (w 0x139c3534b6389ce 0x2d8e5b1857c96cb 0x1a32554caa90d41 0x257c08c4b67898e) (w 0x206e40d863096d3 0x189a551caa30d51 0x48c49546038c06 0x18f25b6c05f16d7)) (q (w 0x1ab25b7c4ed09ea 0x2dbe5b7863309de 0x2dc62c884f50b0d 0x18845b9c4c90da9) (w 0x1614269859496eb 0x1644276859a96ef 0x186427a860c96f3 0x7d40fc89fc96f7))) (q (q (w 0x25d24fec2b7056a 0x2c42ce40118022 0x280c1294975898e 0x2c8635c8b2096fb) (w 0x42493c4f1124d 0x1f4c14540118d4a 0x2e0639e8a2316ff 0x46a2b8c57114dd)) (q (w 0x2a842b64a6f92be 0x2e0e26385369543 0x2e162c883e30d21 0x2e1e2df8ad90d1d) (w 0x19fa395c26b0e55 0x131c3484b6796ce 0x18c2b74b898d5e 0x1aac2b7880b0d02)))) (q (q (q (w 0x2e364c485489717 0x2e3e34d84c70da9 0x13fe3478b1b09fd 0x42c088837f0151) (w 0x4460fa82b08217 0xf8a58dcb4b168d 0x12643404b4780be 0x2e4e23f87089723)) (q (w 0x94c0658095112d 0x1462065c21b0042 0x13cc31d4b9596de 0x5945094b978d96) (w 0x17bc4ca8a0e9427 0x2cc436d45ef88e6 0x2cc628c89d593aa 0x1b425ccca2f1109))) (q (q (w 0x146458dcb4b1636 0xe7c01289389697 0x1ac4b34b9b84aa 0x268a4b3c11b022e) (w 0x33452a4b9d898a 0x4ec48f4b9f84ce 0x18dc262863e9743 0x15bc07985649747)) (q (w 0x2e9608d811700be 0x28460b08a1110b9 0xaca52ac26714a9 0x137452a84791432) (w 0x2e9e21285cc9433 0x86c1298803141e 0x31406381569753 0x17ac5c689fa9757))))) (q (q (q (q (w 0x130c26286c4971b 0x2ebe5d08b8c975b 0x15ea5d8c4cb0db1 0x1b4a5d9c5790986) (w 0x1b425dac6d71312 0x2bd25dbc6410342 0x2ec43634af582c2 0x8445044bad975a)) (q (w 0x2ec65da86d49413 0x27545dacbad0a31 0x2eee26186d49773 0x2c1c3464bbd8da6) (w 0x2efe26586c2960f 0xbb41ce4bc18da6 0x126c21788a49787 0x1fe2452c46703ee))) (q (q (w 0x242445280cd000e 0x11cc1808759132a 0x22960808a1e8603 0x340b580071449) (w 0x100e2018998944b 0x2f1631784f50d01 0xaca414c8290c75 0x2f1e12888850312)) (q (w 0x28063dd8a01097d 0x54a5e4c13b021d 0xb24430826b0042 0x113c484882f0fa6) (w 0x11c39e848509ba 0x2f2e518821b051a 0x142415b88a502a5 0x28043ee8506914b)))) (q (q (q (w 0x2e660fc8b98979b 0x94c12a81891445 0x22920c4c73d0566 0xa340db81b9013a) (w 0x86c5488a31105e 0x1b2c53b8576914b 0x78c38a4bcf8c76 0xad25e9c05f17a3)) (q (w 0x6f41004bd5823e 0x206e40d8aa097af 0x1b6a550c8330a91 0xdd41164bd99066) (w 0x30c506839901ba 0xdd627486f8845b 0xac25edcb5f1769 0x89c4e242b183f2))) (q (q (w 0x1be435a4227910a 0x2ed658d8bb4938b 0x16c25eec4f30df1 0x13025efc84b0932) (w 0x86c44d8a09084a 0x6944894be188f2 0x2c7e2d98b1e97c7 0xa2c146824f1125)) (q (w 0x93e39e89491446 0x1aaa449c4c50d69 0x13442d74be58a52 0x10944bf4be78b6a) (w 0x13143674be984ae 0x2a3c0ae8b9e97d7 0x21a22afc55f04d6 0x18c3464bed86b6)))))) (q (q (q (q (q (w 0x299c2bc4bef8af6 0x27c618e89f094cf 0x153a36fc1c30dbd 0xf8454d454f8d6a) (w 0x2fc627884449537 0x271a503c097140d 0xf8419b49c7859e 0xf8626a8a7c866f)) (q (w 0x21b23cac4c70f29 0x8441464a7d84e6 0x1fc629087f097e7 0x141a3d4c4e90f51) (w 0xbf401e4bf58796 0x10262048430807b 0x12da218c4c90f59 0x4d4559414f829e))) (q (q (w 0x1eb60958a86896f 0x98a543c3e512c5 0xb644e342638a4a 0xf761ee8926938f) (w 0x53a493c4b917e9 0x148c39d414f881a 0x1cee2688946881b 0x1ed23c5c2670f15)) (q (w 0x2eb458147b58a46 0x2ace0dc87d2928f 0x27ca581c0cd16fd 0x131c2b64b7f96ae) (w 0x2fd65b38bef00c6 0x2fde2b684c70af5 0x1a6a5c1cb8313f5 0x1b3a5fcc69917a2)))) (q (q (q (w 0x2fe426386d517a2 0x2f463a88bf517ee 0x26fa5fac1b70361 0x99c15a49bf83f2) (w 0x2fee0ec82b697f3 0x2ff628c84f50021 0x166a4a1c4951285 0x167a5ffc579168e)) (q (w 0x1464271857d168e 0x1a725ffcbff046e 0x8dc5ff86a10eee 0x1dde08f8147028a) (w 0x32e26e8a550195 0x86c14680e30a29 0x86c06545159636 0x145423d8a6e8197))) (q (q (w 0x165c0658a6a8a2b 0x2c42cf84e509d2 0x51c0a285190a2a 0x18c228ac11f0eee) (w 0x139427486990196 0x1ddc28a86a10a32 0x78c50b40cb828a 0x17c4ba811a8a2b)) (q (w 0x46c0568ba88c63 0x11e402f86311036 0x514065870917ee 0x47c3bb813f028e) (w 0x6e459787c28197 0x1cf4147828d1566 0x13b42b74631897a 0x2de422c805f0af2))))) (q (q (q (q (w 0x51c08f8aff0a32 0x2e9c12b4459828a 0x3e40098095114a 0x28c414680470362) (w 0x70c57b80958436 0x159427a856e8eef 0x259e05889668f87 0x156c2c38b490b19)) (q (w 0x2f2c40d89670afe 0x1ddc238847908f6 0x116409f8147028a 0x1166065811f0386) (w 0x254239847f17a1 0x8dc23c813f028e 0x70c06584590e12 0x11660318a9a8197))) (q (q (w 0xeca3bbc2c9094d 0xc6240dc3f5107a 0x16fa18cc40508f6 0x3dc0aa483d81da) (w 0x556147828b0322 0xfc2144c2190511 0x16424b3c3cd158e 0x15724bac56f024e)) (q (w 0x174c5a94ac7824e 0x1ab45b685ba95ff 0x4842df4b2f8af2 0x2db609085b89693) (w 0xfd2425c1211095 0x4845634ba79086 0xebc48b484d909a 0xad2563c3f1122f)))) (q (q (q (w 0x288c1454bff8196 0x12f452184631566 0x1eec2834c018e7a 0x2dbc5a94c0387e2) (w 0x2ffc13582b71802 0x2ffe0658aff17f2 0xd745c0886912e5 0xf0c1e98011163e)) (q (w 0x1cac3b685491806 0x1db4395853717f2 0x32c57f8bf917fe 0x2ffe065881095ff) (w 0x86c51881b714a9 0x2c844ae897294ab 0x18ba602c2670bd6 0x205c3174c07942e))) (q (q (w 0x14ba605c6371813 0x11040ee8297080e 0x302c2b241dd88aa 0x2a6a14bc63f0c76) (w 0x25843474407868a 0x1464274857d13f2 0x11e423d829710d6 0x76460281f51696)) (q (w 0x32c15b82b514aa 0x2d9a220caff17fe 0x1a645c9852f942e 0x2fdc38484790e8a) (w 0x1b3c23f852e90d7 0x11e43a2886b098e 0x7d45c78bf70e12 0x99c5ff84411706)))))))) (q (q (q (q (q (q (q (w 0x32c15a82b703b2 0x7dc5c185188883 0xad415b8b1b04ce 0x2ffc22084710bde) (w 0x110657f80cb0386 0x28c415b81b71701 0x2ffc57b852f97f2 0x17be065844115fe)) (q (w 0x2e0c23f81f517a1 0x2fe415b85ef0e12 0x2bfc2208bff0a5e 0x205c34045ef8196) (w 0x13d435786ab0d4e 0xa5c38485190f86 0x9ac4df82b903b2 0x11e423d8bcb0196))) (q (q (w 0x70c2208aff0bde 0x25cc0fa82968e8b 0x1e54357429783b2 0x21645b884f50d22) (w 0x70c10085fd0962 0x141c1e585528f2b 0x216420a8b3490b3 0xa5c3ca81f51442)) (q (w 0xad415b825904da 0x11ec5e580cb17f2 0x110457f85ef08f2 0x2cd214bc7450386) (w 0x1db4395899512ee 0x2bfc0658bf9052e 0xa5e4ea8b528197 0xa5c220c47d0369)))) (q (q (q (w 0x230c2dc42978196 0x12040da45ef8b32 0x1e561e1890c8e8b 0x1e2e260878b1135) (w 0x86c0da85cf141e 0x21ae23e8b1a90b3 0x17be34d85ef0c75 0x21640da886b0a31)) (q (w 0x120414b87090196 0x221214bc0cb036a 0x86c50784771422 0x166242cc4710b9a) (w 0x49c2bd486b96da 0x173450484c09187 0x78c5b149778436 0x78c2b94a559632))) (q (q (w 0x28644bb4aff8d86 0x1e2a4a3c9470436 0x17345dc8a0f0436 0x2ed43c5c94708fa) (w 0x28663c58b4a928f 0xad459ac13f0b69 0x131426b84fb0536 0x1ea41e486a696a7)) (q (w 0x18dc5a9848a96cf 0x1b040ec8455098a 0x131436482b3098a 0x2d4e3c58b1b1432) (w 0x2d4c5b6c6f90d85 0x7725a9c78b1636 0x2a9c2ee849d0532 0x153c0da8455098a))))) (q (q (q (q (w 0x131436486370d82 0x1e2c58d81d91432 0x7765a98267128e 0x18dc2628b671669) (w 0x1b0415b8455098a 0x77450c84c50d92 0x1e2c58d8b6d0f16 0x16f451487a883bb)) (q (w 0x1b5436784550c7e 0x4fc15a42998dba 0x27fc53b81b48a9f 0x15ec09f82b703b2) (w 0x99c13589fb1742 0x18fc36782990a9e 0x2f6a0eec78b03ba 0x1cbc37c42998f16))) (q (q (w 0x21a24a3c6370f53 0x1a9a434c28311ba 0x16d414d84e9118e 0xf242588868918f) (w 0xa6c3c386a7118e 0x13a44ae84c50b6a 0xa6e3c58299128e 0xdd636183750c75)) (q (w 0x1b2214dc78b0536 0xa6e3c5829b0f52 0x42a1e4c4c512b9 0x1532166c835059a) (w 0xb343f383d10122 0x6ec0318967024e 0x29c45d082b70ae6 0xf2435a85950d0a)))) (q (q (q (w 0x6d4547847b128e 0x11f4135826d04ce 0x153c1ba813f052e 0x1e2c0ee82990536) (w 0x15f40ec89608123 0x9ac5cf8ba1056e 0x27e4347813f0a9e 0x11ec04886bf0dae)) (q (w 0x2460ee829b0532 0x1a3408f814716a9 0x1abc090825e8537 0xa6c15a826d0b3a) (w 0x11ec346863f0b7a 0x1e2c0ee847d036a 0x2944357429b8122 0x16745d0857b024e))) (q (q (w 0x153c136826b173e 0xa6423d868d0536 0x77404886bd0c7e 0x145436640918f16) (w 0x2cc42618bb3160e 0x6d45ec847f028e 0x776048847913aa 0x27540ee8bbd0a31)) (q (w 0x244240809108f2 0xa6e1358af483bb 0x13045108a910abd 0x28245f080c7018a) (w 0x86c2408ba91422 0x301c2b242cd88f2 0x297431c894106eb 0x51c23c847f12be)))))) (q (q (q (q (q (w 0x77416681b5023e 0x1e421e4c2970122 0x18ec2dc86cb12d2 0x11e416681b50792) (w 0xf2614b809103ba 0x15f42a7c1e30dc9 0xf2436b8bb7028e 0x77416681b508f2)) (q (w 0x24424082970122 0x166c09085ba83bb 0x157e0ee82b48793 0x2ecc5838a170d99) (w 0xadc0ec8b310986 0x15f459986b08f0f 0x1e1c3c5c6d10d1e 0x77423c847f1762))) (q (q (w 0x247c5c647878122 0x9ac13381dd0f0e 0x9044b9455f8abe 0x7640fa8a4f14ae) (w 0x269c3f3820a8f0f 0xada105c3510eb2 0x6d413582670f0e 0xdd61ba86388f0f)) (q (w 0x1ea64af8bcf14ba 0x1ea4434ca5d1281 0x1b5a3d4c95f109a 0x11fc3c387a90f16) (w 0xb340da82b504da 0x24414b855f08f2 0x776048848103ba 0x17442ac8a170aa1)))) (q (q (q (w 0x259c1b588a3002a 0x15f409388a68abf 0x3dc2af868f0b3e 0x6dc144810b01c6) (w 0x99c47982010376 0xad415b81d904d6 0x9ac5d78479027e 0x11fc09f82b504ce)) (q (w 0x7740488297059a 0x13a627488328513 0x1b322afc13f03b9 0x257c1ba871509d2) (w 0x26240f1857886eb 0x2ec45ec81b506ea 0x2441448b5f08fe 0x2a821bac09108f2))) (q (q (w 0xdd45d082b504ce 0x7740488b5f0536 0xb8214dc55f0512 0x2a42a687e712a2) (w 0x129c4bf83670492 0x42a1bac719151e 0x13a605680c5167a 0x13a41cf84a517d1)) (q (w 0x59c4b383750846 0x9b413382010376 0x6ee135847f12be 0x24fa1bac90b05c1) (w 0x13a63ac839d100a 0xa5c15a81bb056d 0x420ddc1b50122 0x17ac5278a571166))))) (q (q (q (q (w 0xad413389731642 0x6ec4df8ba108fe 0x6d42af829b08f2 0x12040ee80910512) (w 0x14542bd41bb8122 0xa26346814703bb 0x1b5423c81dd0d9d 0xa244fe868d0c12)) (q (w 0x1b5423c86cf08fe 0x6ec04886dd0c12 0x9b41d5822c8377 0x24424081ba83bb) (w 0x24423982988123 0x16d43c487908377 0x131436486c10c6e 0x207c44142899696))) (q (q (w 0x6d42388288852f 0x4fc0dd809110b2 0xa2409f89248513 0x24442c81b508e2) (w 0x1be453842898376 0x1db45fc829993f6 0x216458d82890e56 0x11cc04881bb08e2)) (q (w 0x24604884770122 0x2f320ddc0cb0369 0x2acc145824912f2 0x290c0af82b308d2) (w 0x28243188849097a 0x47c53742898e7a 0x17dc40b85608537 0xa6c30286090c02)))) (q (q (q (w 0xabc0c480ad1732 0x11ec4bd873d03b2 0xa6e04881bb0512 0xacc4f9826b1701) (w 0x6ec144897b0536 0x9ac60041bb8122 0x6ec15b8bf9056a 0xb2445241bb8122)) (q (w 0x17340d8882f0537 0x2f2c146804708f6 0x2440dd821b1462 0x26b4080824e8377) (w 0x2fe41468a0904ce 0x1cf45098b811446 0xa6c0d8424f9416 0x173414684af008e))) (q (q (w 0x93c238821b1462 0x2c3a0ddc0910376 0x93e0dd847d175a 0x74c0d1885d1701) (w 0x86c51885cd120e 0x2440dd824f08fa 0xe5419d83ee8377 0x12fc1b983cb049f)) (q (w 0xb1439b429b8f76 0xfa41e5871b11ee 0x1456242829b0a0e 0x157e0dd8bad1729) (w 0x6d43d786e50af5 0x59c3ec87368bef 0x266428382c90492 0xcaa300c4a70952))))))) (q (q (q (q (q (q (w 0x1d5c19e846900a2 0xe7c3ea80fd0e6e 0x3343ac87d90fd2 0x1054124821d0946) (w 0x15ec0f185f680a3 0x29da19ec1b50daa 0x1314360857315fe 0x51c57b8ba3067a)) (q (w 0x18ea19ec1bb036a 0x1a9a2fbc63f1812 0x12a2318c63709ea 0x14145108413019a) (w 0x17dc2b245fd8bfa 0x15ca2fbca5d1282 0x17dc3428789114e 0x29745d145f792be))) (q (q (w 0x4fc0a385f68eaf 0x6ec0da833d08f6 0x1314538433d823e 0xea439b83f28f0f) (w 0x12bc164873301fa 0x1804482841500a2 0x173424282b504d6 0x2fe42af81b50196)) (q (w 0x2c7a028c091067a 0xad23c4ca4d0242 0x2ff44b9478b867a 0x17de0da85f703ea) (w 0xdb45eb816b134d 0x1ea61e9850907e6 0x1e2642681f50f11 0x1e1a419ca5b16d1)))) (q (q (q (w 0x2e8c41989fd03ea 0x12e43d487890bee 0x2fe415b85fd082a 0x9ac136805108f6) (w 0x6d42af833d0f16 0x2732028c0910376 0x9b65268b1f00d6 0x270414ccb2d0531)) (q (w 0x18ba19ecbf90e92 0x18e42b286331666 0x17de38286f88abf 0x15cc3538b330d09) (w 0x2ccc34645fd8d82 0x1e1e367857b0d5e 0x6ec24185fd0bee 0x17de0a3805108fa))) (q (q (w 0xcf22fec0ed07b9 0x14423e81bb0bee 0x1b2c5ee863a867b 0x11f419e86d50d86) (w 0x2bda028c1bb00a2 0x51c23a895f0eae 0x144238811f027e 0xa6219ec1bb036a)) (q (w 0xcf43958bf90eda 0x11dc02881bb08e2 0x9ac297405180a2 0x2fe415b82b51486) (w 0xa665fd87148377 0x181c2c188c50bf5 0xa2406585f90c12 0x2440288479012a))))) (q (q (q (q (w 0x18ea04ac145027e 0x2d6c0e4433d8abe 0x1ee42b7452f92be 0x684297825f0d56) (w 0x2a8c0a3895f023e 0x2540da847f067a 0x14423c811f028e 0x14be1e98c02812b)) (q (w 0xcf44df891f12e5 0xcf623f8bf908f2 0x257c0d088690391 0xcf40ee884d1546) (w 0x2540dd81b50196 0x244028847f08f2 0xadc22e85088abf 0x295a22ec3d307e6))) (q (q (w 0x157c4df891f04da 0x11fc19e845d03ba 0x2fe40dd81b50196 0x2440288479012a) (w 0x14423980510902 0x25610c8a4480a3 0x1662065c0ad17bd 0x9944f441dd8162)) (q (w 0x60e0c6818284db 0x130444d81d3108d 0x86c2e787c7141e 0x2fcc260418d951e) (w 0xcf610d88630b9a 0x157e10d86f71005 0x17de10c80c50ff1 0x2a3c0ab8a0f159d)))) (q (q (q (w 0x86437b84568c13 0x1d5e0d48a308def 0xa423c4cb230ca1 0x86c55b429190ae) (w 0x1a2c27686808f17 0x1ee623d87048f53 0x17262e484f50bb1 0x21a42cc4f50c95)) (q (w 0x2a7a0c1c8650306 0x1364247485d88fa 0xd84255448f855a 0x1d5e3ab885c89b3) (w 0x18a222bc0c508ad 0x13d4357485990b2 0xdbc4fa48658c7e 0x1a9a1b7c36b05ae))) (q (q (w 0xdbc49c48698df2 0x87443084ae86df 0x22962388a9e9147 0x21f2459c4710e09) (w 0xcf4304487d813e 0x18264c08646867b 0x27da463c0471461 0x1bf414148dd8136)) (q (w 0xf9434042838552 0x1dd44aa43e587be 0x117609f845c8dfb 0x823bac4551319) (w 0x2a42a6490b941e 0x2a616d813f17f2 0x11241ce83611221 0xa12488c0090fce)))))) (q (q (q (q (q (w 0x18cc2d886b114b6 0x1a9a142c3df0d52 0x1804142492587be 0x95c12a85db0152) (w 0x22343f485cd000a 0x244416a807905de 0x1ac2300c773018e 0x1424142493f87be)) (q (w 0x1f7c054831f0fda 0xd1c3f480050c02 0xb5403c82ef111a 0x2a63b980c71222) (w 0xf7c355897513d1 0x9e40ca879b00e2 0x95c12a821304b2 0xb5403c82ef111a))) (q (q (w 0x1f5c3b980c71222 0x1aac136859080e3 0x1f7c2f0811f07be 0x1e405487d700e2) (w 0xd1c16a877d0006 0x31c177888d1222 0x9e2038c4830ee6 0x5dc1f98a1f027e)) (q (w 0x200c483828d0e6e 0x1c4010821b1216 0xbbc44687d90b9a 0x3f400287e906d6) (w 0x31c1f2893b0012 0xf7c35240718ee6 0x227a038c0710153 0xf9218fc2d508c2)))) (q (q (q (w 0x1c603885e188f6 0x1c4300c47507c9 0x1c423f83e480e3 0x1e6e1ef85d880e3) (w 0x2f1c157826b0381 0x21a025c03f0096 0x1fac13c81ff032a 0x12c0a4818304a2)) (q (w 0x10a01fc045007e 0x5245e382af04d6 0x140401f834100da 0x242439983ef07a6) (w 0x1e6c00783e50186 0x10540388773018a 0x235c1c980fd10ea 0x12a425788bb082a))) (q (q (w 0x3143cd800f07ca 0xfe2e680710ee6 0x662021c3df0d55 0x11a43f8800d03b2) (w 0x1b4195803308a6 0x10cc18b83410072 0xfbc1d483910fce 0x2414007874301fa)) (q (w 0x1f9c46b87828067 0x18cc5e9856e8073 0x1161ef86a90bf6 0x11ec021804b828e) (w 0xf9439983e50906 0x21c13687d6810f 0x292c01c8733023e 0x9243be8033079e))))) (q (q (q (q (w 0x1dbc484821b049a 0x11ec24185cd007e 0x3c1f289250186 0x10c03880c50f36) (w 0x1362019c7730152 0x235c44140398972 0xd845604087874a 0x1bf43194183801e)) (q (w 0x93a0ccc1e107be 0x1e6c1f280870306 0x1dcc0548071018a 0x17842e641838066) (w 0x24c20c1c1830383 0x47c10d877d0096 0x120c1fa876f007e 0x30c52580430a22))) (q (q (w 0x3f423d8033010e 0x2a40078183103e 0x1dcc062879b07ca 0x6643eb403380e2) (w 0xce0e08032807f 0xe84258889d0ef9 0xd9c41a84ab010f 0x1140214183843a)) (q (w 0xfcc1e88284808b 0x93e3b780430096 0x120c036855f0089 0xb8418b838d0682) (w 0x2a43ec875906c2 0x249402181830f36 0x60e03887730066 0x12a142c73707dd)))) (q (q (q (w 0x1dba18bc4831752 0x1c4241855f0332 0x3c408f83170fae 0x10c1b082e1100a) (w 0x1f640548183050a 0x3c63b980330eb2 0x3c425380870731 0xcc492804308f6)) (q (w 0xd843ea40878ee6 0x21a078c34701fa 0x1d6405480f10382 0x12ba019c7730066) (w 0xf92043c21d06ce 0x1dd43eb40338066 0x2dfc14d850681e3 0x1cdc01989190906))) (q (q (w 0x1dcc1f280c50fb2 0x14220c1c0a90026 0x2494241876f0472 0xf9406287d90e6e) (w 0x6663be80a90026 0x1f6400983630fa9 0x60c0cc87d68383 0x1c43cd87730086)) (q (w 0x6661ef86ac8307 0x8e6021892511ce 0x31404f84830ff1 0x1bdc02580f0813f) (w 0x120c49280710ede 0x3140e0834707e6 0x8e2025c3e50152 0x12c49f40f18742)))))))))) (q (q (q (q (q (w 0x1aa2025c0430ee6 0x213401f428587be 0x1dbc37b801b049e 0xf440218483067e) (w 0xe7c1f483ab0652 0xd1c142804b013e 0x1c41f280a90382 0x218200dc773018a)) (q (w 0x60c00d83990906 0xf94038879b018a 0x15ba00dc77d0ee6 0x178400d403f87be) (w 0x10d4018830e8037 0x6bc14780448063 0x246409f828901f6 0xfcc08f826d0fae))) (q (q (w 0x142452580fd08d2 0xcc1d583a50fce 0x2a4021801b001e 0x1dcc1f284830ede) (w 0x2dfc28a40458efa 0xd342f284830066 0x11439983ef0686 0x10c492801b001e)) (q (w 0x1dcc1f284830152 0xea438d40458efa 0x3c39b80448097 0xf9402580a90036) (w 0x3c200dc0330ee6 0x6c49f877d0066 0x10ac28886ee808b 0x24943be804508aa)))) (q (q (q (w 0xa14021801b127e 0x1143ca893e808b 0x664021877d0036 0xf9423d82850066) (w 0xb2416283948037 0x3c009879a8067 0x10c0f1803e808b 0xf9423a801a807f)) (q (w 0x142200dc3e508fe 0x27e3f380718646 0x1f5a078c3611141 0xf7c30c40fb828a) (w 0x137c525401b8036 0x14443e483a10756 0x6c1f287730a2e 0x60e0cc877d0966))) (q (q (w 0x60c23f8adb0471 0x24920c1c77d07ca 0x11fc0d7c4550f32 0x60c1a1834b0086) (w 0x1df41f28511050a 0x292a0c1c93f0bc2 0x6c130825d01f6 0x11d43e7804281f7)) (q (w 0xe8407d847f124a 0x1df41f283ef07e6 0x11600480448383 0x145c28887d10a0d) (w 0xd1c3f3873301f6 0x10ac05480450306 0x1df43b9847f124a 0xf940e0834b0086))))) (q (q (q (q (w 0x8e61d488c88307 0x3f2127c7f511fd 0x1e643be4289924e 0x228449f892508aa) (w 0x10c3f38361124e 0xd0c1a5834701fa 0xf9428882850382 0x60c3b980450152)) (q (w 0xb820c1c3e508f6 0x7061d486bd0cf2 0xa14300890d0085 0x24fc0cc877d0786) (w 0x1dcc1f2804b0e6e 0x11ec0c180a9008a 0xb9c39b404b87ca 0x51c01f848a8333))) (q (q (w 0x10ac28887750fae 0xfe02184550efa 0xe841d588771495 0x145c288803f07ea) (w 0x10c215801b0ee6 0x3ec121403f8efa 0xea43ec8733015a 0x5c401f893f0e6e)) (q (w 0x11fc24189250ede 0xf940c185170c02 0x1df4022801b0152 0x6ba00dc2850ee6) (w 0x10c1b0893f1142 0xf9c1a580fd0e66 0xa1400d834307d6 0x2a41f281830a22)))) (q (q (w 0x1dcc025877d008a 0x1e3a00dc3e508f6 0x2c34361403f825a 0xbac1cb40438c42) (w 0x10e0218604808b 0x18ea025c8bd0559 0x2a62b2862f0de6 0x18e431d8a2d0c81)) (q (w 0xdf425640fb8b4e 0x1f9c399418386e2 0xa1617e8394835f 0xa6e35c867305c1) (w 0x169a18bc77b0e6d 0x187a194c587025a 0x6c46d432b8992 0x67f))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,122407096840666035289022479),(3,1026919682631073927),(6,1026919682631073931),(8,98967590600794),(10,657604719695413264),(13,95),(16,1094477526137757831),(21,55616823422429918951276689),(24,39881505362609284601698881876350075014),(25,14497276099),(26,941344690761965702),(27,106115221397657),(28,1139544310817661106),(29,66498447125093785481150608),(30,497712046973484638866670493838),(31,562985691307548697),(33,594280738807008908822534692914),(34,7969961829224621981831),(36,111612980969628),(37,6715299460346743750688),(40,106115154051166),(44,837755298705260571),(45,918845935957803149),(50,126458199982199),(52,117660227911766),(56,139102986576077),(57,113261375783055),(58,117659959230615),(60,133604085973038),(62,68916889159221940388602001),(67,1094498968694874259),(71,534854176828936409132123234440),(72,1135013221251416158),(74,968376736571383955),(79,76472970796834136318943426),(81,8117409665079062012051),(84,72543150073184821325602874),(101,702644561306411040),(102,1026919683100868776),(103,68725584314397),(119,1026942224498704541),(120,8966158070098450620623),(125,623994323982922518094483562554),(126,1026937277300465858),(133,54407565547911714012545164),(136,869295894763405457),(138,3468397731017618800654),(167,37783396502000237560561704),(168,873790146729820294),(169,873792345753075846),(170,873801143456866438),(171,124804368777350),(172,14499591230488700059682),(173,873791246241448070),(174,873793445264703622),(181,107214464712872),(183,544992186337779753),(185,10847144907794660253702),(192,819750800968704134),(193,1094498969097773234),(196,76471679376112044857458838),(198,1135040709310996655),(200,12550750355),(204,76472970801336635897733314),(206,117660630597718),(207,32342234076958386618327066),(215,76472970774310639885631648),(216,1053937981860438154),(217,7383104141735320859482716518301739),(218,11677712430),(221,76473413581729104112574624),(223,43432655667217),(224,977399330868134008),(238,1080947480969535511),(255,8855301948225745174700),(257,1080969475564880016),(258,355820107844632593),(260,1026941674339901585),(261,8412683686441143943313),(262,139104060121269),(263,11289920815357093109778),(272,837769598330101906),(273,1089973376620331187),(274,1089971177462849682),(275,599232499111769452597506064552),(278,65289927187904618030137497),(283,16242098295),(284,76473229087279965271654594),(288,481928594797756463),(295,73450250387850510396645450),(301,105563317280823),(303,409871000759820320),(305,170161456641856318416019719584051330777122),(310,4464621008332886638617),(314,105565532897453),(320,117660629778465),(321,3712052378170168827653900531400730),(322,972895731106586825),(324,9335147001364837163202),(328,6899884008966661201934),(331,1135040711928553682),(332,7121163847220098097166),(333,1080980472493310064),(339,972895730502123655),(344,869295894494970001),(349,80273610948675),(358,76171292793791185224687799),(377,1035945575865450695),(378,1035941177416278150),(379,1035945575462789254),(384,42041764588987667476736490867946487958),(385,837753099548024890),(393,1026942225639678146),(395,76473487341699196228608194),(396,8929287110393790283914),(397,128656552321162),(399,9335151508814030282946),(404,6862891440529069260833),(405,1053942376483971178),(408,50033617772569),(411,463918595677175855),(414,623995230529717794923883937926),(415,70376932450359),(431,12470512451469814947858),(436,117661972979858),(437,133055135768722),(438,139103993299117),(439,73148498557346151113310342),(442,571997214891525551191091675330),(453,531476438915244054),(467,118211795427475),(470,8412692696941886718105),(476,7785075489943191248970),(477,1089973926376145066),(484,1089956881932107809),(493,517963990832963606),(494,481935743771074586),(496,47832514355238),(497,47830903496718),(510,194621209362531),(511,194621209395299),(513,1139544862251368625),(514,1090000867967975594),(515,4169428079254035374094),(516,297137347494716228791800496162),(517,66498926798986497085350028),(518,4464404830053214715921),(525,69521167687175055829696706),(527,468430990793433135),(528,4353895526037841174575),(534,106115221397649),(535,118211527385238),(536,544983387358937113),(538,131957033582760),(539,8892393607402695819432),(540,131957033337000),(543,63775338472162517446254671),(544,15771353134),(545,16913350779),(546,4501487493027436552234),(548,118761685926023),(555,968376736504135827),(556,3800421136337515962385),(557,139102986543277),(558,139103925969053),(565,1080994218401956012),(566,1135037413930541228),(567,1049444827861950624),(580,4243215057748501389391),(583,316949224453934733192304394272),(588,50031738748950),(602,129205167038618),(603,1026927378205712529),(606,139104463192244),(607,134706416484532),(608,1135040711928217778),(622,1094503914618151085),(624,139104597450925),(628,69823878770938177635221654),(639,5111761502068839011908662646652988),(645,9335151511563212071084),(659,11693128225752495857303950861905512449347739009030),(660,563012083009683516),(661,2312442300355490579888528234397714),(662,1053912689468366915),(663,1139543758712602781),(665,213862662881379),(666,3285347),(667,963869287847886934),(668,133606032556210),(671,70377133752411),(672,85217990074400),(674,1035908187906162790),(675,3285357),(676,1089970077414260850),(678,112710680551572),(679,62125561430033),(680,1080944184179867760),(681,1099011914909532372),(682,702641815480746012),(683,80273610948728),(684,1053922586415644778),(687,73450729886136376067539078),(696,810742502202146832),(704,684627416971264024),(720,544971292731129894),(721,116009685147786),(736,47832447057934),(738,819735405792378934),(740,837749804301860987),(741,864771402066083904),(742,15705358563),(743,1859759),(744,927821796849270862),(745,16913416315),(746,9334921798841869369497),(748,80273610948698),(749,16443400371),(751,47832447057946),(753,481935743771074619),(756,409870998947733521),(757,1135006073687965820),(759,594275903251223355144650080288),(763,69521167570066619963170950),(766,3948017612972643278877),(767,972895730904776839),(769,138550679920694),(772,8486466157489234174016),(773,128655075270710),(792,126456320450662),(819,37782879889577884168896591),(841,16241320023),(879,1080969473349263407),(880,60453412252694212653424774),(881,576525630670880859),(882,26391433527313),(883,4722659247634904252433),(884,783705505234690097),(885,12550815771),(886,4722875425365424341009),(888,8892357585203753402528),(889,508963937799643153),(890,576525629798441019),(892,576527830633734238),(893,409875398537773085),(895,463901001410535466),(896,623994321104969183787210891296),(897,8412683683694915035271),(898,15704998011),(899,126458199482487),(900,15436791927),(901,50031738748942),(902,76473229087281614337671362),(903,12214788183),(904,14362787959),(905,15436529783),(906,481917598943272974),(907,8965991420966902775942),(908,138554908508345),(909,1089989871509561545),(910,423368603690278926),(911,139104596893867),(912,4722929468561154310176),(913,7121285487298574753916),(914,114362699481241),(915,132505648357536),(916,963850593868234838),(917,1085473625350676640),(918,132505648308384),(919,16912957563),(920,707150362641645626),(922,9335079435824547496089),(923,1139536064882999490),(924,1139531664957218976),(925,3837386685927263756335),(926,2072805),(927,833230805940879382),(928,806211407535628314),(929,16980418780),(930,15502917678),(931,113261912449102),(932,106114617548960),(933,963875885588070457),(934,1135024766056366199),(935,102262568050746),(936,117660227395642),(937,119309226680439),(938,16309330098),(939,842273747377414267),(940,14430003350),(941,133053792837696),(942,7084369449813581480000),(943,132504104665263),(944,12885958781),(945,117656401920065),(946,1135022013384884302),(947,1139543211708653646),(948,12885958769),(949,968389380350853254),(950,132504104575136),(952,13825851438),(955,134156727894211),(956,8486340029205837258813),(957,133055337078985),(959,9335079443521531822237),(960,121508115734677),(961,16309330130),(962,133056343752823),(963,1053955572167016561),(964,128655746359360),(965,8966135550998922846354),(966,106115288604832),(967,562985691307573277),(968,4612167936026263920666),(969,101717040799896),(971,4612235519711515525162),(974,1035927975893524519),(975,38690238463189494776291420),(976,97309933518862),(977,869282692167188494),(978,4722875449006535073809),(979,102816753819802),(980,133054732394574),(981,869294795721539736),(982,423374102255026193),(983,1053944579064004651),(984,4353895502947090292758),(985,463901001343385614),(986,544971292731113504),(987,4722659249284775673885),(988,13893058683),(989,134706416525492),(990,463901001410535438),(991,531455546046693401),(992,1067420189077553226),(993,102264246067216),(994,806209208243904550),(995,1099011912761753775),(996,132505916866767),(997,100616656593031),(998,16107184193),(1001,1026919682631098536),(1004,118211393167510),(1005,563012083009585200),(1006,8412710711340798935190),(1008,972895728220422279),(1009,972895731106144403),(1010,9039931536143424225474),(1011,1026940026482163906),(1013,105565532823704),(1015,833230805940977686),(1017,1026942225639629000),(1019,563012083009781840),(1020,8486326530506415587462),(1021,972895731106570400),(1022,8855306449626147848336),(1023,36876185524866912287866959),(1024,1085492868750647490),(1025,1094477526070509718),(1026,14497194144),(1027,423370804257071129),(1028,4722911480553876881456),(1029,508932598966394894),(1030,64682844520629929244934158),(1031,1094477526070542490),(1032,106115154387104),(1033,47833118097433),(1034,4722875449006467964945),(1035,38690090848697359345778705),(1036,14765596832),(1037,963884682889658520),(1038,4722929492202801815581),(1039,133605831188693),(1040,553978492321464352),(1041,118211594494102),(1042,819734300642893839),(1043,819750799357165583),(1044,131953878589552),(1045,131949650641003),(1046,47830903504921),(1047,1094498968359362743),(1048,120960037953681),(1049,62265435742874427225137184),(1050,1094493471136735379),(1051,4464404832252841951261),(1052,1080982672120594589),(1053,549504033309311041),(1054,9297861642867312123931),(1055,563012083009732682),(1056,1053937981860438171),(1057,1026940025743884441),(1058,481935743771074589),(1059,134702725243050),(1060,9335142504363957059756),(1061,423370802512207894),(1062,85772108693537),(1063,1040449725517127830),(1064,900821639964467334),(1065,1099011914909311159),(1066,968374537145409671),(1067,94011465785358),(1068,105565599522880),(1069,423381797829787665),(1070,16241778811),(1071,132504104542368),(1072,1035943925054292115),(1073,8966176068551893532811),(1074,12483256440),(1075,85217989885977),(1076,8486078801737027403866),(1077,1080949682677350433),(1078,12953518233),(1079,544997684231815238),(1080,8966090515553747280019),(1081,9335079435824547766425),(1082,76171366576262230496919726),(1083,38690090871215907842482201),(1084,579418204780306353283685335054),(1085,576529479699775579),(1086,116010826260627),(1087,139104530301141),(1088,69521204589670402503540930),(1089,1135040711928479954),(1090,8486331036855090659496),(1091,4501428942933745877051),(1092,8965991420965225054342),(1093,15906570445),(1094,118210788794518),(1095,118761551716560),(1096,5719040153687721467986),(1097,126459206115447),(1098,102816082534539),(1099,133603213631642),(1100,62127709175825),(1101,1094477526137757862),(1104,1040450275608510671),(1105,8966153571994233585811),(1106,16242319483),(1107,43432856993809),(1108,576527828821663799),(1109,409860003361636369),(1110,842270998330048658),(1111,56523849657364992278356050),(1112,562985691509030944),(1113,16174760059),(1114,139104395952333),(1115,16980517069),(1116,4612194984015260246045),(1117,133605831123122),(1118,100065759207481),(1119,544983388030165042),(1120,4612194984015730270287),(1121,79172890533913),(1122,544998782938046489),(1123,1094477526070419595),(1125,139104530170037),(1126,1022385842474016842),(1127,1089998117913944265),(1128,563008783400951837),(1129,873792346357121158),(1130,139104530301109),(1131,14564352151),(1132,13758603409),(1134,133605830647955),(1135,576527280475193435),(1136,423388394899611662),(1137,76473450448210499187957954),(1138,72845750593610632733982914),(1140,3210089270789955305489),(1141,8154384218563153469494),(1142,109962840768558),(1143,134156727574675),(1144,4722875425365692899360),(1145,106115154288793),(1146,819754099772031030),(1147,1089989871509602502),(1148,7785075489943191248922),(1149,132504104468625),(1150,16980476117),(1152,824258249557745814),(1153,133603213615274),(1154,1139544311555875029),(1155,1139544311555596466),(1157,9298253512116429840519),(1159,1103448436743397464),(1161,102815746990219),(1162,129205166907531),(1163,72846193337990247385137305),(1164,120960172171409),(1165,106114214731921),(1166,106115020095641),(1167,106114483224721),(1168,133603213394067),(1169,127005807689782),(1171,16980533461),(1172,869296444452053046),(1173,50029926785038),(1174,7933036814230610911367),(1175,91812442529806),(1177,7969961822627082592394),(1178,873796744135131270),(1179,8966135548799832473746),(1180,8486470663288824971398),(1182,72542670417323005469524112),(1184,8855274904080005603375),(1185,1139543209024053425),(1186,5756032717176168636448),(1188,132504104665261),(1189,355810761995763729),(1190,4612235519711515328554),(1191,1139539912502501530),(1193,508942495175229454),(1195,8412710708042062643357),(1196,68916926151805774565998749),(1197,4722659249833927507985),(1199,113259361722383),(1200,4722875446807444717585),(1201,423381798836502550),(1202,927827290380263451),(1203,117108727062668),(1205,117659958960218),(1206,927847080649941007),(1207,8412584591307564245127),(1208,564559297937638673671957897362),(1209,837768498281513018),(1210,83572548124705),(1211,76171292807310230041321646),(1214,864790096045736000),(1215,1135040711928258738),(1217,121510397894802),(1218,1139544861848199306),(1219,102816753819818),(1221,73450730012249808406995078),(1222,4464621031976145002543),(1223,8929066406522781909138),(1224,9298248963432396005392),(1225,139104597254357),(1226,1974499),(1227,1135025867581554844),(1228,1139544862251368620),(1229,76473561182699992212930731),(1230,76473413397078220452782240),(1231,138553297805468),(1232,138551955292316),(1233,576525630670856271),(1234,7969961829223346929810),(1235,1026937277300359313),(1236,7969569962724216406049),(1237,8412706201692783509657),(1239,576527280475168847),(1240,8892357585203820658882),(1241,139104597450987),(1242,927820691297132586),(1243,599232500218713724553526886600),(1244,9298253512116161364118),(1245,963870386016690230),(1246,5608467799828595417175),(1247,869295344739156113),(1249,106115221545133),(1250,8486533668597994037342),(1251,132504641339545),(1252,4722875449006535221265),(1253,4612194984014522097681),(1255,423381798836453398),(1256,68916889262825625693470880),(1257,8412683685894341279904),(1259,7600761188634916823101),(1260,564564738694185799157019934888),(1261,47832514355250),(1262,927841582420713487),(1263,83019436343310),(1264,106115020071065),(1265,68727597654071),(1266,70376932425807),(1267,563017031751745630),(1268,508942495779250208),(1269,1080994218401956011),(1270,134703127896240),(1271,869294795453210776),(1272,128657693171867),(1273,106115154485424),(1276,1135033558256984169),(1277,98967590600824),(1280,1103514964042612886),(1281,85772310077578),(1282,819740354534367366),(1283,12550594707),(1284,1053945129424298158),(1285,132504104657065),(1286,968375087236792473),(1287,9298253512116429856951),(1289,139104463233197),(1290,8412710712440646025373),(1291,4612194984014454849553),(1293,56524108186546687029100686),(1294,463045494264190460142392926347),(1295,10470252679),(1296,124806650757288),(1297,8412557571359201657000),(1298,1026919682631073959),(1299,8929151952371149840465),(1300,85770296557661),(1301,8412692693643553161369),(1302,4612194984015327404061),(1303,68915893003520062491336849),(1304,133603213631658),(1305,1094498966681591986),(1306,1139539910891856045),(1307,1139532212162674826),(1308,76473598085224479904440492),(1309,995384038737985674),(1310,1139544862250885292),(1311,842270998262898835),(1312,4722875446807444709393),(1315,106115221553305),(1316,106114684625049),(1318,810742502202212376),(1319,1053941280395296874),(1320,409871000759697425),(1321,8412526040113757782171),(1322,9298239956233274925103),(1323,927840490828922958),(1324,8486430115490425069607),(1325,10469466139),(1326,702613222875987982),(1327,69517477865425720410857519),(1328,26391433494545),(1329,9335079440772752752800),(1330,16174006318),(1331,8929151952371149299727),(1332,117657945169943),(1333,963872585039691799),(1334,117659959230487),(1337,1425454),(1338,409853406761689105),(1340,1035927977906790439),(1341,43435675926542),(1342,12953395353),(1343,1139544311555645621),(1344,7932973744041330139274),(1345,43433930907686),(1346,423374101047066638),(1347,43433863675926),(1348,995414824928854044),(1349,1035911484024561697),(1350,106114617442449),(1351,16913424579),(1353,1099011913835569335),(1354,972895731106341011),(1355,1103501220080320664),(1356,124806113878154),(1357,463918595744325646),(1358,391856601981902880),(1359,16242262139),(1362,102816619405459),(1364,138552827404374),(1365,562985691509096480),(1366,138551351009344),(1367,118761148645521),(1368,8412688181794434162833),(1369,1067478468093370536),(1370,4464621008333423632416),(1371,1094498968627724434),(1372,106114684526745),(1373,12953493657),(1374,549505682912297025),(1375,508942495779258400),(1376,8412706208291061620930),(1377,117659489140822),(1378,139102986281131),(1379,8892357585202343837849),(1380,1053945128820244627),(1381,8855256872091256094734),(1382,128656685883470),(1384,941321049181347888),(1385,43433863757862),(1386,139104530170069),(1387,7600923328665922953231),(1388,409870999954391069),(1390,72541305065481939209019424),(1391,7084252335878411911182),(1392,9298239962829606625341),(1393,85772310036623),(1394,131951865233435),(1395,8412557569709464420506),(1396,702627518674632718),(1397,85769960292366),(1398,70727916408132433697431580),(1399,702627517869449248),(1400,102815746982026),(1401,1135009369269649502),(1404,576527280676577368),(1405,100066028085276),(1406,117659958722583),(1408,1134992876057927741),(1409,1026923531458674856),(1410,481920898216353809),(1411,133054732361806),(1412,7600599040355358597152),(1413,842270992692076576),(1414,4464575972337149952047),(1416,8154420235271450837128),(1417,131957099815024),(1418,133603213615258),(1419,126456924520550),(1420,138554572234864),(1422,927841584031473721),(1424,1080962878159519856),(1426,116011027546259),(1427,1094498968627798194),(1428,105561371598912),(1429,1026919682966642856),(1431,1089956881395236911),(1433,508965587872505873),(1435,1035927978444275806),(1436,869296444452053111),(1437,12214788186),(1439,1139544862251368629),(1440,15704481912),(1441,128658296496230),(1442,74055672591451736891768982),(1443,391839008252174353),(1444,1134992876326101017),(1446,8855491099955487432747),(1447,1135035757548716126),(1448,138550679928951),(1451,1080963428250927248),(1452,927843781712404495),(1454,837755296490455054),(1456,819725509113659482),(1457,138548129783824),(1458,126452226809958),(1461,50029725360142),(1463,16241868923),(1464,102264782938136),(1465,131949382205495),(1466,131953610121328),(1467,1035927980054863896),(1468,133051108515864),(1469,102266796204086),(1470,6789226075723928920202),(1471,8855306450726129352848),(1474,963853889181057038),(1475,76169927396909724039766048),(1476,14362271834),(1477,8855364976074700480550),(1479,131955757604976),(1480,927784408151490582),(1481,14362992759),(1483,1080992565912625264),(1485,69521167673662056447795350),(1486,4722911477255342088271),(1488,106114483200145),(1489,126456320417850),(1490,6862837365446495436822),(1491,8412652158497255063705),(1493,1022435325195247754),(1494,16242229367),(1497,133050571612176),(1499,9298212957725321977899),(1501,131949382230128),(1502,133057014063216),(1503,1080990362393010288),(1504,1090003066655006832),(1505,1040450275608486038),(1506,113262180917326),(1507,8486371569801828384942),(1508,8117436673482283974801),(1509,5132051341127000919071551087108270),(1514,12953518113),(1515,8855504605810728960144),(1519,702613222875987990),(1521,102815948316811),(1522,8855000164164052926524),(1523,1035945572509343772),(1524,76171292793774691879108758),(1525,128650847273063),(1526,7784949388054045876253),(1527,927820696128970767),(1528,481939042305957930),(1530,1053939631262097546),(1531,117657408823312),(1532,106115154485408)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576238,get4 s2576238 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576238 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x183a1a3c01b0a31 0x13244f3425b84b6 0x148428d86d68697 0x1a3c1ee86b086c7) (w 0x20f4358438d8da2 0xf7e5f286a8872f 0x18e432088d10b4d 0xe321f2c6330c5e)) (q (w 0x22e432c438d872e 0x194c2d4864b0ca2 0x11a600d8bde8867 0x1b52256c8bd0551) (w 0xe62259c51b0a3a 0x4942ae40cb8196 0x115440e44d98256 0x48443585970b22))) (q (q (w 0x1a0c2f186b689bf 0x221a288c8010d4a 0x13244d145158036 0x1a3426286848a2f) (w 0x17961ad85148bc3 0x13fa300c01b0eb9 0x1c8227fc647052a 0x1a342c686ef84ca)) (q (w 0x1a3c32383ab0a3e 0x163409685ac8def 0x191c1d583a901de 0x17f457d46fd8d06) (w 0x16c2399c5191676 0x4842c4476f824a 0x4a42bf47738b52 0x185226fc4df0eeb)))) (q (q (q (w 0x6c347868d0696 0x1cce00d87328697 0x146c35785fd0b79 0xe5c1ee47338e66) (w 0x12cc5b043978d62 0xa541ef477d8036 0xcac36747958c96 0x1e6600d80510657)) (q (w 0x22023cdc1290c89 0x2bec4d147cf97da 0x15bc0d082048fa3 0x1dc23eac6a90c96) (w 0x259434384770f22 0x29723ebc68f0b5a 0x178c2db806b024a 0xf7432847df8036))) (q (q (w 0x1e4652d87908fd3 0x1b3c28d87990a7d 0x23e444047ed8bc6 0x9ec39780f308e6) (w 0x1fc600d83c3133e 0x1fc435487910b61 0x1b423c8c4770ee2 0xf0c3eb8791072e)) (q (w 0x1ba4458439788e2 0x1c2a374c68f0c8e 0x4f437487d512be 0xfd43b8811f027e) (w 0xf341e1851108ee 0x1ba605784988a23 0xe5e1cb84710a21 0x12aa288c5e30ca1))))) (q (q (q (q (w 0x9ec57947418e82 0x1f561dc83988f23 0x220a3ebc3f9052d 0x1fc62e6881f0bca) (w 0x199a1bac78306e9 0xf0c27f46678036 0x17941ba44ff8966 0x1d123fac3cd07a2)) (q (w 0x6c1e187458fbe 0x9ec39783c30fea 0xf0c07984ff0fd2 0x13fe1cb827b0e5e) (w 0x1fa632b84c50c9d 0x1cbc1e184ff0fe1 0xe5c1e1879504f6 0x6c259879089ff))) (q (q (w 0x2dd4294832a8f23 0x1e461cb87908f2b 0xf443f8c3b906e9 0xc5440e8afb079a) (w 0x1c4c5ba84550e8e 0xf0c02887910f32 0xe5c259827b0e5e 0x1df23fac01b09fe)) (q (w 0x1fd400d84b300a2 0xe5c13d872f09fe 0x1df61aa83f489ff 0x11e44408bed0b69) (w 0x1e4426283c3133e 0x1b0a3fac01b09fe 0x1acc131481d88f2 0xbe432785dd0cd2)))) (q (q (q (w 0xf0c23c86b501de 0x1fd440e827b0e5e 0xe5c27f8791098a 0xa5423c864e84c7) (w 0x13fc3c884c504c6 0x1794079874084c7 0x13f41e182950962 0x98c32b82950786)) (q (w 0xe5c259827b0e5e 0x5a420784c084c7 0x13f61b3822085f3 0x1e422eec1e30f79) (w 0x12cc02884790e26 0x6c13184ff072e 0x1ace23c86a684c7 0x11e435384c50f21))) (q (q (w 0x98e27f82630d5e 0x13fe34284d30c29 0xe3235ac4d30ac5 0x1d0613183c308f2) (w 0x1e464d184790da1 0x30c2cf81290931 0x2d443c847f5815a 0xba41ce87f50f23)) (q (w 0x1a3c35f874101de 0x98c36b85250d62 0x1d061318659072e 0xf0c4cf87cf0b7d) (w 0x98c3a087cf8d62 0x29442be47418036 0x29423fac11f027a 0xfd44d3857d0256)))))) (q (q (q (q (q (w 0x1afc3a083cd0fea 0x98c32c86b10d1e 0x1fd61ad88868e83 0x148400d80510f21) (w 0xe5c36b86b10dba 0xe5e3a082630d1e 0x1b723e7c01b0f9d 0x17941ca481d86c6)) (q (w 0x4fc07783f505fa 0x9ec39783c30f9e 0x1d0413186b10d7e 0x1bf437b4263872e) (w 0x11cc3a28432872f 0x98c23c83970786 0x99401f44338036 0x1abc2c8864b0b62))) (q (q (w 0xfe13183ab0866 0xd6c219c6670d6d 0x1a94341878308f2 0x98c1e1803f142a) (w 0xe5e1cb8262807f 0x11dc0da87df0a21 0x2aaa288c01b08e2 0x16642dc8265025a)) (q (w 0x14fa2f2c6530daa 0x1d8432b864f098a 0x1b3c37785968def 0x4943ba44df89be) (w 0x22c40f084408ddf 0xa5429484df0dde 0xeac28885e50dee 0x1c82220c01b0ec2)))) (q (q (q (w 0x192c2d88265025a 0xe5c22086af0b22 0x98c3b083ab0786 0x271435e412d807e) (w 0x1d8401f812d142a 0x6c131827b0e5e 0xd2c28d8050807f 0x6c13d872f0d1a)) (q (w 0x146c0288732825b 0x4b43f686af0d52 0xfc39783c308f2 0x882096c01b04f6) (w 0xd9c28d834b80a2 0x5a43c186bd05f2 0x146c29f43978036 0x1106340868d0bc2))) (q (q (w 0x137e00d8051166d 0x11c42de85fd0d9d 0x110426f84b30a36 0x1a9c28d86f88883) (w 0x285409684410d5e 0x1cbc1e1803f072e 0xfe00d826304f6 0x1b0a096c7470a31)) (q (w 0x134c1a34397898a 0x1b241b186f88883 0x1b741c6847908e2 0x9ec39783c3142a) (w 0x6c01f86bf04c6 0x1b745ce86c8807f 0x13142de42638da2 0xef21b1c7790526))))) (q (q (q (q (w 0x1fc187438d8036 0x137e5f586c080ff 0x14461aa814307e9 0x179632385230d19) (w 0x1b3c0cfc0ed033d 0x1bde00d85230b7a 0x1bf635785230c95 0x1c863b487cd0ca5)) (q (w 0x1cce00d825f0369 0x12ba175c2eb0e05 0x1d061cc8937012e 0x1d1613d87050a29) (w 0x1b5208bc01b022d 0x2f406d4397872e 0x6c37a47698142 0xe3627a838c8deb))) (q (q (w 0x6c1c6835b0195 0xd8e13d83628197 0x32e1e180f30195 0x32e06583d3007d) (w 0xe743bac0ad022d 0x229c3e1477985d2 0x1edc1328b710a22 0x1de435384c5068e)) (q (w 0x1cdc1e985b114b6 0x1a04357864b0dfa 0xfc13d80cb0d4a 0xe36079838c8197) (w 0xa9a3bcc8930d79 0xd6c1c642a7818e 0x1f3e39e87368f9b 0xfd417e87f50729)))) (q (q (q (w 0x47c01f83c30f9e 0x1f7e00d84f50196 0x16c44d3812f0add 0x192c1e583d307ea) (w 0x32c08f87df0d4a 0x67c35b40cb807e 0x6c35286830b66 0x4be1e1803f0e6e)) (q (w 0x1cb408f81471065 0x32c23b81b5025e 0xd9c1a5412f8036 0x1e0c35e85210952) (w 0x1cdc14d8169081e 0x67e00d83cf0796 0xe6425580bd0441 0x4bc13d819e8537))) (q (q (w 0x1a221a5c03f0196 0x1b2a3c1c68d0a42 0x1aaa3efc6cf0a42 0x129a3f6c6af0a42) (w 0x12042e687c709fa 0xa6c04b80c889fb 0xa6e1cc84490956 0x14543408a5b139d)) (q (w 0x2b400d827b0e0a 0x12a42e682e9073a 0xa6c1ad83670442 0x2cfc13d84fd036a) (w 0xdd42e642218036 0xb5c16a84a70537 0x13f628a87ec894f 0x88402884a706b6))))))) (q (q (q (q (q (q (w 0xfc1e1812f0696 0x6c13d80cb0e0a 0x1cda097c03f07a6 0x88601f812f082a) (w 0x1d1430c871d0b21 0x17344af874106b6 0x11cc08f8147028a 0x6d41e182210e5a)) (q (w 0x6c13d80cb08ee 0x47c4b18b908697 0xc0405682210e5a 0x11dc0da834b1416) (w 0xfc09784150196 0x6c09643018036 0xa6e14d87408697 0x9ec382851516c1))) (q (q (w 0xa6c1ad84fd0036 0x129e16a827b0e0a 0x1e0c3ef85e30fd9 0xc0411084a700a2) (w 0x4bc25c80cb0786 0xb82097c01b007e 0xf2c1e7819f082a 0x15bc0918a5c833f)) (q (w 0x6c340806b0b62 0xc060a3877c8443 0xc0438986f50441 0x1b1c29086c28443) (w 0x6c4ef8398894f 0x8843f680f30f9a 0x67c23c830112be 0x9ec23e81b50786)))) (q (q (q (w 0xfc065812f08e2 0x88601f83d30036 0x13f629083450af5 0x2b4079895f0239) (w 0xc043e6801b0732 0x14423887ed033e 0x4bc23e81b50442 0xfc065827b0786)) (q (w 0x2bc08b40cb8036 0x67e1d48736825f 0xfe01f80cb0e7a 0x32e34189a30d6d) (w 0xeac056884b0b15 0x3c2aa80330eb2 0x88600d80130012 0xfc11083d3151d))) (q (q (w 0x88600d8b36807f 0x1d8436e85230cb1 0x178e5d189a28a2b 0x18bc31c874188e6) (w 0x86c43a47458a2a 0x1f1e110876190a6 0x1d1423985cd08ee 0x1f362218515007e)) (q (w 0x191c32888450b51 0x1f341b888e48feb 0x1d8459b47cd933e 0x11cc2e684771067) (w 0xfc3e683770e8a 0xdde00d84430a2a 0x1d7207dc0fb0c51 0x12b600d8515095a))))) (q (q (q (q (w 0x2b844758ab51601 0xf0c25687f50e8b 0x6c43f58094895b 0xa3450f804702a6) (w 0x110c256821b1462 0x3ec240807907b2 0xddc4cf83c3007e 0x1bbe3778772895b)) (q (w 0x2bb42d644ad895a 0x1c4c1de80eb0ebb 0x6343b043bd8036 0x220c0c6c35b077a) (w 0x110c28a84ad0b9a 0xf0c01f837701f6 0x1dce4eb868e895b 0x1f3615188450da1))) (q (q (w 0xf0c3fa87450555 0x2fa450647458a2a 0x1b7c3a2821b0186 0x1d160a1848100f2) (w 0x1d142e6818d1101 0xf642218515133e 0xfc07d84ad0756 0x2d3a0c6c3c306ee)) (q (w 0x1e545a847458036 0x53c41f47958e8a 0x1ed418a879f03ce 0x16fc2de85b70542) (w 0x23ac57087730f9a 0x14541e187f50f2a 0x109c4dc414f8886 0x86c0618257073a)))) (q (q (q (w 0x53e1d58417029e 0xd6c1de8a0f0459 0x6340a785cd1102 0xf642218515133e) (w 0xfc07d84ad0756 0x16da0a7c3c306ee 0x1fd409285ad0fa2 0x109c17a418d8a2a)) (q (w 0x95c1ce89b9004a 0x53c0c6821b0186 0xf0c07d84ad0756 0x3ee1bb899f007e) (w 0xe941ca84231101 0x267c07d8371103e 0x53e397834681f7 0x53a0c6c3710835))) (q (q (w 0x11e428a803f1746 0x1f842af414f81f6 0x145459b422d9006 0x224440743778036) (w 0xf0c1bb8761089e 0xef600d835b08fa 0x22041de84e7170d 0x11f403c811f07d2)) (q (w 0x3ec23c818d029e 0x1b7c0e443bd933e 0x265a213c95f0837 0x267c23c818d077a) (w 0x287c3fc44ad81f6 0x113c255880f11ae 0xddc10d876110ea 0x6340a7847d095a)))))) (q (q (q (q (q (w 0x53e4cf80fb08f2 0x265c1d5826d0b3d 0x139c58c86dd0cb2 0x11f403c8471029e) (w 0x267c07d8479031a 0x49432c40fb877a 0xeac256414f8b7e 0x21a207dc0fb0dde)) (q (w 0x110c357851508e6 0xf0c1ef801b01f6 0x192c35885b10546 0x494478437781f6) (w 0x11c4355847d00f2 0x16c432582a306ee 0x267c28a80fb0d62 0x18cc1e1884481f7))) (q (q (w 0xfc2d386390c5e 0xef601f83e486ef 0x16f21efc0cf0eb9 0x2e1c1ef851b019e) (w 0xf7c5c343e5823e 0x10dc237849a895b 0x146c53c81ca886f 0x213438984ad170e)) (q (w 0x10dc0ec81fd12be 0xd6c1f289970756 0xf644418321064e 0x1e44bb818d0e26) (w 0x267c23b8473132a 0xa5a1ecc0fb077a 0xdc41d283950846 0xee44668882852f)))) (q (q (q (w 0x1e645ba8747062a 0x110c1e1874516a2 0xa5e00d82cd052e 0xa5c166c4b31039) (w 0xf7c131868e852f 0x634389888306b6 0xb3414b80910b9a 0x3ec1de899f07b2)) (q (w 0x2445b042638036 0x98c35886af0a36 0x98e00d80fb0886 0x6c1668091166d) (w 0x2d8c52a8960852f 0x4ba1dccb19028e 0xeac2cf83bd8242 0x189c07583b9132e))) (q (q (w 0x2c6434785bf13f2 0x11f403c829709ce 0x11c41668091031a 0x98c23c80fb133e) (w 0x21dc2c842978036 0x51c4cb83a10756 0x10ac03c81711716 0x1a9c355861908fa)) (q (w 0x24438982970d5e 0x11e4238818d059a 0x6c4cf80fb04c6 0x1ac428f864a80f3) (w 0x115428e84f88123 0x98e4b681c881f7 0xa5e2b981710ac5 0x3321dcc1711715))))) (q (q (q (q (w 0x26921ecc2170346 0x225444443df952a 0xa3c1ec828c87cb 0x46600d811887b3) (w 0x18bc31c85170c19 0x14c0d8446f8c7e 0x6c3ea404f809e 0x5fc0638802895b)) (q (w 0x11c07a81528967 0x2d8227cca31112e 0x12cc27c451f8036 0x147e319851f0ebb) (w 0x178e31785e30c71 0x1dce28a85cd0f8d 0x1dca1a5c5150695 0x145423b85e30886))) (q (q (w 0x11cc2e6881f007e 0x131404885188bc7 0x178c00d86a70d5e 0x1d022f1c44308e6) (w 0x18e4320863f0a36 0xfd23a0c03f0c5e 0x25fc11582770756 0xadc15a81fb092e)) (q (w 0x173424bc977027e 0x178c23b874108e6 0x11dc24b474180f2 0x1d0431984730b9a) (w 0x125e03c85e3007e 0xf341e88a1506e9 0xd6c3eb88c08bc7 0x18e4320863b0cce)))) (q (q (q (w 0x22ba3a0c3c30c5e 0xd6c1e184a50036 0x215a252c40f0bc6 0xa3c36f85e392be) (w 0xa3a3b9c101027a 0x10a449980f70bc6 0xfd44d383070dbe 0xf3424081b50ee6)) (q (w 0x285407782e9094a 0xd2c3c884330036 0x220c1ad85150786 0xd2e3ae83cd094a) (w 0x1d02219c0f502ad 0x110c03c803f0696 0x54c145434b892e 0xf94252c71701ea))) (q (q (w 0x3dc21943e5912a 0x12922f1c28d0867 0x110c28f44a581ee 0x1e401f834b0122) (w 0xd2e166846e8123 0x1eac0068b390195 0x222414787a7034a 0xadc15a818f094a)) (q (w 0xfd43c989d8801b 0xf441e68a150e06 0x132435e446f831e 0x11bc30d80cb094b) (w 0xadc15a800d05e2 0x4fc02884810696 0xfc24b801b059a 0x2b42006c0790122)))))))) (q (q (q (q (q (q (q (w 0x285415b83f503b2 0x1aa435586a5027e 0x125c03c800d0d62 0x38c08c400d8122) (w 0x18e433386408123 0x882178c3c30c5e 0xb341f285cd1216 0x125c441835b05e2)) (q (w 0x207c01f80790886 0xb34419800d0b9a 0x207c441835b05e2 0x110c24b800d0b9a) (w 0x2d3a178c01b007e 0x6c35784c5059a 0x3424b82f10d4e 0xbc60d48152801b))) (q (q (w 0x14621a5c47d0019 0x11e400643e59746 0x18fc28d872f07ca 0xf9600d803f0c82) (w 0x1462237c4710019 0x125e00d8713059a 0x27a228fc13d0ef9 0x78412e86679352)) (q (w 0x196431386dd13f2 0x6d424b84e71632 0xd2c2378479059a 0x6c03c8a15001a) (w 0xbac5408154892f 0x1ff40c78277085e 0xadc48a82b507ea 0x3bc24b813f0602)))) (q (q (q (w 0xd2c1f2800d142a 0x556237807907a2 0x1c4c0aa887b0d7d 0x11bc166800d08f2) (w 0x10cc19e41558036 0x28540778835054e 0x86c23c82f90ec2 0x3403c83cd02aa)) (q (w 0x26d20aac34b07ca 0x113c51842f983b2 0xdc41be8a92867b 0xf3609588a686fb) (w 0xf9636181710c41 0x16442b780af0f59 0x3bc3968139027a 0x2e2a217c01b0d4a))) (q (q (w 0x1a9c0b8842f0a3e 0x3bc1a584790bf6 0x1a940068079142a 0x10be0aa86190c96) (w 0x1a9a219c7bf0b21 0x11e418085fb0772 0x2854077834b08e2 0x554352800d00f2)) (q (w 0xd2e0aa8619085e 0x17621dcc4710d55 0x20d4153873110c6 0x18cc3528a1501de) (w 0x3401f834b00f2 0x1c1421f400d82aa 0x18cc1e1829b0c72 0x18d40cf83cb079e))))) (q (q (q (q (w 0x144419440798036 0x10ac0f082ad0152 0x11e431b84710c76 0x148c12e847d036a) (w 0x6c314860d0c7e 0xf4c31a819f0e6e 0xfc006862f00f2 0x250429088168153)) (q (w 0x159431f84710c76 0x11f40da803f0c5e 0xc0423c86370036 0x1cdc0cf80790152) (w 0xfc3178635001a 0x2b342f2812c80f3 0x148c06540a98036 0x32e35286bd0c9a))) (q (q (w 0x146420684f10ae9 0x10342b7412d8036 0xa6e075812e82ab 0x88427885b70b2e) (w 0x884288812c8443 0x47c3898477036a 0x552096c01b0e5a 0x2a1c05785910a22)) (q (w 0x47c23b81b5025a 0x192a096c01b0e5a 0x2b642de41558fea 0x5540968aee8443) (w 0x1cb408f81b50152 0x1c4c065819f0e6e 0x341e1847708e6 0x148c574412d8036)))) (q (q (q (w 0x1bf4194c06b15be 0x47c0da80a9025a 0x32c0cf87370e5a 0x3423b84730e26) (w 0x13c455e412d8036 0x1864312861f0c1e 0x6c2398713025a 0x1af426480ca825b)) (q (w 0x6c54285b68697 0x268c54285b0881b 0x13240aa806b081a 0x2b424081b50e42) (w 0x55600d82e9073a 0x1abc3678b410ffd 0x67c1ba835b02aa 0xf3c1e1834b0e6e))) (q (q (w 0x3409680a90796 0x67c3f841558036 0x186c30f84f1062a 0xf3c1e181550c32) (w 0x6c054800d0796 0x1444376857482ab 0x49407583bd0b2e 0x9744d185b70d96)) (q (w 0x16f442286ce8697 0x10341a587f4881b 0xd2e1e187130e42 0x12ba206c01b10b5) (w 0x6c38e442f87be 0x10fc0338526887f 0x39c3da81e503ce 0x1a8c2c883bd01ca)))))) (q (q (q (q (q (w 0x1abc092825d0bae 0x1444376856e80cf 0x1aac12e812500ce 0xd2c2d886af0c96) (w 0x2a409687210a5a 0x1c4c0658737033e 0x187a033c00d02aa 0x1c8403386190dc6)) (q (w 0x6c0aa8713025a 0x2a600d86e280cf 0x67c21581e10ccd 0x1a3458e86890d0a) (w 0x32e39086830c8e 0x39600d8add0369 0x6d40728ab50441 0x2ad435540e58036))) (q (q (w 0x6d406580e50d5e 0x19c23c847108fa 0x252a072c01b001a 0x2a1a073c5670dbe) (w 0x14442c4812d815e 0x1cdc0cf817101ce 0x32c072864d0c9e 0x11e4238847d036a)) (q (w 0x39600d800d00ce 0x39430c8ad90b49 0x11c423e81b50196 0x6c006806708f2) (w 0x55609285b281cb 0x67c1fa89a709b1 0x47c00683cb02aa 0x183c0b880e683cb)))) (q (q (q (w 0x193c0cf83f5134e 0x39408f81e50c9a 0x11c41e581b50196 0x34033847d08f2) (w 0x19e00683d30036 0x1642065c12d0b2d 0x287c0a940e5825a 0x128c145828d0352)) (q (w 0x100c4f741e586ce 0x13c42c842219332 0x1f3c006434b8b2e 0x125e3fe87aa88df) (w 0x3242518a1f0519 0x127c21445198442 0xfd40c08403060e 0x5141758a7d056e))) (q (q (w 0xdd41ce83670a32 0xb5c174848108e6 0x60639e82d50fce 0x16b430a829b0b19) (w 0x32c30f429b8d02 0x1862183c7131346 0x39614d830701ca 0x32c1c983150959)) (q (w 0x3341598195061e 0x13842548491092a 0x173453f873d0a0a 0xc1e456828a8197) (w 0x32c248c92b0b49 0x1862065c5cd085e 0xacc06582590866 0x81c2518505092a))))) (q (q (q (q (w 0xa6c072850d060e 0x5144af842f06ce 0x200439681b5023e 0x1f9c18082d708ee) (w 0x6042e6871305aa 0x10ba065c01b0e7a 0xf62072c22103ca 0x51453e874914a6)) (q (w 0x29fc065848501ca 0xb543f381810b9a 0x1e439e83c308de 0x1412065c00d00ce) (w 0x113c223828b0942 0x10bc048894e81cb 0x6d44af80e5109a 0x11420c0c01b08fa))) (q (q (w 0x8045eb81a70092 0x6040a28a7d056e 0x1cf439b819f0602 0x32c072847108fa) (w 0xf4c006807900ce 0xf4c1bb4067801a 0xa9c4694079801a 0x1cdc0cf88971462)) (q (w 0x21e0438853082a 0x1ffa065c01b0235 0x32a072c01b09e2 0x1fac4cc411b92be) (w 0xe7424f889b0186 0x67c1748375084a 0x103c2e689950e6e 0xdf400683cf010e)))) (q (q (q (w 0x225a03cc07900ce 0x4944704181918e 0x169c314863316b2 0xfc03c847d036a) (w 0x79600683d30036 0x2b406186ef022d 0x67c407822d01c6 0x11e423e840f089e)) (q (w 0x79403c800d010e 0x20c213422180ce 0x200c0ff8019003e 0x31c010819b0ee2) (w 0x13e45188101020e 0x11c4110847d112e 0x19c03c81e509ba 0x47c4af892a8033))) (q (q (w 0x1cb42d38301036a 0xf4c39b819f08ee 0x18d402885210c76 0x34319801b0c7e) (w 0x7e01f80670032 0x17342118bab1689 0xa2c4c28087033e 0x1cf403381810436)) (q (w 0x2f2a03cc00d003e 0xa2c0d5847108f2 0x6400f80790436 0x17d2006c067001a) (w 0x11e423e8b17161a 0x191429185170cde 0x3c009882f0b8a 0xb2425782070012))))))) (q (q (q (q (q (q (w 0x1eaa00cc6790596 0x6401983ab07d2 0x18b45478a7f105e 0xb2c16486650cba) (w 0x26da006c03f001a 0x660068881031a 0x7e26484cf0db1 0x7c31184c30c49)) (q (w 0x3bc50a88ce807f 0x2154062815280cf 0x6c1c2407984ae 0x40600d811c810f) (w 0xe2208ec01b077d 0x6c1c3418d8036 0x79600d83c0836b 0xcd20ffc01b0665))) (q (q (w 0x6c45442218036 0xa6e00d88de845b 0x2972153c01b10f1 0x6c40343338036) (w 0xdd600d838a866b 0x20ea1bbc01b0f59 0x6c37c437d8036 0x45600d8114870b)) (q (w 0x2e921c3c01b0bdd 0x6c53243898036 0x6e00d80508717 0x472028c0e303c9) (w 0x3a408c43bf8622 0xf06096862281d3 0x6d21f4c2cb0eed 0x2cc0c644238a1e)))) (q (q (q (w 0x10be53680ca884f 0x57c0c7846d0935 0x19fc4ed86148867 0x11be4ed8584888f) (w 0xccc5ae449f8b1e 0x108e05984228667 0x187a250c50f0319 0x126402c44f9862a)) (q (w 0x17c0654059822e 0x14663de86968a2f 0x2b9a28fc05f0ad9 0x12dc2dd452794a6) (w 0x13a61b884e88a5b 0xab22ebc48114e5 0x3ac1de45ef8a1e 0x7fa333c6ad0bf7))) (q (q (w 0x1dd41cc4685862a 0x1b0e07181168d47 0x1b9a371c8f10bad 0x222c1ac41318262) (w 0x1cdc23983ef0a12 0x223436d82e905da 0x52415180c30756 0x2eb433a86bb0b76)) (q (w 0x143c11b801b0caa 0x1b9a376c01f0c46 0x166c13285d70256 0x6c32a8bad0db2) (w 0x1be600f86230a1e 0x181a38ec4811759 0x4e4376871d12b6 0x19545d9812b0df2))))) (q (q (q (q (w 0x7c311850f0036 0x1be637c8bb28ddb 0xeac1f884e90731 0x1bb437c84e98186) (w 0x188c11b8bad0d76 0x50c27446ed803e 0x188c11b8bad0d76 0x2eb2274c6ed003e)) (q (w 0x27a42eb46ed88e6 0x19541328129175a 0x7c311850f0036 0x1b4c274859b0db2) (w 0x31c2ff401f8dda 0x14430893889d3 0x61e0c384088bff 0x1522204c01f068d))) (q (q (w 0x1522376c27304e2 0xac2a442b18562 0x1be629083468057 0x1c761f8830101dd) (w 0xc341f381070109 0x1ac080410781de 0x1a2c54686070e83 0x38c083811f1232)) (q (w 0x1aec33a811f0e3a 0x269c1bd8bc8820f 0x19d408f871d07e6 0x174c1a3475d8d76) (w 0x41c3ae83d30ec3 0x1a74058801f0a42 0x1c7436c859b0fce 0x1aec33a88d9023e)))) (q (q (q (w 0x22c186881a820f 0x41c36981fd06ae 0x236408f871d0fce 0x11b2083c6bb0cea) (w 0xf4c238849b1742 0xd5c40d83f30616 0x38c080446d83fa 0xf4c2e984088ebb)) (q (w 0x11b4369852107e6 0x47c38e86d90fce 0x11b635d867511b2 0xc4c1bd875d0219) (w 0x17423689a700ee 0x166c34e80b1020e 0x19d446c871d0fce 0x15e203bc11f0d76))) (q (q (w 0xf242cd8077024e 0x7f4091857880ef 0x3bc19385bb086e 0x1aec1fa83f31086) (w 0x1dc08f89c70cea 0x3bc09185ba820f 0x20042bc83af07e2 0x1aec4e3810706ae)) (q (w 0x41e03b811f0cea 0x4361f8878101b5 0x1d821bdc51d068d 0x15e409185bb0a5e) (w 0x1b6429082b703ea 0x7c5ea82710dda 0x41c3698077023e 0x1dc095865480ef)))))) (q (q (q (q (q (w 0x49429641078af2 0x41c33a80770caa 0xf4c03e41078d76 0x41c094859a80fb) (w 0x29ca03bc0770caa 0x1ac53d410788fa 0x1b3442b8404875f 0xd1c2298311087a)) (q (w 0xc460ff848d003e 0xe9433a86bb0471 0xf261bc89928473 0x1b4a21ec84307ed) (w 0x11b654f81e108e2 0x28fa296c0490809 0x18408a452f8432 0xd0423d89f08d9b))) (q (q (w 0x1d7627683468e3b 0x18a23b0c4750e41 0x1b623b8c63f0a46 0x80a3b9c6550a46) (w 0xeea101c48308ea 0x148c3284777930e 0x148c4be477d8d9e 0x148c2e5478193f6)) (q (w 0xd7421145578aae 0x1d8e3b186488847 0x1b1a3c8c7610bc9 0x155a3cac64f0a46) (w 0x155e004800f0026 0x1e662918bef03fd 0xc543cc8ad703fd 0x1e44238877d0dfa)))) (q (q (q (w 0x29cc1ab83430ec2 0x1434127479988ee 0x1df43c886fd062a 0x1454238887f08a6) (w 0x1624059860e849f 0x167405986248f3f 0x1e523cfc79f0a46 0x1d8c3c8848908e6)) (q (w 0x93c3b983a1074a 0x22f412d424f8dfa 0x1d8c24486fc84b7 0x17941d087e70f2a) (w 0x1e02244c5570ec2 0x1e060b4816302ce 0x1e0445b84730911 0x1452244c7730a2a))) (q (q (w 0x1ac2f247738a12 0x47c1f147ad8ec2 0x1f9c3b1879907e6 0x155c3c088430b3a) (w 0x14543b984650f5a 0x25b41f147ad94e6 0x29cc3d685230b12 0x1e641f9811f0ec2)) (q (w 0x11943f387631086 0x155c3c085150ee6 0x764131477388ee 0x68437b849b0ec2) (w 0xd6c3cf882f0ee2 0x11dc5398087031a 0x1e5417285530a02 0x1df43b184730b9a))))) (q (q (q (q (w 0xec4238830b0dfa 0xf0c39b83d3033e 0x17942ab87810ee6 0x143c3cc824f0912) (w 0x1c841d087610a2a 0xf4c09e83f0810f 0x93e57288a6831b 0xc54131c06303fd)) (q (w 0x179601986608913 0x19ba37bc72d14c5 0xca4539476188e2 0x47c1e986fd08ee) (w 0x1c843c085570dee 0x1422194c515010e 0xca404383ef0926 0x21e3c885150e42))) (q (q (w 0xd1a194c05f0231 0x13ac1a34493810e 0x155e26883468a2b 0x16623480590c65) (w 0x1b22234c4ef068d 0x64c21a46fd96ca 0x10d607a8ab68327 0x14221c1c383022d)) (q (w 0x1e141a34721946e 0x1dc627389e48ec7 0x22a3b9c711068d 0x14da3bec06f0052) (w 0x47c48f89bf17f2 0x1f44f186a08f03 0x1a4434f86950cc2 0xadc30b81210b5e)))) (q (q (q (w 0x47c15a82710b1e 0x7e415b407d8f02 0x47c48f807d0a6e 0x102c01b407d8502) (w 0x210c54483f3064a 0x3fc08f86950cc2 0xb34388853e806f 0x7dc47986910d42)) (q (w 0x29f41f8853707a6 0x19244f08ab9006e 0x1f42b6811f0256 0xdc09185ae806f) (w 0x163a01bc07d0ada 0x1f42b68037024e 0x1f6290869e806f 0x9c64e380ef158d))) (q (q (w 0x17ba055c37f0155 0x13c085423b8476 0x42e2728346809f 0x1a42140c037085d) (w 0x1a7c29087110152 0xc9623c80a98d32 0x102e388875d0d21 0x27a22c7c74b13d1)) (q (w 0x51c15a45ef806e 0x1e462fc851f0f03 0xdc3c8858f0c91 0x7843de458f8bf2) (w 0x1e042fc86170c92 0x5c42c7880d0b1e 0x1a5a2c7c5f90c2e 0x1a722c7c58f064a))))))))) (q (q (q (q (q (q (q (q (w 0xec4288440b8816 0x1e4610487370a23 0x163c12c85ef0bf1 0x1f4c09d878c8bdf) (w 0xa3c3d384b50b5e 0x1a5634a80e301d6 0x1e363918141123d 0x24842d7813b009d)) (q (w 0x3ac34a828f0f4e 0x29b401b811701c6 0x13dc2f786490f1a 0xd1a027c0690b1e) (w 0x1a74276871100fa 0x6e425e404f809e 0x14622c7c77700fb 0x15b428f81e3064a))) (q (q (w 0x1a442fc8617009e 0x1a8428e8772809f 0x13c5544325809e 0x11f4054404f864a) (w 0x211c282404f809e 0xc9610684bc8153 0x2b0a138c13904e1 0x146c34f4519809e)) (q (w 0x1e9c22f88408adb 0xa022f7c20d130e 0x17bc3c082818a3e 0x284c28c85f91576) (w 0x1a6c034856d0d42 0x147e2058087009e 0xacc0058047131d 0xeec22f81fb0362)))) (q (q (q (w 0x284c28f84bd0a6e 0x102c043856d0d42 0x13c34d80690a32 0xadc0a382808817) (w 0x7ec15985f904e6 0x14dc23b804f0d36 0x1e4a140c04f0d36 0x1db44a4851f828a)) (q (w 0x260a34ac04f0d36 0x12ec28384ab11de 0x102c34a8281042e 0x2104145428180d2) (w 0xa043a54695851a 0x185c3e286948d3f 0x5c434f80690e22 0x17e423984710d2e))) (q (q (w 0x13c34d86170a32 0x12bc46e83688a33 0x5c43e2869f851a 0x1d2c23989950d2e) (w 0x138423b84b90bf2 0x1a6c38886170a32 0xa04034840b009e 0x11c4085869880d3)) (q (w 0x1a4350856d0e22 0x1a52027c04f0d36 0x1174166406988e2 0x209c0654281810e) (w 0x138659486548817 0xadc15a818f1655 0x15b608f81188a33 0x1a222fcc2a50925))))) (q (q (q (q (w 0x17c03086050906 0xb3230bc1470aee 0x19cc17f86978e6e 0x247c02d42ff8d72) (w 0x1fcc1868281010a 0x15dc17f8341063a 0x120c23d860500be 0xfd41f9805d0d72)) (q (w 0x181202dc0870c2e 0x1840358577151a 0x21c30b805b0d12 0xcbc08e405b8686) (w 0xea434d87ed0942 0x2161d083c30a1a 0x4761f983d30599 0x2161d881dd0109))) (q (q (w 0x776435882d0b31 0x1ae433980850d2d 0x67c166408595ca 0x772140c6b90ce6) (w 0x21434482cd10e6 0x21c35c867315ca 0xfcc08e82810d36 0x15b2042c34307ea)) (q (w 0x21409f8ae500b6 0x4943db405b810e 0x1d5c4e18492810b 0x15441238a231782) (w 0x1ae40c8828b1462 0x4760bd817d02ea 0x21c1cb8b13068d 0x68c0e787d313e6)))) (q (q (q (w 0x5d435c811d0356 0x1d74355411d82fa 0x5ee5e0834682eb 0x1b2a0e7c11d04a9) (w 0x120423e8bc10a2a 0x77608e88030da6 0x21c4b88a1d051d 0x19cc12b821103ba)) (q (w 0x6a4005811d0d72 0x287c14741cf839e 0x12f4590813f0372 0xb34159826b056e) (w 0x73c2a888030036 0x474108821912e2 0x1b4a0e7c6730d72 0x5ea0bacbc102ea))) (q (q (w 0x1b4c36584eb0902 0x4740e780871006 0x9bc590417b88fa 0x5ec12b41cf84d2) (w 0x9ac249411d823a 0x11f424083971626 0x4a4065417b9642 0x91e0d4898683bb)) (q (w 0x1a6c09488670f4d 0x194c123898700f2 0x92c339817b04ce 0x73c2cc811d0492) (w 0x5ec0d1828a82f7 0x124a0bdc11d0492 0x19cc02081d712e2 0x73e147828b0d72)))))) (q (q (q (q (q (w 0x75c4b7808702e9 0x13ac0e78935003a 0x2ef4240847d0d96 0x28c4108824d0da6) (w 0x1ae4339852f0516 0x1734417401d823a 0x6ac44d817d0b46 0x1dc435541758352)) (q (w 0x84442486d7059a 0x120c0e982510d12 0x6ac0d18175177a 0x760bd811d003a) (w 0x47606280c70aa1 0x18a20bac76f0c95 0xd1a0bdc63f04ba 0x16f20e7c087046e))) (q (q (w 0x124a108c657024a 0x11ec22183ab1726 0x1d12123caaf0e6a 0xb3400d875308f6) (w 0x1cd412381fd155e 0x1aac079863a848f 0x92e28987968493 0x15ea128c44b1309)) (q (w 0x109a137c55b04c2 0x132c00f42818746 0xcbe1ad81e485ff 0x1b621adc05f0bb9) (w 0x9f415543a38a36 0x784286806b0392 0x7dc0fd854884fb 0x63c1198548884f)))) (q (q (q (w 0x15e2250c2b7056a 0x11ec3d444eb828e 0x2a7c297c06b0a2b 0xf4c2dd81251256) (w 0x1c322a4c4ed0ba6 0x1aec54f85d30792 0x1aec39b83ef0cea 0x9b21e4c5d30cea)) (q (w 0xec45bc86d900ee 0x9b654f84710da6 0x9b42b6c47d0c0d 0x51420d426d953e) (w 0x1aec42183f508e2 0x299c0cd867505aa 0x2dbc54f81ab14e6 0x6c1dd441b8a22))) (q (q (w 0x168e5b7850d1576 0x17761e9813907e5 0x32a136c26d0791 0x1a7400d86230166) (w 0x2a7c03b850d0472 0x8e62e987a900d6 0x1cdc11c8301165d 0x8e62e986bb0cea)) (q (w 0x1ab411c854909c1 0xf2623d8a9e8473 0x9b41f785490d59 0x1ac188426d89c2) (w 0x1b4c23687a90a1a 0x138413683c90686 0x8e2136ca9f08e2 0x2de41f983d308f6))))) (q (q (q (q (w 0x19d435d8791028e 0xc462e98a9f04da 0x78c1e48a270919 0x143422983110af2) (w 0xc4654f84710da6 0x8e42cd841b0b45 0x14241e9873708f6 0x9b433a86bb0622)) (q (w 0xad211cc5d3153e 0x9b428483eb064a 0xada188c2390ba6 0xf2c1f589a7127a) (w 0x51c3d285788793 0x118c1e485070942 0x8e41a1831108a6 0x70c13684710da6))) (q (q (w 0x19d435d8a9f0a1a 0x8e654f856d0ba6 0x15ba136c47f0d89 0x26c57143118f22) (w 0x143400d87768793 0x27a4355441b96de 0x4a412c846d88e2 0x78404882908943)) (q (w 0x9ac13380108123 0x107e215841e8523 0x2a7c2e9844b0649 0x2bc29780ca8a93) (w 0x47c54f885d14e6 0x15ba297c549056a 0x14bc5bc81410dca 0x7640cd885d14e6)))) (q (q (q (w 0x18642a482b50566 0x622297c23909da 0x51c2b78517015a 0x152415a811f0a5e) (w 0x8e42768a9f034e 0x174c5b7885d14e6 0x12341a285148313 0x1014229845f0d56)) (q (w 0x13b454f850d0092 0x2dbc2e981890472 0xad41b682908093 0xad222fc13f07a6) (w 0x12409f845f0eee 0x174c0c48a9f03b2 0x8e4276856f16de 0x106e0c4841a8093))) (q (q (w 0x16c45bc83bd0c31 0x1242168141145e 0x38c20d82b3056a 0x2dbc0c4828b051e) (w 0x12611c84ed0d4a 0x29cc0b885130485 0x124270825d10ba 0x62611c84ed0c32)) (q (w 0x1994352812b0621 0xc4412e846c8623 0x1abc0c480af16f2 0x21745398a9f0ba6) (w 0x13b430c804909c2 0x13b454f86b30472 0x258428a41898472 0x1e44353856f0856))))))) (q (q (q (q (q (q (w 0x1994352850d08f2 0x78454f85d30d5e 0x8e427688a50d56 0x2174539804909c2) (w 0x5dc25082548623 0xc6418e840484ab 0x288c0d3846306da 0x1a942e985d904aa)) (q (w 0x24410c80cb015a 0x124270812900d6 0x2dbc54f885d14e6 0x8e4276831116f2) (w 0x11e41b742558312 0x2c434882550006 0x24410c80cb015a 0x13b454f832d00d6))) (q (q (w 0x4a45b781890472 0x124270831116f2 0x2a7c28a885d14e6 0x2a7c11c84ed0772) (w 0x24617f83468093 0x2a1a0c4c049068d 0x1e142494239823e 0x167c271859a84ab)) (q (w 0xc7634983468623 0xdbe2dc86171255 0x116a18dc3cf0635 0x1a4c24943b9879e) (w 0x1b4c1be8654880b 0x106e349818886fb 0xd1a216c1ad0a59 0x84c480445b8986)))) (q (q (q (w 0x117e5d683468427 0x11b6349875d0ce9 0x33e0758383019d 0x28c410d804716f9) (w 0x96445885a7112e 0x13dc2dc870103c2 0x131c32b438388e6 0x111423f86888943)) (q (w 0x28c40cd85130496 0x86c1c08ab707f2 0x92e349889701ea 0x96412589e90d95) (w 0x29cc23981570042 0x28c407a81a3156e 0xe0426e88970302 0x29ca125c6930436))) (q (q (w 0x21c12584810706 0x92e34984a1019e 0x137444b85cd0869 0x1a4c10d838117ce) (w 0x2262067c0cf0496 0xbec0c3424b89f2 0x33e067870e830f 0x2adc45d871910f9)) (q (w 0xbee10d8853105e 0x1a4c1c084010e11 0x1a4c10d85cf0d2a 0xe0434984f705f6) (w 0x1592067c0cf0e1e 0x33c3a742fb8a2e 0x15fc5a385ae819f 0x257c07443838aba))))) (q (q (q (q (w 0x27ea1fcc13f0b5a 0x247c21acb210a42 0x11160a389bf17f2 0x1ebc2a744a18036) (w 0x3a42dc44e194e6 0x49c02f863b027e 0xb3433988730b32 0x2d3402f87a30d72)) (q (w 0x13b6539847b0aee 0x13b429084e10af5 0x6c3c1848308f6 0xca453944a18942) (w 0x146c2f544e18aee 0x3a41c144ed93f6 0xe0e1d186da81d3 0x3a606580e914d5))) (q (q (w 0xfe21d1c4750941 0x18bc539811f028e 0x2fe452b43f98746 0x12841fc872b0eda) (w 0x146c34643a38746 0xe8a27cc01b07f3 0x1e0a1d1c4a108ee 0x3e2250c01b0906)) (q (w 0x6e419288971146 0x29d42de41a5834a 0x14841b743258af6 0x4fc08f87ed064a) (w 0x6c222832594e6 0x9ac21a8a350376 0x6c166844516fe 0x6ec19282b48377)))) (q (q (q (w 0xe8c00d84a1088a 0x13e2192c4710377 0x1a3a1b7c1bb08ea 0x6ec1b7c36f08ea) (w 0x1cf451186948943 0x252419284a11416 0x6ec23b81bb0746 0x284c23a8a56864b)) (q (w 0xc9413582670376 0x1a52135c1bb06de 0x11741458bc7034a 0x11dc4ca8a090982) (w 0x9ac10d847108e6 0xe7a0d2c3a30376 0x6ee1768367018a 0x9601280231005))) (q (q (w 0x20ba135ca210a71 0xbb60a981570592 0x157a192ca31140e 0x225c46e85cf084a) (w 0x86c0028a0704ae 0x109419e85cc86df 0x287a19ec21b04ae 0x1304381850907ae)) (q (w 0x28c4559878b04f2 0x62c44b836f004a 0x12a4119841504ae 0x542012c21b04a6) (w 0xdbc0d280250302 0xcf441782c904ae 0x2a6459340258436 0x28c40c0821b02be)))))) (q (q (q (q (q (w 0x9e454c8a3282a3 0x31c0a8833d8fd6 0x28c41928021017e 0x69410d80250302) (w 0x5460b283ba804b 0x94c192c1810649 0x2a7a1d1ca9f0042 0x173c0d843bb9462)) (q (w 0x2a7c0018165120e 0x6c42e78ab687af 0x31c54f80050006 0x28ec28444a18776) (w 0x59c0dc87eb0a32 0x1400183a30942 0xeec22183d7017e 0xf5e030857a8777))) (q (q (w 0x1f4a1ddc3bb0519 0xeec192426b84d6 0x2b4c01243bb953e 0x28c40cd816d14e6) (w 0x128654f83bb1006 0x5f413585cd120d 0xeec401818b0346 0x128422183a3153e)) (q (w 0x5f63828a9f1462 0x13642d481230acd 0x165c3c8857484d7 0x19bc35b81290256) (w 0x7bc3be43a38ca2 0xd2c2b789a70d2a 0x12e439881b91566 0xa2c094812b0976)))) (q (q (q (w 0xf4c2848507051a 0x1994352864b02ea 0x47c54f83a309e2 0x26721d1c70504f6) (w 0x11c5fa851903e6 0xa2c15b873d051a 0x110c382811f0746 0x7061d281c08747)) (q (w 0x17da1ddc445010d 0xb7418f4445800a 0xbae16a82ea85bb 0x2202123c143048d) (w 0x21ac1c3431f8066 0x10ce0cb8432870f 0x17ba250c4cd0eb9 0x148440444c182ca))) (q (q (w 0x660198018899b 0x1a7a26cc5250dc5 0x21c30041838306 0x10b648a842c89f3) (w 0xaaa28ac523068d 0xb72155c2a5010e 0xb6417542dd85a2 0xbae290838485b3)) (q (w 0x17fa291c12b0819 0xf9c04f4525818a 0x14b60b2858e813f 0x2a62297c1710861) (w 0x13c43374539836e 0xe8c58545498cca 0x153e0be860b0e0a 0x12bc3828367060d))))) (q (q (q (q (w 0x7140b984170b9a 0x564295853b047e 0x153c027849d0a26 0x20aa0acca9f02fa) (w 0x12740b783ff08ee 0x12045a1416f953e 0x83c29e853502de 0x79c0ed85a114e6)) (q (w 0x2d405b8159030a 0xa7414f81170232 0x127428682a9055a 0x2be407f8a9f0746) (w 0x20da05ac5130a1a 0x2d430540b78746 0x1a8a05ac17d016e 0x5f42a7804f0746))) (q (q (w 0xc1a05ac0b50742 0x2d41b3870501fe 0x2a7c0be854f009e 0x52c2d085c2816b) (w 0x2d60be80b5029a 0x2d40be825d0c15 0x16dc27885b0816b 0x2a7c2f184ae816f)) (q (w 0x3dc146414b8e0a 0x13c0a583670ab2 0x1c1454f817d0a9e 0x53656281b08297) (w 0x27ac1e688d90ae9 0x14242418acd08ee 0x52c0018443029a 0xa2c05a80b709e2)))) (q (q (q (w 0x4bc1a5414d8e0a 0x5343bf82d902b3 0xe8c278866f0296 0x153c02787550886) (w 0x2dc0be860b153e 0x6e434a414b816a 0xf4c24185090516 0x110c05a8705016e)) (q (w 0x7bc0528b2a829b 0x20e09a80830226 0x40c02a83ad01b5 0xa4145828d0106) (w 0x1ac2b78a73026a 0x199408c88a700ba 0x534566800d0182 0x2a7c2a7804f0eaa))) (q (q (w 0x52c097834b016e 0x2d40be860b0e0a 0x1cc414640838746 0x9ec05b814b0106) (w 0xd2a041c0b50e0a 0x14240dc8723077a 0x213c29c800d0566 0x280c1b388dd0b9a)) (q (w 0x13dc39885d90b62 0x182c54f854f009e 0xa34023827b02fa 0x1e2422187050516) (w 0x4dc28c40b58106 0x56418380b793c2 0x1d541d180b5000a 0xa2c0be860b153e)))))))) (q (q (q (q (q (q (w 0x2d638280830f12 0x1c8a081c0b7143d 0x3415985090372 0x23742e6884f0a72) (w 0x2a04081855906ce 0x153c027875509ee 0xa340238a9f02fa 0x19bc22187050516)) (q (w 0x182c1d1812e8207 0x13c4081834b02fa 0x2d040418789016a 0xfc2041c7050dd6) (w 0x1f0428440b5827e 0x4d627e805a8207 0x52e2bd85210aed 0x16f42bd85e90d5d))) (q (q (w 0x16fc2f4857c829b 0x6940a6851b0d62 0x6c0a3813f023e 0x1abc28d86b0829b) (w 0x15f428d857a82b3 0x16bc1f1857e82df 0x5cc4958b8482e7 0x5ce09f8145023e)) (q (w 0x265448288e31361 0x199435586ad001a 0x5340d2832d0d4a 0x5340068508830b) (w 0x7160b981a5065a 0x7140edc92b0b75 0x5cc0c2813f023e 0x282c0b541c58a42)))) (q (q (q (w 0x76c00683ef0fce 0x1194233849513e6 0x47c0d2832d038a 0x5cc0c2814d027e) (w 0x34281416b8a42 0x71620a84130d76 0x76c1b08473063d 0xfb41f580331362)) (q (w 0x4fc08f816b06a6 0x5cc0e28521030a 0x5ae0d2832d029a 0x16e02d86850d95) (w 0x5cc0c281a502d6 0x93c0a5416b8a42 0x6940b5847102e7 0x14840a3813f023e))) (q (q (w 0x47c0b981a482d7 0x11c42908147027e 0x444628a4c82e7 0x250c15940118a6e) (w 0x25ca0c2c227110a 0x61413382910e16 0x11cc23b8a13023e 0x288c1834185829a)) (q (w 0x11dc292873d030a 0x284c09f81a5065a 0x3a20c2c473029a 0x99c3af8a731412) (w 0x284c50581850022 0x51c09f8145023e 0x5cc0b5849d029a 0x4402d87ec8023))))) (q (q (q (q (w 0x2bac0d2852102e6 0x4600d813f023e 0x16e0be821b0e09 0x158400d84770295) (w 0x51c008806b00c2 0xe2c0a54011834a 0x53423b83ba829b 0x694035806114e6)) (q (w 0x146c320414d8036 0x443b6416b8c7e 0x6c5fc84ec82e7 0x5f600881730e56) (w 0x25cc2388299149d 0x71639e8b02830b 0x5340be8bf9030a 0x440b9838b0e56))) (q (q (w 0x53421a801a829b 0x12f4166801a82e7 0x146415b8a31037a 0x445fc814d02ce) (w 0x5f4408817282fb 0x16e20b9c01117f2 0x10d20bec5bd0a42 0xadc15a818f0e72)) (q (w 0x6c1668bf907a6 0x18fa008c011029a 0x52a0c2c63b0a42 0x440be80ed037e) (w 0x5cc0d283bb030a 0x4600d814d0fda 0x6e06380c502b9 0x1862062c4e70c4d)))) (q (q (q (w 0x1d22076c591015e 0x3cc317414d826e 0x1ad42b9415d8d02 0xd9c10f84ae82e7) (w 0x6fe0f08240834b 0x16620bdc17b0c19 0x134c31b41db8f7e 0x1ac34441e78c1a)) (q (w 0x5c4062879c83df 0x141c22140c58dfa 0x89e1e4871c841f 0x1cdc07e828f05ce) (w 0x128c282873d13d6 0xf3c1e5800d0592 0x8fe382808307a6 0xe042f281990729))) (q (q (w 0x20c251820e8333 0x144c3df420f8092 0xeac1a58261040e 0x124041821b0c16) (w 0x1ada120cb410e0a 0x8fa127c6a509e2 0x124006819908ea 0x8fe12782410886)) (q (w 0xb82133c4430a12 0xfbc1ca82fd124e 0xfbc1338323041e 0x110c2a48241047e) (w 0x332107c24f0092 0x1ce415a82b7031e 0xbe017808e847f 0x23e0ce8011009d)))))) (q (q (q (q (q (w 0x67635284f50c69 0x1eaa120c1d5051d 0x2a7c22d424f8022 0x269c1ab883884cf) (w 0x63440c87e48523 0xd34148418d87a6 0xa4646c89d30fce 0xd9c0dd85cd095d)) (q (w 0x11d44af4299843a 0x210c0178736853b 0xf4c0b0816304e6 0x274a017c3cf0796) (w 0x1cdc1e7800d0ef6 0x92c2b1427382ce 0x17c0a5424b8c42 0xaa60de8508853f))) (q (q (w 0x1a62191c9a70ab5 0x12422f434b87ba 0x1cdc17482e7001a 0x9d40618759073a) (w 0x9d60b380870fd6 0xfd40b38033062d 0x34019873485d3 0x44157879305d2)) (q (w 0x9d6154816704ea 0xba60b2800d0979 0x64c18780170061 0xba423f82e70fb2) (w 0x59c0af80330e6e 0x5141f581f5037a 0xaa413a81f7056a 0x124467845e802f)))) (q (q (q (w 0x21c0b380330e6e 0x80a018c2a9002e 0xb9c23f819300fe 0x3407e81af08ea) (w 0xcc00b87370062 0xaa41e783cb02ce 0x37c11880da802f 0x3ac07985a68063)) (q (w 0x1914326873680ff 0x16cc2d5873681bf 0x1db40a540eb87a6 0x1fc3194193923e) (w 0x48c2db407f94b6 0xa4c32342038aea 0x213407442758b5a 0xaa6090811681d3))) (q (q (w 0xb9e307812b0ac5 0x141a174c1470401 0x1fb2187c2d7097e 0x13c424943178d9a) (w 0x2a7c00881ce873b 0x4424941cf86da 0x16f403581148747 0x7c58384c30d5e)) (q (w 0x244c24088ed0746 0x2b400d833b05ea 0x73c5008449072a 0xb4c1f783f1023e) (w 0x176c25f87bb061e 0x141c008808702ca 0x6e4145836d153e 0x4412a401b8a12))))) (q (q (q (q (w 0x89a08ac47f0092 0x4543ee81990722 0xf2c1b583b902ce 0x6e40c8828f0516) (w 0x198208ac01b07a6 0x3f40cc866508da 0x6441b5811507ce 0x4404381670372)) (q (w 0x59425e801b0796 0x69c2168318822b 0x12f20ccc3b908c6 0x2e6c3b141cf82ca) (w 0x12140eb8a1b049a 0x1041458049010e 0x6441b58af1051e 0x73c0de81b90796))) (q (q (w 0x6c1e98199022a 0x1f9c46741bd8022 0x73c250867e839f 0x1a04345865d0e6e) (w 0x12fa113c3b902ce 0x93600d83cb02ca 0xa3c07184a10695 0x89c1e1824d0e3e)) (q (w 0x21c08a8199037a 0xdf20ccc01b0022 0x440248199003e 0x66420286908333) (w 0x2a1a0ccc0110092 0x17d41d580ad0dde 0x93600880330eb2 0x66412681cf0e6d)))) (q (q (q (w 0x4540de8481044e 0xee4008808702ce 0x6e509801b07a6 0x225c1b781b90e41) (w 0x6e00d8a310302 0x146208ac0051315 0x666146828f042e 0x124a0dcc3d515a9)) (q (w 0x4ac2bb41bd90b2 0xd741c642278ca6 0x95607981e4849b 0x167202dc05b0091) (w 0x204c2cc42d38252 0x11c402d42f58492 0xc6623d805a861f 0x20bc55b809d112d))) (q (w 0x139c2cf409d8436 0x554326433b8b22 0x47c1fa820b02ab 0x30c37783ab04d6) (w 0x105c0110dde 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,122407096840666035289022479),(3,1026919682631073927),(6,133605495595214),(8,1581239),(10,657604719695413264),(11,1139529467410391213),(12,8486497688185728516296),(13,139100771770541),(14,1080966727188471920),(15,16241320050),(16,1094477526137757831),(18,133603213631566),(21,40212879281571180919325734689263722610),(23,76472712425310316846645401),(24,7969808679346279465096),(25,14497276099),(26,941344690761965702),(27,14362001441),(28,1139544310817661106),(29,66498447125093785481150608),(30,497712046973484638866670493838),(31,16241836151),(33,594280738807008908822534692914),(34,7969961829224621981831),(36,1982587),(37,6715299460346743750688),(39,14362787926),(40,698125018559299658),(44,102265050628118),(45,15704973435),(50,126458199982199),(51,73148535509389344387907741),(52,1085470326480289964),(56,139102986576077),(57,113261375783055),(58,117659959230615),(59,16241279009),(60,532372856547274895651708911754),(62,1139543758712709291),(63,12483526683),(65,15704932475),(66,576496490391207965),(67,1572993),(71,14362820694),(72,133049497895015),(74,968376736571383955),(78,1094498968627798199),(79,9335079441323515322562),(81,8117409665079062012051),(84,1139540460647653546),(85,995394484165582994),(90,120960776151197),(91,1026926829389455513),(98,9298194941127722131495),(101,2147663886),(102,1026919683100868776),(103,58033051563499017048899616),(111,1139532215182950464),(114,481935743771099215),(115,72542633375163836296192038),(116,64684394240823195217551374),(117,139103053611036),(118,100065759412247),(119,1026942224498704541),(120,8966158070098450620623),(125,4612235521361185693788),(126,1026937277300465858),(128,1745010702),(129,9335043360292445372490),(131,1925166),(133,70377133752427),(134,65288635807717673672032392),(136,869295894763405457),(138,8966153565948462940307),(139,2147696662),(140,2147696654),(141,927820691229900822),(142,8855405529915917942896),(150,355814610286411801),(151,30238717460505),(152,4722659247634904195089),(154,1080943084063825999),(165,131951060066320),(166,869290946961055897),(167,1135012669683630113),(168,1089973926376087722),(169,873792345753075846),(170,125906967560225),(171,124804368777350),(172,16912490586),(173,873791246241448070),(174,113262180548635),(181,138550948405306),(183,138548129832976),(185,1035927979517992976),(186,105563585986593),(189,864793395250806841),(190,131951865372700),(192,133603213631627),(193,8966135554849025515698),(194,131953878638650),(195,297137347494756763937762803746),(196,16241393782),(198,626471714997487953734813327505),(200,12550750355),(201,869289846576783376),(204,8966144546653305307290),(206,15369453691),(207,9335079443522672844994),(210,1094498968694907027),(215,76472970774310639885631648),(216,1053937981860438154),(217,7383104141735320859482716518301739),(218,531473140380483606),(220,139104530112669),(221,8966158069548157690003),(222,105565599481920),(223,4169446089253559164975),(224,119311441690744),(226,1139513522142937256),(231,73148535509386045114884290),(237,72541157518562490625482802),(238,35735805804558),(242,549489187821797402),(243,1035930181091385402),(247,1080977167783157775),(255,43985767317518),(257,1053928084376207393),(258,355820107844632593),(260,1026941674339901585),(261,118209782186017),(262,139104060121269),(263,15705235579),(264,105563586232353),(265,1094475326912929942),(272,43985767284750),(273,1089973376620331187),(274,1089971177462849682),(275,1080969473349779489),(278,70376932171831),(283,16242098295),(284,88515988021270),(285,4390617853758443618327),(287,76472970796820939830354080),(288,102816082509967),(291,8412647649398928646289),(292,131953878499355),(293,72544183072838549678710838),(294,517964540790104123),(295,106114952986776),(296,1139544862049525898),(298,549489187821797435),(301,105565331324985),(303,409871000759820320),(305,360331405865377809),(307,1089999761275035763),(309,105563586428961),(310,133054799429734),(311,684626312023171088),(312,1085492867542261913),(313,76472712519893057524834464),(314,7600923335263932358715),(318,37178638273130614130860064),(320,4464643538427195088921),(321,3712052378170168827653900531400730),(322,972895731106586825),(324,9335147001364837163202),(328,8412683678194806792337),(331,8486322008206566809616),(332,8966171580347039801491),(333,70376865292379),(334,132500815208463),(335,1080943084063547407),(339,70729761325719340385222670),(340,15944663638038),(341,35738154827808),(344,599221316474133020535635976306),(349,80273610948675),(358,16913399937),(361,83570937307169),(364,118210990121095),(366,139104597401805),(371,864791193677381665),(372,72542670417323005469589665),(373,67078330392679),(374,73449143448125039587704966),(376,7158178969948368552070),(377,1035945575865450695),(378,8855274908481676304449),(379,1035945575462789254),(380,927838839681441834),(381,6862837345655286136854),(383,16241320039),(384,118760746262673),(385,837753099548024890),(387,102816283852946),(391,16174735483),(392,1135040157205880856),(393,1026942225639678146),(395,72540308792650732241338385),(396,13893034107),(397,1139539363417907338),(398,133049497894999),(399,8486475169637500305608),(401,68916594078880100757209104),(402,1094477526070386822),(404,25840670949393),(405,128655075237994),(407,950326597691981850),(408,50033617772569),(409,102265050628110),(410,32439284244505),(411,463918595677175855),(413,138548666654744),(414,601696894358133357827086024842),(415,70376932450359),(419,8590934134),(429,508963386433069073),(431,12470512451469814947858),(433,8486204900873567969339),(436,117661972979858),(437,133055135768722),(439,133603213631635),(442,64877025058838),(443,35737282199569),(445,68727664984177),(449,138554706501746),(450,70376932450407),(451,8855401027965893673072),(452,837748698682490902),(453,1974318),(459,131956831346800),(462,105561035989083),(465,12281921654),(467,118211795427475),(470,8412692696941886718105),(471,43435675926575),(476,16980222125),(478,30238516133913),(479,914297800740266010),(480,73146727214981686730424345),(486,43435071586321),(491,79172890910735),(492,8966144543353965183130),(493,517963990832963606),(494,481935743771074586),(495,7969961829223347151000),(496,47832514355238),(497,47830903496718),(498,8855473083357954695207),(500,16376553667),(508,113258355728462),(510,194621209362531),(511,194621209395299),(513,1139544862251368625),(515,4169428079254035374094),(516,133049497895026),(517,6715398548333900595222),(518,43432856961041),(525,16241393751),(527,4464621029225151258671),(528,4353895526037841174575),(529,38992100843584694522404889),(531,8929309605300572397682),(535,963870386016223246),(536,544983387358937113),(537,76171219020328988810092713),(538,1080962878159519873),(539,72846488431842885293703328),(540,131957033337000),(542,68916889222287180860489881),(543,30238717452302),(544,70376932302903),(545,16913350779),(546,8486470650642897944723),(547,7896134305131719491634),(555,968376736504135827),(556,3800421136337515962385),(557,70376932450419),(558,139103925969053),(564,70376663965755),(565,1080994218401956012),(567,6715299437806151417880),(580,3948013103325701857297),(583,316949224453934733192304394272),(584,6715317454403549790222),(585,12885901430),(587,72542670439841002801004688),(588,50031738748950),(591,7896026202246511738904),(594,15368904759),(595,131956831428710),(598,65289927034748691030958154),(601,8966158069546815512711),(602,129205167038618),(603,1026927378205712529),(607,134706416484532),(608,9335137971623983227054),(614,544997684231667760),(620,1040393640692121632),(622,1094503914618151085),(623,128658296463466),(624,8855220860888100896794),(628,972895730905047175),(629,1089977223501201424),(630,1135006073687965825),(636,105565331079232),(639,1035941176207663182),(645,9335151511563212071084),(648,13490135185),(650,67078330433601),(651,25840670916625),(652,1026926829993549984),(655,869296445123305633),(657,43435071553553),(659,8412557569709464420508),(660,563012083009683516),(662,9335142475223610605741),(663,4464575984431777832985),(665,213862662881379),(666,3285347),(671,70377133752411),(672,85217990074400),(674,1035908187906162790),(675,3285357),(676,15705071739),(678,112710680551572),(680,1080944184179867760),(681,1099011914909532372),(682,702641815480746012),(683,70376932302935),(696,810742502202146832),(704,684627416971264024),(736,47832447057934),(738,819735405792378934),(740,837749804301860987),(741,864771402066083904),(742,15705358563),(743,1859759),(744,927821796849270862),(746,9334921798841869369497),(747,1892398),(748,80273610948698),(750,139102180843673),(751,47832447057946),(752,126457662595150),(754,14497112150),(764,8188248129),(765,50031470288921),(766,3948017612972643278877),(769,138550679920694),(772,8486466157489234174016),(773,128655075270710),(792,126456320450662),(819,1089933785677668377),(842,1053945129088696492),(865,10402136086),(879,1080969473349263407),(880,60453412252694212653424774),(881,8522972284932885807136),(882,26391433527313),(883,4722659247634904252433),(884,409860005374984217),(886,8929093428119875035250),(887,105563586494497),(888,8892357585203753402528),(889,508963937799643153),(890,70376663769147),(891,9335137994166052077728),(892,67078330433649),(893,409875398537773085),(894,138553901146214),(895,463901001410535466),(898,15704998011),(899,126458199482487),(900,15436791927),(901,50031738748942),(904,14362787959),(905,15436529783),(906,481917598943272974),(907,8965991420966902775942),(909,1089989871509561545),(913,7121285487298574753916),(914,114362699481241),(915,132505648357536),(916,963850593868234838),(918,132505648308384),(919,16912957563),(921,783676368243613728),(922,9335079435824547496089),(923,1139536064882999490),(924,1139531664957218976),(925,3837386685927263756335),(926,2072805),(927,833230805940879382),(928,43433863626774),(929,16980418780),(931,113261912449102),(932,106114617548960),(934,1135024766056366199),(936,117660227395642),(937,119309226680439),(940,14430003350),(941,133053792837696),(942,70376663965787),(944,16174833770),(946,1135022013384884302),(947,1139543211708653646),(948,65289927079803932852248712),(949,968389380350853254),(950,132504104575136),(953,117659959033978),(954,10133700634),(955,1089973926577488042),(956,15436914807),(957,133055337078985),(961,131955220815950),(963,1053955572167016561),(964,128655746359360),(967,562985691307573277),(968,1139536063070675089),(969,101717040799896),(973,107215268880409),(976,97309933518862),(979,102816753819802),(981,869294795721539736),(983,1053944579064004651),(984,4353895502947090292758),(985,463901001343385614),(988,13893058683),(990,463901001410535438),(991,531455546046693401),(993,102264246067216),(996,132505916866767),(997,100616656593031),(999,139103053611202),(1001,1026919682631098536),(1004,118211393167510),(1005,563012083009585200),(1007,131957099864170),(1009,972895731106144403),(1011,1026940026482163906),(1012,126456723071040),(1014,16107184218),(1015,833230805940977686),(1019,563012083009781840),(1020,8486326530506415587462),(1021,972895731106570400),(1024,1085492868750647490),(1025,1094477526070509718),(1026,14497194144),(1029,508932598966394894),(1031,1094477526070542490),(1033,47833118097433),(1034,4722875449006467964945),(1036,14765596832),(1037,963884682889658520),(1039,133605831188693),(1040,553978492321464352),(1041,118211594494102),(1042,819734300642893839),(1043,819750799357165583),(1044,131953878589552),(1046,47830903504921),(1047,1094498968359362743),(1048,120960037953681),(1057,1026940025743884441),(1058,481935743771074589),(1059,134702725243050),(1060,9335142504363957059756),(1062,85772108693537),(1064,900821639964467334),(1065,1099011914909311159),(1066,968374537145409671),(1068,105565599522880),(1071,132504104542368),(1073,8966176068551893532811),(1074,12483256440),(1077,1080949682677350433),(1078,12953518233),(1079,544997684231815238),(1080,8966090515553747280019),(1081,9335079435824547766425),(1093,15906570445),(1095,118761551716560),(1099,133603213631642),(1100,62127709175825),(1104,1040450275608510671),(1109,409860003361636369),(1112,562985691509030944),(1113,16174760059),(1114,139104395952333),(1118,100065759207481),(1119,544983388030165042),(1121,79172890533913),(1125,139104530170037),(1128,563008783400951837),(1130,139104530301109),(1132,13758603409),(1134,133605830647955),(1140,3210089270789955305489),(1146,819754099772031030),(1147,1089989871509602502),(1149,132504104468625),(1150,16980476117),(1153,133603213615274),(1154,1139544311555875029),(1159,1103448436743397464),(1163,72846193337990247385137305),(1165,106114214731921),(1166,106115020095641),(1167,106114483224721),(1168,133603213394067),(1169,127005807689782),(1171,16980533461),(1172,869296444452053046),(1174,7933036814230610911367),(1175,91812442529806),(1180,8486470663288824971398),(1186,5756032717176168636448),(1188,132504104665261),(1190,4612235519711515328554),(1193,508942495175229454),(1195,8412710708042062643357),(1196,68916926151805774565998749),(1199,113259361722383),(1203,117108727062668),(1205,117659958960218),(1210,83572548124705),(1214,864790096045736000),(1217,121510397894802),(1219,102816753819818),(1222,4464621031976145002543),(1224,9298248963432396005392),(1226,1974499),(1227,1135025867581554844),(1228,1139544862251368620),(1229,76473561182699992212930731),(1231,138553297805468),(1232,138551955292316),(1235,1026937277300359313),(1237,8412706201692783509657),(1239,576527280475168847),(1240,8892357585203820658882),(1241,139104597450987),(1242,927820691297132586),(1245,963870386016690230),(1246,5608467799828595417175),(1251,132504641339545),(1252,4722875449006535221265),(1253,4612194984014522097681),(1256,68916889262825625693470880),(1257,8412683685894341279904),(1260,564564738694185799157019934888),(1261,47832514355250),(1262,927841582420713487),(1268,508942495779250208),(1269,1080994218401956011),(1270,134703127896240),(1271,869294795453210776),(1282,819740354534367366),(1289,139104463233197),(1290,8412710712440646025373),(1291,4612194984014454849553),(1295,10470252679),(1297,8412557571359201657000),(1298,1026919682631073959),(1300,85770296557661),(1301,8412692693643553161369),(1302,4612194984015327404061),(1304,133603213631658),(1308,76473598085224479904440492),(1310,1139544862250885292),(1312,4722875446807444709393),(1315,106115221553305),(1316,106114684625049),(1320,409871000759697425),(1324,8486430115490425069607),(1327,69517477865425720410857519),(1328,26391433494545),(1332,117657945169943),(1334,117659959230487),(1337,1425454),(1338,409853406761689105),(1340,1035927977906790439),(1342,12953395353),(1343,1139544311555645621),(1344,7932973744041330139274),(1345,43433930907686),(1347,43433863675926),(1349,1035911484024561697),(1355,1103501220080320664),(1356,124806113878154),(1357,463918595744325646),(1358,391856601981902880),(1359,16242262139),(1362,102816619405459),(1366,138551351009344),(1367,118761148645521),(1368,8412688181794434162833),(1370,4464621008333423632416),(1373,12953493657),(1375,508942495779258400),(1376,8412706208291061620930),(1380,1053945128820244627),(1381,8855256872091256094734),(1382,128656685883470),(1388,409870999954391069),(1391,7084252335878411911182),(1394,131951865233435),(1405,100066028085276),(1406,117659958722583),(1410,481920898216353809),(1412,7600599040355358597152),(1416,8154420235271450837128),(1417,131957099815024),(1418,133603213615258),(1420,138554572234864),(1426,116011027546259),(1433,508965587872505873),(1437,12214788186),(1439,1139544862251368629),(1440,15704481912),(1444,1134992876326101017),(1448,138550679928951),(1451,1080963428250927248),(1452,927843781712404495),(1454,837755296490455054),(1457,138548129783824),(1461,50029725360142),(1463,16241868923),(1464,102264782938136),(1465,131949382205495),(1466,131953610121328),(1467,1035927980054863896),(1469,102266796204086),(1476,14362271834),(1479,131955757604976),(1483,1080992565912625264),(1489,126456320417850),(1491,8412652158497255063705),(1494,16242229367),(1499,9298212957725321977899),(1501,131949382230128),(1503,1080990362393010288),(1505,1040450275608486038),(1506,113262180917326),(1514,12953518113),(1515,8855504605810728960144),(1521,102815948316811),(1527,927820696128970767),(1528,481939042305957930),(1531,117657408823312)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576238 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd2e2e581250aa9 0x138c2de84c30df1 0xfcc51583f086db 0xe36592830686fb) (w 0xc7a1c8c4750019 0x11cc3894285850a 0x8d4389431f846a 0xa4609e8290872b)) (q (w 0x4432b80870505 0x45c05686cf09e6 0x1a3414883d68777 0x19e414985bd0906) (w 0xf2600886570d7a 0x4621eac0f30d5d 0xeee1ea83bb0792 0x6344b380530a15))) (q (q (w 0xf4c1f988d9134e 0xf26024840880a7 0x145a136c7bd04d9 0x9b431143d5815e) (w 0x9b60f1805f0022 0x188c0a2812d0b35 0xf5e345811f0022 0xfae2bc860704da)) (q (w 0xfac369847507ad 0x1efc2cd43d78c0e 0x1db415c82590dda 0x7c13686d3084e) (w 0xf02136c0110c46 0xc3437043c18022 0x1be206cc0d901ba 0x12d436c86d3153e)))) (q (q (q (w 0x166c06c86ed0eda 0x9b434580770782 0x181c00f857907ae 0x25c04d8005040e) (w 0x1bb204dc093042a 0xaa06cc141123e 0xae0a080d90222 0x7c3f781110561)) (q (w 0x44311859b015e 0x188c333859a803f 0x7c09d85bb0022 0x854049809b0056) (w 0x13aa00fc207012e 0xad408f80cb00be 0x8ac3118607015e 0xae008801f044a))) (q (q (w 0x8940158abb0b35 0x1b6200fc011003e 0x1b4c1e4802b8a42 0xe0c50980688127) (w 0x7e00f80930792 0x1a2c356807704bd 0x7c303863d08ea 0x7c01586d2803f)) (q (w 0x21c204401f8792 0xdf200fc049003e 0x11f400f402b828a 0x24e240801e80ef) (w 0x11dc36c82eb0da5 0x2a7c00f80930d8a 0x24e0a28ba6803f 0xd1a00fc077003d))))) (q (q (q (q (w 0x28a4152808709ae 0x21c51684fb0fee 0xa8c22a84e5054a 0x4424085f080ef) (w 0x159c0938516812f 0x36623d858c8137 0x163423a82eb0b31 0x11fc10785950b3a)) (q (w 0xb7206cc0d90b1a 0xd1c26d833b0962 0x164c2c587e70742 0x16742158521098a) (w 0x11c42cc41118b2a 0x42a088c4790222 0x442c285210992 0x114c40a855a842b))) (q (q (w 0x167c39b85091062 0x165c2c58593042a 0x16742cc85210b06 0x98e1a28262842b) (w 0x23642bf86ef15b1 0x98e18a82630ab6 0x1642133c267003d 0x16642c1859704c6)) (q (w 0x4442408473042a 0x164c2c587e701b2 0xa442ad40d98752 0xd1c088820e842b) (w 0x16742cc8521098a 0x22d2131c0d90b2a 0x98c3f383a90e6e 0x1652131c5930b16)))) (q (q (q (w 0x146c2cb84e5070a 0x364136c59d0b3e 0x9b206cc2630222 0xd84142411188e2) (w 0x98e3e483ef1362 0x11cc088426d8722 0x164c239826c8223 0x160a136c0d90b16)) (q (w 0x1bdc05684770472 0x9b439b871b0b1a 0x162c2c980d91362 0x165c18a84ad0222) (w 0xf0c38d858d08e2 0x26c402485910e6e 0x4442c5859301b2 0xc5408142a584da))) (q (q (w 0x124238859707f6 0x1654136801f0b22 0xa941e587c90b1a 0x40e23980d90222) (w 0x32088c7bd0b29 0xf4c1f842a588fe 0xb7608f86ef0563 0xbae00f808708d1)) (q (w 0x1672186c29309b1 0x161c00f82eb0986 0x1bbc095821485d7 0x8562c4858b0b26) (w 0x2afc4d381e90ab5 0x123c1a3438386c2 0x2b041a1858d04fa 0x249c2ce82a507de)))))) (q (q (q (q (q (w 0xbac10a858b0b26 0x78406c80870b0e 0x16642c484810b06 0x22c42cf42a58206) (w 0x12042c181e1054a 0x166410a85870b12 0x13142ce42158206 0x8542ca8087068e)) (q (w 0x11fc5bb421596e2 0x341968025068e 0xa9610a80870676 0x166429484790b2d) (w 0x1652175c3c30206 0x167c04382eb0122 0xdea048c2a50622 0xa94033859505fe))) (q (q (w 0x244151857f0676 0x16642c585930b3e 0x1d72048c5890206 0x7c0e7859505fe) (w 0x162c39b83cf010e 0x73e04885910b26 0xc496847b0635 0x6bc01280c90292)) (q (w 0xcb41a488710fb2 0xf4c39b81cf001a 0x162c2c98091079e 0xf7a048c21501b2) (w 0x3f4012803906c2 0x8542c58593065a 0x52606c809107de 0x2b401c85230645)))) (q (q (q (w 0x162c2c9839907be 0x5242c683ef0b12 0x96c1c180d90122 0xb742c4858b0b26) (w 0x244081859907de 0x112c4f5403981b2 0xe451885091116 0x24406c82150206)) (q (w 0x2a7c22d859c8073 0x52601c801f010e 0x11e45d6875d0b21 0xe400f80870292) (w 0xd8423c82848073 0x162c2c9834d134e 0x52604880d907de 0x165452084190441))) (q (q (w 0x18423e84790b06 0x3f40788b76835f 0x162c2c9858d004a 0x6bc2ad40f181b2) (w 0x40c2cc80870292 0xcec24980f10686 0x36404883ef0072 0x1dc2bf40f1842a)) (q (w 0x16642c585930522 0xe42cf85890206 0x36404883ef0686 0x156a03bc0f10b2e) (w 0x165c22a80771392 0x21c081859901e2 0xfbc1a1859f0b12 0x1de06c80910072))))) (q (q (q (q (w 0xa442bf82a30dc5 0x11e42cb89cb0ab6 0x124c03b82ff0b2a 0xfbc1f88343023e) (w 0x1624043858b0b26 0xcec2cf81030b32 0xe606c80910072 0x160c0b880611015)) (q (w 0x11ec23e85950b1a 0xe4008858508f2 0x164203bc1030b32 0x167c22e857f16d6) (w 0x17c2cb80390fb6 0x246081859903c6 0xd142c6847f0221 0x161402f81e30122))) (q (q (w 0x1dc08185990022 0x2ccc2c840918072 0x24453984830b1a 0x1dc2cb81030b32) (w 0x1cdc19d834680ef 0x164c0a3830107e2 0x166429080d90b16 0x442c284c90206)) (q (w 0x78c26640918072 0x24403b855a81b3 0x1941a340778b3a 0x3c61ed85908123) (w 0x158a081ca391331 0x111c03787bf11d2 0x81c38b8a6d08de 0x90414580e30082)))) (q (q (q (w 0x120c08f804f03aa 0xbca020c48100ca 0x1424013846b05aa 0xa1c46e818302b6) (w 0x11ba037ca7f038a 0x1852088c04f07c6 0x1a320a4c56300c2 0x522030c57b00c2)) (q (w 0x47c027811113b6 0x9c179803d0022 0x1bc14682070e2e 0x4415b825900ea) (w 0x6540c584f70e46 0x6a41598a7f038a 0x7140c5804103ae 0xacc12c84f70e46))) (q (q (w 0x11dc241847d056e 0x4424085cf14fe 0xadc15980110a3e 0x57c2a083d8807b) (w 0x1060088613023e 0xfa4335890f0ce5 0x1c8c4de848108ee 0x3c00986790082)) (q (w 0xacc15b803d0012 0x1cf427b8011009e 0x240c25d899a807b 0x7cc0f681eb038a) (w 0x7cc51e403d807a 0x1040e888468083 0x40a020c1ed038a 0x443bb81ab08ee))))))) (q (q (q (q (q (q (w 0x10601e80410566 0xf402081a302a1 0x1f40a8403d8022 0x27ba020c1650022) (w 0x45a037c011036e 0xa3c071801114da 0x594127406f80de 0x1d408f806e80eb)) (q (w 0x210c184810c80df 0x3c06880930e6e 0xf4c0c880f9143e 0x5140cc87390a32) (w 0x1040b2873d0022 0x125a020c06f0772 0xa5c218406f8022 0x32c02f855b0af6))) (q (q (w 0x29cc536840b0022 0xf4027806f023e 0xf8c2c2406f8022 0x47c027882700fb) (w 0x90a068c011007a 0x5c4065805f04de 0x1efc10380688207 0x40c363859504c2)) (q (w 0x1bc388804101a2 0x29b401e8a73023e 0x13043d540698022 0x440378069056a) (w 0x112c4cc4069807a 0x1eac119820d130e 0x1a40a388fb056a 0x1a32034c0410022)))) (q (q (q (w 0x1032037ca590862 0x47c06540d194da 0x1a423f895f14da 0xf40a3801114e6) (w 0x1e9c0238250807b 0x1eac119820d130e 0xf601e82b50022 0x71434a82870151)) (q (w 0x11e0fd8471092a 0x10401e85d510d9 0x16dc07983bc807b 0x21c008861f027e) (w 0x1bdc0cf86f08083 0x1a4211804e80d3 0x19bc02086f70742 0x21c008861f0d6e))) (q (q (w 0x4fc19a85b68083 0x2a604380110c3e 0x2cc23987b10d81 0x9840548069009e) (w 0x21c008861f0a1e 0x245a054c6b70cde 0x5144e386f70e6e 0x146c5db80a90b2e)) (q (w 0x70c04386390f5e 0x2a636586b70cde 0x16dc0a283bd0b2d 0xa3c22e806901c6) (w 0x19bc008861f007a 0x40e04386cb0d6e 0x40c368851b0d9d 0x1f7a054c19b0152))))) (q (q (q (q (w 0x169a054c0a9090e 0x40e1e98b5d0242 0xd0c1ab84890ac9 0x18cc23a862f07e6) (w 0x15940318102821b 0xf3c421858711f6 0x11d437b862f021a 0x18d43168087030a)) (q (w 0x5a081c0a90342 0x63c0e280750756 0xad415b8777042e 0x44081803d0516) (w 0x19e200bc19b010e 0x13b203ac67d0a36 0xad2081c16902c6 0x7ec276810d930e))) (q (q (w 0x20043788327086e 0x1db403a81030fce 0x21c1d483a5059a 0x21a081c0170336) (w 0x10cc15c410d821a 0x1db408684ed03f6 0x66c1f38087059a 0x2a6c3634111802e)) (q (w 0x1b220a8c68d17de 0x54428d876508b2 0xfcc1a1835702de 0xb34243847308ea) (w 0x4440438011009e 0x1a3a081c0170206 0x7c1ae80e507f2 0x20041e18159103e)))) (q (q (q (w 0x1d42e683f507e2 0x1d6393816308e6 0x21c3b6810d09d9 0x5c054819b00ea) (w 0x11cc00c40758206 0x13c1f8872d0033 0x21c008872700ea 0x147431040758206)) (q (w 0x39604380110c4e 0x5ac00b80750599 0x5e05481a1002e 0x29b403ac0af00ed) (w 0x188429086248207 0x145a086c0870022 0x51c0a5810d0206 0x47c0438011028a))) (q (q (w 0x51c17d4111802e 0x47c05481a1010e 0x146c2ce4151802e 0x56604381450b3e) (w 0xa3a0adc14500ed 0x5c0a8811f0d86 0x11c15941518336 0x341f740479292)) (q (w 0x200424d84650fce 0x9dc0cb8777120a 0x265402382af130e 0x189c01e828f08ea) (w 0x186c0a286250a36 0x183404380110c26 0x56a023c0870022 0x54405c804f015e)))))) (q (q (q (q (q (w 0x68400b8111008e 0x440e1819b0152 0xa740e44017810e 0x5c04381fd03b2) (w 0x189c28d8624808f 0x5bc28b80af0153 0x21c008811f02b2 0x51c372814a8223)) (q (w 0x1b940c94151810e 0xad4115818f086a 0x76400b808702a2 0x2b241124047808e) (w 0x21c00882230a5a 0x78c0ed41518456 0x143c086814b0dca 0x51c0a28259002e))) (q (q (w 0x9b424f415b810e 0x5be28787be82d7 0x51c2b18b6b0c31 0x21c008813f0b4a) (w 0x257c0b5816f0307 0x51c0a8815b08ea 0xadc1598259028a 0x81c0e180870022)) (q (w 0x1efc0544151808e 0x21c008850f02b2 0xadc15982590153 0x5440238207010e) (w 0xadc0a38110808f 0x5c0e64111810e 0x4440ec86e482a3 0x442398297002e)))) (q (q (q (w 0x71c043811103fa 0x44600b811103b2 0x7a0acca9b009d 0x11d432e415b895e) (w 0x5be4af843e82d7 0x1cdc37b8301023e 0x24c2c680110c2a 0x1d9c0b583cf010e)) (q (w 0x265428084a8831f 0x1b942b541918936 0x7c0c881d903fa 0xc2c02780b307b6) (w 0x16340c783a1033e 0x24c23a86150d02 0x5c04380110e6e 0x1d9c1e7816b008e))) (q (q (w 0x11d4341418f8222 0x5bc2c6418f831e 0xfcc08f8145028e 0x5be04380110c2a) (w 0x47c0a283d50b19 0x64604380110c2a 0x1bdc4218a970a0d 0x1d0c0b5819100d2)) (q (w 0xd5c2b58353069e 0x4440c7847502de 0x21c4f6850680d3 0x5be00b87a082d7) (w 0xadc159814504ed 0x23540c7c0870022 0x7dc37285708323 0x23540c881d903fa))))) (q (q (q (q (w 0x5c24a8191810e 0x8e415b41938222 0xb24400809314da 0x232c1e5800d0956) (w 0x21c02380110976 0x44439e8069065a 0x6442328193031e 0x4420c8c111002e)) (q (w 0x17f4316416b82d6 0x19942d581b10516 0x11c0e1800f0cde 0x1042cb419380d2) (w 0x1a408880f307ba 0x10452f86a88083 0x2d643d9404188a6 0x10434a860d0c6e))) (q (q (w 0x64c40084730126 0x5ac1e183cb07a6 0x5c0e180870022 0x104c034832d008e) (w 0x63c088846508ce 0x26d2020c191003e 0x764034832d002e 0x106043804103fa)) (q (w 0x5ae043814711f5 0x12fc10682f90565 0xcb400b88fd0a0a 0x21c088816b00d2) (w 0xcca00bc0410322 0x1dc0744041823e 0x1ac0c140e9825a 0x5c0fd8069056e)))) (q (q (q (w 0x217c0434111810e 0x57c34a80e882d7 0x51403581c3008e 0x47c043813f028e) (w 0x1a400b811102d6 0xc1c1c687e2802f 0x1a52034c03d051a 0x3a604380110f26)) (q (w 0x514074845d0081 0x11c04382b3056e 0x32a020c16f0386 0x47c0548151047a) (w 0x5bc15982b704b2 0x5c043804101ca 0x63c0fa829e8083 0x104043816502be))) (q (q (w 0xba41594047802e 0x21c21a8233056a 0x21c0fc829e8153 0xadc0a3829e81cb) (w 0x11c4cc80a901ca 0x5c0e18087059a 0x59c21a40178082 0x5a020c16902c6)) (q (w 0x11c4166404788e2 0xacc04340a9802e 0x3cc154817c81cb 0x4343f683d3015e) (w 0x39411989b30a0e 0x11c40c240e5802e 0x47c097810c81d3 0x1e9c15b84c101c6)))))))) (q (q (q (q (q (q (q (w 0x70c07280e90566 0x1662072c087002e 0x167423880e98a42 0x39600b80e50223) (w 0xad2088c111002d 0x2cc043850f0e7e 0xf2c4ec89d3009e 0x5a40b28011079e)) (q (w 0x2d5c0a3810d0222 0x2a407281c3008e 0x1f9c54b40b3810e 0xfc441888190a0e) (w 0x2d5c0a381690166 0x2a407281c3008e 0x148433940a9810e 0x2a602380a90cf2))) (q (q (w 0x19e429087610ce5 0x11e425340b38876 0x5c054810d02e2 0x29840a540a9808e) (w 0x129c0ec81f502e2 0x43421a84790566 0x21c00880a904ee 0x2a600b8471002e)) (q (w 0x21a072c0e90b39 0x2a60548161049e 0x47c0a383d50295 0x394043810d0152) (w 0x562054c01708e2 0x4401783f10756 0x4d40a58063028a 0x1e4404388730f06)))) (q (q (q (w 0x2cc0548041059a 0x13a017c4a7002e 0x2f5c54d850904e6 0xadc0e180110402) (w 0x18c0a284a7005e 0x21cc3c181350296 0x1041668791010e 0x11e400b80b30152)) (q (w 0x292200bc047002e 0x2bc18b402f83f6 0x434072814b02fa 0x47c24184770f06) (w 0xadc0a2813f028e 0x106043801714e6 0x11f40e888470805 0x7ac0f981ed086a))) (q (q (w 0x21c00b8a730082 0x1fb405788aa808f 0x2aec0728047030a 0x7c4086814b086a) (w 0x1040f981ed03d6 0x106043801714e6 0x13a023c07514d1 0x11dc16640758bbe)) (q (w 0x5e00b8a730082 0x5c1a340418ee6 0x1aba054c713010f 0x7a059c6dd09ce) (w 0x131c10840e5822a 0x2abc006820881d3 0x3a401b410d8756 0x4462f2810c81d3))))) (q (q (q (q (w 0x47c07483810756 0x3a6377826b02aa 0x1e440a7853f02e9 0x3a40aa8645022b) (w 0x4be00b826b0dde 0x45209ac0170a7d 0x55409781250b56 0x5c13586ef01d2)) (q (w 0x4461c0811081d3 0x4562cb84e50b3d 0x4be34784e50d0d 0x2420a5c4e50d81) (w 0x5c1164091802e 0x54617a8652829f 0x1aac31085fb0b71 0x4ac094855a82ab))) (q (q (w 0x5ae273868e82b3 0xcfa0b7c06b0cb9 0x85c00f4175802e 0x60e255801e82fb) (w 0x7a0c2c401003d 0x5c156418f8e2e 0x64e24e836a8323 0x7a0cbc4b9003d)) (q (w 0xd9400f419986c2 0x6861b3801e833f 0x12320d1c4a3003d 0x5c24541af802e) (w 0x71610d801e836f 0x7a0e3c21f003d 0x12743ad41c9843a 0x746417801e839f)))) (q (q (q (w 0x7a0eac863003d 0x127447b41d79006 0x7ae482801e83b7 0x1dea0f8c0170535) (w 0x154c00f41f7893a 0x7ee00b89ae83f3 0x26420fec921003d 0x8400f4201893a)) (q (w 0x836429801e8043 0x2122108ca31003d 0x5c37a4215893a 0x86e00b86e6842f) (w 0xe1210ec49d046d 0x12745d6421f802e 0x88e00b82828443 0x7a01fc49d007d))) (q (q (w 0x12cc00f400d801a 0x12e00b804a844b 0x7a0c0c181003d 0x203c00f422b89ba) (w 0x4c600b8130845b 0x212119c49d16dd 0x5c2ab4085802e 0x8e644b801e846f)) (q (w 0xc72085c0170215 0x7a11ec49d002e 0x12740244025804a 0x90619e801e8093) (w 0x7a128c2ed003d 0x127454f426d864a 0x9ce1b7801e84df 0x7a0ddc1bb003d)))))) (q (q (q (q (q (w 0x127420d42779196 0xa6400f4283802e 0x6960d2801e852f 0x7a0dcc1b9003d) (w 0x240c00f4299962a 0xa7600b84408537 0x7a144c289003d 0x12740c4409d813a)) (q (w 0x12740334189802e 0x127400b826680cf 0x98e131801e802f 0x7a086c10d003d) (w 0x44400f40e981d2 0x7e109801e8223 0x84e5bd825d10c9 0xa3a12ec4cb010d))) (q (q (w 0x21a133c1fd05e2 0x514023429f807e 0x6bc0c381b6854b 0x6be3c88562830f) (w 0x158a0dbc049053d 0x4842d2429f824e 0xab62c283d30553 0x184c30d8123035d)) (q (w 0xf4c2d241af855a 0x186c3c841af835e 0xaa42c242ad8c26 0x63428342a9855a) (w 0x184c30d82a911b2 0x15320c6c1af023e 0xfc415a884301ae 0x186c17381270b0a)))) (q (q (q (w 0x158c0d7811f0c26 0x48c2d241af831a 0x6360c68563035e 0x189a0d7c603010d) (w 0x6340d742a9826a 0x8242b142ad8e22 0x186c09081230b0a 0x382157c5a50c26)) (q (w 0x2060fa80811252 0x204523891f1251 0xeac1fa89a706fe 0x20608f86130c36) (w 0xab20fac7110269 0x161409185630102 0x2062d282af0242 0x169404081250c1d))) (q (q (w 0x184c30d84b68103 0x1ec21e42af8102 0xb601680ef00aa 0x26aa02ac9230c39) (w 0x2f54494811300ae 0x20408f86130c36 0xb9a02bc2af05ce 0x1f6c02a407b855e)) (q (w 0x5342f681e3099a 0xc2407089290c4a 0x189c08f862106b2 0x158c03d8081031a) (w 0x184c1898343055e 0x9c402b83210c36 0x255c30d86130102 0x15c04086130c36))))) (q (q (q (q (w 0x3841e8809281c3 0x184c30d805700f6 0x3cc1df40578102 0x139c039860d009a) (w 0x2dc30c814d051e 0xf0c084810511ea 0x189c08f83f114fa 0xb9c02b80a5031a)) (q (w 0x136157861b0102 0x7642038a1700a9 0xeac06b804f0572 0x634313811f009a) (w 0x1884173814900ae 0x204157856304e2 0x13630a861b0c26 0x1cc0f1892f004d))) (q (q (w 0x24a406a814d0bda 0x3bc15a82fd0612 0x52408f83f107ea 0x184c138862105ce) (w 0x171415785630c36 0x20402b80a1009a 0x9c06b82b4804f 0x15c157811f05ce)) (q (w 0x3f408f83f2804f 0x15c053861b0c26 0x3ba026c0270102 0x186c07e804d0e4a) (w 0x15c053811f0c26 0xab2013c0270102 0x20430d86130522 0x9e0138585053e)))) (q (q (q (w 0x6ba026c13d1561 0x2a5c18987110a0e 0x13414884b7060a 0x189a02ac61b0c26) (w 0xfcc30c83d303ea 0x184c09e829100aa 0x182c04340558c36 0x204c1da81b480af)) (q (w 0x139c313803d0c1e 0x29b410b860d010e 0x18644dd804f0b0a 0x4fc4e880b480e7) (w 0xf441a489d280f7 0x1ee09f807b01de 0x120c040c21b0bd9 0x183c12d8563004e))) (q (q (w 0x184c30d807300f6 0x11fc389407380aa 0x11e4153407380e6 0x202049c7130686) (w 0x96c01380818902 0x24c1f9813f0c1e 0x1cc02a85630292 0x186c3098a150e26)) (q (w 0x86a049c7110c32 0x17b4013860f04b6 0xd0c06c8620814b 0x29409f83f30de2) (w 0xb6c1d9847d0bda 0x1542b186130c36 0x8da052c61d0c4a 0x189c02780b789ce))))))) (q (q (q (q (q (q (w 0x184c30d83d3142a 0x5241f140d58c32 0x15401383a9009e 0x13c01383e281af) (w 0x161406b80a50fce 0x1874309861b01aa 0x17b2052c07308f2 0x1854052806308fa)) (q (w 0x15c02a856300e6 0xfc00640578126 0x25641f840638e22 0x24c1d880ee8127) (w 0x186c039813906fa 0x118442140738c26 0x2d422e87ab0a12 0x1772052c3d3027e))) (q (q (w 0x210c154807180e2 0x184c30c83f10ea6 0x18c04340b58c36 0xf4c31384e700e6) (w 0x10ba031c619016a 0x5241f880b5801a 0x154013807300ae 0x2d2031c063036e)) (q (w 0x18c09c81b7004e 0x2d602a80730292 0x98a068c02701a1 0x9c309861b0102) (w 0x96c30a80b501a2 0x158c0db807300ae 0x4e409f860f00aa 0x9c025405780c6)))) (q (q (q (w 0x4fc30781e90272 0x158c02b862100c6 0x1724043404b80aa 0x15e382808680ab) (w 0xdfc06e88511621 0x1ce23d800c80c7 0x2062d8824d0b4d 0xe84040812101e1)) (q (w 0x634023884d0602 0x1bbc01e80370022 0x1cdc090858a8103 0x2061e1808101d6) (w 0x2d62c981210b65 0x4842d589a713a5 0xf3c05a808100ee 0x20608f884d0796))) (q (q (w 0x63405ac4cf0311 0xf4c04040d18022 0x356068826a8103 0x3ac09280d101bd) (w 0x20606a80810a22 0x15c2068c3150d5d 0x7640ef849b06ae 0x10440b3816302d2)) (q (w 0x3560f086b90826 0x1ac38a84790d6d 0x11fc10686830c6a 0x105420786bd0986) (w 0x25f42408a7301aa 0x1de40b4816702c6 0x3540ce808681ab 0x3540f8820c81ab))))) (q (q (q (q (w 0x1a9420a840f0d7a 0x103c0f881f881ab 0x1af435282df082a 0x1afc039874281af) (w 0x1a9402484e7041e 0x132406bc0d7010e 0x35606a861b0d7a 0x186a06cc19b0dfd)) (q (w 0x35c06a8011094a 0x35e18c808681ab 0x160206fc34d0681 0x17403685cb03ba) (w 0x4404c80ad01be 0x1b6061838f09d2 0xddc2ad82650af5 0x30c05681590322))) (q (q (w 0x162206fc0110dbe 0x29cc06f809b8136 0x2b403684750906 0x26a036c0c30022) (w 0x974012409b8022 0x5641bb85730712 0x120c23f8a730136 0x2b40618319065a)) (q (w 0x37e08f83f48137 0x162070c88f03b5 0xb240708025009a 0xce406f80d5065a) (w 0x26c036838f015a 0x26e384808680db 0x1b623f806d0632 0xda416b847f05ed)))) (q (q (q (w 0x1b41c980990046 0x1b622180868047 0x11fc23d80650a0e 0x3ae0b883e081c3) (w 0xdcc4c1802301c1 0x21a04cc09906d2 0x11fc05440e1841e 0x8c04c847b041e)) (q (w 0xfd41b880fc8047 0x35416481450056 0x3c60c9800c8133 0x1240438011007d) (w 0x4161ca8086807f 0xb82084c0d50521 0x35439a411381aa 0x52606a83ac824b))) (q (q (w 0x1f9a07ec0d501f9 0x354421414d81aa 0x1e06a800682c7 0x3320b3c0d50de1) (w 0x35443940cd81aa 0x63606a89a682d3 0x8220c9c0d51445 0x35425b419d81aa)) (q (w 0x77606a87d283b7 0x285204fc0d5013d 0x35407741e381aa 0x7d606a852681df) (w 0x274a0fcc0d504e1 0x354123420981aa 0x86e06a8518841b 0x289211bc0d50f21)))))) (q (q (q (q (q (w 0x35411f424781aa 0x93606a837c847f 0x14a015c0d50055 0x354144405381aa) (w 0x98e06a826284e3 0x442086c0d50219 0x354033411181aa 0xb606a802c80cf)) (q (w 0x1ea026c0d50099 0x354049407b81aa 0x29606a80a48127 0x2f0a06ac4f10cc5) (w 0xeba011c8a10046 0x952144c2bf057a 0x196a12ac2c1057e 0x13d412a42918512))) (q (q (w 0xb0c15e842084ab 0x19b214fc66909a6 0x11fc14f40d581aa 0x19a2144c2890cb6) (w 0xa242f9429f90de 0x21c06a847d0513 0x134c240866881ab 0x184206ac28901aa)) (q (w 0x1842144c0d50746 0x19da153c0d5061e 0x1452144c289098a 0x443218677098a) (w 0x19a406a8611054e 0x14411c42a788e6 0xaa6263808680a3 0x184416082bf00a1)))) (q (q (q (w 0x198c33d84e701aa 0x1844063826c80a3 0x12042f9426d81aa 0x9b4154865e855b) (w 0x1c241ba42af8cee 0x16c15742b38cbe 0x9b404e82b3030a 0x61606a8611015a)) (q (w 0xaea136c42503ad 0x5fc13681a50302 0x354308818503ae 0x19dc16182bd053e) (w 0x2a620bfc2a70ce2 0x27410881810036 0x354308805102fe 0x14412a862a80a3))) (q (q (w 0x19a414480490cc6 0xab4148847f00a3 0x7e41ac405180a2 0x8dc092807107e6) (w 0x1522038c3d31032 0x85c32540d588f2 0x16c227809c82ff 0x5dc12041858092)) (q (w 0x7140c280c704ae 0x4402482510042 0x1f2c13481dc818f 0x9440d38021018e) (w 0x2a1a010c04900b6 0x4a409640c78252 0x11340f58112830b 0x111401041a588c2))))) (q (q (q (q (w 0xe640d081528043 0xb540a48a8105b2 0x47c13b821a8293 0x3406380cb0ca6) (w 0x2c64024868903de 0x1664057847b0b32 0x29cc31086730292 0x840d680490356)) (q (w 0x860d581ad08f2 0x2c640d2800d0a11 0x11ec33980210092 0x162409385668043) (w 0x1e6c2c540c782b2 0x566418814c8293 0x2d2409381090af9 0x11e422141a58cfa))) (q (q (w 0x86e389849283bb 0x1440658001022d 0x146268841c8003 0x752120c1930515) (w 0x47405688290d86 0x166400886530252 0x2e5a061c0490186 0x7561378083038a)) (q (w 0x5dc010822b0481 0x71400e81d70ff2 0x20a40ea80c308f2 0x8414540c38092) (w 0x75623d8b1282ef 0x141c05681a31271 0x7bc14780e30202 0x2c6423c847d14e6)))) (q (q (q (w 0x7540bb800d0042 0x1662080c0491626 0x3e408f8137025a 0x11f4147823f14e6) (w 0x30c02140f98c42 0x194c36a8177040e 0x1a2458c80c301f2 0xc0e3817d001a)) (q (w 0x7540bb810108fa 0x11e458980490042 0x2dd404340039626 0x372010c2250006) (w 0xeac09c8769032a 0x7bc2e040438142 0x3760f78aca8187 0x21a07cc3b101dd))) (q (q (w 0x11ec14b4101977e 0x5de58c8086826f 0x18ea0bec0f503f9 0x1aac0be8195842e) (w 0x6841d5839882fb 0x5f20d0c69b017a 0xb4044417d96e6 0xb61a6820d0116)) (q (w 0x60a044c0f90499 0xfcc07e819f06f2 0x5f431081c90026 0x78c416869a8117) (w 0x194c09480130116 0xcb401282490022 0x4c049817d0c42 0x4245c782168117))))))))) (q (q (q (q (q (q (q (q (w 0x3e41e6857681f3 0x1a24139863b0492 0x194c35580130116 0x16640be86210022) (w 0x22604480928117 0x21a07cc01300e1 0x6840bec381171e 0x22e04580f91632)) (q (w 0x1a2405881370d35 0x16643558a51022e 0x47c124863b0aee 0x3e6045813d0272) (w 0x940cd820514e5 0x3e407a822d003a 0x4f42bb813f0ca6 0x3d413340f98116))) (q (q (w 0xddc5398013000a 0x4f42bb813f0ca6 0x4e407c8621008e 0x1ba431d41378116) (w 0x166407c8621026e 0x1aac045811f0272 0x12412482228117 0x194c31d82950116)) (q (w 0x4e404440f98022 0x4de52886888113 0x3e6124877501f1 0x43a09fc2830115) (w 0x28607a80a10272 0x15da051c0a304f1 0x1664051813d0262 0x5e403382590142)))) (q (q (q (w 0x47422b87f9012a 0x74539813f0d36 0x4c00280f90432 0x44329808b0016) (w 0x92424084e08017 0x2a9404580490202 0x4c0a8869b0212 0x1b5200ecaa50022)) (q (w 0x4e4092868903f6 0x4c00586d7003a 0x76a005c08b0d56 0x4a42cc82270026) (w 0x2e00886530016 0x22c00580b50c41 0x8241e783f28017 0x1245dd8086803b))) (q (q (w 0x29cc24181368117 0x1aac139863b0652 0x256045800b15ca 0x254050c6fb0c41) (w 0x2c2dc86ab012b 0x6742bb83f1023e 0x28e04580130342 0x21a050c1230141)) (q (w 0x15dc05082731052 0xeac34d8b8f033a 0x16e435580130146 0x5da050c08b0016) (w 0x2542bb40a3879e 0x16e43558013046e 0x2c04580e90342 0x6841c08b8f02ee))))) (q (q (q (q (w 0xf40ca40958116 0x5da07cc6ab132e 0x188426a80f90796 0xe0404a81450022) (w 0x284005808b0342 0x3e4051816281f3 0x254008862109aa 0x28404580130342)) (q (w 0x2862fd8620812b 0xff418a81b317e1 0x28e2a185350a8e 0xf1c051817d06bd) (w 0x234442281e5078a 0x2c57285b9011a 0x1b2c18a8b13082e 0x1a24355808b08f2))) (q (q (w 0x1a6c05680e4811b 0x16e43558331022e 0x21ac2cc808b15ca 0x23604a808d0016) (w 0x1aac050839701ae 0x2c2dc80950b32 0x9cc0dd83868143 0x166404680a102aa)) (q (w 0x2e045800b012a 0x21c001c0031051 0x6045ba408b872e 0x22c0108551010e) (w 0x260a001c00b0006 0x131c140400b81e2 0x22e26a82448043 0x21a046c221010d)))) (q (q (q (w 0x12412e409584de 0x28e263839c8143 0x35e3ac80ad0489 0xb3c21484730871) (w 0x5b40e640e5858a 0x57c23f816f01ca 0x54c2408a730336 0x11e40d840e582ae)) (q (w 0x322072c48101ca 0x1d64078c0330756 0x1764273829c81f3 0x11f42a480868203) (w 0x151412885c509a6 0x1ca2087c15301ca 0x142421580730e76 0x11c422585d10aa2))) (q (q (w 0x29cc14e854908f6 0x40433e8679021e 0x15140a982510b8a 0x3942a280a101ca) (w 0x286262867880e7 0x54c03980550a8a 0x11f42a4405581ca 0x156009805480e7)) (q (w 0x21a03cc07910aa 0x2d401340e58986 0x16fc1b6800c8203 0x1792087c01d07e6) (w 0x47616883810382 0x6340a681990509 0x21ac087836d06a2 0x48424084770906)))))) (q (q (q (q (q (w 0x42408f8077034a 0x5343e783f0821f 0x43c00e835106aa 0x3243b5410f823e) (w 0x43c00482c90026 0x49c2b440c98022 0x19c2668572821f 0x82401d8343001a)) (q (w 0x15dc118857b0a9a 0x7640f681f30ae2 0x1d2409382b7056a 0x1dc087807b023e) (w 0x3e201dc0c9109a 0x4408480090026 0x11e43d885b480cf 0x9c09080af15f6))) (q (q (w 0x29cc03380770022 0x2bec070403b8076 0xec03b81210022 0x5641f8403b80ce) (w 0x16f4130803a8193 0x19c0908011004e 0x2d4006403b80ee 0x1ec008802700cf)) (q (w 0xec4268077021e 0x694273897481f3 0xfcc4618175013e 0xec08780f907e2) (w 0x44013811f00ee 0xfc403d80668077 0xce1d580330756 0x19e2df836d0b71)))) (q (q (q (w 0x80407d847b0405 0x48c2bb857b0afa 0x20144cf835900ce 0xfc404083c307ea) (w 0x9c01d80330756 0x62019c11f0022 0xfc40198475138e 0x6608f803b0756)) (q (w 0xfc400680990ff5 0x12400c40338756 0x6608f803b0066 0x19e1d580b50221) (w 0x9c08f803b0032 0x2e8c04340198022 0x1ee1d580de8077 0x2063778109018d))) (q (q (w 0x1ee004801900f6 0x9ac1d580ef07e1 0x2400c811f018e 0x1bba04fc07b0612) (w 0x6404f80290212 0x6404040298012 0x2c022409f8012 0x29c07e83f101de)) (q (w 0x36c03d8009000a 0x47c04f83ab0182 0x2ac1f8400b8052 0xeac01880db0016) (w 0x1408f809f0182 0x208c08940058052 0x7dc077400b8eb2 0xa604983f1001a))))) (q (q (q (q (w 0xd2018c00f0211 0x47c05e87690086 0x172a01ac3ab000a 0x195a00ac0150256) (w 0x524040404385a6 0xe9c0c683f4808b 0xeac1c085e5023e 0x1ec026834a80f7)) (q (w 0x1400c83810bca 0xd41fa404d8756 0xeac026826b002a 0x1140028019023e) (w 0x34c04040058032 0x5600c8005001e 0x402018c0310009 0x6401880e90416))) (q (q (w 0xeac01483f48063 0x5401c803104d6 0x6408f8005001e 0x1c1401e8442800b) (w 0x660438015841e 0x1e22014ca87020d 0x2dc3274031802a 0x21a01ac64b0cb2)) (q (w 0x2b4111404583ba 0x1ee0b58680809b 0x14a040c1f10c7d 0x184385409388f2) (w 0x42418685bc80c3 0x1b54043821d00c2 0x12407280490cf2 0x1aba030c4730102)))) (q (q (q (w 0x186024806101ca 0x182040c13d0125 0x8740c4406188fe 0x1860308093800a) (w 0x18603081cf0311 0x18ec04fc25f0bad 0x11cc34484730d56 0x21c23c8704814f)) (q (w 0x2d6084807e8157 0x18b42918565022e 0xe7c05a832e816f 0xebc1a282e30aca) (w 0x12045398b5903fe 0x18e418a80b7015a 0x1c14053862d0ea2 0x29ca05ac09f08f2))) (q (q (w 0x204240856b160a 0x197414a82750d1e 0x2d4317868709b2 0x21c23c80a708e6) (w 0x29ca040c4790e0a 0x18cc3548481037e 0x11e405380810d02 0x97c04b408188fe)) (q (w 0x191c27c86290c96 0x20623f808110b2 0x20400287510155 0x19e40ed8042812f) (w 0x1401b84c717ee 0x13d4043812b01d2 0x1860408061012e 0x140308b890155))))))) (q (q (q (q (q (q (w 0x1402040618102 0x860108588812f 0x18442c82a90cad 0x1860408005006e) (w 0x184040c2210311 0x2ae09c82b0814f 0xea029c13d00a5 0x206440d40b580c2)) (q (w 0x8dc084813d031a 0x87c35340b787a6 0x2d407986af017b 0x1bcc31740c180c2) (w 0x5ec0c840db8632 0x4242b281e901b6 0x18c4432842b0c5a 0xcdc53940db80c2))) (q (q (w 0x37e18c847d0c5e 0x6d41d080ab0605 0x23c06f860d0172 0xedc459824901b6) (w 0x1c142898633076a 0x304318807f0e5e 0x9f408340ab80c2 0x37e109882081b7)) (q (w 0x22cc0ae80db0d55 0x13d413f80df0632 0x2ae06087050156 0x11f45398b590231) (w 0x23a060c7050632 0xd541f740db8bbe 0xf340a681130f86 0x14242838461032e)))) (q (q (q (w 0x18bc06d8705001a 0x30430686410c5a 0x2d405380ab0f72 0x29cc58486ae816b) (w 0xeea060c47708ea 0x36e5848a7308fa 0x16f206fc6af08f6 0x742bd8293027a)) (q (w 0x1b3c1388b050556 0x120c53981e101be 0x1b54357867901b6 0x1b74054809b0182) (w 0x30605a80a700c2 0x13142f0825f0d4d 0x36e23b8a73010e 0x37e2ca82370ae5))) (q (q (w 0x36e030847501b5 0x1784072c06b020d 0x16d2077c119010e 0x37c05b8265010a) (w 0x1a9c18a88990ae6 0xe5c2f084df0cd6 0x21c2e681eb098a 0x30406d806101de)) (q (w 0x26c05380ab016a 0x4f41b1408580c2 0x2c1400e85730556 0x78423d84df04e2) (w 0xe5c335848314e6 0x1840438707098a 0x2d406080db014e 0x87c364401d810a))))) (q (q (q (q (w 0x7603080c1003a 0x46438280e51789 0x743dc80ab003a 0x1360268498803b) (w 0x7414a84f70e5e 0x2a431f86af01e6 0x18400e84f70e5e 0xee397803a810b)) (q (w 0x3cc05e40ab89ee 0x2ae27b872f0156 0x131435382950099 0x13dc397803b010e) (w 0x18400e80850156 0x13dc39780610152 0x1fa40bf401d803a 0x76030801d0c52))) (q (q (w 0xee03080050135 0x15942c382370c81 0xec00e404d8c5a 0x13427a86648077) (w 0x1f0c5b884f703b6 0x29c074803b0e5e 0xee00e81290256 0xec03087090379)) (q (w 0x1cca00ec01d000a 0x79c043403b88fa 0x18623c8018809b 0x22642bd81470191) (w 0x2dd459d83150cf2 0xc7c19584c90e8e 0x11e4008800d00c2 0x540088041007e)))) (q (q (q (w 0x27c306403f88f2 0x4401f86190c2a 0x44382809708fe 0x14048403f88f2) (w 0x21601f810480c3 0x132048c7411789 0x18a026c011007e 0x2641cd89a105de)) (q (w 0xac03383ab132e 0xa9404781690112 0x18b405680b9008e 0x32015c0110c1a) (w 0x23c1d583f10466 0x2e402382a50056 0x18ca015c0110c1a 0x10741ff854b0002))) (q (q (w 0x12423e8a7302e2 0x18340f385c70876 0x18dc31f842b0022 0xfc31d804d0056) (w 0x186401d86148003 0x11ec0008011010a 0x3b415280328057 0xee0088b7b15fa)) (q (w 0x441e982770149 0x1cbc3328059008f 0xac27784f50076 0x184000c4710002) (w 0x242015c03f0022 0x5c42188b7102d2 0x11c03f847d14e6 0x18c4024872f10ca)))))) (q (q (q (q (q (w 0x1401b80b9007e 0xac0088001004e 0x3c00985c88003 0x15c01580010012) (w 0x601f80110e26 0xae30c824b0c29 0x29ca01dc1ab14e5 0x70c242403f8352)) (q (w 0x1360e98a72808f 0x1a5202bc07914e5 0x1cc53940598386 0x24007805480c3) (w 0xde002803680ab 0x146298853300a1 0x59a031c14f0cc1 0x4d43254067801a))) (q (q (w 0x86304802080e7 0x91a039c0730cb1 0x15422840798316 0x61a02ac2cb058e) (w 0x1fe11484550542 0x9ec000c0010039 0x2160d38000803b 0x2047c1ad0001)) (q (w 0x63c000403b8076 0x25e14380008123 0x204cc0f70001 0xa2c000409b81ea) (w 0x2961478000813f 0x2053c1c50001 0x744000403f807e 0x2d60eb80008157)))) (q (q (q (w 0x205ec1930001 0xa3400040c18422 0x36e0fa80008193 0x202cc0590001) (w 0x7406740df8472 0x960128000803b 0x2067c2510001 0xa64000401b8036)) (q (w 0x3b614d800081cb 0x204ec09d0001 0x1a4000403d807a 0xe001800080d3) (w 0x1b72000cbe30001 0x21a077c6cf129a 0x9bc05440f380b6 0x3de11080f281eb))) (q (q (w 0x3bc34680d10d9d 0x182c107807481a3 0x3da03ac107010e 0x81c45f40ef820e) (w 0x20c018860b009e 0xec054820f1682 0x189c15182aa8063 0xee307804b0b4a)) (q (w 0x1d2018c0310149 0xc6389803101c6 0x1b203ac10701e9 0x31a054c005007a) (w 0x1b408f807100a6 0x1c4c05480e90716 0xc603a81070062 0xc2010c0210cad))))) (q (q (q (q (w 0xc406f805381de 0x274026805680db 0x41c2e6803100a6 0xfe0368097007e) (w 0xc401f80530181 0x1d3400e896a8063 0xc200ec087009e 0x2a0c34640318bae)) (q (w 0x8bc59f403f94f2 0x1862026c16500b2 0x2a1c01840538922 0x234402585a480af) (w 0x187c30a86270c32 0x1d623c808080db 0x784155807f13d1 0x5e00b86d480ff))) (q (q (w 0x16600d80bd00b1 0x9bc00881cf010d 0x852040c1b700ea 0x6e00d805902c2) (w 0x179c00d807f0db9 0x9bc04384c30d9e 0xc40db84170102 0x1d4137808d00ea)) (q (w 0x11cc00bc075002e 0x25423880168037 0x5e049801b0442 0x191a00dc9e901b9) (w 0x27a402cc60f025a 0xc412d80050072 0x1d4238800280eb 0x1642c44075802e)))) (q (q (q (w 0x6e12d801b00b3 0x3a406381b9016d 0x11c400d407f802e 0xc403a804f00fe) (w 0x46407180de8037 0x94018806b002e 0x6c03f8075802e 0x193c26980728037)) (q (w 0x16401840818c1e 0x12c3c785a480b3 0x1ac06581030c4e 0x40c121408d8062) (w 0x23430a8a5909fe 0x11e402c80310036 0x2a2a046c059117a 0x19412d80210f62))) (q (q (w 0x1401b802714da 0x860188479011a 0x11e401a406580ea 0x6e03280370036) (w 0x1ac09489530b31 0x3040cd8031004a 0x11c4032801b002e 0x2774065401b8042)) (q (w 0x4bc043402189aa 0x19608a8086806b 0x382046c10300ad 0x61401840938036) (w 0x2540258052812b 0x24c3a3803100d6 0x17e201cc03900b2 0x6c02c8057159a)))))))) (q (q (q (q (q (q (w 0x29b4010803914da 0x860188039009e 0x1354328810b0cb1 0xe409480648073) (w 0xdc01384d500fe 0x1d2010c01b0042 0x37a01cc021000a 0x2c43a04057802e)) (q (w 0x9401885890c92 0xe402b80e3002e 0x28c2c840398042 0xdc09480430b2e) (w 0xe400d802100ea 0x10c2010c47b0037 0x18842cc86d507ca 0x193c29786568073))) (q (q (w 0x96c4f485890c1e 0x11fc00d4043809e 0x183c14e864e80af 0x5c00d832d004a) (w 0x15c38980e080b3 0x8400d832d004a 0x10c01c4021802e 0x84027803100ae)) (q (w 0x5c00d832d004a 0x8423a801a8043 0x16201cc07f0043 0xe602b8039155a) (w 0xc402b80eb1515 0x8412d8027006e 0x5c00d832d004a 0x4ec08d401b8072)))) (q (q (q (w 0x2c0568a05143e 0x93c052809f0346 0x9dc230844b032e 0xc400685090a0e) (w 0x6c0088017007a 0x1a40d183de8017 0xaa010c03d0022 0x93c0a3878702ea)) (q (w 0xc4239804d0006 0x6c008803d041e 0x11940a6402b802e 0xac28380470042) (w 0x2c22e800d0a12 0x6c00b8031007a 0x21c543807a8017 0x863898031015e))) (q (q (w 0x1f2015ca9d0b19 0x44010403993ba 0x4403b8713035e 0x8623c800b0036) (w 0x13c018802900dd 0x6c008802114da 0x13c018802b08f2 0xe400d80110042)) (q (w 0x440188021009e 0x52c36440218036 0xae3a380348053 0xac00d80110119) (w 0x6c010800b0022 0x84005801100da 0x8623f800b8036 0x6c005847b0029))))) (q (q (q (q (w 0x440108713010e 0x76406c400b8036 0x47c00b82b701da 0x6c008800b004e) (w 0x1bf404340218062 0x11e412780210057 0x1354002803d023e 0x440058027006e)) (q (w 0x135400c40218036 0x840088027006e 0xc2005c01b0016 0x1ec04340198186) (w 0x78455a803e8037 0x6601880190043 0x191c11b847101cd 0x193c0b8800b0102))) (q (q (w 0xd6018860f08f2 0x159c044805f15bd 0x1cc0058031046e 0x11e4389864b006a) (w 0x98c0108002806b 0x11e401883ab001a 0x62010c00b002e 0x11e4010804f08e2)) (q (w 0x27742484019806a 0xc400c86190096 0x33a00cc07508f6 0x2c00b80bb017e) (w 0x94c00f80788043 0x23c0428021016a 0x2c00b80a70182 0x10ac0288132803f)))) (q (q (q (w 0x193c32b835b02e2 0x34c00b80310ca6 0xaa010c0370016 0x1c423c803709aa) (w 0x7c013800b023e 0x6400b80e90057 0x2cc20f8b18806b 0xdc26a82e5010e)) (q (w 0xdc26a80350036 0x7e408f80710062 0x3a400f80270016 0x72a00dc019002e) (w 0x2c6401681e100ba 0x2c0fc807116c6 0xac043803102e2 0x11e4010812b0036))) (q (q (w 0x9c26a80ff0876 0x47c00f81f9006e 0x2c00b801901d2 0x6e11d80ca8033) (w 0x7e005813900e1 0x83c3058945009d 0x2c0188237003e 0x8600c84430032)) (q (w 0x159c2d48a750c95 0x7c00582370062 0xb636f801a8057 0x8c239895f010e) (w 0x8dc01080310756 0x17e201ac02b0016 0xac01080350e22 0xac41280528057)))))) (q (q (q (q (q (w 0x7c00582370062 0x7200fc0210436 0x8400b8143021a 0x13e200ec00b003e) (w 0x84249402b8042 0xcac3ed8b50806b 0xc1a181e1006a 0xc40a1806707ee)) (q (w 0x34015801f0032 0x5c00583ab0046 0x12c0fc802c8007 0x2d443a388d115f6) (w 0x257c01a832b1676 0xc41d580230006 0xac00f80190016 0xc38880348007))) (q (q (w 0x77c00d803a8007 0xac043817300be 0xc00f8021003a 0x135402240038062) (w 0x2c074811f00e2 0x5c0018037004e 0x81c0b8808a801b 0x6401880830052)) (q (w 0x47c00b80e900e2 0xdc01380b90016 0x1354043800d0006 0xe0018037004e) (w 0x64079400d80ea 0x131c068401b8006 0x3040cd801b171e 0x1401b80e900e2)))) (q (q (q (w 0x2c239800d023e 0x9400c832d00b6 0x6a001c0170006 0xc00680050e12) (w 0x247c48e80da8007 0x2c00181411236 0x2d8c062880a800b 0x3600180110062)) (q (w 0x1c001891d0015 0xc0a0891b123e 0x33406440078016 0x5c04c800101ca) (w 0x27c04d81528003 0x1c00b80910192 0xc002891b0002 0x3458c40018016))) (q (q (w 0x2d8c02f801508f2 0x5140008033007a 0xc4001800b002e 0xbc3b680da8003) (w 0xc55d814503f2 0xcc02080010016 0x2c0a28011002e 0xe16580018006)) (q (w 0x2002c0090001 0xb1400040078592 0x2e00780008013 0x2006c0130001) (w 0x3c41cf400f81aa 0x1c0008005001a 0x3c11a80630012 0x130c08e40098002))))) (q (q (q (w 0x8f40008661010e 0x3c00486130156 0x2600380030002 0x1912007c0a10001) (w 0x19e44c680d7007a 0x114c0ad8171040e 0x2ac02a867d0c26 0x1544024854909ce)) (q (w 0x1994004866b001e 0x2c00380030002 0x3c0438005001a 0xe00080090cd6) (w 0x3c0018061010d 0xe00080090cd6 0x400184710a91 0x19ac0078086800b))) (w 0x4002800308e6 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h15 h31 h79 h94 h95 h109 h112 h119 h123 h124 h128 h136
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u55 := (R u119 Z2806 119)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2576238 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1231,Z2525,Z4028⟩,⟨Z398,Z1464,(R u127 (R u119 Z2850 119) 127),(R Z4104 u109 109)⟩,⟨Z701,(R u98 Z1828 98),Z3220,Z701⟩,⟨Z964,Z2170,Z3921,Z964⟩⟩,⟨⟨(R u65 Z128 65),Z1282,(R (R Z2620 u55 55) u179 179),Z4046⟩,⟨Z486,Z1515,Z2947,Z4123⟩,⟨(R u15 Z778 15),(R u98 Z1942 98),(R u63 Z3269 63),(R u15 Z778 15)⟩,⟨Z1038,Z2223,Z3942,Z1038⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1364 u31 31) u155 155),(R (R Z2722 u55 55) u181 181),Z4064⟩,⟨Z547,(R u34 (R u1 Z1668 1) 34),(R Z3017 u124 124),Z4153⟩,⟨Z820,(R Z2006 u111 111),Z3641,Z820⟩,⟨(R Z1126 u94 94),(R Z2302 u173 173),Z3982,(R Z1126 u94 94)⟩⟩,⟨⟨(R u15 Z309 15),Z1404,Z2787,Z4082⟩,⟨Z617,(R u98 (R Z1745 u66 66) 98),(R Z3096 u188 188),Z617⟩,⟨(R u82 Z907 82),Z2093,Z3900,(R u82 Z907 82)⟩,⟨Z1191,(R u63 Z2399 63),Z4008,Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1236,(R u34 (R u18 Z2557 18) 34),(R Z4032 u124 124)⟩,⟨Z403,(R (R Z1494 u94 94) u95 95),(R (R Z2880 u55 55) u184 184),Z4110⟩,⟨Z715,(R u98 Z1838 98),(R (R (R Z3227 u94 94) u125 125) u128 128),Z715⟩,⟨(R u82 Z997 82),(R Z2195 u171 171),Z3925,(R u82 Z997 82)⟩⟩,⟨⟨Z172,(R u18 Z1299 18),(R Z2644 u123 123),Z4050⟩,⟨(R Z509 u66 66),(R (R Z1629 u31 31) u160 160),(R (R Z2960 u123 123) u125 125),(R Z4128 u109 109)⟩,⟨(R u15 Z783 15),(R u98 Z1949 98),Z3318,(R u15 Z783 15)⟩,⟨Z1063,(R u112 Z2254 112),Z3946,Z1063⟩⟩,⟨⟨(R u65 Z238 65),Z1370,(R u119 Z2729 119),Z4068⟩,⟨(R Z559 u79 79),(R u98 (R u65 Z1694 65) 98),(R u63 Z3025 63),Z4157⟩,⟨(R Z824 u79 79),(R u112 Z2042 112),Z3771,(R Z824 u79 79)⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),Z2339,Z3986,(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z319,Z1423,Z2799,Z4091⟩,⟨(R u15 Z621 15),Z1780,(R u63 Z3128 63),(R u15 Z621 15)⟩,⟨(R u82 Z914 82),(R Z2112 u109 109),Z3905,(R u82 Z914 82)⟩,⟨Z1202,(R u112 Z2474 112),(R Z4014 u124 124),Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1262,(R u98 (R u82 Z2583 82) 98),Z4036⟩,⟨(R u65 Z437 65),(R (R Z1499 u95 95) u125 125),(R u119 Z2886 119),(R Z4114 u109 109)⟩,⟨(R Z721 u94 94),Z1852,(R u63 Z3235 63),(R Z721 u94 94)⟩,⟨(R u82 Z1008 82),Z2205,(R Z3930 u109 109),(R u82 Z1008 82)⟩⟩,⟨⟨(R Z188 u66 66),(R u82 Z1328 82),Z2671,Z4054⟩,⟨(R u15 Z519 15),(R (R Z1653 u94 94) u95 95),Z2965,(R Z4132 u109 109)⟩,⟨Z794,(R (R Z1979 u55 55) u167 167),Z3469,Z794⟩,⟨Z1072,(R u112 Z2267 112),(R Z3951 u109 109),Z1072⟩⟩,⟨⟨Z283,(R (R Z1389 u95 95) u123 123),(R Z2751 u125 125),Z4074⟩,⟨(R Z564 u79 79),(R u98 Z1731 98),(R u63 Z3035 63),Z4161⟩,⟨(R u82 (R u65 Z859 65) 82),(R u112 Z2052 112),Z3814,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u119 Z1159 119),(R u112 Z2370 112),Z3994,(R u119 Z1159 119)⟩⟩,⟨⟨Z333,Z1432,(R u127 (R u119 Z2834 119) 127),Z4095⟩,⟨(R u15 Z633 15),Z1792,(R u63 Z3138 63),(R u15 Z633 15)⟩,⟨Z935,(R u98 Z2148 98),Z3911,Z935⟩,⟨Z1216,(R (R u112 (R Z2484 u111 111) 112) u128 128),Z4019,Z1216⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1273,Z2602,(R Z4040 u109 109)⟩,⟨(R u65 Z447 65),Z1509,Z2901,Z4119⟩,⟨(R (R (R u15 Z748 15) u31 31) u143 143),(R Z1900 u109 109),(R (R u63 (R (R Z3247 u31 31) u55 55) 63) u191 191),(R (R (R u15 Z748 15) u31 31) u143 143)⟩,⟨Z1021,(R (R Z2219 u111 111) u123 123),Z3936,Z1021⟩⟩,⟨⟨(R u65 Z221 65),Z1344,(R Z2699 u124 124),Z4060⟩,⟨(R u15 Z531 15),(R (R Z1657 u95 95) u128 128),Z2997,Z4146⟩,⟨(R u112 Z816 112),(R u119 Z1987 119),Z3496,(R u112 Z816 112)⟩,⟨(R u82 Z1109 82),(R Z2297 u173 173),Z3957,(R u82 Z1109 82)⟩⟩,⟨⟨(R Z296 u66 66),Z1394,Z2768,Z4078⟩,⟨Z612,(R u98 Z1737 98),Z3080,(R Z4165 u124 124)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2060,Z3868,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1182,(R Z2380 u109 109),(R Z3998 u109 109),Z1182⟩⟩,⟨⟨Z388,(R Z1446 u124 124),(R u127 (R u119 Z2843 119) 127),(R Z4100 u124 124)⟩,⟨(R (R Z666 u79 79) u109 109),Z1799,(R Z3198 u190 190),(R (R Z666 u79 79) u109 109)⟩,⟨Z952,(R u98 Z2157 98),Z3915,Z952⟩,⟨Z1225,Z2488,Z4023,Z1225⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1232,Z2537,Z4029⟩,⟨Z400,(R (R Z1470 u31 31) u157 157),(R u127 (R u119 Z2852 119) 127),Z4107⟩,⟨Z702,(R u98 Z1829 98),(R (R Z3224 u125 125) u128 128),Z702⟩,⟨Z966,Z2186,Z3922,Z966⟩⟩,⟨⟨(R u65 Z129 65),Z1283,(R u119 Z2632 119),Z4047⟩,⟨Z491,Z1516,Z2948,(R Z4125 u109 109)⟩,⟨(R u15 Z779 15),(R u98 Z1943 98),(R u63 Z3271 63),(R u15 Z779 15)⟩,⟨Z1051,Z2233,Z3943,Z1051⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1366 u31 31) u155 155),(R (R Z2724 u55 55) u181 181),Z4065⟩,⟨Z548,(R u34 (R u1 Z1669 1) 34),(R u63 Z3019 63),Z4154⟩,⟨(R u112 Z821 112),Z2011,Z3703,(R u112 Z821 112)⟩,⟨Z1129,Z2329,Z3983,Z1129⟩⟩,⟨⟨Z310,Z1412,Z2788,(R Z4083 u109 109)⟩,⟨Z618,Z1746,(R u63 Z3125 63),Z618⟩,⟨(R u82 Z909 82),Z2094,Z3901,(R u82 Z909 82)⟩,⟨Z1192,(R u63 (R u15 Z2401 15) 63),Z4010,Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1247,(R u34 (R u18 Z2560 18) 34),Z4033⟩,⟨Z404,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R Z2881 u55 55) u184 184),Z4111⟩,⟨(R Z718 u94 94),(R u98 Z1839 98),(R (R Z3229 u94 94) u128 128),(R Z718 u94 94)⟩,⟨(R u82 Z998 82),(R Z2196 u171 171),Z3927,(R u82 Z998 82)⟩⟩,⟨⟨Z184,(R u82 Z1316 82),Z2652,Z4051⟩,⟨(R Z510 u66 66),(R (R Z1630 u31 31) u160 160),(R (R Z2961 u123 123) u125 125),(R Z4129 u109 109)⟩,⟨(R u15 Z785 15),Z1955,Z3324,(R u15 Z785 15)⟩,⟨Z1064,(R u112 Z2256 112),Z3948,Z1064⟩⟩,⟨⟨(R u65 Z239 65),Z1375,(R u119 Z2730 119),(R Z4069 u109 109)⟩,⟨(R Z560 u79 79),(R u98 (R u65 Z1695 65) 98),(R u63 Z3029 63),Z4158⟩,⟨(R u18 (R u1 Z833 1) 18),(R u112 Z2045 112),Z3773,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),(R u112 Z2367 112),Z3988,(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u15 Z320 15),Z1425,Z2802,Z4092⟩,⟨(R u15 Z622 15),Z1781,(R u63 Z3135 63),(R u15 Z622 15)⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z2115 u109 109),Z3906,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1210,(R u112 Z2476 112),Z4016,Z1210⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1265,(R u98 (R u82 Z2586 82) 98),Z4037⟩,⟨(R u65 Z440 65),Z1503,(R u119 Z2888 119),Z4116⟩,⟨(R Z723 u94 94),Z1854,(R u63 Z3237 63),(R Z723 u94 94)⟩,⟨(R u82 Z1009 82),Z2211,Z3933,(R u82 Z1009 82)⟩⟩,⟨⟨(R Z189 u66 66),(R u82 Z1329 82),(R Z2694 u124 124),(R Z4055 u109 109)⟩,⟨Z522,(R (R (R Z1654 u94 94) u95 95) u128 128),Z2966,Z4141⟩,⟨(R Z803 u48 48),(R (R Z1982 u55 55) u167 167),Z3488,(R Z803 u48 48)⟩,⟨(R u18 Z1083 18),(R Z2273 u124 124),Z3954,(R u18 Z1083 18)⟩⟩,⟨⟨Z287,(R (R Z1390 u95 95) u123 123),Z2753,Z4075⟩,⟨Z565,(R u98 Z1732 98),(R u63 Z3036 63),Z4162⟩,⟨(R u82 (R u65 Z862 65) 82),(R u112 Z2054 112),Z3816,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u119 Z1168 119),(R u112 Z2371 112),Z3995,(R u119 Z1168 119)⟩⟩,⟨⟨(R Z350 u79 79),Z1437,(R u127 (R u119 Z2837 119) 127),Z4096⟩,⟨(R u15 Z634 15),Z1793,(R u63 Z3139 63),(R u15 Z634 15)⟩,⟨Z940,(R u98 Z2151 98),Z3912,Z940⟩,⟨Z1217,(R (R u112 (R Z2485 u111 111) 112) u128 128),Z4020,Z1217⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1274,(R (R Z2615 u55 55) u179 179),Z4043⟩,⟨(R u65 Z449 65),Z1510,(R Z2911 u128 128),Z4120⟩,⟨(R (R (R u15 Z749 15) u31 31) u143 143),(R Z1903 u109 109),(R u63 Z3265 63),(R (R (R u15 Z749 15) u31 31) u143 143)⟩,⟨Z1023,(R Z2220 u123 123),Z3937,Z1023⟩⟩,⟨⟨(R u65 Z225 65),Z1351,Z2700,Z4061⟩,⟨Z541,Z1659,Z2998,Z4148⟩,⟨Z817,(R u119 Z1990 119),Z3500,Z817⟩,⟨(R u82 Z1114 82),(R Z2298 u173 173),Z3958,(R u82 Z1114 82)⟩⟩,⟨⟨(R Z298 u66 66),Z1400,Z2778,Z4079⟩,⟨Z613,(R u98 Z1739 98),(R Z3092 u188 188),Z4166⟩,⟨(R u82 Z901 82),Z2064,Z3895,(R u82 Z901 82)⟩,⟨Z1187,(R u63 Z2394 63),Z4004,Z1187⟩⟩,⟨⟨Z392,Z1447,(R u127 (R u119 Z2846 119) 127),Z4101⟩,⟨(R (R Z667 u79 79) u109 109),(R u34 Z1811 34),(R Z3199 u190 190),(R (R Z667 u79 79) u109 109)⟩,⟨Z960,(R u98 Z2158 98),(R Z3916 u124 124),Z960⟩,⟨Z1226,Z2499,(R Z4024 u109 109),Z1226⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1233,Z2538,Z4030⟩,⟨Z401,(R (R Z1471 u31 31) u157 157),(R u119 Z2855 119),Z4108⟩,⟨Z704,(R u98 Z1836 98),(R (R (R Z3225 u94 94) u125 125) u128 128),Z704⟩,⟨(R u18 Z971 18),(R Z2191 u171 171),Z3923,(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z130 65),Z1285,(R u119 Z2633 119),(R Z4048 u124 124)⟩,⟨Z497,Z1606,Z2958,(R Z4126 u109 109)⟩,⟨(R u15 Z780 15),(R u98 Z1944 98),(R u63 Z3273 63),(R u15 Z780 15)⟩,⟨Z1057,(R u112 Z2250 112),Z3944,Z1057⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1367 u31 31) u155 155),(R (R Z2726 u55 55) u181 181),Z4066⟩,⟨Z554,(R u98 (R u65 Z1689 65) 98),(R u63 Z3023 63),Z4155⟩,⟨(R u112 Z822 112),Z2021,Z3756,(R u112 Z822 112)⟩,⟨Z1135,Z2336,Z3984,Z1135⟩⟩,⟨⟨(R u15 Z317 15),Z1413,Z2793,(R Z4084 u109 109)⟩,⟨(R u15 Z619 15),Z1763,(R u63 Z3126 63),(R u15 Z619 15)⟩,⟨(R u82 Z910 82),Z2100,Z3902,(R u82 Z910 82)⟩,⟨Z1197,(R u63 (R u15 Z2402 15) 63),Z4012,Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1248,(R u34 (R u18 Z2561 18) 34),Z4034⟩,⟨Z406,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R Z2883 u55 55) u184 184),(R Z4112 u124 124)⟩,⟨Z719,(R u98 Z1840 98),(R u63 Z3232 63),Z719⟩,⟨(R u82 Z999 82),Z2198,Z3928,(R u82 Z999 82)⟩⟩,⟨⟨Z185,(R u82 Z1322 82),Z2656,Z4052⟩,⟨Z512,(R (R Z1631 u31 31) u160 160),(R Z2962 u123 123),(R Z4130 u109 109)⟩,⟨Z789,Z1958,Z3325,Z789⟩,⟨Z1069,Z2258,Z3949,Z1069⟩⟩,⟨⟨Z244,Z1381,Z2733,Z4072⟩,⟨(R Z561 u79 79),(R u34 (R Z1729 u2 2) 34),(R u63 Z3030 63),Z4159⟩,⟨(R u18 (R u1 Z838 1) 18),(R u112 Z2046 112),Z3774,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),(R u112 Z2368 112),Z3991,(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z330,Z1426,Z2804,Z4093⟩,⟨Z628,Z1789,(R u63 Z3136 63),Z628⟩,⟨Z917,(R u34 Z2131 34),Z3907,Z917⟩,⟨Z1213,(R u112 Z2479 112),Z4017,Z1213⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1267,(R u98 (R u82 Z2587 82) 98),Z4038⟩,⟨(R u65 Z443 65),Z1504,(R u119 Z2889 119),Z4117⟩,⟨(R (R u15 Z746 15) u143 143),Z1866,(R u63 Z3239 63),(R (R u15 Z746 15) u143 143)⟩,⟨(R u82 Z1010 82),(R (R Z2217 u111 111) u123 123),Z3934,(R u82 Z1010 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1341,(R Z2695 u124 124),Z4058⟩,⟨(R u15 Z524 15),(R (R (R Z1655 u94 94) u95 95) u128 128),Z2977,Z4142⟩,⟨Z814,(R (R Z1983 u55 55) u167 167),Z3489,Z814⟩,⟨(R u18 Z1089 18),Z2295,Z3955,(R u18 Z1089 18)⟩⟩,⟨⟨Z288,(R (R Z1392 u95 95) u123 123),Z2755,Z4076⟩,⟨Z594,(R u98 Z1735 98),(R u63 Z3037 63),(R Z4163 u124 124)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u112 Z2055 112),Z3823,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u119 Z1171 119),Z2374,Z3996,(R u119 Z1171 119)⟩⟩,⟨⟨(R Z351 u79 79),(R Z1442 u124 124),(R u127 (R u119 Z2840 119) 127),Z4098⟩,⟨Z650,Z1795,(R u63 Z3140 63),Z650⟩,⟨Z948,(R u98 Z2152 98),Z3913,Z948⟩,⟨Z1222,(R (R u112 (R Z2486 u111 111) 112) u128 128),Z4021,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1277,(R (R Z2616 u55 55) u179 179),Z4044⟩,⟨(R u65 Z450 65),Z1512,Z2912,Z4121⟩,⟨(R (R (R u15 Z750 15) u31 31) u143 143),(R u98 Z1936 98),(R u63 Z3266 63),(R (R (R u15 Z750 15) u31 31) u143 143)⟩,⟨Z1025,(R (R Z2221 u111 111) u123 123),(R Z3938 u124 124),Z1025⟩⟩,⟨⟨(R u65 Z226 65),Z1355,Z2708,Z4062⟩,⟨Z542,(R u34 (R u1 Z1663 1) 34),(R Z3013 u124 124),(R Z4150 u124 124)⟩,⟨(R u112 Z818 112),(R u119 Z1996 119),Z3559,(R u112 Z818 112)⟩,⟨(R u82 Z1115 82),(R Z2299 u173 173),(R Z3959 u124 124),(R u82 Z1115 82)⟩⟩,⟨⟨Z300,Z1401,Z2779,Z4080⟩,⟨Z614,(R u98 Z1740 98),(R Z3093 u188 188),(R Z4167 u124 124)⟩,⟨(R u82 Z902 82),Z2076,Z3896,(R u82 Z902 82)⟩,⟨Z1189,(R u63 Z2396 63),Z4005,Z1189⟩⟩,⟨⟨Z395,Z1456,(R u127 (R u119 Z2847 119) 127),Z4102⟩,⟨(R (R Z668 u79 79) u109 109),(R u98 Z1826 98),(R Z3200 u190 190),(R (R Z668 u79 79) u109 109)⟩,⟨Z961,(R u98 Z2160 98),Z3917,Z961⟩,⟨Z1228,Z2512,Z4026,Z1228⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1235,(R u34 (R u18 Z2551 18) 34),Z4031⟩,⟨Z402,Z1490,Z2859,Z4109⟩,⟨Z706,(R u98 Z1837 98),(R (R (R Z3226 u94 94) u125 125) u128 128),Z706⟩,⟨(R u18 Z985 18),(R Z2193 u171 171),Z3924,(R u18 Z985 18)⟩⟩,⟨⟨Z139,Z1286,Z2636,Z4049⟩,⟨Z498,(R (R Z1628 u31 31) u160 160),(R (R Z2959 u123 123) u125 125),(R Z4127 u109 109)⟩,⟨(R u15 Z782 15),(R u98 Z1948 98),Z3317,(R u15 Z782 15)⟩,⟨Z1058,Z2253,Z3945,Z1058⟩⟩,⟨⟨(R u65 Z237 65),Z1369,(R u119 Z2727 119),Z4067⟩,⟨Z558,(R u98 (R u65 Z1692 65) 98),(R u63 Z3024 63),(R Z4156 u124 124)⟩,⟨(R u112 Z823 112),(R u112 Z2039 112),Z3765,(R u112 Z823 112)⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),Z2338,Z3985,(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u15 Z318 15),Z1421,Z2794,Z4090⟩,⟨(R u15 Z620 15),Z1777,(R u63 Z3127 63),(R u15 Z620 15)⟩,⟨(R u82 Z912 82),Z2106,Z3903,(R u82 Z912 82)⟩,⟨Z1200,(R u112 Z2472 112),(R Z4013 u124 124),Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1260,(R u98 (R u82 Z2577 82) 98),Z4035⟩,⟨(R u65 Z434 65),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R Z2884 u55 55) u184 184),Z4113⟩,⟨(R Z720 u94 94),Z1850,(R u63 Z3233 63),(R Z720 u94 94)⟩,⟨(R u82 Z1007 82),Z2200,Z3929,(R u82 Z1007 82)⟩⟩,⟨⟨Z187,(R u82 Z1323 82),Z2665,Z4053⟩,⟨(R u15 Z518 15),Z1649,(R (R Z2964 u123 123) u125 125),(R (R Z4131 u109 109) u124 124)⟩,⟨Z791,Z1959,Z3328,Z791⟩,⟨Z1071,(R u112 Z2262 112),Z3950,Z1071⟩⟩,⟨⟨Z275,(R Z1388 u95 95),(R u119 Z2739 119),Z4073⟩,⟨(R Z563 u79 79),(R u98 Z1730 98),(R u63 Z3031 63),(R Z4160 u124 124)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u112 Z2051 112),Z3800,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1156,(R u112 Z2369 112),Z3992,Z1156⟩⟩,⟨⟨Z332,Z1428,Z2805,Z4094⟩,⟨(R u15 Z631 15),Z1790,(R u63 Z3137 63),(R u15 Z631 15)⟩,⟨Z926,(R u98 Z2145 98),(R Z3908 u109 109),Z926⟩,⟨Z1214,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z4018,Z1214⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1268,Z2594,Z4039⟩,⟨(R u65 Z446 65),Z1507,(R u119 Z2895 119),Z4118⟩,⟨(R (R (R u15 Z747 15) u31 31) u143 143),Z1882,(R u63 Z3242 63),(R (R (R u15 Z747 15) u31 31) u143 143)⟩,⟨(R u82 Z1011 82),(R Z2218 u111 111),Z3935,(R u82 Z1011 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1343,(R Z2697 u124 124),Z4059⟩,⟨(R u15 Z529 15),(R (R (R Z1656 u94 94) u95 95) u128 128),Z2978,Z4144⟩,⟨Z815,(R (R Z1984 u55 55) u167 167),Z3493,Z815⟩,⟨(R u82 Z1103 82),Z2296,Z3956,(R u82 Z1103 82)⟩⟩,⟨⟨Z293,(R (R Z1393 u95 95) u123 123),Z2767,(R Z4077 u124 124)⟩,⟨Z607,(R u98 Z1736 98),Z3073,Z4164⟩,⟨(R u82 (R u65 Z866 65) 82),(R u112 Z2057 112),Z3866,(R u82 (R u65 Z866 65) 82)⟩,⟨(R Z1176 u95 95),Z2375,(R Z3997 u109 109),(R Z1176 u95 95)⟩⟩,⟨⟨Z383,(R Z1444 u124 124),(R u127 (R u119 Z2841 119) 127),(R Z4099 u124 124)⟩,⟨Z652,Z1796,Z3177,Z652⟩,⟨Z951,(R u98 Z2154 98),Z3914,Z951⟩,⟨Z1223,(R (R u112 Z2487 112) u128 128),Z4022,Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1280,(R (R Z2619 u55 55) u179 179),Z4045⟩,⟨(R u65 Z452 65),Z1514,Z2946,(R Z4122 u124 124)⟩,⟨Z777,(R u98 Z1937 98),(R u63 Z3268 63),Z777⟩,⟨Z1037,(R (R Z2222 u111 111) u123 123),Z3939,Z1037⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1363 u31 31) u155 155),(R (R Z2721 u55 55) u181 181),(R Z4063 u124 124)⟩,⟨Z546,(R u34 (R u1 Z1666 1) 34),(R Z3015 u124 124),Z4152⟩,⟨(R u112 Z819 112),(R u119 Z2003 119),Z3639,(R u112 Z819 112)⟩,⟨(R u82 Z1121 82),(R Z2300 u173 173),Z3960,(R u82 Z1121 82)⟩⟩,⟨⟨(R u15 Z308 15),Z1403,Z2781,Z4081⟩,⟨Z616,(R u98 Z1742 98),(R Z3094 u188 188),Z616⟩,⟨(R u82 Z906 82),Z2088,Z3899,(R u82 Z906 82)⟩,⟨Z1190,(R u63 (R u15 Z2398 15) 63),Z4006,Z1190⟩⟩,⟨⟨Z396,Z1457,(R u127 (R u119 Z2849 119) 127),Z4103⟩,⟨Z671,(R u98 Z1827 98),(R Z3201 u190 190),Z671⟩,⟨Z963,(R u98 Z2161 98),Z3918,Z963⟩,⟨Z1230,Z2513,Z4027,Z1230⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
