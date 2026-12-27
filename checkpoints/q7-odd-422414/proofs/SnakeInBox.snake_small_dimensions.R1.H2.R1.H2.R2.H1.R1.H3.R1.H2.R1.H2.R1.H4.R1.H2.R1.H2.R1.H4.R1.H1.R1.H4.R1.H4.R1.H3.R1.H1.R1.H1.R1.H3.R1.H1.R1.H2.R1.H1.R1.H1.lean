import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2555587 : Store4 := (node (node (node (node (node (lf 1161964990027087878) (lf 101167352135830) (lf 6376087583) (lf 15704342563)) (node (lf 47832446984199) (lf 292768064666533920) (lf 549497984988561450) (lf 16643981379)) (node (lf 53328528777233) (lf 114363102478534) (lf 8389615707) (lf 53328528777233)) (node (lf 11879686285) (lf 1777753) (lf 117657408552976) (lf 11879686285))) (node (node (lf 17043571204103) (lf 136901614297257) (lf 15101272225) (lf 11677958190)) (node (lf 7969822190145161576584) (lf 98530627489893313900199942) (lf 1067481769849749676) (lf 126458199326806)) (node (lf 10773348927599370633250) (lf 132505178595529) (lf 1007711) (lf 10773348927599370633250)) (node (lf 35737416622125) (lf 119311441666201) (lf 113259898847256) (lf 35737416622125))) (node (node (lf 97316511015053) (lf 103366643826858) (lf 1941733) (lf 12482773050)) (node (lf 121506572230797) (lf 15638077641) (lf 549502383035138098) (lf 128657893703776)) (node (lf 100067236446375) (lf 133605361361107) (lf 3260709) (lf 100067236446375)) (node (lf 1466419) (lf 4501428942383386017818) (lf 10469531676) (lf 1466419))) (node (node (lf 1728663) (lf 103916332548252) (lf 66528037642343) (lf 14630469696)) (node (lf 3468267126078467915790) (lf 15906480331) (lf 1103514964915290292) (lf 133056611369066)) (node (lf 58827831894059) (lf 16443416725) (lf 3277139) (lf 58827831894059)) (node (lf 12685058227) (lf 123709890978005) (lf 548894) (lf 12685058227)))) (node (node (node (lf 109962438246537) (lf 35737953558581) (lf 1843297) (lf 11677491246)) (node (lf 14429905047) (lf 581699) (lf 129207851638955) (lf 123159127523406)) (node (lf 53330676293657) (lf 1712209) (lf 8255332411) (lf 53330676293657)) (node (lf 1433647) (lf 53332287348761) (lf 128652524994576) (lf 1433647))) (node (node (lf 25840603750411) (lf 1116994424494424216) (lf 106993846205060452603936802) (lf 113261912113206)) (node (lf 50029859676187) (lf 127008023109831) (lf 62129655578704) (lf 136353804124246)) (node (lf 1482925) (lf 132505178595473) (lf 2040049) (lf 1482925)) (node (lf 62125695688721) (lf 136903762026649) (lf 15369175064) (lf 62125695688721))) (node (node (lf 114908697059465) (lf 1548349) (lf 57181517660230) (lf 119859250413626)) (node (lf 121508719730829) (lf 99740291233316286277107722) (lf 134156727894226) (lf 15033401440)) (node (lf 11879653543) (lf 14698602707) (lf 3326251) (lf 11879653543)) (node (lf 12282405043) (lf 120960977617098) (lf 123155772080156) (lf 12282405043))) (node (node (lf 945853788618670228) (lf 4362592311) (lf 132506789404873) (lf 15704342592)) (node (lf 35736342749213) (lf 15906611405) (lf 66528238960728) (lf 136355548954736)) (node (lf 129204361732267) (lf 52232641470487) (lf 3285391) (lf 129204361732267)) (node (lf 16443220149) (lf 121510733389981) (lf 15033171998) (lf 16443220149)))) (node (node (node (lf 5033287691) (lf 66524279136281) (lf 436900847076180048) (lf 123156980039726)) (node (lf 119307280507017) (lf 11953940565911115726914) (lf 129207784521898) (lf 131955220676686)) (node (lf 123705863938201) (lf 62128917192783) (lf 68727732084797) (lf 123705863938201)) (node (lf 279249018239107086) (lf 66526963769369) (lf 9664692240) (lf 279249018239107086))) (node (node (lf 43432789794823) (lf 4501284810151336230938) (lf 128658297356515) (lf 12214640694)) (node (lf 12550643867) (lf 1646665) (lf 16175177905) (lf 126458467762266)) (node (lf 1368103) (lf 123709085524113) (lf 3227907) (lf 1368103)) (node (lf 97318524526737) (lf 9150593986187843240136) (lf 133051108442136) (lf 97318524526737))) (node (node (lf 7674638256168252850312) (lf 68723570860085) (lf 128108608643239) (lf 128655343566906)) (node (lf 8117414155484147122316) (lf 129207314800843) (lf 2007157) (lf 16242221170)) (node (lf 12416589993) (lf 14564368595) (lf 3178821) (lf 12416589993)) (node (lf 16308936883) (lf 120410617757850) (lf 133051376877596) (lf 16308936883))) (node (node (lf 99516339658901) (lf 4228341807) (lf 9150634525732254580904) (lf 1015872)) (node (lf 53328528793625) (lf 52232238784583) (lf 16712114409) (lf 16644014200)) (node (lf 128654538801323) (lf 423386199232135190) (lf 85771570872336) (lf 128654538801323)) (node (lf 279253966913945638) (lf 995415378645057692) (lf 15704342558) (lf 279253966913945638)))) (node (node (node (lf 112710479126669) (lf 66524816023577) (lf 123709890961617) (lf 128654538260526)) (node (lf 6789122479188201341064) (lf 125358554317000) (lf 132507057873101) (lf 119861129461846)) (node (lf 319523) (lf 123709085573325) (lf 563017031416119388) (lf 319523)) (node (lf 96768768688270) (lf 123709622509769) (lf 100065759117336) (lf 96768768688270))) (node (node (lf 11678122127) (lf 103916399648923) (lf 860261) (lf 131953610063926)) (node (lf 119859250954395) (lf 14564270279) (lf 67627817787443) (lf 136354072559706)) (node (lf 100617059377319) (lf 12470512453668838203458) (lf 3350935) (lf 100617059377319)) (node (lf 132503030849681) (lf 67626206978075) (lf 95667980976156) (lf 132503030849681))) (node (node (lf 1466517) (lf 68723839311901) (lf 127558852821158) (lf 12483264570)) (node (lf 17044242358287) (lf 5436448843) (lf 136905641320661) (lf 133056342933606)) (node (lf 15637881001) (lf 14832836821) (lf 3342661) (lf 15637881001)) (node (lf 16308986035) (lf 68725718605853) (lf 11677319198) (lf 16308986035))) (node (node (lf 47830836387863) (lf 4228243487) (lf 67627280851019) (lf 15033172035)) (node (lf 18143888220177) (lf 423381800648753166) (lf 16712016057) (lf 18143888220177)) (node (lf 12684992683) (lf 972895731106496662) (lf 102264245534736) (lf 12684992683)) (node (lf 101717107957927) (lf 6510338127) (lf 1015838) (lf 101717107957927))))) (node (node (node (node (lf 4765048839) (lf 101167352037526) (lf 6376054863) (lf 100067235512366)) (node (lf 12282175639) (lf 292768064666468384) (lf 130307900334283) (lf 1015875)) (node (lf 53330676293661) (lf 114363102478478) (lf 8389615675) (lf 53330676293661)) (node (lf 15906250925) (lf 53332287348821) (lf 119856431841296) (lf 15906250925))) (node (node (lf 25840603766799) (lf 136901614297241) (lf 1013430876934635680) (lf 102266795671606)) (node (lf 7969822190145161560200) (lf 118211393167559) (lf 1080994217999302828) (lf 128657222615126)) (node (lf 1417385) (lf 114912858284177) (lf 1007679) (lf 1417385)) (node (lf 35737416622121) (lf 136903762043033) (lf 117657945423896) (lf 35737416622121))) (node (node (lf 114908697059469) (lf 103366643826842) (lf 2007269) (lf 12482797626)) (node (lf 121508719763613) (lf 14027399305) (lf 134706483716307) (lf 131956428636256)) (node (lf 126455515512999) (lf 14698586323) (lf 3309861) (lf 126455515512999)) (node (lf 63225878470707) (lf 121510733439179) (lf 113260167282716) (lf 63225878470707))) (node (node (lf 1466523) (lf 103916332482716) (lf 62129454243881) (lf 15033172032)) (node (lf 1318945) (lf 13758980237) (lf 1117027413064843444) (lf 136355146301546)) (node (lf 90068884478223274941366282) (lf 9003002018649834406036) (lf 3318163) (lf 90068884478223274941366282)) (node (lf 16443154611) (lf 123709890977997) (lf 13825064990) (lf 16443154611)))) (node (node (node (lf 109962438312073) (lf 35737953558569) (lf 53332690018385) (lf 113261375242286)) (node (lf 1253401) (lf 614467) (lf 129758144512202) (lf 15369617486)) (node (lf 53330676293649) (lf 53331750412365) (lf 8255266907) (lf 53330676293649)) (node (lf 279249568330498086) (lf 66526426882073) (lf 131951059927056) (lf 279249568330498086))) (node (node (lf 43432789794827) (lf 1531963) (lf 106994141352965631956762658) (lf 117659958689846)) (node (lf 50031738724379) (lf 117661570236615) (lf 62129655578672) (lf 14362312790)) (node (lf 1876141) (lf 132506252353741) (lf 2040033) (lf 1876141)) (node (lf 62126769446957) (lf 136904298930377) (lf 126454038577176) (lf 62126769446957))) (node (node (lf 114908697043081) (lf 35738222026797) (lf 57181517660198) (lf 123157785346106)) (node (lf 6936696433977169445004) (lf 120410416455883) (lf 134156727894194) (lf 15436914790)) (node (lf 12416524455) (lf 16309215443) (lf 3277107) (lf 12416524455)) (node (lf 133602945179827) (lf 990912328639266970) (lf 15369207836) (lf 133602945179827))) (node (node (lf 10537345173) (lf 4362592303) (lf 132506789404841) (lf 16107044928)) (node (lf 53328528793629) (lf 15906480269) (lf 66528238960696) (lf 16107143280)) (node (lf 129205167038635) (lf 423386749323591750) (lf 3252619) (lf 129205167038635)) (node (lf 16443154581) (lf 123709890928797) (lf 827422) (lf 16443154581)))) (node (node (node (lf 2885902347) (lf 66524816023605) (lf 436900847076180000) (lf 11677769774)) (node (lf 119307280490633) (lf 1679561) (lf 1941613) (lf 133054732320846)) (node (lf 123705863938193) (lf 53331750412305) (lf 68727732019293) (lf 123705863938193)) (node (lf 97318524510351) (lf 123709622509781) (lf 85772107743256) (lf 97318524510351))) (node (node (lf 43433863536647) (lf 4501284810151336165402) (lf 133056343867619) (lf 15369420854)) (node (lf 14698127515) (lf 5973352521) (lf 16175145137) (lf 128657491050586)) (node (lf 56628540203047) (lf 132505178546321) (lf 3285391) (lf 56628540203047)) (node (lf 132503030849709) (lf 8265118743802991411352) (lf 136349643374616) (lf 132503030849709))) (node (node (lf 7674638256168252833928) (lf 68723570860061) (lf 128108608413863) (lf 131953878499386)) (node (lf 8117414157133615890572) (lf 119860593524939) (lf 68727597867123) (lf 16644874360)) (node (lf 11879653513) (lf 14832804051) (lf 3227973) (lf 11879653513)) (node (lf 12550856883) (lf 1810525) (lf 136349911810076) (lf 12550856883))) (node (node (lf 117108525703317) (lf 4228341791) (lf 9150666052578913616040) (lf 13825065027)) (node (lf 35736342749201) (lf 423382350740144198) (lf 16712114393) (lf 35736342749201)) (node (lf 128655344107691) (lf 119311441748167) (lf 9663922192) (lf 128655344107691)) (node (lf 279253966913945622) (lf 1008927826794610844) (lf 16107044894) (lf 279253966913945622)))) (node (node (node (lf 112161730035853) (lf 101717107974297) (lf 15101305049) (lf 131953073193006)) (node (lf 7969714099905612644488) (lf 1630279) (lf 132507057873069) (lf 123159664394326)) (node (lf 352291) (lf 132505178595533) (lf 563017031416119356) (lf 352291)) (node (lf 96768768655502) (lf 136904298930391) (lf 102264782405656) (lf 96768768655502))) (node (node (lf 13825605775) (lf 103916399583387) (lf 958565) (lf 133053121708086)) (node (lf 1286173) (lf 15638012103) (lf 549502933931933778) (lf 14630748250)) (node (lf 127005338443943) (lf 120410953392339) (lf 3244315) (lf 127005338443943)) (node (lf 132503030833297) (lf 4501428942933745877066) (lf 100066027552796) (lf 132503030833297))) (node (node (lf 1728661) (lf 103916399665309) (lf 127558852591782) (lf 548928)) (node (lf 3468267126628559306774) (lf 6241787981) (lf 136905641320629) (lf 136354877866086)) (node (lf 8560118009301034123400) (lf 16443449557) (lf 3342663) (lf 8560118009301034123400)) (node (lf 3825639475) (lf 68725987057749) (lf 12214255646) (lf 3825639475))) (node (node (lf 47832447000599) (lf 35738356260921) (lf 549498535348551754) (lf 15435874371)) (node (lf 35736342732825) (lf 114912858300615) (lf 1121530463204868280) (lf 35736342732825)) (node (lf 11611234445) (lf 118761685926038) (lf 9664200720) (lf 11611234445)) (node (lf 101717107957911) (lf 6510338079) (lf 12214255651) (lf 101717107957911))))) (node (node (node (node (lf 92919001391241) (lf 100617260679318) (lf 6376054815) (lf 102266258800686)) (node (lf 14429659287) (lf 292768064398032928) (lf 130307900334251) (lf 117661569302606)) (node (lf 35736342700049) (lf 114363102445710) (lf 8255332459) (lf 35736342700049)) (node (lf 15906349229) (lf 53332287348809) (lf 123154966773776) (lf 15906349229))) (node (node (lf 43432789811215) (lf 136901614182553) (lf 1859683) (lf 12214337590)) (node (lf 1269787) (lf 127007486189767) (lf 1974385) (lf 131955757547606)) (node (lf 1482921) (lf 132506252353743) (lf 778303) (lf 1482921)) (node (lf 35737416622097) (lf 136904298930389) (lf 119856968712216) (lf 35737416622097))) (node (node (lf 88520417992841) (lf 103366643761306) (lf 1892455) (lf 113262180548666)) (node (lf 121506572181645) (lf 15638143177) (lf 134706483585203) (lf 133055940280416)) (node (lf 126456052383911) (lf 16309199059) (lf 3326245) (lf 126456052383911)) (node (lf 11289920815357093109794) (lf 121510733373595) (lf 117658213859356) (lf 11289920815357093109794))) (node (node (lf 1728667) (lf 103915929829532) (lf 66527500755017) (lf 1876032)) (node (lf 18144022470681) (lf 14832771277) (lf 2039929) (lf 15704490090)) (node (lf 90068884532266470469812234) (lf 1761367) (lf 3162467) (lf 90068884532266470469812234)) (node (lf 12685090997) (lf 123709890977949) (lf 14362001438) (lf 12685090997)))) (node (node (node (lf 1812062219) (lf 35737953558553) (lf 53332555800657) (lf 117659421818926)) (node (lf 101715094462613) (lf 680003) (lf 129758144512170) (lf 126457662455886)) (node (lf 87046201075363972785569808) (lf 62127843434573) (lf 8255266875) (lf 87046201075363972785569808)) (node (lf 279249568330498062) (lf 66526963769429) (lf 133050571571216) (lf 279249568330498062))) (node (node (lf 43433863536651) (lf 67624059232283) (lf 106994141370980030466244642) (lf 119858981978166)) (node (lf 50031738740763) (lf 126457663258823) (lf 62129655382064) (lf 123159932829786)) (node (lf 1876149) (lf 123709085556881) (lf 1974497) (lf 1876149)) (node (lf 62126769446953) (lf 123709622395033) (lf 128653061865496) (lf 62126769446953))) (node (node (lf 7674566190327676371080) (lf 35738222026781) (lf 57181517430822) (lf 15369453626)) (node (lf 8117288054694580748428) (lf 129206509478091) (lf 134156727763122) (lf 15705350250)) (node (lf 11342766217) (lf 16309248211) (lf 3309875) (lf 11342766217)) (node (lf 12550840499) (lf 120960977617050) (lf 128653330300956) (lf 12550840499))) (node (node (lf 12147957909) (lf 4362592287) (lf 136904835915977) (lf 16241279040)) (node (lf 18144022437905) (lf 8707854109071898132620) (lf 66528238829624) (lf 136355683172466)) (node (lf 129205167055019) (lf 423386749323591702) (lf 3187075) (lf 129205167055019)) (node (lf 9002857885867424759956) (lf 123709890863261) (lf 1875998) (lf 9002857885867424759956)))) (node (node (node (lf 5033385995) (lf 35737953443865) (lf 436900847076114464) (lf 15369355310)) (node (lf 119309428007061) (lf 1745097) (lf 68727060930667) (lf 136353267253326)) (node (lf 123705863905425) (lf 62127843434513) (lf 68727732019261) (lf 123705863905425)) (node (lf 96218744414351) (lf 136903762043093) (lf 10200793112) (lf 96218744414351))) (node (node (lf 43433863667727) (lf 4501284809600976371738) (lf 133056612303075) (lf 126456051843126)) (node (lf 120409073885339) (lf 7047094345) (lf 1085497268139327664) (lf 131956025983066)) (node (lf 56628540137479) (lf 1728595) (lf 3293443) (lf 56628540137479)) (node (lf 97318524493969) (lf 9150593986187708924056) (lf 10201563160) (lf 97318524493969))) (node (node (lf 1237141) (lf 68723839311925) (lf 127008828350631) (lf 133053390143546)) (node (lf 52229017165851) (lf 128656686547147) (lf 68727597867093) (lf 1876092)) (node (lf 15637815465) (lf 16443416787) (lf 3260741) (lf 15637815465)) (node (lf 133603213631667) (lf 68725987057755) (lf 10469998620) (lf 133603213631667))) (node (node (lf 1237015) (lf 4228309039) (lf 1925227) (lf 14362001475)) (node (lf 53328528793617) (lf 423382350740144142) (lf 16712114361) (lf 53328528793617)) (node (lf 1417261) (lf 119311441649815) (lf 95667175669776) (lf 1417261)) (node (lf 279253966913847318) (lf 6510338139) (lf 16241279006) (lf 279253966913847318)))) (node (node (node (lf 1171471) (lf 136901614297269) (lf 15101305041) (lf 133052584837166)) (node (lf 7969822190145161576596) (lf 56630151028807) (lf 130307900154029) (lf 14362124374)) (node (lf 417827) (lf 114912858316945) (lf 563017031415988284) (lf 417827)) (node (lf 96218677297294) (lf 123709622509721) (lf 10201071640) (lf 96218677297294))) (node (node (lf 13825851535) (lf 102816351084699) (lf 1876195) (lf 136351656640566)) (node (lf 33537319477275) (lf 13490512009) (lf 549502933931933746) (lf 15369764960)) (node (lf 127005875314855) (lf 133605092925651) (lf 3178785) (lf 127005875314855)) (node (lf 132503030800529) (lf 4501428942933745877018) (lf 102265050841116) (lf 132503030800529))) (node (node (lf 1269911) (lf 103916399599773) (lf 127008761233574) (lf 13825065024)) (node (lf 3468267126628559306766) (lf 14027432139) (lf 134706483601589) (lf 15436054630)) (node (lf 1400875) (lf 16443482325) (lf 3162443) (lf 1400875)) (node (lf 7852171315) (lf 68725987057741) (lf 12482723870) (lf 7852171315))) (node (node (lf 47830836371463) (lf 35738356162593) (lf 549498535348551722) (lf 15704342595)) (node (lf 53328528777241) (lf 114912858300559) (lf 8389615731) (lf 53328528777241)) (node (lf 15906218155) (lf 118761685827734) (lf 9664225296) (lf 15906218155)) (node (lf 101717107859607) (lf 6376087639) (lf 12482723875) (lf 101717107859607))))) (node (node (node (node (lf 110511187435657) (lf 1515577) (lf 6375989279) (lf 11677466670)) (node (lf 118209782161559) (lf 292766964886405152) (lf 130307900137643) (lf 119860592590926)) (node (lf 53328528744465) (lf 113813011087502) (lf 8255332443) (lf 53328528744465)) (node (lf 15906218125) (lf 66526963769431) (lf 126453501706256) (lf 15906218125))) (node (node (lf 43433863553039) (lf 1116994424628740264) (lf 63229100089443) (lf 12214362166)) (node (lf 32437673631771) (lf 127008023060679) (lf 62129722695729) (lf 133055269191766)) (node (lf 1876137) (lf 123709085573265) (lf 8188051518) (lf 1876137)) (node (lf 62126769446959) (lf 123709622493337) (lf 123155503644696) (lf 62126769446959))) (node (node (lf 97316511015049) (lf 102816283967642) (lf 57731273482311) (lf 117660227125306)) (node (lf 121508719730837) (lf 1663051) (lf 133605898215603) (lf 136354475212896)) (node (lf 1384489) (lf 133605361377491) (lf 3162407) (lf 1384489)) (node (lf 102816619602099) (lf 120410684874907) (lf 119857237147676) (lf 102816619602099))) (node (node (lf 1728691) (lf 4362592315) (lf 66527500754985) (lf 15435874368)) (node (lf 18144022470673) (lf 15906513101) (lf 66528306077785) (lf 133057014022256)) (node (lf 102816082665643) (lf 52232775721031) (lf 3342691) (lf 102816082665643)) (node (lf 16443187381) (lf 121510733455517) (lf 14630469662) (lf 16443187381)))) (node (node (node (lf 2885804043) (lf 66524816023607) (lf 53332555800609) (lf 119858445107246)) (node (lf 101715094462601) (lf 811075) (lf 129758144315562) (lf 128656685744206)) (node (lf 88521223381137) (lf 53331750412361) (lf 8255135803) (lf 88521223381137)) (node (lf 279249568330465294) (lf 66526963769417) (lf 136349106503696) (lf 279249568330465294))) (node (node (lf 25840603750407) (lf 4501284810151336230954) (lf 133606435250403) (lf 123157516910646)) (node (lf 10404369013426366930954) (lf 126458200129735) (lf 62129386946608) (lf 15369715802)) (node (lf 125356406571176) (lf 132505178579089) (lf 16644964576) (lf 125356406571176)) (node (lf 62126769446929) (lf 136903761928345) (lf 131951596797976) (lf 62126769446929))) (node (node (lf 7674638256168252850316) (lf 68723839311931) (lf 56631426072614) (lf 126456320278586)) (node (lf 8117414157133615939732) (lf 129207314784459) (lf 133605831098546) (lf 16108003440)) (node (lf 15637749927) (lf 7852499029) (lf 3350935) (lf 15637749927)) (node (lf 133603213615283) (lf 120960977551514) (lf 131951865233436) (lf 133603213615283))) (node (node (lf 14295441557) (lf 4228341815) (lf 136904835915945) (lf 16643981376)) (node (lf 35736342749209) (lf 1695823) (lf 66527433523256) (lf 16241361010)) (node (lf 102266259734699) (lf 423386749323493398) (lf 83572547584016) (lf 102266259734699)) (node (lf 1499191) (lf 1008927827197329612) (lf 15435874334) (lf 1499191)))) (node (node (node (lf 95118293082253) (lf 66524816023593) (lf 436900846807679008) (lf 126455514972206)) (node (lf 119309428007049) (lf 1745101) (lf 68727060930637) (lf 13825441870)) (node (lf 123156108116112) (lf 62128917192721) (lf 68727731888189) (lf 123156108116112)) (node (lf 96768768688294) (lf 119311441764505) (lf 95667712540696) (lf 96768768688294))) (node (node (lf 113811198713999) (lf 103916399648939) (lf 827491) (lf 128655075131446)) (node (lf 14698373275) (lf 14027399367) (lf 1990771) (lf 133055537627226)) (node (lf 88858040197222780681601030) (lf 63228026216531) (lf 3326211) (lf 88858040197222780681601030)) (node (lf 132503030849705) (lf 1794139) (lf 10469228572) (lf 132503030849705))) (node (node (lf 1269909) (lf 68723839311917) (lf 127558852821190) (lf 136351925076026)) (node (lf 52229017165839) (lf 128657491853515) (lf 68727597867061) (lf 131956831289446)) (node (lf 12416524425) (lf 14295916693) (lf 3293509) (lf 12416524425)) (node (lf 16308953267) (lf 53332555816989) (lf 286750) (lf 16308953267))) (node (node (lf 30238650343447) (lf 4228309023) (lf 59930565173323) (lf 14630469699)) (node (lf 53330676293663) (lf 423382350740111374) (lf 136905641238713) (lf 53330676293663)) (node (lf 11879686315) (lf 118761685926086) (lf 100065222246416) (lf 11879686315)) (node (lf 279253416822489110) (lf 6510338135) (lf 16643981342) (lf 279253416822489110)))) (node (node (node (lf 17043571204107) (lf 101717107875993) (lf 15101272273) (lf 136351119769646)) (node (lf 7969822186296669536392) (lf 56630687948871) (lf 1080994218402152620) (lf 15369683030)) (node (lf 811043) (lf 123709085573321) (lf 563017030879117372) (lf 811043)) (node (lf 1450033) (lf 136903762043081) (lf 10201096216) (lf 1450033))) (node (node (lf 79724190736521) (lf 846779546229620890) (lf 1908965) (lf 12214829110)) (node (lf 103914386186389) (lf 14564335817) (lf 549502933931802674) (lf 126458870415456)) (node (lf 127005875364007) (lf 14430150867) (lf 3178789) (lf 127005875364007)) (node (lf 1080961229026328744) (lf 4501428942933745811482) (lf 10469507100) (lf 1080961229026328744))) (node (node (lf 1466519) (lf 103916332548268) (lf 1908841) (lf 14362001472)) (node (lf 3468267126628559273998) (lf 14832738507) (lf 1117027414004498612) (lf 131957099724906)) (node (lf 25841543503883) (lf 14832803989) (lf 3244363) (lf 25841543503883)) (node (lf 12416622771) (lf 68725987057693) (lf 524318) (lf 12416622771))) (node (node (lf 47832447049751) (lf 292768064666533936) (lf 549498535348355114) (lf 16107044931)) (node (lf 35736342732817) (lf 113813078204559) (lf 8389615723) (lf 35736342732817)) (node (lf 12685025453) (lf 118211594469526) (lf 113259361976336) (lf 12685025453)) (node (lf 101167352135846) (lf 6376087631) (lf 14362001443) (lf 101167352135846))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x181a379c34706ed 0x15ea37ac1a9035e 0x1bd637a8575034e 0x1bde18883f905e5) (w 0xc0a37cc2bf0531 0x12ba37dc307056e 0x4cc22746fd8dea 0x1b0c1c885ae8dff)) (q (w 0x17412147018dd2 0x1c1618e83028e07 0x6bc1424707806e 0x1c2e10784ea8e13) (w 0xa62386c42f08ad 0x118427443a18742 0x9ac13486028e1f 0x1c4e10c82848e23))) (q (q (w 0x37a38ac50f0a4d 0x52c100471784da 0x1c6e0eb81408e33 0x1c76134820f03e1) (w 0xf2238fc1310895 0x81c100472185a2 0x1c960a784728e47 0x1be2393c3470791)) (q (w 0x1cae182872985ba 0x1cb604181d70401 0x75c26784550409 0x1cc60b6819c8e5f) (w 0x105a399c1d50401 0x69c14247358612 0x1ce612685ce8e6f 0x1cee2ec816d0bb9)))) (q (q (q (w 0x81239ec20709d9 0x177a39fc44f0262 0x19223a0c62504ee 0xc1a3a1c50b0a1a) (w 0x5640ff472b8e56 0x1bf23a2c13d08b6 0xfec2f346fd88c2 0x10042f4474787ea)) (q (w 0x16123a3c7470d5a 0x18122c2c0f701e6 0x13223a4c26b04ce 0x1d2e19e837b06b6) (w 0x138a3a6c24f04fd 0x69c0c5474f83ce 0x135c128851a8ea3 0xadc15f837c84a3))) (q (q (w 0x1d56230844c8ea7 0x37a3abc46109dd 0x444331475980ee 0x170c16885cc8eb7) (w 0x4fc22c475d8b8e 0x1d8608885e88ebf 0x179a3b1c2670505 0x9bc2ee476587fa)) (q (w 0x192428086588ecf 0xa4429c85588ed3 0xc7c14c476b8a8a 0x1dbe15483008edb) (w 0xe823b6c3e30ed9 0xc6414c43a1872e 0x1dce332865d0ee3 0x1dd62fc84050d55))))) (q (q (q (q (w 0x1dde2f184050d09 0x1de62ef84050cbd 0x1dee20384030bc9 0x9cc2ef47778eee) (w 0x83c354477d84ce 0x8123bfc65f0c56 0xe1c31e4781827e 0x1b1a3c1c62f0c56)) (q (w 0x1e163178663041e 0x152a3c3c4fd0a39 0x14ce2a081c50a66 0xa422a0c69f025d) (w 0x1b54097454b8aa2 0x48429c85448f13 0x91403182408a73 0x176a3c5c1670a8b))) (q (q (w 0xfdc2f4478d84d2 0x110c265478f880a 0xdea3c9c43d0f23 0x5b424747958692) (w 0x1e66217848c8f2f 0x18323cdc42f099d 0x1a7a3cec5d9080a 0x1aca34fc5ed080a)) (q (w 0x1d0e3a186510a1e 0x1e7e2ec82730c09 0x1e7c13c82710bb9 0x182c20385d88f3f) (w 0x1d963b285e48f43 0x1d9420284010d31 0x93c12685d48ecb 0x1e9627e85268f47)))) (q (q (q (w 0x14b433784610cd5 0x96431047a78a56 0x9ac2ec47a98b72 0x9e430347ab8bbe) (w 0x1ae23d5c7ab04da 0x1a523d6c5f70802 0x1aa23d7c5f7080e 0x17923d8c5f7080a)) (q (w 0x1e3e3c7869b07f6 0x1ece35f83fb0bdd 0x1ed62fa84270be1 0xfec36284270d81) (w 0xfec35e47b78f6a 0x110c26446bd8bda 0x9e40c747b9887a 0xe5c19f837a8f77))) (q (q (w 0x1efe0e982008f7b 0xe1c30f47c18106 0xf6435647c38c1a 0x13b23e2c5c90d92) (w 0x96414047c789a6 0x94c0b082328f93 0xb1c19a83d08f97 0x1f3e1c584ec8f9b)) (q (w 0x29c12981c30461 0x125423e47d18c96 0x1f5623084a88fa7 0x1f5e0918129044d) (w 0x1f661ef82590f0d 0x1f6e31681330d61 0x13b23eec3350975 0x125428c47df8722)))))) (q (q (q (q (q (w 0x1f8e0e184bc8fc3 0x70425e47e58a42 0x128622084a08fcf 0x1fa60ef81e50485) (w 0x17da3f5c45f09d5 0xda40f947ed89a6 0xda62928521097e 0xaba25fc7ed0bf1)) (q (w 0x8443ef47ed856e 0x1fbe24a851e8fbf 0xc0a3f8c21103e9 0x8ca3f6c3070fda) (w 0x5dc0b9423382ba 0x1fd61a983f28fe7 0xa023fbc1c103e5 0x4c40fa47f98492))) (q (q (w 0x83410785b28ff7 0x180c10786068ffb 0x200609981f48fff 0x1472401c21109d9) (w 0xc8414c480587be 0x14840e18234900f 0x94c28e42358a4a 0x10ce21e84329013)) (q (w 0xda2405c2d1060d 0xfec2f1436989a6 0x101c2f4480d87f2 0xb44406c80d0d12) (w 0x934140480f8e8e 0x20460b68198849b 0x169a409c1a70959 0x177a40ac59507f6)))) (q (q (q (w 0xfec2ed4817841e 0x70c26048198c5e 0x2dc1a483d08983 0x2076099818e9037) (w 0xde240fc07703e5 0x1762410c3a1010a 0xf32411c61107f6 0xfec2f84825816e)) (q (w 0x58411a48278d82 0x662414c6c50c96 0x662415c17902fe 0x58423f482d8292) (w 0x20c61a083c8905f 0x1db22aec56d0ab9 0xb441e8476d87c2 0x20d622f84ee9067))) (q (q (w 0x1c2241bc7f90485 0xaec0ad47098a4a 0x1941e74839857a 0x19ba41ec3c91077) (w 0xe4c14c483f8422 0x21061bf837b0546 0xdfc1bd82b90559 0x197420385de9087)) (q (w 0x211e1fd85de908b 0xe64424c2a306f9 0x21361a383d09097 0x50a427c4950959) (w 0xaa418347198e32 0x197418f877290a3 0x214e1f182988ee7 0xf2242ac3e10791))))) (q (q (q (q (w 0x94c2df485787c6 0x216e23084ea90b3 0x198442ec4010bbd 0xbbc3b9885510bf) (w 0x21861ac82988ee7 0x1d4e172875306f6 0x1dcc423c8470cc5 0x215442b82988ee7)) (q (w 0x177c15184010cc2 0x1dcc42386650602 0x217a3b9c8450ef2 0x1dce3b987790692) (w 0xf3442ac05d06f5 0xa641c983e110c7 0x198c33083490596 0xa8c2ef83fb0802))) (q (q (w 0x21143b987790cca 0x219615c837a908b 0x19741c982cb0531 0x177c1fd84070cc6) (w 0x1de4332834906ee 0x1dce42f88450ee6 0xd241bb8399108d 0x1de43b9885d0cc2)) (q (w 0x1741e64773908a 0x21161bf865e8ef3 0x211e1c983990531 0xa6242ec06506f5) (w 0x134c25d43ab8756 0x219e091822890bf 0x1462434c2df0799 0xd4c14c486b8926)))) (q (q (q (w 0x21be1f0885290db 0x112a438c2430c81 0xbec1bb48738266 0x21de23084aa90eb) (w 0x147a43cc42508f5 0x1254254487b8a42 0x21fe0a0845890fb 0xc0218fc31f0ee1)) (q (w 0x52c0a14771864a 0x220e38c82049103 0x138a439c46110e5 0x754102488583d2) (w 0x22260ea8246910f 0x14723b5c76b0241 0x100c306488b89a2 0x222c266488d8c16))) (q (q (w 0x18341fe860e911f 0x224e1ec851e9123 0x1842218c43d0861 0xdea44ac60b07f2) (w 0xd742644897868e 0x226e1a083cd1133 0xc7c44ec2d10601 0x10bc30b829f0c16)) (q (w 0x104a44fc29b0c2a 0xdfa450c5210712 0x14cc090486590ca 0x36a0eec1dd0972) (w 0xd6c27144b98a42 0x36a299c4cd06f6 0xf42451c84d014a 0x1e406d486990d2))))))) (q (q (q (q (q (q (w 0x75426748a5880a 0x22a622a8432914f 0x149a0e4c1c90401 0xcdc1de48ab87ea) (w 0x22be16a83c8915b 0x91a458c7110a4d 0xc4417a48b38912 0x13fc24a847a916b)) (q (w 0x22e615e800a916f 0x22ee056827301b5 0x22f61d683a70531 0x9021d2c3a50755) (w 0x3721d5c1e303d2 0x29c06d48bf804a 0x39c2c9427384e6 0x2c02948c18ade))) (q (q (w 0x230e154837e8017 0xefe28083d5077d 0x149a416c82d0339 0xb2c38248c58a0e) (w 0x23260ea84ca918f 0x1364097849b08e5 0x1fdc26648cb89ba 0x233618482f28fef)) (q (w 0xdba467c02501bd 0x3c445248d180fe 0x23561eb841291a7 0x235e13b807f01b5) (w 0x149c46cc5010c41 0x4f4235845891b7 0x237e187841691bb 0x104a470c3d50825)))) (q (q (q (w 0x5240a148e387a6 0x92406885b891cb 0x239e28c851b07b2 0x104a474c3d50a31) (w 0x22ec30248eb87be 0x29445248bb8bb2 0x1344474862091db 0x156414848ef91b2)) (q (w 0x23c628185268ab3 0x1842479c8d10bb1 0x3c445d48f591de 0xdea45dc5d90802) (w 0x23e61ad88f78112 0x186c47dc4610891 0x23fe043859691fb 0x23e647c81d70999))) (q (q (w 0x1334480c05f06f5 0x23a2481c4d9072a 0x188428084d10926 0x241e2128448920b) (w 0x128c230817d0922 0x184429689098c36 0xd6c1bb829b120a 0x241630b82970c2a)) (q (w 0x207a47ec8fd0c2d 0x424140481f84ee 0x18141378607049e 0x165c108862103b2) (w 0x24142668603072e 0x187c48284cd1202 0x23e630788f91206 0xddc14d852d11f9))))) (q (q (q (q (w 0x109447c8611108e 0x240c30f89050992 0x23e630782970c2a 0x1fc30380f701bd) (w 0x183400e87ab0bb2 0x14ac30881d70c06 0xabc18384d9099a 0x18841ea84109207)) (q (w 0x242e3ea861a920b 0xc043e183091209 0x242a482c903055e 0x187c48286110ee2) (w 0xabc18083091206 0x185c24988f91122 0xffc45847718c1e 0x23e631085010c0e))) (q (q (w 0x165c47c81d51175 0xd6c1cb8611099a 0xdfc1bb8075108e 0x149a45dc2970c2a) (w 0x1d2429349038a02 0x143c1ff89058c0e 0x242e47c81d50c0a 0x1332486c52b0c21)) (q (w 0x2412487c4d91216 0x188428088f903aa 0x124c1ff88ef099a 0xa5c30a890891df) (w 0x184430f829f0a5a 0x22ec306890f11de 0x183c3b8860b055a 0x9dc29347718c2e)))) (q (q (q (w 0xd7403184cc9177 0x1dc41e883c911df 0x180c13785268ee3 0x9be0ec81d70c0a) (w 0x241631088f98a02 0x2412473c50111cd 0x133c30789059122 0x18c1e649098906)) (q (w 0xd744808909121f 0x120c26484cf06b6 0x2ac11847718ee2 0x424209490984a6) (w 0x244e18484109223 0x187a458c8b10c0d 0xa6c224491591f6 0x140426888e8922f))) (q (q (w 0x2466478860491d3 0x176248dc38b1005 0x90430248bb9176 0x232c38d8458923b) (w 0x23d238dc42f0246 0x183c38d84a30a5a 0x133c30a82970926 0x1c6e3b8842f0992)) (q (w 0x1c6c465c0631135 0x1c6e3b8842f099e 0x1462156c2ad06ed 0x1c44303477189a2) (w 0x247e157830091eb 0x133247cc3f511f1 0x140424988f90ee2 0x5ba3b8c62107aa)))))) (q (q (q (q (q (w 0x14ac48a48f983b2 0x23e42488915884a 0x133a490c6170c36 0xc0414d8921122a) (w 0x182a48ac6170c36 0x1dc430889151216 0xb8424c82e7093a 0x242e38d86150532)) (q (w 0x494458814303fd 0x1334295874f09c6 0x245430583ff1216 0x126424e82e705c2) (w 0x1c6c14c86210a02 0x1dc63b886110c2a 0x50e0ff81250285 0xb843b883c90c1d))) (q (q (w 0x185438d829905d2 0x133c47c84908ee3 0xb8424e8771085e 0x1c6e30a871b0532) (w 0x181c133824f045d 0x754248860502ba 0x131e38d81c1098e 0x24723b8c0ad0779)) (q (w 0x121428f8249049e 0x131c30388e90996 0x188428083d51162 0x121630883f50926) (w 0x29405e80cf0b71 0xdaa05ec0e30492 0x7543a444c7853e 0x23a61fa83ba9163)))) (q (q (q (w 0xb8447cc3450531 0x1216242871b0c2a 0x1214485c34d0c1d 0x245629584858e36) (w 0x154248ec1150b2d 0x154614885650ada 0x4542ba83150951 0xe041c584230b2e)) (q (w 0x247c305888d098e 0xba4173834b0c1a 0x1c6c19a849305c2 0x187c30d8461090a) (w 0x1c6a48ac617122a 0x14b430a891511f2 0x4542ba4485890a 0x24863e18412922b))) (q (q (w 0x802491c3110821 0x4f422c492580c2 0x154c148492788de 0x24a615584568aa7) (w 0x1c9622b872508b9 0x188426584d111cd 0xbac032806700b6 0x124c30a829905d2)) (q (w 0xd14242842f0e36 0x121638d890b0e36 0x1c6e28083d511d1 0x22426684f306f5) (w 0xfd448148e783ae 0x239c47a862111d3 0x228c03b85969217 0x3ac1d1860311ea))))) (q (q (q (q (w 0x1764411837b11ce 0xfa42dc840900ba 0x183c43482cf0792 0x243430a82991216) (w 0x239e166891e9147 0x215a485c299063e 0x24ae3078857859e 0xfdc496c7ab0a4d)) (q (w 0x1812497c5010c1a 0x1eac2938503016e 0xa64434860d07ee 0x228c497860f0c2a) (w 0x802451c621121a 0x75426680890e9e 0x21c1da479f8f3e 0x180c48b837706fe))) (q (q (w 0x11841fa85011176 0x122c21286110c3e 0x121430a8299059a 0x133409484e29177) (w 0x21a405b806302de 0xb3424788bb0c1e 0x22ee30a8299090a 0xf222abc5570521)) (q (w 0xf4c1ea860f059e 0x225415683811246 0x185c30888bb0c16 0x228c30d86150532) (w 0x243610c85969177 0x24be28084010a4d 0x24ba48bc425122d 0x1e7c301493184ee)))) (q (q (q (w 0x1e7e30a85d91262 0x132426781e309c5 0x23f647e861e9263 0x24ac2ec879f125d) (w 0x228c30a82991176 0xb34489891e8f3f 0x1f0c1ea89230c16 0x112245dc60d07fa)) (q (w 0x1844485860b053e 0x187c23082991176 0x24c421286170c36 0x1e7c30686151146) (w 0x22343e189229177 0xf8c48f86110c16 0xb3c1e483d305ca 0xa643cf88bb0c1e))) (q (q (w 0x1e7e451861b0c2a 0x228e10c80fb0501 0x138a3cfc79f0c41 0x754266874f0286) (w 0x242e294879e9177 0x1d22489c0f70bb1 0x181c45587111176 0x185448585010c22)) (q (w 0x22ae310879f0a5a 0x1740b781290a65 0x21a429480b700c6 0xb3c3cf8485091e) (w 0x22ac30786150532 0x247c44689208a67 0x184430381030a66 0xfa417283e30b72)))))))) (q (q (q (q (q (q (q (w 0x14a416783c907a6 0xa643cf88ab0c1e 0xe5448045338c2a 0x22ae45888f48f3f) (w 0x13343cf83b71209 0x2462458c53309b2 0x22ee24783d1047a 0xb44305829f0ded)) (q (w 0x22ac31088bb058e 0x18341fb84d9099a 0x184430d86070f3e 0x22c4307852b0a52) (w 0x13642668617090a 0x125c254479f8a66 0x22ae0398362892f 0x225444683930559))) (q (q (w 0x1d240ea8710912b 0x1d26169848a8e23 0x22c631085011259 0x104c1df80bd0a39) (w 0x23fa05ec3d50a02 0x22ee30387ff0432 0x149c28181d90c09 0x1884303871111eb)) (q (w 0x245421148ff899a 0xa02482c309062a 0x44c10c87a90f56 0x108c2ba859701c6) (w 0xbcc1848315120a 0xa7c296861b0c0e 0x1cd425a49058c2e 0x48c0bf80f708e2)))) (q (q (q (w 0x90405a82650bb2 0x133c28184890c0a 0x121430a88f50a4e 0x181c3d586210f3e) (w 0x1bdc30d88b10c1e 0xa7c48286110f86 0xf3439082c70c16 0x23fc26e835d0792)) (q (w 0x185c3cf861f0a66 0x1cd630688b10c1e 0x14cc39a835b11fd 0xd7439082ac8e6b) (w 0x183c39a88ff06b6 0x184239ac5331162 0x22441fb872107c2 0x17c42048b18c1a))) (q (q (w 0x225445882970c2a 0x133c230891691eb 0xe4c47a861b06ee 0x225445888230a5a) (w 0x1e7c30f85330e6a 0xf8439045338c2e 0x48c239887e8e6b 0x13640ec816f03ae)) (q (w 0x5ba3cfc4cf0992 0x1e7a44ac23702f2 0x24c23cfc6150a5a 0x10bc30a879f0a56) (w 0x1e7e24285330f32 0xb4c458c8cb099d 0x1f0c05e48cb852e 0x2f61fa84c909a2))))) (q (q (q (q (w 0x2f447ac2a906ed 0x188446582d10c1e 0xd6c1b0835d09b2 0x10bc24582c70992) (w 0x1e7c3088533090a 0x1c9414d86f6817b 0x232e305861b0c2a 0x13cc27889011251)) (q (w 0x232e26784c91196 0xb3446585291261 0x1e7c30880bd0532 0x10bc24582c70c2a) (w 0xa0205ec4850a66 0x83414245338432 0x232e169848e8f3f 0x183c28088910a4d))) (q (q (w 0x138247fc7ab0c42 0x110c26f44e18886 0x1d3e221874e89bf 0x11ca271c44309c5) (w 0x11042514473887e 0x127e220849e8947 0x2212238c43f08e1 0x46c0b1488586ba)) (q (w 0x946281825082c7 0x592164c28b0591 0x4740e2411b8236 0x46608c813682cb) (w 0xa8209bc28d0671 0x47c21541c58512 0xce608f84288543 0x1ef2214c11f0859)))) (q (q (q (w 0xfd41df442b810a 0x10b6133874c877f 0x7723a6c5030f95 0x9dc0f941dd8876) (w 0xfde1fb836e8877 0x23823dec407117d 0xfd41de47cb87ea 0x14d629a800087eb)) (q (w 0x229bc5370001 0x14fc09040018a62 0x4862a181208a63 0x1592148c5550521) (w 0x15b42a3453f8ada 0x62b580008a87 0xa422a3c56b0aa5 0x158c29a42918ad2))) (q (q (w 0x154e2b185568a6b 0x14da2a4c54f0a91 0xa3c15045378a9e 0xce614783388543) (w 0xa82214c28f0851 0x10dc19c42a1886e 0x10a621b84288673 0x221221ac43d0869)) (q (w 0x101446b44378886 0x9c6138874c8a9f 0x7722aac3f91169 0x101446841dd823a) (w 0xcf41a088fe8aaf 0x158e30a80bd0532 0x1596184832d0df9 0x15a647f834b0179)))))) (q (q (q (q (q (w 0x1094296852b11f9 0x122c44f82cf0916 0x15a41a382cf0c1a 0x158c14b80bd090a) (w 0x15a603282428ac7 0x138c09481e902de 0xa5c29580670996 0x1e6405e861511f2)) (q (w 0x158e2b18485085e 0x22443a588bb09d5 0x134438884610a4e 0x1324303861b0c3e) (w 0x10c4296852b099e 0x142c30a82990c2e 0x15ae2b186190c1e 0xd54448826f0995))) (q (q (w 0x183c285856b067a 0xa642b186190862 0xd04458426f8c2a 0x10c430a829904de) (w 0x119c3b5426f8ac6 0x184441446588ca 0x90c0bc81708ad7 0x1c46032856d848e)) (q (w 0x15323a5c24f0ec5 0xd2c44845358a6a 0x14ac49887ab0a4e 0x10c430a860f0a16) (w 0x9bc14b85630c32 0x1d36165891e8a9b 0x1eac3a6888d0a4d 0x187c27f83470aca)))) (q (q (q (w 0x14ac31089310c36 0x9bc14b854d0a5a 0x186430b84310c2a 0xd4c44c426f8ac6) (w 0x132c1aa84ce8a9b 0x10ee03f843a8acb 0x183a3b1c2d70601 0x22341ff833d115e)) (q (w 0xcf4448476b8c16 0x1ea428f48858682 0x125427f83d307d6 0x109445b451f8c42) (w 0x226612b85389123 0x186431084ff1259 0x1bd43d48282913f 0x227e2b1889e9163))) (q (q (w 0x147e30c851f0ed5 0x147c3ce839311e9 0x181c30d889f110a 0xa6413785630a5a) (w 0x94c449426f8c2a 0x158e38884cc8a3f 0x1c4e2cb86f50e25 0x22923b5c3350999)) (q (w 0x1fc06f488581de 0x229627f85269127 0x176245ac34b06fd 0xf2245dc60f0802) (w 0x223644682cb069a 0xd1c1e482cb0f41 0x227c45d83e3111a 0x109c25d426f84de))))) (q (q (q (q (w 0x223628388ac8f43 0x147244fc4250975 0x22fe1ec88ad84b2 0x181a468c4d30a0e) (w 0x128a389c1110e26 0x23f624888e182fa 0x131c30b48ff8916 0x241616883ce898f)) (q (w 0xdaa485c4d30e1d 0x14142934915866a 0x18743d28620922f 0x248628485269233) (w 0x37a495c1050509 0xb4447f493380f2 0x24d603a80da91ff 0x24de05483d90779))) (q (q (w 0x1c4a2b5c0670ad5 0xeea389c11301c6 0x1841bb49398a0e 0x80249ec37d1277) (w 0x10bc498493f8436 0x250e217848a9283 0x1c3209bc13706d5 0xa424a2c48508d2)) (q (w 0xcd42b080bd0562 0x1824309836b026e 0xd0405e41378c3a 0xf32148c6150532) (w 0xb3c24542b18166 0x4416445618932 0x218a008c2f705e6 0xb3c14842f3868e)))) (q (q (q (w 0x252614d8914928f 0x18544a082950179 0x1f8626987e09297 0x128a0adc00502b5) (w 0x1244242817d0526 0x133a4a6c42f1286 0x243c267494f83b2 0x254648c834d085e)) (q (w 0x25244a189451299 0x1f0c306894b0786 0x117415d8458928b 0x24644a289509293) (w 0x252e1888416928b 0x18824a8c2070501 0x25144a9c61909fe 0x140c31049458a4e))) (q (q (w 0x138a4abc60512ab 0x12241d580bd052a 0x75445384cd0862 0x256446b860292b3) (w 0x2d42dc85d901d6 0x255c1e683c9014a 0x149c3068919128a 0x10dc05a824291af)) (q (w 0xa4c14a84cd07e6 0x186430280bd03aa 0x102431084ff0a06 0x180c14f88f292af) (w 0x1f0c4a2861712ae 0x149c46b89190c1a 0x23ce0f484e291af 0x185c14f891511ad))))))) (q (q (q (q (q (q (w 0x1f0e3e1860d128a 0x1f0c46bc8d90c1d 0xd2441247c38a4e 0x1874284860511b3) (w 0xdfa4a2c7c30a4e 0x186405e82b900ba 0x24d41bf49578a1a 0x29417980bd0572)) (q (w 0x176405a85b901d6 0x18144a98347079a 0xd1c17983cd12ae 0x24d63e18527128a) (w 0x12244a2c1d9048d 0xfcc05a884d12a7 0x2f414982951262 0x185431084ff0c32))) (q (q (w 0x181448c83470812 0x1f0c293893512aa 0x132a3e1c52711ae 0x1ac03448d7839e) (w 0xb3c41d8856926b 0x85c216495587c6 0x129c2754957835a 0x1f0c2968610894f)) (q (w 0x1c46033871092b3 0x228a458c8b10c0d 0x22c23d4c5b90f52 0x15d42dc860701fe) (w 0x15d43d4891c8aeb 0x125430c45758c0e 0x22c638686169147 0x185c256870d1145)))) (q (q (q (w 0xb0415b86fd0dea 0x1bd613783090662 0x15d237ec16b0945 0xe0427745758e26) (w 0x2502389c3ad121a 0x185614a8615069a 0x118438986f50845 0x9bc30f86150c2e)) (q (w 0x18644ac86070c36 0x183c27e861d09fe 0x184429386210a02 0x1f043ff426f8f86) (w 0x3a42ec4615840e 0x1ea42cb86150f92 0x181c1f285b90c42 0x124437e848a8b73))) (q (q (w 0x187c2dc826e8c2b 0x140c30285010c1e 0x1f0c30886210a4e 0xc36186849684df) (w 0x1f0c30885750c3d 0x9be13789590c36 0xf3a24bc34b06ed 0x7540ff4575858e)) (q (w 0x28402a80a28b73 0xfa41f382988c3f 0x124417488e08deb 0xc4420a46fd8916) (w 0x442ae854a8e27 0x1576294861a8a97 0x122a3d4c3510e51 0xe5414c47c38932))))) (q (q (q (q (w 0x11b422b47ff873e 0x115c15c89289147 0xebc1d4829891c3 0xd6417286f88753) (w 0x243603c83f68df3 0x138248ec1d30409 0xdcc05e44e183d2 0x1c3421782b911c2)) (q (w 0x2f415d83769253 0x251c4a64959868e 0xd34267494788da 0xf224adc1d7129b) (w 0xa824aec2e905c2 0xb9414c45518aa2 0x25860ea824292bf 0x18624b1c05d0401))) (q (q (w 0xe7c05e8965914a 0x240c307826f068e 0x250c26349679232 0x12141488335059e) (w 0xb144b2860f017a 0x183448c89030702 0x24342ec429192ce 0xe0405e83af0b2e)) (q (w 0xa7c1c08611122a 0x9bc14889290c2e 0x259c30682ef1232 0x136c0e784cc817b) (w 0x188405e89648523 0xa6c14f88b0817b 0x157c1c28546875f 0x11d41d78011026e)))) (q (q (q (w 0x4625b86090c26 0xebc008840d026d 0xc342a54011896e 0xa7c49183850706) (w 0x129418889470c2e 0x117c31086090c26 0x186430789590c1a 0x4dc28984a8826f)) (q (w 0x117c294861b0622 0x133a09bc62109fe 0x244c20a430d92a6 0x157430886070622) (w 0xf6c008438384de 0xf4c179860d07ba 0x13fc30c860f0706 0x236c29381370c42))) (q (q (w 0x24641378611017a 0x2f603384ca8023 0x14fc29841378992 0x14ac00843838852) (w 0x1bf441e401184de 0xe16154845684df 0x247a1d7c33706d5 0x1c82206c3010572)) (q (w 0xb2c41e448586a2 0x144e0be816e898f 0x151e1ae83550e41 0x9ba2a5c2a91279) (w 0x7a4121455d85a2 0x181e37a83ce8b2f 0x1f0a242c3590909 0x20ec3904611859a)))))) (q (q (q (q (q (w 0x1bc034461385a2 0x185e269878680df 0x14e230cc2fb0791 0x218230dc1ab035a) (w 0xd341e8478785be 0x20ee48784cc8f87 0x23da458c2230e59 0x136426448db8696)) (q (w 0xf42486c33d11ef 0xb44487c34d016e 0x140c28086050c1e 0x182c48c86210a4e) (w 0x4631089650022 0xc02302c2cd0e09 0xb34180460b86e6 0x188618d88068c1f))) (q (q (w 0x1d8a382c29311cd 0x1332403c2930546 0x1d3c10048e789a2 0x21b2489c1d5099a) (w 0xd341e6486d85be 0x23d248cc0b3122b 0x174461492380c2 0xb14392492980ca)) (q (w 0xa94451494788ae 0x254e17382989147 0x125a4acc33706d9 0x76412144978546) (w 0x259e152843292cb 0xdda4b4c2a30de5 0xcdc49c496b8546 0x25b6212844a9273)))) (q (q (q (w 0x11ca4b7c15d08f9 0x1c924b8c2c502aa 0x4a42514973885e 0xb4431b497589c6) (w 0x25de28084ff0c5a 0x6324bcc0f70bb5 0xe741be497b82ba 0x25fe135852692fb)) (q (w 0x18f24c0c16d1289 0x234431649838432 0x261e0b68246930b 0xa0a4c4c42f0921) (w 0xa1a4c5c259035e 0x140c3114287835e 0x1fbe27f87ee931b 0xa024c7c1a70505))) (q (q (w 0x14c24c8c21304aa 0xa624c9c1a10346 0x1c1a4cac3ed07d6 0x7841234707859a) (w 0x18cc0974997848a 0x266e29686389333 0xd641ad83511075 0xd2c46147638ec6)) (q (w 0xec61da83b1010a 0xec43b1c2970ec5 0xd6c1a884c88763 0x26760b682449077) (w 0x6724cfc42f1075 0x1bf24d0c82d028a 0x214a4d1c7210ac2 0x1fcc0ce485386b2))))) (q (q (q (q (w 0x6e40cd47f38336 0x269e09d8458934b 0xb4a16ec2dd05ad 0x12444d4c48d05c2) (w 0x26b605880ce9357 0x13402781531171 0x26be01b819a9173 0x23f24d8c14f0289)) (q (w 0xa6247ec943085e 0x10bc4cf88e1058a 0x26ce0ec894c91c3 0x26d60e784db0995) (w 0x3724dbc13b032d 0xf424dcc0a90802 0x149414049bb80ba 0x1e141d185a6937b))) (q (q (w 0x149411849bf841a 0x223c36249c18a42 0x1b2412989c10386 0x1484165883d07a6) (w 0x20341a48063014a 0x192c05985c90f1e 0x672447c747016e 0x113c0ae88230262)) (q (w 0x1b143db82351052 0x20f441384cd05fe 0xa641ac848506b6 0x29435e864b111e) (w 0x1ecc1bd8063016e 0xdfc151829b1252 0x20343a3834900ba 0x208a11ac8190f1e)))) (q (q (q (w 0x113c09881330fe6 0x1741bf829b05fe 0x1d1c1e3880d0f1e 0x8ac4078827084e) (w 0x20a441285dc9053 0xfec3a383c7078a 0x132426887de9053 0x111421888290bea)) (q (w 0x1ffc2fb83c7101e 0x203416583a1102a 0xfec35e878f0e8e 0xf1c49485ee878f) (w 0xf1e1fd880d0f1e 0x1f7e40689290f1d 0x18661bf87530c31 0x1d1c14c833b1376))) (q (q (w 0x1d4e35e878f101a 0xbec1bb86f90ef1 0xcec40686190ea6 0x1d1c3c786bd0532) (w 0xc76406831d0646 0x12a230cc05d0795 0x118425f870f0816 0xf243a3440b8bee)) (q (w 0x5860b0847c8953 0x123a3a9c3d10e8d 0x9c441382338466 0xf241ac829905d2) (w 0xdec2ee85b704a6 0x29402e80b70166 0xdc41185f90ea6 0xd2418083030546))))))))) (q (q (q (q (q (q (q (q (w 0x1d1c35e85210a4a 0x9c63c7831d101a 0x1d4e25f87d90ee5 0x1de63ff85f50bf2) (w 0x2cc1bd84cf0b6e 0xd242f4805d00c6 0xc1440782a90862 0x1e3c18e86bd0596)) (q (w 0x1f66406874704e2 0x1bd42db85290ea5 0x226c2fa85e9079a 0x203c21882cb0532) (w 0xa8c3ec85f90552 0x9c418e8349060a 0x1af43a3878f101a 0x1f661ac83cc8ea7))) (q (q (w 0x223e16588298532 0x504266812509c5 0x270622b845b086a 0xb144e088010f65) (w 0x203c292888f052a 0x17403a80371046 0x1ffc2fb821100be 0xb2c410881506ee)) (q (w 0xdfc04488190d7a 0x1e3c1a4875305fe 0x1d4e406874704e2 0x1e3a400c131031d) (w 0xf1c40c88218112 0xf1e3c7837706fe 0x133c3ff840b0be9 0x125402e806306f6)))) (q (q (q (w 0x22da205c3490bf2 0xa64205889b0f6e 0xaa415187b30862 0xb1c2f4878f0d7a) (w 0x17e440687470596 0x203c41387530be6 0x133c2fa440b84e2 0x1ffc02f85f71216)) (q (w 0xd241bb837f0702 0x1e3c35e84450862 0x203c40687470596 0x17e43a985f304e2) (w 0xb144e0488f8816 0x251c21a87630762 0xdfc3ff882100be 0xc1401b83490a96))) (q (q (w 0x1d1c406878f0d7a 0xec444787b28763 0x203c16587530816 0x1d1c406831d04e2) (w 0xc7612185dc84e3 0x1dcc1408249049e 0x41c2fc8525078e 0x1e3c1bb83a1102a)) (q (w 0x17a413885730d7a 0x2064108805f0602 0xe8440a837f1042 0x1e3c1bb87ff0bee) (w 0x1d1a083c80d0d7a 0xf1c1e643b18c32 0x1d1c08386f90762 0x1e3c1bb837f0bd2))))) (q (q (q (q (w 0x1be41d841078d7a 0xb2c205c3010763 0x1af41bb837f020e 0x41e3a3880d0f1e) (w 0x1f9414087231031 0x17cc29484bf0ee6 0x94c2fa87b70fde 0x2dc03185dd099e)) (q (w 0x10c441385f90a4a 0x16dc08083d3088a 0x203408382a30dea 0x17a435e87470f1e) (w 0x12a41e882710ae6 0x1e3c083874706ea 0xdd64dd837a8203 0x4063c787470202))) (q (q (w 0x21ec12482530639 0xc762fc85f3092a 0x14a425f88ad0ee5 0xdec2fa805f063a) (w 0x1bd41ac854d0b6e 0x17e429083d3078a 0xa642228431104e 0x40435e82a30596)) (q (w 0x20343c781070e8e 0xdec2b28778863b 0x2cc02e80630b6e 0x10c42f4831d079a) (w 0xa8c1658299088a 0x41c3a381010d7a 0x12ea080c80d0f1e 0xc841804107897e)))) (q (q (q (w 0x14842948106863b 0xd1c3db85f5066a 0x4063c787470202 0x1dcc083c1af109d) (w 0x9c42b985e9062e 0x40441385f30bf2 0x1d1c1a4878e8203 0x227437c837684e3)) (q (w 0x257411943218e42 0x17741ac82530532 0x16dc02e80b706f6 0x29419082a30dea) (w 0x203c138872107a2 0x148429285f90202 0x1d1c406878f0d7a 0x8ce0ae84808203))) (q (q (w 0x1ffc2fb84bf09d1 0x115c22f893d0702 0xaa435e85f5086a 0x203c3c781010bde) (w 0x9c640687470596 0x84416287fb08b5 0x20541ac88190532 0xf3403a88210bee)) (q (w 0x230c1e387ff0742 0xb2c13883470de6 0x17a43a386bd0a4a 0x203408085ef0552) (w 0xd241e542718f1e 0x1d1c35e893d0df2 0x20343c782a90ede 0x4042f782710fbe)))))) (q (q (q (q (q (w 0x9c63fd845c8203 0x84413887f70869 0xd6c1ca88150d8e 0x1d41908525072e) (w 0xaa447a88211032 0x1af43a3810107f6 0x9c6406878f1186 0x13443ff88030d8d)) (q (w 0xe0442684cd0596 0x17c49488211032 0xfec47a8085102a 0x230c35e87470202) (w 0x1dba1cac80d0f1e 0xb1414c82cb0762 0x9c41ca843508ae 0xaa446188f50642))) (q (q (w 0x1d1c406878f0d7a 0xddc205837e84e3 0xe5635e880d0f1e 0xfec36383811069) (w 0x209432543b18202 0x1d429281f30386 0x20643ff86c70422 0xe8440a837f1042)) (q (w 0x1d1c40683950596 0xd6408083fb0d7a 0xfec362878f06ee 0x242c36143c78202) (w 0x64c36484a1096a 0x192c121824702f2 0x7cc09981c31046 0x1ca402e805f03ea)))) (q (q (q (w 0x1b141d883c70e56 0xc8413887b30a4a 0x1b1c10880750702 0xdfc41088190ffe) (w 0xe5416583a1102a 0x1e3c1bb8747101a 0x7ce08083fb0d7a 0x10c40f9805f099d)) (q (w 0x1e3c35e832106fe 0x7ce1388747101a 0x192c26682531115 0x1bd42e480b700c6) (w 0x21a41e486c907a6 0xfec35e85210596 0x20340f982a30202 0x2132190c7470f1e))) (q (q (w 0x203c242839590aa 0xa8c19082990e8e 0x1af43c7880d03e6 0x20ec48085648763) (w 0xa641d88431078f 0xa8c13886bd0642 0xc863c7880d03e6 0x17c03187d906f5)) (q (w 0x148429287d08763 0x4041fd86c90d8a 0xb1c11982471032 0x172402e882107a2) (w 0x14841ac83e706f6 0x1edc413810107f6 0xec413887b30642 0x8d2119c78f0e8e))))) (q (q (q (q (w 0x8cc1e6805d0e7e 0xfec14d87470762 0x1ecc19087b70202 0x8ce3c781f304e2) (w 0x8cc407848506e9 0x8ce406878f0e8e 0x1cfa1bac2cb1345 0x10cc1ba87b70536)) (q (w 0x18c13887b30642 0xb2c1e8805d046a 0x7cc15182330532 0x203408083fb0d7a) (w 0x1d1c1a4878f0e8e 0x78413241018f1e 0x257a119c17f03e7 0xadc1e883cf06a6))) (q (q (w 0x9c616e8304846b 0xb7618287a906f9 0x133a190c3491085 0xae44144375868e) (w 0xec61bf837b10d2 0x80a1e5c8691051 0x4c40fb440b827e 0xd6c27984e28953)) (q (w 0x11740a781408977 0x26fc31744e988ae 0x1244289848a8c33 0x1af6162845a8a27) (w 0x113a391c2bd0135 0x8d418147298536 0xa9c14c4235860e 0x1cfe15484e88e57)))) (q (q (q (w 0x1e7a3a3c425089d 0xe143654753834e 0x230a3b1c43d087e 0xb76154885105ba) (w 0x128a3bcc1330899 0xa9c1e5478f830a 0x6323d4c37f06f6 0x25ec24747b3834e)) (q (w 0x1f461c0837c8f6f 0x7fa0e1c1c306d1 0x1f7e10187d980be 0x13323f2c1330d7d) (w 0x1ec3f847f780c2 0x1af615286bc8fe3 0x4023d0c5210f41 0xae4157480d8a5a))) (q (q (w 0x12341708490901f 0x9c01a8572902b 0x206601a80de804f 0x1eea3f2c7e50c5d) (w 0x3d42bd4821834e 0x123207ac6630bbe 0x1e3c12248238936 0x177a3c7c815091a)) (q (w 0x176a413c65d006a 0xcdc1fa47678ece 0x17b43c5812e87eb 0x1d04136878c9053) (w 0x232c17e84228e83 0xa5c1ad835d0f2e 0x229c48984cd0862 0xbf430b85f485fb))))))) (q (q (q (q (q (q (w 0x17743a087ab0a5e 0xbf62fc85f70efa 0xe041c3837b0bc9 0x13b447385f48f1b) (w 0xa1c2b947978f8e 0x17cc17e80e3022a 0x1e5c3c685e90a5a 0x2dc03285e707b2)) (q (w 0x4fc0fe81f9048e 0x6142fc85b7032e 0x924415825d02f2 0x1eac1038829025e) (w 0x1df42ee821f0436 0x17b43a082230bee 0x5fc3c542878bbe 0x86c3d58287025e))) (q (q (w 0x1df42ee8741043e 0x17b409742878bda 0x1e361ec87ee85fb 0x4ba3cbc53f0851) (w 0x20d6332882982ce 0x1eac10d821f0a8a 0x9b43a0877d0c82 0x19940974851850e)) (q (w 0x232e1ec8518911f 0x113c19b829b1089 0x9b42928523126e 0x109c05b80650cc2) (w 0x1d3a422c26d0cce 0x19b4473c4cb0aca 0x19c423a8431108a 0x222a422c24704da)))) (q (q (q (w 0x1984266891387b2 0x123421980b700ca 0x7e412388450cd2 0x148c098813f03fa) (w 0x16fc0cb826d0ce2 0x9240bf825d030a 0x190441a888f10a2 0x88c10f828704da)) (q (w 0x1df43d587410436 0x21161ef8616850f 0x5140cb48518b7e 0x24a62968662828b) (w 0x21c60ef81e510e1 0x185a4aec9490555 0x10bc22e495f87b2 0x199c14f865e92f7))) (q (q (w 0x26ee0f282409347 0x26fe0a8814b032d 0x9121fac52307e9 0x26ea4e0c1671056) (w 0xf5c2ea49bb83be 0x193409749c387aa 0xf5e1eb83f4938b 0xa8629c85670541)) (q (w 0x23521fac34b1085 0x21a416a48d58a4a 0xcfc14c42d587a2 0x171c1ef86ba938f) (w 0x272620989c39386 0x18324e5c38109d9 0x17c24e6c62b04ea 0x17402f89870fde))))) (q (q (q (q (w 0x27460a5819a939f 0x26aa4e9c0b10485 0x9a42df49ab82da 0x5b424849d58b76) (w 0x1dae268876a93af 0x2766149829507e1 0x13b23e2c9c30f89 0x19426649db897e)) (q (w 0x118422549dd92ca 0xcb4198829893bf 0x6dc0d982fc8663 0x133448985e693c3) (w 0x1942db85f9016e 0x904123824904ba 0x5a4411491383aa 0x21de0d3887693c7))) (q (q (w 0x24424f2c0070135 0xa62488c4090202 0x2d41e643338666 0xc6e18d860e93cf) (w 0x27a616282b90e19 0xbf44f5c13b0a25 0x132426784db03b2 0x1ecc2ec49ed885e)) (q (w 0x177c3a0813b003a 0x250c22c82e70606 0xb3423789270be6 0x136c14c82fd0c22) (w 0x2f421785ed09b2 0x2f60ae82a5085e 0x5f44a182cd11f1 0x2f615285ed017a)))) (q (q (q (w 0x17b405e881511f1 0x116205ec2a5085e 0xb9e4f682fd08de 0xa641668943093a) (w 0x2f426484d909b6 0x2f6152842f0bda 0x34428088cb0b6d 0x7a41a680650bce)) (q (w 0x16c09b84d109c6 0xba417585f91262 0xa5c16689430926 0x1162174c42f0bda) (w 0x76417e846b13d6 0x250c24888fd02fa 0x24242db42eb885e 0x5bc44a817b01a2))) (q (q (w 0x1d9c2ee85010382 0xbf423584b4893b 0x121c24e89e313c2 0x1274435848c893b) (w 0x140429685e907aa 0x61406885b6893b 0x124c251851f030e 0x21fa068c5f90a02)) (q (w 0x48c0b4818788e6 0x11640aa819a8a3f 0x147c17e816f0276 0x177424e80d10f32) (w 0xbec0ec81d700c6 0x179c2fc82eb05fe 0x1c8426884dd06c2 0x15342b283450992)))))) (q (q (q (q (q (w 0xa9405e82e90532 0x1c5205ec42f0bda 0x34605e85e307fe 0xaac06887a90bcd) (w 0xbf40b7813b1292 0x177405e842f0bda 0xb4c14b893081a3 0x21fc15d82ab0f52)) (q (w 0x1d9c068812302d2 0x7440eb806300be 0x2f421785ed00ce 0xd343a440d183b2) (w 0x133c1a582ab0526 0x2f4217848701a2 0xba61a682d281a3 0x2f42f682951262))) (q (q (w 0xbee21780d1102a 0x18c02f87a90555 0xa642b280bd0682 0x17b4068881505f6) (w 0x34440a82d3085e 0xbaa068c0bd085e 0x159419e84c909ba 0x802175c42f052e)) (q (w 0xbac49842fb91ce 0x34421785ed0696 0x176a068c0bd0556 0x16541c588030402) (w 0x19c030805b013e 0x4dc26889310e9e 0xae415382bd0bca 0x17b42fb80d1052a)))) (q (q (q (w 0x14a447e40d1885e 0x34405e829305d2 0xba605e834b0556 0x10bc4a1817d05cd) (w 0x1bdc2f442e781a2 0x17cc2f1829b0a56 0x205417382c70a52 0x136405e85ed0532)) (q (w 0x34621780d109b6 0x75c2ee876711e1 0x344153877703b2 0x2f421782e9099e) (w 0xa5c16940bd8bf2 0x10bc05e813681a3 0xb9e294878e817b 0xba624c84690531))) (q (q (w 0xba4239829311f9 0xd8626d813685d7 0xd8409b84dd05d5 0x17b40be848705fa) (w 0x1c34217845d029e 0x80427442eb817a 0x1374498806108d3 0x4dc0f181e70bda)) (q (w 0x126621780bd06c2 0xf542db8761019d 0xf041dd80ab07a6 0x1d9448d85950a06) (w 0xd2c03285e70bca 0x12640c4873b069a 0xcd403082010bb6 0x79c0f589310bf2))))) (q (q (q (q (w 0x134426e81e303d2 0x17b41b081370bee 0xbac4a182c7085e 0x138c27b84688157) (w 0xbf40b48355098a 0x184386814f0156 0x132c21780bd08ba 0x13a20f1c42f00ce)) (q (w 0x78c26741eb83ae 0x2ac17e816903d6 0x1c34217845d029e 0x62427440ab817a) (w 0xbf40e8856483c7 0x53c2f6882305d2 0x123405e870d08ba 0x25ca0f5c42f0156))) (q (q (w 0xa62175c29509b2 0x1324175893108da 0x2f438685ed00ce 0x7ac21780ab102a) (w 0xa64236897485d7 0x7ac17584cb0aca 0x1c34055848d102a 0x2ae2f6842f017a)) (q (w 0x149a05ec2d10605 0xdc18141eb8eee 0x140c2fc42eb864e 0x4a413143558bba) (w 0xe2c2cd426184c2 0xb0423942638cae 0xe1c1c585a686c3 0x16cc1c486c68777)))) (q (q (q (w 0xe442d143bb8776 0xeee1dd86a90d36 0x113614d81310899 0x11a62d883890d89) (w 0x17d224cc431099d 0x53c0cd449d8156 0x4ec097415582aa 0x1f12262c43d0862)) (q (w 0x17a226ec3d3079a 0x42e2c285730216 0x28a27bc16d0755 0xd4314458580e2) (w 0x1c561cc88528bb3 0x3d2270c35d09c1 0xff44ac40f58216 0x1d8620089368217))) (q (q (w 0xba23b3c4051125 0x14340b042e98882 0x12e629184b882c3 0x2232429c7b91261) (w 0x14143f0486b87fa 0x1d4e13487528fc3 0x23aa3d9c26b0f65 0xa4c3a6488d8206)) (q (w 0x636135818c8e9b 0x23c23cfc2690f3d 0x10e4232426784ce 0x119620289328873) (w 0x1cda449c40306d5 0x14043b0489584d6 0xebe1fe83ae8ec3 0x1c4a465c2770ecd)))))))) (q (q (q (q (q (q (q (w 0x7644ee471387f2 0x24261fc894a91f3 0x24e2299c1090a65 0xf1416b43fd87fa) (w 0x159427184ca9237 0x24c610387c8924f 0x8d2499c2ab0e19 0x114c4d8493785a2)) (q (w 0x23ae29288ea88a7 0x1642001c0030231 0x224a08cc6970626 0xa7c36e4893853e) (w 0x78410049398d2e 0x201629188049297 0x252622c894908e5 0x256636e84610de1))) (q (q (w 0x128a4d8c3d30c2d 0x11724eec48d102a 0x134c355495d92ba 0xb8425049e18d4e) (w 0x1286043820085c3 0x10c24f1c1d511cd 0x7542dc8927027a 0x2a41ec886a93d7)) (q (w 0x27b624a84aa90d7 0x1b4c36884d30da9 0x27c621e812e93df 0x1a4a4f9c1c7025d) (w 0x1b9a4fac58d062a 0x15124fbc6eb09a6 0x2d41e749f982da 0x91412e89f293f7)))) (q (q (q (w 0x75412049fd848e 0x2806058823e93ff 0x7fa501c3bb0825 0x17b417e89f3043a) (w 0x247402e823e940b 0x59c0cb817f03a6 0x8843e785f6940f 0x13343f484d105fa)) (q (w 0x224030805d0bca 0x59c3a081d5110e 0x81c3be85dd0f56 0x17e2504c2870b2a) (w 0x9241e683d30c2e 0xe2c08585e70486 0x18402e80750bca 0x16540e9891d0112))) (q (q (w 0x17743a085f5050e 0x282e2fb8a090efa 0x276e2fb820713b5 0xbf421881e70995) (w 0x7545048139027e 0x1eac0b3816d0e82 0x276a504c77d0bba 0x59c09c82fd043a)) (q (w 0x1eac3be85dd0e82 0xe04394837c941b 0x7f42f787b5141a 0x17740b68131027e) (w 0x1d0425b87ab0efa 0x2812506ca0b0e53 0x1ca45068a058442 0x17743d581670e82))))) (q (q (q (q (w 0x28142ee47298efa 0x59c3a08a0b0efa 0x28163d5877d0bba 0x8742fb838b13b5) (w 0x1d04502813905fa 0x1eac3be85dd02ce 0x1ca42f282870b2a 0xdfc15c88608e53)) (q (w 0x2d42db486186f6 0x1e3405b85e693b7 0x924123877d0bba 0x1df42ee825d0b6e) (w 0x1df42ee87ab02ce 0x123448984328f1b 0x65c09f81850a46 0x1df42ee816702fe))) (q (q (w 0x1e3429485f29227 0x65c0fc89130be2 0xbf4114816702fe 0xa1c3be85dd03ca) (w 0x7e4503478d8f56 0x1df42ee81670482 0x8120fcc78d0f56 0x1ca42fa491380ba)) (q (w 0x5b421889e30e53 0x28163d5877d0bba 0x2814489c13f1225 0x1df42ee82410486) (w 0xe2c0854a058f56 0xbf410e8a048217 0x17b43c681f913e6 0x1ca20fcc77d0bba)))) (q (q (q (w 0x7e42fc47299412 0x52c394819683f3 0x1d040fc87ab02a2 0x1ca607e88ea83f3) (w 0x8043c6c05d048d 0x7e43be85dd03a6 0x5fc0cb48eb8e82 0x27740c1848c940b)) (q (w 0x177411e8962940f 0x23ac3a081f90efa 0xb1c1e885e69413 0x28360e982429417) (w 0x28243be85dd0e82 0x42c50584809413 0x17c4475815d0a46 0x8ec2fa87ab02da))) (q (q (w 0x23ac3be85dd1412 0x17cc26e89ce8903 0x12042fb85290a56 0x5b43da823b0492) (w 0x1d403087c10b2a 0xbf42fc825b0402 0x7e411b81ff0272 0x23ac3d581670e82)) (q (w 0xbf63be85dd1412 0x802240c38b0f8d 0x4fc0ff47c78112 0x179417e85ef139f) (w 0x7e450482370f8e 0x177447587ab0e82 0x18424c42fd8efa 0x7542dc8201027e)))))) (q (q (q (q (q (w 0x17743d5816d05fa 0x23ac3a081f90efa 0xef43b5851c83f3 0xef648585f285fb) (w 0x17c23b5c29f0bc5 0x13fc055c5f50156 0x26fc4f847c789fa 0x165c46448eb9376)) (q (w 0x282629585b28b2f 0x1652505c52d0b5d 0xc02507c5a3080a 0x211c508c3770786) (w 0xf8414c8a0f0546 0x283e08083e30b52 0x284e2d284010b29 0x3fc4c54a0f941e))) (q (q (w 0x16d42c9859d0a4a 0xc9c2d783eb0ade 0x16a45078325063e 0x101c2ca498b8202) (w 0x262e4c58a0f8b42 0x4ba50ac6cd025d 0x4cc3144a178d16 0x14344174a198d1a)) (q (w 0x1fc03b85a29437 0xffc20085e2943b 0x177403c864687ff 0x1e43154a1f8b36) (w 0x1b6a50eca1d0b32 0x149a36dc63d0266 0xd1c1d84a218202 0xaec16286f28763)))) (q (q (q (w 0xadc15f86f29447 0x289e02f84cc944b 0xec4511829906ba 0x28a61a383cd10d2) (w 0x23c2515c40705f1 0xd417c4a2d8efa 0x1fc0fa4a2f853e 0x28ce28186c89463)) (q (w 0x229a51ac15d0315 0x243c1a682470912 0x13d44644a37816e 0x5ac4ff4a3993c6) (w 0x1fc609987f09477 0xc32502ca0511d5 0x76405b890f069a 0x1ab436286c1061b))) (q (q (w 0x1b2428084fd09fe 0x12d2519ca330c96 0x3bc1404a3d8652 0x281a520c20d147f) (w 0x58a258c48d0962 0x1df411782310026 0x75c3fb82008027 0x8be02f87f682c7)) (q (w 0x1eea3fbc0350d11 0x641f74a43806a 0x1c5a522c0cf0196 0x9b40fc4a478046) (w 0x292e13c81f89493 0xb0e16180490011 0x582526c151037d 0x3bc2f74161892a))))) (q (q (q (q (w 0x7542664a4f8b56 0x294e033890094a3 0x219a52ac29f05ed 0x50c49348678252) (w 0x122c351414391ce 0xb1c212849308ee 0x1a943a8865e88ef 0x4cc0c489cd0a52)) (q (w 0x135c27547518c56 0x10a42b3853911cf 0x278427549cd896e 0x1aa42ff869d139a) (w 0x264429c49cd8d56 0x146427e84290ace 0x12d446686848a33 0x14642498477147a))) (q (q (w 0x17fc34e85e501ee 0x1aac296869b101a 0x264421c44778cbe 0x11dc1c683dd081e) (w 0x1aa42ff867509ce 0x197c355852d0d36 0x13b2207c44708be 0x10a42b3853909ae)) (q (w 0x1dfc4e6840f0f4a 0x203435485ff0d3a 0x103e32f826b0d56 0x1a9c32381d50285) (w 0x50e35584fd0a06 0x6942c0840f0a4e 0x62413581a30342 0x197c4068445084a)))) (q (q (q (w 0x203429341a3833e 0x191c27b88d6881f 0x10e627e85030d4e 0x111e26984d70705) (w 0x92412789f90c8d 0x139e32f86ab08ef 0x1a9c32381d9124d 0x1aac27e85030872)) (q (w 0x183427bc40f0873 0x1a9421286a30346 0x1a920d1c65f1492 0x13de351842509ee) (w 0x9fc28cc51109d5 0x119c10b840f119b 0x1a9432f86ab0d52 0x95444c48d78346))) (q (q (w 0x1dfc2b3827f1133 0x1a7427e81430852 0x1aac22284250bfe 0x235c27b81a30cbe) (w 0x2924352880d0a4e 0xcb43a641a38cbe 0x1ddc07988ff0b02 0xa0c196c5e50eca)) (q (w 0x14bc35184250a4e 0x13de0d18445094a 0x1a8c21284770872 0x235e07b85e48e9b) (w 0x92e284824b0705 0x92c1c1c7c10c8d 0x1d363a686aa8497 0x1114142832d0a4d))))))) (q (q (q (q (q (q (w 0x168a196c4a50a5e 0x1dfc10c89cd8f82 0x191c1968a3d840e 0x109427b86ab049e) (w 0xcb635481a30d46 0x10940a1877f04fd 0x50e196874d088a 0x68c23085190d55)) (q (w 0x13de0a1832d0d52 0x864109824b0b45 0x13dc10382170efe 0x17fc34e832d0286) (w 0x15743bb41438d52 0xcb6293824b8eca 0x68c25286a3084a 0x50c0d3860d0872))) (q (q (w 0x197c0d186a3084a 0x27740c285448287 0x278227bc16d091a 0x197a3a6c4d11192) (w 0x129427b860d04d6 0x68c0a1877d0c8e 0x17920a1c4250d46 0x3560e0823101aa)) (q (w 0x1d5a0d1c2db0fdd 0x4840d185530566 0x1a7433a84d709aa 0x191c12784eb0bfe) (w 0x764265412188c2 0x118409084eb09a2 0x486355846110fa 0x664027817b02e5)))) (q (q (q (w 0xc242938777006e 0x168c43e87c1022a 0x484103877f0432 0x6bc0d581ad0b02) (w 0x118423a84ab033e 0x1aac24a84ff0d52 0x1832090c4a50a5e 0x1a9c212812110ee)) (q (w 0x1aac24a86a9084e 0xa12090c65f0286 0x184453417391ae 0x1aaa0d1c73302f7) (w 0x484352880d114a 0x18439941218286 0x8c6524865e8287 0x1e9435341218242))) (q (q (w 0x3e007811a8567 0xaca08dc8f10d55 0x484355852b0202 0x14e40ba89dc89ab) (w 0x1d44104820b02ba 0x10a42b381a30c56 0x17fc34e84d5096e 0x13dc3068173040e)) (q (w 0x1a6c32f811b0c8e 0x484294852b0202 0x288208dc4250d46 0x14ac27b86470a06) (w 0x1a9408d81a70c1a 0x48432f86ab0a52 0x4a08dc4250d46 0x14ac510401383b6))))) (q (q (q (q (w 0x1aac26ac4ff0413 0x156208dc11b0242 0x50a090c3dd07b6 0x46a0a1c8a71472) (w 0x102a08dc65f1492 0x154e09f83db8fb2 0x10b43a8c2070efe 0x191c295811b0d42)) (q (w 0x5d40b789dc8fb3 0x10b44ab82130a72 0x17fc34e86470fb2 0xce42b386a3084a) (w 0x1aa429686a50236 0x28f435441758a56 0x3c0c747d98a56 0x51c4a481310316))) (q (q (w 0x9fc12a82570a72 0x8ac27b860d0fb2 0x10942ff869d02ea 0x159c2a486a30d42) (w 0x14ac296811b0672 0x51e4f181a2801f 0x1d2a0bac38f11bd 0x191c007869b11ae)) (q (w 0x8544e6862a8347 0x95412b85390416 0x1a740b982070506 0x1a6c0d188d70bfe) (w 0x46c19c8567001e 0x13dc0d3860c801f 0x4c14041a38d4a 0x69c0d5861b11ae)))) (q (q (q (w 0x14ac294869b0d4a 0x140c2a485ff0d3a 0x129c3524013849e 0x186c223821304a2) (w 0x1a7435289570356 0x3c00986a90bfe 0x82e08d83390ace 0x1a6c46b87510501)) (q (w 0x1a84306820b0a5a 0x159c0078013049e 0x1a6a105c11b0672 0x1a944c8852d11ae) (w 0x1aa410581a71326 0x159c2ff869d0026 0x3c08d83390a7e 0xa0409f877e8027))) (q (q (w 0x18340b684e7032e 0x1aa446b89911326 0x68c29685290d36 0x17fc34e80130c8e) (w 0x14fc35186a1084a 0x3c0cf811b0672 0xd3c2698550801f 0x146c25582b505b6)) (q (w 0x13fc24a884f0fde 0x134c26b82a08027 0x12540d581ad0a36 0x19d400941a389fe) (w 0x1aa4127811b0d3a 0x1aa2009c00f09aa 0x1a9400984d50346 0x3c08d85ff0d3a)))))) (q (q (q (q (w 0x3a009c647049e 0x4e009880d114a 0x9fc3bf874d0a35 0x135435484ff084a) (w 0x68c00784950026 0x46c2ff869d0d4a 0x46e00784d50d52 0x168c10387c10efd)) (q (w 0x68e46b85330502 0x1aa408d852d0d36 0x46e009800f09aa 0x1d9416383e513f5) (w 0x15140ae852708fe 0x13fc352852f092a 0x92412c85c509aa 0x4e08d800f0026))) (q (q (w 0x46e05881cd0485 0x3c27f840f0025 0x1f7a007c65f0d56 0x1f02009c13f09f2) (w 0x8c4007420b850e 0x1aac23b8282801f 0x856295869b11ae 0x1aac10a88a50d45)) (q (w 0xf6a10ac52b0202 0x1d7c09f894902b2 0x85421c832c8463 0x27b43514251894a) (w 0x8c4350846104a2 0x197c10a86a9094a 0x11dc13f42518d56 0x91405a876484ab)))) (q (w 0x1714293847d02ba 0x9fc12bc24904b2 0x1254150c42d0c8e 0x3c12a86a309fe) (w 0x94410a877f0d56 0x2158cbe 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1787965338231586822),(1,10847005300604660940839),(5,515043509127709532471063355532),(7,14362107990),(8,95663820357678),(9,1121524415823536303),(19,79170139185167),(55,7859258829188887683222),(85,127001244287006),(94,1058466322915647630),(104,119861063303371),(106,4340878874591264403826977146363937),(122,15033565217),(128,1835103),(131,4612194984014522097681),(133,4464630029828476837910),(140,927820696397815889),(141,103366643851421),(144,123315045737123898500644930),(155,16376553698),(161,133605830910135),(162,8486322025807343861928),(163,1117026313418793143),(170,128104850071694),(173,70124486732194071539032209),(176,4612194984015730008111),(177,134156727550135),(178,1378164162030895155),(185,64681110405078266742767664),(186,4464548966683915132960),(189,1094498966815826071),(195,614090803558139179633424580776),(198,292760367212609550),(209,5030567476564175023842773990621244),(225,309521584070567438007828676663),(226,12027664488512367419398),(228,101167352160406),(238,4538425995178212163624),(241,1040455772025569327),(245,117661569597502),(249,103915862720668),(252,516126),(260,16711106622),(261,102816619372607),(266,68312204802882159027666992),(279,16376553623),(280,9150666051479267631279),(281,103915862761628),(282,8412701699742960402574),(293,1080993118353539167),(294,2398355985198490058781),(299,291312779324328087604167400458917845123133),(304,12685099164),(305,9150422813659485626426),(307,68725785501755),(311,1080993118353580234),(312,8634058125027915120782),(313,3468253615829677219862),(323,12416393279),(328,1121529911972421813),(336,291302477746478863071533843682937075597360),(342,8486475169637500305608),(344,120960977617053),(345,8929187970721465942078),(353,114910240563337),(356,12175328519691929477130),(362,1053962723422486682),(366,8523422700980246069390),(368,130307833028780),(371,9187537018877153460378),(372,8892398125847945208020),(373,1013423729169260689),(377,1094495670428696791),(381,9150679559526484951190),(382,4929066278124774800297141605990426),(390,133606435152059),(397,1085496716705767622),(398,1085481323207401670),(399,1026944424327389391),(400,1035948325248549014),(406,8855495625552193077310),(408,1026944424327389329),(409,8892357580805304320145),(426,12483256350),(432,1117024664621293736),(436,309521584070567438007627341874),(442,1094498968963571890),(449,7896035226494706565178),(450,1044962122311327951),(458,8966104026902922150090),(464,1026940026482163865),(466,1121521666642092236),(468,1121521666105114777),(469,134702725243050),(471,517963990832963654),(472,8966144560948835467414),(477,1117015867252736089),(478,72540161407894961613635614),(479,563003285842771994),(483,1094498968695120082),(485,8412701705241055789210),(491,34760196392146287500435482),(506,1094501167718318230),(507,436897548205604886),(510,517964540790104138),(511,13825204315),(517,1040432681274695830),(518,8486479672687237652682),(519,16174235710),(532,194621209395299),(533,14430150809),(534,562985691509096496),(536,15705358563),(537,16242229475),(538,16242262243),(539,136355885326525),(541,391843957598208031),(550,109412614996071),(553,128106460790951),(562,3210012709596625575950),(564,8929233021562488823895),(568,1117020816129196200),(569,1117024664621220008),(576,4612231017210057261081),(578,1058466323519676623),(587,1094493471136932041),(588,1094503367748239538),(590,129208119345182),(591,131957302050988),(592,968375087236792473),(593,131957301805228),(596,752135226322731030),(600,129207784317098),(604,553960348433203222),(605,16443449524),(607,136347294523422),(608,4501523521823851372599),(610,8634098642579275219111),(611,120960977592525),(618,136897587142718),(622,1008921775722152029),(623,136355885498548),(624,134706416558269),(625,136355885252788),(628,1040455772025569454),(635,1080993118353318063),(649,1058470170803519662),(652,4612240027708987777080),(655,5030631863957386563715866889134251),(664,14315123789751604543522),(665,4464548950739855573017),(666,1382641371768242182),(667,1842008533760032774),(668,15089887040847405711394),(672,963869287847886934),(673,3186983),(674,12617998506),(675,1103511116020621519),(677,127008090284239),(678,133605831188693),(679,391843406298734618),(681,127005942538415),(682,508960089509019662),(683,396364600662482975),(684,15052993570294320398402),(686,1080993118353580239),(688,1085496717980950733),(689,9003105611335123484846),(690,133605831123122),(692,116011094728882),(693,126457998663854),(694,1053945129088696474),(698,120960977158219),(706,65288783476248604570755208),(715,73450582312183786861117594),(732,1094477526137757862),(748,7600878243190485016591),(770,1058459725644046478),(771,8412701696994047139994),(773,8006855317922267128010),(775,1058460275534569670),(776,1085496717980852429),(777,129207382008015),(778,8855495625551522644155),(779,563016481593065532),(780,67707852753721205614714937),(781,123616834470152191827386402),(783,972878685320454280),(784,1085492868750647503),(847,15369683039),(862,1040450824827379878),(877,9150620988537844391975),(889,1094495120471548102),(890,1026942225773822109),(891,508960089509019718),(892,125359158403281),(893,113813011112078),(894,1080993118353596618),(895,463924642386993199),(896,9150666047626010296409),(897,103366643826839),(898,8671005660219488985293),(899,1058459725644292241),(900,4169392038360845123601),(901,544999333566095415),(902,1094503917638443206),(903,544999334170386520),(904,128657021952174),(905,508960090381475872),(906,8412728729038447386839),(907,3468280637427441385486),(908,8486326530506415726742),(909,563003285842837578),(910,544971292731129894),(911,91816201085026),(912,1058466873409683663),(913,65289410746611903719719060),(914,74962256293719262832951494),(915,1094495670428688586),(916,4612122915973982560281),(917,8523422700980582056135),(918,133603012305049),(919,8966158066798841749654),(920,1058448728514674830),(921,1094477526137757846),(922,8670983144970466771151),(923,4169256928722756689952),(924,8855139778499468304443),(925,1058439924568932382),(926,101712946692184),(927,8523413693780991590574),(928,1491007),(929,128657491705979),(930,1040440377856114857),(931,124801482539046),(932,8707921672962785788108),(933,562985691509030944),(934,68312204856963839812345942),(935,136355885252793),(937,4169256924873861890073),(938,544997684231585830),(939,544997684231733304),(940,28412044404924499361996814),(941,725165861937872960),(942,7490080713748104462364),(944,562999986703556637),(945,125908511481958),(946,14631485535),(947,3210012722241076453390),(948,119859250683962),(949,927798153926205470),(950,8412728729038447321295),(951,1040449725382910154),(952,36875705900513246224801823),(953,778304),(954,14362312799),(955,14362984543),(956,468430990793433135),(957,14362075215),(958,516155),(959,1117010367546572857),(960,1040432131183337622),(961,9150593984536427307062),(962,1117015865104793657),(963,1026942225639629000),(964,98967590600828),(965,103366643802285),(966,102816283967639),(967,8855495625550381531290),(968,133606032556210),(969,16309330098),(970,120411020517526),(971,213862662881379),(972,1094504467595583658),(973,1094503917571162290),(974,117659421892654),(975,292764215570333721),(976,4280162597888548659282),(977,85766269542459),(978,68727195025470),(979,123702105399360),(980,69823878784448976383066262),(981,1425471),(982,136354072559711),(983,136353267253343),(984,136353804124255),(985,508942495175229454),(986,1089999759597133854),(987,71335294236738977607835662),(988,16309330130),(989,216198623187427342),(990,2914864804417272758289),(991,102816686727318),(992,102816686727321),(993,133605361270938),(994,123159933321309),(995,127001982623774),(996,4611978786491785805853),(997,563003285842886688),(998,120406858686539),(999,544999332425170969),(1000,118210788769881),(1001,4612235519711515525162),(1002,544997684567400528),(1003,136351858475181),(1005,8486484158686758821927),(1006,950326599370039394),(1007,12349530278),(1008,4612231017211802509404),(1009,4501528034770401321015),(1010,8486511180284925698087),(1011,806211411294183522),(1012,102816753819802),(1013,128101225758776),(1014,1035945575932575886),(1016,36573806464468972835561497),(1017,1053944579131490446),(1018,1008927826727501980),(1019,8265069139324829949967),(1020,851216067862134816),(1021,752135226389880854),(1022,1116976274834137143),(1023,1121521666105204940),(1024,752135225852944398),(1025,544999332492271641),(1026,4612208489314705178653),(1027,8634058129426297249993),(1028,4612235521359776014365),(1029,1058466322848465038),(1030,1974367),(1031,126458401571015),(1032,1058448728581857422),(1033,508966136890007599),(1034,129207784546474),(1035,66524279136286),(1036,28412671625756449282711574),(1037,120410953302203),(1038,3800308532600855977998),(1039,252231819058208793),(1040,4169256920475211390990),(1041,1085496717980573866),(1042,120960977617083),(1043,113253993013263),(1044,8412557569709665771688),(1045,103915594293390),(1046,96218677321870),(1047,4501492001573725233199),(1048,1094495670428672202),(1049,1058466323049865370),(1050,6899893027719043416128),(1051,56523849801464235422056480),(1052,7416487435123968778406),(1053,133605831155925),(1054,14765744330),(1055,1116927895785627673),(1056,68917073721256414755258518),(1057,1035946125889749142),(1058,4612231017210728382493),(1059,1026944424662982860),(1060,972895730905194646),(1061,1013428127551529110),(1062,1094495120404332698),(1063,563012083009585200),(1064,47152719195987748541956156),(1065,1117026313418997970),(1066,118761685926043),(1067,1058469622188753101),(1068,702630265642000443),(1069,544999334170386488),(1070,118761685475478),(1071,4612235524110098907218),(1072,8412710711340798935190),(1073,990912329042026706),(1074,118211594494102),(1075,136351858401432),(1076,120410617782426),(1077,4612203982418153299997),(1078,1026942225236975816),(1079,1026944424931451080),(1080,833265447201144890),(1081,4464621029227030306863),(1082,7969961829225159319755),(1084,1022384192871030858),(1085,563009333425307708),(1087,8560329705972183711912),(1088,126456253759655),(1089,1035928531555958934),(1090,3210026236888182112281),(1091,1094477526070509718),(1092,1094477526070542490),(1093,1103450636370542652),(1094,4612122919274195460125),(1095,98967590600768),(1096,1022385842474016842),(1097,463919145969926223),(1098,508942495779250208),(1099,1094495120471548054),(1100,123617277192009961460531234),(1101,1094498968963555482),(1102,1058466322915647686),(1103,1022384193407967314),(1104,4538335941879778246681),(1105,1121523315976560841),(1106,68726658154558),(1107,1094498968359362743),(1108,133056142303399),(1109,73752592536779443454320793),(1110,4612235521359776063517),(1111,8634067138824709456076),(1112,136905506611353),(1113,8670992143371883397274),(1114,133605092802710),(1115,563012083009732682),(1116,62871485144761566481203340),(1117,119858445148206),(1118,1026944424662892697),(1119,4612235521359708954653),(1120,5756068777307792465944),(1121,1040449725517127830),(1122,63228227575870),(1123,986402131606118542),(1124,1099011914909311159),(1125,391843406298734606),(1126,309522188754878694509150404656),(1127,28412671625748202878320657),(1128,4612231017210325770269),(1129,3579060197554175295513),(1130,3579078226248483471389),(1131,963823652343128097),(1132,120960977658043),(1133,133605160050871),(1134,1085494518957400233),(1136,601709892008019875145216278732),(1137,995348850271780896),(1138,126455716888743),(1139,563016480854573109),(1140,68725987041342),(1141,8375664084311025746090),(1142,5718882510104550432793),(1143,1094496219781808283),(1145,136355885252797),(1146,1040450275608510671),(1147,1121529913046376658),(1148,134156727582907),(1149,544997684231815238),(1150,8966198612941531087050),(1151,8855495625552529318092),(1152,118761685926067),(1153,68725785714750),(1154,1058466873409659034),(1155,124801549918278),(1156,508960090113040416),(1157,4612231017211802476632),(1158,1121529913046393045),(1159,133605361270971),(1160,436899747295928345),(1161,1040432131183337627),(1162,133605428519066),(1163,63229100015678),(1164,133605428519069),(1165,1053963822531436699),(1166,102816619479190),(1167,8486466158589753508040),(1168,63228227338299),(1169,1040450275608486039),(1170,116010826260658),(1171,1117026313418735794),(1172,16174022720),(1173,2398355983548685688849),(1174,11677941854),(1175,68725584150559),(1176,6825858292964244324381),(1177,73450914556265487358607560),(1178,7748434238013682426006),(1179,8670996655768945770638),(1180,1035941172315086919),(1181,118761685827735),(1182,14497276102),(1183,824258249557745814),(1184,74962366992199753001500882),(1185,1094504467595583690),(1186,133603213525146),(1187,74962256293719262833090758),(1188,9150666051479267508390),(1189,851281496925184150),(1190,133605831172274),(1191,133605831098555),(1192,833201669352685600),(1193,1067478470241165512),(1194,129207717552333),(1196,1117019159747502185),(1197,133605831172279),(1198,1040455773099507878),(1199,4612231017210325729309),(1200,1094478076094898330),(1201,101167352135835),(1202,133603280773274),(1203,1089995918286594247),(1204,8966104026902922125513),(1205,972895731106570441),(1206,124801549918246),(1207,770182613738283106),(1208,1117024664621359281),(1209,614091710584585833374241325254),(1210,9150688574425945243852),(1211,7637866377304058322998),(1212,819708462857895969),(1213,1094503917571063974),(1214,1013428126947156118),(1215,67076518060079),(1216,1094503914618085530),(1217,9150404751430072582169),(1218,539796867865449282692048142365),(1219,1058448728716075162),(1220,1094503917571096746),(1221,121506236194840),(1222,837769594638655542),(1223,4169256928723025125408),(1226,1026944424931295389),(1227,102816485294234),(1228,819754099772031030),(1229,123707272855606),(1230,1058449279075868826),(1231,1094503917571219669),(1232,1035927981598785678),(1233,1035945567341568064),(1234,1085463728604979342),(1235,1044962122311000233),(1236,8670987648019868508330),(1237,8670987648019868377263),(1238,8117414171977224265876),(1239,932341891634348177),(1240,995364245246730300),(1241,133605831172283),(1242,1121529913046163637),(1243,1040428282691272873),(1244,3357586662186302021646),(1245,102816753819818),(1246,427877702755090464),(1247,101716571013289),(1248,842269349196808334),(1249,119857237205085),(1250,837768498281513018),(1251,1026938926702100680),(1252,8043483031011857203232),(1253,119305132736568),(1255,1040432681274720431),(1256,833262699832221838),(1257,103366643826845),(1258,100066027626524),(1259,1058470170803527855),(1260,121510666248348),(1261,986391133133455388),(1262,1080993118353195178),(1263,544997684231815206),(1264,1089988765688963158),(1265,9150679559526753444023),(1266,65289410570967669760229521),(1267,990912328639144093),(1268,1094503917571219657),(1269,614091710363008705866069606569),(1271,136355684065397),(1272,124806650757288),(1273,8412557571359201657000),(1274,8929151952371149840465),(1275,1090003059340124272),(1276,129205234262191),(1277,990912328102273181),(1278,68915671624569631903293594),(1279,1094478076094898346),(1280,846779546229620893),(1281,614085967227338099607420502048),(1282,68613513974664914764382374),(1283,1080993118353236138),(1284,123705259655192),(1285,123705259589656),(1286,103366643867802),(1287,113259898986520),(1288,66801232180508277658476742),(1289,119856968753176),(1290,1053941280395296874),(1291,927840490828922958),(1292,8486430115490425069607),(1293,486447588594638895),(1294,963870386016215063),(1295,963872585039691799),(1297,1094502817254269129),(1298,1094495120404390089),(1299,134156727763095),(1300,8966167083895043580058),(1301,355825057190371342),(1302,8389378107),(1303,31133308234819161901359135),(1304,3210012722792375828511),(1305,15033393248),(1306,770149624362426406),(1307,8966176086144348250290),(1308,1094498966815842487),(1309,8966176069101918019757),(1311,2398355985748245864473),(1312,2398355985748178755609),(1313,355810761995763743),(1314,4543799557155107736773363735101585),(1315,28412155049360144600317969),(1316,532543),(1317,516143),(1318,1080965627274182828),(1319,1035911484024561697),(1320,1099011913835569335),(1321,14497276083),(1322,3800452665383265624078)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2555587,get4 s2555587 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2555587 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x62c09885b90565 0x2d41df869884a3 0x124417382c7014a 0x94212ac52b0d36) (w 0x14ac080825502ba 0x96432385c5040e 0x235c0b982830e96 0x5ce306852b0d36)) (q (w 0x140c35381470c8d 0x1294196414789fa 0x85432f8173028e 0x1a6c46b8282828f) (w 0x4c451a89dc82e7 0x94643f84590246 0x9420b9c52b02e5 0x4cc2a086a108de))) (q (q (w 0x5ac353818b136a 0x149c12a84fd02ba 0x14ac080862b0c1a 0x17141278647094a) (w 0x5ce351817304b2 0xf940c5c0b51209 0x1a8212ac7650eee 0x146422f846104a2)) (q (w 0x191c2e282550a4e 0x129413f842d04b2 0x1aa43bf852f0c1a 0x1294351814702e6) (w 0x146a0a3c2150cbe 0x1d3412b849509fe 0x1aa400781610c8e 0x197c27f84950412)))) (q (q (q (w 0x5ce0a382150c1a 0xa8210ac2490a89 0x197c00784d50efe 0x5cc0a3849509fe) (w 0x21cc35041478d56 0x94602e898682e7 0x9fa12bc1d3123a 0x7040ff82b5840e)) (q (w 0x28da16dc9e1097a 0x1a6432382e783aa 0x13f428085030d4e 0x14ac0808527065b) (w 0x4fc16d86a68673 0x93c281800f085e 0x22743b242db8d56 0xa6c18482f10d0a))) (q (q (w 0x81c06a81fe85e3 0xbc425740d584fe 0xbc6350846111f6 0x3c281852705b6) (w 0xb6e35583390d52 0x95a1a7c13f04ad 0x1a84230844b0262 0xce4354800f069e)) (q (w 0x1a8c16d86470d56 0x92413f42578c1a 0x278425e81c10482 0x1a9c4f087e285b7) (w 0x10b219cc6ab0a06 0x149c080852b0efe 0xd3e355865f0a06 0x96412280b50b89))))) (q (q (q (q (w 0x140434c82830492 0x40434d852711ae 0xb6c353438f82da 0x9542e242db801e) (w 0x10bc178425584b2 0x5b4007852705b6 0x1aac1c7852b0d52 0x1a8423088cc85b7)) (q (w 0xb6c27e86a7085e 0xe3c29586a90efe 0x197c355834f0c8e 0x197c3068257028e) (w 0x179212bc6a3028e 0x7fc098818f01ae 0x7043a5827f040e 0x3c35389e1097a))) (q (q (w 0x149c080852b0d52 0x1d2a06bc6ab049e 0x1184225813101aa 0x93c06b842f0d42) (w 0x14ac35486ab001e 0x168a06ac5270202 0x81c10c82010106 0x35e080852b0d52)) (q (w 0x9fa12ac2550201 0x278425e81c101ae 0x14ac354800f0d4e 0x1aac32382550202) (w 0x4c415a85b881af 0x10bc35084610896 0x354323825501ae 0x149c080852b0d52)))) (q (q (q (w 0x1aac19686ab001e 0x191c12a827e81ab 0x1aa4355800f0672 0x5ca06bc1010a56) (w 0x1aa43bf80d7085e 0x3c29381010a56 0x197c0a380d50c56 0x1a1401a85e481af)) (q (w 0x63c14d801d1016 0x10bc3508133089e 0x13f428086a70d32 0x1aac06a862b01ae) (w 0x3560a3865f001e 0x95a06bc2071129 0xa8206ac6a301aa 0x5ce27f8495001e))) (q (q (w 0x154c30681610705 0x81c3bf82190b46 0x13fc10486a902e6 0x11d4218865f001e) (w 0x209206ac14701aa 0x3543554147869a 0x1aac0808a2c81ab 0x251415941618a56)) (q (w 0x17944978699016e 0x1aac0b0864702da 0x69c306852b0202 0x586351865f01aa) (w 0x1aa400783390c55 0x12941258a2c82e7 0xc22542098d56 0x14c42a1846111f6)))))) (q (q (q (q (q (w 0x1a8a125c2130007 0x7aa104c6470412 0x140c09f819b006e 0x58400186a883d7) (w 0x3540d581a7035a 0x1a742ff800f0cbe 0x584354846111ce 0x7bc0f586a10496)) (q (w 0x67c00785ff0d3a 0x69c30681ad0356 0x1aa406a81af0b02 0x1aac32f864702c2) (w 0x4c44d786848007 0x3c47d844b053a 0x1dec0e241ab88c2 0x23ec22581ab026a))) (q (q (w 0x186c2ad8461001e 0x69c306819f09ae 0x28b431581af0b02 0x1a8c0b9842f0d42) (w 0x1aac32380030412 0x197c06a81610d52 0x1184275869d0bfe 0x1dfc0b9842f0d42)) (q (w 0x1a8c32382090006 0xaca001c1610d52 0x1a8209ac6ab085e 0xdc3bb813513be) (w 0x5b40cb81990262 0x1294007800309ee 0x16040d3860d033e 0x1a8c32f80d5035e)))) (q (q (q (w 0x1dda001c1610d52 0x25bc0cc4135806e 0x13fc24a88a5026a 0x6bc2c08003001e) (w 0x3540d3860d033e 0x1712001c6ab0cbe 0x92412c82430162 0x4d605b894481ab)) (q (w 0x1aac3238503081d 0x1a620b0c0030d4a 0x20342938501061a 0xc35281610d56) (w 0x1aac40688a50d46 0x5820b9c0030d4a 0x197c296869b0346 0xc35285290d52))) (q (q (w 0x3c3f380d48347 0x13f429486a913c2 0x58435581730d4e 0xc352865f0346) (w 0x26ec11440039492 0x3563ee89e6801f 0x1332001c0030cbd 0x1df41404161869a)) (q (w 0xf4c28e4173849e 0x6ae3be85268347 0x6b63bb82d10ec9 0x131a0e2c3410799) (w 0xd40c841eb87c6 0x92e50e85e48413 0xcca12ac169091d 0x5c0274257865e))))) (q (q (q (q (w 0xa863be8920853b 0x7fe0f081e503fd 0x1f7a159c8d10b89 0x83c14042db8272) (w 0x13fc28086b285e3 0xcb610785ba861b 0x592197c4fd0d6d 0x70438e41658a6a)) (q (w 0x18fc46585f88667 0xd3e3e485b68673 0x90c123817904c9 0x429d80ae8707) (w 0xbf628082fc815f 0xe3e144828d06e1 0x147208ec11d02c9 0xcba0b2c3d50a02))) (q (q (w 0x13f4370432f8a02 0xa7c37f43bf89fe 0x103e2a7863e87b7 0xae0158031015d) (w 0x37a018c1c10875 0x10b62ef8011104e 0xcbc35d85070ddd 0x10e6237845a865f)) (q (w 0x662223c4ff0c7d 0x17642ed444f8362 0x1ff44c1859888ef 0x1ff441f859c88fb) (w 0x287403d859488ff 0x4e40cd448f86ca 0x6f409744a7836a 0x83c39b44ab8376)))) (q (q (q (w 0x12f600e8190895f 0x18e2263c6d1025d 0x142c34744d59196 0x96437544d78d0e) (w 0x13f435344e78b9e 0x141e10787c889f3 0x14662ed82f10bed 0x153a28dc29f0ef1)) (q (w 0x140c35d4531814e 0x1a6403f862c8a6b 0x14fe0ae818c8a77 0xa7225cc3b90971) (w 0x12e4209429d8376 0x1506280863e8973 0x1f2a2a1c5170501 0x1cdc2734549870e))) (q (q (w 0x140c32944e78502 0x6406645518dd6 0x14d628785348ab7 0x168e10d81cb0941) (w 0x176637584ff0dbd 0xc3435d850b0dc9 0x1b7c28586b4861b 0x1bac28086b48a17)) (q (w 0xcb619685d28bff 0x1836314820f0d29 0x17d230dc26b0505 0x3ac2df469b9242) (w 0x1aa628186408d3b 0x1b920bbc177025d 0xa7c2ab45058a0a 0xe1c1fb4557870e))))))) (q (q (q (q (q (q (w 0x140c32843f7853e 0x143427f86588ca3 0x188c28686368e6f 0x17c427f85f88e97) (w 0x191401a85dc8e9b 0x14d629a87688ea3 0x179a139c0eb04e5 0x1e223afc5dd0a1e)) (q (w 0x1bba3b4c9c50a06 0x19523bdc5090a06 0x1dee3bd865909fa 0x1ac23bfc5010b05) (w 0x1dfc2c847d98a02 0x3dc078859c8eff 0x3dc08485948fbb 0x12e61c484b88fc7))) (q (q (w 0x3ae07880eb0b25 0x3ac2ca80fd0b6d 0x3f6367812e81d7 0x195a232c03508c9) (w 0x174a3f3c59b0722 0x19423f7c6f107be 0xb4428946518e6e 0x1b7c28686528ffb)) (q (w 0xefc28286ee9017 0x1cdc32886e4877f 0x151e2a3874e8a0b 0xdf2372c45506fd) (w 0xc4c2c64737928e 0x1e94373483f8d26 0x1d8c39b48738dd6 0x251c49147378552)))) (q (q (q (w 0x21de22282a90ec6 0x115a39bc4450e6d 0x74c441487d887e 0x2243df487f8112) (w 0x2336154837c914b 0xdec1bf82b90769 0x23464b18242876b 0x72246bc77b0a4d)) (q (w 0x236c1dd41c98106 0x1a6e34d85dc91bf 0x1e22473c1d513a5 0x172c09748f189fa) (w 0x248e27e86aa920b 0x173a137c2cf04dd 0x171218bc571062e 0x246a1c4c5930712))) (q (q (w 0x10fc514491b85be 0x46e12d811a92af 0x29520f7c1ef091d 0xfec139448f8806) (w 0xfee02f870284e7 0x165a201c403145d 0x9a45204597838e 0x5d61fc817484d3)) (q (w 0x158a1fcc1e51295 0x9d440e456383b2 0x20760798a468e07 0x9fa257c275095d) (w 0x101c40c427f84d6 0x252e09289ea9033 0x132228cc1f90a31 0x9dc5184963885e))))) (q (q (q (q (w 0x119613c846492df 0x9ba4c1c2791031 0x1dac2f7426f8ac2 0x193c14f86448ed7) (w 0x98e13186469323 0x16524c9c0ed0ae1 0x3944c948c19182 0xe3c33a49939182)) (q (w 0x191c1c3864a871f 0x273626985b4935f 0x274e36483870d55 0x1bc24eec4fd0dd5) (w 0x27ae37689df89fa 0xd1c42b88470559 0x1cde43b873693db 0x15ca43bc0751305))) (q (q (w 0x264c46085b701f2 0x230625389c481f3 0x195a4c9c5090ca5 0x109438f49af935e) (w 0x271603083d08e3f 0x123a510c0890f29 0x86444a4a298622 0x1f743f185de945f)) (q (w 0x1904084859a9463 0x28de2cb8926946b 0x1c660ea8719110d 0x20c3e088811239) (w 0x28f6204852e9103 0x197c2ce82870941 0x91a520c3870722 0x43c04c453f8a7e)))) (q (q (q (w 0xdec0014a4780d6 0x177a52ac381070e 0x43c065469d8d3a 0x29660e9824694af) (w 0x143c3304a5b82da 0x1c7c2674a5d8c82 0x3dc2db471f840a 0x178a34ec69d0206)) (q (w 0x17ba52fc65d01ee 0x1a72530c66701ee 0x118438f4a638162 0x297607b8a5c8e3f) (w 0x2996329850f0d69 0x1bc2533c0070099 0x1a4a534c6b90a02 0x2a41eb4a6b853e))) (q (q (w 0x9b4336865f0b7e 0xf54520841284db 0x149c524867103a6 0x5b42188a3687af) (w 0x149a51bc1d5048e 0xf5c3308a419492 0x29ae53586d887af 0x134c0b2827b09d9)) (q (w 0x1df432086550cb2 0x1df4524864084f7 0xf5c537c52714db 0x6dc09c819687af) (w 0x86439685a494e3 0x16d2539c281040e 0x220435585f90972 0x1c6403a850110fe)))))) (q (q (q (q (q (w 0xf5c1978535146e 0x9242918a728973 0xcbc29a81d50486 0xf5e1eb84b90cc2) (w 0x14742df83d301a9 0x109c5068249100a 0x199c293866d0cd2 0x35452d892c81ab)) (q (w 0x19c433684d307ae 0x12e62b583cc81ab 0x19b206aca4101a9 0xa28ec6410542) (w 0x20161c083871442 0x29ba492c0671249 0x268c32e40d581aa 0xf5c48a80d4925b))) (q (q (w 0x201640288e281ab 0x99206ac0d507ae 0x5e403483f9018e 0x280a063c1d3048e) (w 0x283443f80c70106 0x35425c83d30ef6 0x29aa063c40907ae 0xa6c18e893909fa)) (q (w 0x13e4355431d86d6 0x13e41c3831c89f3 0xfcc220860710fe 0xcd41e183530916) (w 0x1dec20484b9018e 0x28f406a83bf0ac2 0xefc52d843307ae 0xf32063c0d50ef6)))) (q (q (q (w 0xc0206ac3d7100a 0x140c4c8431d8c42 0xd3406a44b99272 0x2722063c0c707ae) (w 0x9b433040d58162 0x149c0588a4903f2 0x354063426d877e 0x31c42a826c87af)) (q (w 0x31c03283d70702 0x1df413d864884db 0x9ec1df852684f7 0x19452a426d84da) (w 0x9b6063826d00ba 0x9ee33883df0b7d 0x9b405b83bf14dd 0xbfc0cc426d818e))) (q (q (w 0x194258849106fe 0x21fc0b689ab00ba 0x197c15986a687af 0x274c1c386990162) (w 0x9b420483d701aa 0x31c05b80c70866 0x35453688d681ab 0x18c03284ce81ab)) (q (w 0xace281869684db 0xf5e1aa8751006a 0x80452a84d10e79 0x18c02e8065099a) (w 0x28c2063c0c701aa 0x29743af40d59102 0x1eac06a84b18a4e 0xa842ee44f9818e))))) (q (q (q (q (w 0x1472150c0f70bea 0x1a6a28ec0c701aa 0x1eac06a851d01ee 0x140c33840d5818e) (w 0x75c04189348a3b 0x1a7451880d5069a 0x1a7405980c709f2 0x149a06ac0c709f2)) (q (w 0x28c452d83bf0416 0x12c653684b08417 0x13e606380d50416 0xa4c17284710969) (w 0x5c0c280cd07de 0x4e410d8a4504be 0x1a41028201068a 0x1ac27c8a3703ae))) (q (q (w 0x3d434e81b90106 0x31c07184091462 0x12c212fca3d01aa 0x97e063825f14c6) (w 0x31c06a8a370415 0x19b4490864081ab 0x31c06a8a6d0542 0xd340eb806881ab)) (q (w 0x28c4041806b01aa 0x2cc063825f0d3a 0x31e063825f0d3a 0x3562f884050d45) (w 0xffc2f384070d0d 0x97e1b384488417 0x1c3a150c1d50e89 0xd9e36586cf13de)))) (q (q (q (w 0x40442383ef8da6 0x101c34543ff8702 0x101c34644498bda 0x3bc2d044718bde) (w 0x17cc20386908963 0x6740a8882889f3 0xd3c2fc46078336 0x1ac420085ee869f)) (q (w 0x1aec20085f88c43 0x17b420086ae8d33 0x1aae218895a8d37 0x1aac168805d0f85) (w 0x75c1a6871e8d57 0x1ec420285f30bde 0x1aac080852b0006 0x101c34b46ab8eee))) (q (q (w 0x211c46d46af8bf2 0x4044ad843110ae 0x1aae35583470f72 0x1ac635a84010be5) (w 0xe6c268870f0f59 0xd2c46d84cd0702 0x210238fc10103ae 0x1cf618c831f067a)) (q (w 0x1d94358871f0c41 0xef42fa46ab8d56 0x10142f743bd8bde 0x10142f946a18d42) (w 0x97c387471f8d4a 0x11842fa87b5097e 0xc12fc7b1080a 0x1a8435581010a56)))))))) (q (q (q (q (q (q (q (w 0x1aac219855d0e3e 0x21023a2c7770eca 0xf223a8c84b138e 0xfbc3a8475f90ea) (w 0xf8c1ff43ef8596 0xe041cd83ef107a 0x2241a48a211086 0xfbe3a286ab0202)) (q (w 0x242c1de84010d6d 0xef61c086b10c42 0x294c49e844d0409 0x22434c86ab077a) (w 0x188435884610e8a 0x1acc20085f0877b 0xef61f783bc889b 0xfbc1de852b0f59))) (q (q (w 0x1f8436943bd8202 0x1b3c36886cd0daa 0x1aae203869287df 0x1ace2f884070d1d) (w 0x17d2355c6ab0be9 0x23ea3a2c6b70802 0x148423d47518536 0x1ed612c887a88f7)) (q (w 0xef6080852d0779 0x1912190c0890641 0xa041a7824f080e 0xd3e35785250432) (w 0x1f0e2028a1b0c8d 0x14843e1882f0bb9 0x286c09f879c8f87 0x177402e8063040a)))) (q (q (q (w 0xb1c1de8825079a 0x1d9441e81ad01aa 0x1e7438887c2900b 0x20141a684350462) (w 0xb1c0d680d5092a 0xc3ba8405107a 0xef43b281010a56 0x1ed42db479d8e3e)) (q (w 0x12540018773080a 0xa64152889d01aa 0xf8c1f083e50eea 0x40438f879d07a6) (w 0xef43bb869f0eca 0x251a3cec1010a5a 0x22445a47b590fa 0x1c92402c4350f87))) (q (q (w 0x211c30788050a5a 0xaa42a5839b0732 0xef422281010ec6 0x10d439248058f3a) (w 0x1772392c34706e6 0x2882417c645080e 0x1086080879d0842 0xd3c0df800b01f1)) (q (w 0x814433813d027e 0x22403180b30402 0x23641e683c905c6 0xe644238a0f0e4a) (w 0xef42108423073a 0x20143d784490f3a 0x217a005c1010ee6 0xb3c41e40f9884a))))) (q (q (q (q (w 0x2c2108423108e 0x2014224879d0202 0x13e43f086b28017 0x1bf21a7c6ab0f5e) (w 0x134c1a78421913e 0xddc35583350786 0x211c14c82a70de6 0xf4c1f183e10d5e)) (q (w 0x148422487af0016 0x20143ce83bd0202 0x201410581010a56 0x2882005c1010a5a) (w 0x1ddc224820b108e 0x2c08083250656 0x40420f8a208657 0xd3e10587770016))) (q (q (w 0x191e32384050bb9 0xc7c423833b11e9 0x1d8c080800b0632 0x1eb2392c3bd088a) (w 0x1484295873701f2 0x23d419a87450656 0xc642228763108e 0xef41a781010016)) (q (w 0x3e61a787250d32 0x6bc184884f01a9 0x2c1a783270ae6 0x1014195871f0ee6) (w 0x227a392c1010006 0x1c8447f879d866a 0x10142fa84d30e4a 0x148429580030f62)))) (q (q (q (w 0x404005834f0632 0x3e43ba832b0eca 0x10642a583bc81f3 0x1db2392c00b0202) (w 0x40439287650d3e 0x3e607c834f0016 0xc7c423833d11e9 0xc641de84450ec6)) (q (w 0x3e4080800b069e 0x256c212847a877b 0x3543ba82c7092a 0x1db41a087350792) (w 0x1d9434f871f063e 0xcac1a780f9077a 0x18a2005c00b0202 0x3e600585db080e))) (q (q (w 0xcae41788d90eed 0x26f21a7c85b08e1 0x93c4e5842301c6 0xcac10784d30202) (w 0x14ac3d786af0ee6 0xcae07c86ab0202 0xd241dec8630eed 0xcac3bb8101083e)) (q (w 0x101e16588468657 0x70c23dc20f0ee5 0x2c20285db0e4b 0x1cdc16583fe8ec7) (w 0x182c1e443ff886a 0x2034080852b07fe 0xdcc39043ff8656 0xffe19583ff113a)))))) (q (q (q (q (q (w 0xffe1ff834910c5 0x2c2ed84050c55 0x18ae20285f48c17 0x191c20287630be9) (w 0xd4441247638006 0x1ed432382a50532 0x97c2fa85ef0386 0xc38f847f080a)) (q (w 0x22f430584350a5a 0xcac0f583a50f62 0xffc3ba869f0202 0x6b60d6883c8387) (w 0x90a0e1c3ff0386 0xa04124825913b6 0x83c2fa83690382 0x1ec43b984050ec6))) (q (q (w 0x14ac00180e30eea 0xffc30581c30846 0xd9a0e1c1010a4a 0x211c21e86d30e6e) (w 0x7ae08083810736 0x27bc36687a10d95 0xcd419d831f0da2 0xcec21e831e84bf)) (q (w 0xc64192872111fe 0x1cdc12f875e86cf 0x7ac1b384350a56 0xcac0e18319064a) (w 0x134c31541eb8202 0x209212fc77513c2 0x70c34f831f0686 0x70e19581eb0202)))) (q (q (q (w 0x191c20287250be9 0x1dd430581c30006 0x15ca0e1c1eb0f62 0x70a0f5c581080a) (w 0x18b20e1c1010a56 0xcae00585db0802 0x1884230870b0ee5 0x2034358873706cf)) (q (w 0x134c195820b0eca 0x10d40e187450f5a 0x12543ea862086d3 0xffe1668846874b) (w 0xd9c080876f0a96 0x40429686b10b03 0xcac34d820b0eca 0xda43a287ad09a6))) (q (q (w 0x4021b4c1c30d32 0x18ae34d8765108e 0x148439b879d11e9 0x18ac10587450eca) (w 0x10042b9462b8386 0x18ac1b344018b06 0xda419283190d62 0x82c08087ad09a6)) (q (w 0x70c34c832b0e8a 0x13e20e1c1010a56 0xb1c08088b70a5a 0x10940e183470792) (w 0x1abc457829710a6 0xd9e0e183470d66 0x4041b3840710c5 0x70c1a383c90f72))))) (q (q (q (q (w 0xda643c883a86cf 0xf2629287fb0d79 0x1a821b4c52106d1 0xda414c83c90eae) (w 0xb1c16588bd03de 0x1dcc24a820f107a 0x40429680030e3e 0x182c34f87770386)) (q (w 0xd9c3ba87b101aa 0x44c2db43698702 0x149438487c903d6 0x1c7c21180e30202) (w 0xc20287750a5a 0x1ec40808773041e 0x41c0f543c98c16 0x1dcc1e48309064e))) (q (q (w 0x1dd41b4852d0e3e 0x4041b3877701aa 0x7ae0f7824a820f 0x41e080852b020d) (w 0x1c8442b88470779 0x70c08083470f72 0x41e08381ad020e 0xaa43da82c71121)) (q (w 0x1d5c31041ad8ede 0x1a6435881ad03df 0xe7450982110a5a 0x1134195820b0702) (w 0x1d94080852b0f5a 0x294c26741ad820e 0x6b42a584310696 0x41c0e187650416)))) (q (q (q (w 0x12543ea87ac835b 0x23d434c86210a56 0xc7c3588847067a 0x6b418483250632) (w 0x1a6c1058101089a 0x6b60e181070eca 0x7be3b7821103dd 0xe041ce83ff1426)) (q (w 0x14b435887ad0656 0x82c34d852b035a 0x92e08381010eca 0xdec02f8907099d) (w 0x92c2a5862108c2 0x14b435887ad0386 0xa6c08087650a56 0xd2c083820b0602))) (q (q (w 0xc6608387650386 0x12243bc89a11175 0xddc267829b05fe 0x118418c834b14a6) (w 0x1ac4125854b0c42 0x404295852d0f5a 0x70c3b2832b0016 0x2e083820b035a)) (q (w 0x14ac3d6847b0655 0x10020d6c1070202 0x82c080800b064e 0x24ac509424b820e) (w 0x92c3b98085035e 0xc9439e86b1035a 0x1d94105869b0016 0x40429281c3020e))))))) (q (q (q (q (q (q (w 0x14ac23d87ae8017 0x1ebc3f084f8820f 0xf4c359852b0a5a 0x40400586af0d56) (w 0x3e40838100835b 0xcd41e1842081f3 0x1124423852106ee 0x40435784d307c6)) (q (w 0xa9c1a741078016 0x1ebc27c84d3020e 0x6b407c852b0a5a 0x112435586af0532) (w 0x40400583e107c6 0xa6447f83ee81f3 0x28442a582a30866 0xf4c295852d0836))) (q (q (w 0x3e408083e107c6 0x118448340f98016 0x14b43d7885309f2 0xa6c15384710a56) (w 0xf8442382990de6 0x1ee4005810107c6 0xa62083c0f9068e 0xd1c3dc884712d2)) (q (w 0xf841f180f9020e 0x2a07cc1010016 0x3e607c8101083a 0xf942e284050b6d) (w 0x41e07c800b0202 0x6b607c847b0c15 0x1c7c12f885b0d41 0x1fac22b41c381f2)))) (q (q (q (w 0x70c152889d086a 0x1db412f880d035a 0xf8c34f82990eee 0x3e4080800b07c2) (w 0x6b429587b0835b 0x2a0d6c0f90202 0x1dca0e1c1010836 0x41c1e9887b04b2)) (q (w 0x1dd4406871f092a 0x3e406a800b01f2 0xa6c47d86a081ab 0x23fc44e88fd084a) (w 0x203438f80d505a2 0x2c34f876d07c6 0x1ec40d681010eee 0x356080852b01f2))) (q (q (w 0x113440687e10d61 0x1a643a287ad07a6 0xcaa07cc0d50016 0x1a6c34c84d30b02) (w 0x3e440686b10f5a 0x3543a287650416 0x3e60058101083a 0xe743c381ef1315)) (q (w 0x1eb4195820b0702 0x1a6c40686b10eca 0x41e06a81010016 0x10c42a6834b10a5) (w 0x82c00581070a96 0x201c06a876501f2 0x41e06a820b0eca 0xcf434c88f50749))))) (q (q (q (q (w 0x1064192831f0d62 0x40422681070612 0x1eb434d820b0016 0x41e06a876501f2) (w 0x1534429886d0df9 0xd2c3a88376835b 0x109421786210386 0x40429686b1035a)) (q (w 0x1d943d6869b0016 0x2e06a810701f2 0x4040058399092d 0x354105876501f2) (w 0x6a005c1010a56 0x13402880d58302 0x40639586f281f3 0xdda083c2d7060d))) (q (q (w 0x110424541ad856e 0x2c29341c3887a 0x82e23f862483df 0x92e07980e90ae1) (w 0x164212fc00b0ee1 0x297c3444319804a 0x1b0407b8668864b 0x179c07b86608657)) (q (w 0x179c07485c6869f 0x167407285de86cf 0x3bc2c940e58b7e 0x6ae00581aa86d3) (w 0x104a1d2c00b1459 0x3dc38943bd8016 0xd3e1a786ac8793 0xfbe096843d124d)))) (q (q (q (w 0x1c4a0d4c1a90e05 0x2c20a43ff81e2 0xda607483688803 0x19742f180f30afd) (w 0x172407485e8880b 0x36a203c69d0cc6 0x21404d40db8016 0xc442f9441380d6)) (q (w 0x1ce433544158bc6 0x165407d85b68833 0x7ba072c0e506d2 0x3a433840fb8e82) (w 0x9ac4c743698baa 0x11063b085de8843 0x7ba0e7c1cf1051 0x3dc2ee4449861a))) (q (q (w 0x9140e78242889b 0x115e0448204839f 0x15b206ec00b01b9 0x2c4bf447183b2) (w 0x1904226864a88f7 0x122e0588964889b 0x37221cc13b0871 0x2c0634495814a)) (q (w 0x85610a8280818f 0x37224bc5150c35 0x2c3ac44f9806a 0x16dc07f85728a43) (w 0x149644a869081ff 0x149e36380f70bed 0x1c4a2a6c9790c5d 0x92c07f45718206)))))) (q (q (q (q (q (w 0x37e00580de81ff 0x105a125c00b06d5 0x2c070436b8016 0x1046005841081c3) (w 0xdc21b7c00b06dd 0x2c1b643718016 0xf0600583c086db 0xbda17ac00b05e9)) (q (w 0x2c17c42f78016 0x105e005871685f3 0x23122bfc00b0f49 0x2c00845818016) (w 0x99e00582668023 0x245a2c1c00b1119 0x2c48145c58016 0xbf600582fc8bbb))) (q (q (w 0x2072216c00b0859 0x2c467460b8016 0x18ae00588728c43 0x372005c00b071d) (w 0x7ac2ed438f814e 0x1ec1b741eb943a 0x4dc26d812e8c8f 0x1a6616382f489b7)) (q (w 0x1b1234dc5290dcd 0xd420b469d8a56 0x5ce0b986548d3f 0x1a8610385530021) (w 0xa02355c01d01bd 0x10d2350c4210d42 0x6c40cb895d02d2 0x69c29686e68d5f)))) (q (q (q (w 0x4fc48e46b18c3a 0xbde01a82f68d67 0x1bb235ec1d31401 0x87c0ad46c78a52) (w 0x210a0adc13d08d6 0x3dc2fa446b8ad6 0x1be402946cb8cda 0x32402946d38136)) (q (w 0xb0e161809a8e07 0x1c262c680f30be9 0x7ba385c06b0135 0x17441f2832f1492) (w 0x1b1433685f501d2 0xcbc0f747178d96 0xefc4aa832e8e3f 0x1cae45e81ef0e4b))) (q (q (w 0x292433647378da2 0x1c5c07184230e6e 0x33239bc6cb0d8a 0x17404d473980ba) (w 0xd8c0f284de8e7b 0x34c02e8065013a 0xd8e039873d0096 0x92402582b50145)) (q (w 0x1cc33680cf019a 0x292407485d106c6 0x1cdc20f83310bea 0x1c5c295866d01c6) (w 0xad636586c50da2 0x17d407483630ba1 0x14ac071841f0662 0x1c5c36586c50cda))))) (q (q (q (q (w 0x1cac21143638da2 0x1b4438b80e306c6 0xad413e86cb0d8a 0x24c02943638cda) (w 0x22f400c872b819a 0x10c4e847378846 0x5c05181e5098e 0x1cc06680cf0096)) (q (w 0x174439b841f0662 0x441b185f501d2 0xad40cf827d034e 0x38c368852d0dce) (w 0x1c5c33686cb0d8a 0x17d2021c66d0e12 0x19b402185b101de 0x11e43db86e08087))) (q (q (w 0x7bc2498279058e 0x33e17a84ad04f2 0x1bf213ec2590841 0x22a418242b58786) (w 0x5b401b819d091a 0xafc15c889c85eb 0xdec0328246857f 0x229410e883503a6)) (q (w 0x1eac09c877d0c82 0x15a41bd43638e82 0xe041b1822903ca 0x229414381d30272) (w 0x1df432087410f56 0xd8c3f482288787 0x1df432088a5050e 0x11e63d587410272)))) (q (q (q (w 0x16fa249c77d10e1 0x8fc331825d0e52 0x223c11488350736 0x4e433884790926) (w 0x2294143859d03a6 0x1df432087410f56 0x2354331423f8786 0x219c1b1839b08f3)) (q (w 0x16fc05b86610786 0x229414380b101ca 0x1d0411f877d0c82 0x199c3d384ee86c7) (w 0x19bc10383c3027e 0x4e41b1888f043a 0x19043a087ab114a 0x16fc07284790efa))) (q (q (w 0x2dc05882870cc2 0x19041e1823f114a 0x1e3211fc7410efa 0x9c4183436383a6) (w 0x2dc03082d484e3 0x1df41b18640860f 0xbf61ec82fc8787 0x1744538a5b0861)) (q (w 0x11e62dc813f00c2 0x124e27280c71251 0x154c24985290cdd 0x19aa249c7410f56) (w 0x199c21384930fa6 0x1d04291815d0aa6 0x1eac33886690cda 0x19043d5847906c6))))))))) (q (q (q (q (q (q (q (q (w 0xd8a213c7410efa 0x1904213849382da 0x109e3a087ab0efa 0x16fa2b4c0c70cdd) (w 0x1efa365c66112be 0x1d043be8641084e 0x19c44358660884f 0x1fa408d80b70b7e)) (q (w 0x109c2ef877d0c82 0x10c40f388c90cda 0x1df4320816d106a 0x1eac09f8139084e) (w 0x139400747098e82 0x109c143877d0c82 0x1af612e86bc801f 0xcdc33684f514a1))) (q (q (w 0x2dc03286610882 0x223c35e85bf048e 0x19c4007866f043a 0x4e411f865f0e12) (w 0x1eac3be8641040a 0x19040e984270e82 0xf0c007c7410efa 0x1204336423f8e82)) (q (w 0x87433889650cde 0x1674103883503ca 0x7f422b865f050e 0x19043a0842703f6) (w 0x3c02e87ab0efa 0x8bc26887ce8787 0x1d4103810b0cda 0x88433782870b3a)))) (q (q (q (w 0x7f422b865f0786 0x1d04007823f03f6 0x185c336410b884e 0xf4c21b822f0ce2) (w 0x9240858661104a 0xf0c110866f07f6 0x1d04213800f00c2 0x3e3be8641047e)) (q (w 0x1332085c16d1341 0x4f448e423f89ea 0x109e11082008787 0x1106246849b0f1d) (w 0x42240c0e501b5 0x11f410544f989f2 0x19541fe86488417 0x1af6524800e8c93))) (q (q (w 0x1e7a384c6ab0335 0x1f6436e471781de 0x8560b682148e53 0x113a306c60d0cb9) (w 0x1af40f7416982d2 0xfb61f6855a889f 0x3722adc3d30779 0x13fc0f74737803a)) (q (w 0x1c5e0d387168e7b 0x9020c5c6f50315 0x96c097474582e2 0xae43c3475184ba) (w 0x9323acc303060a 0x802126ca4901d2 0x1b3c4f980fd03ca 0x24c4100475f8272))))) (q (q (q (q (w 0x8e42f986bd01d2 0x9742e7866b0dd6 0x3a42f942398ebe 0x1af431547618b9e) (w 0x1d7c0bc82391112 0x18c315ca0d0473 0x1d7e11c81670482 0x23e437489f71159)) (q (w 0x1bac0f3821d0cd6 0x17fc1ec87bf0b9e 0x1d7c07e80b70d6a 0x173c11c86eb0272) (w 0x3f211cc62b0162 0x7940cb89bf02fe 0x8e611c891c87b3 0x3f610d821f01f9))) (q (q (w 0x1d436786ab0c0d 0x16bc2f980ef0d7a 0x3f411c81fd0cd6 0x3bc47687e88c57) (w 0x115c35285f30d7a 0x7ec0fe862b0cd6 0x3f607e85af0472 0x3f40b383d90481)) (q (w 0x3f611c81fd03f6 0x4fc0308431114d 0x8e20fdc16d0b72 0x1b9a07ec0fd08f2) (w 0x3f636f80fd0b8a 0x3f211cc4930471 0x192207ec2390d7a 0x79c29a822f0356)))) (q (q (q (w 0x26c2c280030fd2 0x26541f280070546 0xfb445e842307a6 0xbac163812f00e2) (w 0x6ae1938037060a 0xb7c003801b0099 0x2740ef80688473 0x23c02f81ec87b3)) (q (w 0x258c17a826107b2 0xc1416b842b055e 0xd9c330408f806e 0x23e047804c83db) (w 0xd741af812f0036 0x128c437886d0532 0xbac16f87590472 0x9860d58327006e))) (q (q (w 0xcdc03481d10085 0x24c048824b066a 0xb8c09781ed009a 0xe7445e8003118e) (w 0x6ac13084230702 0xdc182829b05d6 0x1d843354091864e 0x22f44dd809c8357)) (q (w 0x1124130c70702da 0x2e402e812f00ae 0x22f421142e38d7a 0xd9e1e282cb05eb) (w 0xebc1b7853b0bcd 0x195c1078640875f 0x13341d78042878b 0x7840f481c900ca)))))) (q (q (q (q (q (w 0x6402680d3012e 0x106c1ce88bd0006 0xdc182829b0702 0x1c419382eb06ce) (w 0x3045338994812f 0x4bc04b84230183 0xc9c048836705c6 0x982048c03705d6)) (q (w 0x30405c805d00ae 0xbac211891b025e 0x112204bc327006e 0x25c05cc8bd059a) (w 0xbaa04bc6bd05d6 0x23a05cc6bd0172 0x6c436835d06be 0xb7c01b823907e2))) (q (q (w 0x19b41fe86608037 0x81c0f3822f050a 0xa8c2c2809b0006 0x6c4ca8071000e) (w 0xf4c16f812f0946 0xb1c04b80b90846 0xc9c01b830505d6 0x6d40d881b90122)) (q (w 0x21ba00dc6bd033e 0x22f421183e50472 0x6c400d83270596 0x113a00dc2eb006e) (w 0x2004102408f861a 0x22f4166808e8123 0x2e6197844e812f 0xd7421582af12c6)))) (q (q (q (w 0xb7c16b886d0532 0x60452640c18846 0x1c035804d0146 0x6c17f80c113b2) (w 0xc9c04b84230a5a 0x293404187d68183 0xfc20c0c0a30136 0x11c0c0835f00d6)) (q (w 0x14ac16f80c1060a 0xc9c04b852d0846 0x16404840978036 0x1f5c00880830302) (w 0x187c00e8287149a 0x21bc06a8007009a 0x14b4211852b07ca 0xc9c04b82cb117a))) (q (q (w 0xf42026c01b033e 0x20c2b5820500c6 0xa9452687d711ca 0x14ac20d886f0c3e) (w 0xc04023883d0a5a 0x13400d83270606 0x293404887d6812f 0x60402a80590142)) (q (w 0x14b4295819f0836 0x10bc05c40558022 0x6fc24f814908b2 0x25c440782ed0306) (w 0x154211839d117a 0x7402380410d7a 0x14b429583030602 0x25c026801b064e))))) (q (q (q (q (w 0x19bc07485d28037 0x1363ee86628083 0x15635e8a3303dd 0x191a048c1b7136d) (w 0x8c0d440978716 0x3061c383bc8143 0x1d403f82dd0d4d 0x9dc0fc40d58da2)) (q (w 0x60e3be80dc8303 0x6a61a488cb0d4d 0x6c605b871105a9 0x33a0dfc10f13c9) (w 0x52439840cf806a 0x18ea0a4c16d0332 0x83440f42398666 0x27c022809c84c3))) (q (q (w 0x27e05880ca808b 0x69c29184950a7d 0xabe2308778850f 0x80216bc52301bd) (w 0xf4216ec21b038e 0x37a16fc3cf0fea 0x6cc097427984f2 0x71c538819705c7)) (q (w 0x17a4077804c838f 0x16c2026ca310b4e 0x7ba175c5b509fa 0x69c33842ed9496) (w 0x140c36e43018dd6 0x97447343338c9e 0x1d3c21384da86bf 0x15942218061124a)))) (q (q (q (w 0xd9e0ea88c9114e 0xebe0a587e9025d 0x75449380b70b2d 0x25840f281c887b3) (w 0x87c4a541c9816e 0x25840bc81c913e2 0x31c05b842f1112 0xf6434a852d0d12)) (q (w 0xd7c2e141c98a52 0x197410f858313e2 0xe1c19283bc86bf 0xf5434486950d0a) (w 0x1a2434b81c90d0e 0x14ca0e4c5290a5a 0x160c2e188e70492 0xe1c0e485a107ab))) (q (q (w 0x1a5429686890d0a 0x197434b86bd0a52 0x1af41c883d48393 0x11543e843d58cba) (w 0x21c493820506be 0xf542d085a30942 0x1a5c34a81c9018e 0x14a429681d50d12)) (q (w 0x9245318280810f 0x10c44f8878b14b6 0x28e410d821f0e32 0x19bc3968083040e) (w 0x1fbc45685d28393 0x1b8c05884d109fe 0x1e04217856d0ac6 0x75439680831472))))))) (q (q (q (q (q (q (w 0x7241afc6f10cde 0x236c00183bb070e 0xd7a1eac5290702 0x13440f3822909da) (w 0x804528813d040e 0x75402e8065040a 0x16743f1828086bf 0x1e042dc8083040e)) (q (w 0x258412481d5027e 0x15b4217836687b3 0x25840bc81d507b2 0xaa43e143679112) (w 0x14a41af836687b3 0x7242d9436787aa 0x7262948367018e 0x1943e2888b14a1))) (q (q (w 0x261c12e8249016e 0x10c40a5812f0f16 0x814100871905ba 0x14a40ea83ef05f6) (w 0x169c3648a330106 0x1f1445643678392 0x2c405b84d10b92 0x1b0427f856d0ac6)) (q (w 0x20c3c082fb085e 0x198c36485a706ce 0x72629481d50392 0x8bc0b183af0409) (w 0xd7c3fc896082c7 0xbee08483910432 0x22240bc81d502c5 0x51c35c416392c2)))) (q (q (q (w 0xd9e268843702ca 0xd7c4b0824902c6 0xbec37881d507de 0x59433042fb8a52) (w 0x9242688437028e 0x19c41af896102c6 0xfbc1ec83bb05f6 0x724045852903aa)) (q (w 0x9241b342fb80aa 0x2944032816286bf 0x239c2c185d282c7 0xe0446f435f86be) (w 0x7541f7816306be 0xbec2b480c70de2 0x14a40e4808b00aa 0xbee1c3836a8393))) (q (q (w 0x1af429681c9010d 0x11844b68a38810f 0x1a3404386910d2a 0x72427a81628393) (w 0x1c420e4c1310d16 0x1e044648a51085e 0x7ba1afc1fd03aa 0x7543c081b109ae)) (q (w 0x6143cc41b18d7a 0x4bc0d8816b1476 0x52c0e4835f03ce 0xfea0c2c68b03fa) (w 0x178a0d8c36302f2 0x69c141872d0962 0x9241b181fb0022 0x80432e86910d7a))))) (q (q (q (q (w 0xfec04381d5030a 0x6160ea81850402 0x197435e8a3f0bc5 0x87c2d083fb0492) (w 0x7941b18179142e 0x221c2dc820707f6 0x27c43c84185830a 0x22240bc83af0393)) (q (w 0x7f60f2814b03aa 0x1c643cd8455020d 0x79c4f884c31056 0x8140fe80b70296) (w 0x58c27a874f052e 0x41e0ea8201087a 0xd7e14080dd0bbd 0xd7c07182c30845))) (q (q (w 0x1d3c1ad8107003a 0x10dc05280570a5e 0x8a4103824903fa 0x10f40b181e709ea) (w 0x75410282010296 0x115425e8270820f 0x2dc0ae80110e32 0x25844ff878b1476)) (q (w 0x58c0f389f1020e 0x8040a58131087a 0x80451c81d5040a 0x12f43f6410783aa) (w 0x4f400881710912 0x2242dc81fb0262 0x6c44f8836302ba 0x5ec21e816303d2)))) (q (q (q (w 0xe209ec10707f6 0x12243f6891f064e 0x1122114c171085e 0x51c14a822902da) (w 0x13d421b84e30a5e 0xd8c0d881e9027a 0x5ec21e808902c6 0x1af40c2810707f6)) (q (w 0x7f44b04087810e 0x41e0ea8201040a 0xa1a09ec309091d 0x148c178417b806a) (w 0x7f60fd8200830b 0x58a114c8850be1 0x27fc3a281fd03ce 0x58e09486cd077e))) (q (q (w 0x7a4186834d14a1 0x15b20b1c3bf02c6 0x2dc44442718476 0x9c618683bf04e2) (w 0xefc13689130861 0x28fc2d642c384e2 0x81c10f85f10cd2 0x22240b381fb142a)) (q (w 0x92413882c3020e 0x9c60b183bf0a46 0x115c2d682290d45 0x285409c821f0cd2) (w 0x58c291816703fa 0x9c44b080a513fe 0x8240434139877e 0xfec443813102ba)))))) (q (q (q (q (q (w 0x148c09c801113fe 0x4e62f883bf04e2 0x4fc1b181b102e1 0xefc03088a70862) (w 0x58e1df85b90402 0x1d320d8c1c9025d 0x87c2da8671147e 0x9240f281790362)) (q (w 0xefc291836307f6 0x58c103813909fe 0x41c05b830c8273 0x4e628283bf0272) (w 0xdd41a386e50861 0x177c073857a82c7 0x17e2073c0ff0b7e 0xf940a340ff81d2))) (q (q (w 0x1d3407b86c90393 0xefc33880ff0baa 0xcaa07fc30d0a0a 0x14141df874d0392) (w 0x72607f84ff061a 0x7242e680e90e99 0x3fe07f84ff0cd2 0x72633880f70d91)) (q (w 0x56a0fec16b1045 0x44c1f6415b837a 0x8263be838e837b 0x36a00dc1150035) (w 0x9dc40c422984ee 0x9ae13584e684e3 0x31a13bc00f0859 0x22423540c789ca)))) (q (q (q (w 0xcae00781ee8587 0x14121b3c16d0881 0x18da1c7c30d016e 0x83c41b43af888e) (w 0x3fc37885230ce2 0x4e41d7838f0a0a 0xa6441c845a87ab 0x13144f884d909e2)) (q (w 0xa442668869047e 0xc341a68471099e 0x91c1218179077e 0xe3c1ea86d50a0a) (w 0x148c1418670847f 0x15b21eac19f0492 0x8fa1f6c505071e 0xe3c12180ff07aa))) (q (q (w 0x10c44a6423f8a0a 0x8fe1df830d047e 0x17321eac18907d9 0x26d412d86e30a0e) (w 0xfb627f83bf0a46 0x18041db822b015d 0x7c010830d0cfa 0xebc07f807f05ae)) (q (w 0x8fc27f85050272 0xfb41c180bb0a9e 0xe3c12186690862 0x3fc09c83af0a0a) (w 0x71200fc23f09fe 0x116c15282990dea 0x4940aa813b0706 0x582010c2350596))))) (q (q (q (q (w 0x8450a80af83d2 0x74012868f003e 0xc3407f83bf05ae 0x90c0bc86cd00fe) (w 0x4e41d7838f048e 0x148c1ea80110a0a 0xc3200fc23f09fe 0x14141c78243015e)) (q (w 0x6d43844021877e 0x3fc010812f0276 0x90c0bc86cd00fe 0x4e41d7838f048e) (w 0x148c1ea80110a0a 0x8fc27f801f0b12 0xc344a683be803f 0x13b200fc01f0862))) (q (q (w 0x1ffc371802188fe 0xd7408083810742 0xebc1c78869079a 0x13441ba84310f26) (w 0xc1868347099a 0x961df8139003e 0xe843ff80210de1 0xf341ae81010702)) (q (w 0x1e4c1d7838f10d2 0x133426883750862 0x7c001830d068e 0x9427f83bf0272) (w 0x1434321401f8e9a 0x205c2ed40218cfa 0x1bec4a98302804b 0x3fe28181ee815f)))) (q (q (q (w 0x40609c81d50e85 0x17cc2f7876b0ea9 0x17e209cc5e50bee 0x140c325413b8632) (w 0xefc0f741618d92 0x8d651a864a838b 0x18b211fc4a30e91 0x1dc31642d78a82)) (q (w 0x140433843198b4a 0xd2c4a7438f8cc2 0xfb603b898287ab 0x17da1f7c5270cdd) (w 0xf143114025804a 0xff600f81ee878b 0x138a20dc70109d9 0x14d40f7442d86b6))) (q (q (w 0x111e0428a468883 0x3ea224c3a10825 0x3ee2f385f90a02 0x1a4222dc7f70bd1) (w 0x1b22235c5f3006a 0x1962238c6ad0a02 0x11e63d185bd04b2 0x1ca409985410fb5)) (q (w 0x179c28085f888ff 0x6de0db82e28927 0xb4418f876d1061 0x3c423242e3913a) (w 0x119600e852081e3 0x16aa24fc98d0c7d 0x224c1b6863500f6 0xdb61a3886080f7)))))))) (q (q (q (q (q (q (q (w 0x166a15ac2b50991 0xad2250c5b50a06 0xccc22f8529120e 0x1414160889d0972) (w 0x1dec51180030576 0xad6278846d0a6a 0x128411a81090a39 0xc1cf86f2846b)) (q (w 0x1dec14d870d0972 0x4215dc5050a6a 0x148c00e83d71342 0xace15986448667) (w 0x1c4c1cfc0f706a9 0xf4c32986410963 0x1bac2588670897b 0x5841e984bd0a06))) (q (q (w 0x12c615985290a56 0x13ec26180b31065 0xfcc25882bf11fe 0xa4c14a82b50a56) (w 0x141429a85290ef6 0xb7c1a088ee856b 0x1bf421e86f50532 0xd1c1ca44b185a2)) (q (w 0x10bc25882e50e0a 0xef21cac2d10dfa 0x1be420683a301d6 0x10bc37a83950702) (w 0x1dec16886fd087a 0x141429a852907a6 0x19c2075c161056a 0x1b5437a85d50ae2)))) (q (q (q (w 0xad429a83d30a06 0xacc0b085290aa2 0x1c4c2a8439581d6 0x1902206c2b302c2) (w 0x1bd42de840d0206 0x58407583950c9a 0xad429a852907a6 0x40c23c828081d7)) (q (w 0x1bd42ea85230ce2 0x21bc075820702c2 0x40e28186d50a6a 0xe560b0839f0ce1) (w 0x58428185510e26 0x14ac159852907a6 0x6bc01b8590873f 0x148c44a82850022))) (q (q (w 0xe5410385030ce2 0xe7c16886fb0a56 0x14d42818103056a 0x40e29485510a0a) (w 0x2f2142c0f70c81 0x1c4c20086450612 0x1d41b642b5803a 0xdb646580df0006)) (q (w 0xdb400182cf1099 0xdb606e80a51196 0xec424f8223143d 0x37c052807506da) (w 0x14d43bd852301ba 0xd54142864d0a0a 0xad4081816101d6 0xf4c0b08355050a))))) (q (q (q (q (w 0x14a42a885050a6a 0x1da2075c52b0206 0x40e09681270256 0xea416780eb1079) (w 0xa1628285350206 0x15441c089090565 0x14ac0b082350a52 0x12141d94235850a)) (q (w 0x14d42958235057e 0x8d61b282850a0a 0xa162bc85030b21 0xc39382cf0ffd) (w 0x14d4075877b046a 0x58211ac1030a0a 0x14a429585510dee 0x141416882b3058e))) (q (q (w 0x11b415d42b58a6a 0x8d417980030972 0xaee3bd80eb0a6a 0x1284469852b02c1) (w 0x29417980030a46 0x14d407583cd06aa 0x1dec458877b046a 0xccc20380de86db)) (q (w 0x1fc16885230a56 0xbcc0018355093e 0x3ac29a8505046a 0x10bc244836d0ef6) (w 0x3ac1e6891904da 0x8d629a85050ef6 0xd0414c82bb0569 0x40c167877b046a)))) (q (q (q (w 0x40e29a850505a2 0x8d62de85030ba9 0x3ac081883d0a69 0xdac187812081d7) (w 0x8642fb4103877a 0x5c44ff41218b2a 0x1cec09a85f482e3 0x17e4249874d09fa)) (q (w 0x7ba15ac22b0312 0xad615a81f983f2 0x27a0fcc74d03f1 0xf6424c409f80d6) (w 0x7ba15dc1d70696 0x3cc2bb430f81d6 0x3a401243338c4a 0x1fc13c432d865a))) (q (q (w 0x17dc1c5859484f3 0xe2e0eb891286db 0xdea1cac42f04d9 0xf1a1cfc33d072e) (w 0xafc14c43a9867a 0xb3418e42bf890a 0x233415483a1072e 0xc7628e86408553)) (q (w 0x108a1cbc89b10a5 0x2604354413d827a 0x19c4419832b007a 0xf1e1a680b30767) (w 0x21ba1ecc2090c81 0xd341d9440d800e 0x4f4206809a8767 0x101c0728857117a)))))) (q (q (q (q (q (w 0x197401d83d901c6 0x16fc2ef8665003a 0x22f4391886e827b 0x101c07282e310ae) (w 0x824390866501c6 0x15c02e8641027a 0x16fc1d9834d016e 0x15e2ef801d078e)) (q (w 0x25740e0807f0951 0x256c41984cf0c4a 0x199c217834d072a 0x177c007836500ae) (w 0x17c1ca83b0801f 0x197c332842f06ea 0x20243384057801e 0x210c268872107a6))) (q (q (w 0x18c02e8641099a 0xecc05985bf016e 0x15c007865f068e 0x15c05b831c80af) (w 0xf44c0831c827b 0xd1c02b813d1066 0x176a007c00f0cbe 0x27a414c40578666)) (q (w 0x1bd4158413d933e 0x7641df42098686 0x2b41e042e3803e 0xc761778086815b) (w 0x92a199c3510135 0x8c2f9424b870e 0x40419743438b16 0x8140ac89f28203)))) (q (q (q (w 0x17da0acc43f0406 0x144a102c5b301de 0xd5c1994351859a 0x169428085b48667) (w 0xd8c11d89c486cb 0xc741df832f05a2 0x2dc52c423b87f6 0xece1e1843286c7)) (q (w 0x31c36484fd0d89 0x9944f588dd07ca 0x109c1d9826f0c2a 0x283403383f9025e) (w 0x5ac0e183d1079e 0xcbc168823b06c6 0xcbc05b831d077e 0x8ee3bd81c3863a))) (q (q (w 0xd3426685470401 0x75c00f81c301d6 0x3ae0e185350476 0x20ca0e1c1c30a69) (w 0x70c11dc06100ba 0x75c00f40eb81d6 0x3ae07581c3877e 0x19942f680e90b95)) (q (w 0xc76280844e84df 0xcb21b1c0eb089d 0x14ac07282070f82 0x1af42c0432d880e) (w 0xf0627e844e8767 0x92423c878b0021 0x16fc135c28104d6 0x164c48281090d7a))))) (q (q (q (q (w 0x81c111821d0442 0x17521e1c5290b7e 0x2741c443c7874a 0xe0446c806100b6) (w 0xdac1e989c309ba 0x14a408b83170802 0x45e29584070b92 0x270c0a3857f0ba1)) (q (w 0x1af42ea85c907a6 0x101c2e484010a56 0xc5e1e385bd0a56 0x7ce4c381f31339) (w 0x7cc1b5c73d0b99 0x1af42ea80371382 0x1d744874117822e 0x13f428085d10b8e))) (q (q (w 0x11ec08b80108713 0xc442e186bd0b7e 0x14ac2e485290b9e 0x45c27f8388822f) (w 0x14ac2e483170622 0x16f42ea85290b9e 0x1af44974117878e 0x2dc2e385d5062f)) (q (w 0xf1c2de85b7022e 0x17241e189d4822f 0x9aa1c4c1170a56 0x45c10385bf0a52) (w 0x5b41fe426b8712 0xe2408b89bb03be 0x14ac203826a83bf 0x164c232860684d7)))) (q (q (q (w 0x884112814b0b76 0x101c0ef826b120a 0x45c29585cb0b6e 0x35c08b41df8712) (w 0xe240ef80110b7e 0x14ac20385290b9e 0xe244a8811681af 0x35e06b85bf08f2)) (q (w 0x45e00881a704fd 0x35e295840701ad 0xe5a0efc4b308b1 0x1752112c26d069a) (w 0x8942e3844f0a02 0x13fc22740d781ae 0x171c487823484d7 0x122409a427f8a02))) (q (q (w 0x8d428085c704fe 0x17541b581ef01ae 0xd2c397837e81af 0x35e35e80d6826b) (w 0x35c2e883c10ba9 0xe0c3f4809c81af 0xe0a11ac06500b6 0x1a611a806900da)) (q (w 0x258a036c29b05f1 0x6b4156423589e6 0x9fe11d8430835b 0xb52156c2830cd9) (w 0x20cc197436b80ce 0xe260338383877e 0x7121cbc2ed0c39 0x144437743c38d7a))))))) (q (q (q (w 0xe4422784ed0a66 0x19b42d886bd0432 0xf66488866c878f 0x1a4c2a584330ab9) (w 0x1a9c29486e70e26 0xefc1ec838108d2 0x19b42d881090812 0xe5e1cb83c70dda)) (q (w 0x42430d85170ddd 0x1a6c30e866d034e 0xf1c3768397089e 0x7ba05cc0b90b62) (w 0x14b4362410981d6 0x225437343978172 0x19b4021861d072e 0x1bb405c869c872f))) (q (q (w 0x19b42d883970432 0x866358866c8173 0x17421cbc7251179 0x204a1e3c3e504fa) (w 0x184c4fa43d9892e 0x10c336861d07b2 0x86429686e70dde 0xf66227832f077e)) (q (w 0x204c1fcc5150505 0xf6408a84230612 0x10c336861d0d7a 0x1bbc36880b9072e) (w 0x113c10c852d0dce 0x14b437786e7078e 0x1874227832f0086 0x2198cda)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1787965338231586822),(1,1753174),(5,14361845782),(7,1094503916765306944),(8,11677450286),(9,1121524415823536303),(13,8412728721339046895761),(15,15704932475),(16,128655343706179),(18,136351656124446),(19,79170139185167),(21,1825612478804273427332050008104975),(24,806192165813674015),(32,1116978477548183583),(33,16241279009),(34,65288783350142316842197135),(38,15033630753),(42,1835104),(43,100065222246433),(52,534846620821112814623561818262),(54,109406709170190),(55,7859258829188887683222),(61,69519949927279535533473871),(67,133603213631566),(71,1917146),(72,1085494515534741673),(75,544983388365709337),(79,6936818032816577257612),(80,4169428061659701960721),(85,127001244287006),(86,4501415426636164587551),(87,8744783628215493673102),(92,133052585148530),(94,1058466322915647630),(96,544988887400505376),(99,126456119107681),(103,599197437569307562045134463007),(104,119861063303371),(106,599232802117798418224710410263),(107,1277980),(109,279240771163602966),(110,279240771163602958),(111,279240771163570190),(112,279240221072211982),(114,10470228001),(115,10470162465),(117,13893034107),(120,3579060206901097914393),(122,15033565217),(124,62871669612204502599975048),(125,14631223326),(126,1080966727188471920),(127,8389115963),(128,128657491681403),(129,1010196854678518973768973959200),(131,1094477526070411414),(132,13893034046),(133,8671005645374336917646),(139,6419975880147105972280),(140,927820696397815889),(141,12550840477),(142,34456821090472030252384262),(144,1116976274834137118),(154,1094501717473943702),(155,16376553698),(156,74962256289207965280682014),(157,79173159346191),(158,8966176092744169758924),(161,133605830910135),(162,8486322025807343861928),(163,133605428519099),(164,1058448728514699406),(170,128104850071694),(172,8597025012095827361942),(173,8892371075658583056529),(176,123157785567328),(177,73450877604221746274427030),(178,563013731606028348),(180,1058442131310518414),(184,73450877464594764998754476),(185,73146874838493114969554976),(186,544988886527975456),(187,1026919682966642856),(189,3793251339715486237786613404139551),(192,516151),(193,265729972281491470),(194,4538444013425616412704),(195,614090803558139179633424580776),(197,71032804604059206840443037),(198,292760367212609550),(209,995364245313847356),(212,599229175487787393700159807502),(213,131951865233441),(214,8486475169637500330190),(216,1094473677444317352),(219,1085492866602901679),(222,8301958157414907936913),(223,65289410557456870878118033),(225,15704973435),(226,16242262078),(227,596756014607177867081553363110),(228,123153624080415),(231,73450656103665879947215002),(238,4538425995178212163624),(239,1085494518957351078),(241,1040455772025569327),(245,117659959230487),(246,119857237147681),(247,999486),(249,8670811983992618975386),(252,1916958),(253,73449143452635238231269527),(254,1085496717980688557),(255,103916131229862),(258,1116976278525190177),(260,1026941125859541149),(261,136351656902713),(266,71031291772808704465240096),(268,133056007880818),(274,136355751149787),(276,247715573772009494),(279,16376553623),(280,9150666051479267631279),(281,103915862761628),(282,9187573052624927924434),(284,73146727507738756750254118),(285,129207314800791),(287,72544220164525770350887084),(293,544988887064920134),(294,292766415130451997),(296,1058448728716075159),(298,1062978718233125037),(299,1085492868750647441),(303,4501419935184131153951),(304,292764215704543257),(305,9150548933144977547322),(307,8389140539),(308,292766964819157017),(309,1024107),(310,16309305499),(311,15369207841),(312,2914833287466285522966),(313,436881601528569878),(315,927837185045168150),(316,3209981192645638348814),(317,85768417288256),(318,4612194960922563051549),(319,1035952723563503767),(322,102264246067216),(323,3793251339715486174726322009661454),(328,1121529911972421813),(334,72845455256526777952116878),(336,8966158060200966676649),(340,596758131850878352945637957782),(342,8928737576121830604832),(343,4464621029225151258671),(344,120960977617053),(345,113262180917326),(346,12550791198),(349,1094503366741582007),(351,8670996655769617293516),(353,1035946125621125294),(356,12175328519691929477130),(362,1053962723422486682),(363,119858982248502),(365,101167352111273),(366,842273747780182166),(367,8265127745504016564378),(368,130307833028780),(369,15705006203),(371,1094503916765667511),(372,8892398125847945208020),(373,133051108515864),(374,999471),(376,4464404833902378016800),(377,1094495670428696791),(378,68917073743773313178796185),(379,360331405596942367),(380,43435675926542),(381,544988887064903712),(382,73448811145478948190920730),(384,131949717233711),(387,1053962723153895575),(390,15705260155),(391,16711630910),(395,8389353503),(396,8043600154838469697559),(397,1085496716705767622),(398,1024091),(399,1026944424327389391),(400,1035948325248549047),(402,123159127375905),(405,999488),(406,842258896587792417),(407,16242131067),(408,1026944424327389329),(409,7859263322892843270280),(412,819723307741085710),(417,1080943082922696719),(423,123159932780577),(424,8670987641972487307438),(426,12483256350),(431,2287666511906099904526),(432,1117024664621293736),(433,1695927),(434,119856968982552),(435,8670987630975357657242),(436,85770228736031),(437,1053962723153830042),(438,1116976276444995614),(439,48384350666774),(440,47834259308566),(442,1094498968963571890),(449,1089986572437373051),(450,1044962122311327951),(452,1089984921290883195),(453,1094501715326394523),(455,14630740032),(458,133606435250331),(463,1094492921246458006),(464,1026940026482163865),(466,1024059),(468,133605831139541),(469,134702725243050),(471,128655075270710),(472,8966144560948835467414),(473,942171),(474,74961665925842512922214550),(477,1117015867252736089),(478,53332488683552),(479,16242262139),(480,1024115),(481,1982698),(482,1116994974383554617),(484,4169401060405050613791),(485,8412701705241055789210),(490,133605831139515),(491,927843786074480655),(493,3800470679781707800623),(502,2914833287466285522969),(503,136354475212833),(506,1094501167718318230),(507,4464575989931483717654),(508,37783470252927391931695136),(509,12617998487),(510,15704932414),(511,4169401060405050335257),(512,53332488618016),(513,3800421135787424604191),(514,113259361976353),(515,15033663521),(517,1040432681274695830),(519,6715173337014974275610),(520,53332488683600),(521,7969961801733878521992),(522,1080977166776803358),(523,292751570045681678),(524,1080949679992578107),(525,614090803299551452793926451256),(528,508942496047685664),(532,194621209395299),(533,14430150809),(534,136355885293748),(536,15705358563),(537,16242229475),(538,16242262243),(539,136355885326525),(540,1121523314097250473),(541,391843957598208031),(544,14631256126),(547,7932928700348474990728),(548,68916704736807853516595336),(550,123157785034785),(551,122),(553,128106460790951),(555,118209782366374),(557,1008919572671488015),(565,1080977167783157775),(568,123159933050976),(569,1117024664621220008),(571,927841582420713487),(572,102265050898493),(573,8187813935),(574,1116992773347090489),(575,8486484158688973414439),(576,5756068732227681468438),(581,133603280773277),(583,463918595744325646),(585,14630739998),(586,698092029250625550),(590,129208119345182),(591,102266796204086),(592,102264782938136),(593,131957301805228),(595,824254950418817166),(597,1085492866602901649),(599,4464621008333423632416),(604,8486430117692468551751),(605,16443449524),(607,136347294523422),(608,4501523521823851372599),(611,1089970077414260850),(618,72542264296171569928200206),(621,9187573048776301314216),(623,136355885498548),(624,134706416558269),(625,136355885252788),(628,1040455772025569454),(635,1080993118353318063),(636,6419822756108494430234),(642,15704998011),(645,1080992568060108912),(649,1058470170803519662),(652,9150404751430273728542),(653,3837386685927263756335),(654,8254914619),(655,5030631863957386563715866889134251),(658,72543149586752627638919200),(664,3209999211442194341917),(665,4464548950739855573017),(666,14631256187),(667,1842008533760032774),(668,15089887040847405711394),(671,56523849801464234482458638),(672,100063813263414),(673,37783470180869797893832736),(674,12617998506),(676,4612231007314721300512),(677,127008090284239),(678,1008906376451637281),(679,391843406298734618),(680,131953878589552),(681,127005942538415),(682,508960089509019662),(683,36573806509518714615291935),(684,15052993570294320398402),(685,121502545149984),(686,1080993118353580239),(688,1085496717980950733),(690,133605831123122),(694,1053945129088696474),(698,120960977158219),(703,8389550142),(705,563003285641371677),(732,1094477526137757862),(748,131957099815024),(750,8389353534),(767,131956026073200),(770,1058459725644046478),(773,292759816382890001),(774,1117005969499996217),(775,1058460275534569670),(776,1085496717980852429),(777,129207382008015),(778,8855495625551522644155),(779,563016481593065532),(780,67707852753721205614714937),(781,292766964349526048),(784,2914864804417272725521),(808,128655343722619),(844,111605799575566),(846,136905438937184),(847,2914878323462559227926),(848,69822218100018308717183008),(855,599232802376341099175820443793),(857,1040434330542137494),(862,63),(867,133057081180274),(869,65892213116164768994426940),(873,37887480728195765903539943364824760456),(877,9150620988537844391975),(889,1094495120471548102),(890,1026942225773822109),(891,508960089509019718),(895,463924642386993199),(897,547232368480420023590592848008),(898,8671005660219488985293),(901,7969714102104837243016),(902,1094503917638443206),(903,544999334170386520),(905,508960090381475872),(906,8412728729038447386839),(907,4169256924873861881881),(909,563003285842837578),(910,544971292731129894),(911,16242131006),(912,1058466873409683663),(915,1094495670428688586),(916,126458467934310),(917,36558171682005433899783182154179158156),(918,133603012305049),(921,1094477526137757846),(922,8670983144970466771151),(923,644048833722179610),(924,8117288054694379421836),(926,8389484606),(927,8523413693780991590574),(928,1491007),(931,124801482539046),(932,8707921672962785788108),(933,1053944579600900150),(934,15704481822),(935,136355885252793),(936,1026924631440031901),(937,4169256924873861890073),(938,544997684231585830),(939,544997684231733304),(941,725165861937872960),(947,3210012722241076453390),(948,837768498281513083),(949,1035941169831927838),(957,16241868923),(958,516155),(959,119856432111632),(960,1040432131183337622),(961,9150593984536427307062),(962,1117015865104793657),(963,1026942225639629000),(964,98967590600828),(970,120411020517526),(971,213862662881379),(972,1094504467595583658),(973,1094503917571162290),(975,292764215570333721),(980,69823878784448976383066262),(985,508942495175229454),(989,216198623187427342),(990,2914864804417272758289),(992,102816686727321),(994,123159933321309),(995,127001982623774),(996,4611978786491785805853),(997,563003285842886688),(998,120406858686539),(1003,136351858475181),(1007,12349530278),(1010,8486511180284925698087),(1011,9150422813660022513722),(1012,102816753819802),(1016,36573806464468972835561497),(1017,1053944579131490446),(1022,8670987648569691291822),(1025,544999332492271641),(1029,1080992565912625264),(1032,1058448728581857422),(1034,129207784546474),(1036,2914864812663677116438),(1037,120410953302203),(1040,4169256920475211390990),(1042,120960977617083),(1043,113253993013263),(1045,103915594293390),(1046,96218677321870),(1049,1058466323049865370),(1055,8929151952371149709393),(1058,4612231017210728382493),(1059,1026944424662982860),(1060,972895730905194646),(1061,1013428127551529110),(1062,1094495120404332698),(1064,47152719195987748541956156),(1065,1117026313418997970),(1067,1058469622188753101),(1068,702630265642000443),(1070,118761685475478),(1071,4612235524110098907218),(1072,8412710711340798935190),(1074,118211594494102),(1076,120410617782426),(1079,1026944424931451080),(1083,680086977596620831),(1089,1035928531555958934),(1091,1094477526070509718),(1092,1094477526070542490),(1093,1103450636370542652),(1097,463919145969926223),(1098,508942495779250208),(1099,1094495120471548054),(1100,123617277192009961460531234),(1101,1094498968963555482),(1102,1058466322915647686),(1104,4538335941879778246681),(1105,1121523315976560841),(1109,73752592536779443454320793),(1110,4612235521359776063517),(1113,8670992143371883397274),(1115,563012083009732682),(1116,62871485144761566481203340),(1118,1026944424662892697),(1119,4612235521359708954653),(1120,460569009612024922585177374778),(1121,1040449725517127830),(1125,391843406298734606),(1128,846779546632380594),(1132,120960977658043),(1134,1085494518957400233),(1136,601709892008019875145216278732),(1139,1094478076094898333),(1140,68725987041342),(1141,8375664084311025746090),(1144,810742502201974899),(1145,136355885252797),(1146,1040450275608510671),(1147,1121529913046376658),(1149,544997684231815238),(1150,8966198612941531087050),(1152,118761685926067),(1156,508960090113040416),(1158,1121529913046393045),(1159,133605361270971),(1164,133605428519069),(1166,102816619479190),(1169,117655999504470),(1170,14161477815),(1171,1117026313418735794),(1174,1035945575864393792),(1177,73450914556265487358607560),(1179,8670996655768945770638),(1181,118761685827735),(1183,824258249557745814),(1184,74962366992199753001500882),(1185,1094504467595583690),(1186,133603213525146),(1188,9150666051479267508390),(1194,129207717552333),(1195,1094502817254269082),(1196,1117019159747502185),(1197,133605831172279),(1200,1094478076094898330),(1202,133603280773274),(1203,1089995918286594247),(1205,972895731106570441),(1207,391843957598109727),(1209,614091710584585833374241325254),(1210,9150688574425945243852),(1211,7637866377304058322998),(1213,1094503917571063974),(1214,1013428126947156118),(1216,1094503914618085530),(1217,355810211233259542),(1218,539796867865449282692048142365),(1219,1058448728716075162),(1220,1094503917571096746),(1225,1080966173405634672),(1226,1026944424931295389),(1227,102816485294234),(1228,819754099772031030),(1229,123707272855606),(1230,1058449279075868826),(1234,1085463728604979342),(1235,1044962122311000233),(1236,8670987648019868508330),(1237,8670987648019868377263),(1238,8117414171977224265876),(1239,9150593984536695742522),(1240,995364245246730300),(1241,133605831172283),(1242,1121529913046163637),(1243,1040428282691272873),(1244,3357586662186302021646),(1247,101716571013289),(1248,842269349196808334),(1254,684613671666475032),(1255,1040432681274720431),(1257,1008923972597653593),(1259,1058470170803527855),(1262,131949650665584),(1263,136347697217651),(1265,9150679559526753444023),(1267,990912328639144093),(1269,136355683197048),(1270,4929207435027467398317500863725768),(1272,124806650757288),(1276,129205234262191),(1277,990912328102273181),(1278,68915671624569631903293594),(1279,1094478076094898346),(1282,68613513974664914764382374),(1283,1080993118353236138),(1284,123705259655192),(1285,123705259589656),(1292,8486430115490425069607),(1295,963872585039691799),(1298,1094495120404390089),(1299,134156727763095),(1300,4169428084752130891790),(1301,355825057190371342),(1303,4464621008332886638617),(1305,15033393248),(1308,1094498966815842487),(1313,355810761995763743),(1319,1035911484024561697),(1320,1099011913835569335),(1321,14497276083),(1323,56825306493165181198278796),(1325,1058448729051619482),(1328,126450683093025),(1330,1080983769819603056),(1332,136354072584312),(1336,1085468127255675049)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2555587 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8643628311019d 0x33e30e866d034e 0x6a605b81a90705 0x60c00e80d504e5) (w 0x19543fe80a70866 0xefc10c80430d8a 0x1a4c075863b065e 0x2dc49b40d5819e)) (q (w 0x1a4c1df832f0da2 0x6a20c1c0d5019e 0x18ec06a8183003a 0x10c067869301d6) (w 0x259c30a40cf865e 0x62c1498323113a 0xcbc1df86d105a2 0x15d42aa40d58ef6))) (q (q (w 0x1a4c01a83c907a6 0x17443bd80b501aa 0x864362832f019e 0x7bc30e866d094a) (w 0x1bd406640cf8d7a 0x1ac04d81bf007e 0x43c39540d5821e 0x60e04282a8821f)) (q (w 0x1f2c1e986130d6d 0x1b141c380430182 0x2e40c186a70432 0x33c37386ef0da2) (w 0xb7a0c1c44f077e 0x184405b82bf01aa 0x8ec0c184330a26 0x86436880bd05a2)))) (q (q (q (w 0x113c1df832f0172 0x1a9a06ac0cf0dce 0xf4431d834904f2 0x1b1430e80b7018e) (w 0x113c19782190086 0x187406a8693006a 0xde20c1c44f0ef6 0x1a9c1d0834900da)) (q (w 0x1b440c182c70806 0x35434980350172 0x10cc2b086d90c3a 0x1b9c227832f077e) (w 0x1a4c0218877019e 0x1872036c61d01aa 0x10c06a86931306 0x24720c1c07501ab))) (q (q (w 0x6ec0fe84b508a2 0x1dec16e84c70936 0x2e61df80b902b6 0x62e10785430779) (w 0x1bbc0c583810f29 0x86402186c50d7a 0x1fc353866d065e 0x113c0c180b90c76)) (q (w 0x1b406a80cf0dce 0xcec17d86a680db 0xcbc10c80430d8a 0x1b4412b8309089e) (w 0x2e606786e700da 0x125406ac69907a1 0x1a4c01a80b90307 0x1af403683090652))))) (q (q (q (q (w 0x33c37380430c3a 0x1b9c363844f065e 0x145c30d406d819e 0x1bbc0f781a50802) (w 0x10c362861d0d7a 0x1b42c682190cda 0x2f2067c3090173 0x1b1405c883f0072)) (q (w 0x33c1e1806d0432 0xe62fa86bd0e3e 0x942036c0b71339 0x2e601c83c300be) (w 0x802067c6bd0559 0x8540b9418b8446 0x83c02180390d7a 0x69609f80c682e7))) (q (q (w 0x6a60cd84530609 0x35210cc77b089d 0xe24349831100ce 0x204405b801d130e) (w 0x113c1df832f0432 0x69411c40d58072 0x2dc0cb89870262 0xe41df832f02da)) (q (w 0x1b9c29486ed0ef6 0x356336844f01aa 0x3540cf8043019d 0xefc01c806d0492) (w 0x113c3bd844f065e 0x1af439e86e080db 0x1b434e40cf8dde 0x10c35e86a081ab)))) (q (q (q (w 0x10c0b9863a8087 0x1954377866d049e 0x10e37380d50dda 0x18ec29581730dd9) (w 0x19b4377806d0d8a 0x5ce0bf88ea81ab 0x35409f8a050815 0x10c27b816d0172)) (q (w 0xe402189f90072 0x33c03686c50a5a 0x1dec29684f68087 0x1b43628039077e) (w 0xe622780430866 0x65c4e781730481 0x27343874043827e 0x16942ee85b480db))) (q (q (w 0x183c1b988570173 0x168435e85a9108e 0x1af439e85b4819f 0xc7c06780d58b5a) (w 0x33e1c985a90b42 0x1b62d9806d0071 0x27b40b9c6bd0171 0x16a41cc838100da)) (q (w 0xe6c2d580cf05de 0x15fc01c406d9416 0x25cc1b98940819f 0xe641cd85a9019e) (w 0x16d4296806d0726 0x1332036c0d50d7a 0x7ba067c35d06a6 0x120210cc6bd0942)))))) (q (q (q (q (q (w 0x1b444b83e500ea 0x1af405c85950d7a 0xf4c30b8a088447 0x88c11cc5b50072) (w 0x2e61f280b88447 0x261c183423b8d7a 0x168440c80111202 0x225c43782a300ea)) (q (w 0x2a42d286f3068e 0x16542d4859301ca 0x1b435e80a50432 0x86611182390476) (w 0x86412c80b90b25 0x2e62ce86bd0b6a 0x113c17582f306c9 0xe2036c06d0172))) (q (q (w 0xdd401c40b992f6 0x7ac03b806c8433 0x8e626780388447 0x1cda11dc54f0005) (w 0x19ba128c5f70d7a 0x9440cc819f0506 0x2942a282490d7a 0x10605885f70082)) (q (w 0x67e197879b003d 0x1af4123838903dd 0x7ba020c041128a 0x18f40c0894513d6) (w 0x9460b6824703a6 0x94405b8a6903dd 0x251401c42738d7a 0xa0e1fa803884f3)))) (q (q (q (w 0x132c2b288f312c9 0x113a154c1d904da 0x19a2139c27305c6 0x19c2156c6710e7a) (w 0x1c07c42df874a 0x51c20e83e310de 0x140433481ed001e 0xb7c320844f09fe)) (q (w 0x9bc07180e906d2 0x101c06b80e501ce 0xad4196811681f3 0x17cc35e81ef06aa) (w 0x3e42fc85df04b2 0x3e6203852d01ae 0x45e2d684ff0b69 0x7b634b84ff0d1d))) (q (q (w 0x9be2c380f30ccd 0x15ba16fc2df0c81 0x1652191c57301de 0x416191810501e6) (w 0x27c2191c25d1359 0x1e6401c432d84b6 0xdce28086968677 0xe21a3c3470071)) (q (w 0x74401c41cb8396 0xdd6265803883a3 0xe21bcc4cd0071 0x76401c4383885e) (w 0xe4e25b843483b3 0xe219ec33d0071 0xd1401c43418682 0xd361a68038868b))))) (q (q (q (q (w 0xe21a5c34b0071 0x12dc26f41d583aa 0x75e0eb8038872f 0x10ca1ccc84d0071) (w 0x226c01c439b896e 0xf1e42980388787 0xe21e4c8870071 0x1c3401c43d99282)) (q (w 0xfd62b2803887c7 0xe2201c90d0071 0x1bcc01c440b9286 0x4de09b8038881b) (w 0xe2213c90f0071 0x23f401c442f9232 0x10d64da80388867 0x138221fc9b30071))) (q (q (w 0x238401c4453896e 0x11a64f1803888cb 0xe2236c9270071 0x27fc01c44819266) (w 0x12562dc8038890b 0xe224bca510071 0x1ccc01c42918522 0x129644b80388933)) (q (w 0xe2254c9570071 0xec401c44b1944a 0x12ce51c80388763 0xe2173c2e70071) (w 0x262401c422f845e 0x51e0a38038897b 0x1dea261c72d0071 0x27b401c44c5896e)))) (q (q (q (w 0x13264ad8038898f 0xe2136c26d0071 0x1c9c01c448b8916 0x133647380388997) (w 0xe20e7c1cf0071 0x136c01c44cf9112 0x136625b86ae89af 0xe226dc79b0071)) (q (w 0x258401c41fb83f6 0x21e043803889bb 0xe217ec2fd0071 0x41c01c41b18362) (w 0x71625b81c4820f 0xcba0b1c1630071 0x12dc1df432f896e 0xbae25b82ea877f))) (q (q (w 0xe226fc8f70071 0xbcc01c42a18542 0x5c60b8803885e7 0xe2270c4b70e3d) (w 0xf5401c42bb8576 0xe561ca803887ab 0xe209ac1350071 0x3c01c413d827a)) (q (w 0x13965138038801f 0xe2273c9810071 0xe7c01c43a98752 0xe2e1c58038873f) (w 0xe20a1c1430071 0x8d401c4225844a 0xe2625b8388846b 0xe2067c0cf0071))))))) (q (q (q (q (q (q (w 0x3e401c42a98552 0x3e620c86528073 0xb5220cc18103dd 0x60417844b7868e) (w 0xef61de862e89e3 0x13ce31f87410afd 0x176a27ac5dd0c59 0x141e2dd862501d2)) (q (w 0x22f2286c54d0c49 0x18cc02e850d037a 0x38c04c80a30a0e 0xde2051c50700d6) (w 0x1d3c289c06500c6 0x153429581bd09e6 0x189405180950a0e 0x7944cc4095852e))) (q (q (w 0x22f42a6451582a2 0x2563128633012a 0x314290c3310845 0xcdc12f40c580e6) (w 0xfec11780030c46 0xf943168501010a 0x1d3c21183d30192 0x31404d863f0662)) (q (w 0x31607186330a0e 0x1d04319820909e9 0x31414a85070c7e 0x18942ed854d0a56) (w 0x1ce2062c0950146 0x153428380e307d6 0x826051808d018a 0x295c3eb851500a5)))) (q (q (q (w 0x153402e852b0662 0x23428380e30c66 0x28c06286250412 0x141c04a80e30e16) (w 0x34c4798512811b 0x24c279810f074e 0x143429589950846 0x18cc0248047007e)) (q (w 0x234003850701c6 0x11e0f28226807f 0x13c20f805d0139 0x1941bc404981c6) (w 0x13cc0f481e1012b 0x11c024817f1332 0x14ac01f8005017e 0x148201fc507011a))) (q (q (w 0x1c4ca80730126 0x6402582f48093 0x332049c007132a 0x12404980d3007e) (w 0x141c0718633132a 0x15c286808d000e 0x176c0778624807f 0x188a01fc03f0b32)) (q (w 0x126312863f04ce 0xb5a02bc3e5085d 0x27ec316408d87ca 0x12b2051c50112ee) (w 0xc5401f81ef07f2 0x18fc35e8625035e 0x27ea05fc52d0c72 0x23422740c5859e))))) (q (q (q (q (w 0x43e1c184f681a7 0x2fc31480a30c7d 0x1af40f7804901a6 0xeb4232807a8147) (w 0xcc414c84230702 0xd1c1a086290006 0x279c1678977066a 0x14041d7862d13f6)) (q (w 0x15dc089844f011a 0x13cc024863f0146 0xb8425a407b8c66 0xdc19483030352) (w 0x28e4658002811b 0x2fe09181670289 0xec2069c27503dd 0x44e10c826d00be))) (q (q (w 0x1fcc30141458c66 0x58c515801d08ee 0xa6416582cf0c52 0xde414d82b906b6) (w 0x18c2ed837f094a 0xf34163814700ba 0x51e1a386330996 0xfc31987150779)) (q (w 0x58e0a383d30702 0x5141a388f504fd 0x12920d4c163094a 0x1220d7c16300ba) (w 0xfc4c1860309ce 0x176c0d4862900ea 0x1260b184a5035e 0x16ec12983af0345)))) (q (q (q (w 0x10c4153863f0dea 0x18cc0b1840d028a 0x13442724145828e 0x12941a38623028a) (w 0x124183804902c6 0x1260d48163094a 0x1a520a2c155025d 0x1a1c34486970a92)) (q (w 0x5563658670828f 0x58e23c88590ce1 0x68e221843d026d 0x68a0d4c3e513cd) (w 0x4ac093812d11e2 0x14ac0904127889e 0xc9c08a84228257 0x68e07b866a825b))) (q (q (w 0x19020d7c9d30de1 0x25ba0b1c16308f2 0x14642ef41e18266 0x826030896a83d3) (w 0x6ba113c4c503dd 0x6be27584ef09a6 0xe82129c1270531 0x49c18f425f824e)) (q (w 0x9fe093884684cf 0xf6214cc1271179 0x49c09742a7824e 0xae609386f4825f) (w 0x1ea2165c1270795 0x49c19842e1824e 0xc0e093878685eb 0x2182183c12713f9)))))) (q (q (q (q (q (w 0x49c1d84315824e 0xcc609384c6863f 0x12aa0e7c127039d 0x49c4ca4337824e) (w 0x95e093825686b7 0x135a1d0c1270da5 0x49c3a843a7824e 0x6e093801a875f)) (q (w 0x71a0bbc12702ed 0x49c05741c7824e 0x6de09381b6815f 0x4f21d8c127126d) (w 0x49c15f413d824e 0x24e0938092857f 0x44a1dec1270891 0x49c0a24113824e))) (q (q (w 0xa2c45b8682824f 0x1fc0054145851e 0xa3c42f400b8cea 0x92c33c43cb851a) (w 0x14a434043d98d02 0x106427f868287f3 0x10661258674881b 0xf2a005c00b0bc1)) (q (w 0x142426043cb89fa 0x1a0a20fc28d051e 0xa2c056443d8a06 0x14b41ec40ad851a) (w 0x19d414682890a52 0x19e438d868287b3 0x19dc146828b0a5a 0x103433e83830226)))) (q (q (q (w 0xf2c34143d987b2 0xf661ec85290d02 0x19dc221c0850949 0xe041c8859f11d2) (w 0x14b433c85290d02 0xc4c2be43918d06 0x265c25a8411066e 0xf1c24484830ce6)) (q (w 0x12a41cc88330962 0x2d41e982b907ce 0x190a15cc34713ce 0x23a433b82b901fe) (w 0xe4434185830b82 0x14b433c865b0a52 0x23a408986768573 0x14b433c82b90862))) (q (q (w 0x1a0c1e584190d06 0x14b40c086810cf2 0xf6414682890a52 0xa34144824a8627) (w 0x2b628780ac8497 0x1822146c41f0c85 0xcde14782890dfe 0x7ba1c8c30f0d01)) (q (w 0x23ec34043c78042 0x9d42bf86828797 0xf6627e868284eb 0x19da13ac2750c11) (w 0xe0c3418501087e 0x19f413a83370cf6 0x34c3044275881a 0x1bda13ac27501a7))))) (q (q (q (q (w 0x19e219bc28b0512 0x10f4069440d8dee 0x1cfa069c2750c86 0x3fc34142758706) (w 0x217207fc6430d7a 0x34c07f84e700ba 0xf1c21883d481ff 0x3fe35e80ff078f)) (q (w 0x12ea1e3c6bd078d 0x76403283790756 0xf56069816d09ce 0xde4268870f0721) (w 0xc4c33f867b00c6 0xf1c1ea83810d7a 0xd2c419834b01fe 0xf5432180ad0cee))) (q (q (w 0x2c2f080ff078e 0xcbc16889d68017 0x1af406981ef077e 0x2e005839b051a) (w 0xa24056c52b0795 0x19ec189867f051e 0x19fc1458289081a 0x2e00586730626)) (q (w 0xc4c087843d0c85 0x76400f40d381a6 0x2c1ec80d30042 0x44a005c18103de) (w 0xe0c26440218706 0x19f2069c00b0c4e 0x19fa069c0d3028a 0x19fa069c0d30a5a)))) (q (q (q (w 0xa3c144852d015a 0x21a056c0d30cf6 0x19e40058627066e 0x42433940d3815a) (w 0x34c321877d066e 0x2b433c800b0c4e 0x1af415c40d38cfe 0x4d419040ff81a6)) (q (w 0x189c07f82bb0112 0x92c1fc400b8016 0x19d406980ad0cf2 0x126c12a400b8016) (w 0x124453889f0815b 0x23ac23440ad815a 0x3fe28082ec81a7 0x1a0c005831d0ced))) (q (q (w 0x4260eb83f48017 0x1af40f783d90015 0x4d605b8a5a8017 0x25d424681950609) (w 0xa54219813705a6 0x14ac23983610526 0x2e41f1814f0a5a 0x11b20a2c38309d2)) (q (w 0x50c0b781d70252 0x2e40a2813f0706 0x25d409b40b98a56 0x2e419d881505d2) (w 0xf8c0a281090a56 0xa9416940b98706 0xe0c40a84bd04a6 0x48c0c341098172)))))))) (q (q (q (q (q (q (q (w 0x14b42518a070332 0xcec0eb82d305fe 0xa5405c8815097a 0x14ac1c1810907ea) (w 0xa9416682528213 0xa9c1a582aa8253 0x1d2414981458a56 0x102c05c83830252)) (q (w 0x4bc09389a68253 0x75c0e8851f02de 0x14b417f81d90a56 0xa5414b83f50e92) (w 0x2e41c1840b0252 0x14b421941278212 0x49c24382970253 0x51405c414f8212))) (q (q (w 0xa4c09440b9829e 0x4a60848127090e 0x504092852b09c5 0x94c0ca83510286) (w 0x2e40578383026e 0x42409384870252 0x11bc27140af829e 0xe9c4a44125824a)) (q (w 0x2bc09b8459024a 0x4a412980b90c22 0x424093817d029e 0xcb40e740af8706) (w 0xcbc09a83be8173 0xf942114109898a 0x49e0778270824b 0x17e4074810909f1)))) (q (q (q (w 0x148c05280b10baa 0x3ac34b8671098a 0x224170410989fa 0xcbc094c2c30692) (w 0x4de0c4810901d6 0x420a0c2f50845 0x148c084813714b6 0x2362084c4c5077e)) (q (w 0x91c02f8067062a 0xefc19782cf098a 0x206c19784c5016e 0x64209bc32f098a) (w 0x206c19741458a46 0x117436e414f898a 0xa6c0a281310266 0x574084863f05f2))) (q (q (w 0x4401a8489058e 0x148c262813702da 0xcbc0a782d10d2e 0x19c2084c4fd077e) (w 0x4242fc413781de 0x265c097410989fa 0x5160b681491382 0xe620a4c34b06f5)) (q (w 0xcfc037414f85a2 0xdec1ac83b480df 0x15ec07685de82df 0x1c4a076c1050b3a) (w 0x1f2c31741058f8a 0x152c162838482fb 0x61e09b85f88303 0xd1c179885704fd))))) (q (q (q (q (w 0x95617185048497 0xe0c1a583a9054d 0x5241a582348513 0xe0c11241498512) (w 0x8d60638656844b 0x512144c22105b5 0x232c2a7801d014a 0x7c0ea880a8517)) (q (w 0x3f4441428d877e 0xa34044814903aa 0x2dc09440898aa2 0x224197899301fa) (w 0x1af44dc408981d6 0x17fc05b814e8253 0x49c335428d93ba 0x17cc4c385af0022))) (q (q (w 0xa0c03a805d010a 0x8e41c1828d0d22 0x22431c89dd0696 0x142c19781d90d7a) (w 0x104c0ab809c8113 0x446035839d0222 0x49e12e816b0a89 0x3e633580f904d1)) (q (w 0x932134c54f0d49 0x1743358201040e 0x2dc32985f300c6 0x7ba126c0b30b9e) (w 0x1af405b81ef9326 0x1c8417280bc851b 0x12941418431057e 0x194031805d0432)))) (q (q (q (w 0x17cc052801d04d2 0x374146824d0c72 0xe435e85f3014a 0xff2059c0b3051a) (w 0x1af403180b3072a 0x18e35e80b703de 0x1ba2059c01f089d 0xf9407c41ef8836)) (q (w 0x1ba410885f303de 0xde4268830f0b5e 0xf3418f808500be 0x3e635e834d00c6) (w 0x14c20f7c6bd061d 0x194c1f285cf0356 0x93c37541ab8be6 0x1b0c33580f705e2))) (q (q (w 0x18c1e685f30356 0x3e43528653069a 0x222a07cc6bd0dd2 0x75c3358379049e) (w 0x3e20d5c6eb069a 0x6aa07cc63903de 0xf341e986530aa2 0x3e61a680f900c6)) (q (w 0x3e40ec88b30471 0x6ae031834d07a2 0x9e421c81670361 0x94c15282910ada) (w 0x21a41e6837906ba 0x8e40d5843105aa 0x18c07c81d9069a 0x6c421b848a8363)))))) (q (q (q (q (q (w 0x7640318379079a 0x21a41f9834d01f2 0x3e40ec837906ba 0x6c61a68063079a) (w 0x6a42e788ad0dd5 0x134417183d30362 0x6ac33583cd06f2 0x18c1a680f903b2)) (q (w 0x3e61c4844e80c7 0x1af42f9846b0ecd 0x18c4ee844e8357 0x6c623584d480c7) (w 0x1fc20d1c1a30be5 0x17fc22742118d7a 0x144049804e849b 0x138200dc3270036))) (q (q (w 0x1074381404f8d7a 0x2415e897c80a3 0x2604284130222 0x2992049c6bd01b5) (w 0x1af40c740898112 0x44635e819081b7 0x37206fc6bd01bd 0x1af407040dd8d7a)) (q (w 0x63e35e81f481c3 0x7c20c8c6bd0501 0x1af40fb41f18d7a 0x7de35e87c883eb) (w 0x14da000c00b0001 0x2c2ac424f8016 0xa0635e87bc84d3 0x42146c6bd0a65)))) (q (q (q (w 0x2c08e40118d7a 0xae005802a823b 0x852147c6bd0c41 0x1af40e242158d7a) (w 0xa4635e835e838b 0x150a005c00b0205 0x1af40c141038d7a 0xa9e35e82ac8307)) (q (w 0x1102113c6bd044d 0x260c00842ad8d7a 0xaee05884ce8573 0x24a044c089089d) (w 0x29404942bf80ea 0x68e0d186c28587 0x222162c29b0e8d 0x1414227408980c6))) (q (q (w 0xb4e1aa844e859b 0x164216dc3470799 0xda4079835b0282 0x61c2da839d0ce2) (w 0xa5c14985f901c6 0x7260e485f8852f 0x10ac1294297852e 0xda41bd805b037e)) (q (w 0x61c2da825f0bf2 0x3cc3384297852e 0xa5c172c59105c7 0x16c04d42978bf2) (w 0x94c1718591000e 0x332171c29901c6 0x3cc2c8804b00ca 0xd5c211867106d2))))) (q (q (q (q (w 0x38c17183530666 0xab2025c2990bf2 0xe5c3c4842f0646 0x27404d81e702ae) (w 0x14ac03983eb1156 0xa642fc80e306d2 0xb942fc404b8096 0x1c385836880e7)) (q (w 0x17e4071825300e6 0x16d2025c04b0532 0x12e2fc804b026e 0x1ce29f80a501b9) (w 0xbb204ec445018d 0x27436e8383003e 0x1cc18085290de2 0xd433881d50966))) (q (q (w 0x126204ec659010e 0x1964043809d10ee 0x14b41808072813b 0x19c40ea809d0d92) (w 0x1ce32c8087006a 0x87c3c481790999 0x16d415d87c10436 0x27633880ef0072)) (q (w 0x4209bc2490321 0x59c021415780e6 0x11a421881d502ae 0xfea0bcc6590bf2) (w 0x7543388781026e 0x21dc04341e78862 0x7943c4814b0792 0x5e40f3801102e2)))) (q (q (q (w 0x196423482070bf2 0x20ac00e829082e3 0x261c0698249014a 0x1cc008816d0482) (w 0x5c4103865903aa 0x8ac0ab40738bf2 0x55e0ea88d081a7 0x1d40fd82c3099d)) (q (w 0x5c606981d50402 0x1e240b381370481 0x81c039821d0442 0x19c40ea822b02e2) (w 0x17e2039c5f901a6 0x98a039c073013a 0xf84387874f0986 0x29405383cd0cae))) (q (q (w 0x60a04ec4d1069a 0x13f417640d38622 0x1f9c401859a826f 0x154c00841718cae) (w 0x60e099818e82f3 0x113a0eac085052d 0x298435f41e78212 0x6740a8817683f7)) (q (w 0x75402641778336 0x6761f282b08337 0x212a0eac33d06ed 0xdc00842098412) (w 0x816102866e8437 0xa0a10fc8f3045d 0xf941254221810a 0x39426285350a0a))))))) (q (q (q (q (q (q (w 0xbca117c44f009a 0x113c01c853507ca 0x66a117c22f073a 0x1314117844d0a06) (w 0x96c065419b889e 0x97404f407180e2 0x1340cd80e3002e 0xe8200bc0f5080e)) (q (w 0x4bc002844702a2 0x2140358071019a 0x1340cd80e30162 0x1c600b80f5080e) (w 0x94c09781cd00dd 0x21403581bf000a 0x6412f83bd0162 0x101c07a801700e2))) (q (q (w 0x160cd80e3009a 0x26c034800706b5 0x194033805b0846 0x214215837b05ea) (w 0x141ce819b01c6 0x1c00480e6800f 0x1e00280e3073a 0xcfc17a89b10845)) (q (w 0xf2004c37b0696 0xaf445c80510326 0x108c1ad80c90412 0x240308377048e) (w 0x2c452982430492 0x81403681870336 0x3b400280e30a56 0x113a00bc00701ca)))) (q (q (q (w 0x5c19381ad033e 0x92400480610352 0x66c0588a530486 0x61c071852b040a) (w 0x1c03680e501da 0x79c1bc4009800a 0x16408d842d00b6 0x2c4004827f037a)) (q (w 0x14072852b0336 0xb22002c00701da 0x23a000c0010abe 0x6cc00840078226) (w 0x5e0b380108013 0x4200cc31d0d91 0xa2c008403d9382 0x124c22740519306))) (q (q (w 0x1a610a801080b7 0x42018c031003d 0x9740e7406b828a 0xc74338406d8172) (w 0x43c008406f8cc2 0x26e4eb801080e3 0x30204fc1b3017d 0x9ac31b40b98772)) (q (w 0x10a41278566817f 0x3360cc80108197 0xd3a087c3730d0d 0x14b4364411b8a5a) (w 0x5463c1817c828b 0xdc0dc829d0119 0x25c2ce40378652 0xc2c1ee8400811b))))) (q (q (q (q (w 0x59e1188010812f 0x18fa060c1030181 0x1e52081c61709e2 0x58c2784085810a) (w 0xab4113822482c7 0x9a41c6800a82fb 0xac2005c09702ea 0x5f41664097868e)) (q (w 0x5f602b803882eb 0x51637880c70289 0x5142ea80570a5d 0x29c156822702ea) (w 0x61424f40578cb2 0x196411680570de2 0x72c49f4057889e 0x26940d28a32814f))) (q (q (w 0x4ec1eb80110a5a 0x3ac15980dd003a 0x23ec21284c88277 0x1bac1908003053e) (w 0x1b7437882b30276 0x15c113817501d6 0x8ea09dc44f055a 0x616218874b0226)) (q (w 0x1b24167855b0995 0x12941c0839d04be 0x1fc03b80030b6a 0x61431f809300ea) (w 0x15c156844f0276 0x224a02bc22702ea 0xfdc06c82f90f9a 0x193c32b8161135e)))) (q (q (q (w 0xc8400184b90c8a 0xde209dc0eb014a 0x72c1a6802b013a 0xa1425381690ed2) (w 0x154406f828f003a 0x193c2fe83b70a5a 0x194407583210c8a 0xae07586450572)) (q (w 0xbe416c80150001 0xac06c807d091e 0xc8400184b90276 0x13fc32785fd076e) (w 0xc52000c0eb0c8a 0x5841258857057e 0x43288347046a 0x89c02b82ad089e))) (q (q (w 0x5a4460401582ea 0xf5c1428011014e 0x287c06e8281003a 0x400a809300ea) (w 0x113c32880eb0c8a 0xab4113805702ea 0xa32000c057074a 0x88425081710a22)) (q (w 0x188c32b864b089e 0x541f28162802b 0x44c16d8431029e 0x89c156805702ea) (w 0x29400086230cae 0x13b428884f0802b 0xae32b89af089e 0xcd416884b906e1)))))) (q (q (q (q (q (w 0x1fc1f283cd079e 0xac227865102c6 0x15c05280150006 0x188c0ba8657055a) (w 0x24c00ac001078a 0x132c1f485bc8057 0x97c32582cf0b06 0x12942cd8381073a)) (q (w 0x10c4015807500ee 0x15c11381750226 0x8ec0008623055a 0xe940008623002a) (w 0x2124129400180ae 0x4195401584be 0x600086410a3a 0xae1a388650661))) (q (q (w 0x15600080f700a9 0xab402a84c502f9 0x616f8001089e 0x52402f834b0471) (w 0x4c00840558706 0x15e08f80ca8027 0x7d40c781db0239 0x360068133005e)) (q (w 0xa8c12f893b0029 0xc7431f401584a6 0x2760b680108127 0x42065c1970021) (w 0x65400840d9827e 0x3ae0da801081bf 0x42089c82d0021 0x26fc008411d936e)))) (q (q (q (w 0x4ee4d58010823f 0x9da09fc8eb0021 0x2674008414f8312 0x58e4c3801082c3) (w 0x420b4c3670021 0x3f4008416d89b2 0x246048801081fb 0x420b8c9cf0021)) (q (w 0xad40084175838e 0x6160db801082fb 0x420c3c4e70021 0x13dc00841938716) (w 0x65e0f98010832b 0x420ccc6b30021 0x10c008419b84a2 0x67e13980108087))) (q (q (w 0x42020c0410021 0x62413a409f813e 0x2b605680108313 0x4209ac1350021) (w 0x42c008406d80da 0x5de0bb80108217 0x420d2c2890021 0x140014011806e)) (q (w 0x14f43cb844a806f 0x600082d28353 0x6b614d807506fd 0x1bfa0d9c39f0029) (w 0x6b6099818f035a 0x2046c92d0119 0xa6c0f1400183de 0x26a425e41b586de))))) (q (q (q (q (w 0x52e0a5812e836f 0x137a042c3a30109 0xdf20dcc253068a 0x94a0dec3810536) (w 0x4c22c41bf854a 0x2fc31f40138726 0x71e049862c817f 0x6520e5c22b0001)) (q (w 0x109a0e6c0010736 0xe6c0e7c00105a2 0x26e00082d10136 0x2dc0c3c1870001) (w 0x91a0e6c001039a 0x20edc00106d6 0x274000416b82d6 0x7660ec8000813b))) (q (q (w 0x205bc0b70001 0x8f400040b5816a 0x2c6058800083df 0x20f9c2450001) (w 0x5c00041f5848e 0x74e0e98000802f 0x2104c2370001 0x72c0ee421584ba)) (q (w 0x8961e4800083bb 0x2113c3ab0001 0x9e4000422b904a 0x8be2a28000845b) (w 0x2118c4350001 0x4ec0004235887e 0xf601e80008277 0x211bc7e90001)))) (q (q (q (w 0xc1c000423988d2 0x8f624280008477 0x2120c4950001 0x12cc0004243892e) (w 0x4fe09f8000848b 0x2123c2e70001 0x133c000424b93f6 0x5860b0800084a3)) (q (w 0x20b1c1630001 0xebc000416982d2 0x3f607e800084b7 0x212ec4dd0001) (w 0x1a4000425f87f6 0x98e46c800080d3 0x2043c0870001 0x41c000417582ea))) (q (q (w 0x7f60fe8000820f 0x2134c2dd0001 0x5ec0004273850e 0x5f60be800082f7) (w 0x213ac2a10001 0x654000415982b2 0x65e0cb8000832b 0x20a1c1430001)) (q (w 0x66c00041998332 0x9de15480008337 0x2021c0430001 0x67c0004279932e) (w 0x1060208000833f 0x204fc09f0001 0x1c400040c5818a 0x4d609a800080e3))))))))) (q (q (q (q (q (q (q (q (w 0x2036c06d0001 0x206c000427f8576 0x42e08580008503 0x2035c06b0001) (w 0x1cc0004127824e 0x55e0ab800080e7 0x32000c0510001 0x44c097400d8396)) (q (w 0x71201ec279007a 0x10c411a4051839a 0x113c0ec801e8227 0x7d2028c051039a) (w 0x27405941cb816e 0xa1604e81c4839b 0xa260e6828783b2 0x99406480c300a5))) (q (q (w 0x95c1f3819680a7 0x8ac065814d00a6 0xec0338185025e 0x2dc035816104f2) (w 0xa24028809f0396 0x7640e540518136 0x14c02881c480a7 0x70c22740518512)) (q (w 0x146028813500a7 0x83c034409f809e 0x37400e810a80d3 0x27411680a501f6) (w 0x144047809f00a2 0x32602e82828187 0x1441a7831d0391 0x6435640c38186)))) (q (q (q (w 0x42e03486608033 0x18fc37880690ce1 0x18b408586b880d3 0x14422780690a02) (w 0x42e028808e80d3 0x189432e85570ccd 0x31c02041358cde 0x1ab2020c09d0276)) (q (w 0xe6c02080510766 0x2b2020c0c300a2 0x90c0f2874f01a2 0x14bc02e80650402) (w 0x75c128823d05de 0x14404e8041010e 0x40422740418186 0x10606180510082))) (q (q (w 0x37c097821d0fbd 0x412056c1a5002e 0x3f4043809d04fe 0x10c40a140d18a52) (w 0x27c02880d101bf 0xbf2068c0c30082 0x1cc06b80a50492 0x2740b1823d04fe)) (q (w 0x34435680df03ae 0x146061809f00a2 0x101c0a180b100d9 0x1040d2809f00a2) (w 0x26c0e240418186 0x994033819c80a3 0x9e411781f502d2 0xe6c020828503b6))))) (q (q (q (q (w 0xd041e6405180a2 0x61c089406d87c2 0x14b40ca405180a2 0x144027409b8736) (w 0x824479837480a3 0x1460288186813f 0x32a061c09b0081 0x42a068c153029a)) (q (w 0x2c401c406980d2 0x144061806901bf 0x12c030819c80d3 0x18603481c48097) (w 0x184034843104ed 0x7ca030c0410a56 0x19ba034c24902ba 0x26c043408d811a))) (q (q (w 0x26e030804105de 0x1ae2061c0b700a1 0x1ca4280829f11f6 0x1cc0438003089e) (w 0x10941cd852b0192 0x10407e80c30276 0x14b4028809b00c2 0x2ca020c10b0082)) (q (w 0x264076405182c6 0x1ce143805080c3 0x198204dc4f10bbd 0x13c403f80e10152) (w 0x18944c2863e8153 0x17e425f88be8187 0x30c05485df0bce 0x2a6124825b01ae)))) (q (q (q (w 0x13c4105875b0131 0x65c03d809b0876 0x2a4091811f01a2 0x230c001852f0812) (w 0x66c0e083891066 0x584124806b003a 0x26602f805900ce 0xf341e986170671)) (q (w 0x11541bf804f0006 0x66c097817f0196 0x584124806b003a 0x65402f827900ce) (w 0x26e020805100e6 0x26c054c0eb0239 0x10403580990076 0x2660e2807300a2))) (q (q (w 0x4bc10d821501cd 0x2640f98279007a 0xeb4165409b80e6 0x394074804502aa) (w 0x5f409380d7080e 0x27c4033805900be 0x9e401d8249008e 0x66c0358161032a)) (q (w 0x1cc028809b038a 0x17c03040458132 0x47c06880eb00b2 0x2640718045023a) (w 0x8b403980510082 0xc0c131404580e6 0x11e2a581810502 0x198a028c8cb03d1)))))) (q (q (q (q (q (w 0x13c402cc67110a2 0x16ec422862e80c3 0x162035c63d0c7e 0x46a02cc7c50206) (w 0x1840354073862e 0x4bc093852d080e 0x66c0b082790492 0xa1402080450122)) (q (w 0x14b4028806a80c3 0x7402382150006 0x9e401e8249025e 0xe4c04881db03e6) (w 0x8542968058808f 0x9e4124812f033e 0x11e023809103e6 0x14631f81510c59))) (q (q (w 0xa1402080470089 0x76c039404780c2 0x3d40e4817d0022 0x11c071852d080e) (w 0x46022828500c2 0x8b400881d90399 0x7bc05940118022 0x42022c09d0022)) (q (w 0x9640b24047816e 0x18fc31686250c5e 0x11e023804e80b3 0x1c400880b7011d) (w 0x162030c041008e 0x7a426880031196 0x92422a837906fe 0x76402e806501ae)))) (q (q (q (w 0x2c4117801d04da 0x14b405b80cb019a 0x114023804100c2 0x89c04a40598022) (w 0x164004812f03a2 0x11c02080610122 0x11c06f8011008a 0x74c02140118022)) (q (w 0x440b38393013a 0xa5410f40458082 0x8dc09782750556 0xbbc120822504ba) (w 0x75c22b8017010e 0x10e021819301b2 0x440b3804503ae 0x7fc12f40458082))) (q (q (w 0x237422c812f02b2 0x36404e80170726 0x5e0208011008a 0x240b8813f03bd) (w 0x36400b80cb02ea 0x260208011008a 0x75c0bc80430471 0x2602080110012)) (q (w 0x13f431f843b0bf1 0xd6427d8207089e 0x96c0b683f308a2 0xec0ca80a9025e) (w 0x114c00180f905aa 0x19c1e6886905c2 0xf4295805f0382 0x2413c81f503e6))))) (q (q (q (q (w 0x4602782850082 0x4600880b7009d 0x1c400bc255089d 0x2429480410022) (w 0x58411d82328023 0x694065801302c6 0x8740bb80ad04a2 0x10400480d90fbe)) (q (w 0x1740cc40098022 0x2602080110012 0x1b744ac851b0d2d 0x248c27e89dd0c7e) (w 0x290c34a40118212 0x157400840138db6 0x461cd832f077e 0x248a01dc52b0391))) (q (q (w 0x1a5a01ec1091196 0xf400e80350762 0x13f41df832f0012 0x13f429681c88083) (w 0x17e4020844e8087 0x13f431f844f09fa 0x10c2274041889e 0xec00840438082)) (q (w 0x10c020844f09fa 0xf042fc40118012 0x248c20785f88077 0x29422784fd0212) (w 0x4a42dd40118022 0x10e4c180088083 0x11646581e70005 0x17e4023c7c7089d)))) (q (q (q (w 0x116008804500b3 0x17600481370ce1 0x1a5a02cc0590021 0x11401a805f8782) (w 0x1f1c17640458012 0x4400480450bf2 0x7405b83b08023 0x113c19783bf007a)) (q (w 0x16ea008c0590022 0xf7c16383d30496 0xf631485550e26 0x5ea008c01109e5) (w 0x1d40de404583a6 0xc444c1890905ee 0x1a5c022867080b3 0x44227800909fa))) (q (q (w 0xee01d804f00c6 0x81c0d740458a52 0x12d422f84510406 0x1e240fe849b0376) (w 0xc2408c815b04d2 0x1d403c82fb05d6 0x13f44ef86c9082e 0x79c001805d006a)) (q (w 0x1140e2844f0012 0xec29680110076 0x514008405f80be 0xf0402f80450076) (w 0x11627e85f88077 0x441b1844f0076 0x7244aa804a8023 0x35c176801109fa))))))) (q (q (q (q (q (q (w 0x4402e80e90012 0x113c02281c5009e 0xee16882808023 0x4400483830369) (w 0xfb432e40458006 0x12e2ce85df0c4a 0x22027c8950361 0x294083405d912a)) (q (w 0x244c180dd00ea 0x2401a8011010e 0x167202fc011010e 0x186331865d01e2) (w 0x18a2027c04f0005 0x10c031c5a1041a 0x12740048061009e 0x4402a81eb0006))) (q (q (w 0x22027c529009a 0xeec0224061829e 0x4402a81eb009e 0x1840218524808b) (w 0x13e008849d0012 0x3141e1813d0281 0xe407680b507ca 0x44057838301c6)) (q (w 0x184296804e80c3 0x7ac022852b0416 0x12a022c01100aa 0x2240268009112a) (w 0x9ec04b806e80cb 0x19742ce83ff07a6 0x4404485df0cc6 0x1294069861880cf)))) (q (q (q (w 0x8342a0406b868e 0x1d403583650632 0x2401a80110086 0x1ae0318089089e) (w 0x1c62ca820d0bb5 0x134032806700d6 0x19e026804a80cb 0xe0405a85830b25)) (q (w 0x113c1b284a5063e 0x4403b85a70b6a 0xc7418c406b80ea 0x44035863f0092) (w 0x63a035c0090d3e 0x16843148a1900ee 0x862035c00900d6 0xd1c0e081ad084a))) (q (q (w 0x44227849303e2 0x176c2f780090266 0x14a423e406b80d6 0x19c026806500d6) (w 0x2282032c009008a 0x1a5c23d81910a2e 0x2434f86890b42 0x176c0c185ee80d7)) (q (w 0x1c2035c00900d6 0x7ac03580630086 0x13403380650006 0x22031c0450012) (w 0x7dc2dd404b8096 0x105c111863f00f6 0x63a032c009006a 0x1943148a190446))))) (q (q (q (q (w 0x114031804b0012 0x7ac015805a80cb 0x17bc099818f00ea 0x2400880650bb6) (w 0x11f2015c04500c6 0x18c025802b0a56 0x2340c18a4e8057 0xfc0f5852b0416)) (q (w 0x18c0158005006e 0x2492015c009008a 0x75c1c184db048a 0x17c2ef40458022) (w 0x19602680638056 0x17cc29480c70bed 0x19e2f4804500ba 0x14a412484210be5))) (q (q (w 0x19c103812102ae 0x44026806500be 0x17ca032c02b0012 0x17c095852d00ba) (w 0x176015806500c6 0x1b41e78489013d 0x1bc05883e504ba 0xe4295802b04fe)) (q (w 0x18e02e80650022 0xd407787b30b5d 0x9fc0ae8009010e 0xdb43ab40678022) (w 0x293c03385f30242 0xe4295820500c6 0x194296805d006e 0xae008802b008a)))) (q (q (q (w 0x113a025c04d0095 0x704130405d83da 0x11ea00fc01f022e 0x18e004898303da) (w 0x2434f807701a9 0x134015805d017e 0x9ac2fc404b8096 0x12c01581f880bb)) (q (w 0x19611180428097 0x19e02586250cba 0x194024830d05d9 0xc32032c0110012) (w 0x8a422780a5096e 0x4403286290446 0x19a025c04b0056 0x12c0f5802b00c6))) (q (q (w 0xa9c07780d48097 0xac0fc802b0096 0x8d2015c02b00a6 0x1202025c0110706) (w 0x8fc097829308de 0x6dc1c1823102d6 0x84433740538706 0x18e2ce86250cce)) (q (w 0x166431c8a2f0c79 0xe0c2ae40658012 0x1d4c2ec847a80cf 0x16ea035c0d50012) (w 0x18e403d863f04fa 0x11ec3a985fe80e3 0xd9417640738012 0x73a039c00900e6)))))) (q (q (q (q (q (w 0x23601580798022 0x234153806b017d 0x4401582ef010e 0x246037806b8a52) (w 0x71c004871702e5 0x25e03b8172812b 0x2542ca879f0bb5 0x256004824d034e)) (q (w 0xac17780870122 0x1ae294806b0022 0x294330800f0761 0x113c15382290a02) (w 0x1674312867100ee 0xac17780870bbe 0x7c23d40778022 0x21c03c80bf0012))) (q (q (w 0x1dc008802b05de 0x21c0398064803f 0x196008802b05de 0x7640f183f5037d) (w 0x4417780870012 0xe0c03280738c22 0x7c04780110056 0x2aa00fc07700d6)) (q (w 0x7e008801f00ba 0x63a02ec03b0055 0xbbc043800908fe 0x71c032c44f0022) (w 0x1ac00f820b00ba 0x4401582ef010e 0x88c0b7872080bb 0xbbc0438049068e)))) (q (q (q (w 0x25c049404980ea 0x1ac02e80490632 0x4401582ef010e 0x12421880068093) (w 0x1bfa003c011003e 0xa4182829b00ae 0x232c194801d005e 0x4423d87290efe)) (q (w 0x2540e380090c16 0xc00f8475011a 0xbbc043800703d6 0xa603b80110056) (w 0x2fc004803108f5 0x82c00380030052 0xbbc043806b00ee 0x124a003c0110056))) (q (q (w 0x7ac227874d0076 0x176c2f78133031e 0x1ac105801f000e 0xac17780870012) (w 0x9ac33440078022 0x1c026867100c2 0x21c01b800900c6 0x14ac008802b05de)) (q (w 0xbb200fc007009a 0x1340048061022e 0xa6003801f01de 0x2401481e1149d) (w 0x14ac105803f006e 0xbbc0438007009a 0xa600f80110056 0x17e40238211149d))))) (q (q (q (q (w 0x81400f80290b2a 0xdc026803f0a56 0xbbc0438009000e 0x43a003c0110056) (w 0x9c4087401f9306 0x2940344029889e 0x8600880208057 0x2402789830c19)) (q (w 0xc60d58008805f 0xf201dc3e90189 0x18bc31f863908ee 0x11e0428006807b) (w 0x24024c8271195 0x603f8000809b 0x10a027c9830cb9 0x632021c00300fe))) (q (q (w 0x342a7405d82be 0x3603f80110012 0x286434680618f76 0xc402681a70002) (w 0x2401e80030012 0x186a000c04b008e 0x10a423185671132 0x17e41ed81a70a36)) (q (w 0x176c2f785f30bc6 0x42eb85eb0bbe 0x4402380030096 0x73c297800908ea) (w 0x4411040018022 0x30434a403d800e 0x13c02186970c1a 0x2403f844f1466)))) (q (q (q (w 0x68402e40438006 0x85c109824f0a72 0x113c03e80c10016 0x18a423b863f1306) (w 0x18c4312862f0c7a 0xf400180430bf6 0x4294804b0012 0x30411080028017)) (q (w 0x17a42fb85f9089e 0x12c00585df004a 0x429480070022 0x441238011039e) (w 0x2e087844e8003 0xf6044800900b2 0xf4021c47105d9 0x15201ec0fb0012))) (q (q (w 0x76413940478022 0x6e2026c0090022 0x74011877f0c0a 0x228c00485ff009a) (w 0x441c1804700a6 0x1bc008849d089e 0x4037404d8002 0x14e4108008809f)) (q (w 0x5420182c503a9 0x74011877f0c0a 0x2423f872900a6 0xbb400383a30022) (w 0x401e80890012 0x18200ac04f009a 0x11fc39485ff034e 0x71c00482ed0012)))))))) (q (q (q (q (q (q (w 0x402780150006 0x56000805b009a 0xbb2017c07f005d 0x5240c48075003e) (w 0x29a200fc0110012 0xbb4004803d895e 0x54027804d8012 0x127400f80510002)) (q (w 0x93400080150022 0x12bc009401f8002 0x344654013834e 0x22431c86d70006) (w 0x29a4227400d8be6 0x71c026806e809f 0x400a801f001a 0x1c041818a801b))) (q (q (w 0x16a00ac01103ae 0x36000800d00be 0x7e001807f0051 0x51a014c5290019) (w 0x11c001807f1306 0x71c01480010012 0x441c180730002 0xac06e4047801a)) (q (w 0x11fc01a84f10222 0xbb4027810f0012 0x3fc31f402b8012 0x1bc01580358c5a) (w 0xa402380010012 0x1844162831a8057 0x83c03280750366 0x1ca45348011000e)))) (q (q (q (w 0xbb4004847f05ae 0x34000800900de 0x360158029008e 0x8a406080b90d75) (w 0x29a416b807f041e 0xc037844f08e2 0x16c0148001001a 0x402d805f0002)) (q (w 0xc2006c52b0003 0x1892009c0090026 0x8400180090092 0x44000852d00ce) (w 0x1c4006802e8053 0xc29680670052 0x400880090042 0x441ce84428043))) (q (q (w 0x18940518029800e 0xae0048001104e 0x2f413383410e69 0x4008800f0056) (w 0x4e29680128057 0x1ec2dd827d1335 0x73c00480130c7e 0x8401580290006)) (q (w 0x4e00680010022 0xf4044402180de 0xae004852d08f6 0x40098009003e) (w 0x10200fc021001a 0x7c316807b08ee 0x7e00080130012 0x82017c4af0b1d))))) (q (q (q (q (w 0x400680130056 0x7400d83f08057 0xa640968417019e 0x454193870503b2) (w 0xc03f80af000e 0xbc1a140318022 0x2401884170046 0x340098021003e)) (q (w 0xac001807f0002 0x4c01a80010a5a 0x14b409c40038012 0x403c852b0052) (w 0x4424e85ef0266 0x16c00480030bb6 0x4c43aa40038006 0x20c2f282250ed6))) (q (q (w 0x21c17780070052 0x4429685f30bee 0x17c02d80450bde 0x60008003002a) (w 0x24025838f05d9 0xc944138a288007 0x7ec33180370012 0x3c05a83b0801b)) (q (w 0x34007c06f0022 0x4400080030072 0x4e29481a2801b 0xda006c001001a) (w 0x340078001026a 0x4401c86630006 0x12c02140038002 0x400180f70012)))) (q (q (q (w 0x2422d80da801b 0x3c03c8018801f 0xc07b87e5034e 0x4c0048001001a) (w 0x1e144b7400f8002 0x3dc00687e5001e 0xdc01f80090006 0x15c1ed40038002)) (q (w 0x123c0168033001b 0x17bc01b8475082a 0x4004803f093a 0x1e419285290022) (w 0x16c00185e90002 0x774276400f8006 0x2409980db0342 0x4400680088027))) (q (q (w 0x113c0168012801b 0x1c740c78081001a 0x1e419284ef08ce 0x17bc09985df08ea) (w 0x2401f8011093a 0x3c1f78387004a 0xc2f48001006e 0x1a001c00300b6)) (q (w 0x29c0a5400d8106 0x5ac00682250402 0x1c00881d704fe 0x342958002801b) (w 0x3e00880010072 0x1014013848f04dd 0xadc18482f507c6 0xb4412981250582)))))) (q (q (q (w 0xec125806d0532 0x38c00483e5016a 0x1c0068003006e 0x4e00880010072) (w 0x4cc23081a90219 0x19ac333866f0142 0x1c04580110012 0x2bc394844e802b)) (q (w 0x3400180130033 0x7e00080110072 0x113c53482af0bfd 0x7c0058037053e) (w 0x14b400780130012 0xe4006803f0006 0x62005c0010022 0x7406d40198022))) (q (q (w 0x1dfc2ff801b034e 0x2409980070a5a 0x3cc0058019089e 0x11d400980af002a) (w 0x14b4204803f0176 0xe4071800d0006 0x1e00780110002 0x4cc09c807900b5)) (q (w 0x3c003849d0bde 0x3401f80030a5a 0x2400080050072 0x170022) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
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
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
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
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h55 h59 h67 h69 h73 h79 h95 h96 h126 h128 h136
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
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
  have good : Claims4 f s2555587 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),(R (R Z1390 u95 95) u123 123),(R u63 Z2398 63),Z4007⟩,⟨Z532,(R (R Z1629 u64 64) u160 160),(R (R Z2726 u55 55) u181 181),Z4099⟩,⟨Z792,(R (R Z2005 u111 111) u119 119),(R u63 Z3127 63),Z792⟩,⟨(R u82 Z1114 82),Z2223,Z3907,(R u82 Z1114 82)⟩⟩,⟨⟨Z305,Z1429,(R u128 Z2480 128),(R Z4033 u126 126)⟩,⟨Z616,Z1768,(R Z2804 u126 126),Z4118⟩,⟨(R u18 (R Z900 u2 2) 18),Z2043,(R u63 Z3239 63),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1184,Z2258,Z3928,Z1184⟩⟩,⟨⟨Z382,(R (R Z1495 u95 95) u125 125),(R u98 (R u82 Z2586 82) 98),(R Z4050 u96 96)⟩,⟨Z706,(R u98 Z1837 98),(R (R Z2938 u59 59) u185 185),Z4136⟩,⟨(R (R Z964 u67 67) u81 81),Z2096,Z3493,(R (R Z964 u67 67) u81 81)⟩,⟨Z1235,(R Z2302 u173 173),Z3947,Z1235⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R (R Z1549 u96 96) u126 126),Z2652,(R Z4069 u96 96)⟩,⟨(R Z750 u143 143),(R u98 Z1937 98),(R Z3016 u126 126),Z4159⟩,⟨Z1038,(R u98 Z2163 98),Z3703,Z1038⟩,⟨(R u82 Z1319 82),Z2356,(R Z3967 u79 79),(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1395,Z2435,Z4020⟩,⟨(R u73 Z554 73),(R u34 (R u1 Z1663 1) 34),Z2745,Z4105⟩,⟨Z796,Z2011,(R u63 Z3137 63),Z796⟩,⟨Z1129,Z2230,Z3913,Z1129⟩⟩,⟨⟨Z314,(R Z1446 u96 96),Z2511,Z4038⟩,⟨Z622,Z1789,(R (R (R Z2880 u55 55) u64 64) u184 184),Z4122⟩,⟨(R u82 Z910 82),Z2047,(R u128 (R u127 Z3295 127) 128),(R u82 Z910 82)⟩,⟨Z1192,Z2265,Z3933,Z1192⟩⟩,⟨⟨Z386,Z1500,(R (R (R Z2615 u55 55) u59 59) u179 179),Z4055⟩,⟨Z717,Z1877,(R (R Z2959 u123 123) u125 125),(R Z4140 u126 126)⟩,⟨(R u82 Z997 82),(R u73 Z2103 73),Z3525,(R u82 Z997 82)⟩,⟨(R u73 Z1264 73),(R (R Z2323 u111 111) u125 125),Z3952,(R u73 Z1264 73)⟩⟩,⟨⟨(R u73 Z455 73),(R u63 Z1560 63),Z2679,(R Z4074 u96 96)⟩,⟨Z780,(R u98 Z1948 98),(R (R (R Z3092 u59 59) u64 64) u188 188),Z4163⟩,⟨Z1053,Z2183,Z3823,Z1053⟩,⟨(R u82 Z1332 82),Z2364,(R Z3972 u79 79),(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z1404,(R (R Z2456 u64 64) u176 176),Z4025⟩,⟨Z600,(R u34 (R Z1729 u2 2) 34),(R (R Z2752 u119 119) u125 125),Z4110⟩,⟨Z816,Z2019,Z3184,Z816⟩,⟨(R (R Z1155 u55 55) u151 151),Z2242,(R Z3917 u126 126),(R (R Z1155 u55 55) u151 151)⟩⟩,⟨⟨Z318,(R Z1470 u157 157),(R (R Z2537 u81 81) u97 97),Z4042⟩,⟨(R u73 Z650 73),Z1799,(R u128 Z2900 128),Z4127⟩,⟨Z917,Z2055,Z3321,Z917⟩,⟨Z1211,Z2270,Z3937,Z1211⟩⟩,⟨⟨Z404,Z1507,Z2624,Z4060⟩,⟨Z722,Z1892,Z2965,Z4148⟩,⟨(R u82 Z1007 82),(R u98 Z2145 98),Z3632,(R u82 Z1007 82)⟩,⟨(R u73 Z1271 73),(R (R Z2328 u111 111) u125 125),Z3958,(R u73 Z1271 73)⟩⟩,⟨⟨Z497,(R u63 Z1568 63),Z2697,(R (R Z4078 u96 96) u126 126)⟩,⟨Z784,Z1963,(R u128 Z3108 128),(R Z4167 u126 126)⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R Z2196 u59 59) u171 171),Z3896,(R (R Z1072 u69 69) u81 81)⟩,⟨(R (R Z1363 u59 59) u155 155),(R Z2380 u126 126),(R Z3976 u79 79),(R (R Z1363 u59 59) u155 155)⟩⟩⟩,⟨⟨⟨Z288,Z1413,Z2472,Z4029⟩,⟨Z612,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2782,Z4114⟩,⟨(R u18 (R u1 Z833 1) 18),Z2039,(R (R Z3198 u64 64) u190 190),(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2254,Z3923,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R (R (R Z347 u67 67) u69 69) u79 79),Z1479,(R u34 (R u18 Z2557 18) 34),Z4046⟩,⟨(R (R Z668 u69 69) u79 79),(R u98 Z1827 98),Z2919,Z4131⟩,⟨Z948,(R Z2089 u9 9),Z3328,Z948⟩,⟨Z1218,Z2286,Z3943,Z1218⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),Z1516,(R (R Z2642 u119 119) u123 123),(R Z4064 u126 126)⟩,⟨Z735,(R u34 Z1906 34),Z2994,Z4155⟩,⟨(R u82 Z1011 82),(R u98 Z2154 98),Z3641,(R u82 Z1011 82)⟩,⟨(R u73 Z1280 73),Z2339,(R Z3963 u79 79),(R u73 Z1280 73)⟩⟩,⟨⟨Z519,(R u63 Z1573 63),Z2708,Z4085⟩,⟨Z788,(R (R Z1984 u55 55) u167 167),(R u128 Z3115 128),Z788⟩,⟨(R u82 Z1107 82),(R Z2218 u111 111),Z3902,(R u82 Z1107 82)⟩,⟨Z1369,(R u63 Z2390 63),(R (R Z3980 u79 79) u126 126),Z1369⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R (R Z1392 u95 95) u123 123),(R u63 Z2399 63),Z4017⟩,⟨(R u73 Z541 73),(R (R Z1630 u64 64) u160 160),Z2732,(R Z4101 u126 126)⟩,⟨Z793,(R (R Z2008 u111 111) u119 119),(R u63 Z3128 63),Z793⟩,⟨(R u82 Z1115 82),Z2224,Z3908,(R u82 Z1115 82)⟩⟩,⟨⟨Z308,Z1430,(R Z2483 u111 111),Z4034⟩,⟨Z617,Z1777,(R Z2805 u126 126),Z4119⟩,⟨(R u82 Z906 82),Z2044,(R u63 Z3240 63),(R u82 Z906 82)⟩,⟨Z1187,Z2259,Z3929,Z1187⟩⟩,⟨⟨Z383,(R (R Z1496 u95 95) u125 125),(R u98 (R u82 Z2587 82) 98),Z4051⟩,⟨Z713,(R u98 Z1838 98),Z2946,Z4137⟩,⟨(R (R Z966 u67 67) u81 81),(R u73 Z2097 73),Z3495,(R (R Z966 u67 67) u81 81)⟩,⟨Z1248,Z2307,Z3949,Z1248⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R (R Z1550 u96 96) u126 126),Z2654,(R Z4070 u96 96)⟩,⟨Z777,(R u98 Z1938 98),(R Z3017 u126 126),Z4160⟩,⟨Z1046,Z2166,Z3756,Z1046⟩,⟨(R u82 Z1323 82),Z2357,(R Z3969 u79 79),(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1399,Z2440,Z4022⟩,⟨Z565,(R u34 (R u1 Z1666 1) 34),(R (R Z2747 u119 119) u125 125),Z4107⟩,⟨Z797,Z2013,(R u63 Z3138 63),Z797⟩,⟨(R (R Z1151 u55 55) u151 151),Z2233,Z3914,(R (R Z1151 u55 55) u151 151)⟩⟩,⟨⟨Z315,Z1447,Z2512,Z4039⟩,⟨Z628,(R (R Z1794 u67 67) u97 97),(R (R (R Z2881 u55 55) u64 64) u184 184),(R Z4123 u126 126)⟩,⟨(R u82 Z912 82),Z2051,(R u128 (R u127 Z3296 127) 128),(R u82 Z912 82)⟩,⟨Z1197,Z2266,Z3934,Z1197⟩⟩,⟨⟨Z392,Z1502,(R (R (R Z2616 u55 55) u59 59) u179 179),Z4056⟩,⟨Z718,Z1880,(R (R Z2960 u123 123) u125 125),Z4142⟩,⟨(R u82 Z998 82),(R u73 Z2106 73),Z3559,(R u82 Z998 82)⟩,⟨Z1265,(R Z2324 u111 111),Z3954,Z1265⟩⟩,⟨⟨(R u73 Z486 73),(R u63 Z1562 63),Z2680,(R Z4075 u96 96)⟩,⟨Z781,(R u98 Z1950 98),(R (R (R Z3093 u59 59) u64 64) u188 188),(R Z4164 u126 126)⟩,⟨Z1058,(R (R Z2191 u59 59) u171 171),Z3854,Z1058⟩,⟨(R u82 Z1334 82),Z2368,(R Z3973 u79 79),(R u82 Z1334 82)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z1407,(R (R Z2458 u64 64) u176 176),Z4026⟩,⟨Z606,(R u98 Z1735 98),Z2753,Z4111⟩,⟨Z818,Z2020,Z3185,Z818⟩,⟨Z1158,Z2250,Z3918,Z1158⟩⟩,⟨⟨Z319,(R Z1471 u157 157),(R (R Z2538 u81 81) u97 97),Z4043⟩,⟨(R u73 Z651 73),(R u34 Z1810 34),(R u128 Z2903 128),Z4128⟩,⟨Z935,Z2056,Z3324,Z935⟩,⟨Z1212,Z2271,Z3938,Z1212⟩⟩,⟨⟨Z405,Z1510,Z2630,Z4061⟩,⟨Z723,(R (R Z1900 u69 69) u97 97),Z2966,Z4150⟩,⟨(R u82 Z1008 82),(R u98 Z2148 98),Z3635,(R u82 Z1008 82)⟩,⟨(R u73 Z1273 73),Z2329,Z3959,(R u73 Z1273 73)⟩⟩,⟨⟨Z498,(R u63 Z1569 63),Z2699,Z4079⟩,⟨Z785,(R (R Z1979 u55 55) u167 167),(R u128 Z3109 128),Z785⟩,⟨(R (R Z1074 u69 69) u81 81),Z2198,(R Z3897 u79 79),(R (R Z1074 u69 69) u81 81)⟩,⟨(R (R Z1364 u59 59) u155 155),(R Z2381 u126 126),(R Z3977 u79 79),(R (R Z1364 u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z1423,(R u128 Z2473 128),Z4030⟩,⟨Z613,Z1746,Z2783,Z4115⟩,⟨(R u18 (R u1 Z836 1) 18),Z2040,(R (R Z3199 u64 64) u190 190),(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2255,Z3924,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R (R (R Z348 u67 67) u69 69) u79 79),Z1481,(R u34 (R u18 Z2561 18) 34),Z4047⟩,⟨Z671,(R u98 Z1828 98),(R (R Z2933 u59 59) u185 185),(R Z4132 u126 126)⟩,⟨Z950,Z2091,Z3445,Z950⟩,⟨Z1224,(R Z2297 u173 173),Z3944,Z1224⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),Z1532,(R (R Z2645 u119 119) u123 123),(R Z4065 u96 96)⟩,⟨(R Z747 u143 143),(R u34 Z1916 34),Z2995,Z4156⟩,⟨Z1021,(R u98 Z2157 98),Z3651,Z1021⟩,⟨(R u18 Z1290 18),Z2341,(R Z3964 u79 79),(R u18 Z1290 18)⟩⟩,⟨⟨Z522,Z1607,(R (R Z2721 u55 55) u181 181),Z4091⟩,⟨Z789,Z1985,(R Z3121 u123 123),Z789⟩,⟨(R u82 Z1108 82),(R (R Z2219 u111 111) u123 123),(R Z3903 u96 96),(R u82 Z1108 82)⟩,⟨Z1370,(R u63 Z2392 63),Z3983,Z1370⟩⟩⟩⟩,⟨⟨⟨⟨Z184,(R (R Z1393 u95 95) u123 123),(R u63 Z2401 63),Z4018⟩,⟨(R u73 Z542 73),(R (R Z1631 u64 64) u160 160),Z2733,Z4103⟩,⟨Z794,(R (R Z2009 u111 111) u119 119),(R u63 Z3135 63),Z794⟩,⟨(R u82 Z1120 82),Z2228,Z3909,(R u82 Z1120 82)⟩⟩,⟨⟨Z309,Z1440,Z2488,(R Z4035 u96 96)⟩,⟨Z618,Z1778,Z2859,Z4120⟩,⟨(R u82 Z907 82),Z2045,(R u63 Z3246 63),(R u82 Z907 82)⟩,⟨Z1190,Z2261,Z3930,Z1190⟩⟩,⟨⟨Z384,(R (R Z1497 u95 95) u125 125),Z2594,Z4053⟩,⟨Z715,(R u98 Z1839 98),Z2948,Z4138⟩,⟨(R (R Z967 u67 67) u81 81),(R u73 Z2100 73),Z3496,(R (R Z967 u67 67) u81 81)⟩,⟨(R Z1260 u9 9),Z2311,Z3950,(R Z1260 u9 9)⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R (R Z1552 u96 96) u126 126),Z2655,(R Z4072 u96 96)⟩,⟨Z778,(R u98 Z1942 98),Z3071,(R Z4161 u126 126)⟩,⟨Z1048,Z2170,Z3765,Z1048⟩,⟨(R u82 Z1325 82),Z2359,(R Z3970 u79 79),(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z1400,Z2446,Z4023⟩,⟨Z594,(R u34 (R u1 Z1668 1) 34),(R (R Z2748 u119 119) u125 125),Z4108⟩,⟨Z803,Z2014,(R u63 Z3139 63),Z803⟩,⟨(R (R Z1153 u55 55) u151 151),Z2235,Z3915,(R (R Z1153 u55 55) u151 151)⟩⟩,⟨⟨Z316,Z1457,Z2513,Z4040⟩,⟨Z634,(R (R Z1795 u67 67) u97 97),(R (R (R Z2883 u55 55) u64 64) u184 184),Z4124⟩,⟨(R u82 Z914 82),Z2052,(R u128 (R u127 Z3298 127) 128),(R u82 Z914 82)⟩,⟨Z1200,Z2267,Z3935,Z1200⟩⟩,⟨⟨Z401,Z1503,(R (R (R Z2619 u55 55) u59 59) u179 179),Z4058⟩,⟨Z719,Z1881,(R (R Z2961 u123 123) u125 125),Z4144⟩,⟨(R u82 Z999 82),(R u73 Z2109 73),Z3560,(R u82 Z999 82)⟩,⟨(R u73 Z1267 73),(R (R Z2325 u111 111) u125 125),Z3956,(R u73 Z1267 73)⟩⟩,⟨⟨(R u73 Z488 73),(R u63 Z1563 63),Z2681,(R Z4076 u96 96)⟩,⟨Z782,Z1955,(R (R (R Z3094 u59 59) u64 64) u188 188),Z4165⟩,⟨Z1064,(R (R Z2193 u59 59) u171 171),Z3866,Z1064⟩,⟨Z1337,Z2370,(R Z3974 u79 79),Z1337⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z1411,(R (R Z2459 u64 64) u176 176),Z4027⟩,⟨Z607,(R u98 Z1736 98),Z2755,Z4112⟩,⟨Z821,Z2021,Z3186,Z821⟩,⟨Z1167,Z2252,(R Z3919 u79 79),Z1167⟩⟩,⟨⟨Z320,(R Z1473 u157 157),(R (R Z2539 u81 81) u97 97),Z4044⟩,⟨Z654,(R u34 Z1811 34),(R Z2908 u119 119),Z4129⟩,⟨Z937,Z2064,Z3325,Z937⟩,⟨Z1214,Z2275,(R Z3939 u126 126),Z1214⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),Z1513,Z2636,Z4062⟩,⟨Z728,(R (R Z1901 u69 69) u97 97),Z2977,(R Z4152 u126 126)⟩,⟨(R u82 Z1009 82),(R u98 Z2151 98),Z3637,(R u82 Z1009 82)⟩,⟨Z1274,Z2332,(R Z3960 u126 126),Z1274⟩⟩,⟨⟨Z512,(R u63 Z1571 63),Z2700,Z4081⟩,⟨Z786,(R (R Z1982 u55 55) u167 167),(R u128 Z3110 128),Z786⟩,⟨Z1076,Z2205,Z3900,Z1076⟩,⟨(R (R Z1366 u59 59) u155 155),(R u63 Z2385 63),(R Z3978 u79 79),(R (R Z1366 u59 59) u155 155)⟩⟩⟩,⟨⟨⟨Z300,Z1424,(R u128 Z2475 128),Z4031⟩,⟨Z614,Z1752,Z2789,Z4116⟩,⟨(R u18 (R u1 Z838 1) 18),Z2041,(R (R Z3200 u64 64) u190 190),(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2256,(R Z3925 u96 96),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R (R (R Z352 u67 67) u69 69) u79 79),Z1490,(R u98 (R u82 Z2577 82) 98),Z4048⟩,⟨Z674,(R u98 Z1829 98),(R (R Z2934 u59 59) u185 185),Z4134⟩,⟨Z952,Z2093,Z3469,Z952⟩,⟨Z1227,(R Z2299 u173 173),Z3945,Z1227⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),Z1534,(R (R Z2646 u119 119) u123 123),(R Z4067 u96 96)⟩,⟨(R Z748 u143 143),(R u98 Z1932 98),Z3001,(R Z4157 u126 126)⟩,⟨Z1023,(R u98 Z2160 98),Z3661,Z1023⟩,⟨(R u18 Z1297 18),Z2343,(R Z3965 u79 79),(R u18 Z1297 18)⟩⟩,⟨⟨Z530,Z1614,(R (R Z2722 u55 55) u181 181),Z4093⟩,⟨Z790,Z1988,(R u63 Z3125 63),Z790⟩,⟨(R u82 Z1109 82),(R (R Z2221 u111 111) u123 123),Z3904,(R u82 Z1109 82)⟩,⟨Z1375,(R u63 Z2394 63),Z3985,Z1375⟩⟩⟩⟩,⟨⟨⟨⟨Z185,Z1394,(R u63 Z2402 63),(R Z4019 u96 96)⟩,⟨Z548,(R (R Z1632 u64 64) u160 160),Z2736,Z4104⟩,⟨Z795,(R (R Z2010 u111 111) u119 119),(R u63 Z3136 63),Z795⟩,⟨(R u82 Z1121 82),Z2229,Z3912,(R u82 Z1121 82)⟩⟩,⟨⟨Z310,(R Z1442 u96 96),Z2499,Z4036⟩,⟨Z621,Z1780,Z2872,Z4121⟩,⟨(R u82 Z909 82),Z2046,(R (R (R u63 (R (R Z3247 u55 55) u59 59) 63) u64 64) u191 191),(R u82 Z909 82)⟩,⟨Z1191,Z2262,Z3931,Z1191⟩⟩,⟨⟨Z385,(R (R Z1499 u95 95) u125 125),Z2597,Z4054⟩,⟨Z716,Z1852,Z2958,Z4139⟩,⟨Z970,Z2102,Z3498,Z970⟩,⟨Z1262,Z2320,Z3951,Z1262⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R u63 Z1557 63),Z2656,(R Z4073 u96 96)⟩,⟨Z779,(R u98 Z1943 98),Z3085,Z4162⟩,⟨Z1051,Z2175,Z3774,Z1051⟩,⟨(R u82 Z1329 82),Z2362,(R Z3971 u79 79),(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z1401,Z2448,Z4024⟩,⟨Z599,(R u34 (R u1 Z1669 1) 34),(R (R Z2750 u119 119) u125 125),Z4109⟩,⟨Z814,Z2016,(R u63 Z3140 63),Z814⟩,⟨(R (R Z1154 u55 55) u151 151),Z2240,Z3916,(R (R Z1154 u55 55) u151 151)⟩⟩,⟨⟨Z317,(R Z1469 u157 157),Z2525,Z4041⟩,⟨(R Z643 u9 9),(R (R Z1796 u67 67) u97 97),(R (R (R Z2884 u55 55) u64 64) u184 184),Z4126⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z2053,(R u128 (R (R Z3316 u96 96) u126 126) 128),(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨Z1202,Z2269,Z3936,Z1202⟩⟩,⟨⟨Z403,Z1504,(R (R (R Z2620 u55 55) u59 59) u179 179),Z4059⟩,⟨Z720,Z1886,(R (R Z2964 u123 123) u125 125),Z4146⟩,⟨(R u82 Z1000 82),(R u34 Z2134 34),Z3613,(R u82 Z1000 82)⟩,⟨Z1268,(R (R Z2326 u111 111) u125 125),Z3957,Z1268⟩⟩,⟨⟨(R u73 Z489 73),(R u63 Z1566 63),Z2682,(R Z4077 u96 96)⟩,⟨Z783,Z1958,(R (R (R Z3096 u59 59) u64 64) u188 188),(R Z4166 u126 126)⟩,⟨(R (R Z1070 u69 69) u81 81),(R (R Z2195 u59 59) u171 171),Z3895,(R (R Z1070 u69 69) u81 81)⟩,⟨Z1341,(R Z2376 u126 126),(R Z3975 u79 79),Z1341⟩⟩⟩,⟨⟨⟨Z287,Z1412,(R (R Z2460 u64 64) u176 176),Z4028⟩,⟨Z611,(R u98 Z1739 98),Z2767,(R Z4113 u126 126)⟩,⟨(R (R Z827 u79 79) u96 96),Z2031,Z3187,(R (R Z827 u79 79) u96 96)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2253,Z3922,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z336,Z1478,(R u34 (R u18 Z2551 18) 34),Z4045⟩,⟨(R u73 Z663 73),(R u98 Z1826 98),Z2912,Z4130⟩,⟨Z938,Z2076,Z3327,Z938⟩,⟨Z1215,Z2276,(R Z3940 u79 79),Z1215⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),Z1515,(R (R Z2641 u119 119) u123 123),Z4063⟩,⟨Z733,(R (R Z1903 u69 69) u97 97),Z2978,Z4154⟩,⟨(R u82 Z1010 82),(R u98 Z2152 98),Z3639,(R u82 Z1010 82)⟩,⟨(R u73 Z1277 73),Z2333,(R Z3961 u79 79),(R u73 Z1277 73)⟩⟩,⟨⟨Z518,(R u63 Z1572 63),Z2706,Z4083⟩,⟨Z787,(R (R Z1983 u55 55) u167 167),Z3112,Z787⟩,⟨(R u82 Z1103 82),(R (R Z2217 u111 111) u123 123),Z3901,(R u82 Z1103 82)⟩,⟨(R (R Z1367 u59 59) u155 155),(R u63 Z2388 63),(R Z3979 u79 79),(R (R Z1367 u59 59) u155 155)⟩⟩⟩,⟨⟨⟨Z302,Z1428,(R u128 Z2478 128),Z4032⟩,⟨Z615,Z1763,(R Z2801 u126 126),Z4117⟩,⟨(R u18 (R u1 Z840 1) 18),Z2042,(R (R Z3201 u64 64) u190 190),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1182,Z2257,Z3926,Z1182⟩⟩,⟨⟨Z380,(R Z1494 u95 95),(R u98 (R u82 Z2583 82) 98),(R Z4049 u126 126)⟩,⟨Z703,(R u98 Z1836 98),(R (R Z2935 u59 59) u185 185),Z4135⟩,⟨Z961,(R u73 Z2094 73),Z3488,Z961⟩,⟨(R Z1230 u96 96),(R Z2300 u173 173),(R Z3946 u96 96),(R Z1230 u96 96)⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R (R Z1548 u96 96) u126 126),Z2647,(R Z4068 u96 96)⟩,⟨(R Z749 u143 143),(R u98 Z1936 98),(R Z3013 u126 126),Z4158⟩,⟨Z1026,(R u98 Z2161 98),Z3665,Z1026⟩,⟨(R u82 Z1316 82),Z2345,(R (R Z3966 u79 79) u96 96),(R u82 Z1316 82)⟩⟩,⟨⟨Z531,(R (R Z1628 u64 64) u160 160),(R (R Z2724 u55 55) u181 181),Z4095⟩,⟨Z791,Z1997,(R u63 Z3126 63),Z791⟩,⟨(R u82 Z1113 82),(R (R Z2222 u111 111) u123 123),Z3906,(R u82 Z1113 82)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u63 Z2396 63),Z3995,(R (R Z1389 u95 95) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
