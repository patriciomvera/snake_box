import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2577738 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 132503030800529) (lf 123709622395033) (lf 123155503644696)) (node (lf 97316511015049) (lf 138001260044443) (lf 66528037642343) (lf 14362001462)) (node (lf 12550627475) (lf 14430052551) (lf 1126034063570518194) (lf 14362312790)) (node (lf 12416589993) (lf 16174948497) (lf 974959) (lf 12416589993))) (node (node (lf 10134610055) (lf 1089970077883973778) (lf 53332555816989) (lf 123155772080156)) (node (lf 12013756563) (lf 106115557187741) (lf 4501501009324950700106) (lf 123157785346106)) (node (lf 10403111055) (lf 14027399305) (lf 8121147479) (lf 136354475212896)) (node (lf 837764100167843978) (lf 8929188018558074372242) (lf 8657969249) (lf 837764100167843978))) (node (node (lf 11476787339) (lf 1515577) (lf 123709890961617) (lf 14362001443)) (node (lf 47832447000599) (lf 4722659250934311747616) (lf 7449960495) (lf 12885770304)) (node (lf 53330676293649) (lf 14027432077) (lf 136904835801273) (lf 16107044970)) (node (lf 4058562945234340462606) (lf 4353854988144777773078) (lf 3309923) (lf 4058562945234340462606))) (node (node (lf 9731956875) (lf 864792845361676440) (lf 1941733) (lf 13087653934)) (node (lf 119309428007061) (lf 1728707) (lf 1085498367919587504) (lf 16107044931)) (node (lf 1876141) (lf 130855844003982) (lf 16846315707) (lf 1876141)) (node (lf 35737416605713) (lf 53332287348761) (lf 126453501706256) (lf 35737416605713)))) (node (node (node (lf 1597575) (lf 8855301943827363070096) (lf 8265118743802991411352) (lf 131951596797976)) (node (lf 936845489248256140) (lf 1126003273486385306) (lf 132506789404873) (lf 1876022)) (node (lf 33537051025421) (lf 15503909063) (lf 2007157) (lf 15435874394)) (node (lf 15637881001) (lf 132506252353737) (lf 909375) (lf 15637881001))) (node (node (lf 13355901063) (lf 12685090997) (lf 123709890863261) (lf 131951865233436)) (node (lf 46731190542357) (lf 106115557073053) (lf 68727060930667) (lf 12483117114)) (node (lf 1261710) (lf 1663051) (lf 7986896951) (lf 16107044965)) (node (lf 12684992683) (lf 7852466261) (lf 3326211) (lf 12684992683))) (node (node (lf 13624500363) (lf 35737953558553) (lf 15101264080) (lf 1876131)) (node (lf 14429659287) (lf 106115490054320) (lf 16175194287) (lf 12885917760)) (node (lf 1368227) (lf 14027415751) (lf 136904768684216) (lf 133057014022256)) (node (lf 97318524477583) (lf 119311441748119) (lf 83572547584016) (lf 97318524477583))) (node (node (lf 1187983) (lf 1116998273120665752) (lf 4353927054535982366758) (lf 11677769774)) (node (lf 972878684850667668) (lf 1679555) (lf 1990771) (lf 16644595832)) (node (lf 30239724216359) (lf 62128917192781) (lf 4722929499901061201980) (lf 30239724216359)) (node (lf 132503030849709) (lf 136903762043093) (lf 136349106503696) (lf 132503030849709)))) (node (node (node (lf 1335443) (lf 32439284424723) (lf 4501428942933745877066) (lf 10940022812)) (node (lf 1812127763) (lf 68723839311931) (lf 136905372803273) (lf 16241279030)) (node (lf 121506572230805) (lf 8486466154191170060422) (lf 112434528969722038816768052) (lf 16643981402)) (node (lf 58827026571307) (lf 8855446076609772716176) (lf 2048238) (lf 58827026571307))) (node (node (lf 84122371432583) (lf 16443220149) (lf 6510338139) (lf 11677319203)) (node (lf 99516339626131) (lf 4362592315) (lf 132507057627309) (lf 12483264570)) (node (lf 35736342732825) (lf 112163810721930) (lf 2039929) (lf 16644874360)) (node (lf 15906250925) (lf 14295916693) (lf 3326245) (lf 15906250925))) (node (node (lf 112709673787531) (lf 66524279021593) (lf 106993846205060452603936802) (lf 16241680498)) (node (lf 963853893275631750) (lf 12953518256) (lf 1974385) (lf 1597530)) (node (lf 10773348927599370633250) (lf 14027382927) (lf 8389615707) (lf 16241361010)) (node (lf 1071953480082866342) (lf 972895731106496662) (lf 9664118800) (lf 1071953480082866342))) (node (node (lf 11745222795) (lf 4501284810151336165402) (lf 128108608413863) (lf 131953073193006)) (node (lf 50031738724379) (lf 1876169) (lf 4501537041969656250418) (lf 123159664394326)) (node (lf 127005338427527) (lf 15101206733) (lf 1056887) (lf 127005338427527)) (node (lf 106114751783057) (lf 123709622509721) (lf 95667712540696) (lf 106114751783057)))) (node (node (node (lf 4764917767) (lf 133602810945683) (lf 1810525) (lf 105563585773596)) (node (lf 12013707411) (lf 68723839311901) (lf 9150634525732254580904) (lf 12482797626)) (node (lf 990878240020267148) (lf 15638012103) (lf 1103514964915290292) (lf 126458870415456)) (node (lf 102816082665643) (lf 133605092925651) (lf 8658067521) (lf 102816082665643))) (node (node (lf 5033287691) (lf 4353710855362368127014) (lf 4722803383716721393744) (lf 12482723875)) (node (lf 954862087519248530) (lf 4228341807) (lf 7584211051) (lf 12885639232)) (node (lf 53330676293661) (lf 15906480331) (lf 4722911483303528431672) (lf 131956831289446)) (node (lf 1433647) (lf 16443482325) (lf 3342661) (lf 1433647))) (node (node (lf 918828891648401546) (lf 106115288604825) (lf 827491) (lf 11677384750)) (node (lf 119307280507029) (lf 680003) (lf 132507192074449) (lf 15435874371)) (node (lf 1417385) (lf 16040681615) (lf 8255332411) (lf 1417385)) (node (lf 1450033) (lf 1777753) (lf 117657408552976) (lf 1450033))) (node (node (lf 1433743) (lf 138001394393259) (lf 8781695141208057757862) (lf 12482723894)) (node (lf 10537361547) (lf 1026937276964864194) (lf 134706483716275) (lf 14362165334)) (node (lf 1384489) (lf 16174948553) (lf 1007735) (lf 1384489)) (node (lf 132504104607917) (lf 136904298930389) (lf 10201096216) (lf 132504104607917))))) (node (node (node (node (lf 1138823) (lf 132504104607889) (lf 136904298930329) (lf 15369175064)) (node (lf 114908697059465) (lf 846779546229620890) (lf 66528037642313) (lf 737334)) (node (lf 12550627467) (lf 15503794375) (lf 1126034063570387122) (lf 15033172058)) (node (lf 11879653513) (lf 132506252353741) (lf 974943) (lf 11879653513))) (node (node (lf 11208351879) (lf 12416622771) (lf 68725718605853) (lf 15369207836)) (node (lf 14161240211) (lf 103916399665309) (lf 4501501009324950700074) (lf 12483076154)) (node (lf 10335993998) (lf 15638143177) (lf 8121147447) (lf 15033401440)) (node (lf 837765199679471754) (lf 1089987672217763986) (lf 8657969217) (lf 837765199679471754))) (node (node (lf 13624270987) (lf 35737953558581) (lf 123709823844560) (lf 14362632278)) (node (lf 10268893331) (lf 4722659250934311682080) (lf 7449927727) (lf 131954281152576)) (node (lf 352291) (lf 15906611405) (lf 136905574121688) (lf 16241279082)) (node (lf 97318524510375) (lf 4353854988144777674774) (lf 3342691) (lf 97318524510375))) (node (node (lf 9731956871) (lf 1116998273120764072) (lf 2007269) (lf 117659421818926)) (node (lf 119309428007049) (lf 1859779) (lf 1085498367919390896) (lf 16107724912)) (node (lf 1876149) (lf 130855843971214) (lf 16846307514) (lf 1876149)) (node (lf 62126769446929) (lf 66526426882073) (lf 9664544784) (lf 62126769446929)))) (node (node (node (lf 1204363) (lf 1466419) (lf 9150562459341049888920) (lf 133051108442136)) (node (lf 936845489248256136) (lf 1126002723126591642) (lf 132506789404841) (lf 15435874358)) (node (lf 3394471143134332141580) (lf 14430036103) (lf 68727597867123) (lf 868442)) (node (lf 15637749897) (lf 123709085524113) (lf 778303) (lf 15637749897))) (node (node (lf 13356032135) (lf 12416622741) (lf 123160135106716) (lf 133051376877596)) (node (lf 86321931657363) (lf 864795044787683484) (lf 68726792478765) (lf 131953878499386)) (node (lf 1228942) (lf 58829979623499) (lf 7986798679) (lf 16108003440)) (node (lf 15906218155) (lf 14564368595) (lf 3350935) (lf 15906218155))) (node (node (lf 15944059559947) (lf 66524816023607) (lf 123709823844560) (lf 15436374118)) (node (lf 118207768879239) (lf 106115490054320) (lf 1958119) (lf 14362001475)) (node (lf 1400995) (lf 16040730827) (lf 2056315) (lf 136355548954736)) (node (lf 96218744414351) (lf 119311441649815) (lf 85771570872336) (lf 96218744414351))) (node (node (lf 11745239183) (lf 1531963) (lf 4353927053985891008550) (lf 15369355310)) (node (lf 972878684850667656) (lf 1745091) (lf 4501537042520553046098) (lf 1015875)) (node (lf 30239724199943) (lf 53331750395921) (lf 4722929499900524331068) (lf 30239724199943)) (node (lf 106114751783081) (lf 119311441764505) (lf 9664692240) (lf 106114751783081)))) (node (node (node (lf 1597587) (lf 63225878470707) (lf 4501428942933745877018) (lf 95667980976156)) (node (lf 5570256915) (lf 68723570860085) (lf 136905372803241) (lf 16643981366)) (node (lf 103914386186381) (lf 5436416071) (lf 136905641320661) (lf 1015898)) (node (lf 32438747488267) (lf 1728595) (lf 8658067577) (lf 32438747488267))) (node (node (lf 92919001391241) (lf 9002857885867424759956) (lf 6510338135) (lf 11678277678)) (node (lf 99516339658901) (lf 4362592311) (lf 131957302001836) (lf 12885450816)) (node (lf 53328528777241) (lf 1679437) (lf 66528440393785) (lf 1015909)) (node (lf 12684992653) (lf 14832836821) (lf 3350935) (lf 12684992653))) (node (node (lf 112710479093899) (lf 106115288703129) (lf 106994141352965631956762658) (lf 16643981347)) (node (lf 1253401) (lf 1597507) (lf 62129856946257) (lf 15033172035)) (node (lf 1384611) (lf 16040730767) (lf 8389615675) (lf 16644014200)) (node (lf 1071953480082866318) (lf 118761685926038) (lf 102264245534736) (lf 1071953480082866318))) (node (node (lf 11745222791) (lf 4501284809600976371738) (lf 127008828350631) (lf 133052584837166)) (node (lf 50031738707987) (lf 1745101) (lf 138005152948451) (lf 14362124374)) (node (lf 783718705347707014) (lf 16174948557) (lf 1056879) (lf 783718705347707014)) (node (lf 132504104607919) (lf 136903762043081) (lf 10200989720) (lf 132504104607919)))) (node (node (node (lf 9597689991) (lf 133603213598867) (lf 53332555817045) (lf 13087506460)) (node (lf 10403111059) (lf 68723570810909) (lf 9150666052578913616040) (lf 13087752250)) (node (lf 990895282651873428) (lf 13490512009) (lf 1117027413064843444) (lf 15033253984)) (node (lf 96218878664843) (lf 118211795902611) (lf 8658034801) (lf 96218878664843))) (node (node (lf 9597722763) (lf 4353710855362368126998) (lf 4722803383716721393696) (lf 12483584058)) (node (lf 1237015) (lf 4228309039) (lf 7584211047) (lf 123158187999296)) (node (lf 35736342700049) (lf 13758980237) (lf 4722911483302723125304) (lf 133056342933606)) (node (lf 4058562945784431853606) (lf 14832803989) (lf 3162439) (lf 4058562945784431853606))) (node (node (lf 918828892453707914) (lf 136902151184553) (lf 958565) (lf 102266258800686)) (node (lf 101715094462601) (lf 811075) (lf 132507057856721) (lf 15436636262)) (node (lf 1482921) (lf 16040648847) (lf 8255266907) (lf 1482921)) (node (lf 35737416622097) (lf 53332287348821) (lf 9664413712) (lf 35737416622097))) (node (node (lf 1187857) (lf 138001394393243) (lf 1071984270166769830) (lf 12885426230)) (node (lf 12550643867) (lf 1630279) (lf 134706483585203) (lf 131955757547606)) (node (lf 11879653543) (lf 14027399313) (lf 1007727) (lf 11879653543)) (node (lf 132503030833297) (lf 123709622493337) (lf 13087473688) (lf 132503030833297))))) (node (node (node (node (lf 1204359) (lf 7084346957107568115856) (lf 136903761928345) (lf 126454038577176)) (node (lf 792713258540826760) (lf 1126003273486450858) (lf 66528037642281) (lf 15033172022)) (node (lf 837755303000948874) (lf 13490512007) (lf 1099011914909499570) (lf 827482)) (node (lf 15637815465) (lf 123709085556881) (lf 974911) (lf 15637815465))) (node (node (lf 13355835527) (lf 12685058227) (lf 68725987057693) (lf 126454307012636)) (node (lf 14161436819) (lf 103916399599773) (lf 4501501008774590709802) (lf 15369453626)) (node (lf 10335993998) (lf 14564270217) (lf 7986896999) (lf 15436914790)) (node (lf 4094009387) (lf 1089988771729391762) (lf 8657838145) (lf 4094009387))) (node (node (lf 11476885643) (lf 66524279136309) (lf 15101296856) (lf 1335386)) (node (lf 118207768879251) (lf 4722659250934043246624) (lf 16175194343) (lf 133053792796736)) (node (lf 417827) (lf 14832738445) (lf 136905574121656) (lf 16643981418)) (node (lf 97318524510351) (lf 4353854987594686316566) (lf 3309941) (lf 97318524510351))) (node (node (lf 9731956871) (lf 1116998273120764056) (lf 1892455) (lf 11677679662)) (node (lf 828746454143238280) (lf 11953940565911115726914) (lf 1085498367650955440) (lf 16241942642)) (node (lf 1026919682631073954) (lf 130855441318030) (lf 4722929499901061333084) (lf 1026919682631073954)) (node (lf 106114751783085) (lf 66526963769369) (lf 131951059927056) (lf 106114751783085)))) (node (node (node (lf 1335435) (lf 32439284441139) (lf 9150593986187708924056) (lf 136349643374616)) (node (lf 936845489248239752) (lf 1548349) (lf 136904835915977) (lf 868406)) (node (lf 86322065875085) (lf 15503777927) (lf 68727597867093) (lf 16107044954)) (node (lf 1400875) (lf 132505178546321) (lf 4722915986902753198142) (lf 1400875))) (node (node (lf 13745036271623) (lf 16443187381) (lf 123160135041180) (lf 136349911810076)) (node (lf 99516071190675) (lf 864795044787617948) (lf 68727060930637) (lf 133053390143546)) (node (lf 10335993998) (lf 58829979607051) (lf 7986798647) (lf 16242221170)) (node (lf 12685025453) (lf 14832804051) (lf 3178789) (lf 12685025453))) (node (node (lf 24740957921293) (lf 66524279136281) (lf 1859683) (lf 1335402)) (node (lf 14429642899) (lf 12953551032) (lf 16040911023) (lf 14362894422)) (node (lf 1466531) (lf 14027415695) (lf 8389615731) (lf 16107143280)) (node (lf 131403384971407) (lf 118211661586583) (lf 10939924496) (lf 131403384971407))) (node (node (lf 11745222795) (lf 4501284810151336230954) (lf 128108608643271) (lf 126455514972206)) (node (lf 972878684850651272) (lf 1679561) (lf 4501537042520553046066) (lf 1597564)) (node (lf 56628540203047) (lf 62128917192777) (lf 4612235521360850026556) (lf 56628540203047)) (node (lf 97318524493969) (lf 123709622509769) (lf 85772107743256) (lf 97318524493969)))) (node (node (node (lf 873787397950750854) (lf 63225610002451) (lf 4501428942933745811482) (lf 10469425180)) (node (lf 10134659219) (lf 68723570860077) (lf 9150666052579048063144) (lf 1015862)) (node (lf 121508719730837) (lf 14027399367) (lf 136905641320629) (lf 15033213024)) (node (lf 58827831894059) (lf 63228026216531) (lf 8658067569) (lf 58827831894059))) (node (node (lf 900812294115631238) (lf 65424767508519) (lf 6376087639) (lf 442403)) (node (lf 117108525703317) (lf 4362592303) (lf 130307430383788) (lf 13087801408)) (node (lf 35736342732817) (lf 14027432139) (lf 4722911483303528562776) (lf 1876092)) (node (lf 15906349229) (lf 16443449557) (lf 3178821) (lf 15906349229))) (node (node (lf 95118293082253) (lf 136902151184565) (lf 1035953273856082082) (lf 16644333688)) (node (lf 3246879176145877778452) (lf 581699) (lf 62129856946225) (lf 15033983072)) (node (lf 1417379) (lf 16040681671) (lf 8255332459) (lf 1417379)) (node (lf 1071953480082833550) (lf 118761685827734) (lf 105562780467216) (lf 1071953480082833550))) (node (node (lf 1171591) (lf 103916399648923) (lf 1071984270166999238) (lf 136351119769646)) (node (lf 50031738707979) (lf 1876173) (lf 138005152948435) (lf 15369683030)) (node (lf 1035920284480454790) (lf 14027432081) (lf 1056863) (lf 1035920284480454790)) (node (lf 132503030849681) (lf 119311441666201) (lf 102264782405656) (lf 132503030849681)))) (node (node (node (lf 10134560903) (lf 837768498751226002) (lf 53332555817037) (lf 117658213859356)) (node (lf 12013723795) (lf 106115557187765) (lf 61030211084363) (lf 117660227125306)) (node (lf 990895282651873420) (lf 14564335817) (lf 8121147507) (lf 131956428636256)) (node (lf 102816082649227) (lf 133605092909203) (lf 8658034785) (lf 102816082649227))) (node (node (lf 10403029131) (lf 4353710855362368028694) (lf 4722803383716721328160) (lf 12886237248)) (node (lf 47830433718291) (lf 1581121) (lf 7584210991) (lf 15369502784)) (node (lf 53328528744465) (lf 14832771277) (lf 136905641238745) (lf 136354877866086)) (node (lf 4058562945784431853582) (lf 1761367) (lf 3318163) (lf 4058562945784431853582))) (node (node (lf 1171471) (lf 136902151184537) (lf 1876195) (lf 105564793733166)) (node (lf 119307280507017) (lf 1630403) (lf 132506789224625) (lf 868419)) (node (lf 1876137) (lf 130855844004038) (lf 8255266875) (lf 1876137)) (node (lf 62126769446959) (lf 53332287348809) (lf 123154966773776) (lf 62126769446959))) (node (node (lf 2951695242168969052172) (lf 102816351084699) (lf 1071983720075411622) (lf 548918)) (node (lf 102814874558611) (lf 56630687899719) (lf 138005018599635) (lf 133055269191766)) (node (lf 12416524455) (lf 16175079633) (lf 1007711) (lf 12416524455)) (node (lf 106114751733905) (lf 136903762026649) (lf 117657945423896) (lf 106114751733905))))) (node (node (node (node (lf 1335431) (lf 8855234388183685070992) (lf 9150593986187843240136) (lf 10201415704)) (node (lf 936828446616682632) (lf 1126003273486450842) (lf 136905372803303) (lf 827446)) (node (lf 33537319477275) (lf 127008023060679) (lf 1126033512673722546) (lf 1876058)) (node (lf 12416524425) (lf 132505178579089) (lf 909407) (lf 12416524425))) (node (node (lf 11208417415) (lf 16443154611) (lf 123709890928797) (lf 10469851164)) (node (lf 15944596496403) (lf 106115557138589) (lf 1941613) (lf 126456320278586)) (node (lf 1261718) (lf 15638012041) (lf 7986896983) (lf 1876074)) (node (lf 11879686315) (lf 1744981) (lf 3162371) (lf 11879686315))) (node (node (lf 13624369291) (lf 35737953558569) (lf 15101296848) (lf 15033720928)) (node (lf 10268893319) (lf 106115557171377) (lf 1974511) (lf 136352327729216)) (node (lf 811043) (lf 8707854109071898132620) (lf 136905573990584) (lf 1015914)) (node (lf 131403519221931) (lf 119311441748167) (lf 3187075) (lf 131403519221931))) (node (node (lf 11745239183) (lf 1116994424494424216) (lf 4353927054535982596134) (lf 123156980039726)) (node (lf 972861642219094152) (lf 1646787) (lf 1085497268139327664) (lf 16643981379)) (node (lf 1368103) (lf 1712209) (lf 4722929499901061333052) (lf 1368103)) (node (lf 97318524526737) (lf 123709622509781) (lf 133050571571216) (lf 97318524526737)))) (node (node (node (lf 1597579) (lf 63225610018867) (lf 51133398278219) (lf 10201563160)) (node (lf 1204243) (lf 35738222026781) (lf 136904835915945) (lf 16107044918)) (node (lf 103914386186389) (lf 127008023044231) (lf 68727597867061) (lf 16241279066)) (node (lf 32438747504683) (lf 132506252353681) (lf 2056431) (lf 32438747504683))) (node (node (lf 40133852274697) (lf 12685058197) (lf 121510263619740) (lf 10469998620)) (node (lf 117108257235091) (lf 851282596235411612) (lf 68727060930605) (lf 136351925076026)) (node (lf 18143888220177) (lf 13758980235) (lf 7986667575) (lf 16643981413)) (node (lf 11879686285) (lf 16443416787) (lf 3309861) (lf 11879686285))) (node (node (lf 86321394720907) (lf 66524816023577) (lf 63229100089443) (lf 16107462768)) (node (lf 14429642887) (lf 12953551024) (lf 1958063) (lf 737347)) (node (lf 1859747) (lf 16040730823) (lf 8389615723) (lf 136355683172466)) (node (lf 792729753094504590) (lf 118761685926086) (lf 95667175669776) (lf 792729753094504590))) (node (node (lf 1171595) (lf 4501284810151336230938) (lf 128108608643239) (lf 11677810734)) (node (lf 1269787) (lf 1745097) (lf 4501537042520552914994) (lf 14362034262)) (node (lf 127005338443943) (lf 62128917192721) (lf 1056891) (lf 127005338443943)) (node (lf 132503030849705) (lf 136904298930391) (lf 10939990040) (lf 132503030849705)))) (node (node (node (lf 1105927) (lf 133603213615283) (lf 4501428942383386017818) (lf 102265050841116)) (node (lf 10403094675) (lf 68723570860061) (lf 8855486620552901755048) (lf 105565599039546)) (node (lf 846763051944411276) (lf 14564270279) (lf 134706483601589) (lf 15369764960)) (node (lf 58827026554891) (lf 50033618214931) (lf 8658067553) (lf 58827026554891))) (node (node (lf 900812294652502150) (lf 65424633258023) (lf 1843297) (lf 1335350)) (node (lf 954862087250813074) (lf 4228341815) (lf 1957999) (lf 117660629778496)) (node (lf 53328528777233) (lf 14832738507) (lf 4722911483303528562744) (lf 15435907174)) (node (lf 8707709976289488486540) (lf 14564368533) (lf 3293509) (lf 8707709976289488486540))) (node (node (lf 112711552868493) (lf 136901614280857) (lf 1089996469384528034) (lf 1335420)) (node (lf 3246879176145877778440) (lf 614467) (lf 62129856716849) (lf 1876163)) (node (lf 1482915) (lf 13624729743) (lf 8255332443) (lf 1482915)) (node (lf 1071952929991475342) (lf 118211594469526) (lf 13087408144) (lf 1071952929991475342))) (node (node (lf 11745222791) (lf 103916399583387) (lf 1071984270166999206) (lf 11677958190)) (node (lf 10537361555) (lf 1876181) (lf 134706483716307) (lf 126458199326806)) (node (lf 1035923583015338118) (lf 15101206729) (lf 1056831) (lf 1035923583015338118)) (node (lf 106114751766673) (lf 136903762043033) (lf 105563317338136) (lf 106114751766673)))) (node (node (node (lf 13355786375) (lf 1089973376486105250) (lf 68725987057755) (lf 10469720092)) (node (lf 14161207443) (lf 106115557187757) (lf 59930564976683) (lf 12482986042)) (node (lf 990895282651824268) (lf 15638077641) (lf 8121147495) (lf 133055940280416)) (node (lf 783720904639398026) (lf 963886882651390098) (lf 8658034753) (lf 783720904639398026))) (node (node (lf 10403045515) (lf 4353710854812276670486) (lf 4722803383716452892704) (lf 1597603)) (node (lf 47830433718279) (lf 4722659250934311747632) (lf 7449960551) (lf 126456722931776)) (node (lf 53330676293657) (lf 15906513101) (lf 136905641107641) (lf 15436054630)) (node (lf 4058562945784431820814) (lf 4353854988144777773126) (lf 3162467) (lf 4058562945784431820814))) (node (node (lf 9731956875) (lf 136901614182553) (lf 1908965) (lf 11677491246)) (node (lf 101715094446217) (lf 1663171) (lf 1085498367919587536) (lf 1597546)) (node (lf 1482925) (lf 114362766901390) (lf 8255135803) (lf 1482925)) (node (lf 62125695688721) (lf 66526963769431) (lf 15369109520) (lf 62125695688721))) (node (node (lf 114908697059469) (lf 138001260109979) (lf 1908841) (lf 1597494)) (node (lf 102814874558603) (lf 12027736542807803314182) (lf 1126034063570518226) (lf 136353804124246)) (node (lf 15637749927) (lf 15101206673) (lf 1007679) (lf 15637749927)) (node (lf 132504104607913) (lf 136904298930377) (lf 10201284632) (lf 132504104607913))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d560ef81e30cb9 0x1d542e781dd0ba9 0x1d5e18e82f88eab 0x1d661b2831506c1) (w 0x1d6e39c84bd0cd9 0x1d6c25d84c30ce1 0x1d760ed82c48eb7 0xbe23afc1e30589)) (q (w 0x147c29a476187ea 0xacc32c47638902 0x12ec2c64765856a 0x1da60bf849a8ecf) (w 0x1d5a3b5c02106c5 0x1dbe1b1876d866a 0x1dc61ba837b05f1 0xb123b9c16d0375))) (q (q (w 0x1084314477583ba 0x4f421f47778e1a 0x157434f477986de 0xacc33c477b8ab6) (w 0x12fc39c477d8562 0x10cc377477f8972 0x10d438147818862 0x198a3c0c7810de2)) (q (w 0x1a4a3c1c6750a42 0x1a023c2c5210a5e 0x1e1e3c286ff0a46 0x1a2a3b7c76f06c9) (w 0x1cf23c4c51f0a46 0x1e263c486930a5a 0x17823c5c1950379 0x523c6c5d90612)))) (q (q (q (w 0x12623c7c14d0436 0xd723c8c31908e2 0x1e4e2c78373065e 0x146a3cac291057d) (w 0x7740dd4797845a 0xcfc27047998572 0xf523cdc58f09ca 0x14ea3cec315063a)) (q (w 0x147c2c9879f8902 0x654142869e8f43 0x88c10e47a3831a 0x1e9e1be84de8f4b) (w 0x5923d4c3ab0ed9 0x100422447ab84a6 0x1ebe1be84488f5b 0x49a3d8c0c90255))) (q (q (w 0x1ed633187b38192 0x1ede09380c90d01 0x523dcc0790251 0x39a3ddc6cd0c86) (w 0x19623dec3f10192 0x1b400a47bf80f2 0x1f0632c867f0c6e 0x11223e1c2b10585)) (q (w 0x166439147c58712 0x1b4432280148f8f 0x1f2e3d987808f93 0x1f3638984350e01) (w 0x1f3e32b86ed0029 0x1f4635a863d0029 0x191e32386d50029 0x1f4e34d863b0029))))) (q (q (q (q (w 0xaba3eac0f701f2 0x1f5e16682d1035a 0x16c417285ab0b71 0x1f6e184835c8fb3) (w 0x1d823d5c2590f55 0x1e4332476187d6 0x1f7e03787c88fbb 0x8f23f0c06f0c8d)) (q (w 0x133c2c847e38482 0x1f9e267865c8fcb 0x1af43f4c37105f1 0x1a0421a86828fd7) (w 0x1bd421a87068fdb 0x1fc632480148fdf 0x14bc33d47f385f2 0x18dc00a47f58d6e))) (q (q (w 0x66c0e947f78cfe 0x1fee0f282ce8ff3 0x1adc340824b0dfd 0x1a041ef86928ffb) (w 0xfdc2a347ff8d0a 0x1aec12587209003 0x1bc09448038d0a 0x592403c103100b)) (q (w 0x1cd432b867703ca 0x18dc14f87aa9013 0x74a405c6790d12 0x79432d480d80f2) (w 0x1a9433c87ab0576 0x201c00a463b8c76 0x15a23d5c67f0c6e 0x7ac33b480f8a9a)))) (q (q (q (w 0x190c0b248099012 0x16d417248118dea 0x1cd432b81649027 0x1a5415d88088caf) (w 0xfc42018786902b 0x5442d585b0902f 0x16c603681288b57 0x1f4415d81030cba)) (q (w 0x49a40cc6970cf6 0x2076080881b8186 0x5240cc6971032 0x19e433f8637103a) (w 0x207e03787d08c6f 0x208608181010f91 0xf5a411c06d0259 0x1972412c2dd05c2))) (q (q (w 0xacc3fb48278576 0x20a608181010fa2 0x20ae08181010029 0x1b1a416c0790259) (w 0x1c82417c67b0a46 0xb2a418c6850a46 0x164c363483383e6 0xe5420948358b32)) (q (w 0x1bec24386f6906f 0x165c2c987209073 0x20f619b84469077 0x1e4267837106c2) (w 0x21060fc82ce907f 0x8bc1dd81150171 0x210e16e8310822b 0xd7416f833705f1)))))) (q (q (q (q (q (w 0x157c3854845888e 0x21123bdc77b0d52 0x25408a484786e2 0xa44147862e822b) (w 0x18ac14786ac9093 0xb74171847c9097 0x18cc3308014909b 0x1adc21a86b8909f)) (q (w 0xeec08880b890a3 0x118c27f4111812e 0x6740e9485388ba 0xe6c1e9485580e2) (w 0xc7c24c485787d6 0x1d0242cc4e309c2 0x151242dc4bf0976 0x139242ec45f08c6))) (q (q (w 0x19c242fc31d0646 0x19ba430c7410982 0x218643084bd0972 0x218e33183df0ce9) (w 0x199c432c4c10e35 0x1c8c211870290cf 0xbcc1c848698c42 0x142c29c486b85de)) (q (w 0x21be186836290db 0x9c2438c2990581 0x21d614b8873832a 0x996134815b04c9) (w 0x9a60ac815f04cd 0x21de2c585750eb9 0x12d243cc21304dd 0x21ee27284e1067a)))) (q (q (q (w 0x1394270833f0969 0x81243ec15d0312 0xb841e8487f8302 0x21dc2ed488185ba) (w 0x10c435c87dd00d2 0x1a0c0b6870890ef 0x221625485649107 0x1f7a276c21309d9)) (q (w 0x8a415748878862 0x33c06680149113 0x223623084b49117 0x9c23cfc5750f3d) (w 0x6540e0488f852e 0x224e2c585871123 0x16b42d3c5c70b4d 0x65c44ac1510002))) (q (q (w 0x11fc29b41918322 0xb440ec81be912f 0x204072489982da 0x227619280349137) (w 0x227e3a2824b0d81 0x8fa450c2990585 0x12a42b548a38416 0x229e0148362914b)) (q (w 0x8f2454c5090acd 0x92411e48ab849a 0x22be0d381a0915b 0x1832458c1d90585) (w 0x19d2459c2490496 0x8f245ac6af032a 0x93429c48b782da 0x22ee1bc82f89173))))) (q (q (q (q (w 0x15a245ec16d0381 0x1d409548bf852e 0x230e0b681be9183 0xb02462c24b0589) (w 0x231e2c58575051e 0x6f2464c2130471 0x92c37448cb80ba 0x84c27848cd8d6a)) (q (w 0x233e109823a89e3 0x23460d481ad03a5 0x5d4469c17b03a5 0x235e0fe808491ab) (w 0xb0a46cc37906c5 0x10c438448db851a 0x221c3f048dd8e32 0x10c4350488780ea))) (q (q (w 0x8ea46fc1010d3e 0x1e442748e18182 0xc9404648e380ea 0x162c2ba875e91cb) (w 0x19c40ed85e491cf 0x1e7a474c1b903ba 0x6540dd479f8b06 0x23b626f86c291d7)) (q (w 0x5da477c24d0d8d 0xbe2478c4cf0996 0xf5c1e9830107ce 0x23d621886b891e7) (w 0x23de1f6830107a9 0xeb4221834907a9 0x23dc47982f90756 0x23ee47a86ba91f3)))) (q (q (q (w 0x23f6265830906c9 0x1faa3edc4cb0fb5 0x18623f5c6b506ee 0xf9c22248ff852e) (w 0x240e02281289203 0xf3c18487e502ed 0x1f963f583e70c7a 0x234a482c3d310a1)) (q (w 0x5dc0ba8907808a 0x163c1e783090252 0x33444587e5103e 0xf9c31e86b5120a) (w 0xf423f2c7eb10a2 0xf9c3f280270056 0xf5a3f2c8510fd6 0xbe2482c0270056))) (q (q (w 0x1f9447d49098766 0x1e426783608fcb 0x18f4486c1771217 0x243e42887e50fb6) (w 0x2446011802b06bd 0x5da3f2c7e5121e 0xd843ed890b00ea 0x163c428863d0fd6)) (q (w 0x207e03a881e921f 0x5dc0ba89070259 0xac18483cd0fa2 0x243c1cd881f06ca) (w 0x1f94428863d0b1e 0x241e47885908fcb 0x241c013802b07a9 0x1f94428863d07ce))))))) (q (q (q (q (q (q (w 0x1f6c488890c8fcb 0x1f94428863d0fd6 0x20ac0d047e591f6 0x74c024888b025a) (w 0x1f94428863d0d6a 0x5dc0ba815902f6 0xac428863d0612 0x235646a8176920f)) (q (w 0xd5c3f28355120d 0x115c23a43558fca 0xf5c0bf839d11e2 0x1af403c888b02e6) (w 0x1f94021801506aa 0x241e42886b50c7a 0x18f4483807902ed 0xe6c1f383d082ef))) (q (q (w 0x1aec47883630fd6 0x214444586b90862 0x18f400a817706aa 0xddc47d49078d6a) (w 0xd5431e88f106c6 0x57c104490d82ee 0x5cc2a381d304c2 0x115c23a817f0936)) (q (w 0xf3c0648399075e 0xdfc1f388d5025a 0x1ad41b187eb06fa 0xd54428863d0d7a) (w 0x2434023804902ee 0x1f9448388f50d76 0xf520bbc63d11e2 0x1af435a89050f52)))) (q (q (q (w 0x9c1aa87e510a2 0x9343cf47a982ee 0x23562fb86c70fcb 0x23d435d83f107de) (w 0xf5435f86c307b2 0x1ea41b184cb098e 0x8c1aa867b10a2 0x23b20bbc177004e)) (q (w 0xd5629d879f08fe 0x137c27181850931 0x162c2be888e8f53 0xf9c1f682f8911f) (w 0x23c6126867a91db 0x1aea482c30b07ad 0x10c419b8335088e 0x11c35a86b90662))) (q (q (w 0xcd418a82f8920f 0x22aa486c44307aa 0x138a487c58b0b06 0xffc17c491186fa) (w 0x241e483812c9227 0x1b2448ac50b09d5 0x115c23e86bf089e 0xf5c1c9839d0d8a)) (q (w 0x110c36083ef0d8e 0x1ad42c1857d066e 0xd5c0bb863d0d7a 0x10d435b8359069a) (w 0x1adc47c8907103e 0x1af435a86b9086a 0x23b41ea434d91f6 0x19ea47cc35f06e2))))) (q (q (q (q (w 0xf641f883ef11aa 0x1afc26384430d86 0xe6c3f587db06ba 0x10c435d88f9103e) (w 0x1af41a684350d6e 0x1adc1eb86b90d6a 0xbe246ac6b9086a 0xf5c3ce8907875a)) (q (w 0x235435e86b5067a 0x1b2447887a08f3b 0xfc41f785f70d8e 0x1b0c1ec88f50d76) (w 0xd7435f84c707aa 0x21441a6879d0fb6 0x152411685188f3b 0x65444748d58a86))) (q (q (w 0x23d60518126911f 0x23c42c1857506a9 0xfbc1a185f70d8e 0x11241ec88ed07e2) (w 0x1f6c35f86bd0d6a 0x111c3ce835b069a 0xd3635c84350d6e 0x4aa1aac0a1024d)) (q (w 0xd44095434d869a 0x23ec1a6879d11e3 0x119e0b68466869b 0x15223cec5090a85) (w 0x8f4234824108fe 0x11a62c585870b06 0x1aea47dc16d121d 0x243e35c84310892)))) (q (q (q (w 0xf2c476832f06bd 0x10c435d86bd121e 0x207c31e86b51116 0x243e1a686b9019a) (w 0x150c2a38189092d 0x1afc47d86c7122f 0x115c32e847d1233 0x1ad4024834b03ae)) (q (w 0x2ec0bb863d0d7a 0x246e1be8377069a 0xd943f384cb1231 0xf3c1cc83af1236) (w 0x1ad444580bb0d7a 0x19ec066881f0c7a 0xddc1a680c90bee 0x243c1be87eb07ce))) (q (q (w 0x246635c84310d76 0x11a61a680bb08d1 0x60448dc1850a91 0x7540eb819b0412) (w 0x19740b684688413 0x75a104c1770412 0x1b1c47d865d1206 0xd3405d81770412)) (q (w 0xdf41bf85f7103e 0xd3c35f84310d76 0xf9c48c82fb0612 0x32433d890f0fd6) (w 0x10c435d888b019a 0xd3431e86b50d72 0xddc3f4417790a2 0x162c2c3878a8413)))))) (q (q (q (q (q (w 0xdfc034835e869b 0x133c03c836488d3 0x131c1be835c8c7b 0x17ec47d86e88fd3) (w 0x2ec06483ef0cfe 0x132c41283cf0db6 0x5fc0b947eb85ba 0x1e7c36d884d08ea)) (q (w 0x19fc2fd86e9049a 0xf3c06483d907de 0xb8c16e863f104a 0x1fa437187eb0012) (w 0x10d4366863d109e 0x3c00982dd0da2 0x10d43dd47eb8012 0x17bc00a481f8f92))) (q (q (w 0x23ec32545ef8bf6 0xb7c17087ea909b 0x8241d683ce8fd7 0xfbc2248445069e) (w 0x54324884d0caa 0x213c2f787f70fd6 0x32405d84cb099e 0x8742804649819a)) (q (w 0xe8c0b1845d08c6 0xddc1b883ad05f2 0xf341e4835f088a 0xd3c1e7484d8b1e) (w 0x23ec398434f8892 0x180c33586890e4a 0xf2c1f3835f0412 0x20ac426834f07de)))) (q (q (q (w 0x133c0378129008e 0x33406480bb0996 0xb3a426c00f001a 0x81c428c2d10452) (w 0x21a481c15b02be 0x169c2da490f806e 0xbc01682e50002 0x35406b80a9014e)) (q (w 0x894166402d825e 0x1152017c7a5043a 0x84444a40a7899a 0xd3438540a9841a) (w 0x8c428d40d583be 0x836150842e81af 0x1112108c84d0c91 0x16d61e985a7875a))) (q (q (w 0x193a0a9c1530029 0x1fdc32a864b0fca 0xf5c05180150bde 0xfc426584c706b6) (w 0x20941a9844907b2 0x8440958127007e 0xfbc1ad83d48c93 0x846108812b0c92)) (q (w 0xb3c166818104cd 0x19261c482f886b7 0x2302426c05f0251 0x8461088919819e) (w 0x2476224833d0889 0x247e17682f30816 0x24860378075103d 0xddc224831706bd))))) (q (q (q (q (w 0x187444787cc9247 0x5441580f90d3a 0x248409480ef0fd6 0x133c33186f90c86) (w 0xfe437f46438422 0x1fbc1af820911f6 0xd2c41e482b8fd6 0x248c24b434b8662)) (q (w 0x1bfc2a185470312 0x82422288fb0772 0x17f41a5835f1056 0xc01480c70fda) (w 0x1fbc33186f70c86 0x1fac26384cf0996 0x844490812b0176 0x88414687a28c87))) (q (q (w 0x1c3c22784a30ad6 0x1f3448184ff0952 0xdfc20c83ad0772 0x15d422484450412) (w 0x19942c785870afa 0x1c2c263870d099e 0x10d432284550e12 0x1fbc3f584cb0c86)) (q (w 0x23ec3f646458422 0xfec1fc85ff0e22 0x248409580bb0412 0x10d438484cf0cca) (w 0x1fbc3f584cb0c86 0xd7a322c6450422 0x1f2402389230622 0xa41a5835e8f47)))) (q (q (q (w 0x10d432287a30006 0x2484094812b0c86 0x190e10887eb0996 0x4ac34f805d1125) (w 0x5b4385809b0202 0x132c3f686650e12 0x191610884cf0c86 0x176c3d1c1df037d)) (q (w 0x1914094805d00d2 0x1994386870902da 0x1fb4263858b0b0e 0x191610884cf0996) (w 0x17403487a30bb1 0x1bec2c585870252 0x198c37b816d098e 0x132c3f68645086a))) (q (q (w 0x22423d1c211099e 0x404095869d00ba 0x1bdc0b687a30136 0x191421a86f90cc6) (w 0x132c3f6858b0b0e 0x84610884cf0c86 0x4a4321c09b0255 0x1e8e3ec81508c8b)) (q (w 0x1f6616881ad0599 0x1112415c8730df1 0x81a41ec447063a 0x1a7a439c7d9030a) (w 0x1c42447c69d086a 0x19942ff870911f6 0x1bbc078861c9123 0x1bdc21a87089127)))))))) (q (q (q (q (q (q (q (w 0x198c21a86649243 0x17f421a85fe9247 0x249e211856a924b 0x24a62be85750952) (w 0x24ae37d84350e19 0x1b2222ac45d08a9 0x10b2496c5970b4a 0x10fa215c42b05e6)) (q (w 0x1bc095442d86de 0x24c61dc84fe925f 0x151a499c28f0f85 0xf4a49ac5430312) (w 0x111a49bc3d7062e 0x14742c64939870a 0x10c42cb858c9277 0x24fe2af8836927b))) (q (q (w 0xb02438c59910e1 0xd0c25a49418b3e 0x14d62848534896b 0x153c25c84a90941) (w 0x7c18d80369287 0xc6e24384e4803f 0x251620083fb05f1 0x1922489c3f91225)) (q (w 0x6c425a46498706 0xbe24a3c4e509be 0x252642f84e10962 0xda4a5c5610b21) (w 0x253604680890036 0x75a4a7c30907ad 0xd82469c4cf11a6 0xd24a8c047007e)))) (q (q (q (w 0x147c2c64953830e 0x255e3ad866d12ab 0x4aa4acc06906c5 0x17c091495b80d2) (w 0x4cc07c86128247 0x257e20f843a92bb 0x16322dcc5b905c9 0x1d8c33849618aa6)) (q (w 0x258e06d80848ec7 0x10f24b2c06f0259 0x136c2a1496786ce 0x25a620f843889b7) (w 0x2be05783fb01d1 0x11124b5c5510b19 0x16324b6c3b50772 0x1d8c336496f8a56))) (q (q (w 0xa5c078826e8ec7 0x109c4b9c61312e3 0xf3c01483d292eb 0xd84012835c92ef) (w 0x25ee1b3843892f3 0xb424bec2410a6d 0x624168497f8482 0x260e1be89789303)) (q (w 0x173a4c2c3d90889 0x25e4188498780d2 0xf6421c431186ba 0x262e1f789169313) (w 0x9b24c6c3ef0885 0xeac2d3498f8522 0x11dc0be85488b4f 0x14bc32c4991891e))))) (q (q (q (q (w 0x2656186847c9327 0x1da623a876908f9 0x222a4cbc4870a85 0x19da4ccc6610c66) (w 0x16dc172499b8b2a 0x16de20f866485cb 0x13fc28382270a35 0x261e0a08986844f)) (q (w 0x4ac07b80630029 0x184c2e780f91116 0x18cc09c81410f6a 0x10f2319c3bd0cc2) (w 0x3c420a488b883e 0x15444ab499d8abe 0x267e15b865a92af 0x268622383b30891))) (q (q (w 0x268e07d82a1050d 0x137a4d2c309079d 0x16542c649a7890e 0x26ae1ec87629353) (w 0xb124d6c09f11e9 0x53c22a49af8492 0x5ce0a4817288ab 0x14621cfc2e1073d)) (q (w 0x53c22b451988c6 0x8860a6822088af 0x6821d1c2e10745 0x52c0cf41a18296) (w 0xe8617083a0833f 0x5d21d2c2e10749 0x117c3c841758292 0x87e0a6821e8f23)))) (q (q (q (w 0x1e5a10ec14d0439 0x118c28d479788c6 0x68e0a581a28a37 0x1db2198c2df0661) (w 0x117c24a476d85be 0x125e22f8496892b 0x12ca24dc45f0935 0x117c24c44b388c2)) (q (w 0x1e960a687a48933 0x22ba471c06f11c5 0x53c05348af8296 0x35e1dc80d6814f) (w 0xbfa288c45b0a21 0x51c22942ff85aa 0x11460a3845088a7 0x215242bc0c510ad))) (q (q (w 0x16843bc49b1899e 0x1e5615887948ef3 0x10b2017c14d005d 0x154c43a442d8b42) (w 0x24f62a8893c90eb 0x8fa4d9c4270889 0x209447949b5856e 0x6460a1819091e7)) (q (w 0x10ea4dbc4330785 0x10c44af49b98b4a 0x211e176884692bf 0x24ddc52f0b19) (w 0x16b40a840018b52 0x5462d781508b53 0x16ea2d6c5c70b7d 0x16f417245af8b8e)))))) (q (q (q (q (q (w 0x62d9800085cb 0x520a4c1490029 0x53c00a415782ae 0x52e0a58014829f) (w 0x520a6c14d0029 0x192c00a415582aa 0x16ee32880148b67 0x522dec64f0029)) (q (w 0x195400a45bf8c22 0x184632680148b8f 0x59200ac5cd0029 0x340b24007800e) (w 0x460088164801b 0x114a0b2c63f02c9 0xb6c228445385b6 0x114e22c845288a3))) (q (q (w 0x1fc2228c45908a1 0xb8c22a45cd8dae 0x115e22e84568c7f 0x29a325c17f0f21) (w 0x118c06b40a788ba 0x53e171814e81af 0x260a0b2c6d702c9 0x1b6c2d9464d898e)) (q (w 0x16ee37285ba8b67 0x16fa2dec6e30b79 0x1ba42e345bf8c36 0x184636f86108b8f) (w 0x1e5200ac5d70029 0xae443a464f8b32 0xd2e16f834a8ca3 0x257a32ac4bd0f31)))) (q (q (q (w 0xbd442346d78b2e 0x1e5621a893e8f23 0x16323ccc2fb06b9 0x19942ad84bf1246) (w 0x12fc2c647f18cde 0x19bc43ac55b108f 0x260e452866e927f 0x196c4dec2b70cb1)) (q (w 0x56424c84e4937f 0x1ea44e0c88d0362 0x27164df858c9387 0x19bc332855b097e) (w 0x19b4331852b1246 0x11142ad8974938f 0xf9c4de820b0cde 0x199433582f9138e))) (q (q (w 0x158432d86770a0a 0x25d6330845509fe 0x2741e988e10cc5 0x90432c87a50be2) (w 0x19741fc854704ba 0x15dc2c985990cea 0x82c33b89750ae2 0x115427f85050ac2)) (q (w 0x25b4330866b05f2 0x169c330866b05f2 0x25b6330866b05f2 0x13fc4bac561137d) (w 0x4aa4dec66108aa 0x24741e489c791c6 0x26f417989ad073e 0x1c0a649ad92da))))) (q (q (q (q (w 0x147c3f849bd801a 0x24fe28f893e8fe3 0x4ac09380a111c5 0x19ac1b888450796) (w 0x163c3f8891d05e6 0x198422a84ff0a0a 0x1fc633689ad12da 0x24bc471834b11f1)) (q (w 0x19ac3308371108a 0x24741e383c905e6 0x23e617980a5073e 0x14024e4c55b0b19) (w 0x25b4330845511f2 0x3c430948f98fe2 0x272e20c84290826 0x243249fc93f0ce9))) (q (q (w 0xd841e383cd066e 0xe741b888e306c6 0x23e42c7893f1246 0x19ac33086750fe2) (w 0x19944b682f30cda 0x10a44b947f1935a 0x19ac48b83830886 0x248c295887491f3)) (q (w 0x196c47c83ef0cc6 0x14142b0820b0cee 0x198422a866d09fe 0x19bc332855b12da) (w 0x25b243ac7f1135a 0x30432c48f9923a 0x248c2f8852b0782 0x24361f784030cc6)))) (q (q (q (w 0x21d41c988f907b2 0x138a3f8c66d0fe2 0x89415748758686 0x138c2a081f9059a) (w 0xe0c1a18429128e 0x19741c1891d088e 0x164c2cc86710cea 0x163c2b086770b2a)) (q (w 0x24fe33584ff0a0a 0x111a4b9c5930ced 0x165433883831396 0x14042b086770cb6) (w 0x23e41f7839f014a 0x24fc1c989730cea 0x198422a87f10aea 0x19942ad896d05e6))) (q (q (w 0x22fc30947f18cde 0x111a45fc4190852 0xe0c3b1493f86e2 0x11543358226935b) (w 0x272e4b682f30cc2 0x26b433589470ec5 0x56c24c89ad088e 0xf644e5858f0a36)) (q (w 0x25b4179867511f2 0x3424e5c7f10a12 0x4a409389cd8042 0xb34157821b04ea) (w 0x14fc32e84290fb2 0x1d9449f83ef0806 0x110a49fc515123a 0x248c4b749cf86e2))))))) (q (q (q (q (q (q (w 0x24fc47c83ef0cc6 0x12fc33084550a0e 0x19942ad896d0cda 0x24fe3f889cb0cde) (w 0x156c4b688bf139d 0x19dc284866f0cca 0x24fc2b0865b0fe2 0x248c29589c4917f)) (q (w 0x158445f83ef0cc6 0x19b425f89cb127e 0x22fe33786650ab6 0xa140af8045033d) (w 0x26fc06b851b050e 0x6a40cf493f888e 0x28c4b7c28b050e 0xfbc1cf89bf0016))) (q (q (w 0xbcc1b888f9127e 0x22fc27d84f512da 0x14b42c644fb8fe2 0x1f0e14887c2927f) (w 0xf1c26388e306c5 0x26ac4e48923073a 0x12fc33a851f135a 0x19bc332896d0cda)) (q (w 0x13ec3f888bf0a12 0xf6448688f907b2 0x19b445f839311f2 0x22fe4b9867489f7) (w 0x139c3ec81ff1379 0xd0c48e853d0a7e 0x111c1c1866b0cc2 0x11542b085070436)))) (q (q (q (w 0x25b41c185150cc2 0x105424f856c91f3 0x3c414b855b04e2 0x19bc20c84290c26) (w 0x19dc2bb85750a12 0xe0c47c84470cb6 0x16542cc86710cba 0x127e4b688bf0cee)) (q (w 0x19c42b6c4c70b21 0x127c27a86770b2a 0x127e33287f109f6 0x19c227dc32f109d) (w 0x46a3f8c3831336 0x163245fc2a101f6 0xeb449848f98a9e 0x14041d78506921b))) (q (q (w 0x25b607781289263 0x16324b9c4cb0b21 0x13142c849ab90c2 0x27160218330935b) (w 0x16324e5c36306ba 0x6c444649cf8f06 0x19c24e8c4df09ca 0x127a4e9c66f1286)) (q (w 0x272433749d592e6 0xe6449149c990c2 0x249e14b892693af 0x4624ecc513132d) (w 0x276e07c81290076 0x16324eec2a9059d 0x229433849df92ea 0x10643d7866f052e))))) (q (q (q (q (w 0x111421386130cee 0x152c43089de93c3 0x278e1be844693bf 0xecc489878313be) (w 0x19ac17c89e107ce 0x158432d854b0cc2 0xf9c4d249df93aa 0x127c4ef89d71246)) (q (w 0x275e330866b05f2 0xdc419b87db139d 0x278604f839e93bf 0x2da4f2c0a5073d) (w 0x46408e8095045e 0x10a449c40b7824e 0x27a64dd865893cf 0xa2c14f8041033d))) (q (q (w 0x15aa4f5c129050e 0x156c4e749ed8532 0x213a4e7c66f10c2 0x344f7c011000e) (w 0x25d64ba89d493e3 0x156c4ef849d0ad5 0x10a430982970832 0x3c420c855b082a)) (q (w 0x275c24f84290c26 0x158432d86770cde 0x275a4bac97513aa 0x25d422389df86e2) (w 0x27ce243894692eb 0x27cc33884a9124d 0x19ac22384290c26 0x27d633b866f0ab6)))) (q (q (q (w 0x22c624388b109c9 0x196c4ba89df13e9 0x127c4ea858f0ac2 0xf5a4bac66513ae) (w 0xd8c47180cd073a 0x248c26583710612 0x25d624f89d712ea 0x19d44eac3f913b1)) (q (w 0x19dc2ca85930ce2 0x25d4330866b05f2 0x27cc33a49d7893e 0x19dc3388593098a) (w 0x1fc424f866b1336 0x1fc4223897513ae 0x13aa24fc97513ae 0x19bc285851d089e))) (q (q (w 0x1fc63368557072a 0x1fc4331834f0b21 0x199433b83ad0766 0x19cc330866b05f2) (w 0x19ba3f8c675093e 0x19dc2858557110a 0x127c33986750832 0x248a4bac6650ce2)) (q (w 0x904166499b934a 0x1fc44d6897493af 0xee41d989168fe3 0x1fc4330866b05f2) (w 0xbe41d987af12e6 0x27c23f8c6610cd6 0x277e335825504b6 0x19ba4bfc1d912fd)))))) (q (q (q (q (q (w 0xecc3d749f58952 0x25d4330866b05f2 0x1740ec807c92eb 0x27de078841280fb) (w 0x4a4167807d0b9d 0xa3414c865d06fe 0x15ac07781070212 0x12a420c83670826)) (q (w 0x19dc338866f0892 0x1f61ca85570c26 0x10c001884306c5 0xdf418881078662) (w 0x109c331807d132e 0x163c24f86730cca 0xecc3f883b912ea 0x1f6330866b05f2))) (q (q (w 0x245a084c5570b19 0x1f43d7866b134a 0xecc1dc8975075a 0x1f6330866b05f2) (w 0x1f44cd87af122d 0xecc1d683b912ea 0x1f6330866b05f2 0xa642b447f1888a)) (q (w 0x25d628585570846 0x1d8a4cdc0fb0cb5 0x132c33b89f98a16 0xf6424f86730b22) (w 0x27f6011814893f7 0x27ee3f889fb0ce9 0x27ee4fd807d13c5 0x4aa4ffc043109d)))) (q (q (q (w 0x15542c64a0180c6 0x28162ac858c9407 0x159a503c24f11cd 0x6144c04a098952) (w 0x11141f389229417 0x7fc15389ee941b 0x19ac16882cd03f2 0x283e05d812a93df)) (q (w 0x12b625784ad0f45 0xb4416681ad040d 0x19b417e85b8895f 0xcb419587690002) (w 0x105c17d80bd017e 0x19a433583bf0782 0x49a05ec6310cbe 0xf0407780bf8176))) (q (q (w 0xe9c3378457017a 0x163c2a586750a3a 0xe541fd85f107b2 0xbe43f883e70cc6) (w 0x127c33986610cd6 0x1f44fd844706fa 0x283417c40bd8cca 0x2f403e86610cd6)) (q (w 0x7e414f82ce80fb 0xbf626e82d0817b 0xbe403e83f90fe1 0x163203ec6610cd6) (w 0xa64494432d8a4a 0x18c61fc8444874f 0x196232fc02507ad 0x19ac4f846698a46))))) (q (q (q (q (w 0x1fc609c89b88f47 0x13aa494c1ad0f45 0x3241e9440f881e 0x27ee1c9841093e3) (w 0xe8a319c6330be1 0xc1c1ea83cf013e 0x13142448474941b 0x9c0b94a11860e)) (q (w 0x285610182ce9427 0x11d2319c13f0c65 0x94c3d14307860e 0x286610184e4942f) (w 0x1314176848913a1 0x286e28588848913 0x11da50ec54b0b21 0x146a50fc47d0632))) (q (q (w 0xc3c1ea4a218462 0xa2411282209447 0x3144274a258516 0x192422340cb8196) (w 0x28a619189d0944f 0xb34075811501d9 0x24064808a26822b 0x10f2506c2ef1419)) (q (w 0x3bc1374a2b884a 0x28be10182d0945b 0x19742e785f104ba 0x28c609c81370266) (w 0x288a458c9671161 0x33c1ea4967819e 0x17c09e85ce9467 0x1ed409489990be2)))) (q (q (q (w 0x5ca51ac663024e 0x28de23b84750056 0x1db24f9c4c513e5 0x124417c4a398756) (w 0xfcc1f482f89477 0xc1e246830687e7 0x101620283fd05f1 0x2352246c25d05a1)) (q (w 0x28f624389970772 0x1d5e1d9833d0ead 0x28fe177849111a9 0x2352520c25d0a91) (w 0x19ca521c2ef063e 0x424339432d865a 0x291611885188213 0x291e17782f300f9))) (q (q (w 0x125e24b815b0a31 0x292633985290cb1 0x1962525c991146d 0xa444584a4d8a5a) (w 0x294618e8488949f 0x1e8a529c9930cc5 0x23e43374a558962 0x145410b850291f3)) (q (w 0x13fc4f2850094af 0x1e66194879893cb 0x104252cc0690251 0xf643ccc3bf0f32) (w 0x2184243866c94b7 0x238a52ec66f097e 0xc2423a4a5f81ee 0x26640954a618996))))))))) (q (q (q (q (q (q (q (q (w 0x28d42e7895d00d2 0xe541df495d827a 0xd7418b8310946b 0x25761de895c94c7) (w 0xfdc532c5f10876 0x29a61ec866714cf 0x16344bd84b714b5 0x29a43318527072a)) (q (w 0xf6433986670aae 0x1dac1ea4a5b8cca 0x284c23e476b8616 0xc24530848f07aa) (w 0x29a602a81169427 0x1974520825d05f9 0x10f409e81410be2 0xbf61b383810b9e))) (q (q (w 0x297425f8a4b0cd9 0x42425b866f08ae 0x42652d86611492 0x1992524c555108d) (w 0x27fc1b141098212 0x27fe18487db0ed6 0xbfa525c76114c9 0x661e083bf0032)) (q (w 0xc244ff809f07a9 0xd9c4c442ff934a 0x27fe02083609313 0xf941ea80cb0be1) (w 0x8c0b94a5b87b2 0x11f40bf836314bb 0x115c53084cb0612 0x10e43334a658cc2)))) (q (q (q (w 0x5ca532ca6506ce 0x5fc5328a5b0006 0x199c1848a6108fa 0x198422b81090cea) (w 0x15543cc4a5b8996 0x19941ca84cb0cde 0x19cc331897b0a3a 0x203e285880e94cb)) (q (w 0x199c52d886314c9 0xf5a52dc1090cea 0x10c20889990726 0x26661ae83630652) (w 0x296c532c8470cd9 0x19d428e866f0aaa 0x1592084c6730212 0x134e285843909a6))) (q (q (w 0x144617285c50a21 0x19bc2a789931355 0x61428a87a28b8b 0x29042a382cd035a) (w 0x19741fb825d05a2 0x198c4ae86330be2 0xb322e2c6750b8a 0x171421d463384ba)) (q (w 0x171608486670cee 0x2662484c3371211 0x1544184843906ce 0x199426586670cee) (w 0x26ae28489e492bb 0x14c44ae89cf0cc9 0x255c332495d8b8a 0x17162e2867712ba))))) (q (q (q (q (w 0x132c4d284fd1425 0x255c4f4866292af 0x25cc1ec854b10c2 0x144c27f49578cea) (w 0x2934336495d8732 0x255c3ad88f9139f 0x17162e281090cee 0x171433489c90cc9)) (q (w 0x19a619c84de8b8b 0xdcc26384870fb6 0x255e21d866691f3 0x27263338a6714a5) (w 0x152c2c684bf0cdd 0x173c1c089d093d3 0x17c4204813d05e6 0x27ba509c4c70cce))) (q (q (w 0x1bc4c3865d13be 0x137c0d8833906c2 0xff417c83730f36 0x255c51886131426) (w 0x131c335866114a2 0x1714243866714ce 0x255e2e284c70b22 0x4f447180c30be1)) (q (w 0x284e4f4866c93df 0x1642518c3ab0811 0x22ea520c4c71426 0x255c52048bb86e6) (w 0x29824abc5c51392 0x121c4cb89a509ee 0xde424889d09393 0xd82520c4c705f2)))) (q (q (q (w 0x273a526c32f00de 0x4242e289571392 0x294e1ce83d2939f 0x211e337854f108d) (w 0x4244e4866d139e 0x273e4ab86770b8a 0x274428a818114a9 0x265c2a484df09ca)) (q (w 0x153c2638a65090e 0x19dc33189930cde 0x255c4e7897b1327 0x255e2e281090cce) (w 0x19bc2a789c914c9 0x1e924e7c67507b2 0x14b44e74a55813a 0x272433686770cb2))) (q (q (w 0xf644c9867507b2 0x255c1ec82fd0cea 0x171433a81090cce 0x255e0c084e485fb) (w 0x13f4427802308f9 0x1e4c065894f073a 0x19ac33083090ede 0x27a23c9c2f3098e)) (q (w 0x10343c9866d0a3e 0x14c42e282ed05e6 0xd8a3c9c10905fa 0x264e18487db138a) (w 0x19ac33087931495 0x253a3c9c3d90cce 0xcbc065866513f6 0x1992065c7db0652)))))) (q (q (q (q (q (w 0x115411383c71332 0x1034337854f0196 0x19ac33082ed05e6 0x14c42e284c70212) (w 0x292c33b879305fa 0xf64333866b0cc2 0x32e1ec866712f6 0x103617682f3080d)) (q (w 0x2ec0958a5f024d 0x82c4b883c30c26 0x272c17d846d0a0a 0x152c33b84c713a2) (w 0x1e4e33285610cb6 0xd944ccc0470251 0xeac4c48792938b 0x284c5288407076a))) (q (q (w 0xf642e281090cce 0x32c20687830cc6 0x1712065c2fd0a62 0x22ea065c0cb0ada) (w 0x19844d282ff0732 0x211a17fc4c70cd6 0xbfe17f866d0a3e 0x19da203c3391381)) (q (w 0x2c408b42ff85fe 0x184c3d188e3054e 0x3bc078848b03f2 0x197420a84df09c6) (w 0x261c19483390676 0x1e4e263836306ba 0xb32423c2250439 0x146c3cb89898462)))) (q (q (q (w 0x49c07b86129383 0x173c1b0813711c6 0x131c26f8a190672 0x173c4f7836091c7) (w 0x137c50c88e30672 0x89449448e3898e 0x138a494c2cd05a2 0x1e8c25889c983f2)) (q (w 0x11b428289290446 0x131c4e088e30916 0x30c27d48e385e6 0x261c2f883610256) (w 0xc34471865d027e 0x196c29884c70f26 0xb3a27dc6650ac2 0x1e8c0fc84e3036a))) (q (q (w 0x4a23c9c9290446 0x261c1b0833112a2 0x14d428287930cba 0x272c23f848b08da) (w 0x131c21d84fb13a2 0x153c29888630f06 0x1e6227dc6770cde 0x131c33284fb0726)) (q (w 0x14c443187830cc6 0x13ee33b866f0a9e 0x164229ac66913a1 0x1ea227dc4c709f6) (w 0x13ec1888407880e 0x14c4263866b0cc2 0x13ee298886312f6 0x131c4e5831913a1))))) (q (q (q (q (w 0xbfc27d837905da 0x171408486670196 0xcdc48340cb85fa 0xbf60fb8a168213) (w 0xd9217fc0810069 0x16dc33b44fb861a 0xe8a065c0cb0cce 0x27c4d245c58756)) (q (w 0x253a32ec30907aa 0x1da2334c0a30136 0x15223c1c4750646 0x5ca12fc48f04be) (w 0xe541e0479382f6 0xbf617e85f091c7 0x111a494c33109f5 0x19ac0658a470412))) (q (q (w 0x142c45c497b8cc2 0x261e18b89ca9173 0x25ec214807d0892 0x19ac0658a470412) (w 0x1ea44fc407d8cc2 0x8241f783090cea 0x198433580cb148e 0x149c3cc497b87b2)) (q (w 0xd0c4bd8663072a 0xf6421782ed0f22 0x291c1048449088e 0x1534330866b0196) (w 0x184c33b86650846 0x10bc223479980fa 0x19843358a470412 0x19cc24f82ed00fa)))) (q (q (q (w 0xcb203ec0cb0f32 0x153c265866d096e 0xcb633b807d0cde 0x127c3ccc3ff0891) (w 0x32c5238209065a 0x274a196c6610cd6 0x113c2858a1b081e 0x147c33284c70ce2)) (q (w 0x132c336832d0cea 0x1f433b866f0a9e 0xfb44d58762881f 0x131c2c78a4707b2) (w 0x1f433084cb08aa 0x19cc24f832d0cea 0x82422480cb081e 0x198433580cb148e))) (q (q (w 0x32e1dc82f880fb 0x137a196c5970ced 0x8ea207c2f90686 0xcb403e466d8176) (w 0xd0c4d38a62865b 0xfbc22383370ec7 0x19d433586611226 0x19c41be84c70b26)) (q (w 0xcb4333807d0b2a 0x1654338837d0892 0xcb4333807d0cee 0xcb61b8891280fb) (w 0x2912335c25b0a91 0x25ee2a382cd0772 0x26fa4d5c5050ac5 0x6140d687a3053a))))))) (q (q (q (q (q (q (w 0x1f42a082d1059a 0xc8c505849a9383 0xed428c49c19382 0x273e11885448a33) (w 0x27d42bf85770acd 0xb3414685450a12 0x270433b867100fa 0x7dc3bc85ce8acf)) (q (w 0x97414f85f1059e 0x1f42b389bf13be 0x159e1ec86670ce2 0x1f44e0c2a1137d) (w 0x184c212856a93a7 0x15dc33784a913a6 0xb34146807d0afe 0x47a337c6710cce))) (q (q (w 0x10e42f8841901c2 0x6bc2e7836f0ef2 0x21b2070c7a303ee 0x9041ec85850aee) (w 0x15844d1486d80fa 0x88c32c82b70cb6 0x6041ec857701c2 0x21b4339807d059e)) (q (w 0x4cc17e85ce81c3 0x184c212843b026e 0x15dc167818101c2 0x203a070c3d900fa) (w 0x10944c142fd8aee 0x38414689c10c26 0x19c403e857f0aee 0x19dc2b386750cde)))) (q (q (q (w 0x61424d40e18cce 0x143425645678646 0x94429d44ad8a1e 0x9462c28577090a) (w 0x184a242c66f0ced 0x196409982b71336 0x4a43d182530be2 0xdbc2e7806903ee)) (q (w 0xb3c0c0843b0872 0x277a337c07d0aee 0x222436c9bf053e 0x96403487a30366) (w 0x4cc1b385cf0be2 0x184c21d8439026e 0x19bc16382291382 0x19c42db807d0aee))) (q (q (w 0x260e09e843c8cdf 0x7dc2f885cf06de 0x1f42bb89df04ba 0x39c1d880b88b9f) (w 0x213c012801b07a2 0x207409580fb0206 0xadc32d80c90f6a 0xf7c2f882530cb2)) (q (w 0xf4633a886307ca 0x21b416785b70b9d 0x19c403e866f07a2 0x3843338677090a) (w 0x9c04f814881c3 0x12162ad868c87a3 0x16de3c383090f11 0xf522e7c0f70fed))))) (q (q (q (q (w 0x10944dc466f87e2 0x218e14c86148f6b 0x1a4a4cdc7790be5 0x3242f949b9849e) (w 0x274e022814a9383 0x1a4c3ff83e51381 0x7c40ea49c1886e 0xd941ba833093d3)) (q (w 0xf541d5876e93df 0x173a4fac9050616 0x10cc21f45cf81f2 0x78c16149f987c2) (w 0x22962a788a493f7 0xbe2505c1dd0585 0x26b2509c429084e 0x10843f84a178ac2))) (q (q (w 0x28162928a048fe3 0x1a24008800d0fed 0x8c0e487929433 0xc5c18e89ca8f27) (w 0x253a525c4b705da 0x1efc1b14a51873a 0x296e34684c1096e 0x74a52fc0071431)) (q (w 0x25a434a4a6583ea 0x299e25e865892d3 0xcc2535c1e903a5 0x19643df863d1332) (w 0x12e434783730982 0xe7a52dca5b0d1a 0x12e43464a6d8756 0xf644b44a6f8d1e)))) (q (q (q (w 0xd9c34185870ae6 0x75a4b4c37d0d0a 0x29ba469c8d302ea 0x12dc1b0896992d2) (w 0x11c44e84a6f80e2 0x12fc347868b03ae 0xcbc024868d0972 0x12dc0388a6f0692)) (q (w 0x1304346432f94b6 0x75a197c32f0cb2 0x242a1a4c1d5115e 0x1d5c17c8a6f866e) (w 0x292c344867f0766 0x292e34684c10cb2 0x103210cc2190a09 0x1a2433f82f3144e))) (q (q (w 0x1a2c18484b90d1e 0x292c52d868d097e 0x1034198890a881b 0x1a342608659065e) (w 0x274419c890a865f 0x25a41978487134e 0x12fc32c868f0d16 0x12dc34684c10972)) (q (w 0x103607d8128865f 0x210a4b4c07906c5 0x2782525c3170052 0xcd419849e18756) (w 0x29c6211869494b7 0x29ce08181010fed 0x111a52fc68914bd 0x9641684a7586fe)))))) (q (q (q (q (q (w 0x286253cc1fd14ef 0xb3250cc2a9054e 0x29f61538a7b84a6 0xa1a53fc1f713b9) (w 0xa9c1664a818436 0x2240c1801e9507 0xa9c52f4a85810e 0xc9c4a64a878552)) (q (w 0x5d2544c08d0316 0x14542804a8b82fe 0x40c0cf4217842e 0x161429c4a8d850a) (w 0x1a3c452868c951f 0x5bc0e84a91898e 0xa7c14e8a5e9527 0xa240508284952b))) (q (q (w 0xdbc03485d0952f 0x238e29388e29533 0x46408d81b300b1 0x2a7607886509537) (w 0x2a7e04d89510fed 0x2a86129825914bd 0x245a551c1950945 0xf5224bc8d5092e)) (q (w 0x5321e8c3cf07a2 0x129246ac09d0042 0x7a442c4aa5832a 0x9241604aa782b2) (w 0xa3c2c585751553 0x2ab6124823a9557 0x2414557c5c507a9 0x33c3234ab18616)))) (q (q (q (w 0x237c08187811567 0x2ad6350812b0252 0x1e0255bc09d0299 0x5640d04ab9819e) (w 0x1141a488d302ea 0x296c1b14abb91a6 0xd2255ec63d14b7 0xf5255fc1d7008a)) (q (w 0x18f451cc3631472 0x4aa482c30b120a 0xc244694ac180f2 0x2b0e02380450c7a) (w 0x3343238ac58252 0x1e43c08ac11572 0x162c5564ab9899e 0x5240eb4aad8b06))) (q (q (w 0xb7c31e4ac78296 0x33c4824ac985ba 0x18f2482c4cf00f2 0x5f402481750612) (w 0x133c03c81d503a6 0xc2402488d29597 0x2b36267836306c2 0x2b3e2c58575135d)) (q (w 0x22b62c1858b1159 0x2b040668ac50f91 0x133c38386ef120a 0x2ae4219843100f2) (w 0x271603789c48867 0x2ae606780cd0f91 0x4ac0938669110d 0xc2426589c51572))))) (q (q (q (q (w 0x5fc0b94ac58f02 0x176a0b9c47508fa 0x7740ed870d0702 0x28c07c87c895a3) (w 0x1a406489f1024a 0x4e42ed85ff0c3e 0x221a569c141027e 0x4ac1e98ad58146)) (q (w 0x1c4406487cb07ee 0x1e04124824b0bfe 0x1a7c555861e8f97 0x2ae441085ff01f2) (w 0x21dc09581290192 0xf2c4ad4877857a 0x21dc0a08ad30bb6 0x4fc2ff4ad38616))) (q (q (w 0x21de06780c910ee 0x4ac0938ad507ad 0x1e043e58ad310ee 0x162c44c47cb8e06) (w 0x146a43bc6650b0e 0x14141da822d0a7e 0x11ac109844d0e1e 0xbec43b82410472)) (q (w 0x28405183d707a6 0x221c55c812711be 0x161c2c5805d00de 0x19940b687810b06) (w 0x5dc56288dd0866 0x1f8a11cc6830f96 0x19940b685830b16 0x1c2a235c12b0176)))) (q (q (q (w 0x11ac16881d911d6 0x4a406788210d3e 0x1f2c0bb82390256 0x2b1446e868302da) (w 0x10cc2c3858b0cca 0x23ac38d42398f02 0x161c2c582d103b2 0x10c455a84330cce)) (q (w 0x3343f087e30472 0x1e042c1858b019e 0x8e4218866702da 0x65438d446b8866) (w 0xb3414687cb84e2 0x3bc46f823d0482 0x11ac0958127110e 0x5b42be85830b16))) (q (q (w 0x10cc11c84310cce 0x15f42c587ca88d7 0x1c8a3e5c4330cce 0x3dc31087cb052e) (w 0x49c44380ef11be 0x10c423580bb0256 0x19a4093446b8472 0x33c0954669819a)) (q (w 0x19a444386470f97 0x1e042658309138a 0x1a12334c2390862 0x10c433488dd08d6) (w 0x4c4555446b8472 0x180434280f90c42 0x2ad406780c90c8e 0x1e04443812b0252)))))))) (q (q (q (q (q (q (q (w 0x11ac0bb82390862 0x76c09a89328cd3 0x237c07b85dd0c42 0x334095812700d2) (w 0x199c3c085750cd2 0x5dc21982390862 0x4ec473423988d6 0x11ae03a84fa8867)) (q (w 0x49a27dc4cb10dd 0xc8c23d4669819a 0x17f406685ee8f03 0x21de184847c90df) (w 0x5ca443c7fd0589 0x2abc1eb48998612 0x22a6454854691bb 0x1c9246fc1dd135d))) (q (q (w 0x239e22e845f14c2 0xc2447e8a39129d 0xb6c22c889491d7 0x24ce184847a88b3) (w 0x11f251cc19504d9 0x342555c023004a 0x1c6255ac0030016 0xc1446c4ac582da)) (q (w 0xc641b148d9898e 0xc66263837913a2 0x2b3a1bcc48708ed 0x109c1044acf8276) (w 0x31c3e44ad38892 0x8242244ad58186 0x8e407480b515af 0x111a56ccad50da2)))) (q (q (q (w 0xfec4a282090852 0x2b66368823915b2 0x2b6430f81351141 0x15d456785ff0e26) (w 0x228621a87ef0b16 0x2b6e0348ad50255 0x2b6c49280c11159 0x228621a88a10bb6)) (q (w 0x22c1b1818b003d 0x1a456d84c709ca 0x77456885db1256 0x10d445081d903b6) (w 0x62e04d881e803f 0x4ac09483630052 0x21ca450c2390422 0x21ce1688545134e))) (q (q (w 0x162c450805d037d 0x22b616881d90b0e 0x2494455c0c11155 0x162c19689450e22) (w 0x10d436887ef0b06 0x1f92568c23906e2 0x454388892507c6 0x10d456884450a92)) (q (w 0x1f9611c837d1256 0xc34095818b0251 0x248423d818b86a2 0x5ec0c281830fca) (w 0x22b41be837f095e 0x7c35c821105a2 0x7e0dc84350472 0x6543f2c561111d))))) (q (q (q (q (w 0x22b60de870b08ae 0x1644198836500ba 0x11f436885870b16 0x77c1b884cb0316) (w 0x24ac21a837f0bb6 0x5b4490823906fa 0x2ba0c5c01f02ce 0xfe422440af95aa)) (q (w 0x2bc492824d0e22 0x13cc23b40af8472 0xd0c4398a450a7a 0x111c16680691226) (w 0x1c4445085910892 0x8e4124824d0d72 0x2b4626586d10fde 0xabc072815b0069))) (q (q (w 0xb4409381ad012e 0x1c4412586b9059a 0x207400284030802 0x25c0934add8472) (w 0x2b6c56e80e915bf 0x2b442ff8ad515b2 0x13ea057c7ef015e 0x24242234ad180ea)) (q (w 0xd841b183030892 0x1c2a56cc4cb0472 0x49c0778add8ca2 0x2b5440e888f0e26) (w 0x5b44908ad1103e 0xbe4214861f003e 0x111c36883b30fde 0x2b8621a82390316)))) (q (q (q (w 0x14f4439887102ed 0x223c2b0845708ee 0x269c495859101aa 0x2b84492840b025e) (w 0x1c4c21483430c3e 0x2bc265858b05f2 0x176c02e81b902ce 0x2b4440f8ad900d2)) (q (w 0x1b4400f816d1242 0x111c1d984350fde 0x1e02057c18b0472 0x59c05784cb0606) (w 0x112400f816d1242 0x4aa00fc2390316 0x7c34140af804e 0x1d4094401f886a))) (q (q (w 0x187c09a88c68317 0x1f7c41080f7111e 0x1e06095812700ea 0x1e0456a8acf1249) (w 0x7c120843503b6 0xd7a3c0c1770fda 0x244c19b8345150a 0x1124223826510e7)) (q (w 0x176c034837f15b6 0x1b443f782390f02 0x2282132c01f086a 0x1e0611c806906fe) (w 0xa4463c33106c9 0x228404d83710f92 0x84421a812b0252 0x1da2450c23904ca)))))) (q (q (q (q (q (w 0x1c443cf8921115a 0x161c2c583d9065a 0x10d436885910482 0xdf449583770fde) (w 0xa6c0c848ad8472 0x6f42b5816b02d2 0x162c2ba84a9037e 0x187c385857d0b0e)) (q (w 0x11143898419084e 0xd4449581df115a 0x1c143f7837d0412 0x8443f686d10d9e) (w 0x1f7c047805d0472 0x1f92047c075086a 0x150451b845701aa 0x6e421a86d104b6))) (q (q (w 0x35611c82110b22 0x49c44780ef0ca1 0x35448f8ad5103a 0x10bc17687911086) (w 0xecc03a87df0c3e 0x23c22484470e16 0x1e042ed88a100ba 0x7c11c82650422)) (q (w 0x224206ac4350e26 0xbe44e580bb0606 0x10a409389451226 0x1b443f780d501ee) (w 0xecc03a87df0372 0x22840478449088e 0x84421a87810bb6 0x7c3f6823904ca)))) (q (q (q (w 0xd0c4e4801081ab 0x62420582f904a6 0x24ac4a385410646 0x1f7c36887ef01aa) (w 0x112422383b300ea 0x1e042ed88a1011e 0x8e41328211086a 0xcb4223401f803e)) (q (w 0x35611c808f888a 0x320dec3370661 0x2ad409541b7836e 0xa6e18b884284cb) (w 0x3bc4108add111d 0x1bc38980030252 0x4a2181c01f086a 0xc0c30f870581f2))) (q (q (w 0x7e21a801f00de 0x26d42c8820b1355 0xee41d6816708e6 0x111442181d7111e) (w 0x271402281030fda 0x160c56a80c7128a 0x4a409580bb099e 0xdc400f89230fba)) (q (w 0x1fbc21a86d10412 0x2af2181c23906ee 0xc0c13287c90052 0x4ac094809b099e) (w 0x10d400f87dd1246 0x254401487c88607 0x4a404d830306c6 0x133c21a87dd0256))))) (q (q (q (q (w 0x21c200fc01f1246 0x2252181c2490b16 0x2582025c04b009a 0x209c33d404d8b2a) (w 0x1b5c35c47818eca 0x1f7e56286848fbb 0x1bba3f2c0fb024d 0x1d32413c6830a5e)) (q (w 0x154c4c7488f8b46 0x179c0f886c49123 0x3400385ba912b 0x79400348a18e5a) (w 0x6a40d048ad83d6 0x4440e86a492c3 0x3400387d2931f 0x1c3e449ab8d4a))) (q (q (w 0xadc3e949c9801a 0x31c039812a958b 0x2b1656287f6959f 0x2b5634f82b70d05) (w 0x19624cfc2bb133d 0x202e4cf880b0572 0x74c0e784cd02e9 0x202c567807915b3)) (q (w 0xb3c12c829f0352 0x52c0a481d09017 0x2b6e0b2800d000e 0x2b6c56789b10b99) (w 0x1e8c4c789ab099e 0x202c52f82bb056e 0x1a0a2e6c25904a6 0xfc4fe480b8842)))) (q (q (q (w 0x1e8a4c7c1d303a2 0x26c654a829f0576 0x19624fec0111355 0xadc15c8aa103ca) (w 0x1b40a6828295bb 0x5945678129038a 0x1e45634ae1903a 0x52c0a682850b1e)) (q (w 0x20745708acf0206 0x96412981e502ca 0x173456e863b058e 0xa0c2b0822095c3) (w 0x31c4e34ae38512 0x20745718103109e 0x23024e3c7a3034e 0x2b8c5398ae5818e))) (q (q (w 0xaec55081a7103a 0x2b7431d8ae1138e 0x96412985cd058e 0x18ee54b898e8b9b) (w 0xa224e3c01115b5 0x2a5e0cc863b8c76 0xa6456dc4231149 0x2b862bb88a495bb)) (q (w 0x1c00680110fa1 0x13245534ae78d7a 0x14044988796954f 0x2bae03987d095d3) (w 0x2232576c4c903a1 0x13842728aef867e 0xadc567881895e3 0x17362e687810cf6))))))) (q (q (q (q (q (q (w 0x206606181010259 0x2bce036807302ad 0x1f42575c06d15d5 0x19ea57ac1010206) (w 0x108c17e4af7856e 0x2be6114828485fb 0x2bee0c0817d03a1 0x4a257bcaf70d2d)) (q (w 0x49c06380c30f82 0x2bf62e682b3056a 0x73a57cc22315f1 0x29ca57fc18102fa) (w 0xac43b28679159e 0x173657e85cd0566 0x1d9620f84210c5d 0x1a8408181010c8d))) (q (q (w 0x184c09985f095fb 0x163c05385009603 0x162c2bf8412814f 0x2c1632484e49607) (w 0x2bda583c7790d55 0x1b4562477d8efa 0x2c260958af780e6 0x26ae4d582b714bd)) (q (w 0x66c56280cf1611 0x2bdc4d581e5039e 0x2c263be825504b6 0x2c585c4cf0691) (w 0x297c15b86a4961b 0x1e45864b0f8022 0x66c56c4b099612 0x9c4d58ac503ca)))) (q (q (q (w 0x2c2403c812b019a 0x2c263be825504b6 0x267c4df82b90cf1 0xbbc2174b099612) (w 0x2c4647e8174961b 0x2bfc58884cf03ad 0x33c5628045008e 0x19640958129019a)) (q (w 0x196403c82b70572 0x267a588c2b70572 0xc0d04b1380f2 0x75258ac17d02ea) (w 0x17341348b151626 0x682589c679133e 0x1e40ea81711596 0x19e44cf82691626))) (q (q (w 0x20342e68b111612 0x2b2e5888679133e 0x162c56581f3160d 0xf9433c899f0efa) (w 0x2c442fa8b090d5e 0x33457b4acb8b9a 0xe4c07783d30252 0x1aa41958411082a)) (q (w 0x267c2c5857f15aa 0x23b422284190cf2 0xcae352869b0666 0x10460f9887b1201) (w 0x69422284191149 0x114c1b884a311da 0x15dc17285c102a2 0x1a6434d85890afe))))) (q (q (q (q (w 0x94431c86a30d4a 0x1aa419584830902 0x111c53788ec82a3 0x120c25681510892) (w 0x143420886ab04a2 0x1a6c134850f0a16 0x18e435186a50d32 0x19e44cf85cd0bea)) (q (w 0x14ec23f85390efa 0x2c4435782410b0a 0x2c4435885771612 0x69607b866882a3) (w 0xb3c0ea82af15ee 0x9a413381eb02fa 0x19e44cf85cd1612 0x1a82128c77d1622))) (q (q (w 0x5465888acb02a2 0x10bc0ba83ad1349 0x1f4c02280f903ae 0x4ac09480cd019e) (w 0x267c128815b00f2 0xf6448e84450cf2 0x2c4456586a102a2 0x111c1a0811e82a3)) (q (w 0x3dc08b42518852 0x267c267815085cb 0x2b620a8cb110cf2 0x1f4c022832b95fe) (w 0x4ac09480cd019e 0x5442e981f100ce 0x1df45888679133e 0x104613b82ce82a3)))) (q (q (q (w 0x52241c1010cd1 0x128e039806700da 0x12b612a825b000d 0x1cc57582b30f81) (w 0x33c414450d8372 0x120c286812b0252 0xb3c13c85908a73 0x73629c81cd038a)) (q (w 0xa0420881c70b21 0x54429c81cd0252 0x2adc2c78284839b 0x2b641638ac9158e) (w 0x4a457f80cf0206 0x54424181cd0256 0x7360a8853900f2 0x1e0213cc39b05f1))) (q (q (w 0xaec4ef4411839a 0x14e612d825514be 0x246453982bb109d 0xb3c0d38ae30206) (w 0x14e414f82550906 0x17062088151039a 0x18e633282bb0d05 0x19a642782bb0fed)) (q (w 0x199e33382bb0d09 0x1c4a351c5611501 0x1d963b2861f084a 0x1f062f5850b0bcd) (w 0x40c09480410511 0x173457c835a9053 0x213e0a885c10822 0x213c16781a7033d)))))) (w 0x213e0018411039a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,807172572689305748580954947656),(15,14362075223),(22,136127569817955574348880391086603411529738),(23,106115355795602),(37,16616688715103144019930474951534026758),(38,37783285803525794504884283),(62,95663820357678),(71,1121521666642116802),(83,9003105614084372316335),(84,16616688732438838669006218255830958086),(87,11208343687),(91,8117522241875204046988),(94,132504104689837),(95,1261591),(101,9039931538342447481026),(106,1121521666306359391),(107,136355885326525),(112,8855446067811665559598),(131,71939572733229025447207112),(132,8412710709141305884866),(136,121508115734677),(138,8154433764214355206280),(145,84672462856331),(164,873790146729820294),(165,873792345753075846),(166,873796743799586950),(167,124804368777350),(168,118209983750207),(169,873791246241448070),(170,873793445264703622),(171,873797843311214726),(178,107214464712872),(185,8781690634857772073094),(186,126455112851590),(187,12885680192),(197,1261703),(200,2170465435547780508135207559380998),(207,95669055742090),(208,102266125508746),(209,102266259726474),(210,14429692051),(219,4787213223945863495938016134922379),(222,14832722058),(230,118209916559423),(260,1026944424327389378),(262,8154415755863763951803),(264,131406740594783),(267,9224493566767821971637),(268,9003105606938620502163),(270,102266662445202),(271,133053390684339),(272,133052988022930),(275,75567014405474952301674706),(284,1835103),(296,1013422628717961364),(303,1121523315305160857),(306,117657945882763),(308,136351858401432),(316,68916704768357243050016915),(333,1035947225669755014),(370,846763051541749900),(382,37783396492986988576079901),(383,7379494858986439647366),(385,37782437037095381020942361),(387,9187550532427432255689),(392,71939572733229025312964802),(396,132504843001998),(397,9187564047074940551344),(405,6826088037025628405894),(406,9187505493132019638466),(407,14563532854),(408,13691871370),(420,8781487944834846146698),(421,131406740676746),(422,3948031106177258872846),(423,1076484020496949458),(426,12013715603),(429,1116998823077904536),(444,9187564047074940698790),(463,117661972979858),(464,1089988771796639890),(465,133055135768722),(466,133055269986450),(467,37783101309055213106634781),(488,7969961822627082592394),(505,9187505488733838868674),(514,9187505488733100589209),(515,614091106047866530116069318856),(518,12550643854),(519,4888650044064862661540323073261762),(520,118210386403391),(533,15034196124),(534,4169401061505165950993),(537,4169392038360845066257),(552,194620672491619),(553,194621209362531),(554,15436898498),(555,16242204866),(556,245127845437653925773738852358),(563,35667370430758769427669039),(564,123708615737489),(565,130857387507847),(577,14429937811),(578,8255135798),(580,132506654998729),(582,136902151110809),(586,1117024664621465768),(587,616567288431679170618536394952),(588,1117020816129196200),(589,1117024664621220008),(591,1094498417932353582),(593,96217066496016),(598,9187505475537685807239),(599,8855306451275415355536),(601,16108069036),(602,130307430523052),(617,174245343525708220499559552772610842132568),(621,9187577559523492823249),(630,36876591452328370553446455),(632,36876591447815424003498039),(637,127007552815239),(646,864787345521631295),(648,2434178864865468816033824912195636),(652,134706416525492),(653,136355885252788),(666,1085498367650955467),(668,9187347845151943131199),(691,1117024664621359281),(694,2048241),(723,15101239507),(724,14315123789751604543522),(725,15089887040847405711394),(726,3187043),(727,3187015),(728,11745312907),(729,1035908187906162790),(730,1013428677844312214),(731,16644628599),(732,15052993570294320398402),(733,1089951383434608754),(734,1080944184179867760),(735,702641815480746012),(736,136903627579455),(738,133055471313042),(739,1116972981198831736),(742,12416393279),(743,86322065752118),(759,684627416971264024),(776,80273610948714),(792,136904298954965),(793,136902151209113),(795,689126618283065398),(796,11677679679),(797,619041957887140688030858600618),(798,13557612719),(799,1884387),(801,10403078286),(802,1204366),(803,1008886590141939808),(804,8892357587952331268290),(805,136355079839911),(806,132506252296327),(807,562985691509096496),(808,4612167936026263920666),(810,4169256927072885227558),(811,98967590600828),(814,127008090284179),(815,968389378673074311),(819,123156980039743),(820,783706608773414975),(821,1121523865061171369),(822,5571448169104933314610),(823,1013428126947156118),(849,1094478076094660755),(875,563003285842886688),(898,10537255051),(938,864786795631353905),(939,1026942225639678146),(940,130855441342606),(941,131956831797359),(942,38688024583651682209234961),(943,38689795484596856347164689),(944,8412692696941886718105),(945,41377110018846246454928697825842249922),(946,10469777501),(947,38690127764709004070862910),(948,614090803816416130059610947782),(949,1071975473000087687),(950,1026940026280878283),(951,71939498959765728111640718),(952,1026937277300359313),(953,33249260347934903160397866),(954,38689795484596856347287584),(955,1080949679992873053),(956,4169401061505165893649),(957,1523835),(958,12886425663),(959,131956831281259),(960,12886327359),(961,614090803816416130059611087046),(962,16643973207),(963,16644751479),(964,16644882551),(965,33249407921889691860066318),(966,896295497529737232),(967,8965991420966902775942),(968,1071980420601061574),(969,11879637135),(970,4243165518152532975642),(971,136355885252793),(972,136904298856649),(973,1130536013192077488),(974,136904768684149),(975,4464621029226829250616),(976,4612231016111619637304),(977,810743601982406702),(978,102266997989522),(979,1085498367919587553),(980,614091106047893552814687387848),(981,102814136188982),(982,123709018415257),(983,16175079640),(984,14429659278),(985,14429667481),(986,37782510954694209209368605),(987,84672663699510),(988,1433754),(989,963850593868234838),(990,1013428123927216264),(991,9597009966),(992,1089950282781990928),(993,4722929468561154244640),(994,132506252411081),(995,123153960140865),(996,80273610948698),(997,14429569159),(998,14362312799),(999,80273610948732),(1000,864771402066083904),(1001,837749804301860922),(1002,837755852756664378),(1003,869296995013394588),(1004,12953518253),(1005,127008023118026),(1006,7084112727590109184032),(1007,1035951066040360999),(1008,1008886590477484128),(1009,6825826766117115576342),(1010,12550643862),(1011,131404524945454),(1012,132506252296390),(1013,15101091935),(1014,14362075190),(1015,15369683039),(1016,3579091738698311016477),(1017,64080595611984007657504902),(1018,117660630048832),(1019,80273610948662),(1020,8781442908839042203787),(1021,106115489980589),(1022,1117010368217661497),(1023,1117015867252219958),(1024,1121530462063755417),(1025,1117015865775882297),(1026,1261707),(1027,1532043),(1028,869293696008290350),(1029,53332555513885),(1030,130853696299178),(1031,4722929499351238279228),(1032,963869287847886934),(1033,14315123807345938333762),(1034,869293696008290367),(1035,123709622001783),(1036,102814606057614),(1037,10336018579),(1038,12550611091),(1039,963850593868234847),(1040,102814740168794),(1041,96217603424395),(1042,14430003350),(1043,14362271834),(1044,137451571470475),(1045,529875212224760240690902196250),(1046,11745312918),(1047,136352327721024),(1048,136354475204704),(1049,1085473625686343855),(1050,136352327803005),(1051,36876480672772091640733722),(1052,9187528005075795230806),(1053,136354475286653),(1054,15101296841),(1055,15101173935),(1056,132504104698029),(1057,1035945575462789254),(1058,71939498995794525801742534),(1059,103916332540050),(1060,85766269542459),(1061,8929061886975671803965),(1062,10335953035),(1063,9224340414141169721407),(1064,12953493680),(1065,137455262802130),(1066,1071959527463968907),(1067,118211795427475),(1068,614091106047893552814687125672),(1069,16107036775),(1070,16711983288),(1071,1085498366644265136),(1072,16107552879),(1073,702630265709109302),(1074,123152752181295),(1075,123156980162656),(1076,123155772080221),(1077,1080987070167130256),(1078,75262753565505164088434734),(1079,5608490317826732245016),(1080,4611978786491785805853),(1081,41376846315334957961766270066295447694),(1082,8892402621749313249456),(1083,1071983720075550886),(1084,36876480528639309231087642),(1086,8892402601955956195497),(1087,7084382987553988771984),(1088,118761685803158),(1089,126449877377063),(1090,38690238463189494776291420),(1091,5030567478075590503226951418118176),(1092,851282596570955932),(1093,38690238350587407987507232),(1094,15906472108),(1095,131950053392449),(1096,4611978786491987279914),(1097,963856087936098331),(1098,8929021365024385925136),(1099,8596759265629327753272),(1100,8781690634858912923782),(1101,55617118538808251510825103),(1102,977373487780929670),(1103,1116998267818156087),(1104,8929034874177625145458),(1105,6604465837232600956950),(1106,4722929494952654897212),(1107,1071971070658068615),(1108,616559428347356915480281317436),(1109,36574359866791184122036249),(1110,8412584591307564245127),(1111,102266461053066),(1112,2776770848967992793961636349407734983503085600),(1113,1116976274834137143),(1114,9150422825756194070571),(1115,35667111987164711735386134),(1116,316950433453563861357451206681),(1117,1085492868750647490),(1118,33249260347934903093248014),(1119,990898033444233364),(1120,1228935),(1121,33249260347934903160397838),(1122,38690090632502035633012768),(1123,1071968874788929674),(1124,35667554709024130099240998),(1125,5276264235128024588330),(1126,1116999922856960055),(1127,35667554709024130099240982),(1128,1071960626908471438),(1129,8781686103218718883974),(1130,873796744135172234),(1131,7121204400513036157064),(1132,132504641192071),(1133,6973445756352802979872),(1134,1089989320612429970),(1135,316946804609817446647224074265),(1136,35666521691354353029759001),(1137,4243174525351855054870),(1138,8006823787225169404044),(1139,15369691238),(1140,1080943079768596527),(1141,8781690635958424354958),(1142,8412728726839155589314),(1143,9150449786876590481433),(1144,14027382934),(1145,8412728725739308417174),(1146,14161199251),(1147,123709488177302),(1148,1121528813870309581),(1149,36573806500493921026777110),(1150,127008023068814),(1151,7084252354570109820987),(1152,8892357587952868188354),(1153,1080970025589129360),(1154,125358755405959),(1155,8412710709141372993730),(1156,8412710712439840768194),(1157,13960298671),(1158,1126033512673812693),(1159,515043508832489561450664263814),(1160,1085498367919530160),(1161,9187505493132019597506),(1162,37783433413511580656353362),(1163,75264635363109006095352008),(1164,1761415),(1165,1121515066820534441),(1166,15101264077),(1167,1117016417008984216),(1168,126458199326815),(1169,117659421892654),(1170,117657945497624),(1171,38690238463185095252992029),(1172,8781690622759385776263),(1173,131955757547615),(1174,12885958753),(1175,1228939),(1176,1126033512673747122),(1177,1071984270166909094),(1178,136905573990569),(1179,118211594494102),(1180,123709823754385),(1181,38690127778220902934364222),(1182,4612217503663067455550),(1183,38690127728674708889518135),(1184,4464404833902378024992),(1185,563012083009732682),(1186,8412728726838417309849),(1187,8892402627797969510608),(1188,4888650044064862643525923624059053),(1189,16309403835),(1190,62871522110316104501043340),(1191,127008023134358),(1192,130855843618955),(1193,900821639964467334),(1194,38690127778218153685532734),(1195,8892402627796627038377),(1196,130855843971217),(1197,1228945),(1198,9224493566767822201045),(1199,4722929486155488100384),(1200,103916332474506),(1201,55919313100224310939861132),(1202,10335993995),(1203,127008090284167),(1204,130855843971247),(1205,38690238445171796456726590),(1206,1163291),(1207,9224214307853307166858),(1208,37783433278372801751171101),(1209,2048231),(1210,38690238458685343916367901),(1211,118761685926023),(1212,130855844003975),(1213,9187568541327712329912),(1214,6825871834553210798184),(1215,12952477745),(1216,128106058088617),(1217,38689205319407381120229393),(1218,15101296729),(1219,1071976022286106825),(1220,134703127920821),(1221,616567892894588977933727752392),(1222,1121520017039089872),(1223,71938244396500788295458962),(1224,9187550532427432263849),(1225,1071983719337296076),(1226,1071983720075149447),(1227,1121530463808970968),(1228,13624262795),(1229,45943350546417413804965905),(1230,3468402267055859392541),(1232,15101239504),(1233,1126006022265520285),(1234,127008090284242),(1235,9187564047075276284112),(1236,37783433399998032659595326),(1237,6862999537922155364415),(1238,16779190503),(1239,38688024583651132520529945),(1240,58337644507937817933185087),(1241,123709555384477),(1242,4353697344013394558998),(1243,4353868498943659786262),(1244,1116928445541433369),(1245,38690127728669760617431095),(1246,68915929865480813025755282),(1247,102266258841646),(1248,1116975727226069046),(1249,614091106047866530116069327048),(1250,15973531787),(1251,71939498793112749145948328),(1252,8412526040113757700186),(1253,130855844020422),(1254,963853893275631759),(1255,1121523863249158325),(1256,1085498367650955468),(1257,873792346357121158),(1258,9187573055923462873301),(1259,12953550905),(1260,9187573055923462799573),(1261,120956816359563),(1262,106114684657821),(1264,119311374639255),(1265,16175079644),(1266,9224471048769685340372),(1267,123708816728209),(1268,8781519470032237764750),(1269,9224241334399142314138),(1270,38690238463185095320150045),(1271,8781591540269250101386),(1272,118761685926041),(1273,9187564043226448634064),(1274,71939498950748630030598279),(1275,36875705900513246224801821),(1276,4722803379867624931353),(1277,38689795484596856615600145),(1278,8412553066109837049914),(1279,1071971074080858251),(1280,10067517575),(1281,38689980177243966513332286),(1282,38689869474257676955795515),(1283,36574175435380891769315345),(1284,38690238463189494776291388),(1285,38689795484596856615723040),(1286,1089998117913944265),(1287,1163287),(1288,1085494518957662409),(1289,8412728729037172129949),(1290,132504104698001),(1291,133606837903547),(1292,7121294485150973870134),(1293,316950433490470860305430569052),(1294,1949819),(1295,1071983720075436198),(1296,136355885252797),(1297,1040450275608019079),(1298,9224462010780346433682),(1299,8892357587952868163778),(1300,8892402619550289985737),(1301,38690238350587407248916509),(1302,5719040136093387677746),(1303,132504104665233),(1304,8265118743802924302488),(1305,118761685827719),(1306,35667554853156912508887110),(1307,8781695141208057561256),(1308,36876185380734129878220847),(1309,75264524651118265860980930),(1310,75264561580636860640370904),(1311,9187568552323634102473),(1312,9187564041576107311298),(1313,9187568545176003158217),(1314,134706416484541),(1315,1013427025824710702),(1316,38689980177242316977455166),(1317,1035947225669755031),(1318,130855844028555),(1319,22747306794745796968203050523316419566357688311840),(1320,1094501717473673363),(1321,1094493471136465043),(1322,102266997989527),(1323,9224493566766748229813),(1324,1261713),(1325,1071968325033115786),(1326,95668787273871),(1327,98967590600758),(1328,127558852821207),(1329,71939572746743123132629186),(1330,8892402596457995182222),(1331,95665095827510),(1332,6936754980772325261457),(1333,8892402596458196713614),(1334,119311374639250),(1336,51133398040605),(1337,102814740168758),(1338,15101296785),(1339,106114684625049),(1340,106114214731921),(1341,106115490029721),(1342,106115020071065),(1343,106114483200145),(1345,106115221594269),(1346,7674741834561635860620),(1347,869298643206905910),(1348,8597119583838369095820),(1349,128108541042822),(1350,75564800543957036742049947),(1351,4722911482202137550904),(1352,8818120196711120338998),(1353,8781690607368437842089),(1354,869298644482064438),(1355,619041957887140688030858600621),(1356,644076875631173686),(1357,66498447057536491931697290),(1358,4612167953619255418909),(1359,8781587013030525321270),(1360,869296444452053046),(1361,36876296268389996135145519),(1362,36876296263881447094837295),(1363,74962293209726508034547885),(1364,38688024583653881769361433),(1365,1071983720074961031),(1366,3505174138220519301142),(1367,8929192521607073153170),(1368,1089989317391171719),(1369,8265109701964690702432),(1370,117657945956491),(1371,873796744135131270),(1372,118207634554970),(1373,71939572607110090650140806),(1374,1071965574710542474),(1375,8781487944834846253198),(1376,1433750),(1377,71939019155237287473799302),(1378,837749804301860927),(1379,71938244391981243870298246),(1380,1597615),(1382,7933036796634398285958),(1383,11745304711),(1384,15503851655),(1385,8412728729038245871773),(1387,1026944424595849410),(1389,38690238422652148850851869),(1390,38690238422652148850892829),(1391,10067550355),(1392,4612194984015327387708),(1393,6936818043812565958802),(1394,1253511),(1395,864790096045736000),(1396,9224489063168194584754),(1397,864787345521631296),(1398,1085464278964977830),(1399,15906513068),(1400,1085498367650693292),(1401,873797845257437327),(1402,864793943195304000),(1404,1126002723596443818),(1405,1071958427885191337),(1406,1008891537675518010),(1408,6420169582762187407393),(1409,414381199000592410),(1410,596759038582136557562832109744),(1413,837765749099577482),(1414,121509726724252),(1415,6862999537922155372607)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577738,get4 s2577738 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577738 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18fa43dc56111b9 0xfb424f48dd898a 0x108c548499f81c2 0x267c15d86150d2a) (w 0x1e5c1d1850111ba 0xf5c1ea83ab0c72 0xa342c585770b22 0x19d417e8672933f)) (q (w 0x267a4efc6130cee 0x3ec43d884f04ea 0x33c0958127004a 0x120c2e08411039a) (w 0x2474217441182a2 0x201c33445c1888a 0x5440e684110906 0x1a5417e86908823))) (q (q (w 0x277c15d86150d26 0x213e0cf828285fb 0x22e24cfc22302be 0x22e61f185850aee) (w 0x19c2537cb010875 0x198a338c68f0576 0x67a540c6810576 0xe545814a91956a)) (q (w 0x1a5434884231597 0x22e43394ad58c2a 0xaec2f886750cee 0x2a44142856115aa) (w 0x267c07780fb0c72 0x1e040af822304aa 0x10442e68ab51502 0x184c2118b02933f)))) (q (q (q (w 0x2a4633b80ef01f6 0x2b5609488d50505 0xe543d181a71522 0x158416786730302) (w 0x23541434ad98cc2 0xffc2e048d58252 0x2f40708a47093e 0xb3c0c082670f46)) (q (w 0x1e042e6858b0aee 0x6040d387a295ef 0x2bdc1108285059e 0x2b6446a809b01f6) (w 0x104455a8a810f02 0x18e433085cd133e 0x162c1f0842c8f47 0x13fc2898208885b))) (q (q (w 0x19fc1a5863f06be 0xe4c2c882bb0d12 0x10b433384cb1606 0x9fc1108a710b22) (w 0x26c07786390ce2 0x4bc53980290242 0x10b615d80fb0c2a 0x1a543488423106d)) (q (w 0x185421682850ac2 0x18e456a80ef01f6 0x2f40d381f70ba2 0xb3c0c0826714be) (w 0x1e8c15d867f0be6 0x1e042c5857f133e 0x10442e68ab51502 0xa0c04e8ae2885b))))) (q (q (q (q (w 0x29cc21688c08f47 0xe5c025810a933f 0x18d433e812f1606 0x16a00bc0170d0e) (w 0x18c042808b0682 0x2a3c28780170ba2 0x61c211869307c6 0x2a5434a84ad02f2)) (q (w 0x267c14682c7053e 0x29cc07d86150d06 0x1e042bb80ef0206 0x17cc2088a810482) (w 0x27aa00bc6890b9a 0xa3417e804b8ac2 0xa8455a867f156e 0xa7c29c81290042))) (q (q (w 0x1e0400b8127085a 0x5e31c84110b9a 0x162c2bb83e114dd 0x104454085cd0be2) (w 0x42e00b82bb01f6 0x2bdc0af819f15f1 0x127c176883d041a 0x291c3c0810301f6)) (q (w 0x5e600b82bb0aee 0x2a040bc8acb0ce5 0x18e415d80ef0822 0x42e0858667002e) (w 0x158433983951521 0x104454082bb0216 0x19da085c0170c72 0x18e4309810b0846)))) (q (q (q (w 0x42e00b82bb01f6 0xa8455b804b13bd 0x10b4010828d10da 0x1e040938129156a) (w 0x5c15d86610822 0xaec332810b0b9a 0x20a446a4017802e 0x1e0414e89b08097)) (q (w 0x2adc4f587808217 0x1a320bcc6690026 0x8362bb861515b6 0x19d417eca450a89) (w 0x19cc07088b9148e 0x19c410682bb0be2 0x42c40a81ff030a 0xb3414682a1053a))) (q (q (w 0x30c0bc856105a2 0x5c3c0858b0aee 0x19a42418a810c72 0x5e60c58805024e) (w 0x2a4424f83950ce5 0x18e43c0858b01c2 0x10bc41e420d82f2 0x3841068a4705da)) (q (w 0x3ec3c0858b0aee 0x132c22a40e182f2 0xe5434885910a0e 0x9d40048b030726) (w 0x38415d86150846 0x9ec46080cf1502 0x40c080866901de 0x205407d810b03fe)))))) (q (q (q (q (q (w 0x1e0414e801705a2 0x5c16681790c72 0x9dc0e740178f02 0xa7416640e1859e) (w 0x5e62678abc8217 0x8362c8828103ad 0x2af42c781c715f1 0x384456829d059a)) (q (w 0x17dc3018029004e 0xc0948acf0256 0x386159801700e6 0x5c0708acf0be5) (w 0x71e539812881c3 0x5c0e3806d0c6d 0x60c07241c784d6 0x3840e385f284ef))) (q (q (w 0xa060818128838f 0x20242118ae10c21 0x16f40dc828d053a 0x4a441082cd03e6) (w 0x5c14087d105a2 0x206414085bf072f 0x1e400b442d8b9a 0x4a2216c42d08ab)) (q (w 0xa042f7449f8202 0x3840e382b3085a 0x38622a849f08aa 0x1620e3c36f1115) (w 0x10b608b811b068a 0x384287c4550819 0x115622a812881c3 0x14e657382b314bd)))) (q (q (q (w 0x4ac01481031579 0x133c00b8a730c27 0x6e43f34635802e 0x5c31a82b30c26) (w 0x143431a82b30fa2 0x143622a8103002e 0x5c039861308a9 0xe5a309c017099e)) (q (w 0x5c09080d1039a 0x143415e80e101a6 0x40c28786130b7e 0x2b0400b40e188aa) (w 0x2c32070c49f01c2 0x27409341cd85da 0x11563b28868872f 0x38224fc1cd1079))) (q (q (w 0xb4200bc01700f2 0x28c28140e184b6 0x752286c6a30ac2 0x115c23b450f82e2) (w 0xe2c17c46138ac2 0x9c0ea4635870a 0x1040d046378042 0x5f40ac8afb03aa)) (q (w 0x192424446398302 0x1382244c2ef05ce 0x27da330c487098a 0x131424c46658abe) (w 0x1512333c4e309ce 0xe3417c466984b6 0x11141dc85c08ce3 0x1e0626384e48d47))))) (q (q (q (q (w 0xaae155815f0559 0xc4442183371395 0x16743a942ad8b1e 0x1aea3f3c83b0e46) (w 0x3a23e3c92d0f8e 0xf8c2f948098b9a 0x15a434a48158d26 0x297c0f282cf051a)) (q (w 0x150c12d82550a12 0x15fc2bb831f0a92 0x15fe22484450832 0x150c26c84cd122d) (w 0x206603c88d089b3 0x297c0f282cf09b2 0xee449a854704aa 0x1124222857f05f2))) (q (q (w 0x136633f8689123a 0x8c40c281ad14bd 0x151c2a482cd05a2 0x1a141f0868102a2) (w 0xac433d83d909b2 0xadc13582b90cb2 0x234c06689d289b3 0x133c47989a50252)) (q (w 0xbe41d6890500f2 0xb440f58a87039a 0x54448e8445059a 0x20541f286810d0a) (w 0x19642f984d90d26 0xf6433d86890cfe 0xadc15c82b104d6 0xf7c1f1860082a3)))) (q (q (q (w 0x18341f0872087c7 0xf942fe43e387c6 0xc7c06544d98de2 0x32e224891d088a) (w 0xf8e1f184d90dfd 0x221226cc4210cc9 0x28c1e9457f8832 0x1c6c1f086068ccb)) (q (w 0x182c1f0871e902b 0x20ee02081d09053 0x2702434c41f1109 0x8bc11888090a8e) (w 0xb341ec868514be 0x173416881e503d6 0xae413586590efa 0xd2404c151056e))) (q (q (w 0x7ac0f8886d8642 0x112422282d1022a 0x22162e68acf0efa 0x9ac1ec88090cb2) (w 0x5460a882b70572 0x752404c0711599 0x25143e2483b9076 0x334563488b85da)) (q (w 0xc6617683189173 0x235617683310eb1 0x1842482c49315e1 0x1c9c256800d0022) (w 0x1ada496c25b04aa 0x16424cfc6810566 0x24243b149b1899a 0x7fc0fc8a5e8ec7))))))) (q (q (q (q (q (q (w 0x7dc0fe8a5e9383 0x111c1f3820893bf 0x27de476844893d7 0x29163248635040d) (w 0x1fda3c5c4c10f15 0x1962523c0c3018e 0x29be13582b90692 0x102617682f30811)) (q (w 0x7a22bc2e308ad 0x84411c401f877a 0x27861e489e08423 0x12d23f5c7eb0471) (w 0x13144d344b588c2 0x242616f8908934f 0x1f0a084c2e10211 0x444de47c38b32))) (q (q (w 0x85e2b08216937b 0x2292407c593101d 0x10d447148a58b2a 0x29c62668a9291c7) (w 0x184a547c0c71401 0x132c43b46138b1e 0x26ae58789aa90ef 0x28fa4b8c55112e1)) (q (w 0x149c51a4a3f85e2 0x51e0a38458946b 0x1e4222cc55d1545 0x214c113479185e6) (w 0x249e2a98926844f 0x144250dc5551435 0x133c469445b88b6 0x202600188088a23)))) (q (q (q (w 0x226246fc2b311bd 0x117c06548998996 0x1ed609c87b48197 0x24ea482c1591209) (w 0x5844a4493b8b26 0x15962ca85649293 0x15a24bac59312e9 0x10d420b4a918b32)) (q (w 0x2a4e218843c882f 0x27d24d7c2b3135d 0xac444849f58012 0x2a8e26485909123) (w 0x26a2560c5a315b9 0x167421f4acb8972 0x2aee2678aba959b 0x134a56ac2b50ee9))) (q (q (w 0x164c2c644d38b0e 0x22a62ca88a88b0f 0x22c2158c2b1149d 0x10c421d48b1898a) (w 0x26f60b289bc949f 0x143221ac4351469 0x130422c450d8436 0x286e2cd8a1a88b3)) (q (w 0x1fc24c9c4cb1325 0x132c47547f18862 0x28d60b08aa691d7 0x24ea46fc5a311bd) (w 0x165c515493b8a9a 0x2a9e03c8abc9457 0x292255ec54f1595 0x168c56a4a498a4a))))) (q (q (q (q (w 0x134e2b984d29597 0x22c2158c5a50561 0x149c50148b18b4a 0x2b5602383309407) (w 0x14024fec6a513f9 0x197a56cc9310a36 0xa64548465f8042 0x286256ec6b115b7)) (q (w 0x173416882cd03d6 0x4f409b85f30c2a 0x5442c58577087e 0x19c2e880730efa) (w 0xadc13582b90cb2 0x9c4b081ce9433 0x173420880d1156a 0x4a404d82d1059e))) (q (q (w 0x10463be81cf8256 0x185434a81371455 0x162c2e682cd150e 0x19640f581f10ba2) (w 0x9ac3be82b70572 0x7cc2e8868f1336 0x1df40a8858b03e2 0xadc13582b90cb2)) (q (w 0xae432c877d039e 0x1a1450c82b704d6 0x3dc21641cf856e 0x2c600582a70162) (w 0x34455a802714dd 0xae432c84cf077a 0x10b60958645056e 0x1a040678ac31589)))) (q (q (q (w 0x4ac0948645085a 0xae432c87bf099e 0x2712216c26b056e 0x291c1e184cf05f6) (w 0x8bc34080e50176 0xb341f88401006a 0x10b42e68885159e 0x7c40f281eb1356)) (q (w 0x1df40a8858b0b0a 0x73c15b82b90cb2 0x1efc208415184d6 0x9ac15c865902a2) (w 0x9a41654151856e 0x75c02488ae839f 0x133c1b081d50823 0x9ac15c865906ce))) (q (q (w 0x2a2a216c151056e 0x4a22e6c02b08e2 0xd8c015812b153e 0xae432c842d099e) (w 0x1efc0a88367056e 0x22320a8c2b70572 0x244c22442b785da 0x117c23084e08573)) (q (w 0xade15b8498885b 0x18623bec8d51085 0x1144c748858266 0x11dc50f849a915f) (w 0x235648484468937 0x4aa4b0c06d0e09 0x121c2a2498f80ce 0x236603a88d89337)))))) (q (q (q (q (q (w 0x105a50cc419101d 0x445634417872a 0x7ac0b288ad001a 0x442e348ad83ca) (w 0x287e3988007001a 0x26da4c4c9890a89 0x142c38049b785f6 0x26c4274a6f8dfa)) (q (w 0x108c407484f8016 0x2b1621488ec9587 0x1cc4396850b0e69 0x1f3c28588a095c3) (w 0x1c00680110b8e 0x440a74af795c2 0x2bee22e8007001a 0x1d2257fc0110291))) (q (q (w 0x125a580c74d0a16 0xb741ae44978772 0x108c4524a6394c6 0x2c1e20f88a49607) (w 0xa0a584c2991149 0x1522586c2a101fa 0x2bc2587c31f063a 0x14642a442b7856e)) (q (w 0x123e12d848f0a8a 0xb4422281830229 0x19a412a8afa9623 0x5c2fa46698a8a) (w 0xd343034b1382a2 0x172424181df0bea 0x1bc03486090bde 0x25e41b087a900ba)))) (q (q (q (w 0x242c2f887db0c06 0x17dc25489ec869b 0x131c10886090c0e 0xd0c21485ed069a) (w 0x24941f688ed1212 0x110420c85fb0c06 0xd362be85930a62 0x1d5c1d689a51249)) (q (w 0x8e42fd86030412 0x23b432e85ee93db 0x1f6c1b1833700de 0x8e42fd86030612) (w 0x24944f68ad10996 0x27ee14c89fa93db 0x112258ac28d101d 0x249411c8b1787de))) (q (q (w 0x18341a684489633 0xd363078b190472 0x162c2ba813513f5 0x2c66452860693f7) (w 0x14dc285894b0c15 0xa5c16685f50482 0x160c2ba8b19051a 0x183424089fb0bee)) (q (w 0x183c4c585ed069e 0x109c1d685c9124a 0xdfc3ab86090772 0xd341bb837d0412) (w 0x17ec30189ed0c0a 0x21ba1a6c2390832 0x17ba4f6c3bd019e 0x1c301800d0022))))) (q (q (q (q (w 0x1c30849fb8c06 0x2c663938011001a 0x2c6e00880070295 0x119a58ec15104e1) (w 0x119e260844f0a5a 0x2c7e26184c10e6d 0x1e2a4dfc9bf00f9 0x54451c4b2182a2)) (q (w 0x21e62ac88789473 0x28da591c1ff01c1 0x25da592c487098a 0x1aa2483c009120e) (w 0x1cea2aac5590aaa 0x65434649778a5a 0x10843e44b278cf2 0x191a594c5bf0c8e))) (q (q (w 0x2cae0068011000e 0x2cb62df81370029 0x2cbe0068011000e 0x2cc609b81330b91) (w 0x47c08d803d00b1 0x23260a888c89667 0x2caa59ac00d0029 0x8e421c4b2b8e2e)) (q (w 0x2cde21b83e50b3a 0x3400880070b65 0x444504b398e4a 0x1a4c0b6873c9143) (w 0x2cf626284769677 0x9ba026c1510099 0x77415f4b3f82a2 0x1e5e1da87969683)))) (q (q (q (w 0x16325a1c021024d 0x14bc37e4b4582a2 0x32c2a44b478a52 0xd2065c4030a8e) (w 0x150a041c3210106 0x6da5a4c46308be 0x1b0a020c0410076 0xb3a0dbc8e90eaa)) (q (w 0xbac113475583e2 0x1642474c2e305c2 0x19c5324b4b8422 0x2d360fb82ce94cb) (w 0xc141af834b06c5 0x1eea182c20900ea 0x2d3e567834b81f2 0x12e07d804b024d))) (q (q (w 0x18ea5a8c5570ddd 0x107c377463b836a 0x26560b8899496a7 0x29625aac0670819) (w 0x3f43dd4b5781f6 0x206e07b881a81fb 0x154c37e8a6f09d9 0x19427d44ed8e02)) (q (w 0x2d66033812880cb 0x1325adc5510ddd 0x3e44264b5d8972 0x14ce29982c096bf) (w 0x14ce29985790ad1 0x1eea5b0c2a10095 0x100c2a34b638202 0x2d9e0a882c096cb)))))))) (q (q (q (q (q (q (q (w 0x2bc25b4c2910b32 0x20425b5c6610356 0x2d125b6c1ef03d2 0x2dc62cc8b6f8aa6) (w 0x18d25b9c37f0891 0x11245bac445084e 0x2de64f3894516ef 0x9bc5bdc0ef0f71)) (q (w 0x1bea137c55302a2 0xac55348b19162 0x2df60eb85110006 0x206c30e4b7f831a) (w 0x1eec09d81350bfa 0x19c039806d0bb2 0x28262848a089703 0xe7a5c1c0450f75))) (q (q (w 0x1be25c2c5071262 0x132405386fb1412 0x154c504c5910d9a 0x1a7435b82910b32) (w 0x6340ec81d2970f 0x1a7403c88910f86 0x1a0434e86fd0426 0x2cfa448c6b7099e)) (q (w 0x84c5c0812901de 0xa442a9869d0d02 0x1bf435b88910d3a 0x2e261258b689123) (w 0x22425c5c0bb119d 0x2dfc1384891970e 0x9c60a8807912da 0x26c0e986371705)))) (q (q (q (w 0xa442a9827092db 0x22c2138c58f0d6e 0x8e4378841f114a 0x1ff412485fd0196) (w 0x5443668b690482 0x1bbc35b82910d02 0x1872138c2710df2 0x4ec09a85fd169e)) (q (w 0x2e0409581290136 0x1eec07c82aa9163 0x17f406c8acf0466 0x1ff412488a90a2a) (w 0x2044254864f0482 0x7d40f381ed0df6 0x25b40ec88b10bb2 0x2e0409581290136))) (q (q (w 0x154c34086f904e2 0x163c34e86b70522 0xa4413740d99122 0x1a0437e82130d6e) (w 0x2e04516812883cf 0x1a7406c81e68467 0x79e4ea864881b3 0x2042137c2a91021)) (q (w 0xb3c16882a904b2 0x5f4408427194fa 0x2144070826e9123 0x234444448a9859e) (w 0x9c6167827105a2 0x1be2137c2a704dd 0x2c0c37c48b18972 0x29f430e82970dde))))) (q (q (q (q (w 0x20440f986fb0d3a 0x25b606c81eb03ca 0x8e437f83e31599 0xc8c51843e38de2) (w 0x9542a385450a06 0x1bc41b783e30a2a 0x1914132810487c7 0x2822516c1290a07)) (q (w 0x154c0f986fb0b2a 0xbe2504c0d90d3a 0x109c07c80d1060a 0x2bcc59981290256) (w 0x95411580b1123e 0xa3414b82cd0c3a 0x1b3437a83e31412 0x20440f885d90d3a))) (q (q (w 0x7cc37d81eb03ca 0x151a1f1c96d01b2 0xd22504c51504aa 0x3e40688acd804e) (w 0x2c457981290256 0x2d3c493861c969f 0x163c37786f90952 0x1a74366896d07c6)) (q (w 0x7ac0f2881103e2 0x3640f986fb0b2a 0x4ac1208b8a87c7 0x5444b8861d1506) (w 0x16540e3496d8426 0x1e44b686ee838f 0x3640f581e51022 0x1a041f186fd168e)))) (q (q (q (w 0x2ec4da43e38d3a 0x2dfe4498b3e92db 0x9c25c0c2551505 0x20e2138c4b700f2) (w 0x1be42708267097e 0x20440d481ab1066 0x22425c1c6fb096e 0x214403c81d511a2)) (q (w 0x18f2448c2cf05a2 0x2bc40d084710092 0x7540b78b8302be 0x12fc37b807903a6) (w 0x22c413886fb0df2 0x9c61f180d9096e 0x1bec37b8595127d 0x164410884c9099a))) (q (q (w 0x1a742a9868102a2 0x9c6138893f81b2 0x163c31c88191021 0x2e0e16782d110a2) (w 0x9c606c83e304e2 0x3640f988b10df5 0x24fc06c84b71122 0x187414b8b0287c7)) (q (w 0x7ac0f2881114fa 0x1be437781f30df6 0x4bc5a7861c9123 0x1a7436688910bfa) (w 0x17641f1858f04e2 0x7ac0f2881103e2 0x3641f18b8301b2 0x10144ec82f881b3)))))) (q (q (q (q (q (w 0xf8e1b8894484e3 0x2ada448caa90bf9 0x2b3c093812900da 0x154c3668b3f01de) (w 0x1adc14880d90416 0x1a040a888910d3a 0x1a7435b82910b32 0x82c2a981510466)) (q (w 0x1a7435b829101b2 0x79411188108467 0x224616782cd03d6 0x89410e809d06a9) (w 0x36611980d91122 0x876193832109c9 0x1be2119c0231515 0x110a193c6f7097e))) (q (q (w 0x18c451344438412 0x22461db811e8c63 0x21e206cc0d90e01 0xfec31a487982a2) (w 0x2cfa458c445088e 0x954166493f8426 0x1f0a554c8111517 0x2d4c1584b4f83ba)) (q (w 0x12f426186fb0dee 0x8dc1364b53896e 0xed44a44b838376 0x266c2628af10a92) (w 0x1bdc36686fb1072 0x2e1e26086f89293 0x5445c14b8b8cc6 0x27542628b049707)))) (q (q (q (w 0x1b3437a86fb1072 0x3dc1a54b058dee 0x17f42ec8a59151e 0x4e409f81410c3a) (w 0x2e365b887008697 0x1adc3c38b8b0472 0x2d4a5c7c69d01b2 0x2dc21a5c6630696)) (q (w 0x2e0a5a9c6f70a5a 0x9825b8c2910aa6 0xcfc0af838d04e2 0x19844828af109ca) (w 0x1bec41c85d9098a 0x7640ee81db1292 0x2d1c37c819516e2 0xd2c5a98465171a))) (q (q (w 0x1bd411c86f1171e 0x198c340869d0d9a 0x9c635b870101b2 0x2442e181930001) (w 0x21e4228826d02d6 0x13b410988c9119e 0x54432086cb0dfa 0xbe2048c7010aa6)) (q (w 0x138c42f834b8686 0x289c22484c7071b 0x76c2ec838f1342 0x195437d864f03b2) (w 0x1c0436686f502da 0x1162228c6f9032a 0x289a255c4ab08a6 0xe3c27189a10696))))) (q (q (q (q (w 0x1bec2ec84c50912 0x193c0ec81dd03b6 0x1bd43fe84510dee 0x9c433186810d9a) (w 0x1a7406c87010d6e 0x92406585fc8697 0x139a228c64f0482 0x100c1a183451512)) (q (w 0xe3c22484471226 0x7740ed86fb0bb2 0x114436686f503b2 0x1b3435b82710696) (w 0x1c0406c86630d02 0x54413641db8d3a 0x2c721a5c21304e3 0x5a405444518aa6))) (q (q (w 0x19560c7819302d6 0x8e42a98b870b19 0x198c0a886f10b2e 0x1e1c380869d01b2) (w 0x7e41378aa890bf 0x1bec137c8a903fe 0x1bbc449841f114a 0x10644c148798df2)) (q (w 0x1bec08e85d906de 0x20440fc81af03ee 0x95412e825b0bfa 0xa5c16782cd0c3a) (w 0x1a740778879051a 0x1bc42cb823903b6 0x1be208ec85f0e02 0x198c43cc451032a)))) (q (q (q (w 0x4f40e386ee9193 0x7e40fb86fb0bb2 0x97412d85fd1022 0xa3416782cd04aa) (w 0x36434e811d1192 0x1bc411c81db0e02 0x170c255411d90be 0x5ac0b480010152)) (q (w 0x65451c81c102da 0x190437986cb0df2 0x2e1c274855302a2 0x17437780f301ea) (w 0x8f2000c0ef0252 0x17405d81bf12fe 0x1f8a079c129024e 0x76409582d10176))) (q (q (w 0x3d60e081bb00ba 0x20aa255c8790e01 0x154c34081510002 0x1c0406c86630d3a) (w 0x2a401c84a48003 0x2ec2d6823b08a6 0x5ac0b4812b0b52 0x1e2c0dd805d02da)) (q (w 0x76437c819502a2 0xa5414989d7059e 0x1b2c3c38001051a 0x154c34086410de6) (w 0x2e1c274869d0e02 0xe606c866303b6 0x2a60ca815101e9 0x3d65c3816d0df2))))))) (q (q (q (q (q (q (w 0x7e459e84f30cd1 0x1bec5828839135a 0x2a40b38b6f0b2a 0x3d437b86f9170e) (w 0x10a410482b88153 0x35444980f5884e 0x1b3437a80a90956 0x2e1c02640a98e02)) (q (w 0xa5607a80d4809b 0x187413786fb009a 0x1b3437a80a9052e 0x74042404d8e02) (w 0x77c06881b30bb2 0x2c1409586451112 0x22a4167848d05a2 0x6ec0e081d900ba))) (q (q (w 0x1be40ca8b8702a2 0x1a0401c804d0a5a 0x198c34e811d03b6 0x10a448940a981b2) (w 0x9ca15cc4470892 0x4a405480ef046e 0xb3c0ec878b00ba 0x1be40ca8001051a)) (q (w 0x1a040a88039009a 0x1c042a980d90cc6 0x608e81db0d3a 0xe659f80ef01e5) (w 0x1360b684c302a2 0x132054c96d0255 0x1a0437e8213168e 0xdf450c844681e7)))) (q (q (q (w 0x1c0437e84bd0df6 0x2d1c2a981510072 0xe638086fd0426 0x63c1228093028d) (w 0x24427684ef0326 0x54451c8b3f04da 0x1bf41098b470aa6 0x5a40b58a6f0e02)) (q (w 0x1a042a980f30072 0x1eea01cc6ff0e02 0x4ac01f80f700ea 0x275c30e866d024e) (w 0x54401c828d052e 0x1bf41098b470e02 0x154c02640398d02 0x1bf41098b470e02))) (q (q (w 0x1a7433180010d02 0x2dfa026c0d903b6 0x1740df81d91152 0x24610981510152) (w 0x35407a89710c39 0x1b3437a86ef168a 0xe45c5821302a2 0x47400086fd168e)) (q (w 0x1a74380855303b6 0x24e06c86630d02 0x20e4262845708ed 0x59c04985950df6) (w 0x154c02686f70122 0x1a045a386fd0e02 0x198c00080391716 0x3640ed811d0d3a))))) (q (q (q (q (w 0x1b3414a89a8809b 0x187413786fb0dea 0xe45c5804d052e 0x76c08e8001168e) (w 0x1a740a887010aa6 0x606c86630d02 0xe3201cc38f088d 0xdf4272404d8766)) (q (w 0x13942588a3a8123 0xe1c338409389c6 0x7ec40840a98126 0x54450240d58402) (w 0x3ce0a88a4881b3 0x2dd208ec55d1689 0x51e4f382b91226 0x111c1c289130889))) (q (q (w 0x109c32482b8831f 0x76e06e80868327 0x8de315850b0c5d 0x9163bf885b0e6d) (w 0x9b62a785510e15 0x1852137c7dd0d91 0x153438742738496 0x114e0cc8af0871b)) (q (w 0x280a252c6d70d05 0xb641e244ab8982 0x1dc28744b185aa 0x12961ec84a489db) (w 0x13be20f85510ad1 0x2a421c6c5510719 0x6b4330450f8a12 0x155c3894569836a)))) (q (q (q (w 0x12e438645a98ea2 0xe361c685a88b5b 0x1a2a2d4c5950e39 0x17ca295c52f0a56) (w 0x17da2e1c8b31372 0x2c6a320c8b311de 0x230a334c165001a 0x92c3ba466d8986)) (q (w 0x1bce2ad871a8ce3 0x17423bfc72d1141 0x2a4a3c5c5e90496 0xa643a647dd883e) (w 0x5ec27047e38c52 0x216e24385489057 0x217e17182dd08e9 0x1f8a07ec0ff01f9))) (q (q (w 0x2cd207fc2c10eea 0x1a523bac0070022 0x22d43a248798dae 0x2416e81729127) (w 0x167c33848a185c6 0x22a62af87028ce3 0x22d609c81410b95 0x151a461c4a90ac9)) (q (w 0x1d02464c2570a2a 0x1d1a467c74d0a9e 0x9b613687130ab6 0x23be1d983bb01cd) (w 0x2042242c4850d05 0x8c42a349498546 0x9ce139862c92db 0x14ac37b852d0d01)))))) (q (q (q (q (q (w 0x1c00885be8a57 0x3e4091497f801a 0x1c00885bc8247 0x3e43084983801a) (w 0x13840da8af09353 0x1d1c20f870a9373 0x140405287a493af 0x14542a240a589fe)) (q (w 0x28160da84e09407 0x1a2a50cc1a70cd1 0x1a4251dc5290a4a 0x1d0a4bbca3b12ee) (w 0x2a262aa86ad0aba 0x2e12549cb510df9 0x2bea582c9bd0022 0x148c50f4b1b83f2))) (q (q (w 0x2cd612982591542 0x1d325a9c9bd1709 0x1a325b7c5a10b2e 0x1d4a5bfc6790aba) (w 0x81a5c1c6950a46 0x1aba103c15b02be 0x176a5c5c6790a46 0x2d325c6c5eb0aa2)) (q (w 0x4fc3614b8f853e 0x157c3564b918c12 0x157c2fa4b938aae 0x14b43024b958bfe) (w 0x2bec5a94b978be6 0x444e44b538022 0x260e39589829393 0x1dd24e4c7071391)))) (q (q (q (w 0x4f42e547758bbe 0x25fa598cb310bda 0x260a5ccc9fb0266 0x3825cdc1f70406) (w 0x4cc3114b9d83fa 0xb225cccb9913f6 0x1cea5cfc2a903ee 0x1d3a5d0c51d0a3e)) (q (w 0x158c2c84ba38a4a 0x1ac40ca8746974b 0x1e0c5068768974f 0x1da6232830911ce) (w 0x1e0e5d08ba30e79 0x1596254841f0ac9 0x2bfa5d0c30907a9 0x2bfe0068165000e))) (q (q (w 0x23f43b7c2df0edd 0x2bc25d1c3090996 0x5640ff8ba98916 0x1dbe3b783649757) (w 0x1bea311c62312fd 0x1be24bfc60907c2 0x3e44024815902a 0x2ebe02f8998975b)) (q (w 0x28160fc8a05059d 0x2140448321006d 0x2ec615488408643 0x2b525d9c0f9024d) (w 0x6c0414ad5866e 0x6de0dc81b68107 0x2cd24f6c0c913d9 0x7f45cd4b3584ba))))) (q (q (q (q (w 0x25c60a889709737 0x295a244c2f10911 0x13245324a578ac2 0x136621884d894cb) (w 0x213a553c4cf154d 0x57c058484f813a 0x222e173888a8163 0x2c42247c15b091d)) (q (w 0x10c40e34b1184b2 0x10c615a875c838f 0x290a3aec42d10b1 0x148c455485985e2) (w 0x28e62ae8a389157 0x1952521c58116e1 0xaec3364145828a 0x19b615d86708cab))) (q (q (w 0x2312338c2b5057d 0x58404948c58566 0x2a60b080a88127 0x14ca182c2ef0609) (w 0x133c4b445338ae2 0x222e178888a92d3 0x2162277c59709dd 0x15ec2694859863a)) (q (w 0x15ee2cf88c489a7 0x2a2026c42d0099 0xc18240a983f6 0x14ce2c28532860b) (w 0x2aba158c4c50561 0x19a232fc65f004a 0x12a438d48c58356 0x174c2af85da8953)))) (q (q (q (w 0x2dc65af8646955f 0x2ed622489a10815 0x4a25dbc2971639 0x3c43174bb9820a) (w 0x109c44884449777 0xa7c14e8a1e9123 0x11141fd8a26977b 0x11244c38bb487f7)) (q (w 0x23944a64987923e 0xf7c35048e58892 0x12fc39d469d8d3a 0xadc3ae494d8e86) (w 0x87610e8034856f 0x3b25dfc7a11305 0x1fea436c44910da 0x120459c47fb8552))) (q (q (w 0x1e0c4c18af70a6e 0x25c610589708f07 0x16d23b4c4cb0ed1 0xe14412863511da) (w 0x16d634e86ae870b 0x2b2a34ec8a90d41 0x4f42ea424f849e 0xa0603682809153)) (q (w 0x2bae57581410945 0x2f0634b813f0be9 0x2b1a5e1c6d70d3d 0x4040934bc59592) (w 0x40407d85be978f 0x22a42fb4bc98206 0x1f4c2af87c89153 0x2f3626783649797))))))))) (q (q (q (q (q (q (q (q (w 0x163421f84d70589 0x3a444e80e489af 0x1e5e3cb8504913b 0x2f3e08081030b8d) (w 0x18424ffc04913fd 0xd925e8c5b3097e 0xce43d44bd3898e 0x272c1ae82ed05ea)) (q (w 0x2f5e36b86b097ab 0x17225ecc8bb06b9 0x17525edc141027e 0x2f7645a8619026e) (w 0x2c2a5efc2911639 0x14558407780ee 0x197e002865e9563 0x2b762be8add0c2d))) (q (q (w 0x2c2e26780791789 0x2b7656e88491521 0x214e47689e110a5 0xf2c5e2c20906b9) (w 0xd8a5f0c23907ce 0x27841134be38086 0x2f125f2c3ef07ce 0x2f1611c8399079a)) (q (w 0x3645687f90019 0x23ca3fcc5131315 0x2f9e1b882090732 0x23ca5f4c4490471) (w 0x9e647b801304f2 0xd72479c57d15b9 0xf3a47bc2dd05be 0x5da56ec2e105ba)))) (q (q (q (w 0x117c29a4beb9612 0x117c4e14407880e 0xc043d4834313a2 0x137a4e1c4c717aa) (w 0x23ca5eac45f08c2 0x53c43b48f38a12 0x2fb6184865d07a2 0x264c19c879309c5)) (q (w 0x131c3ed88771746 0xbe25f7c4570ed2 0xfbc1f687310dd2 0x5843c1873097e3) (w 0x1c9a3c1c16302ba 0x1cac39a8ae11186 0xcdc4c94ae18afa 0x270e4e18bf38fb6))) (q (q (w 0x12042c185750a6d 0x125e24b89168903 0x28022c1c1350b91 0x1745904a01819e) (w 0x4c409d85ca97eb 0x284479850497ef 0x18fc093806f020a 0x1f6c5f08361078e)) (q (w 0x106448488451426 0x158411c84491342 0x2efa479c58f11ee 0x5740b088e717aa) (w 0xf642c788f302c6 0x2b62479c2390892 0xd7c03a814d02ae 0x89c1ce83c7125e))))) (q (q (q (q (w 0x8e43ed863f17ca 0x214c4b2422791d2 0x89c19b8ad50662 0xfc42e188f311d2) (w 0x89e11c84491342 0x242c098824f0ced 0x11241f88909069a 0x270c509874d0c5e)) (q (w 0x8e411386ed0e6a 0x1e5c06b82cc844f 0x1bc08280a10a0a 0xd841e3863f024e) (w 0x242442287db17c2 0x84447b8be91426 0x2d2c2b082391342 0x9343d0873481af))) (q (q (w 0x1a244738bd51306 0x35c0b1815d02c2 0x2fa41ec83f1069a 0x8e411381770422) (w 0x1d2c5f5862c844f 0x1d144e18a1301ae 0x8e411387310ea6 0x2f5206bc4190fd6)) (q (w 0x35c2234227898e 0x2b0438740d78472 0x8dc2858b010e86 0x1f8c2408624846f) (w 0x15f411b8a910532 0x11a40348a84846f 0x106411b424f8472 0x19dc0988aca878f)))) (q (q (q (w 0x170c1e3862f0e9a 0x18421e3c90b069a 0x16ec3e785bd1436 0x1bc2c885630906) (w 0x5dc108836112f2 0x270c4848a13078e 0x111c1f88bef0832 0x1fac11c84491342)) (q (w 0x1bc2e343c781ae 0x5dc108836112f2 0x2a7435783a70906 0x1d2c485862d0cea) (w 0x111c4e189091426 0x1c443a987450892 0xf1e3f58239078e 0xd3412682270f05))) (q (q (w 0x264c224844707e2 0xf1c17a87310d12 0x35e06b82390aea 0x8da113c0cd14a5) (w 0x18a43a6870d0846 0xf1e2c185ec846f 0x11a62f2813b0c11 0x1f042f58adb0b95)) (q (w 0x33413c44818afa 0x1bc3dd42798472 0x160e1b089790afb 0x24ac49087fd0f41) (w 0x160c26384cb0422 0x2ed4223881d1212 0x1fbc5f483d90472 0x35c00f86ff0002)))))) (q (q (q (q (q (w 0x126a06bc0d70f9a 0x53c568814902a6 0xfb4224449b95a2 0x261c2c1c23901ae) (w 0x19d606b82390f5a 0x49c4978101103d 0x248c47d80bb060a 0x437f89251242)) (q (w 0x133c3d685830fda 0x8e400f86750996 0x35e06b82f105ce 0x52178c4810bd1) (w 0x5f416843058276 0x143e28785428903 0x21722c1c30b1465 0x19d60b1815d04c2))) (q (q (w 0x1a3430a86510cf1 0x2cf40bd89048cef 0x28da3c1cb25090e 0x5dc24784af0a82) (w 0x115c4f9892b074e 0x1be4377894b0622 0x93c48587cd0002 0xffc4848913068a)) (q (w 0x1b3407a861d0806 0xfbc00f84470fde 0x93e06b82390892 0x84449583a702ed) (w 0x93c00f86ef098e 0x1be407a87cd0c3a 0xfbc00f87ef0d9a 0x35c11c8449088e)))) (q (q (q (w 0x3d61f8844481af 0x8e2127c4450471 0x4245e240f581ea 0x26945f688e7125e) (w 0x1fac1bb84650996 0x35c11c84410b06 0x10cc556868e8213 0xee405d85050416)) (q (w 0xdf41048be7075a 0x18fc06b82390fd6 0x281c39547a18212 0xdf409d87a10e62) (w 0x34c2e180d70472 0x2fdc18185ca8f43 0x17442ef85eb1426 0x35c11c837706fe))) (q (q (w 0x1412181c7a10fd6 0x1fca2e5c3ad0772 0xbc2e5842f175a 0xc0c0bb82111296) (w 0xdc411381090c7e 0x11042c187eb06ee 0x1d2a084c0d70472 0x35c11c837d046e)) (q (w 0x8dc3af82f0846f 0x162c2ba85c317ee 0x34c06b823906fe 0x55c0a98266846f) (w 0x158c13d8103059a 0x8dc0bb8b4b0252 0x284c1d683cf06a2 0x1da4570820904f2))))) (q (q (q (q (w 0xdc4069810908ae 0x10643f5837706fa 0x35c11c84410b06 0x324478866e8213) (w 0x35c11c8109069a 0xdc4476824e8213 0x4243f5823901ae 0x9344c2879e846f)) (q (w 0x1cc434488e70e56 0x35c11c837d046e 0x180c47642378212 0xdc411b80f5088a) (w 0x4243f5823901ae 0x18744a289b281eb 0x8e42198ac1124a 0x7c36686ef0fde))) (q (q (w 0x1fb41b8824b0e02 0x17641be892b0df2 0x8e43f7820906fe 0x42606b801f0d9a) (w 0x111430e83b7117d 0x1bf450d84190846 0x5dc108894b0f9a 0x1be449582090212)) (q (w 0x1fbc37786cd0002 0xdf400f80f50dfe 0x262a07ac0d70472 0x2d241d683b9134a) (w 0x824222810987de 0xdf41bb87eb1692 0x3d411c83ef01ae 0x9e60ce8510846f)))) (q (q (q (w 0x4aa14ac2950471 0xd44178c64501a2 0xc0e10880d702e6 0xc0c00180751251) (w 0xdc44a5891708ae 0xcb412783b906ee 0x20440f286330412 0xb3c166825504b6)) (q (w 0x108c10888a5051a 0x18741d381770002 0x3d43f786cd052a 0x35c11c837d1256) (w 0x7c11b86ef0df2 0x7e00f82370e02 0xb4416782691111 0x1cac37182f881af))) (q (q (w 0x5de0ef8bf481eb 0x23f2108c1031099 0x1d4096423780de 0xf1a127c0cf0473) (w 0x148c346429597ee 0xd3600f858c8607 0x18521d3c6410cf5 0xf1e34a868d0ca2)) (q (w 0x10ce2cd85930e99 0xf522bacbbb0e25 0x143a012c0250042 0x16543a5450f8a96) (w 0x14b435f458b8b26 0x5042f1458d8cf6 0x19be00f899c8c83 0x16365cb813f0b19))))))) (q (q (q (q (q (q (w 0x1d7e360813f0c0d 0x1d1221dc01f0875 0x33c55b43038606 0x1e7e3e28a128ed3) (w 0x1e8600f815112d5 0x265a320c6410e35 0x4ec2ee47c18a2a 0x21d23e6cbdb0c02)) (q (w 0x28542e8433d867a 0x14b434147e3950e 0xe2e1c584488fd7 0x18423f6c01f1689) (w 0x2d7c30847ef80be 0x1cdc296868c8fe7 0x21165a48916903f 0x214e2ca85990d85))) (q (q (w 0x21d639c852d0d1d 0x23a612d891b01c1 0x1d4a478c52d0ba1 0x7c21e48f38866) (w 0x12a6254871c887b 0x2e045ce8a7f1671 0x1fac38448fb8bc2 0x1fae29686948e13)) (q (w 0x104a48bc6490891 0x1d7c38d4413803e 0x246e02f80868ebf 0x1aea147c28f16cd) (w 0x1a12454c7cd1152 0x167c36449218a5a 0x172241ac8350ea6 0x4c409a85ef0422)))) (q (q (q (w 0x40c4268bf68b93 0x17262e485ed0b7e 0x33c09580630529 0x282a2e4c4830b92) (w 0x26042734923856a 0x9b41a646678cce 0x162e2c588f2924b 0x23ce26281591751)) (q (w 0x8060fd820113f9 0x1eca3c7c78f12dd 0xfc4224492981f6 0x245e1f789169257) (w 0x19c2490c9210e31 0x12a439146718b86 0x214c44786c88953 0x1ce40b6868e90a7))) (q (q (w 0x2dbc2d48722911f 0x26061dc88448b53 0x261631481390e39 0x262e303855b0bfd) (w 0x1d3a481c90306b5 0x1a4a4c9c5230a52 0x26764c986910a3a 0x10fa1dfc01f077d)) (q (w 0x7c3bc443f803e 0x105600f84148ef3 0xf0a21cc01f0871 0x7c1e243c3803e) (w 0xf0600f83c0878b 0x26ea49dc01f1275 0x7c2c349b3803e 0xac600f82b08b0f))))) (q (q (q (q (w 0x3624ddc01f1455 0x7c03e40d9803e 0x6600f801880fb 0x2af23dac01f0f69) (w 0x7c52449c3803e 0x47600f811c93fb 0x25aa4dfc01f137d 0x7c5ae496b803e)) (q (w 0x3ce00f80f2940f 0x12c2255c01f0955 0x7c4aa44b1803e 0x1d9e00f876692ab) (w 0x135a41bc01f106d 0x165c3a8401f803e 0xc4419c810689af 0xc42083c37d09c6))) (q (q (w 0x244a505c343134e 0x1cb43d783ef0ec6 0x111c1be84c70dca 0xffc51f476386fa) (w 0x2e043bf47638ec6 0x8e01181749437 0xf02335c4930cd5 0x278447a4a2b8ae2)) (q (w 0x166435e48f594da 0x166435a46bd8e6a 0x108c3374a338dda 0x28fe17d83c28cdf) (w 0xab418880030379 0x12444a341bd8b1e 0x269c2638a62855b 0xffc48489130686)))) (q (q (q (w 0x1af451989e30892 0x2840824a49962e 0x295409581270082 0x172c2b082230556) (w 0x136c26e863f121a 0x27542a189350a8e 0x11043248a130a26 0x278c3b18a490712)) (q (w 0x139a020c6bd1466 0xaae0ac8181096a 0xbbc1738b49122d 0x7345d88b5285cf) (w 0x150c28a866b1692 0x278c02082e70922 0x163c15642e78ec6 0x2d244f1838905ce))) (q (q (w 0xbc52a8354855b 0x151c1d6863f0a0a 0x10435185c1132e 0x2ec43b1856113c6) (w 0x284c2e042e78082 0x2bec4de81650b96 0xab43358b4905ce 0x1d8c4f180411412)) (q (w 0x2c120b2c4c70b22 0x118c28a853f0fb2 0x164446e8b2313ca 0xfbc1fc87630082) (w 0x2424531404182ca 0x1042c78bd513e6 0x59422083ff07de 0x9544e3404193c6)))))) (q (q (q (q (q (w 0x8cc0e9416584b6 0x165432b423395da 0x96c12a82ad9306 0xe26010865e85cf) (w 0x132c558802114b5 0xc4bb8b470612 0x115c4b4817289b7 0x264c39683e90eda)) (q (w 0x25dc5a383090996 0x11c2d8453f89b6 0x115c265830902e6 0x136c372853f17da) (w 0x8dc26dcb4712ee 0x2fb211bcb4712ee 0x1de42f3453f804a 0x2f6430583750e92))) (q (q (w 0xfa41fb83f30e3e 0x1b9439683d907de 0x1f6c18484cb1326 0x19ae5a3897709b6) (w 0x23f433582370a7d 0x25dc5a386e509b6 0x12bc040848c846f 0xfdc06487b101d6)) (q (w 0x107c387408184ba 0x136e116826081d7 0x4ac06780cd0b75 0x424104453f8e0a) (w 0x4ec218466b86ee 0x197e32f85ba8ec7 0x10f23b6c04d0891 0x1324535477981d6)))) (q (q (q (w 0x24361b3843e91bb 0x1d4218dc4c50635 0x6c418d40eb81d6 0x8dc3484917934e) (w 0x49c07b85ba846f 0x48e0918a8f126b 0x25de031805f0b75 0x179a4c1c4bd0699)) (q (w 0x4e431581410246 0xd32091c13f0c16 0x2d7c2dd4993846e 0x179c09180c3018e) (w 0x4e40a0860b0c56 0xf7c21c4123827e 0x30c2dd459d8b3a 0xd9c59b49bd818e))) (q (q (w 0x16843b3873b00ca 0x2d3450d4a49846e 0x1d24524874f173a 0x544544860b142a) (w 0x286e09480fb0d5a 0xa9c08988d70efd 0x3ac50d88d78552 0x25dc2dd8129003a)) (q (w 0x4f42f381230d8a 0x3ae5d689bd0c16 0x179c075809b14b1 0x2eb44de860b027a) (w 0x80c4b18a2e81d7 0xd9c2ce874e92c7 0x260a50dc089091a 0x286c0f886730b42))))) (q (q (q (q (w 0x1ab40a889630e92 0x40c01e8b930842 0x17c37e81290e1e 0x182c2f380c9137a) (w 0x3ac3158133026e 0x3ae09186c5046e 0x1dfa091c1fd0efd 0x49a210c25904a6)) (q (w 0x1d42dd45a181d6 0x286e095803f01ee 0x18ac09b80690bcd 0x3ac2d0812b1436) (w 0x3dc4bb812a81d7 0x48c16845a1824e 0xd32091ca7f1506 0x1d2433984bd0b36))) (q (q (w 0x235c3a78a150eaa 0x2a2400e84ad02a2 0x191420685bb0d5a 0x168409180690252) (w 0x8dc3968b5f14fe 0x48e3f686ac803b 0x48a256c2370542 0x81c0588af3081a)) (q (w 0x8dc25682cf06b6 0x1d3c2688433071a 0x7439686e50572 0x1f2091c0eb0e3e) (w 0x48c2c484bd12d2 0x1cb42238a13062e 0x48e075871f0dca 0x2ccc31b82a71159)))) (q (q (q (w 0x191409583b701a2 0x1e41b882090a7e 0x12dc25e807d0ff6 0x74075871f0b12) (w 0x1cb437281230eae 0x3e4090865e840f 0xf9c1a080b701ee 0x3ac38f853f11da)) (q (w 0x1cb437281230eae 0x1a4454489b2895b 0x102c2cd83b7117e 0x1cb437287570e9e) (w 0x1bf41038123063a 0xcb438f4207895a 0x1cb4372812301d6 0x54445f86ac8a7f))) (q (q (w 0x14fc2058207076e 0x48c3ab831d095a 0x1d22091c6e50e5a 0x3ac38f812313c6) (w 0x7fc15582d0840f 0x23644e285ba8557 0xaac3bf80b1098e 0x110450983170646)) (q (w 0x48c3a48bb1040e 0x3ac38f86e50e5a 0xe344c9401d803a 0x54400b86ac8247) (w 0x12b65698444840f 0x1c7c372872d003a 0x81c1a6401d81d6 0x16543a8453f846e)))))))) (q (q (q (q (q (q (q (w 0x132c55a849a8b43 0x81c3b3873b1746 0x134411b86e50e5a 0x4ac4d0838d10e6) (w 0xdfc5b98a750c8a 0x1b9439685a100d2 0x4bc2f380eb0e3e 0x126e305801d0c56)) (q (w 0xaae16881890555 0xaac3bf81b311c9 0xe3c01c8a1510a2 0x179c24d87490406) (w 0x182c00e862b025e 0x39200ec0eb0e3e 0xd8401a806f137a 0xb3411784c715ca))) (q (q (w 0x7e40ff84210efe 0x24241a186670406 0x11242238403128a 0x1c7c44586e50e5a) (w 0x237200ec01d01d6 0xdf400e442180da 0x39a00ec0eb0e3e 0x1d0a088c4450222)) (q (w 0x8dc24dc7511386 0x742d0c749040e 0x284c1bb87ac803b 0x1b9439681350c56) (w 0x7436280eb0e3e 0x76c5b9465f8bce 0x4a409589bd007a 0x3ac38f806906fe)))) (q (q (q (w 0x92c348465f8cbe 0x1eb600588ae8e77 0xf8e22383e30889 0x3ac38f86e50e5a) (w 0x2d54339465f8cbe 0x21ce0a882b50d5a 0x23427380551119 0x1e7c50983250646)) (q (w 0x1e7e4f3838f0072 0x12dc3a885990699 0x4c43158873046e 0x197c305813b0bce) (w 0x264a457c01d0d8a 0x179c098862b10e6 0x166432f860b0276 0x25622ccc01d0d8a))) (q (q (w 0x284c31a838b062e 0x1c7c372872d084e 0x18ac09d85e701d6 0x1b1432f860b0262) (w 0x16621c5c8af003a 0xe2c01c8749097a 0x4ec2f380eb0e3e 0x74362865f0c16)) (q (w 0x2b342dd438b8ea2 0x263c5aa8b590136 0x22bc1c5807d00ce 0x179c098862b10e6) (w 0x1b1432f860b0276 0x13c48d438b803a 0x1104192838d0716 0x4c43158b771426))))) (q (q (q (q (w 0x197c305813b0bce 0x3ac38f801d0d8a 0x462192c72d0dca 0xe2a027c04f01f2) (w 0x18d41db804f071a 0x18ac5bb8325088e 0x182c09d81310bce 0x1c7c00e86c50cbe)) (q (w 0x76372872d01d6 0x248a027c09b0b75 0xbec1e240eb8532 0x54400b8696864b) (w 0x16661be89168717 0x1f422f3cad506bd 0xd3232fc0cf019a 0x6cc04645578aae))) (q (q (w 0x108c41b4873835a 0x289c19b8a0a906f 0xfe41ff83ef098e 0x20d451989130706) (w 0x1af63e388530d7a 0x1124429837d0f8d 0x1e0235ec6bd0f8e 0x15243e3c4930302)) (q (w 0x121c262885e906b 0xe9e2e183a690a7 0x1b322e1c635088d 0x4c00a485f95ba) (w 0x1af41a648af801e 0x5442ac834c917f 0x13240f48a968ab3 0x23763c3834c91af)))) (q (q (q (w 0x4bc35b8a7b0bf9 0x1b34025491b826a 0xe3c15580388097 0x9642fe81330de2) (w 0xb4415088110c3a 0x80c5c78a1510a2 0x1e7c30e49238002 0x1b3409f81310de2)) (q (w 0x1e7e49186b70dea 0x2a3c5af881d0f75 0x2a3c10887ba92b3 0x8462fe8001103a) (w 0x163c514479f8f3e 0xae44f3804b176a 0x1b341c78b790892 0x1e7c06a82a30dea))) (q (q (w 0x25642fe404b8002 0x12c06ac6f1027e 0x12e49186b70002 0x1874108c1310421) (w 0x12e49186b70096 0x12f4151c96b0ddd 0x1bec38086ff0b36 0x7c433180170096)) (q (w 0xb3412a878710a2 0x212377c001053a 0x40402d87bb00c6 0x1bc448f8a590206) (w 0x61c30e85fd0266 0xb3c16882a104b2 0x1bbc40881fd01c2 0x1ada02dc001171e)))))) (q (q (q (q (q (w 0x19c20c3c05b0422 0x213a108c663051a 0x1eec04a821114d2 0x198c031891303ba) (w 0x21343f289e716ee 0x1b345aa8b79081a 0x1af402586fb0dea 0x187402d86b70002)) (q (w 0x187400080fb030e 0x61c30e80d5030e 0x12e02d80010d6e 0x407d8b430819) (w 0x2b942fe812f0c3a 0x49a02dc04b0bb2 0x187407d80958f46 0x9542fe8a19025e))) (q (q (w 0x12c2ec86f504ba 0xb3c16681810002 0x1eec0818ae281ab 0x2864000805b103a) (w 0xb340c086f506b6 0x34206ac0d5059e 0x187407e81270162 0xb3406a82531236)) (q (w 0x402d804b0bb2 0x207440387ba81ab 0xa8430e812f0bfa 0x12c2ec800101aa) (w 0x284c1fd40d580b6 0x15f420640fd9116 0x4d42fe861d103a 0x35400086b70276)))) (q (q (q (w 0x12e02585d900b6 0x22c086802101cd 0x252202dc031011a 0xeec05c408b854a) (w 0x1be4297868c8173 0x43611489ce81ab 0x6ea0c3c46d0a85 0x16142b882c5046a)) (q (w 0x143453642118b02 0xa9612a8a02846b 0x2d1c2b089730a55 0x2042286c0010d02) (w 0x15222bec29d053e 0x75226dc54309b6 0x153c1a645d980ce 0x1bbe286834c8ce3))) (q (q (w 0x267c35e804b110d 0x267c1a646f18d6e 0x8c0e8479f8a1a 0x5f451b402383a6) (w 0x1e8e2c7861308ae 0x2377ca810ddd 0x16542a7834d002e 0x143437c84b90e02)) (q (w 0x1e041a884788f77 0x122c0b7878183aa 0x213e264881116da 0x2d8a445c3270699) (w 0x2bc40e182830206 0x13240af810d0446 0x6641a881d29237 0x11d45b6884f0636))))) (q (q (q (q (w 0x213e37f84870992 0x11d401585451236 0x1bfc24384c908ee 0x213e116884e9237) (w 0x2bc429a879306c1 0x14641da815f1176 0x448d884f10b6 0x132423b86f50d9a)) (q (w 0x1eec37d86ff090e 0x213e44386b68a33 0x1324270863b15e1 0x7cc2bd86b68c77) (w 0x1a04025888783b2 0x14da48dc7bb0df6 0x164c298850d0ffa 0x15f44be88328a6f))) (q (q (w 0x1c042c9850d0a6e 0x14de3dd86fb0002 0x139423ac35108e9 0x74c538853708fe) (w 0x221c3dd86fb0992 0x1eec37d86810096 0x1adc3fe88708a6f 0x2a9a3fec5310096)) (q (w 0x14c403c81d50c96 0x6743dd86fb0992 0x1eec37d84c915e2 0x14dc48d80010332) (w 0x2bc20cec51914de 0x164c2648199112e 0x2bc228cc1f30e02 0x1324011823302b2)))) (q (q (q (w 0x29dc2fe453783e6 0x66428c82b7049a 0x143434081f30a6e 0x1eec37d84c90002) (w 0xc9c3cf424d8a62 0x93428cc7010b26 0x222a126c19d1526 0x192e28686bd133e)) (q (w 0xb2a3cfc19d1526 0x66448281650afa 0x14dc0f984c90dea 0x93437f879f0a6f) (w 0x6743dd86fb0002 0x1bec29b8000849b 0x142c37f864b0f76 0x2a4c0ce824d0e02))) (q (q (w 0x25020cec4570dfa 0x674377424d8496 0x2d440ce8663170e 0x1e4c1b1419d8dfa) (w 0x192e260834c8a6f 0x2f4591857d1551 0x1bbe35e85930dfe 0x1bec000819d0e02)) (q (w 0x2a34143419d8f76 0x1e4e2a7864a850f 0xc9e37c83270ce1 0x12762b5849d0829) (w 0x19c654087930cc5 0x18723cfc7930df1 0x1bfc2be808b0ffa 0x437b88390916))))))) (q (q (q (q (q (w 0x22e38087bb0df6 0x1c04377850d0f3d 0x43dd86fb0afb 0x1bbc28683268c3b) (w 0x43dd86fb0e02 0x400b808b08ca 0xade4d882b68117 0x132446b818902ca)) (q (w 0x267c54081f31066 0x1eec37d86f50d9a 0x22c000819d0ac2 0xada30ec61d064f) (w 0x187403e84c911ae 0x1bec0ce85610d9a 0xc9c04580010f76 0x22c4198518856f))) (q (q (w 0x1eec37d848b0dfe 0xd3228cc2b70312 0x1bec38086ef0986 0x143419380010f76) (w 0x122c37b85190cc6 0x2d6c15b87bb0df6 0x15f400042b78e02 0x85e31f82168a33)) (q (w 0x187403e88d71022 0x1b3415b8493090e 0x6742b087bb0df6 0x22e193808b0002) (w 0xa8a10bc21716d9 0x20e410b86630986 0x1bbc0ce850d090e 0x22c19380010e02)))) (q (q (q (w 0x1dca151c7bb0df6 0x7cc42742b78986 0x764151861d00fa 0x1bbc02583270116) (w 0x43dd86fb0e02 0xa8e2bd86fe8117 0x1f0428a823514ad 0x2db40f981d90de2)) (q (w 0x40ce87bb0df6 0x1c04377804b11b6 0x1adc4cf800103b2 0x8d63dd86fb03e6) (w 0x1adc11a82170545 0x1bec340804b03e6 0x764000819d0f76 0x1eec37d86ef0ce2))) (q (q (w 0x1be428687010002 0x1a0415d8518842f 0x18ea11ac7bb0df6 0x158404584c908a6) (w 0x1eec37d86cd033a 0x411a8663042e 0x54400b86788117 0x85e19b835c833b)) (q (w 0x8d61ed83dd0b71 0xb3c16681811431 0xc9e15e88be8547 0x1f2a1edc3410231) (w 0x179c09443dd80e6 0x11245258453888e 0x114a286c4cb0256 0x1124095850d0796))))) (q (q (q (w 0xc5e18b890888a7 0x1122286c36106c6 0xd841b18447062e 0x1466060868e862f) (w 0x1e8a2bec7d90d79 0x100446a45b98ac2 0xa6a200cb7306fe 0x21c1af84cb0062)) (q (w 0x25141a2806906c2 0xdfc5b988b107e2 0x6d425a44018802 0x18ee02e86548c3b) (w 0x1b7218ec31d0721 0xe4616b82db0942 0x1d3a250c3df0875 0x16542c987490082))) (q (w 0x19c64a284448cc7 0x1a0616682230545 0x2c72026c7570099 0x9d416646ef8aea) (w 0x1d6c1a646f18252 0x183c2a6860a8def 0xa9b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14362820694),(3,1026919682631073927),(6,589328374592813001318297878667),(8,1026919682631073939),(10,657604719695413264),(11,1531967),(12,98531808189609219535290440),(14,16241279009),(15,21270122678718304475071195484671901728),(17,8781686103768810471592),(18,118761685377159),(22,136127569817955574348880391086603411529738),(23,106115355795602),(28,132506252443793),(32,1121528813466951794),(37,14362001441),(38,72846562308902719162171568),(39,8928922272640055427186),(45,534852967607865303783185719431),(50,127007552839815),(59,837765749099544711),(62,11677450286),(64,75264487676546081145290905),(65,114910240563337),(69,1753174),(71,1121521666642116802),(72,1085498367651094704),(73,616566986126356214876518875309),(74,846779546363838618),(82,9224471048769685110969),(83,9003105614084372316335),(84,75264524673627466696597649),(87,11208343687),(88,869294244422115472),(91,8117522241875204046988),(92,995394484165582994),(94,132504104689837),(95,1261591),(101,1121520015294005401),(106,14362271850),(107,9150454357554413928600),(108,576523981604839483),(112,136902151110825),(117,38690238422629056153649181),(121,576523981403512891),(122,1080980472493310064),(126,8892357587951122882713),(127,594258371686606753423436406816),(131,596759038508336064420992532656),(132,75264487721597473333616840),(133,106115422945461),(134,136904768463029),(136,68010047157495888950247560),(138,8154433764214355206280),(142,576525630872313915),(145,1089941486219149374),(162,247607957310063223079140941863),(163,9187505493130475708561),(164,873790146729820294),(165,873792345753075846),(166,873796743799586950),(167,124804368777350),(168,516155),(169,873791246241448070),(170,873793445264703622),(171,873797843311214726),(178,616566079062971041391935086764),(185,8781690634857772073094),(186,126455112851590),(187,5276277770666656522257),(188,108863396364426),(195,9187577554025263595719),(197,1261703),(199,9187505493132220842129),(200,2170465435547780508135207559380998),(201,75264524628598619060584605),(206,516150),(207,95669055742090),(208,102266125508746),(209,102266259726474),(210,14429692051),(219,1080969473349263407),(222,75868581678505066459889858),(227,4612194978517701885969),(230,14832705692),(231,9150454358653925695640),(237,65591900248762061748813964),(243,616567590700032066023480500418),(256,8892168412026620747834),(259,16241279039),(260,1026944424327389378),(262,8781492448434473623694),(264,35967941457989171128123424),(267,1071978221309370566),(268,9003105606938620502163),(270,72846562074686396581355654),(271,133053390684339),(272,133052988022930),(275,133605160050835),(281,72846562331425662349729962),(282,123314123386405015691821122),(283,16241320050),(284,10335993991),(290,16108011631),(294,4464404833902378016800),(295,14429667463),(296,1013422628717961364),(303,1121523315305160857),(306,117657945882763),(308,136351858401432),(310,123),(311,864744460675186720),(312,549472143847866410),(313,1116978473857392668),(315,6789199049178161004692),(316,8486344543253510054022),(320,12550791307),(323,9224218816401005461676),(327,4722659249284775673885),(330,702645114417717281),(333,1035947225669755014),(337,1026926830530494635),(338,1121529913448865973),(341,8892326053407815499945),(342,1080962878159519873),(344,5050916748228279694518374927654944),(347,3800308532600855978026),(348,9187505493131415535773),(370,846763051541749900),(371,9187559518733214253185),(376,117657945882758),(382,9187568547374757814456),(383,7379494858986439647366),(385,16643973226),(386,44131105699797613446176793),(387,9187550532427432255689),(392,71939572733229025312964802),(395,1071982070740942990),(396,16174882958),(397,1121528813870252208),(398,8855446081008154804368),(400,53198934853679317580349574),(402,896281202871910422),(403,549504033107746878),(405,6826088037025628405894),(406,9187505493132019638466),(407,14563532854),(408,13691871370),(414,1085498366912733360),(420,8781487944834846146698),(421,4501523500931586908202),(422,576527830432464958),(423,1076484020496949458),(426,12013715603),(429,1116998823077904536),(444,9187564047074940698790),(450,8412728725739240865937),(452,133055336538247),(453,12885426239),(454,1982587),(456,67077592154179),(459,12013748371),(463,117661972979858),(464,1089988771796639890),(465,133055135768722),(466,133055269986450),(467,136352327991353),(479,531473140380483654),(480,531473140380483606),(481,531473140380385302),(482,531472590289027094),(483,702593981087080474),(488,7969961822627082592394),(493,8117508757464802345108),(494,14429839495),(497,1026944424864137369),(505,9187505488733838868674),(509,8892357587952868016281),(512,1026944423118971025),(514,9187505488733100589209),(515,74962293218733705947341000),(516,1008925627905581208),(518,12550643854),(519,4888650044064862661540323073261762),(520,71938576482931211188355214),(521,549489738181656602),(522,549489738181591066),(523,4501523517975896342554),(528,1085463729074946187),(533,15034196124),(534,132507124932784),(536,4722659247634904252433),(537,16107184249),(538,517963990832963654),(540,576514084792107088),(541,576514084792107040),(542,576514084792041504),(543,576514084523606048),(545,8412728728488490205378),(552,562982942729912346),(553,131406740717710),(554,15033663581),(555,1982691),(556,486447590205251631),(557,297140974714950986839901093940),(563,4243233079294842822703),(564,8855121781696299016225),(565,130857387507847),(570,8781695141208057847951),(576,106114684625063),(577,14429937811),(578,1007670),(580,132506655137993),(582,136902151110809),(583,1121529363625943209),(586,1117024664621465768),(587,616567288431679170618871972040),(588,1117020816129196200),(589,1089935988661035070),(590,2596457951153568316700270065582106),(591,15101141148),(592,4722911471757045719072),(593,96217066496016),(594,977349845126135840),(596,131956428611680),(597,4722884455656503885871),(598,1026944424595701917),(599,8855306451275415355536),(600,64877025058838),(601,16108069036),(602,15906611372),(617,309521584070648515997811310680),(619,133049564938337),(620,436899197137412125),(621,9187523502581048737944),(630,1071983716719779975),(631,563013731606028348),(632,36876591447815424003498039),(637,127007552815239),(641,7896044218850689089678),(646,8781677121311386239118),(647,621521163913794005111881080892),(648,1035924132972314758),(652,1080925489058750487),(653,136355885252788),(661,15436791927),(665,37783396511001936975593504),(666,1085498367650955467),(667,1071971073812471975),(668,864790096045735999),(671,1089941486756053102),(678,133051108515864),(682,12483256435),(683,4722897970854976249918),(684,576525631207882811),(690,37783433390990833203552347),(691,1117024664621359281),(692,1121528813870096557),(694,2048241),(698,85770228949019),(701,544971292731113504),(702,12349448321),(703,66797874463208162963890283),(705,14497276039),(707,4612235524110300332094),(709,16644964481),(710,8486367048605719339041),(716,1121528813870391469),(718,544988887400505424),(720,16242311282),(723,15101239507),(724,16107962497),(725,15089887040847405711394),(726,131948845293658),(727,3187015),(728,11745312907),(729,1035908187906162790),(730,9150593984536695742522),(731,16644628599),(732,75868655510506361046114478),(733,1089951383434608754),(734,1080944184179867760),(735,702641815480746012),(736,123709555376284),(737,8412728728488221622417),(738,133055471313042),(739,1116972981198831736),(740,7932942210597533524001),(741,1094498969097773234),(742,15637995687),(743,86322065752118),(748,1071953480082833553),(755,995409880146993294),(759,684627416971264024),(776,80273610948714),(777,9261310487122358526118),(782,15906611389),(785,810742502202245148),(792,9187564041576979857602),(793,136902151209113),(794,8412728724089973784721),(795,1071953480082710663),(796,1071958978312134825),(797,644071375254192175),(798,13557612719),(799,1884387),(800,1008885488482263073),(801,10403078286),(802,1204366),(803,1008886590141939808),(804,8892357587952331268290),(805,4722915986902551609391),(806,132506252296327),(807,562985691509096496),(808,4612167936026263920666),(810,463901001410535438),(811,98967590600828),(814,127008090284179),(815,968379483135492160),(816,1121528814205984944),(817,1089994813539852402),(818,972895727415115923),(819,74962293209714411527741616),(820,1026919682631098536),(821,616566683526024983688425119938),(822,4464621008333423632416),(823,562999986166915101),(824,8412728728487684751513),(826,136904567160984),(827,6862891425684923998234),(832,1026926830530486443),(846,123157785567328),(849,134705275666588),(862,1572993),(875,563003285842886688),(887,5755942664425410355242),(888,869297544769200270),(889,123153557487707),(891,72544035462848368971006014),(898,10537255051),(900,15436013658),(925,1089937637928083513),(938,106115489980561),(939,1026942225639678146),(940,130855441342606),(941,131956831797359),(942,74962293218737005958398120),(943,1008911879848673313),(944,8412692696941886718105),(945,4722659247634904195089),(946,10469777501),(947,4722915986902954598462),(948,968380584526274698),(949,1071975473000087687),(950,72846562295391919676080304),(951,8781677119112027357326),(952,1026937277300359313),(954,810742502202146832),(955,1080949679992873053),(956,73144735016180566809247776),(957,1523835),(958,71939572733224073483600006),(959,1089970077414260850),(960,596759038582150068909053960358),(961,9187564047074940698798),(962,16643973207),(963,16644751479),(964,16644882551),(965,1116971876787626000),(966,896295497529737232),(967,619043469044410695569397334150),(968,130856984879302),(969,4722929497701433720879),(970,4243165518152532975642),(971,74962366951659658565591218),(972,136904298856649),(973,1130536013192077488),(974,136904768684149),(976,4722929497701635285051),(978,102266997989522),(979,1085498367919587553),(980,614091106047893552814687387848),(981,102814136188982),(982,8781523974182225010827),(983,16175079640),(984,14429659278),(985,14429667481),(986,563003285641371677),(987,84672663699510),(988,1433754),(990,1013428123927216264),(991,9597009966),(992,9187573055923462799541),(993,562985691509030944),(994,132506252411081),(995,1121528812326559913),(996,80273610948698),(998,1008889889078911009),(999,80273610948732),(1000,864771402066083904),(1001,837749804301860922),(1002,837755852756664378),(1003,869296995013394588),(1005,127008023118026),(1006,4722929486155488034848),(1007,1035951066040360999),(1008,1008886590477484128),(1009,8892199930625599651856),(1010,12550643862),(1011,16644833409),(1012,132506252296390),(1013,8322474087),(1014,576527830432464955),(1015,657605269786771562),(1016,436899197540114461),(1017,707145415577878634),(1018,117660630048832),(1019,80273610948662),(1020,5050921702712394336472547949453512),(1021,106114617548957),(1023,1117015867252219958),(1024,1121530462063755417),(1025,1117015865775882297),(1026,1261707),(1027,1532043),(1028,118211460063371),(1029,53332555513885),(1030,130853696299178),(1031,563016481593065532),(1033,14315123807345938333762),(1034,1008923974476578905),(1035,123709622001783),(1036,130854568714413),(1037,10537345171),(1038,12550611091),(1039,15436013674),(1040,102814740168794),(1041,96217603424395),(1042,14430003350),(1043,14362271834),(1044,8929233021562488823895),(1045,8892402629997260775591),(1046,11745312918),(1047,136352327721024),(1048,136354475204704),(1049,1085473625686343855),(1050,9187564043775399035049),(1051,37783433386475137605541914),(1053,1071953480082833547),(1054,15101296841),(1055,15101173935),(1056,132504104698029),(1057,1035945575462789254),(1058,9187577558973267247304),(1059,103916332540050),(1060,85766269542459),(1061,8929061886975671803965),(1062,10335953035),(1064,12953493680),(1065,136905372786883),(1066,1071959527463968907),(1067,118211795427475),(1068,136905439715529),(1069,1121528813870317752),(1070,16711983288),(1071,14497112150),(1072,16107552879),(1073,702630265709109302),(1074,123152752181295),(1075,123156980162656),(1076,316950433490448341207379353691),(1077,1080987070167130256),(1078,557138306461838821665126088838),(1079,5608490317826732245016),(1080,4611978786491785805853),(1081,936852637952909448),(1082,131956831346800),(1083,127008761372838),(1084,436899197540024352),(1085,9261233907786281304210),(1086,8892402601955956195497),(1087,7084382987553988771984),(1088,118761685803158),(1089,126449877377063),(1090,7084252339176946802713),(1092,851282596570955932),(1094,15906472108),(1095,1080990361922691111),(1096,1013427026764472460),(1097,1116994973847191595),(1098,8929021365024385925136),(1100,1040455773166354566),(1101,55617118538808251510825103),(1102,55616786497414924738887814),(1103,1116998267818156087),(1104,130857387450542),(1105,6604465837232600956950),(1106,563012083009683516),(1107,1071971070658068615),(1108,1008911879848984609),(1109,4464503913093844484121),(1110,71939498851661743459262606),(1111,107212048482320),(1112,8412728728487013326993),(1113,1116976274834137143),(1114,702640713217089569),(1115,35667111987164711735386134),(1116,589324445620770210726877937798),(1117,1085492868750647490),(1118,33249260347934903093248014),(1120,1228935),(1121,4612235521361185693788),(1122,1067478468093370536),(1123,1071968874788929674),(1124,1121529912375025817),(1125,5276264235128024588330),(1126,1116999922856960055),(1127,16107135088),(1128,1071960626908471438),(1129,8781686103218718883974),(1130,8412728726838685819080),(1132,16174882951),(1134,9150548901257127247934),(1135,4169256924873861890073),(1136,35666521691354353029759001),(1137,517963990832963606),(1138,68009751991583457846370444),(1139,15369691238),(1140,136903694753961),(1141,1040456872677785742),(1142,8412728726839155589314),(1143,995412625906122888),(1144,79172823998480),(1145,132506654736553),(1146,14564376787),(1147,15973613763),(1148,1121528813870309581),(1149,9187514482735060926480),(1150,127008023068814),(1151,7084252354570109820987),(1152,8892357587952868188354),(1153,74962256122560483270262928),(1154,1121528814339752105),(1155,68916926151810173283926151),(1156,1026942225639629000),(1157,13960298671),(1158,941322697374892064),(1159,515043508832489561450664263814),(1160,1085498367919530160),(1161,9187505493132019597506),(1162,37783433413511580656353362),(1163,1121528813870252205),(1164,1761415),(1166,15101264077),(1168,126458870554720),(1170,70376663924798),(1171,4722929492202801815581),(1172,118210050629785),(1173,123709488234649),(1174,1121502422503882858),(1175,1228939),(1176,1126033512673747122),(1177,1071984270166909094),(1178,8928931279289554354290),(1179,118211594494102),(1180,123709823754385),(1181,563016481593212990),(1182,4612217503663067455550),(1183,4501523500931586908186),(1185,563012083009732682),(1186,8412728726838417309849),(1187,8892402627797969510608),(1189,16309403835),(1190,133056342933615),(1191,127008023134358),(1192,130855843618955),(1193,900821639964467334),(1194,4722915988552020713534),(1195,8892402627796627038377),(1197,1228945),(1198,9224493566767822201045),(1199,4722929486155488100384),(1200,11745337483),(1201,72844901764127625510502540),(1202,10335993995),(1203,127008090284167),(1204,13960265903),(1205,4722929497701635285054),(1206,1121515067156136117),(1207,9224214307853307166858),(1208,806213058883444765),(1209,2048231),(1210,4612231017210325770269),(1212,130855844003975),(1213,9187568541327712329912),(1215,8855401009271242760281),(1216,75264487744115471537578184),(1217,4722915986902954262575),(1218,8855446047466539458593),(1219,9150657040980672905368),(1220,1121523863517593781),(1221,10201554968),(1222,1121520017039089872),(1223,11745280145),(1224,9187550532427432263849),(1226,1071983720075223175),(1227,1121530463808970968),(1228,13624262795),(1229,1121530463808970936),(1230,16644980855),(1232,15101239504),(1233,1126006022265520285),(1234,127008090284242),(1235,1121528814205984976),(1236,707150363447312490),(1237,837768498281513023),(1238,16779190503),(1239,4722659247085215547417),(1240,16779108527),(1241,4722915982503162921015),(1242,4353697344013394558998),(1243,7342335619424651501590),(1244,1085498367650799792),(1245,563003285104230429),(1246,1089955232597753970),(1247,12483674158),(1248,1085473625149415478),(1249,563014832191529022),(1250,15973531787),(1251,71939498793112749145948328),(1252,98967590600794),(1253,130855844020422),(1254,963853893275631759),(1256,1085498367650955468),(1257,873792346357121158),(1258,9187573055923462873301),(1259,7114334301),(1260,9187573055923462799573),(1261,120956816359563),(1262,106114684657821),(1263,869293696008462390),(1264,14564352151),(1265,16175079644),(1266,9224471048769685340372),(1267,123708816728209),(1268,8781519470032237764750),(1269,8412728728488557338818),(1270,118207634554904),(1271,8781591540269250101386),(1272,118761685926041),(1273,9187564043226448634064),(1274,8781677118008354521223),(1275,8412728725739174199490),(1276,4722803379867624931353),(1277,810742502202212376),(1278,576523981403512894),(1279,130855843750027),(1280,14429593735),(1282,1085498367650832557),(1283,563014832191529019),(1284,1121529912375124149),(1286,1089998117913944265),(1287,1163287),(1288,1085494518957662409),(1289,8412728729037172129949),(1290,132504104698001),(1291,133606837903547),(1292,1026919682966642856),(1294,1949819),(1295,1116991675178483832),(1296,136355885252797),(1297,1040450275608019079),(1298,9224462010780346433682),(1299,8892357587952868163778),(1301,581012736281559062),(1302,963872585308897422),(1303,132504104665233),(1304,8265118743802924302488),(1306,9150670557827942441133),(1307,8781695141208057561256),(1308,481918149437308975),(1309,15436013683),(1310,75264561580636860640370904),(1311,896281202939060246),(1312,9187564041576107311298),(1313,309520977762821076142776508458),(1314,4624946526731039330177480918401192),(1315,84122774093878),(1318,130855844028555),(1319,4722803382617142657056),(1320,1094501717473673363),(1322,102266997989527),(1324,1261713),(1325,1071968325033115786),(1326,95668787273871),(1327,98967590600758),(1328,127558852821207),(1329,8781686126311416398026),(1330,132502896590993),(1331,95665095827510),(1334,119311374639250),(1337,102814740168758),(1338,15101296785),(1339,106114684625049),(1340,106114214731921),(1341,106115490029721),(1342,106115020071065),(1345,106115221594269),(1347,869298643206905910),(1349,136902151209141),(1351,10268844167),(1354,869298644482064438),(1356,644076875631173686),(1357,66498447057536491931697290),(1358,4612167953619255418909),(1359,8781587013030525321270),(1360,869296444452053046),(1361,16779190447),(1362,36876296263881447094837295),(1363,13288988810),(1365,1071983720074961031),(1367,102264246067216),(1368,133055336595591),(1369,8265109701964690702432),(1370,117657945956491),(1371,873796744135131270),(1372,118207634554970),(1373,8486340039654755123334),(1375,8781487944834846253198),(1377,4612231017210325729309),(1378,68917073748281861346967709),(1379,71938244391981243870298246),(1380,1597615),(1382,71937949244078813296541831),(1383,11745304711),(1384,15503851655),(1385,8412728729038245871773),(1386,14832722075),(1387,1026944424595849410),(1388,9224489063168194543794),(1390,14497276099),(1391,10067550355),(1393,6936818043812565958802),(1394,1253511),(1395,864790096045736000),(1396,9224489063168194584754),(1397,7084337934513203847201),(1398,1085464278964977830),(1399,15906513068),(1400,1085498367650693292),(1401,873797845257437327),(1402,864793943195304000),(1403,9150675030637351862389),(1404,1126002723596443818),(1405,124806650757288),(1406,1008891537675518010),(1407,1026919682631073959),(1409,4612194984015260254237),(1411,4612194984015663161404),(1412,4612194984015327404061),(1413,96217066455174),(1414,7121285483450149871763),(1415,136903225057464),(1416,1013428676367556761),(1417,10201063448),(1418,851249057170874460),(1419,136904298914000),(1420,98967590600810),(1421,8892353066758370107560),(1422,549472143847800858),(1423,15435948079),(1424,481917598943272974),(1425,136905372475561),(1426,9187564043226314031272),(1427,102258205646891),(1428,8264843986837359870045),(1429,1008905284121591904),(1430,47153494062834282639663137),(1431,564555065922452715531917860897),(1432,702645114417979425),(1433,66498447197157976588845200),(1434,869296444452053111),(1436,1035926881885814886),(1437,1117019159478525991),(1439,549472143847866394),(1440,38689795484596856615796783),(1444,16711983320),(1446,106115489964177),(1447,4612194960923368480800),(1451,12550643857),(1452,11745312913),(1455,10537279627),(1456,1126006572424061085),(1458,1121530462734844057),(1460,562985691509096480),(1461,75264524673638464295927979),(1464,8264848490437457002592),(1465,15101264017),(1466,68917073725759463754014865),(1467,8412728726287990104209),(1469,1433627),(1470,1071983166896816270),(1471,12483256374),(1472,136902151151773),(1473,16644014199),(1474,9224466535823403532434),(1476,4612230989720387510304),(1477,136351925067834),(1478,9664684048),(1479,106115422855313),(1480,8855301930079440609313),(1482,102264782938136),(1483,126454038716440),(1484,54408008319310178454085665),(1485,869293696008462448),(1486,136902151053457),(1487,869295894763380881),(1488,127008090284182),(1489,8523422702080295075982),(1490,16242294970),(1491,102262903267371),(1493,1085498367583723689),(1494,1286283),(1495,13624287371),(1496,132504104575133),(1497,10537320587),(1498,9150598488137800417432),(1499,4612235490020338933786),(1500,837755302396936330),(1502,9150454359204419666040),(1504,7084387477404552478753),(1505,6862751798705594515488),(1507,12550586515),(1508,102814740168732),(1509,837749804301860987),(1510,111063963394190),(1511,1116995522328051832),(1512,1035908187906162799),(1513,132504708759694),(1514,132507124932816),(1515,6862625694617493258272),(1518,864776900026572833),(1519,4612235493320014774298),(1521,1071971074148188299),(1523,73450656270314461604626582),(1526,8523368657783845109894),(1528,8302012232500166361208),(1529,127008425828560),(1530,644073574545883183)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577738 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd9237fc527046d 0x13141bc470194b6 0x1dce26389c486f3 0xf0a3cfc97f0e39) (w 0x7cc21643c38dfe 0x1e8e0f882d08dff 0x9823b3c51f0ecd 0x144c4ec899b07fa)) (q (w 0x5640af84c50152 0x5840f389168153 0x19fc10482b883cf 0x1f2e42986e28f77) (w 0x1f660a880170d3d 0x278456185050d59 0x8bc35780ed0d62 0xb34146810d0462))) (q (q (w 0xe2c1298151005e 0x11cc47e80d10566 0x75c28880350b9a 0x185c0f581f1115a) (w 0x2b1c38287ad008a 0x1ee4095809b0052 0x1d6456482b30716 0x1f6431e8079099e)) (q (w 0x1d6600b81510d4a 0x4ac02380270fa5 0x104403c81510f72 0x1ee2208c079099e) (w 0x1044321c0790c86 0x1f4c0158aa68823 0x74c02481d502a2 0x190c03c84cf0822)))) (q (q (q (w 0x196a208c759002e 0x54415d8411002e 0x244c2a44411833a 0x7c43d687b88cb7) (w 0xa6a3acc4cf1592 0xb7c1b2429b8796 0xcd41b147d985ba 0x5ec257433586ca)) (q (w 0x164c32b47fd85a2 0x1d4241cca1f1023 0x7cc16846638cc6 0xa744088bbc909f) (w 0x221e208834c9023 0x222e24984c909c9 0xb2244bc4611189 0x1c0a456c1fd04b2))) (q (q (w 0xf9c5f846f38de6 0x2036267880c917f 0x2eaa3ccc3770f31 0x3c3d648c5898a) (w 0xb9e17386bc8f5b 0x1082048c4c70121 0xaec15b419b8336 0x108626584ec856f)) (q (w 0xf420f3c85303cd 0xbbc08443d195ba 0x3ae2d180ea8213 0x251a026c42d0099) (w 0x2f543d444ed97aa 0xc4647b83108b47 0x22f23d4c2ef0ff1 0x132411947f98986))))) (q (q (q (q (w 0x155e29385568467 0x2a2193c151064d 0x166c4aa40a990a6 0x1e3e2b0878e917b) (w 0x1eea07fc2b501fd 0x169400f42b58d12 0x125e5a48496803f 0x41a219c4330699)) (q (w 0x167c1a64107898e 0xa414d8b728b3f 0xd7c1b0812b0996 0xb0a3ddc37f00d2) (w 0xa6a161c2bd0d7a 0xb9c2c5429b8052 0x204640886bc85cf 0x1ea23b3c59b0ecd))) (q (q (w 0xaec3fc47a985ee 0x1fe625e88bc8577 0x1a3c1c4c50f05 0x2bc2003c25904a6) (w 0x2a457748bd890e 0x1f2054c6610636 0x157434c48d7901a 0x2e8c1e848db8dba)) (q (w 0x21dc55583090006 0x13dc1e743d19132 0x247e07886209237 0x248e38885930e25) (w 0x23460f288d1059d 0x6d45d8849f0ccd 0x1ac24a0c1f9059e 0x18b24a3c6af0b26)))) (q (q (q (w 0x248c07885750b26 0x25262c987449247 0x6fe2bb8573037d 0x255631785950c51) (w 0x22f626285691179 0x11da4accbc10d41 0x1782415c48b1056 0x86c28348f191e2)) (q (w 0x1fac39f4977873a 0x1b0c125874a8fd7 0xed428d497d8d1e 0x19e429686a6876b) (w 0x23c40e389208a37 0x25fe3f5870910ea 0x1ac24c9c3d90dad 0x212642486170532))) (q (q (w 0x267e383855b0e4d 0xdfc3dd88d516e5 0x1d5c20748d5893e 0x4d42ee440f8766) (w 0x273e5ee86210d76 0x4aa4c0c3b31301 0x222a00dc0c70036 0x154c317488b83de)) (q (w 0xeec0764a038c2e 0x27dc4768b748777 0x163c27649e793ce 0x8245f187da89db) (w 0x132c18489a5075a 0x286e0ec86549417 0x121c262840f1479 0x28a61f787ae943f)))))) (q (q (q (q (q (w 0x1ae220ac0f10829 0x2832519c5ff0492 0x10c5f64a3d91da 0x10e3b587db06c6) (w 0x1dae39081410bd1 0xc6a524c2550215 0xf4a19fc661067e 0x2c6a525c39907d6)) (q (w 0x193c4ac4a53918a 0xd32327c6bd058a 0x151a521c1951486 0x4e42fb40a5814a) (w 0x188252bc5ed0c02 0x1e45be4a5b8262 0x29ae0ca82b694d3 0x274a537ca13088d))) (q (q (w 0x2d645328acf0186 0x51458e49d3931e 0x107c2ce4145967e 0x39e1d580e68b3b) (w 0x125424c83230f5d 0x12661ef83be892b 0x28640dd84c30e49 0x1a7a538c18d03b2)) (q (w 0x844534a7f97ae 0x2a0603a89f4914f 0x1d1a073c3b101cd 0x1c413c4a858b2e) (w 0xe1422442798006 0xd144a243859692 0x24ea1a2c4491162 0x12e43134945897a)))) (q (q (q (w 0x165c26a856a9513 0x15ae0ec8a6a89ab 0x29ae06780cd0b8d 0x23f2546c3a716d1) (w 0x4a40958a6b008e 0x14bc04587890a46 0x29ac52885c69523 0x1e24548807500de)) (q (w 0x14bc0458529046e 0x4f400a4a518a46 0x29ae06680cf13da 0x214c47c88e707e5) (w 0x2944297808b0a5a 0xc5448d8a109523 0xc5626289d105f2 0x294c27b89f109b5))) (q (q (w 0x60424387c1132e 0x7a457f44db90b6 0x60426d84770f06 0x121c3e0885b098a) (w 0x22ec18d44779692 0x2a444ec8b4908ee 0x14bc0458a5110a6 0x265a23bc529046e)) (q (w 0xcfc1f989d9062a 0x121c42984c5085a 0x2bfc57d8378862b 0x21dc26e8536867f) (w 0x136e262830914c2 0x226452e802713e9 0xcd417c453790ee 0x1f452186be9237))))) (q (q (q (q (w 0x15c40f481f91423 0x14b42bc85810b0a 0x141252ec1d908ee 0x2932548c54714aa) (w 0xf4a526c4c706e6 0x2a461cc85131522 0x29061f9863f1482 0x8dc297808b149a)) (q (w 0x1b6c392826b0a52 0x293623b87890a5a 0x290636d87251481 0x14b439288a71501) (w 0x862540c52f0116 0x1f1c2a24219873a 0x86610c8b390926 0x222c0ff81d91421))) (q (q (w 0x145429e8b390f36 0x16042c285710432 0x18fc40f873f0af2 0xdcc2b68a810b66) (w 0x8dc13587891482 0x131c297808b0a52 0x14f62968a4d08ee 0x131c36d8a5d0125)) (q (w 0x207c179873f06e6 0x9ac3c4852d1482 0x14a411b852f0116 0x124c41a409388ee) (w 0x86429e85151672 0x18fc54085b30126 0x131c5268a4106e6 0x8dc297808b0a5a)))) (q (q (q (w 0x11dc3c4826b0a52 0x124c4ab85488127 0x163447d86248433 0xfbc38c8133027a) (w 0x1e241fb8b970a5a 0x292249c52f0116 0x1ea456b40a58c7e 0x29411b453d87de)) (q (w 0x2963c4826b0a52 0x2941ec84930875 0x15c429e8719083e 0x14a411b852f0116) (w 0x1b6c39287890126 0x296296873f0e12 0xfbc249895f0e31 0x22c2b8849387b2))) (q (q (w 0x1cfc38487890a5e 0xc7c4e5453d8a5a 0x21142a182ed0602 0x22c052858f0a7a) (w 0x2963c480930a5e 0x15e42b888690e31 0x1cfc384809310ea 0xc0629680a50a12)) (q (w 0x207c180857f0885 0x24c43a85790ae2 0x14b439f86db0e4a 0x1e2405285130a12) (w 0x10f2052c529046e 0x124c05243018ae2 0x15c43c487090e7e 0x296297808b0a5a))))))) (q (q (q (q (q (q (w 0x53c221c0cd129d 0x1bc03c83d109fa 0x132c3b7859100ea 0x1412249c30911ce) (w 0xfc082839d0142 0x124a29ec1270256 0x29429482370a5a 0x14bc0458a5107d2)) (q (w 0x53c1ce84428927 0x11745d1807500de 0x239c03c8ba28887 0x15e61488b068a93) (w 0x19c5af88b90255 0xbe418483348aff 0x246a2c2c4cd0e2e 0x21ac2c6c30911ce))) (q (q (w 0x15fc5f680711012 0x10dc26689670eca 0x14bc404808a80e3 0x128c563457f86ce) (w 0x1c4180836f0afe 0x259c42f80930a5a 0x13341838493044e 0x14a411b80a514a2)) (q (w 0x1632038c52f0116 0x16f403689a50732 0x217c049852d00e2 0x1334183822712ce) (w 0x14bc0458529046e 0x1c65288493014a 0xbe4036891d0b09 0xc1c5a4826b1522)))) (q (q (q (w 0x8dc038885f099a 0x294297808b0a52 0x259c5f6849314a2 0x22c052849310be) (w 0x61c1e740718a5e 0x1c44d884fd09e6 0x8dc24980a514a2 0x1c6297808b0a52)) (q (w 0x61e0d485690465 0xc0626480bd15e1 0x214405e8189138d 0xc04264842d05a2) (w 0xc1e2cb87dc8603 0x95411981870545 0x1324216848702ca 0x281c3a2418785a2))) (q (q (w 0x2fcc4c342338d5e 0x128e223829d14f6 0x153c27ec6630a7d 0x15fe3a887490972) (w 0x16ea2c2c1010b75 0x48a2c6c07300da 0x2a2c1514123840e 0x135c331871e8ecb)) (q (w 0xe34103864a8f37 0x51411e47a9846e 0xb3c168828d0482 0x1e6c3d48742828b) (w 0x1db422346738ce6 0x1ea64de89348edb 0x14fe1c684d70a7d 0x19cc56789610f51))))) (q (q (q (q (w 0x133c48688a68f53 0x19cc06786fd1052 0x26f426b8437003a 0xd9c17d89688f8f) (w 0x74339843f0786 0x1bf441484d70176 0x26f43e385bb019a 0x16c433943c3886e)) (q (w 0xf0e1e187c78206 0x122c0b781ef0f01 0xc060f983008917 0x229c23c84dd0e91) (w 0x1d0c22b894d0972 0x19cc31b80270052 0x75c238853488f3 0xdf403c8aa71216))) (q (q (w 0x13f44a684b90e92 0x1c7c339828b0b1e 0x2adc3a1838d0786 0x1f1c2dd809b0dca) (w 0x138c25a84468517 0x289a238c37d038a 0xd8419882f3066e 0x12e43a4837d08e2)) (q (w 0xf0c38f86e50e5a 0xa2c0cc87c70e86 0x198c1a6858f0ce6 0xe3410383c30e3e) (w 0x198c0914199846e 0x1d22145c3c30e3e 0x66414584b91546 0x11e20ccc7430ce6)))) (q (q (q (w 0x198c0918199096e 0x1b12091c3c30e3e 0x1e6c1a641998f86 0x122c0f4877e8517) (w 0x115c3a184b90e92 0x19ca1e1c673099a 0x1434224447180f2 0x7cc2bf874288f3)) (q (w 0x19cc228828d059e 0xc5e1be831688a3 0x1144245cbdf0d89 0x1e6c3bc44518aa6) (w 0x7cc44a874906de 0xaf4228871f0ce6 0x1fec428877e88a3 0x133c23881d502de))) (q (q (w 0x18aa25ac4510ce6 0x12d62a984b5176e 0xabc0ac81a90045 0x138e33982cf10a2) (w 0xb3c15384810efd 0x138c4ee847103aa 0x114433984cf04d6 0x1d442a9848b096a)) (q (w 0x1d3c12b885a88a3 0x10dc1ec882907be 0x2f34024817888e3 0x122e2438b6a8903) (w 0xd8e0ea85cd06c5 0x1bf423887f10e1d 0x1d240f984db0d8a 0x1d0c4a684b90786)))))) (q (q (q (q (q (w 0xf0e29f867308ae 0x7cc34889af0d89 0x19cc3a184b90e92 0x76429f84d7003a) (w 0xf0c31587a90c16 0x21542c2882c8787 0x1392238c6730246 0x2dec228436386c6)) (q (w 0x253421084710d5a 0x74339880d031a 0xf0e1e1853f096e 0x11d205fc0bf0479) (w 0x216a228c31b090e 0x90439d874f07de 0x1b1416283c30e3e 0x19cc10381f30d7a))) (q (q (w 0x11c60ec86fd003a 0x6660ec801d0331 0x94451e8a131665 0x1dfc15382cd0456) (w 0x279c0cc81e503d6 0x1c7c33986e50e5a 0x2fb20ccc6fd0786 0x23b42228a0b120e)) (q (w 0x11d4184879088eb 0xf0c38f86e50e5a 0x127c37e8673099a 0x1d441e1871f0332) (w 0x159c23d41998d5a 0x23ac5d081c907de 0x1cb40cc81230612 0x19cc26683c30e3e)))) (q (q (q (w 0x1bf20ccc4710dfa 0x1c7c39686e51202 0x48c2b141c98786 0x283417c83ad07a6) (w 0x26c40e4833d009a 0x19cc26686e50e5a 0x1d22026c1990dfa 0x8dc103804d0936)) (q (w 0x19cc3d6804e809b 0x13340e5812b0252 0x182a027c67302e2 0x92c124874f0196) (w 0xf0c38f86e50482 0x20743d4884a8333 0x8f416080c10c16 0x59c02781d30b1a))) (q (q (w 0x133400e8207046e 0xaf435e804d0ce6 0x1e40ea401d8332 0x1a4433984cd003a) (w 0x6840918bc6803b 0x74441d858d0352 0x1b1416784cd03aa 0x2032026c673003a)) (q (w 0x1340b7877f0352 0x1b1433982cf10a2 0x7cc2d0401d803a 0xc5a00ec673003a) (w 0xd3425c874900f2 0x1c7c10382370e5a 0xe3433984cd0786 0x7600e86bd0e86))))) (q (q (q (q (w 0xe3410382370515 0x13e2648362809b 0x7600e894d0099 0x161a026c4cb1265) (w 0x12fc208860f0a9e 0x1834302851f0c0e 0x9b4443412387de 0x18342c9860e8333)) (q (w 0x12e448086088393 0x17cc29181c90332 0x181c09187db066e 0x8241f7860d11da) (w 0x48e1f386030bf6 0x2bc20ccc4230829 0x13240f989b9039e 0x73e589834c8393))) (q (q (w 0x1eba0e8c63f0b95 0x48c22442078246 0x12e4294834c846f 0x152c2b08607003a) (w 0x2c4c10386091362 0x2492145c5f30d7a 0x18145cb84bb0d7a 0x2c4c10386090516)) (q (w 0x48c18583d48517 0xc2e4f681010bde 0x77432e86550c09 0x81c30485f70be2) (w 0xc2c09685f300ba 0xa2e091828b13da 0x4b414580250bdd 0x201c4f681230616)))) (q (q (q (w 0xa2e25c8606825b 0x2e5a185c3270bed 0x11c5ca830b11fa 0xa2c09685f50252) (w 0x4b603782070c12 0xa2e09689ed024d 0x4aa185c6650bdd 0xc2a18bc12d13da)) (q (w 0x27b41458317004a 0x181a012c123025a 0x742a6850b1186 0xd3a096c60f0c12) (w 0x16445b085c1075a 0x81c2fd812d0ac2 0x48c30684450832 0x19ac224412d804a))) (q (q (w 0x81c09185fb0c06 0x4b60918445025a 0x180c11b866b0889 0x8de10381230bf6) (w 0x180c1bb837108e9 0x25c42f6428b8bf6 0x17fc50981d10c1e 0x180c22283770412)) (q (w 0x4b42fa81230bf6 0x36400e430b8516 0xa2c30284bb0616 0x18242cd812d0bea) (w 0x112411b860d040e 0x130430340d98246 0x2b342f7412d8be2 0x19c095809b01f6)))))))) (q (q (q (q (q (q (q (w 0x12dc096896116b2 0x4b62d289b28137 0x81e20d841d1025 0x2d7c50081a50bdd) (w 0x8dc09685fc846f 0x262c04d8b130be6 0x1f3430082bd14ae 0x4b62cb860e8137)) (q (w 0x17c20e7cb97039d 0x73c25b84c311a6 0x17bc09480450c0a 0x2ebc300812d11fa) (w 0x17c0948103172a 0x256a096ca010bde 0x1822096c12d019a 0x13a44bd41cf8a32))) (q (q (w 0x100c35e825d0082 0x100c2228a850e36 0x22a145ca850e36 0x5b451489b50182) (w 0xa2c3c186070e6e 0x104274821308ae 0x1c6c34681b90ae2 0x2e9a109c741150a)) (q (w 0x1aa410988930b26 0x24b408542138372 0x1d1459180bd1632 0x1d0410987470b26) (w 0x16543a342138d7a 0x165c5d342138426 0xa2e10981950d42 0xaf637685930dd1)))) (q (q (q (w 0xc2e0b1815d1071 0x2be42c784a30b45 0x7fc41c8811059a 0x192448083430cce) (w 0x2f415e830b11da 0xfbc1f683e70b16 0x13b218bc18d0d7a 0xb342058af90646)) (q (w 0xecc35e829d14f6 0x7fc15543238882 0x162c05e83231072 0x2722155c4410d7a) (w 0x27044fd80c111c6 0xc8e35e80411646 0x141a17ec4e905f9 0x7451583931146))) (q (q (w 0x15c431f888f05fa 0x1654347808b0aee 0xc9e309897285fb 0x73c19381bd05f9) (w 0x22c1ec85950dc6 0xffc20184410766 0xb340c683170556 0x5b40df41bd8d7a)) (q (w 0x6fc02e8452837f 0x6fe34a873f0622 0x24240de86ed064e 0xab40ae817b030a) (w 0xb442be81d90646 0x110435e808b07b2 0xc5c15583ff0806 0xb42f541bd831a))))) (q (q (q (q (w 0x2e3c060862f0666 0x195c30782b91226 0x1bac39a86ed0d2a 0x100c22083d90e66) (w 0xbf635e825b0482 0x16543e585b912e5 0x65c0a181b905fa 0xaac2a0808b0426)) (q (w 0xbf60de818d062e 0x17940e7802d12a9 0xb639486e10c12 0xb4191c0bd0645) (w 0x65c0a183330852 0x100c04583d90426 0x9040c683170556 0xb635e8b9b037a))) (q (q (w 0xf64016832301e9 0x100c1d986bd0116 0x63418b82ab07fe 0x1cd448481be805b) (w 0x110417e802d0b2a 0x63418b82ab07fe 0x139c173402d83b2 0xb4167829f0c3a)) (q (w 0x110435e81bd0a82 0x29240c683170556 0xc5c0c686bd0556 0x111c1be82e6805b) (w 0x1af40af829d059a 0x2460c480908287 0x162c05e883903fe 0x22dc59c41978d7a)))) (q (q (q (w 0x27ec52f87830182 0x15dc2b880bd15f6 0x6f620181b90d7a 0xcb407a85950dd9) (w 0xfe41ff844706e2 0x6f4156816101eb 0x50c120819704b6 0x1af418b808b005a)) (q (w 0xab40ae80f4832f 0x15f4016814313c6 0x7fc41c41bd832e 0xb442be81bd0b16) (w 0x1af40168143032e 0x19aa0a1c7af005b 0x217c22484451692 0x17920cbc58b0116))) (q (q (w 0x6420dec5eb0b2a 0x5a40b58215041e 0x15dc2b8823d0476 0x1ca437081cf02d3) (w 0x3040b4416b8b2a 0x5ac39986eb0c1e 0x1a542ca868e82d3 0x90412e816882d7)) (q (w 0x1af400e844512f6 0x5a60b581970b16 0x15dc2b888e10c1d 0xa7c319816b032e) (w 0x23a4156857d0482 0x64635e858b1412 0x6442ca81cf0475 0x18cc14282410416)))))) (q (q (q (q (q (w 0x23a4156829f0afa 0x5ac0b485611412 0xb40a1858b032e 0x63435e85770ae2) (w 0x158c2b6402d8426 0x1aac020814389d2 0xb45d389470b2a 0x195a016c213032a)) (q (w 0x29240b4cb2b0b2e 0x2f635e80bd1646 0xb414585a90fce 0x1bb42ca86e2805b) (w 0x65e2b0801c8323 0x6fe38c85970e7d 0x5a2107ca170039 0x84e35e829f053a))) (q (q (w 0x85634285970d29 0x1e0c11dc2b71671 0x88c4e08afb1072 0x7fc0ec802d0372) (w 0x1a4a145c6bd03f2 0xb32155c6950b26 0x183a145c6bd0516 0x9fc04a42fd8b2a)) (q (w 0x1e9218bc98112e6 0x114a191ca5506aa 0x58403a83170412 0x40c0a6827f0b22) (w 0x127c0c880950142 0xc8c111809501f6 0x1af416682e7034e 0x69e14585a90b16)))) (q (q (q (w 0x69c13fc0f50889 0x1af416682e702c2 0x69e145858b0b52 0x69c145c2cf0d79) (w 0x266c27c8456834f 0xf6c17c43178f06 0xcce15c8b0f1426 0xd0e39f85950e71)) (q (w 0xb44156829f0645 0x162c11286bd01c2 0xbcc32d4323834e 0x1f5c05080990666) (w 0x26611286bd108e 0x100c09389cd0de1 0x1af410d88e907de 0xe5c110421b8b16))) (q (q (w 0x61404c82750436 0x162c0c882ad02ba 0x1af419182c7035a 0xe5a04cc1a7044a) (w 0x13a410f822104ea 0x2640d382250082 0xa7c13889468437 0xb435e856f1072)) (q (w 0x69c112828d0416 0x244168421b8436 0x86e04c86bd0436 0x270441c83170475) (w 0x76416381ad03fe 0xb40dc86bd0436 0x26604c81a7044a 0x86e35085970d61))))) (q (q (q (q (w 0x1af4462856902d1 0x9c410d421f8fce 0x2f4146820b0ade 0x69c04c85a90fce) (w 0x2c8c3f34099805a 0x28c42a340bd8d7a 0x15bc1a541a789ea 0x2c7407780be844b)) (q (w 0x15c42b782d10482 0x84c10d816d0aee 0x85435e828d017a 0x278429e40bf805a) (w 0x14042828491034e 0x8c4153810d1412 0x2fc16381ad02d2 0x2640168225003a))) (q (q (w 0xa3435e82150fce 0x84c10d84650c7e 0x200447a40bf817a 0x741188a090a0a) (w 0x9742be822502d2 0x2f4109821b017e 0x26401684650c7e 0xa3435e82150fce)) (q (w 0x121c086821e817f 0x2fe3f380bf037e 0x121c3c182a508ad 0x43415b81be821b) (w 0x95416581d90372 0xb435e80bf0fce 0x21040b441a7842a 0x69c05f86bd017a)))) (q (q (q (w 0x2fe2c78ae8817b 0x6d4112875d003a 0x21441558839128e 0x1af453b82d1091a) (w 0x18fc1468099005a 0x2fc578416988ca 0x9a41128189003a 0x26401682ab04ce)) (q (w 0x244205fc4650c7e 0x89452f81b5098e 0xb405f804104b6 0x8a435e828d017a) (w 0x69e2748ba4817f 0x2fc26389470082 0x1af41688169017a 0x4a413d856c817f))) (q (q (w 0x2a540b681c100ba 0xb442bb857304b6 0x5a635e802d017e 0xb440b480911021) (w 0x2f435e80bf053e 0x1cfc2c9873c8123 0xa7c40888c5017f 0x2bec3c141698d7a)) (q (w 0xa740b48b231672 0x1a2a0b4c6bd053e 0x115c3c186a70696 0xb42b7804109d2) (w 0x2f40488169051a 0x248c58e41bf8372 0x20e2109c9470ade 0x231410982a70552))))))) (q (q (q (q (q (q (w 0x2440b481bf017e 0xa3401681b90d7a 0xdf41b040918516 0x1741948169898e) (w 0x18940dfcb210cde 0x1cdc35382cd054e 0x7fc59c82550e7e 0x1e0c04881d903f2)) (q (w 0x2f402084e908ae 0x220c08581b90d7a 0x7e40ff8b3904aa 0x10427484570f06) (w 0x1af404881b9017a 0x19e40df86148217 0x220c166829d054e 0x1a344e0869504aa))) (q (q (w 0x2440ec810b02da 0x10427484570f06 0x6ec0dc86bd017a 0x2440ec85770ae6) (w 0x25243a34041805a 0x137429b8bb48217 0xc2c15e84890b72 0x20e405e8a7b059a)) (q (w 0xa1c2b084570b1e 0x2440fc81ff1022 0x10404c81b90d7a 0x2fe15b80be8377) (w 0x2440ec802d0376 0x720ddc0410556 0x76405f41bf8a0e 0x10404882ab005a)))) (q (q (q (w 0x111c5fa850c817f 0x2fc262837d0f5e 0xc2c08581bb128e 0x2440ec81f90082) (w 0x1fa2020c6bd017a 0x1d02048c2dd05be 0xd0a05ec7470b2a 0x5ac2c7816d12e6)) (q (w 0x30417e40bf8082 0x702060c16b039e 0xb42bb8573017e 0x42e020858a817f) (w 0xbc4004832d08a5 0x174474840307de 0x42c35e815d017e 0x151c1f7850282d7))) (q (q (w 0x2e04118829d16ca 0x4a417382ad059a 0x1040b581bb8d7a 0x5ae08580bf00ba) (w 0x82419689810889 0x644265845306ee 0x42c05f805d0082 0x1042d4816b02c2)) (q (w 0x42e47486bc817f 0xae4085844101e9 0x6440dc84af02ba 0x1042c5807b0b52) (w 0x224410440f58d7a 0xaa415c82cf035e 0x1af407a82e702c2 0x1042d481910b16))))) (q (q (q (q (w 0x162c13f85a881eb 0x42e02082e702c2 0xd720b5ca9d0e19 0x242404580c1147e) (w 0xf641f783ff0882 0x16a42c580bf0ae2 0x1bbc35840c18082 0x16540b586aa8383)) (q (w 0x10407a8955017a 0xb42b781c1017b 0x1af4173829f051a 0xd920b5c04101ea) (w 0x11b44e283311196 0x742a181d10b96 0x15d4389808b0f2a 0x2f408483b90d62))) (q (q (w 0x15cc060891d0b82 0x2fc04c802d0aee 0x106417381610b52 0x3d42c5825d0216) (w 0x5ac16781d90082 0x11ac24b40bd8d7a 0x11044bc40c18b16 0x2b5408181550182)) (q (w 0xa140808561093e 0x5ac3b280bd012a 0xb9c12a81610216 0x162c05f80990d7a) (w 0x3d402085a90322 0x24241938310812b 0x162c05f83ef0882 0x5743fe85a90322)))) (q (q (q (w 0xb3415782d1030a 0x12bc0ad857d01ea 0x1ec0dc8041012a 0x12bc2c588e90d7a) (w 0x1ec0dc8041012a 0x23c07a81cd0d7a 0x1ec04a84af02ba 0x6442c581b90d7a)) (q (w 0xab203dc0410b52 0x23e0b1815d02c2 0x15dc2b988cb0375 0x7642d4858b005a) (w 0x10435e82e705a2 0x2563228bb8805b 0x9740d9837f11c9 0xb42be8b4d03ee))) (q (q (w 0x162c03d81bd0d7a 0x6f45ce80410b52 0x1042c586bd00f6 0x20e4133857c805b) (w 0x1ee1c7876c8083 0x58418540998406 0x2fe0ff8a76817b 0x162a060c8e30115)) (q (w 0x15dc016807d109e 0x29dc0e440f58d7a 0x1f40f980f50312 0x162c35e8577005a) (w 0x7cc428804081eb 0x15dc016807d0b16 0x522020c0f50d7a 0x66c4778aed0186)))))) (q (q (q (q (q (w 0xcf4217821d0352 0x1ec07e8acf1072 0xa2c428804107f6 0x2f40f984c901ea) (w 0x1f43f3858b057a 0x10635e8577005a 0x21b203dc6bd091a 0x100c319822f159e)) (q (w 0x7940f885a9055a 0x97403d81f303d6 0x1af42bb802d00fa 0x151c020407b8082) (w 0x2f635e82cd0462 0x15dc016807900f9 0xa7405e83ef145a 0xab41738a83059a))) (q (q (w 0x7cc0f581e50b52 0x1af42bb802d00fa 0x235a03dc07b0082 0x1ee03d8577005a) (w 0xb440f5896d1431 0x1af42bb802d00fa 0x6a4173808f0082 0x1af4047876500f6)) (q (w 0x59205ec07b0082 0x10416882cf0352 0x1af40f9842d00f6 0x15dc016807d0992) (w 0xb9a05ec0bd01eb 0x3d414582d10352 0x28b207ac07b0d7a 0x100c35e82a7053a)))) (q (q (q (w 0xb3402080bd0b52 0x1ec0f58669038a 0xfbc04781e505ce 0x7cc02080bd0b52) (w 0x15dc016807d01ea 0x10646e802d8d7a 0x29d417a82f7085d 0xb41a6407b91aa)) (q (w 0x245c3e0833e811f 0x3d6016896a817b 0x17da07ec02d0939 0x4f42f7410b8136) (w 0x1aa44e186aa82cb 0xb45a0416b8d62 0x64651082cc830b 0x720cdc02d0ab1))) (q (q (w 0x145c00e41bb8a2a 0x706280801c837b 0x720e2c4ff0039 0x13a422b41c98a0a) (w 0x84e279801c839f 0xb1210ac4f70039 0xb415f421b805a 0x87e2748220843b)) (q (w 0x10fa110c4e90745 0xb421d4225805a 0x9a6016853a8477 0xe8213ac3990039) (w 0x13a41d2427b89d2 0xa161ce801c84ff 0x10e2145c02d0879 0x13a42b1429d805a))))) (q (q (q (q (w 0xaae289801c853f 0x72156c02d0581 0xb44d942b79296 0xafe4ec801c857b) (w 0x1fb2160c9d50039 0x24c400e42c5805a 0xb2e0168926858f 0x2162173c95d0039)) (q (w 0x279400e42f189d2 0xbf60168a4e85eb 0x27f2185c02d135d 0x29c00e4311805a) (w 0xc5e56c801c814f 0x2bda08ec02d0239 0x13a4247432389d2 0x3ce01680f2864f))) (q (q (w 0x12aa196cb850039 0xb42184333805a 0xd0e3cb801c867b 0x2ac21a5c4e90711) (w 0x2f9c00e434d89d2 0xd8e274899c86ab 0x721c4c7c10039 0xb43d04227844e)) (q (w 0xe662748496872f 0x155a1cec78f0039 0x282400e43a1805a 0xe9601687628747) (w 0x27e2147c02d051d 0xa9400e43b3805a 0xee60168792854b 0x721e1c02d0941)))) (q (q (q (w 0x13a41c640a98152 0x79e0f3801c871b 0x17121edc4e91449 0xb407f43fb89d2) (w 0xffe4bb801c81ff 0x72205c4e9143d 0xb44c144158886 0x107601686f68837)) (q (w 0x192a217ca4b0039 0xc5400e4431805a 0xb60168a42862b 0x720e8c1d10039) (w 0x232400e40bd817a 0x10e6292808e803b 0x49c03480f7139d 0x11dc38c443b8256))) (q (q (w 0x694310443d8a5a 0x65c25486a10596 0x1c6421e89b10e46 0x1e4475443f8a5a) (w 0x7cc45e88328883 0x114e25b808e8887 0x21f2159c2b30715 0x40c585438b82b2)) (q (w 0x23a22bc10107ba 0xf74585446b8a52 0x924156446d8906 0x115c2d8846c855b) (w 0x11b61b3828a88af 0x2032238c0f91045 0x1e447e8b0b0092 0x11d61b1808e8093))))))))) (q (q (q (q (q (q (q (q (w 0x122a23bc38d011d 0x70e2c783790386 0x1f223dc54b011d 0x1f2247c5890982) (w 0x1e40cf44918822 0xdcc19c89ff06c2 0xce60d5858f111a 0x1abc39084d90c59)) (q (w 0x6ac19c84b2892f 0xce62d6870a8357 0x26a24dc245011d 0x28045b8449d827e) (w 0x1b04233867a8943 0x218404744678d7e 0x2d7c50087f68947 0x24ec34a44ab834a))) (q (q (w 0xe8434144b38d26 0x179c265829a896b 0x8ea14dc1210a1a 0x1a1409983d91016) (w 0x4bc49c85d089af 0x138e24187aa89b7 0x138c1a6c0cf0699 0x66e1b1819a89c7)) (q (w 0x138c33c832f07de 0x66a26bc61509ae 0x19e426b85f307ee 0x12d20cdc32f09c6) (w 0x66c045819d065e 0x12d6197808e8337 0x23a26bc52708ed 0x205c19784e3833a)))) (q (q (q (w 0xbe41a080b689cf 0xec03f80588683 0x46408d81250366 0xec46085ce8077) (w 0x22c1ca83c10176 0xfe41f383b706c6 0x111c34183d905e6 0x33c060403b8336)) (q (w 0x149c20d40598176 0x1cc03e834b0116 0xec513868f0256 0x19fc34185cf00b2) (w 0xf640cd819d0d12 0x20f4223803b0682 0x139c0cd867f0d12 0x1d5c15c84b28077))) (q (q (w 0xcbc33f86890076 0xee1c6819b033a 0x19ec5ce8a87059d 0x7b42ec4059827e) (w 0x23a03fc16f099a 0xcbc2f98817090a 0x18540ce891d09b6 0x67407a86948183)) (q (w 0x7c4533868e8233 0x22208dc2d1145e 0x2a844ef805700d2 0x1e1a02bc11b04a6) (w 0x1f5c24680e313e2 0x57c0fb8b4d10e6 0x4dc2e881330be6 0x226c16841258c2a))))) (q (q (q (q (w 0x28c04b81251542 0x1fdc093812b103a 0x4cc2f98a8f148e 0x185434281370ba2) (w 0x277c29383a2824b 0x21c045878701ba 0x1443d8812b0112 0x15c08c812500be)) (q (w 0x17cc09b85d10d06 0x185406086850266 0x4961e3865880af 0x4dc2e8837500ad) (w 0x15e30a80c10d0a 0x7dc550811b0231 0x12f446b40c18d06 0x4641c0868e8233))) (q (q (w 0xb3c55081a9011e 0x15440ce80c105a2 0x256a060c6950d06 0xb3c550887301b6) (w 0x23a060c0c105a2 0x3040fb8aa10236 0x1a543418551033a 0x46607883c68183)) (q (w 0x19641668a950cf2 0x7dc0fe81f11542 0x41208dc6830c2a 0x1d8411387b700be) (w 0x1e1c3c28a950f62 0x123453b82cf06c6 0x19fc34480c10236 0x3d434140c180ae)))) (q (q (q (w 0x66e34a819d0237 0x170c1f38787065e 0x19fc344818f088a 0x3042f981330d0a) (w 0x19c434240c18c2a 0x174409781370be6 0x185433f86890182 0x306215805780ae)) (q (w 0x302071c0e30119 0x2294346418f80f6 0x4920f6c38f0d1e 0x3bc1e3412583ca) (w 0xcac32c81030cf2 0xd408a8aa1024a 0x19fc34487571622 0x19e402280ef018e))) (q (q (w 0x4ac52381cd0206 0x63c2e8812f0be6 0x185402b80c10252 0x45414d8448822b) (w 0x304344812b0252 0x29cc33b405780ae 0x49c07787bf15ca 0x17cc34a806f148e)) (q (w 0x18540c785d1025e 0xe5c33c405780ae 0x76410e40c18d2a 0x1a5414c8241033a) (w 0x45630a80570cf6 0x17c042803d1099 0x170445888ef148e 0x19fc341855109ce)))))) (q (q (q (q (q (w 0x1a5409885f30d12 0x4e434281350ba2 0x45430a80570cf6 0x263c0c28658810b) (w 0xe3c347808501b6 0x67412084e70892 0x1a5434185510532 0x4d42e881310be6)) (q (w 0x15c33d81390d0a 0x7b44d040858c2a 0x1a5445884190532 0x1a2409c86850cfe) (w 0x4c42f981350ba2 0x36e30a80570cf6 0x3740938a730181 0x36c2e0832f102e))) (q (q (w 0x4e434286830062 0x4c42f981350ba2 0x30630a80570cf6 0x291c3fb8adf01c9) (w 0x4c42f9805f00c6 0x15c33d81350ba2 0x18e06080850c2a 0x36e3ab83bb0c69)) (q (w 0x18c06d8345010d 0x174445880850182 0x4c409a86850be6 0x185402b867b0272) (w 0x1fda02bc67f0d12 0x206c57285cf100a 0x100c00e406380ae 0x279c3c3811a803b)))) (q (q (q (w 0x67433f8689028e 0x21619780570d2a 0x102060c78709c5 0x67433f8689158a) (w 0x1962020c32f00ae 0x2c740c68aed164e 0xedc4ed8a9b01de 0x19e40be8383144e)) (q (w 0x38402084470542 0xb3c1468a8705a2 0x19fc02b86830aa2 0x4ec33d86950d12) (w 0x10603185f30ba2 0x23c06dc04d0f0d 0x10434787670d16 0x5f40c480e10d26))) (q (q (w 0x67416782d1150e 0x154409d867b065e 0x18c2f985d10d06 0x1a2a020c69500ae) (w 0x6743fc89c301b6 0x196434686930d2a 0x159c543817b03d6 0x15c341855106b6)) (q (w 0x1044e0868f0d2a 0x2142e8813b0cf6 0xad2020c0630be6 0x15c020808587f2) (w 0x230c18f879c8083 0x121422284191426 0x12b206dc6950d1a 0x37602b867f0d12))))) (q (q (q (q (w 0x106c32c40418082 0x6743b3868b00fe 0x2a1c34984ab0f0e 0x1641ad82a116fe) (w 0x19ec09e85d113be 0x17cc0208685027e 0x302070c05700c6 0xd6c1508b7f0956)) (q (w 0x4f42e889df00b2 0x1a1409f867b00ae 0x30603185f30082 0x1a3c06084b70715) (w 0xd6c54382d101c2 0x4f42e889df00b2 0x1a1409f867b00ae 0x10603185f30082))) (q (q (w 0x17cc09f88510cf5 0x174202cc04100c6 0x214433d813b16ee 0x1a2402c86850076) (w 0x18c2f980570cfe 0xec5bb40c18082 0x4ec09f85d10d0a 0x17cc02b867f0d12)) (q (w 0xec06e40e180c6 0x1a3c4a2865881bb 0x4f42e887e303e2 0x95434980dd0d0a) (w 0x38433d82a7059a 0x15c34a819d0182 0x1040ad80630be6 0xd9c2ce86828183)))) (q (q (q (w 0x1a4c255808b0d2a 0x174402080571702 0x17cc09f867b027a 0x132c54f40dd80c6) (w 0x1a2c094812b09f6 0x15442ce87671532 0x12ac0458695033a 0x15c0208b810d26)) (q (w 0x4f42e882030d1e 0x18c2f9813f0cf6 0x1a0c34280dd00b2 0x3763c384b480b3) (w 0x19fc34484ab16ee 0x15c0208b81033a 0x2b3409540e180b2 0x258457987f7081a))) (q (q (w 0x88c060867f014e 0x10402b8a83045a 0x1f144fb80dc814f 0x109c0538903148a) (w 0x3840588b331426 0x2e04541822b04a2 0x67433f8689054e 0x57c0ad806300ae)) (q (w 0x1a0c2a880590082 0x51c06e40a78d2a 0x4ec2e889e716ee 0x1a2405380c18cf6) (w 0x17cc02b819d0cfe 0x1a0c2a8805900c6 0x1a2406040a78d2a 0x17cc02b819d0cfe))))))) (q (q (q (q (q (q (w 0x1a0c2a8805900c6 0x10405388510d2a 0x15e4f584448083 0x284c214837713ed) (w 0x1a24569405780ae 0x111202cc32f0cfe 0x82202cc059065e 0x132c1e7804304ea)) (q (w 0xfb41b88a6e8087 0xd8c2db804311da 0x1640cd87870f12 0x214021c67f0d12) (w 0x64c06d868e80b3 0x1a2433f82b9088a 0x14aa021c04300b2 0x20aa02cc78907de))) (q (q (w 0x24c5c54063898a 0x29e433808e810b 0x52060c76b0d8d 0x11fc13440db826a) (w 0x38648f870281bb 0x3b208ac3670765 0x1f42003c0070062 0xc60d28b5f1402)) (q (w 0x1c5c301813d0bbd 0x46e0668ab281db 0x1aea092c13f14b5 0x4960858125110a) (w 0x176c30f812f0bfd 0x1dd409b8622828f 0x661ca801882fb 0xec34280410949)))) (q (q (q (w 0x6943fb403b8d2a 0x1cc5758646830b 0x21e4342406d80da 0x191c0a087d080e7) (w 0x92419e4189802a 0x265c116833e831f 0x64e0f781e910b6 0x23a0cec4cd1329)) (q (w 0x73c0ce41cd8972 0x7963218b0a833b 0x12440cec281033a 0x212447f86c883d3) (w 0x7b637f872a83d7 0x5740b180171355 0x57429c41fd82c2 0x1cd210ec16102c6))) (q (q (w 0x117c3d3422b8522 0x270c395422d88c2 0x195c2c78727045a 0xbdc231845d05ea) (w 0x5840b1815d043a 0x90610e808e845b 0x12dc25d87a70e55 0x1e9a128c46108be)) (q (w 0x9a6230845f098e 0xa0633a84031691 0xa0439885230481 0x148c11642418d12) (w 0x8b634482810e62 0x902140c3f113e1 0x9444734241933e 0x8ac49f42b58482))))) (q (q (q (q (w 0x6743dc86a501de 0x58c57382b5045a 0x28dc4cf868902c2 0x117422f82510e4a) (w 0x67612084b702ba 0x7d418381410bbd 0x132426f842d06ce 0x1c5c573846108be)) (q (w 0x5840ae8657033a 0x8120cec70702c6 0x117c26f842d0702 0x6740b0815d08c2) (w 0xfdc33a419d898e 0x148c37a87311692 0x1c9a115c6890a5e 0x267c10e81cd839a))) (q (q (w 0x676115819d0e56 0x1bd210ec4b90e4d 0x1a24297852d11ce 0x5744d5847b0457) (w 0x123a116c16302c2 0x1c9c11684b903da 0x6720f6c58f033a 0x2b8a116c58f0dfe)) (q (w 0xa8407d881d14e2 0x2ce40be80ed02da 0x80c03e8a37060e 0x137c216822d06ce) (w 0x1a24230845f08ba 0x10442c78437033a 0x57432b81ed0e0e 0x2e62116c16302c2)))) (q (q (q (w 0xf6436b80ed16ae 0xc8c5a4885d04ba 0x107c116872b1186 0x7b40cb87070e4e) (w 0x195c21b819d0a96 0x3b60b1816102ba 0x1cac10e899f011d 0x15b20aec22b03fa)) (q (w 0x2a9a076c15d01da 0x734395415d938a 0x1c5c0fe822b04d2 0x26da076c99f01da) (w 0x1dc41af416187be 0x1a5a030c0ed00c2 0x2a6a0b1c1eb1092 0x1f7a0cec2f3075a))) (q (q (w 0x23a0e6cb3b07be 0x73411f41eb84da 0xb1c10583c10ffe 0x211403e863f0a56) (w 0x10442c784cf0996 0x13c20e6c2ef0116 0x18442d987d3089e 0x7f6052851a83db)) (q (w 0xf8c22483ad0411 0x271210ec0ed05c2 0x169c104422b879a 0x1122116c0ed05c2) (w 0x112211fc09f14da 0x8b411f822d0792 0x8fe24b8710845b 0x126a120c3af1089)))))) (q (q (q (q (q (w 0xc2c30742518822 0xad6179839e84d3 0xae604f8ab50662 0xb1e2b6897304a1) (w 0x271408d42f584da 0xbde1e6858f045a 0x2ae43e78bd11279 0x27c170841117da)) (q (w 0xbdc4e283c9019e 0xae41e682f50b1e 0x1fdc29685b285eb 0x1bc4cc42f797da) (w 0xb8417a82f7063f 0xae41e480cf013e 0xad418f83308573 0xae604f82b90192))) (q (q (w 0xbd61b2802102e5 0xbec1e683c50115 0xd8217dc3930176 0x1fdc20f806f08da) (w 0x209c29786850d2a 0xbbc42184cb05f6 0xf34014808b073e 0xc7e15c822d013e)) (q (w 0xd94010806f029d 0x18f404f84cb05ea 0x1f3a17ac2b9063e 0x1f241ae8367060e) (w 0xc7c04f822d0c8e 0x15943e743238572 0x184413685bd0a12 0xc8c2c784c70382)))) (q (q (q (w 0x1f2455b814f0c8e 0x706116809f05c2 0x114a191c41103d5 0x1bc1b2832f8822) (w 0x1faa19ec2b9063e 0x1844788921038e 0x1c24295887504ea 0x1bc5e9826d067a)) (q (w 0xae418f822d05c2 0xebc0e6406185ea 0xd945e981cd873e 0x1840e08075019e) (w 0x8b404f83930176 0x18618f89e10572 0x132c51d84b70645 0x2ca414541c180c2))) (q (q (w 0x1bc3f083671536 0xd941ae80690242 0xbcc1d883ad0382 0x18413f8221019e) (w 0x8b404f82b9063e 0x9ec1d8819c80c3 0x1a40908a6b165e 0x554116864700c2)) (q (w 0x27c170815702a6 0x3d43e7412181da 0x2c2c03e84c30f92 0x5ca0cec411013e) (w 0x22c0a78393064a 0x6742d988990176 0x67604f814f1616 0x12c2d9827507a1))))) (q (q (q (q (w 0x674294852f0a5a 0x10404f8b0b029e 0x1c020cec0ed00c2 0x6760ce80750052) (w 0x7060ce822b1569 0x14bc0ce82fb1389 0x1040e080c90116 0x54c487419d80c2)) (q (w 0x324067811b14d6 0xcc4176833b056a 0xb841ac8129008e 0x674030822d013e) (w 0x210c177839e8383 0x8ae04f83cd0052 0x48455b8a6b0659 0x18fc2c7806105c2))) (q (q (w 0x1f84034819d0996 0x1bc116809f0042 0x132c0e0822b06be 0x9043b84121833a) (w 0x70607682e106f6 0x1c6457e856b0289 0x3bc36987150e36 0xe4c219823e828b)) (q (w 0x4cc5e4826d0822 0x51459881c1025a 0x516092826d0822 0x294449081c11661) (w 0x2ec06480cf028a 0x132c25b8041045a 0x1044267807d098e 0x18409083530252)))) (q (q (q (w 0x73203ec9e1033a 0x516263839304fe 0x55c0f681c1062d 0x1da408d8a6b05ee) (w 0x9b403e80f901f6 0x4a44f08145019e 0x131c31f812106a6 0x1040ce858f0996)) (q (w 0xe4c04f822d00c2 0x1842030c0bb05c2 0x1dba03ec5b30622 0x27e07683cb07d6) (w 0x279a090c63f0391 0x275c17e414581da 0x70607682f8833b 0x23b20e6c0ed0411))) (q (q (w 0x3b432441ed81da 0x8ae076876e8413 0x27ca116c0ed1225 0x3b4008423f81da) (w 0x90607683f28023 0x1d5a13dc0ed1201 0x3b4202427f81da 0xae607689f4856b)) (q (w 0x18d2176c0ed11d5 0x3b445d42f581da 0xbe6076890885ef 0x2e8a17dc0ed138d) (w 0x3b41aa42fd81da 0x36076800c8623 0x143218bc0ed1589 0x3b44fb431f81da)))))))) (q (q (q (q (q (q (q (w 0xcb60768400864b 0x2862151c0ed0545 0x3b43b8433181da 0xd060768afe867b) (w 0x103a1a2c0ed07a1 0x3b423c435381da 0xd66076840a86ab 0xcfa1adc0ed0a6d)) (q (w 0x3b4537433f81da 0xd8e07683e286bb 0x18c21b2c0ed0d01 0x3b4335437181da) (w 0x2f607680bc86eb 0xa6a1bbc0ed0881 0x3b402b429b81da 0x1e076800680af))) (q (q (w 0x29a076c0ed0325 0x24c0a8869d03e6 0x29a0c9c6a10d0a 0x29e342809302a2) (w 0x214416788191655 0xb121bdc0a70992 0x18e41bd43838126 0x1a7435080a70992)) (q (w 0x122c0ba40a78326 0x29c168437b920a 0x23440d040a78326 0x2584310419383a6) (w 0x1c8c21f82cb0c8e 0x1a8429483dd0e06 0x1a14297808b08ae 0x74e342843d0952)))) (q (q (q (w 0x1a82053c301014d 0x12e40478151002e 0x74c37980a70e3a 0x156c36740178e36) (w 0xb6416d8914814f 0x148c107838d0dd6 0x73c1808b2482a3 0x54437388c5041e)) (q (w 0x26fc2478aa482a3 0x1a6446d82db05ae 0x1b9c24c86d283a7 0x754027837b06fa) (w 0xb6416a8079101a 0x13e34c809303e6 0x83e4d280611741 0x1261bb80cd0091))) (q (q (w 0x1314210804f0d96 0x13e0a881d303e6 0x23e40a8c241041d 0x14bc37386cb0483) (w 0x23c165c2d30a46 0x123c053804f0566 0x7a4159c1971546 0x18c1ad42d38372)) (q (w 0xf7c3694063898a 0xf644cb87af0dce 0x129c03186cb077e 0x123c27585090722) (w 0xb5415981cf05a6 0xb2c05382d905b6 0x74c03c8a0e80c7 0x29e16584b100c6))))) (q (q (q (q (w 0xdf43e6830b0bf1 0x25a40ec81f50192 0xc241ee804906ee 0x18c0e980a70d96) (w 0x13e36e804f0d66 0x1b7425f852d03d5 0x13e208804f0db2 0x1b8416d82d71285)) (q (w 0x13e36e86eb009e 0x83a031c55f011d 0x7bc0ea40a787de 0x13e027867c83a7) (w 0x7ae107827f0fb5 0xc2410783e70455 0x5bc0e941ef8996 0x3343e741d3899a))) (q (q (w 0xe3423a422b819e 0x1ad40a085d68567 0x24e40f642cb8daa 0x4bc3918b8d088a) (w 0xb4e376862f0266 0x4ec115805f1719 0x3ec36481270252 0x1dec2a586ed16c2)) (q (w 0x10ac03d8b8c8457 0x8ac31782d3025e 0x4c6098828e8457 0x3d2147c411011d) (w 0x65c4b940f58822 0xb560f886c285a7 0xa3a14ec3670539 0x89c37d42d78986)))) (q (q (q (w 0x128a16cc52f0926 0x104415642db8822 0xaf620882bc855b 0x2182185c2490749) (w 0x924098437b8c86 0xb6629482d88263 0xb6420880630e19 0x23a031c37b0d1e)) (q (w 0x23e208837b119e 0x120c37d852f0d1d 0x18e04780630d56 0x86a047c4110499) (w 0x1044161421b8822 0x8f6208823c849b 0x24ea161c41110e1 0x13c22d42d98822))) (q (q (w 0xe2e20889c286f7 0xcca1c7c4111155 0x10443b343338822 0x7e208801e8723) (w 0xe821cbc4110b3d 0x13c11a439f8822 0xe8620883b8846b 0x10721d2c4110835)) (q (w 0x104432743ad8822 0xb6208802c875f 0x5aa1d9c4110861 0x13c103416b8822) (w 0x1f6208807c809f 0x10e2103c41108e9 0x104423b43b78822 0xeee20884d68773)))))) (q (q (q (q (q (w 0xaca1dfc41108d5 0x115c1d642b38822 0xb4e1698875119e 0xffa1d6c1350c51) (w 0x10dc24e43c1832e 0xf1e0cb89b0878b 0x18fa1e4c4bf076d 0xdf41ba43cb94a6)) (q (w 0xf36265845086eb 0x5d21e7cb1f051d 0x254c074417582b2 0xf461d583b101ce) (w 0xf8e41d85cd15e1 0x1b043548b890e89 0xa3a1f5c7470d1a 0x2edc34a43f38ef6))) (q (q (w 0xfe659386150cf2 0xeda06ec0dd09c9 0xd5422343b7871a 0xa841b2828887ff) (w 0x52144c0fb1346 0x214417d416582ca 0x2be0578b0a85f7 0x2cc403c8643175a)) (q (w 0x7d416a436581a6 0x256c0138b0a85ab 0x186432187590803 0x1002202c13f0266) (w 0xd942028643175a 0xb5425c875e86cb 0x12dc03381d503e2 0x1ee407d8abe85ab)))) (q (q (q (w 0xb5459884b700f2 0x34c21b813f06ca 0x96e12d833e85ab 0x214412d88f304cd) (w 0x34c1018bb1145e 0x44c044425b90c2 0x28540348a590702 0x80e12d875b0406)) (q (w 0xb5424781330c4e 0xb5424780d30ebe 0xb5424785e3086e 0x206c30840d3827a) (w 0x123c5d680d30c0e 0x96c572860684b7 0x1da12dc0d3091e 0x4ac58580fb004e))) (q (q (w 0x96c03c86430f72 0x1e44684027975a 0x1de25b85e3091e 0x4dc313880d091d) (w 0x7e416781a900ee 0x2cc405f825302fa 0x5843b94077804e 0x30c0648b2d0116)) (q (w 0x266c44e862d0176 0x586598862515ca 0x8bc0b081370bc5 0x7e4261817d0462) (w 0xb441668491091e 0x160405f8077109e 0x178a03bc0271662 0x2fe03b85e50972))))) (q (q (q (q (w 0x4dc0b0ca890c51 0x9e0138077017e 0x1de5d68ae503c9 0x2b9400a80c30875) (w 0x34c08589cf175a 0x1f4205fc437004e 0x6a64978ae50876 0x31c0618bad0fa1)) (q (w 0x273c05f81410352 0x34c21b80270216 0x11f40e587d8817f 0x24437141a982e6) (w 0x6a20f2c4b90397 0x132c0a582dd029e 0x124426183b68353 0x68a0fcc1a90b66))) (q (q (w 0x9f40df425b832e 0x68c170805d0252 0x52c0fc825b029e 0x16cc24887f70576) (w 0xb120d1c18d0352 0x52a0d4c7d31796 0xd220a5c1a31592 0x19fa0bac1a102ea)) (q (w 0x4c0a541a38a5a 0x2944069828e83f3 0xa2430f425b8082 0x152c115877b0aa2) (w 0x6a2115c13304b6 0x2eb40d28b571402 0x5453588c08353 0x8f40b3804c84b7)))) (q (q (q (w 0x9f63d18490809b 0x195c44c80a5140d 0x7dc57d8b9b1632 0xfa417e42c583e2) (w 0xb140dd83a30242 0x6cc0898888858b 0xb1416882cf0642 0x3340178b9d077e)) (q (w 0x28044ad812900c2 0x44e135877b00d2 0x2cc40d28bad04b5 0x2f243ea861684b7) (w 0x1a450081130252 0x4f4069804104b6 0xee2089c22b0266 0x1c14535413d8a52))) (q (q (w 0x4b4598422b8256 0x4f4020412d886e 0x2eb403a8164827b 0x4b40d282370456) (w 0x36430041138226 0x5960d284a0825b 0x2eb408d88c10c8d 0x191a08dc113034a)) (q (w 0x9ac2418afd109a 0x194438d422b9402 0x1c8c35080e10c42 0x177400b84910456) (w 0x4b408d8621025e 0x1a404a40e18226 0x51416f87ba8237 0x1ea08dc0e10236))))))) (q (w 0x38408d8a5901f6 0x46c5d787ba8237 0x4bc30b411b81c2 0x1e344e241458ba6) (w 0x4bc47e86248457 0xef425b84c30456 0x8ae023803f01f2 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14362820694),(3,65289115477105685801607303),(6,71938207521027039251513483),(8,98967590600851),(10,657604719695413264),(11,123158255755360),(12,807172573168957124943756845128),(13,10268778631),(14,1121520014421336178),(15,302093037066712476841127903264),(17,8781686103768810471592),(18,1013428126544494616),(19,869273900369584161),(22,2535603291075452371180973009010735),(23,106115355795602),(24,968379483538202688),(28,132506252443793),(29,14563565622),(32,442401),(33,15100780598),(36,1040449723235164294),(37,14362001441),(38,70126220901749340775047190),(39,14315123814493904920648),(43,123709488119965),(44,126458938466423),(45,534852967607865303783185719431),(48,1728663),(49,16107331696),(50,127007552839815),(54,8265006132367400755233),(56,788195359691563040),(57,1008856350216077344),(59,11745337497),(61,15100772497),(62,1035908187906162803),(63,127005338443921),(64,75264487676546081145290905),(65,114910240563337),(66,1117025211222253623),(69,1753174),(71,544971293066715168),(72,16175079619),(73,132499137585207),(74,102265051529354),(76,8892402623947396882577),(77,1008889883777048600),(79,8781627578412654846094),(82,126451823632439),(83,136904701649111),(84,75264524642091272980537458),(87,788221753809813642),(88,869294244422115472),(91,8117522241875204046988),(92,995394484165582994),(94,75264524642104469267742834),(95,79172287078433),(96,9150593972439249518625),(101,1121520015294005401),(105,61029405171737),(106,14362271850),(107,9150454357554413928600),(108,123709487775768),(109,44131105699797613446176797),(110,596759037696458597663236620344),(112,1008924526984232993),(113,65591900392890994256912524),(115,959382729375531144),(117,4612194960922563051549),(118,9187564043225642967215),(121,63229100089403),(122,68727396483163),(126,309521886154502435021900972058),(127,8855139752660340957216),(131,72846267147482891495686320),(132,9187559536327816569045),(133,1008911879848075288),(134,9187564043224099496110),(136,68010047157495888950247560),(137,968380032958079009),(138,941305654273114137),(140,5755794011002688102429),(141,968380032958472225),(142,64878568890427),(144,1099004767009914994),(145,1013429227599626264),(146,1008911880117485601),(150,118207701319704),(152,292766415063326745),(158,7718420513),(161,16174760051),(162,6862891436130552782873),(163,702645114417922081),(164,873790146729820294),(165,94018043199622),(166,873796743799586950),(167,124804368777350),(168,1121523315238338754),(169,873791246241448070),(170,873793445264703622),(171,873797843311214726),(174,15973531823),(176,131951865225244),(177,105565599793213),(178,1008924524568256608),(180,132506252296334),(181,131953878548538),(185,8781690634857772073094),(186,589328978797445871402046537862),(187,5276277770666656522257),(188,108863396364426),(190,54408008319310177917214753),(194,968360240809558070),(195,9187564044323611082927),(196,67706930105748257946779681),(197,1261703),(199,2398324453402418028561),(200,1117027411990945976),(201,71938207548049187241312394),(203,16845856882),(204,4612235507614672707613),(205,7919747126),(206,477434892922847264),(207,95669055742090),(208,102266125508746),(209,13087203431),(210,14429692051),(211,15973433459),(212,968360241279189102),(213,16846266539),(219,1080969473349263407),(221,136905640812658),(222,134704470073458),(223,1126024165750882418),(224,116561924391106),(225,75869282744861207026852011),(226,1126034062429536370),(227,4612194978517701885969),(228,1099002567986659442),(229,15101091952),(230,123709286916290),(231,1859699),(232,1035949424625729650),(233,1085494515534733454),(237,65591900248762061748813964),(242,123708145262699),(243,9187564043226246914162),(244,127006143307822),(245,1040453024387514562),(246,1013429227600052418),(247,127008694263950),(252,107213860454534),(254,126456320417847),(256,8892168412026620747834),(257,7121226925108443865113),(259,136347630067822),(260,1085491219483205826),(262,8781492448434473623694),(263,15503917271),(264,35967941457989171128123424),(265,138005152817266),(266,134705409843314),(267,1071978221309370566),(268,9187564047073933918377),(269,35737886392352),(270,123709555368089),(271,98968060182643),(272,116562393710707),(274,53332220182560),(275,118761685409906),(277,532361068081511939689748373529),(278,1121520016837673154),(281,9150422798818159280241),(282,15052993577442018517068),(284,10335993991),(285,53332488683552),(286,531455546046595094),(287,1121528813870358736),(288,1121528813870309570),(290,16108011631),(294,35738154827808),(295,14429667463),(296,131956831371382),(303,1121523315305160857),(306,117657945882763),(308,5608368680499316916256),(310,123),(311,864744460675186720),(312,549472143847866410),(313,1116978473857392668),(314,118211795902578),(315,6789199049178161004692),(316,126456387985547),(317,1085491220020125890),(318,106115221299246),(319,121510599205058),(320,123709488251033),(322,118211661160562),(323,9224218816401005461676),(324,137451907014813),(325,53332488618016),(327,8188248174),(330,702645114417717281),(333,995414828620406935),(334,114905475416152),(335,16845848691),(337,106115490021547),(338,1121523863517569138),(341,136905641074802),(342,292766964819165209),(344,5050916748228279694518374927654944),(345,16643940462),(346,1121515617918664857),(347,15973441650),(348,1071974918881656967),(349,463901001343385614),(350,67077591982135),(351,9187564043225643262066),(352,9187564043226247241842),(353,562985691307573277),(355,16778215542),(357,1008913531800780833),(361,1080982120619196528),(363,67078128984111),(364,68727597850734),(365,131953073274998),(370,846763051541749900),(371,9224493557421235150962),(374,127008022642830),(376,136903225057395),(378,1013426478418247825),(379,132505379938498),(380,121510599155912),(381,8781519470582597779624),(383,7379494858986439647366),(384,132504104689839),(385,16643973226),(386,44131105699797613446176793),(387,563003285842821152),(389,292764215503167505),(392,8302003222001168334962),(394,9187564043225575850098),(395,8302030247998388715677),(396,16174882958),(397,1121528813870252208),(398,8855446081008154804368),(399,1071978221913374862),(401,966766),(402,1013428127618662594),(403,1121523313761656947),(405,6826088037025628405894),(406,123708078497937),(407,16040018038),(408,98967926169768),(409,63229099958319),(410,130855642644622),(412,16107036762),(414,116562259886225),(415,9187564043223227007144),(416,98967590600871),(417,74961739721824905826025586),(418,8781690634858913235118),(420,8781487944834846146698),(421,118207097659507),(422,14429511795),(423,1076484020496949458),(425,72846562326917117671702722),(426,1071980421205065870),(428,75264524642107217510154355),(429,8781690634858912923816),(430,1013424278791012509),(433,123709823664281),(440,1121528813467697346),(442,9187491980133980053698),(443,127008022847638),(444,1121528813870399654),(445,36272091640008665385730100),(449,1085434587788042295),(450,9187491977385200500881),(452,9187564043225642999922),(453,68727396507755),(454,1007731),(455,544983387358937113),(456,67078330392679),(459,549505682912428097),(460,75264487744115471537471603),(462,58639802117304089165480050),(463,63229301317719),(464,68727396458543),(465,1121515067424546930),(466,67078129066031),(467,136352327991353),(470,8855139778499468075025),(471,554655172902065276642346336304),(473,67078129016879),(474,136355885293748),(476,7919788142),(477,7718420567),(479,67077927714871),(480,1017931725836279922),(481,544988887400505376),(482,83569393803297),(483,127006143799410),(484,67077927690343),(485,1085492317719527601),(486,9187564043226314047631),(487,126452025442351),(488,64383085321282157165019270),(493,9224214303453918412915),(494,14429839495),(497,72846562178273588138049675),(501,1116998273187266592),(505,12483215470),(508,6862891424035656556570),(509,119311172780147),(511,130856984903822),(515,74962293218733705947341000),(516,1008925627905581208),(521,549489738181656602),(522,8523418198480667705458),(523,4501523517975896342554),(533,15034196124),(535,968391028141899890),(538,517963990832963654),(545,9187564043224099520687),(554,15033663581),(555,14429937839),(556,486447590205251631),(563,8486367028263747321903),(564,8855121781696299016225),(566,114905475416096),(568,96217804750987),(576,108863396601998),(577,14429937811),(580,132506655137993),(582,136902151110809),(583,11677851755),(584,1425454),(585,119304998051895),(586,1117020816129401000),(591,15101141148),(594,977349845126135840),(599,8855306451275415355536),(617,309521584070648515997811310680),(618,309521886228307428464094838833),(620,436899197137412125),(631,563013731606028348),(637,127007552815239),(647,621521163913794005111881080892),(648,1035924132972314758),(653,126456320417850),(661,15436791927),(665,37783396511001936975593504),(666,1085498367650955467),(676,8523373161384680743014),(682,12483256435),(694,2048241),(700,37783101309056312618262587),(701,544971292731113504),(705,14497276039),(716,1121528813870391469),(725,15089887040847405711394),(727,3187015),(728,11745312907),(729,1035908187906162790),(730,9150593984536695742522),(734,1080944184179867760),(735,702641815480746012),(739,1116972981198831736),(740,7932942210597533524001),(743,86322065752118),(759,684627416971264024),(776,80273610948714),(796,1071958978312134825),(797,644071375254192175),(799,1884387),(800,1008885488482263073),(801,1433747),(803,1008886590141939808),(806,132506252296327),(810,463901001410535438),(815,968379483135492160),(816,1121528814205984944),(822,4464621008333423632416),(846,123157785567328),(849,134705275666588),(875,563003285842886688),(896,130855172423818),(900,15436013658),(938,106115489980561),(940,106114617319563),(943,1008911879848673313),(950,8892402623948336414896),(955,1080949679992873053),(957,1523835),(958,71939572733224073483600006),(961,1121528813870399662),(964,16644882551),(965,1116971876787626000),(966,896295497529737232),(968,130856984879302),(972,16711950537),(975,8855446079355061403737),(981,102814136188982),(983,16175079640),(984,14429659278),(985,14429667481),(986,563003285641371677),(988,1433754),(989,15101149329),(990,1013428123927216264),(993,562985691509030944),(996,80273610948698),(997,136904701403248),(998,1008889889078911009),(999,80273610948732),(1000,864771402066083904),(1001,837749804301860922),(1002,837755852756664378),(1003,869296995013394588),(1004,15973507214),(1005,127008023118026),(1010,12550643862),(1013,15436054647),(1015,657605269786771562),(1017,707145415577878634),(1018,117660630048832),(1019,80273610948662),(1023,1117015867252219958),(1025,1117015865775882297),(1026,1261707),(1027,1532043),(1031,563016481593065532),(1034,1008923974476578905),(1037,10537345171),(1038,12550611091),(1039,15436013674),(1040,102814740168794),(1042,14430003350),(1046,11745312918),(1047,136352327721024),(1048,136354475204704),(1051,37783433386475137605541914),(1055,15101173935),(1057,1035945575462789254),(1058,9187577558973267247304),(1064,12953493680),(1065,136905372786883),(1067,118211795427475),(1069,1121528813870317752),(1071,14497112150),(1072,16107552879),(1073,702630265709109302),(1074,123152752181295),(1075,123156980162656),(1079,5608490317826732245016),(1082,131956831346800),(1083,127008761372838),(1085,9261233907786281304210),(1087,7084382987553988771984),(1088,118761685803158),(1093,1121528812326477993),(1099,130304208887976),(1100,1040455773166354566),(1101,55617118538808251510825103),(1102,55616786497414924738887814),(1103,1116998267818156087),(1104,130857387450542),(1106,563012083009683516),(1108,1008911879848984609),(1110,869298093518168209),(1111,107212048482320),(1113,1116976274834137143),(1114,702640713217089569),(1119,1013429227600052344),(1120,1228935),(1121,4612235521361185693788),(1122,132506654875817),(1123,1071968874788929674),(1126,1116999922856960055),(1128,1071962825931726990),(1132,16174882951),(1135,4169256924873861890073),(1140,136903694753961),(1147,15973613763),(1150,127008023068814),(1153,74962256122560483270262928),(1154,1121528814339752105),(1163,1121528813870252205),(1164,1761415),(1168,126458870554720),(1172,118210050629785),(1173,123709488234649),(1179,118211594494102),(1184,9150670551779152240813),(1192,130855843618955),(1196,8265006138415116664865),(1197,1228945),(1200,11745337483),(1201,72844901764127625510502540),(1202,10335993995),(1204,13960265903),(1207,9224214307853307166858),(1209,2048231),(1210,4612231017210325770269),(1214,1117024661869035577),(1215,8855473106449846951968),(1218,8855446047466539458593),(1219,9150657040980672905368),(1220,1121523863517593781),(1222,1121520017039089872),(1224,9187550532427432263849),(1225,977349845126438944),(1227,1121530463808970968),(1229,1121530463808970936),(1235,1121528814205984976),(1236,707150363447312490),(1238,16779190503),(1240,16779108527),(1245,563003285104230429),(1250,15973531787),(1252,98967590600794),(1253,130855844020422),(1255,1008911880117420065),(1256,1085498367650955468),(1257,1085474174569488529),(1259,7114334301),(1268,8781519470032237764750),(1270,118207634554904),(1271,8781591540269250101386),(1272,118761685926041),(1279,130855843750027),(1280,14429593735),(1281,102265051373596),(1282,1085498367650832557),(1283,563014832191529019),(1293,797193762584780814),(1294,1949819),(1297,1040450275608019079),(1305,864774697379110967),(1306,9150670557827942441133),(1307,8781695141208057561256),(1308,481918149437308975),(1309,15436013683),(1320,16643973175),(1322,102266997989527),(1324,1261713),(1328,127558852821207),(1329,8781686126311416398026),(1330,132502896590993),(1332,130857320177834),(1337,102814740168758),(1338,15101296785),(1339,106114684625049),(1340,106114214731921),(1342,106115020071065),(1343,837722862910914592),(1347,869298643206905910),(1350,74960485050447180499214368),(1351,10268844167),(1361,16779190447),(1363,13288988810),(1367,102264246067216),(1370,117657945956491),(1371,873796744135131270),(1373,8486340039654755123334),(1375,8781487944834846253198),(1379,71938244391981243870298246),(1380,1597615),(1383,11745304711),(1384,15503851655),(1390,14497276099),(1394,1253511),(1402,864793943195304000),(1409,4612194984015260254237),(1411,4612194984015663161404),(1412,4612194984015327404061),(1413,96217066455174),(1414,7121285483450149871763),(1418,851249057170874460),(1419,136904298914000),(1420,98967590600810),(1423,15435948079),(1425,136905372475561),(1428,8264843986837359870045),(1434,869296444452053111),(1447,4612194960923368480800),(1451,12550643857),(1455,10537279627),(1460,562985691509096480),(1471,12483256374),(1473,16644014199),(1476,4612230989720387510304),(1477,136351925067834),(1480,8855301930079440609313),(1483,126454038716440),(1485,869293696008462448),(1487,869295894763380881),(1491,102262903267371),(1494,1286283),(1497,10537320587),(1498,9150598488137800417432),(1505,6862751798705594515488),(1508,102814740168732),(1511,1116995522328051832),(1513,132504708759694)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577738 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x111414783ef14a1 0x96e528828e846f 0x7440e6829b0891 0x157c1df823703d6) (w 0x51c09581450456 0x10407c803f008e 0x3c08d8113025a 0x11e070800b005e)) (q (w 0x2de1f38317016d 0x15a023c0471009 0xc920a2c4bd0396 0x17943c6837d0f22) (w 0x72c0a28627025e 0x12dc25e848f0986 0x12520a2c1b9077a 0xd4c17c81ff0fb6))) (q (q (w 0x9ec3b683ed07de 0x7ae1be87af098e 0x7fe2f2812f0c51 0x1f6c2f483910bc1) (w 0x1124557833707de 0x286a115c325088e 0x2542f080d700ba 0xf9c222820f0212)) (q (w 0x35e0f5822b039a 0x83c04a863b0c49 0x189204ac1cd07ce 0xfbc3ed862d0722) (w 0x111c2248a03066e 0x4bc0ef8095064a 0x1040f581ff01ae 0x46c0708113025a)))) (q (q (q (w 0x4bc30d4047808e 0x44c09680470bae 0xb6437640478236 0xd0c0c881c8812b) (w 0x2b741f788bf012a 0xb8c17082eb05d2 0x25607081a5005e 0x15a06bca5107e5)) (q (w 0x4b40a28047012a 0x11e08d80e10226 0x2562f5812f0c5d 0x12f4020852301e9) (w 0xa8404a81ff028e 0x11c0dc85311206 0x11e089812d0236 0x11c04ac09103d5))) (q (q (w 0x4bc2f4404781c2 0xdd422440f58c5a 0x4b407a83ef088a 0x11c070811b0226) (w 0x217a07ac0e100ae 0x11c07a82e9117e 0x1242023c0e1077a 0x42602380f59592)) (q (w 0x44e03c8abb0f71 0x124422b820f1232 0x20fc0f6411b808e 0x11c24881090236) (w 0x65c017404781c2 0xd3c06281d10b22 0xc440e6820f043a 0x3161f88449088a))))) (q (q (q (q (w 0x27e176809f041d 0x96407281830591 0x29dc12c827681c3 0x1ec2084c0970022) (w 0x324460411b80d2 0xb34087889c825b 0x51459a828e828b 0x2724013817d0aa2)) (q (w 0x4243e781530c8e 0x3143d987b1007e 0x4b406488250236 0x105409040c5808e) (w 0x1f5c1fb83b50686 0x206c14280a1044e 0x4b406281550906 0x10bc3d987b1007e))) (q (q (w 0x28602380c9104a 0x3941fa801b05fd 0x2144166822f01d2 0x94c0ad80c90f62) (w 0x286050801b808e 0x206c04b82af01c1 0x3240ac81530906 0x25e3d987b1007e)) (q (w 0x16cc5e7833f0101 0x12442118655101e 0x16fc15784571042 0x2063e7828d0f66) (w 0x2040a2810f1135 0xfc02e8825012e 0x6b408481d90f62 0x1ecc06482cd05a2)))) (q (q (q (w 0xd5c1a883468103 0x1ec40da81b3012f 0x6c04082590022 0x7041eb80410142) (w 0x32449b882510ae 0x1ecc05182810856 0x25a062c0471036 0x31416781b1035e)) (q (w 0x24dc1eb81c10856 0x4405188570502 0x9643d987b11036 0x104050801b0102) (w 0x4602380c9104a 0x21ec32a83090b65 0x41422b82870922 0x15a04bc0c9043e))) (q (q (w 0x9a02bc0c9104a 0xf6416c84d31736 0x107c209839307a6 0x25c3e480570c8e) (w 0x3bc02e82cf03b2 0x9742e387cf071a 0x104050801b0102 0x1ec401f801102aa)) (q (w 0x11c06488250f66 0xa042778646804f 0xbbc03483d080af 0x3243e480570442) (w 0x9c146850b007e 0x97400887cf0b8e 0x1ecc3d8803f0102 0x6c02080a1008e)))))) (q (q (q (q (q (w 0x441a587b08023 0x1c8a008c0470142 0x6e36485eb0282 0x9e1ea83fb07ad) (w 0xee2023c1fd051d 0x4bc30c40579476 0x1242040c2950baa 0x60419840978692)) (q (w 0x273a050c1d503ae 0x324095801100d2 0x83a062c011024a 0x59406240e187b2) (w 0x3241e2865e8213 0x4240628b5f0022 0xda084c0690256 0xde04380890306))) (q (q (w 0x4448c81a50311 0x4445480c91766 0x21ba043c0c50212 0x175c41282810276) (w 0xef4170800f0d6a 0x362084c9190022 0x14c05b40d98102 0x1f42029c3f101f2)) (q (w 0xfc40918053060a 0x4421481a50896 0x20409140539232 0x36205bc01107e2) (w 0x2dc22440d98022 0x2dc0298324816f 0x20c08840538212 0x27b41f887b30f62)))) (q (q (q (w 0x55c0a9813b004a 0x246400887d1002a 0x14c5d681a50212 0x4140518280804b) (w 0x3243d88127007e 0x96043802501b2 0x3a4019815704c5 0x27c41d880e70736)) (q (w 0xe1448c801105ea 0x112406483f11102 0x2994248403387e2 0x7b419d803680a7) (w 0x112416f891907da 0xdfc01980690f76 0xda041c025010e 0x11241f681ed00a2))) (q (q (w 0x17c00789191256 0x21c012808306fe 0xde1198752804b 0x14613a82ab0241) (w 0x1f945ab830513d9 0x9424188070fa2 0x36a041c9190022 0x20c2e485bf0066)) (q (w 0x246400888070fa2 0x314019c0250906 0x59409f80308107 0x20c494810b1152) (w 0x4600880250066 0x9644c80a50351 0x92019cb0b0405 0x27b4019814f1616))))) (q (q (q (q (w 0x28040d287d30fee 0x8f2012c95b16be 0x2ec4f6816d0492 0x124409580a50b66) (w 0x1fdc58580691132 0xc4500814f0fa6 0x2d5c0d28b5f004a 0xc61d4837a804b)) (q (w 0xce09380c30fe5 0xcc07c80f70c21 0xc344f74033951e 0x189a032c00300ca) (w 0x1d7c32081390066 0x1fba019c4370d82 0x29e458c40838042 0x21e01982a70552))) (q (q (w 0x22b402a8a7d1631 0x76a02ac033010e 0x26a2041c95b0106 0x20a003cb9f000e) (w 0x45c08f800704fe 0x1b7c5cf8b190166 0x1540198087115a 0x20e13f80e2800f)) (q (w 0x22402d803f0c21 0x47c20c8083053a 0xf7c02a86df022e 0x44025825d0e8a) (w 0x1c1298b1903ee 0x16e0198087115a 0x2d406f833d0119 0x94c58c81f700b6)))) (q (q (q (w 0x21c45686df000e 0xb92003c0550066 0x21c02a80070156 0x15606a828e800f) (w 0x181c008826d01a6 0x2fc1474007800e 0x354136800700b7 0x1d6416d40078022)) (q (w 0x178c00880d504da 0x1c3138033026e 0x4a4095803d12c6 0x4dc2f1803300be) (w 0x1c31381330c0e 0x1844061895a8067 0x4cc3038a8f0066 0x1c31381370bc6))) (q (q (w 0x1c4eb823a800f 0xf632184908067 0x17e03c80610255 0x151c47482311631) (w 0x2b940894083859a 0x1842043cb1f0922 0x1ecc511803f0146 0xfe3d880c913e2)) (q (w 0x123416681ad0105 0x1be41ef874504ba 0xcc04383d9007e 0x9ac3bd828f04d6) (w 0x207440386108107 0x20e04186a915ca 0x35418183f7007d 0xcaa01fc083103e))))))) (q (q (q (q (q (q (w 0x7cc22181c3079a 0x138444b80228107 0xa7c0c383150746 0x7cc4828aa30602) (w 0x942011c7450992 0x20541f28023041e 0x181c21b803307b2 0x1aa2011c26d007e)) (q (w 0x207c26682b700e2 0x1a3400380230a52 0xd140e784148047 0xce011820f07d2) (w 0x1244043cb1f0645 0xce019881f0046 0x45418d405580aa 0x2c7c3c1810d0796))) (q (q (w 0x1c50e805510c2 0xcc37c80230922 0xcba011c03f0c0e 0x9b401184cb103e) (w 0xf94003819c8047 0xfc30380230e8a 0x76406e40238e16 0xe5c1b3821b096e)) (q (w 0x1c00f8741044a 0xe3429480230d82 0xfe25c828e8067 0xab202ac3bb0115) (w 0x59c11e40898522 0x642d7804e811b 0x8ec11284350626 0x13e44584908033)))) (q (q (q (w 0x1742051c4bf0d19 0x12ec34540ab838e 0x12e43a340b38d1e 0x14ac14740b58e9a) (w 0x31615e804a816f 0xa44418841f0a65 0x35641786931706 0x206ccb690e45)) (q (w 0x52443b40db81c2 0x37e10b89ca81bb 0x3861ec820f0b69 0xf7c071c20f0001) (w 0x7e00f80e787b2 0x3a63e1857b0d29 0x1242047c163011d 0x12e43a540f7899a))) (q (q (w 0x92c01b40f98e8a 0x2e2405a410592fa 0x281c36140f981f2 0x42634b86c10d92) (w 0x2542051c0a30d15 0x1e24147410d85ee 0x131c2038168821f 0x1242088c37d0632)) (q (w 0x200c5b441139546 0x131410c80bc822b 0x6ec12b8544817b 0x46e51d828e822f) (w 0x2a208fc921051d 0x5c248412183ea 0x496011869c8247 0xb3206ec14f01b9))))) (q (q (q (q (w 0x219a096c25d150e 0x1ac18e4017802e 0x4be10788fd0fb6 0x4ce0308ab7037d) (w 0x1e0c0b880831545 0x902041c1cf06f2 0x44062413790a6 0x123c0038866818b)) (q (w 0x1e003871a8273 0x1c6a092c55d0249 0xf2434540238046 0x2ce059828e8277) (w 0x298a0a2c77b04a1 0x111c06f835506ae 0xdf426380950f5e 0x1ac0f88192812b))) (q (q (w 0x8a400640df899e 0x1ac06f87550c72 0x36248827d099e 0x1ae11d83c301b5) (w 0x1e432180af157d 0x114057c4cf0f72 0x11626787b914d2 0x27141eb80cd01b9)) (q (w 0x246444c84150756 0x36e265820f0612 0x54410782f30a92 0x14b429785290002) (w 0x8a06ec1fd14a2 0xbea06fc0af091e 0x1e40f988d103a6 0x254422a846c828f)))) (q (q (q (w 0x37c2478bad0b62 0xa3c25b80170046 0x38a00bc77b01ba 0x2ca06ec03b0a4e) (w 0x4b42f940b396fe 0x1ffc1f086151322 0x41ca801909b2 0x1a1c01d81cf041e)) (q (w 0x132c23286850cf2 0xdb414980308033 0x2294461806b06d2 0x1cc34a841f060e) (w 0x19e405980230032 0x1a3c3418b7f0d0a 0xee08c86148063 0x124401d8bad0309))) (q (q (w 0x19e42958919008a 0x57406d406b8d06 0x2aa039c4cb0612 0x173a006c1b9001a) (w 0x17440348a5900ca 0x34248803b038e 0xc403584cb0d2a 0x1a0c34286790d1e)) (q (w 0x246411387f6801b 0x2dfc051828e8063 0x1a0c4c980308077 0x4a4028810c8063) (w 0x2c037802f00cb 0x14ac3c486950062 0x1a14011813b0076 0x5c00684c716fe)))))) (q (q (q (q (q (w 0x1a0c06e80188017 0x2f200cc0170016 0xa2c1ec87ff06ce 0x1a5420f86850476) (w 0x34005801900e6 0x2e00b86850d06 0x2622006c06713d1 0x121c502833f04aa)) (q (w 0x217a00bc4c51646 0x1b8c01f852f0926 0x2c011869b024a 0xaec45086da8033) (w 0x124402e8023032a 0xb745648bd3098e 0x64005869b05be 0xc63bd80468033))) (q (q (w 0xdfc53a806906a9 0xfe0f884908077 0x62023c1fd0289 0x67a02ec047012a) (w 0x6e4102406b8372 0x19e03384908157 0x124203cc0790921 0x133c24840b382de)) (q (w 0x3760dc886081b7 0x12ba06fc1b910fd 0x6e451b40e38372 0x4662888490821b) (w 0x1242092c3dd0921 0x2b1c248412d954e 0x51651a84908277 0x22620a4c1b902e5)))) (q (q (q (w 0x2b3c248414f8372 0x56e106849082b3 0x12420aec82d0921 0x25a424841659362) (w 0x5be0dc878282db 0xe720b8c1b912dd 0x5e424841738372 0x5f63dc849082f3)) (q (w 0x12420c1c3c70921 0x6e41a2418591a2 0x6260dc835a830f 0x1242038c0710921) (w 0x274c248419194d2 0x65613c84908327 0x12420cec9610921 0x3b4248419f8902))) (q (q (w 0x6961bb849081db 0x124203fc07f0921 0x11c424841a988ae 0x1b60368490835b) (w 0x12420d7cabf0921 0x74c24840498092 0x6ce1f184908363 0x1242050c0a10921)) (q (w 0x17c248417582ea 0x1de03b849080bf 0x4e20a3c1470921 0x3424841398372) (w 0x2be0578490801b 0x1242097c12f0921 0x11424841218242 0x2400781f8808b))))) (q (q (q (q (w 0x12e008804a801f 0x8c02284c107e5 0x6d600c804b0a5e 0x3442881850681) (w 0x3dc03f803f00ce 0x14bc136812300b6 0x360da80190096 0xfe025852f07e5)) (q (w 0x3600c800d0272 0x3433f80410015 0x17414f89728017 0x6606180e4801b) (w 0x1cc02dc2bd0115 0x3602e826d001a 0x1a6c45781770dbd 0x243ec81cb01ea))) (q (q (w 0x174265803b001a 0x32a006c03f0016 0x1dec1df403b84ba 0x79c152833e807f) (w 0xd641b8405d890e 0x2314244805d00e7 0x7340de81c880bb 0x2544059834108e6)) (q (w 0x6bc0c2802f138a 0x5f401e805f015e 0x2c25b80dd00f2 0x3425b81a7048a) (w 0x94c0568018805f 0xc7c58c806f02ae 0x261c4a084c1006a 0x7ac3d78ad1088e)))) (q (q (q (w 0x12dc04c837d028e 0x25424488c5012a 0x66017800d0016 0xbc00c805d0129) (w 0x79436f40198016 0x2c0068019005f 0xa5c5818682801b 0x1a5402186150cf2)) (q (w 0x3400cc68d0d1e 0x2c04a803d8016 0x3c41fc814680bb 0xf42628b7f0d06) (w 0x2c021861500ba 0x4ea005c00d0cf2 0x56445a881b00da 0x3609f809b0326))) (q (q (w 0x3400780530595 0x3e40d89ce801b 0x1b540ac81930c8e 0xdf403c83fe807b) (w 0x1760ac85bc80a7 0xe6203fc4d50f85 0xfbc58b844505e2 0x26e3cf86d68133)) (q (w 0x1f52056cab50359 0x1f3a059c7b302b2 0x30e0ce81591036 0x3960a882df025d) (w 0xcfa091c41f0561 0xad442d825f04ae 0x14a4128412f90a6 0x4c4313413b8aaa)))))))) (q (q (q (q (q (q (q (w 0x1dc05641318c0e 0x1b400788a8815b 0x12e4360400f80ce 0x109403f40678d86) (w 0x4ec14f816480db 0x261403b8b9080ff 0x19c00384b90e3a 0x51e06e828e8277)) (q (w 0x1fe294855500fe 0x1e4184833501c9 0x2c1c34f40e581ee 0x78c12483ae81ef) (w 0x9405985d30bea 0x1a5c35080f702c6 0x1aa435586b10016 0x29c0b5852f0116))) (q (q (w 0x14bc28d8b8b0116 0x105410740b382d6 0x5661ec8bc281ef 0x83c1798415030d) (w 0x22c0a8c4cb02a2 0x1abc1c5852f0a36 0x1a6c03f86b10cda 0x1aac00586970d52)) (q (w 0x29c04540b38166 0x12c297816a82c7 0x2ec04681ae82cb 0x2ce0b280b2811b) (w 0x1720b2ca5104a1 0x1dec0b2405d833a 0x176031805c82cb 0x312031c3f7041d)))) (q (q (q (w 0x39c137416b8276 0x2c0bbc6bb0d8e 0xdc00f80d882fb 0xce200fca510ef6) (w 0x1d2c12d80e70dae 0x41400f874d0e3a 0x29443bd80b302fa 0xa3a00fc1650016)) (q (w 0x7c3bd800b0276 0x234094401f94a2 0x3e005800f0256 0x1dec5288147003d) (w 0x2c0338030803f 0x1c40058108806f 0x1fd4147408d8166 0x19c3bd808d0022))) (q (q (w 0x5443fa40d98016 0x1dec03f8037051e 0x2c03386b5003e 0x2d4147403781b2) (w 0x22430340678ef6 0xa44036406380c6 0x58405680ae80db 0x2cc25c806300da)) (q (w 0x11c01b801f0ef6 0x3f2031c3f300ce 0xa44314877701e2 0x1b403b809a80db) (w 0x18c3a080e50672 0x1dec059806707e6 0x1c40238037003e 0x1c41c540478166))))) (q (q (q (q (w 0x11c38e871b0e46 0x37401840478166 0x3741f94063808e 0x842036c04700cf) (w 0x11c01b81dd174e 0x2cc0ee87c300da 0x54201bc047006e 0x22c371801f00fe)) (q (w 0x18c01b828f0a5e 0x7e02380dd0ef6 0x1dec005814702d5 0x7e00f804b0a5e) (w 0x35a01bc19d015d 0x11e04680b301f2 0x28452a846f0391 0x4ac287805f0d46))) (q (q (w 0x164400e84030196 0x3f4098401d80f2 0x5840788423003a 0xbc01b82910672) (w 0xfcc25b8245016a 0x1fc3bd808d0166 0x2cc038801f008e 0x11e1d986c0803b)) (q (w 0x294200ec0670039 0x7429780a502c6 0x189a00ec01f0166 0x7202fc5e3026a) (w 0xeb2031c77b018a 0x12e423485e500ba 0x18c01b807b00be 0x7600e801f01b2)))) (q (q (q (w 0x7600e80dd00c5 0x7e03c81af02b9 0x30201bc1e10f85 0x92c45988cd0326) (w 0x2c7c022400f801e 0x2c00740318062 0x740428031098a 0x2c1c18696801f)) (q (w 0x3b2022c77b003a 0x1ac4350831502b2 0xfcc29780930116 0xfc00e80d70062) (w 0x674006803c80bb 0x17409087cd139e 0xc4262800b007e 0x3602280d7003a))) (q (q (w 0x60410a89f104c1 0xc5442d89970712 0x22c35886a102b2 0x2c1f9852f0126) (w 0x74006816f039e 0x2a201ec0d70062 0x50408b85d30402 0x121c00586a112b2)) (q (w 0x340b781cf008a 0xf406b8031003a 0xe1c097810a80bb 0x1c8c00d813f03f6) (w 0x269c33081d9005a 0x1c02e8459094e 0x340b7844d007a 0xc43bd801d0016)))))) (q (q (q (q (q (w 0x16a003c04501ae 0xb04104823f131a 0x13443e5877b007e 0x1c00e803101ae) (w 0x2fc0c985f6800f 0x3c35a86bb01a6 0x5dc018400d8272 0x38453f400f8016)) (q (w 0x9a200dc0310d42 0x494024809f03b2 0x30c047402d80f2 0x2ad404b403d8016) (w 0x183c1c78167003e 0x1e4016808b007a 0x7401884c50ea6 0x1374026401f801e))) (q (q (w 0x27c05d816d074e 0x69418481250092 0xb62c084c500f2 0x16aa01ec36b1375) (w 0xf43da8235006e 0x9cc3c5872f0ca6 0x2da41258243048e 0x2a3407a80770326)) (q (w 0x6c00f802d0116 0x740188007001e 0x6c00f81150016 0xfaa007c00b001e) (w 0x1c007801b8982 0x1c00e800d0016 0x1314029400d8016 0x3e00e800d0062)))) (q (q (q (w 0x6e003800b0036 0xd745da832d00bd 0x3c26086c106fa 0xbc244801b0022) (w 0x74018800b001a 0x45c204400d800e 0x2f402789d1067e 0x3e24384c5122e)) (q (w 0x4600e829f0225 0x13140968473012d 0x99403c801d0062 0x266c13082230392) (w 0xafc15583fd0756 0x6c4008800f05ee 0x1f2c005813700f2 0xc4006801d09a2))) (q (q (w 0x1d1c091870a801f 0x219409c86c10d52 0x1c005800f0982 0x1e018801d001a) (w 0x1ca007c23f088d 0x4624484d10f96 0x441608209001d 0xc400687cb000e)) (q (w 0x462003c01d09a2 0x1a0a006c0db02ea 0x1a1434686950af2 0x2c33d86790d1e) (w 0x1df40bc400f800e 0x1c00c401181b6 0x3cc33c400f801e 0x66003868b0d1a))))) (q (q (q (q (w 0x3a40d081d90365 0x2c33d8693028a 0xbda00dc0070cf2 0x3410589ff00a2) (w 0xa3c295812504e2 0xa440518b7f0cfe 0x2c33d86790d2a 0x67c0d5801b031a)) (q (w 0x164400c819100f2 0x3606d800f000e 0x1b5a00cc1230d05 0x1a4c34a868501ce) (w 0xca40cc401b800e 0x7602181690c2a 0x7434281230035 0x3403c86830d2a))) (q (q (w 0x2c33d867916fe 0x1c020800f000e 0x1a2c261810e801b 0x3e3bd800d000e) (w 0x1a0a00dc3b30019 0x2dfc346801b01aa 0x6e003800b0cf2 0x19e434684c10239)) (q (w 0x53a00fc00d000e 0x7bc1f3807501ee 0x14742908001041e 0x7c00d800f001a) (w 0x1c02080070d26 0x3e29a83608003 0x6e03a80cf0571 0x19e43478b4f0d29)))) (q (q (q (w 0x34003800b0cf6 0x1a2c29582d6803f 0x28e41058064805b 0x131c037828f1476) (w 0xa4434684c10cfe 0x89a017c1370d2a 0xbc3fb811b094a 0x130426381370036)) (q (w 0xb2017c6950d1a 0x1a1434a802f0032 0x1c005867b0cf2 0x400f877b001a) (w 0x3e263800e8033 0x72016c143003d 0x1a0c3fb869500de 0x14ac02c801b044e))) (q (q (w 0x19e434584c3051e 0x131c3bd800d000e 0x76016801f0032 0x5ec4d6821306f1) (w 0xe406f80ab1336 0xc6c01680bd06a6 0x2441be84870b32 0x742658799003e)) (q (w 0x4006800b0032 0x17da000c0070082 0x2003c2950102 0x3ec000400b8206) (w 0x660808000801b 0x200ec2a10001 0x65c000401f8506 0xbe40e8000805b))))))) (q (q (q (q (q (q (w 0x2018c7ab0001 0x29cc00040379042 0xf60ad80008073 0x201fcaf50001) (w 0x2c3400040458906 0x1365e780008093 0x2027cbc90001 0x5c400040518512)) (q (w 0x1660b9800080a7 0x202ec1830001 0xf04000405f87b6 0x1960ca800080c7) (w 0x2033cb570001 0x201c000406d8352 0x1c60f4800080df 0x572000c2d30001))) (q (q (w 0x440158029007a 0x36c03c8065025a 0xa64126401180da 0x19ec02186150d2a) (w 0x187c51982c28057 0x20dc35c403d8e26 0x1c400840438d92 0xf3c008c01100ba)) (q (w 0x1960a3801080bb 0x21dc530817f0311 0xc3c013406d8996 0x1a342128b08804f) (w 0x19ec30a86950d1e 0x941dc85290d0a 0x1aa012c3bb0116 0x14c02f821f02be)))) (q (q (q (w 0x17440e3868280bf 0x14a434286950d1e 0x96012838d051e 0x183c30480eb0bd9) (w 0x7a035c0ff0492 0x1c0200fc14b029a 0x37401240718b1e 0x4e409e80258022)) (q (w 0x42012c011004a 0x73c02b807382de 0x15a03bc2b3004a 0x15e00881cf029e) (w 0x9a014c02900e1 0x231a013c0cf0032 0x131c27d830d06e6 0x73c0a78b1e80e3))) (q (q (w 0xca03cc0770022 0x1cc44f874507be 0x73c58f88650d1a 0x130401280790116) (w 0xce0c5801100ee 0x1e600c800b0c21 0x1e403a8071163d 0x1dc26080330016)) (q (w 0x8a012c0250022 0x53c51d838d0766 0x941278011039e 0x64005807c8067) (w 0xcc1a681cf00da 0xccc01140338022 0x94019808b0022 0x2c41518048804b))))) (q (q (q (q (w 0x1ac015401d803a 0x2c7c02b4033836e 0x12600881cf00da 0x15202bc3b30c21) (w 0xc2c34640498092 0x130436086070bc6 0x12652c80110092 0x17c03a80290471)) (q (w 0x12400280030022 0xe3403780568007 0x324063808b0a4e 0x44001802f024e) (w 0x26413380e28007 0x53c0f5815302ae 0x8400880cd00de 0x73c01281270252))) (q (q (w 0x1504224400594b2 0x52408680e306a2 0x1a8c4224029864e 0xa44218791045a) (w 0x163c012849f0022 0xa404180948053 0x51a014c1cf004a 0x163c014898706fa)) (q (w 0x149c04e801d00a6 0x1404580d1156a 0x84008838d14b2 0x1601281270252) (w 0x1f3c2e384191629 0xec0378363003e 0x4a40108005005e 0xe0018025024e)))) (q (q (q (w 0x161c680430c31 0x14a404580270071 0x1ada00ec5271476 0x63c00a4005800a) (w 0x2c01f85ef0fee 0x374103401f8032 0x160a010c38d0022 0x7c019800507de)) (q (w 0x3403d800701de 0x1600180250022 0x119c01584170079 0xca4045847f03b2) (w 0x193400d800f020e 0x7c039807511b2 0x1c1c680ef0022 0x131c001800d00f6))) (q (q (w 0x73c012800506fa 0x741c68064800b 0x5c04a40078006 0x160128005000e) (w 0x2b44088400f8042 0x13200bc37d00ea 0x13c01f87cf12ea 0x940078017006e)) (q (w 0x1400180190016 0x7ac1be8bb4801f 0x94007849f000a 0x160038003001a) (w 0x22c1cf84c10c21 0x127c01a80b90f7a 0x54c0ab807b06c6 0x640028ae5006e)))))) (q (q (q (q (q (w 0x94001800b001a 0x9b402340038022 0x1e46f8010800b 0x36001802d12e5) (w 0x19ec35f852d0009 0x172002c00d0022 0x12007c00d04da 0x15b443a8b97000e)) (q (w 0xc006800f005a 0x19c43188a4800f 0x2c7c08f897f083e 0x1c2440f87eb04da) (w 0xb42b6800f10ea 0x44002800d0006 0x774003802b000e 0x15b4002800f10ea))) (q (q (w 0x34001802d0022 0x14bc0068086800b 0x14003c04b0082 0xdbc2f540058022) (w 0x714284828b1186 0x296402c896500c2 0x18fc0088023049e 0x4016805108aa)) (q (w 0x4cc4ad400f8006 0xdbc1ec8583002a 0x18c016828b0476 0x18fc007800b0006) (w 0x4016805108aa 0x24841d040018006 0xb42b680010e46 0xc008802304da)))) (q (q (q (w 0x3405b800d000a 0x1401184c104da 0x29c02d40018022 0xc0168591096e) (w 0x2c5c17381cc800b 0x18fc05b8003005a 0xb42c884b7000a 0xb416340058006)) (q (w 0x40028a510006 0x2464018400184da 0x66a001c001008a 0x44000868b0986) (w 0x1c00680030a56 0x14b416b40018022 0x27242a8800d0b66 0x5540a981570f9e))) (q (q (w 0x2b94017806f0062 0xb8c000c0010022 0x1600480008007 0x2003c2dd0001) (w 0xb7c00040098026 0x360d180008017 0x3e000852f0cfd 0x19c1af8b2908d9)) (q (w 0x1403786d500d2 0x400580070012 0x1b4418386ec800f 0x1b8a004c0010daa) (w 0xd9c1b788f7098e 0x1b5400388af0012 0x72a002c0050002 0x1b6c0068005074a))))) (q (w 0x9b402586cd00da 0x1b7a001c0030002 0x3c14780010982 0x8826d0006) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h79 h80 h91 h95 h103 h109 h111 h117 h123 h126 h128 h184
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2577738 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1227,Z2267,Z3931⟩,⟨Z385,Z1493,Z2652,(R Z4039 u91 91)⟩,⟨(R u79 Z656 79),(R u103 Z1777 103),(R Z2960 u123 123),(R Z4123 u126 126)⟩,⟨(R u82 Z1007 82),(R u103 Z2047 103),(R u63 Z3241 63),(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z125 65),(R Z1285 u91 91),Z2333,Z3952⟩,⟨(R u65 Z449 65),Z1529,(R Z2721 u181 181),Z4056⟩,⟨(R u79 Z761 79),(R u98 Z1838 98),(R u63 Z3024 63),Z4139⟩,⟨(R Z1074 u117 117),Z2114,(R u63 Z3272 63),(R Z1074 u117 117)⟩⟩,⟨⟨(R u65 Z232 65),Z1394,Z2472,Z3995⟩,⟨Z522,(R Z1629 u160 160),(R u63 Z2821 63),(R Z4074 u117 117)⟩,⟨Z797,(R u98 Z1944 98),Z3117,(R Z4158 u117 117)⟩,⟨(R Z1155 u151 151),(R Z2193 u171 171),Z3773,(R Z1155 u151 151)⟩⟩,⟨⟨(R u103 Z330 103),(R Z1441 u91 91),(R u98 (R u82 Z2586 82) 98),Z4021⟩,⟨Z607,(R u98 (R u65 Z1694 65) 98),(R Z2907 u128 128),Z4095⟩,⟨(R u82 Z912 82),(R (R u103 Z2008 103) u111 111),(R u127 Z3163 127),(R u82 Z912 82)⟩,⟨Z1196,Z2230,Z3912,Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1234,Z2271,Z3936⟩,⟨(R Z403 u80 80),(R Z1497 u95 95),Z2679,(R Z4043 u91 91)⟩,⟨Z679,(R u103 Z1789 103),Z2965,(R Z4127 u109 109)⟩,⟨(R u82 Z1011 82),Z2054,(R u63 Z3245 63),(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1325 82),Z2370,Z3957⟩,⟨Z472,Z1540,Z2755,(R Z4060 u117 117)⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z1852,(R u63 Z3031 63),Z4145⟩,⟨(R u82 Z1107 82),(R u34 Z2131 34),Z3327,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1400,(R (R (R Z2486 u80 80) u111 111) u128 128),Z4004⟩,⟨(R u79 Z545 79),(R (R Z1653 u80 80) u95 95),(R u127 Z2841 127),(R Z4078 u126 126)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u103 Z1985 103),(R (R Z3122 u123 123) u128 128),Z4162⟩,⟨Z1161,Z2200,Z3895,Z1161⟩⟩,⟨⟨(R u103 (R u79 Z335 79) 103),(R Z1445 u91 91),(R Z2619 u179 179),Z4026⟩,⟨(R Z614 u80 80),(R u98 Z1731 98),Z2912,Z4100⟩,⟨Z922,Z2025,(R Z3200 u190 190),Z922⟩,⟨Z1212,Z2252,Z3916,Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1247,(R Z2297 u173 173),Z3942⟩,⟨(R u1 Z417 1),Z1504,Z2690,(R Z4047 u91 91)⟩,⟨Z704,Z1796,Z2989,(R Z4131 u109 109)⟩,⟨Z1027,Z2063,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128),Z1027⟩⟩,⟨⟨Z172,(R u82 Z1332 82),(R u63 Z2385 63),Z3981⟩,⟨Z491,(R u63 Z1557 63),Z2795,(R Z4064 u126 126)⟩,⟨Z789,(R (R Z1903 u109 109) u117 117),Z3071,Z4150⟩,⟨(R u82 Z1115 82),(R u98 Z2152 98),Z3496,(R u82 Z1115 82)⟩⟩,⟨⟨Z277,Z1414,Z2511,Z4012⟩,⟨(R Z562 u91 91),(R (R (R Z1657 u80 80) u95 95) u128 128),Z2859,(R Z4084 u109 109)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u103 Z1991 103),(R u63 Z3127 63),(R Z4166 u126 126)⟩,⟨(R Z1177 u95 95),(R Z2218 u111 111),(R Z3901 u91 91),(R Z1177 u95 95)⟩⟩,⟨⟨(R u103 Z342 103),(R Z1471 u157 157),Z2630,Z4030⟩,⟨Z628,(R u98 Z1737 98),(R Z2938 u185 185),Z4115⟩,⟨Z962,(R u103 Z2039 103),(R u63 Z3233 63),Z962⟩,⟨Z1216,Z2256,Z3922,Z1216⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1271,Z2329,Z3946⟩,⟨(R u65 Z440 65),Z1516,Z2697,Z4051⟩,⟨(R Z719 u80 80),(R u98 Z1828 98),(R Z3016 u126 126),Z4135⟩,⟨Z1051,Z2093,(R u63 Z3268 63),Z1051⟩⟩,⟨⟨(R u1 Z207 1),(R Z1363 u155 155),(R Z2456 u176 176),Z3985⟩,⟨(R Z510 u66 66),(R u63 Z1568 63),(R u63 Z2808 63),(R Z4069 u109 109)⟩,⟨Z793,(R u98 Z1937 98),(R Z3094 u188 188),Z4154⟩,⟨Z1129,(R u98 Z2160 98),Z3641,Z1129⟩⟩,⟨⟨(R Z296 u66 66),Z1437,(R u34 (R u18 Z2551 18) 34),(R Z4017 u91 91)⟩,⟨Z595,(R u34 (R u1 Z1668 1) 34),Z2891,Z4091⟩,⟨(R u82 Z906 82),(R u103 Z2000 103),(R u63 Z3137 63),(R u82 Z906 82)⟩,⟨Z1182,Z2223,Z3907,Z1182⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z1482,Z2643,(R Z4034 u91 91)⟩,⟨(R u79 Z646 79),(R u98 (R Z1745 u66 66) 98),Z2947,(R Z4119 u117 117)⟩,⟨Z970,(R u103 Z2043 103),(R u63 Z3237 63),Z970⟩,⟨Z1223,Z2261,Z3926,Z1223⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1228,Z2268,Z3933⟩,⟨Z386,(R Z1494 u95 95),Z2664,(R (R Z4040 u91 91) u109 109)⟩,⟨(R u79 Z658 79),(R u103 Z1778 103),(R Z2961 u123 123),(R Z4124 u109 109)⟩,⟨(R u82 Z1008 82),Z2051,(R u63 Z3242 63),(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1316 82),Z2339,Z3954⟩,⟨(R u65 Z450 65),Z1532,(R Z2722 u181 181),Z4057⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u98 Z1839 98),(R u63 Z3025 63),(R Z4140 u126 126)⟩,⟨(R Z1075 u117 117),(R Z2115 u109 109),(R u63 Z3273 63),(R Z1075 u117 117)⟩⟩,⟨⟨(R u65 Z233 65),Z1395,(R (R Z2482 u111 111) u128 128),Z3996⟩,⟨(R u79 Z539 79),(R Z1630 u160 160),(R u63 Z2824 63),Z4075⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1948 98),(R (R Z3118 u123 123) u128 128),(R Z4159 u117 117)⟩,⟨Z1156,(R Z2195 u171 171),Z3774,Z1156⟩⟩,⟨⟨(R u79 Z331 79),(R Z1442 u91 91),(R u98 (R u82 Z2587 82) 98),Z4023⟩,⟨Z611,(R u98 (R u65 Z1695 65) 98),(R Z2909 u128 128),Z4096⟩,⟨(R u82 Z914 82),(R (R u103 Z2009 103) u111 111),(R (R (R Z3175 u109 109) u117 117) u126 126),(R u82 Z914 82)⟩,⟨Z1202,Z2233,(R Z3913 u117 117),Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1235,Z2273,Z3937⟩,⟨(R Z404 u80 80),(R Z1499 u95 95),Z2680,(R Z4044 u91 91)⟩,⟨(R Z695 u142 142),(R u103 Z1790 103),Z2966,(R (R Z4128 u109 109) u117 117)⟩,⟨(R u82 Z1012 82),Z2055,(R u63 Z3246 63),(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1328 82),(R (R Z2378 u109 109) u126 126),Z3958⟩,⟨Z486,(R Z1549 u126 126),Z2762,Z4061⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z1860,(R u63 Z3035 63),Z4146⟩,⟨(R u82 Z1109 82),(R u98 Z2145 98),Z3328,(R u82 Z1109 82)⟩⟩,⟨⟨Z249,Z1401,(R (R Z2487 u80 80) u128 128),Z4006⟩,⟨Z547,(R (R Z1654 u95 95) u128 128),(R u127 (R u103 Z2849 103) 127),Z4081⟩,⟨(R u82 (R u65 Z862 65) 82),(R u103 Z1987 103),Z3124,Z4163⟩,⟨Z1167,Z2205,Z3896,Z1167⟩⟩,⟨⟨(R u103 Z336 103),Z1447,(R Z2620 u179 179),Z4027⟩,⟨(R Z616 u80 80),(R u98 Z1732 98),(R Z2933 u185 185),(R Z4101 u126 126)⟩,⟨Z934,Z2026,(R Z3201 u190 190),Z934⟩,⟨Z1213,Z2253,(R Z3917 u126 126),Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1248,(R Z2299 u173 173),Z3943⟩,⟨(R u1 Z424 1),Z1507,Z2691,(R Z4048 u91 91)⟩,⟨Z705,(R u34 Z1800 34),Z2994,(R (R Z4132 u109 109) u126 126)⟩,⟨Z1037,Z2064,(R u63 Z3265 63),Z1037⟩⟩,⟨⟨Z184,Z1337,(R u63 Z2388 63),Z3982⟩,⟨Z497,(R u63 Z1560 63),(R (R Z2801 u117 117) u126 126),Z4065⟩,⟨Z790,Z1905,Z3075,(R Z4151 u126 126)⟩,⟨(R u82 Z1119 82),(R u98 Z2154 98),Z3613,(R u82 Z1119 82)⟩⟩,⟨⟨Z282,Z1432,Z2512,Z4013⟩,⟨Z565,Z1659,Z2862,Z4085⟩,⟨(R u82 Z901 82),(R u103 Z1994 103),(R u63 Z3128 63),(R Z4167 u126 126)⟩,⟨(R Z1179 u95 95),(R (R Z2219 u111 111) u123 123),Z3902,(R Z1179 u95 95)⟩⟩,⟨⟨(R u79 Z343 79),(R Z1473 u157 157),Z2636,Z4031⟩,⟨Z637,(R u98 Z1739 98),Z2943,Z4116⟩,⟨(R Z964 u91 91),(R u103 Z2040 103),(R u63 Z3234 63),(R Z964 u91 91)⟩,⟨Z1217,Z2257,(R Z3923 u91 91),Z1217⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1280,Z2330,Z3948⟩,⟨(R u65 Z443 65),Z1519,Z2699,Z4052⟩,⟨(R Z720 u80 80),(R u98 Z1829 98),(R Z3017 u126 126),(R Z4136 u117 117)⟩,⟨Z1052,Z2094,(R u63 Z3269 63),Z1052⟩⟩,⟨⟨(R u65 Z221 65),(R Z1364 u155 155),(R Z2458 u176 176),Z3986⟩,⟨Z512,(R u63 Z1571 63),(R u63 Z2811 63),Z4070⟩,⟨Z794,(R u98 Z1938 98),(R Z3096 u188 188),Z4155⟩,⟨(R Z1151 u151 151),(R u98 Z2161 98),Z3642,(R Z1151 u151 151)⟩⟩,⟨⟨(R Z298 u66 66),Z1438,(R u34 (R u18 Z2561 18) 34),Z4018⟩,⟨Z599,(R u34 (R u1 Z1669 1) 34),Z2897,Z4092⟩,⟨(R u82 Z907 82),(R u103 Z2003 103),(R u63 Z3138 63),(R u82 Z907 82)⟩,⟨Z1190,Z2224,(R Z3908 u109 109),Z1190⟩⟩,⟨⟨Z353,Z1483,(R Z2645 u123 123),(R Z4035 u91 91)⟩,⟨(R u79 Z647 79),Z1746,Z2948,Z4120⟩,⟨(R u82 Z997 82),(R u103 Z2044 103),(R u63 Z3238 63),(R u82 Z997 82)⟩,⟨Z1224,Z2262,Z3927,Z1224⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1229,Z2269,Z3934⟩,⟨(R Z400 u80 80),(R Z1495 u95 95),Z2665,(R Z4041 u91 91)⟩,⟨(R Z669 u109 109),(R u103 Z1779 103),(R Z2962 u123 123),(R Z4125 u109 109)⟩,⟨(R u82 Z1009 82),Z2052,(R u63 Z3243 63),(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1319 82),Z2345,Z3955⟩,⟨(R u65 Z452 65),Z1534,(R Z2726 u181 181),Z4058⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R u98 Z1840 98),(R u63 Z3029 63),Z4142⟩,⟨(R u18 Z1081 18),(R Z2116 u109 109),(R u63 Z3274 63),(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z237 65),Z1398,(R (R (R Z2484 u80 80) u111 111) u128 128),(R Z3998 u109 109)⟩,⟨Z542,(R Z1631 u160 160),(R u127 Z2837 127),Z4076⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1949 98),(R (R Z3119 u123 123) u128 128),(R Z4160 u117 117)⟩,⟨Z1158,(R Z2196 u171 171),Z3848,Z1158⟩⟩,⟨⟨(R u103 Z333 103),(R Z1443 u91 91),Z2594,(R Z4024 u109 109)⟩,⟨(R Z612 u80 80),(R u34 (R Z1729 u2 2) 34),(R Z2910 u128 128),Z4098⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R u103 Z2010 103) u111 111),(R Z3198 u190 190),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1210,Z2242,Z3914,Z1210⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1236,Z2275,Z3938⟩,⟨(R Z405 u80 80),Z1500,Z2681,(R (R Z4045 u91 91) u117 117)⟩,⟨Z702,(R u103 Z1791 103),Z2977,(R Z4129 u109 109)⟩,⟨Z1023,Z2056,(R (R u63 Z3247 63) u191 191),Z1023⟩⟩,⟨⟨Z146,(R u82 Z1329 82),(R (R Z2379 u109 109) u126 126),Z3959⟩,⟨Z488,(R Z1550 u126 126),Z2767,Z4062⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1872,(R u63 Z3036 63),Z4148⟩,⟨(R u82 Z1113 82),(R u98 Z2148 98),Z3488,(R u82 Z1113 82)⟩⟩,⟨⟨Z261,Z1404,Z2488,(R Z4008 u117 117)⟩,⟨(R u79 Z551 79),(R (R (R Z1655 u80 80) u95 95) u128 128),(R u127 Z2850 127),Z4082⟩,⟨(R u82 (R u65 Z864 65) 82),(R u103 Z1988 103),(R u63 Z3125 63),(R Z4164 u126 126)⟩,⟨Z1171,Z2211,Z3899,Z1171⟩⟩,⟨⟨(R u79 Z340 79),(R Z1469 u157 157),Z2623,Z4028⟩,⟨(R Z617 u80 80),(R u98 Z1735 98),(R Z2934 u185 185),(R Z4102 u126 126)⟩,⟨Z935,Z2028,(R Z3202 u190 190),Z935⟩,⟨Z1214,Z2254,Z3918,Z1214⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1251,(R Z2300 u173 173),(R Z3944 u91 91)⟩,⟨(R u65 Z434 65),Z1509,Z2695,(R (R Z4049 u91 91) u126 126)⟩,⟨Z716,(R u98 Z1826 98),Z2995,Z4133⟩,⟨Z1038,Z2076,(R u63 Z3266 63),Z1038⟩⟩,⟨⟨(R Z190 u66 66),Z1350,(R u63 Z2394 63),(R Z3983 u91 91)⟩,⟨Z498,(R u63 Z1562 63),(R (R Z2804 u117 117) u126 126),Z4066⟩,⟨Z791,(R u98 Z1932 98),(R Z3092 u188 188),(R Z4152 u126 126)⟩,⟨(R u82 Z1120 82),(R u98 Z2157 98),Z3632,(R u82 Z1120 82)⟩⟩,⟨⟨Z287,Z1433,(R Z2537 u117 117),Z4014⟩,⟨(R Z588 u140 140),(R u34 (R u1 Z1663 1) 34),Z2863,Z4086⟩,⟨(R u82 Z902 82),(R u103 Z1996 103),(R u63 Z3135 63),(R u82 Z902 82)⟩,⟨(R Z1180 u95 95),(R (R Z2221 u111 111) u123 123),Z3903,(R Z1180 u95 95)⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z1479,(R Z2641 u123 123),Z4032⟩,⟨Z638,(R u98 Z1740 98),Z2944,Z4117⟩,⟨(R Z967 u91 91),(R u103 Z2041 103),(R u63 Z3235 63),(R Z967 u91 91)⟩,⟨Z1218,Z2258,Z3924,Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z1282 u91 91),Z2331,Z3950⟩,⟨(R u65 Z446 65),Z1527,Z2703,Z4054⟩,⟨(R Z721 u80 80),(R u98 Z1836 98),(R u63 Z3019 63),Z4137⟩,⟨Z1063,Z2106,(R u63 Z3270 63),Z1063⟩⟩,⟨⟨(R u65 Z225 65),(R Z1366 u155 155),(R Z2459 u176 176),Z3988⟩,⟨Z516,Z1606,(R u63 Z2815 63),Z4072⟩,⟨Z795,(R u98 Z1942 98),Z3111,Z4156⟩,⟨(R Z1153 u151 151),Z2170,Z3756,(R Z1153 u151 151)⟩⟩,⟨⟨Z300,Z1439,(R u98 (R u82 Z2577 82) 98),Z4019⟩,⟨Z600,(R u98 (R u65 Z1689 65) 98),Z2904,(R Z4093 u117 117)⟩,⟨(R u82 Z909 82),(R (R u103 Z2005 103) u111 111),(R u63 Z3139 63),(R u82 Z909 82)⟩,⟨Z1191,Z2228,Z3909,Z1191⟩⟩,⟨⟨(R Z377 u136 136),Z1490,(R Z2646 u123 123),(R Z4036 u91 91)⟩,⟨Z650,Z1754,Z2955,Z4121⟩,⟨(R u82 Z998 82),(R u103 Z2045 103),(R u63 Z3239 63),(R u82 Z998 82)⟩,⟨Z1225,Z2265,Z3929,Z1225⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1231,Z2270,(R Z3935 u117 117)⟩,⟨(R Z401 u80 80),(R Z1496 u95 95),Z2678,(R Z4042 u91 91)⟩,⟨Z674,Z1780,(R Z2964 u123 123),(R Z4126 u109 109)⟩,⟨(R u82 Z1010 82),Z2053,(R u63 Z3244 63),(R u82 Z1010 82)⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1323 82),Z2368,(R Z3956 u117 117)⟩,⟨Z460,Z1538,Z2753,Z4059⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u98 Z1841 98),(R u63 Z3030 63),(R Z4144 u117 117)⟩,⟨(R u82 Z1103 82),Z2117,Z3317,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1399,(R (R (R Z2485 u80 80) u111 111) u128 128),Z4000⟩,⟨(R u79 Z543 79),Z1643,(R u127 (R u103 Z2840 103) 127),Z4077⟩,⟨(R u18 (R u1 Z840 1) 18),Z1955,(R (R Z3120 u123 123) u128 128),(R (R Z4161 u117 117) u126 126)⟩,⟨Z1159,Z2198,Z3866,Z1159⟩⟩,⟨⟨(R u79 Z334 79),(R Z1444 u91 91),(R Z2616 u179 179),Z4025⟩,⟨(R Z613 u80 80),(R u98 Z1730 98),(R Z2911 u128 128),Z4099⟩,⟨Z917,Z2011,(R Z3199 u190 190),Z917⟩,⟨Z1211,Z2250,Z3915,Z1211⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1239,Z2281,(R Z3939 u126 126)⟩,⟨Z406,Z1503,Z2682,(R Z4046 u91 91)⟩,⟨Z703,Z1792,Z2978,(R Z4130 u109 109)⟩,⟨Z1025,Z2057,(R u127 Z3254 127),Z1025⟩⟩,⟨⟨Z159,(R u82 Z1331 82),(R (R Z2380 u109 109) u126 126),(R Z3960 u126 126)⟩,⟨Z489,(R Z1551 u126 126),Z2768,Z4063⟩,⟨Z788,(R u103 Z1882 103),(R u63 Z3037 63),Z4149⟩,⟨(R u82 Z1114 82),(R u98 Z2151 98),Z3495,(R u82 Z1114 82)⟩⟩,⟨⟨Z275,Z1413,Z2499,Z4010⟩,⟨(R u79 Z556 79),(R (R (R Z1656 u80 80) u95 95) u128 128),(R u127 (R u103 Z2852 103) 127),(R Z4083 u109 109)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u103 Z1990 103),(R u63 Z3126 63),Z4165⟩,⟨(R Z1176 u95 95),(R (R Z2217 u111 111) u123 123),Z3900,(R Z1176 u95 95)⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),(R Z1470 u157 157),Z2624,(R Z4029 u117 117)⟩,⟨Z618,(R u98 Z1736 98),(R Z2935 u185 185),(R Z4114 u109 109)⟩,⟨Z950,Z2031,(R u63 Z3232 63),Z950⟩,⟨Z1215,Z2255,Z3921,Z1215⟩⟩⟩,⟨⟨⟨Z88,Z1268,(R Z2302 u173 173),Z3945⟩,⟨(R u65 Z437 65),Z1510,Z2696,Z4050⟩,⟨(R Z718 u80 80),(R u98 Z1827 98),Z3001,Z4134⟩,⟨Z1039,Z2077,(R u63 Z3267 63),Z1039⟩⟩,⟨⟨(R Z191 u66 66),Z1356,Z2435,(R Z3984 u91 91)⟩,⟨(R Z509 u66 66),(R u63 Z1566 63),Z2806,Z4068⟩,⟨Z792,(R u98 Z1936 98),(R Z3093 u188 188),(R Z4153 u117 117)⟩,⟨Z1126,(R u98 Z2158 98),Z3639,Z1126⟩⟩,⟨⟨Z289,Z1436,(R Z2539 u117 117),(R Z4016 u126 126)⟩,⟨(R Z590 u140 140),(R u34 (R u1 Z1666 1) 34),Z2869,Z4090⟩,⟨(R u82 Z903 82),(R u103 Z1997 103),(R u63 Z3136 63),(R u82 Z903 82)⟩,⟨(R Z1181 u95 95),(R (R Z2222 u111 111) u123 123),Z3905,(R Z1181 u95 95)⟩⟩,⟨⟨(R u103 Z345 103),Z1481,(R Z2642 u123 123),(R Z4033 u126 126)⟩,⟨(R u79 Z645 79),(R u98 Z1742 98),Z2946,Z4118⟩,⟨(R Z969 u91 91),(R u103 Z2042 103),(R u63 Z3236 63),(R Z969 u91 91)⟩,⟨Z1222,Z2259,Z3925,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1283 u91 91),Z2332,(R Z3951 u109 109)⟩,⟨(R u65 Z447 65),Z1528,Z2710,(R Z4055 u109 109)⟩,⟨(R Z723 u80 80),(R u98 Z1837 98),(R u63 Z3023 63),Z4138⟩,⟨(R Z1072 u117 117),(R Z2112 u109 109),(R u63 Z3271 63),(R Z1072 u117 117)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1367 u155 155),(R Z2460 u176 176),Z3992⟩,⟨Z521,(R Z1628 u160 160),(R u63 Z2817 63),Z4073⟩,⟨Z796,(R u98 Z1943 98),Z3113,(R Z4157 u126 126)⟩,⟨(R Z1154 u151 151),(R Z2191 u171 171),Z3765,(R Z1154 u151 151)⟩⟩,⟨⟨(R u79 Z328 79),Z1440,(R u98 (R u82 Z2583 82) 98),Z4020⟩,⟨Z605,(R u98 (R u65 Z1692 65) 98),(R Z2906 u128 128),(R Z4094 u117 117)⟩,⟨(R u82 Z910 82),(R (R u103 Z2006 103) u111 111),(R u63 Z3140 63),(R u82 Z910 82)⟩,⟨Z1192,Z2229,Z3911,Z1192⟩⟩,⟨⟨Z383,Z1492,Z2647,(R Z4037 u91 91)⟩,⟨Z652,(R Z1769 u39 39),(R Z2959 u123 123),Z4122⟩,⟨(R u82 Z1000 82),(R u103 Z2046 103),(R u63 Z3240 63),(R u82 Z1000 82)⟩,⟨Z1226,Z2266,(R Z3930 u109 109),Z1226⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
