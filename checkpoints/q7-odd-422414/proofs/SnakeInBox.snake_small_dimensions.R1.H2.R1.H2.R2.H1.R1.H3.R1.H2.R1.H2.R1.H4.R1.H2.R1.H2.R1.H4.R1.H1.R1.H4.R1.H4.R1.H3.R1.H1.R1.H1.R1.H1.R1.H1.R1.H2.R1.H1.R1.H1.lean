import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2074841 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 35738222026797) (lf 7584211051) (lf 12482986042)) (node (lf 17044108140551) (lf 15638012103) (lf 8255332459) (lf 16107044954)) (node (lf 53330676293661) (lf 14832804051) (lf 10939924496) (lf 53330676293661)) (node (lf 106114751783057) (lf 1761487) (lf 1875998) (lf 106114751783057))) (node (node (lf 13355901063) (lf 4228341791) (lf 132507057660081) (lf 15369502784)) (node (lf 963870385950048390) (lf 14832738507) (lf 1007679) (lf 131956831289446)) (node (lf 811043) (lf 14430134471) (lf 136349106503696) (lf 811043)) (node (lf 1089973376418857106) (lf 8929260084949279064226) (lf 14362001443) (lf 1089973376418857106))) (node (node (lf 1171471) (lf 614467) (lf 134156727763122) (lf 15435874371)) (node (lf 102814874558603) (lf 13893165199) (lf 3195173) (lf 102814874558603)) (node (lf 3825606697) (lf 119311441666201) (lf 131951596797976) (lf 3825606697)) (node (lf 35737953558581) (lf 127558852821158) (lf 100067235512366) (lf 35737953558581))) (node (node (lf 7674638256168252850316) (lf 1630279) (lf 7986798679) (lf 131955220676686)) (node (lf 279240221072211982) (lf 132505178546321) (lf 3277145) (lf 279240221072211982)) (node (lf 61026049810447) (lf 549489738181656602) (lf 126454307012636) (lf 61026049810447)) (node (lf 136352328261784) (lf 4501501009324950700106) (lf 113261912113206) (lf 136352328261784)))) (node (node (node (lf 1597575) (lf 11658617006051033448476) (lf 7449960551) (lf 126456320278586)) (node (lf 30238650327059) (lf 15638143177) (lf 8255266875) (lf 126458870415456)) (node (lf 88521223381137) (lf 16443482325) (lf 105562780467216) (lf 88521223381137)) (node (lf 105564995960976) (lf 576514084792107040) (lf 16241279006) (lf 105564995960976))) (node (node (lf 1138699) (lf 1581121) (lf 132506722107568) (lf 133053792796736)) (node (lf 119309428072601) (lf 15906513101) (lf 8658034801) (lf 133056611369066)) (node (lf 1859747) (lf 53332287348761) (lf 100065759117336) (lf 1859747)) (node (lf 65424767508519) (lf 893029) (lf 15033720928) (lf 65424767508519))) (node (node (lf 25840603750411) (lf 1663171) (lf 16712114419) (lf 16107044931)) (node (lf 102264984453258) (lf 53331750412305) (lf 3326245) (lf 102264984453258)) (node (lf 90068884478223274941366282) (lf 136904298930377) (lf 10469269532) (lf 90068884478223274941366282)) (node (lf 66524279136281) (lf 66528037642343) (lf 113261375242286) (lf 66524279136281))) (node (node (lf 12013707411) (lf 127007486189767) (lf 4722911483303528562776) (lf 123159664394326)) (node (lf 35736342749213) (lf 50033618231379) (lf 3178857) (lf 35736342749213)) (node (lf 4058562945234340462606) (lf 53332555817045) (lf 136349911810076) (lf 4058562945234340462606)) (node (lf 67623924883483) (lf 130307900334251) (lf 12214640694) (lf 67623924883483)))) (node (node (node (lf 1335443) (lf 12953559197) (lf 7449927727) (lf 136351925076026)) (node (lf 47832447049751) (lf 50033081294923) (lf 16443482301) (lf 136354475212896)) (node (lf 123705863938193) (lf 65426915254295) (lf 117657408552976) (lf 123705863938193)) (node (lf 1466419) (lf 15101305041) (lf 12215148598) (lf 1466419))) (node (node (lf 13624254603) (lf 4722659250934043246624) (lf 4501537042520553046066) (lf 14362001475)) (node (lf 1269787) (lf 495439944778072134) (lf 8657969217) (lf 136355683172466)) (node (lf 1368103) (lf 66526963769369) (lf 13087473688) (lf 1368103)) (node (lf 4353710854812276670486) (lf 1941733) (lf 15436374118) (lf 4353710854812276670486))) (node (node (lf 43433863667727) (lf 1646787) (lf 1117027414004498644) (lf 16643981379)) (node (lf 121506572230805) (lf 114912858316945) (lf 3350935) (lf 121506572230805)) (node (lf 129205167022219) (lf 9150593986187708924056) (lf 105563585773596) (lf 129205167022219)) (node (lf 94300641405253634983526424) (lf 132506789404873) (lf 126455514972206) (lf 94300641405253634983526424))) (node (node (lf 12013756563) (lf 127008023044231) (lf 136905641238713) (lf 128657222615126)) (node (lf 53328528793625) (lf 63228026183699) (lf 3195253) (lf 53328528793625)) (node (lf 96218677297294) (lf 15101305045) (lf 12482723870) (lf 96218677297294)) (node (lf 4501284809600976371738) (lf 1062978719843958954) (lf 131953610063926) (lf 4501284809600976371738)))) (node (node (node (lf 4764917767) (lf 4362592303) (lf 4722875450107926020144) (lf 117660629778496)) (node (lf 118209782161559) (lf 129206509461643) (lf 15839494332) (lf 16241279077)) (node (lf 123708011454609) (lf 531473140380385302) (lf 126453501706256) (lf 123708011454609)) (node (lf 133602945163411) (lf 63229100089443) (lf 12886237248) (lf 133602945163411))) (node (node (lf 13624500363) (lf 106115489988768) (lf 134706483585203) (lf 15033172035)) (node (lf 50029859659795) (lf 114912858300615) (lf 3293443) (lf 50029859659795)) (node (lf 127005875298439) (lf 123709622509769) (lf 123155503644696) (lf 127005875298439)) (node (lf 101167352135830) (lf 128108608643239) (lf 16241279011) (lf 101167352135830))) (node (node (lf 113811198713999) (lf 1876169) (lf 8121147447) (lf 123159127523406)) (node (lf 8117414157133615890572) (lf 132505178595473) (lf 3260741) (lf 8117414157133615890572)) (node (lf 3288703019) (lf 67626206978075) (lf 10469720092) (lf 3288703019)) (node (lf 136902151184537) (lf 1117020816129425608) (lf 102266795671606) (lf 136902151184537))) (node (node (lf 117108525703317) (lf 1646665) (lf 136905574121656) (lf 827482)) (node (lf 35736342732825) (lf 1089987672217763986) (lf 3219847) (lf 35736342732825)) (node (lf 35737416622097) (lf 14832738461) (lf 13825064990) (lf 35737416622097)) (node (lf 103366643761306) (lf 16175177963) (lf 12482797626) (lf 103366643761306))))) (node (node (node (node (lf 1138823) (lf 35738222026781) (lf 7584211047) (lf 123157785346106)) (node (lf 30238650343447) (lf 13490512009) (lf 8255332443) (lf 16241279066)) (node (lf 53328528744465) (lf 16443416787) (lf 95667175669776) (lf 53328528744465)) (node (lf 132504104607919) (lf 15034138830) (lf 15435874334) (lf 132504104607919))) (node (node (lf 13356032135) (lf 4228309039) (lf 132506990739664) (lf 126456722931776)) (node (lf 1253401) (lf 15906480331) (lf 974959) (lf 133056342933606)) (node (lf 1368227) (lf 972895731106496662) (lf 85772107743256) (lf 1368227)) (node (lf 4094074931) (lf 8929278099347788546210) (lf 14362632278) (lf 4094074931))) (node (node (lf 25840603766799) (lf 680003) (lf 133605831098546) (lf 15436636262)) (node (lf 85772310036618) (lf 1712209) (lf 3227941) (lf 85772310036618)) (node (lf 7046897705) (lf 136903762043033) (lf 133051108442136) (lf 7046897705)) (node (lf 35737953558569) (lf 127558852591782) (lf 102266258800686) (lf 35737953558569))) (node (node (lf 7674638256168252850312) (lf 56630687948871) (lf 7986798647) (lf 133054732320846)) (node (lf 1318945) (lf 132506252353681) (lf 3244381) (lf 1318945)) (node (lf 4058562945784431853606) (lf 549489738181591066) (lf 128653330300956) (lf 4058562945784431853606)) (node (lf 1531963) (lf 4501501009324950700074) (lf 117659958689846) (lf 1531963)))) (node (node (node (lf 1204363) (lf 106115557187741) (lf 7449960527) (lf 128655343566906)) (node (lf 47830836371475) (lf 15638012041) (lf 8255135803) (lf 128657893703776)) (node (lf 106113677893785) (lf 14832803989) (lf 9664225296) (lf 106113677893785)) (node (lf 131954281685166) (lf 576514084792041504) (lf 16643981342) (lf 131954281685166))) (node (node (lf 2885902347) (lf 35738222010417) (lf 1085497268139327664) (lf 136352327729216)) (node (lf 7969714099905612644488) (lf 15906611405) (lf 8658034785) (lf 136355146301546)) (node (lf 368681) (lf 66526426882073) (lf 102264782405656) (lf 368681)) (node (lf 4353710855362368127014) (lf 958565) (lf 1335397) (lf 4353710855362368127014))) (node (node (lf 43432789794827) (lf 1728707) (lf 136905641320661) (lf 16107724912)) (node (lf 1286173) (lf 53331750363153) (lf 3244331) (lf 1286173)) (node (lf 102816082649227) (lf 136904298930329) (lf 10940022812) (lf 102816082649227)) (node (lf 66524816023605) (lf 108807456308923179341512744) (lf 11677679662) (lf 66524816023605))) (node (node (lf 10403111059) (lf 127008023060679) (lf 4722911483303528562744) (lf 14362124374)) (node (lf 53328528793629) (lf 63228026200147) (lf 3211625) (lf 53328528793629)) (node (lf 96768768688294) (lf 53332555817037) (lf 1335326) (lf 96768768688294)) (node (lf 4501284810151336230954) (lf 129758144512202) (lf 15369420854) (lf 4501284810151336230954)))) (node (node (node (lf 1597587) (lf 105565801365660) (lf 7449731119) (lf 12885450816)) (node (lf 100615582834835) (lf 58829979639883) (lf 16376496348) (lf 15436914790)) (node (lf 123708011454621) (lf 65426781003799) (lf 9664413712) (lf 123708011454621)) (node (lf 63225878470707) (lf 15101304993) (lf 12482723875) (lf 63225878470707))) (node (node (lf 10403045515) (lf 106115557171377) (lf 4501537042520552914994) (lf 14362894422)) (node (lf 32437673631771) (lf 495439944778072078) (lf 8657838145) (lf 32437673631771)) (node (lf 56628540203047) (lf 103972048106303450790821912) (lf 113259898847256) (lf 56628540203047)) (node (lf 101717107957927) (lf 2007269) (lf 15704809578) (lf 101717107957927))) (node (node (lf 113809185431691) (lf 1745091) (lf 8121147507) (lf 16644595832)) (node (lf 121508719763613) (lf 132505178595529) (lf 3178821) (lf 121508719763613)) (node (lf 837765199679471754) (lf 51133398278219) (lf 13087506460) (lf 837765199679471754)) (node (lf 106115288719513) (lf 136904835915977) (lf 128654538260526) (lf 106115288719513))) (node (node (lf 14161240211) (lf 7896134315035445444742) (lf 136905641107641) (lf 133055269191766)) (node (lf 35736342749201) (lf 133605092925651) (lf 3342709) (lf 35736342749201)) (node (lf 1450033) (lf 15101305037) (lf 12885426206) (lf 1450033)) (node (lf 103916399648939) (lf 129207784521898) (lf 133053121708086) (lf 103916399648939)))) (node (node (node (lf 11208302727) (lf 4362592287) (lf 4722875450107657584688) (lf 12885639232)) (node (lf 118209782145171) (lf 927853687049044106) (lf 1056891) (lf 16242221170)) (node (lf 1008911880453062800) (lf 531472590289027094) (lf 128652524994576) (lf 1008911880453062800)) (node (lf 133603213598867) (lf 106993846205060452603936802) (lf 1335363) (lf 133603213598867))) (node (node (lf 112710479126669) (lf 106115221553312) (lf 133605898215603) (lf 15033983072)) (node (lf 50029859659787) (lf 14027448523) (lf 3326211) (lf 50029859659787)) (node (lf 819750800901554310) (lf 136904298930391) (lf 15369175064) (lf 819750800901554310)) (node (lf 101167352037526) (lf 128108608413863) (lf 16241680498) (lf 101167352037526))) (node (node (lf 113811198697607) (lf 1876173) (lf 7986896999) (lf 15369617486)) (node (lf 279240771163602966) (lf 132506252353741) (lf 3342661) (lf 279240771163602966)) (node (lf 1433647) (lf 67626072694811) (lf 123155772080156) (lf 1433647)) (node (lf 105565532897432) (lf 1117024664621449416) (lf 105565330604086) (lf 105565532897432))) (node (node (lf 116558702747794) (lf 5973286983) (lf 136905573990584) (lf 1876058)) (node (lf 53328528777241) (lf 7852433491) (lf 83572547584016) (lf 53328528777241)) (node (lf 62126769446959) (lf 1008927826794610844) (lf 14362001438) (lf 62126769446959)) (node (lf 102816283967642) (lf 15906726093) (lf 13087752250) (lf 102816283967642))))) (node (node (node (node (lf 1204359) (lf 35738221977629) (lf 7584211023) (lf 12483076154)) (node (lf 47830836387863) (lf 14564335817) (lf 8255332411) (lf 16643981402)) (node (lf 53330676293657) (lf 14832836821) (lf 100065222246416) (lf 53330676293657)) (node (lf 132503030849681) (lf 1843297) (lf 15704342558) (lf 132503030849681))) (node (node (lf 110511187435657) (lf 4228309023) (lf 132506990739632) (lf 128655746220096)) (node (lf 101715631349911) (lf 13758980237) (lf 909375) (lf 136354877866086)) (node (lf 1400995) (lf 1777753) (lf 10200793112) (lf 1400995)) (node (lf 7852171315) (lf 827491) (lf 737315) (lf 7852171315))) (node (node (lf 43432789811215) (lf 811075) (lf 2007157) (lf 15704342595)) (node (lf 102265051635858) (lf 53331750412365) (lf 3260709) (lf 102265051635858)) (node (lf 1400875) (lf 136904298930389) (lf 136349643374616) (lf 1400875)) (node (lf 35737953558553) (lf 127008761233574) (lf 105564793733166) (lf 35737953558553))) (node (node (lf 10134659219) (lf 98531217785703672605851654) (lf 7986667575) (lf 136353267253326)) (node (lf 18144022470681) (lf 8265082710607389065360) (lf 3318163) (lf 18144022470681)) (node (lf 4058562945784431853582) (lf 549489187821797402) (lf 131951865233436) (lf 4058562945784431853582)) (node (lf 33539064422427) (lf 4501501009324950503466) (lf 12214550582) (lf 33539064422427)))) (node (node (node (lf 1335435) (lf 12953559227) (lf 7449960495) (lf 131953878499386)) (node (lf 30238650327047) (lf 8560262142083443769480) (lf 16443613405) (lf 131956428636256)) (node (lf 123705863938201) (lf 9003002018649834406036) (lf 13087408144) (lf 123705863938201)) (node (lf 131953275027600) (lf 576514084523606048) (lf 11678277678) (lf 131953275027600))) (node (node (lf 10403029131) (lf 4722659250934311747616) (lf 1990771) (lf 13825065027)) (node (lf 7969822190145161576584) (lf 1695823) (lf 8658034753) (lf 133057014022256)) (node (lf 10773348927599370633250) (lf 53332287332377) (lf 105563317338136) (lf 10773348927599370633250)) (node (lf 4353710855362368126998) (lf 1876195) (lf 1876131) (lf 4353710855362368126998))) (node (node (lf 25840603750407) (lf 1859779) (lf 16443662549) (lf 16241279043)) (node (lf 51131384569883) (lf 62128917192721) (lf 3211577) (lf 51131384569883)) (node (lf 129205167055019) (lf 136903761928345) (lf 100066027552796) (lf 129205167055019)) (node (lf 66524816023593) (lf 108807751456828358694338600) (lf 123156980039726) (lf 66524816023593))) (node (node (lf 12013723795) (lf 127008023109831) (lf 4722911483303528431672) (lf 15369683030)) (node (lf 18144022437905) (lf 63228026216531) (lf 3244397) (lf 18144022437905)) (node (lf 96768768688270) (lf 53332555816989) (lf 11677319198) (lf 96768768688270)) (node (lf 4501284810151336230938) (lf 129758144512170) (lf 126456051843126) (lf 4501284810151336230938)))) (node (node (node (lf 873787397950750854) (lf 4362592315) (lf 1974385) (lf 13087801408)) (node (lf 118207768879251) (lf 50033081278475) (lf 16376496316) (lf 15705350250)) (node (lf 106113677861009) (lf 531473140380483654) (lf 123154966773776) (lf 106113677861009)) (node (lf 102816619585683) (lf 1013430876934635680) (lf 12483584058) (lf 102816619585683))) (node (node (lf 11476787339) (lf 106115490054320) (lf 4501537041969656250418) (lf 737347)) (node (lf 50029859676187) (lf 495439944778039310) (lf 3162371) (lf 50029859676187)) (node (lf 100617059360903) (lf 136903762043093) (lf 117657945423896) (lf 100617059360903)) (node (lf 101717107957911) (lf 1892455) (lf 16107044899) (lf 101717107957911))) (node (node (lf 96216999387271) (lf 1679561) (lf 8121147495) (lf 117661569302606)) (node (lf 8117414157133615939732) (lf 114912858284177) (lf 3195205) (lf 8117414157133615939732)) (node (lf 1053937981793255562) (lf 67626206978123) (lf 113260167282716) (lf 1053937981793255562)) (node (lf 136902151184567) (lf 136905372803273) (lf 131953073193006) (lf 136902151184567))) (node (node (lf 14161436819) (lf 8486430125394151096454) (lf 136904835801273) (lf 136353804124246)) (node (lf 53328528793617) (lf 133605092909203) (lf 3252619) (lf 53328528793617)) (node (lf 35737416622125) (lf 15101304989) (lf 548894) (lf 35737416622125)) (node (lf 103366643826858) (lf 1941613) (lf 136351656640566) (lf 103366643826858)))) (node (node (node (lf 11208351879) (lf 4228341815) (lf 132507057856721) (lf 123158187999296)) (node (lf 118209782145159) (lf 6241755211) (lf 1007735) (lf 16644874360)) (node (lf 319523) (lf 14564384979) (lf 131951059927056) (lf 319523)) (node (lf 837769598262853778) (lf 133606435250403) (lf 1597603) (lf 837769598262853778))) (node (node (lf 112159850864778) (lf 1597507) (lf 134156727894226) (lf 1597541)) (node (lf 50031738740763) (lf 13893198023) (lf 3350935) (lf 50031738740763)) (node (lf 1035923583015338118) (lf 123709622509721) (lf 126454038577176) (lf 1035923583015338118)) (node (lf 100617260679318) (lf 127008828350631) (lf 16643981347) (lf 100617260679318))) (node (node (lf 927820697673220230) (lf 1876181) (lf 7986896983) (lf 126457662455886)) (node (lf 279240771163602958) (lf 132505178579089) (lf 3162439) (lf 279240771163602958)) (node (lf 26941189349391) (lf 67626072629275) (lf 10469810204) (lf 26941189349391)) (node (lf 136352328261814) (lf 1925227) (lf 12214362166) (lf 136352328261814))) (node (node (lf 1237015) (lf 14027399367) (lf 1121530463204868280) (lf 15435874394)) (node (lf 35736342732817) (lf 6241853525) (lf 85771570872336) (lf 35736342732817)) (node (lf 62125695688721) (lf 1843415) (lf 737310) (lf 62125695688721)) (node (lf 1548349) (lf 16175177933) (lf 113262180548666) (lf 1548349))))) (node (node (node (node (lf 1335431) (lf 35738221912093) (lf 7584210991) (lf 15369453626)) (node (lf 47832447000599) (lf 15638077641) (lf 8255266907) (lf 15369764960)) (node (lf 53330676293649) (lf 16443449557) (lf 102264245534736) (lf 53330676293649)) (node (lf 132504104607889) (lf 576514084792107088) (lf 16107044894) (lf 132504104607889))) (node (node (lf 83572548509830) (lf 4228243487) (lf 132506990543024) (lf 131954281152576)) (node (lf 119307817394327) (lf 14832771277) (lf 576527830432464958) (lf 131957099724906)) (node (lf 1466531) (lf 66526963769431) (lf 10939990040) (lf 1466531)) (node (lf 1499191) (lf 860261) (lf 1335386) (lf 1499191))) (node (node (lf 43433863553039) (lf 1630403) (lf 13724918087123332661300) (lf 15705071722)) (node (lf 102265051635850) (lf 62128917192783) (lf 3309861) (lf 102265051635850)) (node (lf 58827831894059) (lf 136903762026649) (lf 10469228572) (lf 58827831894059)) (node (lf 66524816023607) (lf 1908841) (lf 11677491246) (lf 66524816023607))) (node (node (lf 10403094675) (lf 98531217821732469624815622) (lf 2039929) (lf 14362034262)) (node (lf 18144022470673) (lf 1728595) (lf 3162467) (lf 18144022470673)) (node (lf 4058562945784431820814) (lf 1810525) (lf 133051376877596) (lf 4058562945784431820814)) (node (lf 67624059232283) (lf 4501501008774590709802) (lf 123157516910646) (lf 67624059232283)))) (node (node (node (lf 1597579) (lf 12685107357) (lf 7449927759) (lf 133053390143546)) (node (lf 47830836371463) (lf 1663051) (lf 16443613373) (lf 133055940280416)) (node (lf 106113677893777) (lf 1761367) (lf 113259361976336) (lf 106113677893777)) (node (lf 131954281685136) (lf 15101305049) (lf 12214255651) (lf 131954281685136))) (node (node (lf 11476770955) (lf 4722659250934311682080) (lf 4501537042520553046098) (lf 13826023502)) (node (lf 7969822190145161560200) (lf 61028197556239) (lf 8657969249) (lf 136355548954736)) (node (lf 1867938) (lf 53332287234073) (lf 10201096216) (lf 1867938)) (node (lf 4353710855362368028694) (lf 1908965) (lf 15435874339) (lf 4353710855362368028694))) (node (node (lf 43432789794823) (lf 11953940565911115726914) (lf 16712114389) (lf 16241942642)) (node (lf 121506840682651) (lf 132505178595533) (lf 3277117) (lf 121506840682651)) (node (lf 129204361715851) (lf 8265118743802991411352) (lf 102265050841116) (lf 129204361715851)) (node (lf 66524816023577) (lf 136905372803303) (lf 15369355310) (lf 66524816023577))) (node (node (lf 14161207443) (lf 127007486173319) (lf 4722911483302723125304) (lf 126458199326806)) (node (lf 35736342749209) (lf 50033618214931) (lf 3285391) (lf 35736342749209)) (node (lf 96768768655502) (lf 12839352759550854397980) (lf 12214255646) (lf 96768768655502)) (node (lf 4501284810151336165402) (lf 129758144315562) (lf 128655075131446) (lf 4501284810151336165402)))) (node (node (node (lf 2617434119) (lf 4362592311) (lf 70926084186161) (lf 113262583201856)) (node (lf 100615582834823) (lf 129206509478091) (lf 16376365244) (lf 16108003440)) (node (lf 123708011454617) (lf 531473140380483606) (lf 15369109520) (lf 123708011454617)) (node (lf 133603213631667) (lf 1859683) (lf 12885426211) (lf 133603213631667))) (node (node (lf 11476885643) (lf 106115490054304) (lf 134706483716275) (lf 1597530)) (node (lf 50031738724379) (lf 495439394686681102) (lf 3187075) (lf 50031738724379)) (node (lf 127005875364007) (lf 119311441764505) (lf 10201284632) (lf 127005875364007)) (node (lf 101167352135846) (lf 4353927054535982596166) (lf 16107462768) (lf 101167352135846))) (node (node (lf 113809185431687) (lf 1745097) (lf 8121147479) (lf 13825163342)) (node (lf 8117414155484147122316) (lf 132506252353743) (lf 3227973) (lf 8117414155484147122316)) (node (lf 1053944578863022218) (lf 51133398212635) (lf 117658213859356) (lf 1053944578863022218)) (node (lf 136901614297241) (lf 1080992019110461640) (lf 136351119769646) (lf 136901614297241))) (node (node (lf 86321931657363) (lf 8486466157489704943750) (lf 136905574121688) (lf 15033172058)) (node (lf 53330676293663) (lf 963886882651390098) (lf 3187075) (lf 53330676293663)) (node (lf 35737416622121) (lf 14832803997) (lf 1597470) (lf 35737416622121)) (node (lf 103366643826842) (lf 13429720636300764741676) (lf 105565599039546) (lf 103366643826842)))) (node (node (node (lf 11208417415) (lf 4228341807) (lf 132507057856689) (lf 12885729344)) (node (lf 963853893275631750) (lf 7315628109) (lf 1007727) (lf 128658296356966)) (node (lf 352291) (lf 14564384967) (lf 133050571571216) (lf 352291)) (node (lf 1089971177395601554) (lf 8634112179769926238370) (lf 13825761358) (lf 1089971177395601554))) (node (node (lf 112160656171146) (lf 581699) (lf 134156727894194) (lf 1876163)) (node (lf 102814874558611) (lf 13893197967) (lf 3178789) (lf 102814874558611)) (node (lf 3825541159) (lf 136903762043081) (lf 128653061865496) (lf 3825541159)) (node (lf 1515577) (lf 127558852821190) (lf 16644333688) (lf 1515577))) (node (node (lf 7674566190327676371080) (lf 1026937276964864194) (lf 7986896951) (lf 128656685744206)) (node (lf 279240771163570190) (lf 132506252353737) (lf 3211609) (lf 279240771163570190)) (node (lf 61026184060943) (lf 549489738181656650) (lf 15369207836) (lf 61026184060943)) (node (lf 136351858475160) (lf 61030076604459) (lf 13087719478) (lf 136351858475160))) (node (node (lf 17044108140563) (lf 14564270279) (lf 136904768684216) (lf 15704342618)) (node (lf 53328528777233) (lf 14564368595) (lf 9663922192) (lf 53328528777233)) (node (lf 62126769446929) (lf 1843407) (lf 15033171998) (lf 62126769446929)) (node (lf 35738222026805) (lf 1080994218402152652) (lf 117660227125306) (lf 35738222026805))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x5f60be817f0b89 0x5f4281817b0a11 0xb1c20282b082fb 0x100c202865c8d67) (w 0x1a8420385d08d6b 0x100c20885d48ba3 0x5e411845d18ba2 0x1ae605e80da8d6f)) (q (w 0x1abc34683310a81 0x1af61ce83be8d77 0x17021a0c34104bd 0xe3235fc219042e) (w 0x122c25346c181ee 0x1b1610d80de8d87 0x1b1e22a8403094d 0x1b2610b81c70355))) (q (q (w 0x924365c24d07d5 0x135c27a84ec8d9b 0x5c21fbc24f07ee 0x4d40dd44ed829a) (w 0x5ec11846cf812e 0x3dc04886b88da3 0xb34081838c8d73 0x1b5610f85c48da7)) (q (w 0x1b5e2ed82250ae5 0x1b6624384890c01 0x1b6e10a82170bb1 0x1b7622a84570cdd) (w 0x1b7e20084090d41 0x1b7435284610ce9 0x1b8605e80dc8dbb 0x11942fa46e381ee)))) (q (q (q (w 0x11642f146e588ae 0x17b2373c6e50cea 0x1a92374c45508b2 0x1bae37485f508c6) (w 0x1452376c14702c9 0x170a377c0f701e6 0x52378c219042a 0x58a379c1270336)) (q (w 0xfe421146f582f6 0x1be616b84228def 0x11fa37dc1370781 0x112422046fd8686) (w 0x1c0610d822e8dff 0x52381c3d508ed 0x8ba382c6330b46 0x8742b84215842a))) (q (q (w 0x17dc25986028e0f 0x19dc259861a8e13 0x18dc2d380148e17 0x18542cc80148b4f) (w 0x16a431d80148b33 0x17ec2ca80148b53 0xdcc1b8825e8b2b 0xd0619b83408e1b)) (q (w 0x316063800b0189 0x31e12f85ad0029 0x124a2d6c19103d9 0x1782387c3b10766) (w 0x52388c66508b2 0x6f22efc5df0b22 0xc9c2fa4713826e 0x130238ac5e70bc6))))) (q (q (q (q (w 0x130609684cd09f2 0x133633484570d21 0x4ba38bc1d70371 0x4ba2c8c5eb0b22) (w 0x93a2d1c66d0b46 0x49c0fa471989a6 0xecc24a471b824a 0x1c6c097871d8762)) (q (w 0x17fc22b86108e37 0x15ec22b858a8e3f 0x15bc22c858a8e43 0x161c20285788e47) (w 0x4b425e84c88e4b 0x132610b856e897b 0x10fa393c44908f5 0x7d2394c3ad0766))) (q (q (w 0x108a395c1f7006e 0x88c2e2472d87fa 0x176c22c862a8e5f 0x179c22c86908e63) (w 0x1cd60c182348e67 0xfb239bc449087d 0x112423b4739873a 0x15fc255858a8e77)) (q (w 0x12a425786908e7b 0x1d061fe84268e7f 0x1d0e30e84ab0c55 0x1d0c25984ad0d21) (w 0x179c25585f48e87 0x48c09381b68e8b 0x122c33f4747825e 0x170a36cc6d90c16)))) (q (q (q (w 0x15c22e1c56d0442 0x87e2e18227043e 0x5c22e1c1370785 0x102c2c24749826e) (w 0x80c2b0474b8af2 0x8642b6474d8c12 0x89c2e2474f8ae6 0xf122e2c74f0436)) (q (w 0x7423a7c247049a 0x34403d41d18982 0x52033c0670616 0x1a92068c62f0b3e) (w 0x10f2185c6890956 0x59a260c3ad0766 0x48c09e459f844e 0x109414383d8827b))) (q (q (w 0x100c3534751884e 0x116c33947538812 0x12ac357475588c2 0x11e239fc73f0d1a) (w 0x6e23abc3af0766 0x10a23acc093032a 0x17523adc2850512 0x174a3aec6a7081a)) (q (w 0x1d763ae84070802 0x1d7e2e6840d0d15 0x5a23b0c17302c9 0x13dc25a4763828a) (w 0x1d9e1e3846a8ecb 0x12d625b84b50001 0x8b225bc173045d 0x4c40d7476983fa)))))) (q (q (q (q (q (w 0x1db60b982308ed7 0x1dbe0e281c70a89 0x175e30881470bad 0x97a3b8c1c908d9) (w 0xeb41d042d385a6 0x71c11843a18252 0x1dd61fc83ec8ee7 0x5b23bbc30906f5)) (q (w 0x64c0d54779829a 0x1dee1fc84928357 0x6b23bec13302cd 0x10841ff477f8106) (w 0x1e0e1fa84988f03 0x8ba3c2c3d10845 0xc2424c478783fa 0x17540bc851c8f13))) (q (q (w 0x1e2e0ad817b0bab 0x58a2eac17d0ba9 0x7243154163828e 0xf661ec84228393) (w 0x10ca3c6c34904bd 0x149c00a44338326 0x111423645278a62 0x43b284d28f1f)) (q (w 0x77c11b44d3849e 0xb7e16f825e83bf 0x7ea3b2c1970379 0x7f424c4791832e) (w 0x1e5618384928f27 0xe321cfc3ad073d 0xc2421e4797859a 0x1e6e10182148f33)))) (q (q (q (w 0x14123cec3290711 0x36a3cfc5c10086 0x65c22147a1810a 0x1e9622984a68f47) (w 0x122c3d3c2ed06c1 0xa4414a84d28f53 0x1eb61ce843c8f57 0x10a23d7c4ad0459)) (q (w 0x88406d47b1879e 0x42c11b47b3817a 0x1ede05e83628f6b 0xba617782e909a5) (w 0xb7a177c3450f19 0x2d41b142df85b6 0xf9a1a2c4870526 0x11406e44d38526))) (q (q (w 0x88405980da8f1b 0x1eee22a84a68f73 0x4ba3dec197087d 0x11022c6c5cf0b1a) (w 0x36a2e7c4450322 0xb2415947bf816a 0x11406f47c1808a 0x1f161b683888f87)) (q (w 0x1f1e112809101b5 0xe223e4c1510f21 0xd9c1c447cb8662 0x136e26d824e8f9b) (w 0x17023e7c2110f69 0x8943bf45c1844a 0x1f46161838a8eff 0x11ea3e9c41d08ed))))) (q (q (q (q (w 0xcac3b847d583ae 0x1f5e16384188ee3 0x4f23ecc461094d 0x1f6e0db81b9003e) (w 0xd823eec0850631 0xb1c1c347df817a 0x1be03781b88fc3 0x9ca26bc4d7049d)) (q (w 0x1f8e1df83c10046 0xefa3f2c26f0789 0xf3c23b47e787b6 0x1fae22484928fd3) (w 0x11a23f6c0bd03e1 0xf261e484550952 0xaca3f7c0f10711 0xc941c4435586aa))) (q (q (w 0x1ede24587b68fe3 0xd8a3f9c263076d 0xc323fac48b016e 0xe414d430d80f2) (w 0x15b23fbc3ed07d6 0xf3c211456d8b82 0x6e400f81b68b83 0x1fee0ea847a8ff3)) (q (w 0x1ea1d0c24d0741 0x4a41cf406980d2 0x68609381a0873f 0xbda09dc1230275) (w 0xecc22842f78496 0xe8e09483a288a3 0x9ca13bc24704ed 0x49c0cf4273848e)))) (q (q (q (w 0xbe612582f8833f 0x55a0a9c12502a5 0x4940aa4157824a 0xa6e124829a82ab) (w 0x67213ac24704e9 0xec41ff419d824e 0xf5e1d783d687ff 0x17521edc3af07b5)) (q (w 0x47c0a445d58452 0xf2e1d383ca8293 0x99a360c4b30d81 0xe9c1e64267847e) (w 0x111e1d58446879b 0xe6a132c23f04c9 0xec43c041218242 0x1b4e25786d28737))) (q (q (w 0x1e5a3c0c20d0e35 0x89435c4797895e 0x1ff611987468d73 0x6c23ffc125025d) (w 0x8940d64801843a 0x1eae12087aa9007 0xba2402c4b30711 0x119425342e98486)) (q (w 0x12e625c8000900f 0x4b2000c4bb0001 0x130c09644bb897e 0x130e262812c897f) (w 0x93a096c4c70259 0x136412744c589aa 0x131e27b84e6849f 0x13c226ac4f709b9))))))) (q (q (q (q (q (q (w 0x13e426244d989f2 0x12fe27a84be898b 0x130a26bc4f509ad 0x13bc12744c389de) (w 0x12e627284b8849f 0x52000c4d10001 0x4a400a41238246 0x49609280148253)) (q (w 0x52093c1270029 0x16ac00a44d18b36 0x13962b5801489bb 0x52273c5b10029) (w 0x16dc00a44ef8b76 0x13d62a5801489e3 0x5227bc5bf0029 0x140400a44f98b66))) (q (q (w 0x1e003812e802b 0x4ba006c00d025d 0x167409740118022 0xe941228120825f) (w 0xe7e126839e8243 0x4a21d1c3ad0745 0x8f42684129849a 0x134631e84dc847b)) (q (w 0xe6a097c63f025d 0x15dc27242a98552 0x137632184e68737 0x13c2272c64f09dd) (w 0x154c27a44e78c96 0x13c632984f689df 0x5227ac64709f1 0x116436440158a1a)))) (q (q (q (w 0x13e611086e289ef 0x14060068007024d 0xd7a286c487094d 0xaac213435f8526) (w 0x15ae01b81548a97 0x1f1a2cdc29306c9 0xc043cc459d816a 0x10fc18184428b57)) (q (w 0x16ce04888028b63 0x129a2dbc40b0a19 0x73c11645bb88ae 0x18f604782e88b7f) (w 0xbda225c44b0fd1 0x1db421346c980ea 0x64417384408dc7 0x7dc2b581f48f33))) (q (q (w 0x202607787a08ad7 0x12de1e784b70851 0x1b12405c09101bd 0xbc43d5480d8122) (w 0x1eae22f84a685e3 0x1fca407c0b706c1 0x120c25347f38812 0x204e20284a69023)) (q (w 0x1e9200ec01d0245 0x2d406e47a58906 0x205e24084a6902b 0x129a40cc1bf0461) (w 0xa4c158481b890a 0x63411d481d8816 0x208604280de903f 0x1f1a411c45d094d))))) (q (q (q (q (w 0x80c11748258162 0x1ed60e987b4904f 0xd7a414c1011009 0x50c1e5482b85ce) (w 0xddc1bc825e8287 0xc32416c4990797 0x1e52186c44d05e6 0x84411c4795860a)) (q (w 0x9ac1e883be905f 0x20ce0c382389063 0x9f6140827d0845 0xa1e21382870849) (w 0xfaa41ac3fd04bd 0xbcc21e4837873a 0x50c2364839889a 0x138c1b7414388d2))) (q (q (w 0x3dc116436f89ae 0xf1414083c088db 0x138e163838c89af 0x1246220849103ed) (w 0x1fda41dc1bf0459 0x20f61ce88370542 0xa1614282890ded 0x54441fc0c103f1)) (q (w 0x1fdc1e883a09083 0x6da3fbc3f90dee 0x19403d4843832e 0x1242032c0ad015e) (w 0x30c17b80ab00d2 0x9dc00180050042 0x8612b8025051a 0x12da057c2930565)))) (q (q (q (w 0x132c0a444918fa2 0xb1c1c54149897e 0x12fe0ea8234896f 0x124a265c0230275) (w 0x132c1df484587fa 0xcd412f44cb8782 0xf4c1df4335867e 0xd341a3825e908f)) (q (w 0x7e4038819e9093 0x7f4236484b83ea 0xbae17582f0909b 0x2012178c3b90375) (w 0x11d417843b9864a 0x11d6082880485e3 0xdea427c19703ed 0x11243f58495041e))) (q (q (w 0x10f4364843e90a3 0x214e23184a68d93 0xc5242ac26d077d 0x694223485785da) (w 0x132a0d2c42f086a 0x992217c47f03ae 0x6618b83150032 0xf0a12bc25706f5)) (q (w 0xb3c1694265878e 0xa143ca825e859f 0x2443d942d387f2 0x10be1e7842e8f2b) (w 0x10d242cc3d308ed 0x4e43f2485b8322 0x4e413783c28fcb 0x217e17f82f890bb)))))) (q (q (q (q (q (w 0x1f9e1df82890fcd 0xc5a134c269108d 0x1b74253484785da 0x218e37981f690c3) (w 0x219622e8085108d 0x15323bfc1930efd 0x219e402836d041e 0x17d2402c36d1009)) (q (w 0xc941c64869839e 0x1f2e3e5852890d7 0x8ba436c05101b9 0x2ec25c486f82f6) (w 0xdb441448718172 0x1d0616e874090e7 0x21d60ba81770259 0x5aa43bc45b1035))) (q (q (w 0xbfc21e48798306 0xf3c39642ff860e 0x1cb60c2816e860f 0xa6a43dc7c50a99) (w 0x21f61f983ed0546 0x129a0cdc19b03ed 0x177a43fc21b0966 0x7d2029c05700a6)) (q (w 0xf62038c1f900e2 0x117442348818556 0x220e1498362908f 0xf8a07fc0ff0a8d) (w 0x4c40b343e3828e 0x1dae3b583c4910b 0x110a443c14707cd 0x4dc0dd4889833a)))) (q (q (q (w 0x49409181709117 0x223e09d83c4911b 0x5e434082d90a25 0xb6428a489182f6) (w 0x224e0bd81790d1a 0xfca138c2710789 0x9b41e2489582a6 0x2266155837a912f)) (q (w 0x1a7244dc497092a 0x2154349489d8eae 0x7aa44fc3ad075e 0x4c40b448a1828e) (w 0x22961e783c09147 0x10c209ec3bb0279 0x11243de43bb8732 0x22a61ea8422914f))) (q (q (w 0xa841f881f30339 0xfc61fd8493092a 0xfc412583350d91 0x112421f843d00ea) (w 0xcf40ed48ab85fe 0x125410686c910a2 0x22ac1d8889d033a 0x1d41f8846705fe)) (q (w 0xbfe224843f087a 0xbfc23b83af0a01 0x10fc21e824b00ea 0xa8c1f942ff8892) (w 0x14427f42a387da 0x10c2874047808e 0x176a023c0470af2 0x15ba19ec6bf0e5e))))) (q (q (q (q (w 0x37a1f8c2270446 0x1cbe04186bf80a2 0x1422271c4af09c5 0x22ae30e857301ea) (w 0x1552456c0f10af9 0x17f4457c5790166 0x161c05985649163 0x1442b948b38c1a)) (q (w 0x1c27248b58c2e 0x4245bc69b001a 0x1c2ca48b98b02 0x169a45dc607001a) (w 0x15ba45ec00d000e 0x48c0b547078e0e 0x4bc0068007024a 0xe6c2c0800c917f))) (q (q (w 0x23042c080069183 0x230611288b99172 0xcc00e48c38b22 0x230a00ec16d02d6) (w 0x8842ec403383a6 0x4445d416d844a 0x5b60b687069177 0x1c1e1d9825d0d91)) (q (w 0x721f8c3f10ad9 0x4445f401d80e2 0x7600e81f88adb 0x132636b821b0991) (w 0x126424a830908a1 0x3400885988daf 0x86c45fc621000e 0xce01988c59172)))) (q (q (q (w 0x231e09a80970379 0x2ba464c2c90715 0x17da252c4a50592 0x135c13946d58daa) (w 0x188c131861884e7 0x1e263c484509197 0x233616482cd0cc1 0x14da467c1230379)) (q (w 0x1b52468c6850662 0x8742ed46d58de2 0x153a10ec6db0bee 0x1b4a36dc60306da) (w 0x4d40de46f18662 0x2356224849491a7 0xba614a829105d1 0x235e2ef82250735))) (q (q (w 0xf2c153870d06f5 0x75c2b748d98612 0x1c862bd872108ca 0x8c246dc20d0469) (w 0x236424c48dd8966 0xf3c21248d9892a 0x203e245880e91bf 0x9fe144827f0d79)) (q (w 0x14aa35ec407094d 0x14e2470c6110656 0x1a42195c3270656 0xcae19585450652) (w 0x19a633483310a69 0x68621c80750341 0xcae19586690ce9 0x22e201ac03502d5)))))))) (q (q (q (q (q (q (q (w 0xd40b744398442 0x12c40bf8418806b 0xebc1a7847682ff 0x19a612c83b304ba) (w 0x19d60ec820b046d 0x1bbc27f81070afd 0xd9c3c18418820f 0xc6018803e8ddf)) (q (w 0x129a3c1c6e7094d 0x103437648e3881a 0xe8e12683a28ddb 0x22aa472c1d30b21) (w 0x42c33a4107820e 0x140600885008ceb 0xc32455c09d11a5 0x117442b430d866e))) (q (q (w 0x215e25784b6866f 0x36a1f1c48907c5 0xca43ee44a18942 0x1dc623287708fbb) (w 0x1fda409c4af1025 0x12ac2df47f784a2 0x234e10c81648b7f 0x1b8a473c2190da1)) (q (w 0x11643b546e3895a 0xfb401c829a8ed7 0x4bc280429b87d6 0xc361bb830c8a03) (w 0x202a110c2210dc1 0x10341f146e1844a 0x1fde12a87f687c7 0x239a2dfc1050b7d)))) (q (q (q (w 0x12cc24848e78962 0x22ee30388ba8923 0x1632474c3f90be1 0x23ae21483af0ada) (w 0xd60b5803502ad 0x96c0abc3b10535 0x1092476c3ad02d7 0xf6a477c3af0762)) (q (w 0x54a478c3c109ae 0xfb41f580398072 0x1ce401c883682a7 0x1ce61e784788073) (w 0x2232479c2ed06c9 0x2236003800d0022 0x4427848f5825e 0x13c634e8007001a))) (q (q (w 0xfaa139c2730789 0x23bc2b644218842 0x10e445d48f78306 0x1ae03581f691f3) (w 0x4a247dc0990371 0xeb4003800d0022 0x23fe09b88f091fb 0x10d2480c0110245)) (q (w 0x130c26749038732 0x133e04080008987 0x5c2482c8570b0d 0x65c0fa405580aa) (w 0x210c00f81b8920f 0x14040dc4843832e 0x242e28081f69213 0x132a486c3270711))))) (q (q (q (q (w 0x44293490f879e 0x14ec003853b001a 0x3400384f48a4f 0x195a488c6950022) (w 0x1c06849138702 0x34632d8011001a 0x11e248ac43903dd 0x1a7a48bc495083e)) (q (w 0x156248cc411081a 0x374110891b8166 0x116c1cc87f2923b 0x1bb621c86ec8fe7) (w 0xf8a48bc9170469 0x6dc2c8491f8732 0x243c1dd84dc9243 0x24840d3845f0326))) (q (q (w 0x1204097812311fa 0x1dd448881f50b2a 0x3400388b7024a 0x23f4280812f0022) (w 0x245c22283b30892 0x10e445043bb8e6a 0x163239ac193090a 0x244439a887990f2)) (q (w 0x83445d81fd0eea 0x140439b88b7024a 0x34003812311fa 0x4bc233889d0022) (w 0x1c09189210776 0x227400685010022 0x11e21ddc12f08ce 0x10341f247358892)))) (q (q (q (w 0x19da1f2c489028e 0x7ba450c6590526 0x2f448d49178912 0x22ec1f188ea9237) (w 0x107420f83f5041a 0x13941e784dd0732 0x1cdc0068011000e 0x244447e83b10a02)) (q (w 0xa4c3db48eb87f2 0x15b41f1858c9243 0xe6447581f51176 0xfd420f83cf09ba) (w 0xfe4488812f024a 0x34008800709ca 0x23f41d885010e6e 0x494091887887c7))) (q (q (w 0x44097800d000e 0x8340fa48798762 0x137448f88bb11d7 0xf8c43c815b0996) (w 0x244439b84e5024a 0x342808011000e 0xfd41fc88fd025e 0xf8e1dd81d50762)) (q (w 0x88c23181330355 0x22dc47588bb0357 0x49c09284dd0e6e 0x23f40ea8591037e) (w 0x22da093c3bb025e 0x21e60ce87370356 0x7542c881bf03c6 0x1252491c3bb11fa)))))) (q (q (q (q (q (w 0x248c3038925841a 0x49c00383b30d26 0x21e445d412787c6 0x341d98693124a) (w 0x16441f181bf024e 0x49e1dd88fd03aa 0x441d782330849 0x10961dd83e3024e)) (q (w 0x109446a81ab0d35 0xecc34989251176 0xf8c0df81270022 0x243c1dd81d50b22) (w 0xeec47e81d502b6 0xf8e47b858c824f 0x12043054127824e 0x118c3514425890a))) (q (q (w 0x244041853490f3 0x64c22f81ac9247 0x24a625584a6924f 0x13bc2d4836d0b4d) (w 0x24ae0068011000e 0x3400880070b51 0x2dc05e8546925b 0x24c605a854e925f)) (q (w 0x14ac2b880850bfd 0x14a404285e28bff 0x2bc2f045e39246 0x3c428a40af8bde) (w 0x10e40b240ed81da 0x24ce00680149247 0x1372496c6871259 0x1a4c0068011000e)))) (q (q (q (w 0x24de00888b6926b 0x1a92491c0431245 0x24a249cc5f50266 0x51c491493b8872) (w 0x2440d7493d881a 0x7b621c81ec835f 0x7160e280ef0459 0x167e20980510b3d)) (q (w 0x1b1249fc411094d 0xbb421949418086 0x250e10d88b88867 0x11da113c2271171) (w 0x189a4a2c3b3075e 0x197a0bec78b02fa 0x1823c5c413081a 0x60411c40618316))) (q (q (w 0x251e24583628317 0x252605e804301b9 0x239a4a5c48b1229 0xa7c1fb48e7837e) (w 0xfde1a5847a853f 0x129a4a6c4390459 0x16c417b494f8872 0x51448a45b18886)) (q (w 0x2124225825e92a3 0x112e3d882dd05c2 0x129a3b3c4450ecd 0x79c2534953895a) (w 0x255621c80db0872 0x111a4abc4390d85 0xb340bf42fb85f6 0x111e204866e82ff))))) (q (q (q (q (w 0x125a4acc4450ef5 0xaac12f495b8892 0x7aa3adc4270eb6 0x10e447141eb8872) (w 0x2576208894e91c7 0xe24afc05102d1 0x113c167403987f2 0x10c417d843492c3)) (q (w 0x12f426384f30242 0x12cc4ae41218976 0x13402484b885f7 0x13603a819c8093) (w 0x109a218c4af094d 0x178c2bd44b987f2 0x131e182875a897b 0x1eca279c293128d))) (q (q (w 0x10e443b475b80fa 0x257614388d890ef 0xf2a382c0930e09 0x1c9c39a895b0512) (w 0x25963b488d892c7 0x10a23c2c2e10f09 0x1262214c3d105c2 0x1e1441647cd8f9a)) (q (w 0xf4c1a6847e8f0b 0x144110482d83ae 0x1b7c3a9869e92cf 0x1d4e0e3822c8dbf) (w 0x25a6354840b0cc5 0x25ae22b845d0d61 0x20324b6c1790ee5 0x10c370480d8086)))) (q (q (q (w 0x20fe0a5883e92df 0x44003800d119d 0x1a12467c501025e 0x162c2fa89718b3a) (w 0x90c18d49738ad2 0x10c289431b847e 0xe2418880da92eb 0x82626182088623)) (q (w 0x130e232845d0be5 0x161a02ac14d00a9 0x104420385830922 0x25de46485048923) (w 0x37a4bcc0510dc1 0x16c0b8497b8086 0x156c2ce867692fb 0x2606200868092ff))) (q (q (w 0x15924c1c9750dc1 0x243434249858b3a 0x102c2008660921b 0x143c163851c930f) (w 0x103c34948cd919a 0xebc31f865b0fc6 0x1a124c4c3ad04b2 0x179a4c5c5690f7e)) (q (w 0x186a4bfc57f12fe 0x18ac3148327108e 0x2440e381ac931b 0x26461938684931f) (w 0x34e06980cf03ed 0x11e41828289069d 0x4ec3a7428988f6 0x101c340434f8012))))))) (q (q (q (q (q (q (w 0x1dbc434852888f3 0x1dbc0e4852c8a53 0x178c04385248393 0x1e2c2534087861e) (w 0x11fa434c58d0edf 0x256c0cf4993879e 0x33e10780bf019e 0x14024c1c9830bc9)) (q (w 0xfec01e49958e3a 0x2c03b815501ae 0xf64ad8499033e 0x176c03bc96f0a11) (w 0x67e4a2850081af 0x23524cbc4490d91 0x1f3244cc95b1132 0x14024ccc15507f6))) (q (q (w 0x1d5c280499b8cf6 0x267e0cf80a9133b 0x15f44d0c7c50a8d 0x38c08480769347) (w 0x1dc2ce855080ef 0x38c2b985db0c36 0x269638e87fe80ef 0x7d24d3c20f03ea)) (q (w 0x1cda4d4c9450ffe 0x3406149ab91fa 0x121c35449ad8022 0x25144d649af8906) (w 0x26ce3ff81fa9363 0xc944d8c9451362 0x26643e385e6936b 0x1c740fa89a91092)))) (q (q (q (w 0x1cac06180130162 0x268c2bf499983ee 0x20142a349999332 0x26c24d1c57d100b) (w 0x26ca4d4c99f134e 0x219a412c5e5104a 0x1ffc0fd80b10f8e 0x1dc4d18757104a)) (q (w 0x25fc054858d01c6 0x269c4da89991352 0x129a03bc0e3133e 0x210427240a99232) (w 0x2672412c483135e 0x19fa433c07703ae 0x4bc0914919902e 0x219c0db87f9001a))) (q (q (w 0x1dc0eb87570eb2 0x12cc310850080ef 0x219c343850090cf 0xbb437f862890cf) (w 0xdb405a836105ce 0x126c25985730aa2 0x1c2c43389a7125a 0x10443be407780ee)) (q (w 0x1dc1c085a28dff 0x186c0e385b280ef 0x1b942be86850bca 0x263c4b785208b67) (w 0x17142c680e30b22 0x38c06b86e50322 0x25b427f40d78b1a 0x15cc2b7877d8b16))))) (q (q (q (q (w 0x1d0c071810901ae 0x35e2e2858d00ee 0x6444c789710ad1 0x1c5443d48678dca) (w 0x219e3a1838110ce 0x25be2a8859d0bb5 0xc9c3e2486790ce 0x35c433858b0a8e)) (q (w 0x1d0c2e280e30b66 0x19fa06bc19100ee 0x16ce206847907f2 0x1e5c34083f91231) (w 0x1a0c28983270b66 0x219e4b5858d0d0a 0x246635783f90d55 0x120c2538407081a))) (q (q (w 0xfe428d49718d62 0x90c00c497f8a3a 0x13a427584d5098a 0x11142348143074e) (w 0xdac1b482cb092e 0x25fc1c486c106ce 0xc9c2038411081a 0x129c00388248033)) (q (w 0x163443389710032 0x83c36b871d12d6 0x189c1fc86248287 0x129c165c407081a) (w 0x25ac30d86290906 0x161c1fc858488d3 0x129c274c407081a 0x50c2be85890906)))) (q (q (q (w 0x42410786d708d2 0x25ac2e2858d01c6 0xa6614c83ee8287 0x1592234c7c50ac5) (w 0xc9c23483f90f8a 0x23f41f646c19232 0x7cc278832708d2 0x101c20686c10dae)) (q (w 0x20443584825832e 0x20443e2856690cf 0x65c4b58867064e 0x1634071899b104a) (w 0x65c0ca81430b8a 0xab403b874301ae 0x50e193879681af 0x2440e3826f0ed5))) (q (q (w 0x17442f886af09ce 0x171420382cb09d2 0x14840bf891884df 0x1e5c356417f87ea) (w 0xb342f8476b8a3e 0xc9c3b9838d0a0a 0x50c313417f82fe 0x5fc0a1c62b0a12)) (q (w 0xfe41f4817d04de 0x1cac05f815507ba 0x83c24c81f703ea 0x1634071810901a6) (w 0xb64371417f8b8a 0x16cc34081c704df 0x171434285e50c36 0xc9c23442cd880e)))))) (q (q (q (q (q (w 0x219e4c285f0904b 0x101c274882507f2 0x144474825881a 0xe7441b85b1057a) (w 0x219c2c342bd8702 0x1b8c0e3887a906f 0xb644b98327104a 0x1b8e2c68407106e)) (q (w 0x189404882bd1319 0x15cc2ed82cb0c46 0x104420682cd0dc6 0x99215ec5c50b1a) (w 0x19f418c846f04c2 0x71c0d781310266 0x179430d8091064e 0x986372857d0d0a))) (q (q (w 0x20da132c1c70da1 0x121c132856307f2 0x21ec372859d094e 0x9942b242cb864e) (w 0x21ec0e3859d04de 0xc9c4d083270596 0x15ca165c58d12e6 0xaf413082cb12de)) (q (w 0x1634071817f0236 0x35c03b87430b8a 0x29605288ce82ff 0x1d643fc800d0b4d) (w 0x29633d80a50cf6 0x2920a8c1510531 0x13a2052c17f01ae 0x1e943b540198032)))) (q (q (q (w 0x25ac4b883270032 0xfe41f485b10286 0x1cac24c80bf02aa 0x34c10781f703ea) (w 0x17142c680e30212 0x34e18884a68033 0x1634203840d0d81 0x1efc28685628287)) (q (w 0xc9c4d0829988ae 0x1cac0bd8786857b 0xfe43df84ef0aca 0x25c04982bd100a) (w 0xec40a188cf00fa 0x11a20a1c3270b1a 0x13ba15ec58d081a 0x157c46780970126))) (q (q (w 0xb2e260869a8127 0x1f417382ed119e 0xdb405a87bf06c2 0x127c15e81510126) (w 0xc463c78494857b 0x1f40dc81bf109a 0xa6619384570532 0xa640a887c50125)) (q (w 0x50c4d08327057a 0x24e07184f1064e 0x1efc0a1c07d119d 0x24c31085730aa2) (w 0x35c0bf80a50032 0x17141c082ad01c6 0x1a3200cc0770e86 0x1de3af840707f2))))) (q (q (q (q (w 0xe042d180191259 0xf601e81f68033 0xfb2049c69b126d 0x1f5a052c8fd0ffe) (w 0x641c140d782f6 0x101c1fc866082a3 0xe2a0bfc4130f16 0x121c32f4299919a)) (q (w 0x143431242bd8cae 0xfa61b387f08633 0x11a6332896d0a1d 0x101c330446f8bc2) (w 0x48c0db44e98826 0x20422e2c007001a 0x1c7448546c188ba 0x1d661bd870e8dc7))) (q (q (w 0x3423b5c25b04ba 0x16dc2c247878826 0x5f60be81648f1f 0x15423ebc0511029) (w 0x15cc30d88b5102a 0x159405a86808fe3 0x209628089b2900b 0x185a426c2750645)) (q (w 0x237a234c5e108d2 0x13a432e88678312 0x1fa243dc41102fe 0x1974331888f8892) (w 0x1bfe25386ff08be 0xaf433183f911a9 0xa6237fc6ff0906 0x1bfc46686610dde)))) (q (q (q (w 0x185c287817910f6 0x11c07189130bc2 0x1bbe107833d0b1a 0x117c28c888f0a3d) (w 0x25fc46a46ff88c6 0x129c24184870a3e 0x104c46485130dfe 0x25dc2c68299082a)) (q (w 0x232428446ff867a 0x120c1a981a490f7 0xe9434c867908be 0x138426f824f09b2) (w 0xa7417e827b0666 0xacc15a838d0482 0x7e20d2c4130592 0x5f201ec20f007a))) (q (q (w 0x7d42b5814507f2 0xd9c24c803d019e 0x83c37784130dfe 0x5441a1811b008e) (w 0xcf42c6801901c6 0x1bdc3b38494807b 0x121c161851b12fe 0x116420a84a70716)) (q (w 0x23242908513038e 0x21ec209820f12ee 0x11a419e858d0532 0xdba067c33d0b1a) (w 0x1dcc48c417d8cf2 0xbf413d817d0526 0xe3406b8241053a 0xb240bc82b3056a))))))))) (q (q (q (q (q (q (q (q (w 0x25fa0bec3f50826 0x71c22c86d10a1a 0x104c0be85210a26 0x23a20bec3670932) (w 0xfd420980af01ae 0x5f428285e50592 0x129a057c3670932 0x142439882c906aa)) (q (w 0x33c20980af0c36 0x11c065820f08d2 0xcf42c680e30236 0x22fa01ec019007a) (w 0xf6496803d0966 0x8bc25b80cd01b9 0x21b2057c17b00a2 0x35e2c380cd900a))) (q (q (w 0x1ffc0bec9ad03f5 0xd0c3b5819f03f7 0x8b20cfc1090706 0x20f436b424f840a) (w 0x10440bf865d0932 0x29213dc62f0f16 0x129c15e829987f2 0x1164084876b04f6)) (q (w 0x19843b485e10cca 0x185c33281c70da2 0x9ee3a180e30bc2 0x1b440e380af0ad1) (w 0x179440a854c815f 0x2be02880af053b 0x11642ac85b70ac5 0x125416e877685fb)))) (q (q (q (w 0xcce1fc84b90932 0x71c118817305fa 0x205434242fd8ad2 0x30a1aac05106a7) (w 0x1c60aa81f900e2 0x11aa127c24f0975 0x93a1b7c3ab074e 0x16dc322424f896a)) (q (w 0x4740b4438d8c6a 0xe34127411d823e 0x1c4014836f023a 0x6444018089011a) (w 0x5d40bb83330ad6 0x71c22c823102e6 0x14420982fd06aa 0x2bc066829d0b1a))) (q (q (w 0x1fc445c858d00a2 0xa619e858d0e86 0x1c602883530ad1 0x14403887530539) (w 0x15bc3a9858a80e3 0xa40fe87f100e2 0xa619e858d0e86 0x156c2bf87d70ced)) (q (w 0x4240cf827b0052 0x38c19e858d007a 0x51445140198032 0x144a01ec9070eca) (w 0x26401e40718a1a 0x22604c88ce807b 0x46c00c820f0e3a 0x1dac467408d82a2))))) (q (q (q (q (w 0x640a880af8132 0x141a00cc08d0212 0x122c069408d901a 0x1ecc283411d817a) (w 0x5463cf80430122 0x8840cfc6e10bb1 0x16344c18151049f 0x1194361850684f7)) (q (w 0x93c2c6879f0086 0x9ec2d1424f9306 0x22e400c80e304f7 0xb641fc85c0853b) (w 0x1834304860b0667 0x19f416c85c0867b 0xd4e20885b308f2 0x17b42f883330bdd))) (q (q (w 0x103419e83530f2a 0x153a1aac4070822 0x1764300836f8b3a 0x224425c8680871b) (w 0x156404887b8874b 0x201c2a643a78bca 0xe9c08e848b06da 0x16342598355071a)) (q (w 0x19dc3ca860286ab 0x1b541aa85e7071b 0x124425343558b46 0x122c101836d0966) (w 0x15f42a3857108ca 0x4241aa857f0ade 0x1b542c680e3053a 0xa761c180190b46)))) (q (q (q (w 0x17642fe89790ae1 0x1afc3dc8554874f 0x3721d5c8b90122 0x2342b844698166) (w 0x2504289408d8bb2 0x11ae3be80910f2a 0x17942b789490a09 0x234235c74308d6)) (q (w 0xa7436a858d01c6 0x1792248c0190b46 0xdba25bc54d10e6 0x1b542c682610f2a) (w 0x372130c743071a 0x1c5425b436f82be 0x9862d182610bce 0x15bc2b882030ea5))) (q (q (w 0x1b5413085470b16 0xa7424881090e86 0x15ca130c01901c6 0x38c2ed861b0f2a) (w 0x6413085a30bee 0xaec36582ce84c3 0xfe414ec6f7089e 0x182430583cf0e72)) (q (w 0x101c208840d0c1a 0x23f4364438d8eae 0x183c2248727068e 0x75c1c684a70906) (w 0xbc436444918c02 0x1c9c39a80a7068e 0x1174304860f0892 0x75c2d1849108c2)))))) (q (q (q (q (q (w 0x163436a82610706 0x4fc0e840a78032 0x8c40b38205040e 0xf3c14e413f845e) (w 0x146428d897f0e72 0x11e20e8c7570a3a 0x219c33e42058442 0x81411084110b66)) (q (w 0x104420681d10086 0x75c2c680e3080e 0x256c411851e840b 0x81e245821503fa) (w 0x146428f84490e71 0x1754253846108ba 0x122c08e8367040e 0x1634071804312ea))) (q (q (w 0x117440d420783ae 0xd1c12686c8853b 0x1d5c393844912c6 0xbc4110868285e3) (w 0x75c10a81fd053a 0x5e41108512853b 0x46c1028207053a 0x168c36a858d01c6)) (q (w 0x46e05382610032 0x1d342b283330ac5 0xdbc10a42058406 0x10341a980bd040a) (w 0x8162c684070822 0x1f6c36c819103d9 0x224434087b10972 0x8542c6817302f6)))) (q (q (q (w 0x2ce2ac82030166 0x7f44ad88230acd 0x1582103c48b042a 0x159416c87b10fb2) (w 0xdb4103817302f6 0x2cc245811d06ce 0x46c08482050167 0x168c36a858d01c6)) (q (w 0x29c13081d70032 0x29e49688b90706 0x247208dc0191175 0x29433f420782be) (w 0x986206867b0b66 0x145c4bf80a50a35 0x103420386d51292 0x46c07182610b1a))) (q (q (w 0x20a214ec0190b1a 0x1a142ac83271256 0xc9c43942f18ed6 0x1f32199c6af0aca) (w 0x15a42b1832707f2 0xccc11781fd0406 0x1634206840705e2 0x16cc448842685e3)) (q (w 0xbc2199c17308f2 0x38c14e8109040e 0x1b542d180a70236 0x129a103c0190b1a) (w 0xbc61fc829d8db2 0x7f448683670932 0x1a04117868508ae 0x1a1428983270f2e))))) (q (q (q (q (w 0x16ec4a4852086df 0x1b0a1b7c36f0916 0x5e4290851308ae 0x209c2ac436f86de) (w 0xdb42dd85688923 0x124425bc48b023a 0x115c17884268923 0x5cc34288910d02)) (q (w 0x124425b82f182f6 0x46c103836f0212 0x168c36a858d01c6 0x145208dc0a70032) (w 0x1b542c680e31292 0x1e6c2ad42078c06 0x19dc07182070212 0x12e2103c0190c06))) (q (q (w 0x1a3410381731126 0x129c2c684070ebe 0x133430186770916 0x29c00c86d50236) (w 0x46e0f380dc814f 0x81e33084b90cbd 0x29e45c80a70705 0x29c1b7c4b31259)) (q (w 0x22140dd40a7917e 0x124627c8912884f 0x11c24844b78826 0x14044d544918702) (w 0x12cc46481a50977 0x17920d2c94508ce 0x69605181a512ce 0x694266c9670a25)))) (q (q (q (w 0xe04023830f0922 0x8c09e41a58686 0x11ec0dd81a10646 0x2640eb88fb0dfa) (w 0x8e2c68343034a 0x696259838108dd 0x11be1c08047096d 0x8540f2c1e502c9)) (q (w 0x12de0bc84b301ba 0x22ec2378491099a 0xe0402386d501c6 0x11be05380190b1a) (w 0x180c32c89670ced 0x1634071846f0923 0x11be05383810032 0x17f430087d70a9d))) (q (q (w 0x8540ae81ee899b 0x22bc2aa848b0406 0x12cc1c080511226 0x11642b4415d923a) (w 0x64447d41ef8a9a 0x5742664215837e 0x6436a858d01c6 0x11bc08480a70702)) (q (w 0x642c680e30922 0x23ea084c0a70702 0x11be11681bf0b5a 0x186a084c1091171) (w 0x17dc2b988b50442 0x163405383810212 0x137200cc0e30032 0x1792053c69f1082))))))) (q (q (q (q (q (q (w 0xbfa084c6670122 0x12cc38042ff91fa 0x1ada248c17901ee 0x136607b84b30436) (w 0x137e259821b0d81 0x91e1268247077d 0x1282270c20f0e35 0x2262286c38906b2)) (q (w 0x8c21a3c727068e 0x167607b84b30436 0x1a0a137c3f904dd 0x16b64d7867f0902) (w 0x1dac0fdc50103f5 0x24ca270c4e10b67 0x17822ddc0070022 0x243c26e46bf8f8e))) (q (q (w 0x1c00888fd001a 0x3dc3ca85f08d97 0x243c34946d5880e 0xd4c36a86cb075a) (w 0x168c07b827b067a 0x16342068411080e 0x28219ec4e10706 0x97c01280ad000e)) (q (w 0x286424847b089e 0x184020880b00a5 0x442d180a10076 0x2254261829c8077) (w 0x3c00982491112 0x11ea029c24d0496 0xb4412f8849089e 0x118414e406185aa)))) (q (q (q (w 0x18401d86cb0532 0x11b201dc5a300a6 0x1644232809112aa 0x9ec01d81bf1176) (w 0x86c25980f70b46 0x19ec1b3811c8077 0x86c01d870f0c0e 0xe0c2d180f70966)) (q (w 0xee2708019067a 0x1712029c19309c9 0x75c3ab80618a02 0x4bc0eb87570022) (w 0x93c2c6403b8076 0x28607b84b30436 0x3dc1c687950b21 0x1e5426c8504849f))) (q (q (w 0x544127819f037e 0x16341aa80a11306 0x138401d85a301ee 0x3dc45886be8143) (w 0xeac234854c82a3 0x2840a88051074e 0x168c07b821b0b1a 0x2472050c03b09c2)) (q (w 0x10341c681d10086 0x86c2c684070822 0x4fa0a8c1d701ee 0x141c2a781790086) (w 0x12cc10d85930c0a 0x137c2b3413f81ee 0x7f410183470ab2 0xdb408e419f83ae))))) (q (q (q (q (w 0x67c248851309fa 0x16340518151027e 0x119c07b84b30436 0x8141c640a3834e) (w 0x3dc259821b0b1a 0x183c1dc8726827f 0x1b6c05a80d30906 0x12cc10d86010a9e)) (q (w 0x28c09f80b301ee 0x3dc259821b0b1a 0xec050838303ae 0x182a01dc4e10b46) (w 0x101c206860d04de 0xc9c0e3850d10fe 0x176430086110122 0x3dc259821b011a))) (q (q (w 0xb3435c8590811b 0x168c373808d08d6 0x28607b821b0b1a 0x21fc24587730d09) (w 0x28e07b84b30436 0x21fc36c848b0749 0x28e051817302f6 0x1794059c48b10fd)) (q (w 0x163404680a10146 0x2361c186e70b46 0x64424f816103e1 0x1ecc03e81b909f2) (w 0x98405e88dd037e 0x22ec10d858d01ee 0x236270803b011a 0x2340af84f90665)))) (q (q (q (w 0x236270858d1176 0x1282050c45710fd 0x372051c1e701ee 0x4b4051808b0092) (w 0x7fc0f388dd039a 0x8bc07b821b0402 0x3dc259821b0142 0x163431a85a50cf2)) (q (w 0x86c2c684b305e2 0x22ec27884570166 0x138401d85a3011a 0x3dc10d811a8077) (w 0xee01d83828093 0x22e1c087870b19 0x6a42cf408d8076 0x3dc259821b0462))) (q (q (w 0x1c6c10781fa8143 0x2ce1a189450147 0x46e217824d0895 0x118c22f867d0d06) (w 0x5c3b1412d928a 0x374058887103f2 0xea00bc87501be 0xc3412f40b38166)) (q (w 0x2ce05984f0827f 0x16720a8c45910fd 0xfe44b2415f838e 0x81c330850f05c2) (w 0x57c0b9817b02f2 0x71c0a882bd090e 0x18bc07b84b30436 0x196c46741618cb6)))))) (q (q (q (q (q (w 0x5842f080990702 0x1e120b0c3811226 0x16b20cfc429106a 0x1e140cf83f9061a) (w 0x68c27b81330cfa 0x7f401480cb0412 0x19ec0f1838101ee 0x5d431b85a50cf2)) (q (w 0x1a040bc851310fe 0x57c0b9817702f6 0x16340b085e508b2 0xec04680b308ce) (w 0x3dc25985e50ea6 0x1642065c21b0166 0x3dc2598231038e 0xe74138415f8436))) (q (q (w 0x5a409881330d42 0x7e40cd814509ce 0x1ab442080dd0162 0x3dc10d80cd0d4e) (w 0x2572066c1fd00a2 0x29c1fc84b90012 0x67a053c8ef0d3e 0x66c18680a70e9e)) (q (w 0x29e1c080cf11de 0x12cc10d82fd09f9 0x1d3c3c2417581ee 0x29c2d686a307f2) (w 0x4c40998175019e 0xd640fc814502d2 0x12cc40a80dd0162 0x7f4028846701ee)))) (q (q (q (w 0x120c06688ef02f2 0x5ec1c08151090e 0x584065815f02e6 0x2cc10d858d0076) (w 0xd3c0cf40a7811a 0x1ba422985f3061a 0xe0407b802910fe 0x17ac0b981fd08ce)) (q (w 0x29c282817b0be2 0xec0b0815f02f2 0x3362c6808d0166 0xb7446c824d0535) (w 0x17bc1fc84b9050e 0x17c428280cd090e 0x5ec0bc80a70bd6 0xe040fe815f02e6))) (q (q (w 0x32c2c6803b0166 0x12cc10d8752814f 0x72c00b40cd81ee 0x5e02880f70436) (w 0xe04014820f08da 0x5e428285e908ce 0x3dc2c785dd0e02 0x32c05380cd0966)) (q (w 0xec04680b302c2 0x233a014c21b0b1a 0x1a6c48440a78cf6 0x86c11887a5037e) (w 0x233a065c0f70966 0x21fc22980cd8d36 0x14404c81fd007a 0x332067c21b0b1a))))) (q (q (q (q (w 0xf405380cf0906 0x86c2c6805103fa 0x22401440a78132 0x2ba044c03b0cf6) (w 0x5c11640af841e 0x114c2dc864d0d32 0x14401e80cb10fe 0x29c2c684b30132)) (q (w 0xa4057821b01ee 0x234059858d02c2 0x33200bc0890076 0x2bc04c821b007a) (w 0xa404480170906 0x234059816100a2 0x1a0200bc03b0b1a 0x2840b9817b025a))) (q (q (w 0x3dc2c6802310fe 0xa61a189130c02 0x1b6424282ff0d05 0xa630085e50052) (w 0x68400d813d0645 0x23ec23d81bb015a 0x26400dc1d70dfa 0x22c34283430052)) (q (w 0xf61c080d08053 0x8e07b80230a0d 0x1824307811b0c19 0x5e40118967128a) (w 0x118c22f817302f6 0xd0c07b858d0142 0x8c4b385d88047 0xa401e80f710fe)))) (q (q (q (w 0x6401d80170116 0x259c30840238b1a 0xa401e80f70046 0x163400c803b002e) (w 0x22624588ba8047 0x6e04c83430035 0x6c30889670cc9 0x6401480890046)) (q (w 0xec1c080f70b1a 0x104c0a84019802e 0x1e1200dc9130bca 0x197443f84e902fe) (w 0x178422c815d05f6 0x17f4317865b034a 0x119c1c080f70436 0x5442ec402383fa))) (q (q (w 0x8c014c9670826 0x11b2011c01b01ee 0x12cc10d85e1038e 0x3dc00d80230052) (w 0x144024401b8702 0x18042f287531226 0x163400d80f70966 0xa6430640238436)) (q (w 0x71c30384b30da2 0x1b64011848b0bb2 0x3dc10d858d0036 0x8e209887e8037) (w 0x14420981e501b9 0x1a02014c0f70436 0xa40b9817b033e 0x114c33e8683061a)))))))) (q (q (q (q (q (q (q (w 0x1564289802308aa 0x86c0fe8203096e 0x104c31b867b01ee 0x182014c91300a2) (w 0x19ec0df88fb0332 0x8c22986830c6e 0x1804014822d1226 0xa607b84b30436)) (q (w 0x104c04c81bf084d 0x86c11883810bfa 0x17f402880f70966 0x8c2c640618702) (w 0xc342fd819e8047 0x115422986090c1e 0x5e430685070046 0x1334030817302f6))) (q (q (w 0xe0407b86070bfa 0x7f410d858d0036 0x1844b3803c80c3 0x6400d802901ee) (w 0x1862c6803b002e 0xc343a085fb04bd 0x114c304860f0852 0x5e4283802308aa)) (q (w 0x21bc380860d02e6 0x12cc30385fd099a 0x86c2c6838101ee 0x11b410a81ec8047) (w 0x8c05e84b30436 0x6c2c6802900c2 0x6601d80170032 0x86c46981e901b9)))) (q (q (q (w 0xb7409f401b893e 0x12e4143851302ba 0xfe400d817302f2 0x144024886f0d02) (w 0x19ec48986370d06 0x1b6445d848b090a 0x3dc01d80170032 0x24b410d858d0966)) (q (w 0x661928846802f 0x1e2200dc4ad04c9 0x1a3434484950072 0x101c208875f00ee) (w 0xa618f87e68047 0x22e201cc7bb0d11 0xbac1b04017802e 0x4c26e403b86c6))) (q (q (w 0x71c3324049801e 0x71c27840618bc2 0xdb442b40778b22 0x1c00884ee8113) (w 0x1174351408b801a 0x8ba046c7550cde 0x11542c140a18432 0x4427340a78b16)) (q (w 0x1552056c00d000e 0x122c2be40af8202 0x10f4026843e8167 0x196420981628197) (w 0x7d421b8494819b 0xf9c1f0814507ea 0x240a067c3970746 0x121c176819308ba))))) (q (q (q (q (w 0x5e00b88be8237 0x1542096c5010e6d 0x51c3f6413d81d6 0x5461b68344827f) (w 0x4445c8053027d 0x22ec003800d1222 0x117c27240538b22 0x1644003800d0022)) (q (w 0x117c22d85ec82bb 0x57c43c85f282bf 0x1aa20b0c86902bf 0x58e212860f0912) (w 0x134a0b0c5ad02c1 0xe6433081698936 0x183434084af028e 0x38c06b4175895e))) (q (q (w 0x5d41068675046e 0x198435686a10d4e 0x35e257878b024e 0xe6425581690cc9) (w 0x5a625585d70d0a 0x61c0bac04702cd 0x5a40bbc8db02e6 0xc2c49c86ab0d62)) (q (w 0x5c25580d70e7e 0x35e0b0858d0f16 0x4cc0668417123d 0x336093868d0bce) (w 0x8dc0b9811502e9 0x334301820d11b6 0x1962066c5e70266 0x19dc0a3839909a6)))) (q (q (q (w 0x5a40bb860282d3 0x1a2409980cd0e7e 0x35c34585e70d1e 0x1e2c00b81610936) (w 0x58c25340cd8b1a 0x184206bc15f0f16 0x24b20afc6b10356 0x1d14185815f0956)) (q (w 0x6fc0ec878101ae 0x3362c68017019a 0xe8c26583af00a5 0x58c434405382c6) (w 0x117c2f5815c81af 0x1e0400b415d81ae 0xebc3ff415d82ba 0x57e10584cb1096))) (q (q (w 0x24540fe87610469 0x1a0c0ec8051017a 0x35c22c86b10b12 0x5c0b1860f028e) (w 0x198c2f9858d0f16 0x1a0a06bc15d0d52 0x57c2b3858902a2 0x57433186a901ae)) (q (w 0x35e06683a3002e 0x179c34784810f55 0x16343c580d70d16 0x1a9c09386aa81af) (w 0x334029858c82bb 0x1f3c45981f080a7 0x17c430681470326 0x163434281d9024e)))))) (q (q (q (q (q (w 0x12bc255815d0936 0x14e00b80d700a6 0x14c35681270d61 0x35c00b84af0956) (w 0x19dc09f857e80a7 0x180c34781930936 0x1634029868b0bce 0x14e00b878101ae)) (q (w 0x1c9c39a834d07ad 0x16c2066c1d9024e 0xa7206bc5010022 0x334375858d0f16) (w 0x247209fc01700a6 0x15f42ac805101d6 0x1cf20afc6010cae 0x1aac33285d712be))) (q (q (w 0xc2c25587450266 0x1e2c00b80cd027e 0x13c2066c0530b1a 0x5862c8813f88b2) (w 0x58209fc13f11c9 0x5c2c6876f024e 0x132c01283da82c3 0x4fc0148065103e)) (q (w 0x112422688690dce 0x5c10880cb0766 0xa60b080cd00a6 0xecc09fc0070275) (w 0x8dc0ec80cb11e2 0x33402980170052 0x4fc478402982c2 0x1a1422c85e4819b)))) (q (q (q (w 0x1c8c0f78815027f 0x1c9a0b1c0470ede 0x23340b181d910d6 0x58e071810b022a) (w 0x5840b188fd0051 0xa6029858d002e 0x58607580f509f9 0x13c2014c6d90051)) (q (w 0x11240654163824e 0x12ac47e81630e7e 0xa602980170052 0x83438e85010ad5) (w 0x16c2014c0170052 0x51c35340538a02 0xa449641638c1a 0x5a63b587468053))) (q (q (w 0xa40bac1d30f9e 0x3fc27f4029802e 0x1442b840ff82c2 0x83411b41618bfa) (w 0x172a019c21f0066 0x174c2818045094a 0x22e411385cd0b92 0x5c0148033022a)) (q (w 0xce40a86008053 0x1ee20bbc0eb10ad 0x23f40a9417f81d6 0xcc2a7419b87f2) (w 0x4406588b68067 0x23f40a983b1091e 0x2ce0598570833f 0xec43ff800d10f9))))) (q (q (q (q (w 0x68601488fd02a6 0x68e47e816b03f5 0x23f443e816b0ffd 0x6320d2c84102d7) (w 0x63611b8235022a 0xa40d0820d0349 0x68401481a3002e 0x686073855a8053)) (q (w 0x6a62c187bb0b15 0x1b9c278840d1251 0x1b64093892d1222 0xa41c083f10b1a) (w 0x10c427341ab802e 0x119400680070022 0x84449685910ed6 0xfc40d5875d0397))) (q (q (w 0x1b641c085a3002e 0x1cfc25341cd8052 0x1b643e781d90dce 0x7960ec878283a3) (w 0x129c37283470985 0xa41c081e507e2 0x7963ae801707e2 0x4540b989230a39)) (q (w 0x161c0ec8237046a 0x12bc39f860d02c6 0xfc42c681d103ca 0x1b641c085a3002e) (w 0x6ac3ae81cd0052 0x58e0cd8115925a 0x440e5840709cd 0x1dac242800d000e)))) (q (q (q (w 0x1634108819f1176 0xe042d1801707e2 0x4560b181150052 0x121433d80d70d05) (w 0xe0445d88fd0916 0x1cfc1c086e7094e 0x1a5c47e80cc81af 0x76406b84070ba2)) (q (w 0xfc42c680290f9e 0x35a066c163002e 0x4540c683f103b2 0x35e00b802902c6) (w 0x15942c380eb106d 0x35c203802308f2 0x454066818d03b2 0xe042d180170b1a))) (q (q (w 0x5c3c081630052 0x15f41b685468047 0x5c0ba80228053 0x7dc39580c2802f) (w 0x47449880d28047 0x15040828626819b 0x3dc078852c81a7 0x14dc361852a81af)) (q (w 0x3dc0828524822b 0x14dc245852a82c7 0x17c422c86ae82eb 0x1124144895a831b) (w 0x14dc24185428337 0x129c194850c833f 0x1b4c28f41ab810a 0x72e194845d0d5a))))))) (q (q (q (q (q (q (w 0x72c0e6c97b0a21 0x4c402181668397 0x1f404281bb0a22 0x56c00b819b0396) (w 0x37a021c173070a 0x73411381ab12ea 0x19ca0b3c381044e 0x59c04286671022)) (q (w 0xe040cd82270086 0x10e1c2815b002e 0x67c29a88230a85 0x8dc0cd810f0086) (w 0x5c0ea83bb097e 0xe04113838502b6 0x115c27840438422 0x23f402941678b46))) (q (q (w 0x4445e40538022 0x89c0d5819b8cf6 0x14320cfc1670b46 0x14ec19584a70286) (w 0x14d42a284570a6e 0x67c1c2815b002e 0x22e41c082270086 0x50e07885268087)) (q (w 0x5c021819f9172 0x1d1a021c38502b6 0x1efc33341cb83aa 0x7364c584570aae) (w 0x74622b80850a89 0x7662ab87c50ccd 0x72c19581cd03a2 0x1dac113815b002e)))) (q (q (q (w 0x5fc30041cb870a 0x45608a81ab0ab2 0x14dc0ba836d0199 0x76408a80850a46) (w 0x1dac0fd83850656 0x7540b440cd870a 0xe0402181cb019a 0xe140ad8017044e)) (q (w 0x1494014879c819b 0x56c00b80cd0af6 0xa61c280430702 0x33607880eb0a45) (w 0x33429280fb0a8d 0x5c0218029019b 0x139a014c38502b6 0x4400680070eea))) (q (q (w 0x103447e87ff1222 0xa41c2876b080e 0x45638e87468087 0x1a5c05641698422) (w 0xc420bac407015b 0x844278891107f2 0xe041c280170656 0x56c0b481bf02ea)) (q (w 0x10c014840d0946 0x8440ea81148053 0xa645f80430052 0x10e29983310cc9) (w 0x1c02888150b4d 0x3440458011001a 0x4561c2876b044e 0x22e20b4c4871105))))) (q (q (q (q (w 0x56c00b80cd022a 0x21b40684115870a 0x5d610886e30162 0x14445d82210335) (w 0xcc4308417f81a2 0x89c0ba817e8357 0xcc427d4115822a 0xe2c02182c90a42)) (q (w 0x50c08a41758712 0x22e41c2815b002e 0x16ea014c029117e 0x6ac29541158a2e) (w 0x5fe42b86808287 0xe2c02182c70d75 0x14920d5c3850712 0x13ea081c0f50206))) (q (q (w 0x40e08184ff01e2 0x72e2b484570aad 0x73629980fb0aa9 0x7462a080fb0ac9) (w 0x1a8a0ecc3f902a5 0x14820f2c45308aa 0x116c35841e788aa 0xdea0f2c1e50d4a)) (q (w 0x1c48041e98422 0x4520f8c00d025e 0x2d430041f981ea 0x1ee43d9855883ff) (w 0x22e2af808a840b 0x1a4a103c2290051 0x11842ab420988aa 0x1154355420b8ac2)))) (q (q (q (w 0x89e1bf80d0842b 0x22ea043c1a7010d 0x10e448b4235841e 0x1ae036806a849f) (w 0x7120d7c465035d 0x86435b41c5842e 0x996477875084c3 0x2472137c4830865)) (q (w 0x122447142718872 0xa261d4829e84f7 0x59200dc2230035 0xf7406741658826) (w 0xee241803a819f 0x249a0d7c225035d 0x119413742238872 0x9be47784c6844b))) (q (q (w 0x18c214cc0eb1029 0xa7611f864d066e 0xa7e28884570a41 0x144a166c173105d) (w 0x10f2168c5070916 0xc6c31842d58496 0x1a84207866085bb 0xbae25382e18d6a)) (q (w 0xbc635484090d45 0x196217dc4470ce1 0x208217ec689081e 0x6842bf430b808a) (w 0x19fa07fc0ff0a2a 0x1a220d0c67d0812 0x1e64407430d8d8e 0x102c32e431183da)))))) (q (q (q (q (q (w 0xcc6280843e863f 0x1a32199c0b702d1 0x58c2b94337861a 0x250c2fb40d781ae) (w 0x52c0be433d8872 0x264382414b832e 0x17f4361865682fb 0x165424585a6868f)) (q (w 0xd3e245861a869b 0x110209ec13d0ae5 0xd3c2fb42f385e6 0x40407b8546869f) (w 0x3dc2bc413d827a 0x3dc1a743538c2e 0x102427a434f8166 0x103c2fe435589ba))) (q (q (w 0x1d403743598c12 0x1d6465861680df 0x197a18fc31f0d3d 0xc7e18f8409081e) (w 0xdb62c281690af1 0x18821c6c0f7117d 0x5c21ccc58101ee 0x175440c41718ffe)) (q (w 0xbce22682f2874b 0x2512013c0270519 0xec4211428d8676 0xa0413a43a7875e) (w 0xa0604384bc84eb 0x97a1d4c1db0ead 0x22221d5c6970c96 0xee6126824b0026)))) (q (q (q (w 0xa6a03dc07b0155 0x11642f743bb87f2 0x261c20286a687af 0x5960a3816487c3) (w 0xfc62c2892f02d1 0x3ce07980e909f9 0x105e2be878f0af1 0x1972212c4590b6d)) (q (w 0x1f7a213c66508aa 0x118c2db442f85ce 0x10ce3db857e8863 0x5d421bc68b1142) (w 0x14dc04187c282eb 0x5d42be85e50a26 0x24f428740838872 0x15fa223c5790cbe))) (q (q (w 0x3b6081853901da 0x186a081c3530cb1 0x3bc29c435381ee 0x113621b86768897) (w 0x15621a9c3530af9 0x15ca22bc57d01d2 0x118e2a8852d01ca 0x1aaa234c0ef0a45)) (q (w 0xeb40ab43d787ae 0x185c205862482af 0x19fc205865688d7 0x11e6153854a88db) (w 0x61c0c184470b19 0xa9c440444782e6 0x10e401c8690890b 0x14036884c8923))))) (q (q (q (q (w 0x18ac22a86228943 0x261c1f0865e894b 0x12e649083d6896f 0x1f7c20b44bd8e46) (w 0xbd617a819c882f 0x12fe35383330ac9 0x2442078c0f110ad 0xbd421f44c382d2)) (q (w 0x11a217ac7fb087a 0xd4c1c4443f81d2 0xd7c2c244698cee 0x131e06b838886bf) (w 0x1a2c14983670865 0x253a266c6590867 0x1c8a269c1e30db2 0x24bc1b044d99242))) (q (q (w 0x85610a869e89bf 0xf5a270c9670b19 0x129c09f81ef0666 0x139e0f186d90872) (w 0x13be33b88d10711 0x132e1d683af0995 0x6340f780890e65 0x156c45087f48113)) (q (w 0x3a42bf44f98d16 0x4f609e861d0ab6 0x852281c74309a5 0x105a286c0a71242) (w 0x105e0f186d90872 0x93a1afc7df06bd 0x78c36c836307be 0x155432f8203125e)))) (q (q (q (w 0x97c1848310849f 0x80c0c2842908f2 0x102c3c685630a36 0x1e2c45c858d049e) (w 0x10e41b384d308d6 0x24bc3a181e30db2 0x16fc2378532849f 0x19942aa87110406)) (q (w 0xdf43a184390c2e 0x128c3a184e68613 0x4dc0c280348623 0x80c2df853f002e) (w 0x10e42b186ab0a36 0x1e34490837d03c6 0x15421efc439125e 0xc441ef862502a2))) (q (q (w 0x93c21b830907e2 0x1dac0f186d906ce 0x222a127c92f06fa 0x14cc00b80991076) (w 0x155438882030b7e 0x1d0c21c86170cca 0x23f447f430986fa 0x6ac188c37d002e)) (q (w 0x10dc184808907bf 0xd9c12784b709a6 0x109a044c37d0e86 0xc7c269821502d2) (w 0x1d0c1b3892f0112 0x10bc191408986fa 0x1b6421c80db00fa 0x9ac2bc80bd03c6)))))))))) (q (q (w 0x85418f8346842b 0x10e41b3865b0796 0x2241be874303c6 0x93e1be8502842b) (w 0xf2c184c1850851 0x2f43c686950a36 0x1e2c45c840b0b1a 0x22421c824f096e)) (w 0x215842a 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1867911),(6,1867915),(8,1867923),(10,657604719695413264),(11,15033811097),(12,977344347165614102),(13,4464621008333423632416),(14,7158183480145401471146),(16,181855382048789458900420213348846143520070603411497105),(17,846779546229506194),(19,574469467897426504578755592326),(20,824229107063062575),(24,112163810410637),(25,56220806275486318885855246),(26,1053944579198673062),(28,569520122640089334239401345086),(29,2332724720236450689190755142156294),(30,1761358),(33,9150512885652569923662),(35,113259361722383),(36,126456924520550),(38,116010960470195),(41,16309321942),(42,8670811983992216232071),(48,9150512902143969075257),(50,65289816507427531120648328),(51,14832328853),(52,116560246309013),(53,103366643605651),(55,116010826260627),(56,43526052404094756285038608),(58,8486466157489234174016),(59,136351656190009),(61,534854175943384603354314457224),(65,2765610946135797776964346264117464318813364256),(67,83568722632727),(68,2765623197962846243344595498152018466073698336),(69,1277980),(70,133056343752823),(73,1982578),(80,4722659249833994739744),(81,1867963),(82,15839617252),(83,136354877857822),(84,70730646526257543546126383),(86,1966192),(87,7600761173241754034209),(89,12483256350),(98,12483526811),(99,64080595611984007657504902),(101,1099011914909302966),(102,85772108308513),(103,68613477081142128366411850),(104,1687630),(105,8855301930079440609313),(107,105563317608481),(118,123155504037921),(120,4169401060405050335257),(121,702640711069343775),(127,123155772473377),(129,1008919579114192929),(131,123158188392481),(132,963870381855465495),(138,1179664),(141,34760565381073157854027831),(142,21269879237803231923121725635115089951),(144,1360508812254935739502189928356846109486022690),(145,873790146729820294),(146,873792345753075846),(147,16712081601),(148,124804368777350),(150,136905506980066),(151,195),(157,100067236438150),(158,123158188490785),(159,136351656632410),(161,9150422813660022513722),(164,2150183021712667094620374800023562),(165,73450656099160081296490635),(168,3948040130970779901981),(169,1062978719843827886),(170,128654538793098),(171,129207985881292),(174,1053948423730757738),(175,62266542601563696674619439),(176,927843781712404495),(177,83569393803297),(178,32341680539510592244146190),(179,16644751479),(180,481935743771074586),(181,15772270730),(182,12483739711),(184,125356070977678),(186,337598992448217493003604182726742928482336),(187,4169401060405050335261),(190,6752197464743073595478),(191,8854874055128015036448),(197,869298093920878737),(198,1117024661198004336),(205,90),(206,102266796662930),(207,10201341985),(208,128658296397914),(209,129206442221724),(210,1058459174747725981),(212,74961886894908745120727070),(213,614090802635468669987398058016),(215,391843957598109727),(226,4722659249834464370713),(228,1116998270905163831),(229,1117010365802012700),(230,7600761203479598972961),(232,8855139800492855271457),(236,1085496717980680366),(239,9150454358654328242328),(242,136355684073591),(243,1116971880411881488),(244,8265136757101452337341),(245,549472143847866410),(246,549472143847866394),(247,1116992773615968284),(248,1867943),(252,79171347030047),(253,15302353052),(255,837701418608730139),(258,702593979610554390),(259,869295341987176495),(260,126459206115447),(261,1035945572509343772),(266,185597831067347337889324074891472307693688825777184800),(270,105565600006207),(271,12483674175),(272,409860003831472142),(273,517946396499173398),(274,4280162589091381600311),(275,1843278),(282,12684861498),(286,80273610948675),(291,15571148995),(299,1008927826257715356),(304,4722659247634904252433),(306,1117025214578606256),(307,12027736550504451858438),(308,1121523315976560841),(311,8892326058356624605360),(312,702593979610554382),(313,8523413693231168536710),(314,1049465170840576134),(315,1035945575865442438),(317,576525630670594095),(318,132506990485703),(319,1094503917571219657),(320,963870386016411671),(322,132506923507913),(323,132506990485680),(324,32947139713123221101887532),(326,136904567431383),(332,3579078211952684802062),(333,1062978719843991756),(334,1089988763675459651),(335,1117010364996706320),(337,129207784546474),(340,130307833077937),(350,128656685883470),(357,15369650290),(358,106113610784817),(359,8892357580805304344770),(360,102264246067216),(361,8892389114799325806786),(362,134156727894211),(366,117655663566870),(367,8892357587952331268290),(368,131956832059503),(372,2028466291749516073564784185065478),(373,72544035606963557046861886),(375,9187505493132019597506),(376,1089999768120082543),(377,133605092925618),(378,616567893005251421379734544570),(379,117661972979858),(380,133055135768722),(381,1053968771004096598),(382,1035951073422860384),(383,136905507037366),(387,1121528813870252237),(388,1085494517279613073),(389,26297051441422601822609425),(390,569520122640089334239602671678),(392,9150666051478529433753),(396,579413971547797438958097924158),(397,64877025058838),(399,128658297176175),(405,1117015867252736089),(408,134156727910626),(409,3948017612972643278877),(410,9187505488733838868674),(411,594280740356328245981638033470),(414,12886425663),(416,8412692696941886718105),(418,3948017612972643049501),(422,837749804301860987),(423,864793391291703329),(425,105559626563617),(426,8634112134683976319087),(428,1035941176476033082),(431,70726661867390990851629115),(438,8634004018602950508570),(439,15033442369),(454,105559626096671),(460,125906967076897),(461,80273610948638),(463,15705358563),(464,16242229475),(465,16242262243),(466,594267138096255234921281863712),(467,16175112400),(468,1121522214183026840),(469,1080980472493310064),(476,133603750527158),(477,1085496717980844236),(484,544999334170386520),(485,1026942224498704541),(486,13282196222757367775272),(491,1117021362663121002),(492,74962293209726508034818248),(493,136355549880520),(495,41210936219630553974452527005933731872),(496,1080992567254704207),(497,16174817326),(498,486447588594638895),(500,995414823251222560),(507,1121530462734844057),(511,131957302051020),(523,579418202788166080264604893243),(528,8892389113699277291697),(530,38690090821669164511903799),(531,1117019165250478158),(532,1085494517279621265),(535,7785075488843612250143),(536,38689574294820702134976567),(537,70730425584149128914001979),(539,70730425516595134570651707),(540,516155),(543,702645109115854879),(547,72846414635855541835513915),(549,8264825944946159919135),(550,8634085146068742012987),(552,136355885498580),(555,85767947296801),(561,864776900563173409),(564,8265006106525253189720),(565,1053955575388168256),(566,128656685785178),(570,436899747295928345),(572,132505983885488),(578,74962293182703810289180872),(584,614087780984894330379285823547),(592,569517707998579937309007175827),(594,1117019164310954048),(602,14351864145614343323654),(603,131957100494959),(604,5030616992654515355043940230717471),(605,16712098020),(606,614088988361146893926262235195),(607,594281946773318592497587970107),(608,16309330130),(609,1053892896447127578),(610,14499591248083033849922),(611,7084234341823082627160),(612,12886392895),(613,127008962429102),(614,70730425584209602389172283),(615,1012654900665982928595003260938),(616,80273610948709),(617,1053912689468620859),(618,3187015),(619,127008761258150),(620,614073270001148107264059105339),(621,15052993570294320398402),(622,1035908187906162790),(623,5755933640735561760827),(624,6419876808651683659807),(625,508960090113040416),(626,1089951383434608754),(628,131955220668463),(630,1058448728514674830),(631,74961665642069548990152736),(632,2031736),(633,3948017612972643278874),(634,1053922586415644778),(635,544971292731129894),(636,579423645832217560579511640123),(640,1867955),(646,614088990132034325002379190331),(659,1245208),(660,1116992773347090489),(694,15302262959),(710,1425454),(712,1490998),(716,864771402066083904),(717,4501487489178541875226),(721,1753174),(724,1008886590141939808),(725,133605831188693),(726,16242262139),(728,1094498968627724434),(729,15033917596),(731,4722897966455654572094),(735,4464548950739855573017),(736,1121528814205984976),(737,1044962120432017583),(743,133604756594739),(751,819735405792378934),(753,963870386016215063),(767,963872585039691799),(798,16617195862012035563948715911994859530),(820,1121522216330772632),(857,508960089509019718),(862,4722915986902954262575),(864,4722884457306039967806),(866,292751570045681678),(867,4722915988552222040126),(868,1099011914909532372),(870,15839617219),(871,828762948495417479),(876,15704998011),(878,136354878636151),(879,131957100691567),(880,391843406298734606),(885,136354878374007),(886,481917598943272974),(888,544997683828563985),(889,8965991420966902775942),(890,34156212980577554080808998),(892,1085497268139466959),(893,1044962122311065775),(894,1121523864993988761),(897,1121530463808848073),(899,133606032556246),(900,1008911882130563130),(901,123158188269658),(902,1026944424931295426),(903,1876188),(904,1117005969500332110),(905,1040432131183337622),(906,9150593984536427307062),(907,1121496924475826326),(908,14315123807345938333762),(910,1876156),(911,1117010367815278650),(912,963872035351486494),(913,136351656632350),(914,131955220668446),(915,136905506881720),(916,16309330098),(918,1085463728604979342),(919,23878572581377886361215001),(920,1116998272918937664),(921,1117015865104982112),(923,136905506963634),(924,1121530463808970936),(925,136905507012824),(926,136354475286558),(927,136355549806721),(929,136354475802753),(931,15302328503),(932,1040432130981970062),(933,128656685785118),(935,15503745190),(939,16711983288),(940,1031447474198904988),(941,680093575471693855),(948,6973445756352803045408),(949,15369765020),(950,6530723898583773806624),(952,4722911482202070376473),(954,132506923581610),(956,1058448728581857422),(957,134156593750236),(959,35667554695511681882382361),(960,1581243),(964,1117027414004564156),(965,128656685785135),(966,2914864804417272758289),(968,1094477526070542490),(969,15839494205),(970,3357699267022003896351),(976,3210012709596625584153),(977,1094498968359362743),(978,4722911481653858361406),(979,4501523518525920698394),(980,4243165518152532975642),(982,1099011915513651410),(983,4464404833902378024992),(985,409860003831472150),(986,869298094457725081),(987,414381198463688735),(989,4722915988552020713534),(990,1099011914909311159),(992,4058720588815631900689),(993,2914864804417272725521),(996,8966176068551893532811),(997,450656118203935247728965500960),(1000,941322697374924832),(1001,9187577559523492823249),(1002,1121530462130856089),(1004,4722915982504236867646),(1006,4353868498392762802201),(1007,4501419935184131153951),(1008,4722875442960026763343),(1009,70126220951341723301773506),(1010,1040455772629557383),(1012,1121530463808970968),(1013,136905507045596),(1015,4722803382616940863513),(1017,4243233079294843084879),(1019,8929309628392195866825),(1020,101167352135815),(1022,1026926830597628081),(1023,1867947),(1024,4353697344013394558998),(1028,3210026236888182112281),(1031,414381199000559645),(1033,4501537040870077489214),(1034,3357586662186302021646),(1035,4722897970854976380990),(1036,6825871803763126566944),(1038,481935193277063238),(1042,15302353050),(1044,436899747295928349),(1045,7785075497090016829519),(1046,1121523314298642585),(1048,1085494518957662409),(1049,1085473625686147217),(1052,133605831139541),(1054,73450951463264434129584322),(1055,846779546028187787),(1057,1094477526137757831),(1058,134156593627341),(1059,517963990832963606),(1061,1089974476467519658),(1063,1094478076094898330),(1064,75264598451603160558043323),(1065,4722915982504236662839),(1066,1044962122311327951),(1067,508960090381475872),(1068,1121530463137759433),(1069,6604483882421463040082),(1070,1044962121035997319),(1071,133055471313042),(1072,74961887282221612415172670),(1073,73449401725068866288173190),(1074,4243161012903637934105),(1083,576523981604839483),(1087,4501537039220809932831),(1091,36876296263881447094837295),(1092,8966135548799832473746),(1093,1040432681274695830),(1094,125357346119822),(1099,1040455773166624934),(1101,1099001468609331356),(1102,15369437304),(1103,125908511481958),(1106,1121528813870399654),(1107,1121529913046163639),(1108,1121528814205796553),(1109,968374537145409671),(1110,53332354015257),(1116,30),(1117,1523770),(1119,1572928),(1120,516151),(1121,1491007),(1122,1572927),(1123,824256600088977543),(1127,15302320278),(1128,1116976276981891161),(1130,136905507045564),(1131,819735405792378943),(1136,9150422813659485626426),(1139,833228057832972320),(1141,106115422896298),(1142,15772459214),(1143,16175112368),(1145,4501523517975896342554),(1146,15302254734),(1147,16174817455),(1148,1523775),(1149,968375087236792473),(1150,227),(1151,9150666051479267631279),(1154,8854874055127276453918),(1155,1094478076094898346),(1156,125356675096726),(1160,1917034),(1162,549472143847800858),(1165,85765866643483),(1168,3948017612972643278879),(1170,134156257861819),(1172,4501550554418611232830),(1174,1835104),(1175,85768014356507),(1176,6862891406993494630427),(1178,1884262),(1181,4501550554418611232827),(1183,4722915986902283173935),(1185,532543),(1186,16711983320),(1187,414381198463688730),(1189,409860555399315482),(1190,4722659249834733010976),(1191,576527830432464955),(1192,770182610516664346),(1193,4501550554418610970686),(1195,576525630872182843),(1196,132506923532405),(1200,75264672261099652355055810),(1204,1089999766509469807),(1214,932341341542989959),(1216,131948845293658),(1220,125908444364911),(1224,1116946039942357079),(1225,1121528813870317752),(1226,1540275),(1227,1121529913046384852),(1230,16711614643),(1234,1540267)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2074841,get4 s2074841 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2074841 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10e410a831f094d 0xdf43a181e30db2 0xc441e885c2842b 0x9ac1c48043002e) (w 0x196c21387110796 0x93e1be83670cb2 0x170c1cb88870b19 0xa4c13583d11062)) (q (w 0x16042c287230796 0x5a41eb43478946 0x13821f8c0bd06ce 0x11be13583d10b86) (w 0xebc2608321077d 0x11bc1f84321875a 0xf7c25c4347868e 0xc841e58347120a))) (q (q (w 0x1d0c127843306ce 0x854127850d06fa 0x78c36c83670112 0x222210ac37d0e86) (w 0xb9c191809511fa 0x9ac1848311082e 0x10dc06b801703c6 0x2561be81070e86)) (q (w 0x110a190c185050d 0xe7c20b82e70a02 0x10dc1cc83cb012a 0x85409e874306ce) (w 0xc2400b409586fa 0x3bc34485390622 0x18742bf83cb08aa 0x41c34386910e66)))) (q (q (q (w 0x12f21a3c37d027a 0xdf400b83090622 0x29c07b84a48613 0xe6406b83cb0612) (w 0x41c09e8095068e 0xdf41b382150206 0x78c36c893a812b 0x102c1be86770d0a)) (q (w 0x2540cd41038cfe 0x8561fc8286812b 0xdea143c2fd0071 0x20f41ce82ab1072) (w 0x123421787ac85fb 0xc262458367107a 0x1d0c348857f050e 0x25421c848b06fa))) (q (q (w 0xd1e101894c850f 0xa1e143837d0ced 0x1a7212bc25504ad 0x1f441ec42098412) (w 0xe1412b836707f2 0x10e424582eb07b3 0x9921efc38505fa 0x5fc132c3f9030a)) (q (w 0x1e3429b82d1002e 0x103c48d85bf129e 0x156433e857d0406 0xf7c32b86850c36) (w 0x1d0c0f1843906ce 0xb461c282fd0ed6 0xf7e22a88570d41 0xf7e1ef88570d5d))))) (q (q (q (q (w 0xbf4168842707b2 0xe143a183670ed6 0xf6624587de85a3 0x20f41ce848d0661) (w 0xa1c168837902ae 0x23f414d4331812a 0x10e417583f187f2 0xbae24583850e86)) (q (w 0x1d6c19182e707b1 0x29c1ef83f904fa 0x1d0c1b382eb049e 0x55c1bb825f070a) (w 0x25414382d106f2 0x156a175c19b0662 0x3dc0d44331901e 0x10e425284a68353))) (q (q (w 0xfe419043df8916 0x32e24680ca8643 0xc4641e839d0622 0xc4417081a907bd) (w 0x35c1a780170642 0x55c12f828706a6 0x41c09e837906ee 0x254175837d0e86)) (q (w 0x189a04ac1e30872 0x12ea0d4c4af0966 0x57a04ac095128a 0x1c420afc1e30872) (w 0x24840ae428789b2 0x576255873d0cca 0x196c2af83330d29 0x57434242eb8cf6)))) (q (q (q (w 0x137a0aec44d0956 0x13c2188c1e30db2 0x15e2190c92d0956 0x204a199c65707b2) (w 0xd3e33b8681027e 0x1b419183bd0069 0xdec2d582f3033a 0xd61be818308f2)) (q (w 0x1c441a9c1510e45 0x134c39983d703de 0x11340ae815f077b 0xd9c01a858d0f16) (w 0xd60f1841506fa 0xe7c44484a10885 0xdf412b81e3006a 0x5c0ae8082806b))) (q (q (w 0x61c223818301fe 0xd4180837b08f2 0x10541be809506ce 0x20e250819c806b) (w 0x3fe1bd830105e6 0x78c01a82fd090a 0xd61be82570ed6 0x1a1433b813f1251)) (q (w 0x10e436c84b7077a 0x255a0afc73f03c6 0xbf417086eb0e7e 0x15f20c3c37d02be) (w 0x19dc2ac868102ee 0xd9c0c381778cae 0xd601a818786fa 0x38c087810b02e9)))))) (q (q (q (q (q (w 0xdf41b381830472 0x42e04a80350422 0x4ea0bac48d0881 0x9ac19183c3003e) (w 0x9f4191401f87a2 0x2224221848d00da 0xf2c00f839f087a 0xd7c199401f8982)) (q (w 0xd9c085801f05ce 0x5740f186d9006a 0x10541be809506ce 0x195c09f8102803f) (w 0x62c076401f803e 0x1cfc0d5806d81c6 0x12dc39f84d28207 0x42c14383d68217))) (q (q (w 0x4ec1a786568277 0x10e41b386d9003e 0xa6a00fc37d03c6 0xde40f188fd0196) (w 0x7e01a801f0197 0x11e41bd850105e5 0xd61be876b0306 0x1634226815d040d)) (q (w 0x10541be8367006a 0x122c49781ec806b 0x67625582068277 0xfc2103c6850cee) (w 0x1dac01a82fd090a 0x6aa01ac37d04ae 0x1cfc21b80cd819a 0x2422135c36706fa)))) (q (q (q (w 0x19da143c09903a6 0xd9c143826b019a 0x9ae1be873f0ed6 0x122c170873f0921) (w 0x1dac1b38287019a 0xd413582fd0e7e 0x5dc1be8095003e 0xdf404a8367006a)) (q (w 0xa421b4035803e 0xdf41148367019b 0x25400f88f70b1a 0x10541be836702ba) (w 0xde41f84177812a 0x9ac0bb820684d7 0xdf404a88f70b1a 0x10ca0bbc035003e))) (q (q (w 0x1b4085824f0206 0x1cfc00f87b506ce 0x25401a821106fa 0x3342c6410b82ee) (w 0x25411483670216 0xdf40bb873f003e 0x42e087818a819b 0x79a087c39d11fd)) (q (w 0x29c05e89350f1a 0x43c17084a7084e 0x1ed421c806d0216 0x29e245873f0422) (w 0x15fc18487bb1269 0x163427480290d22 0x10e424580cd014e 0x25400f80350452))))) (q (q (q (q (w 0x3361be81770e7e 0x19dc34088d10fc1 0x5dc39f80cd0cae 0x7c01a82110f6a) (w 0x7e04a836706fa 0x7c22488fd05e9 0x1c3200fc1e3012a 0x2bc30b40358672)) (q (w 0x95c17e8484812b 0x185c23a8532815f 0x196c2db8694819b 0x5de0ab82d2821f) (w 0xb9c1e485cf03d9 0xcc434480b70406 0x1a4430e855b0d1a 0x9fc186418b8916))) (q (q (w 0x1c443f0818c83cf 0x2bc168818a831b 0xc941b3808905fa 0xc141bd831d0982) (w 0x66c00f838f027a 0xa1413f83368113 0x1d0c21c8691086e 0xc941b384c70916)) (q (w 0xd041e5838f0e86 0xc74260808906f2 0xe3c3a18469003e 0x22600f832506ce) (w 0xd9c175803509f1 0xdd4266418b803e 0xde4057418b8316 0xbf401c420785a6)))) (q (q (q (w 0x1cfc348848b0872 0x1a1c103868d080a 0x7c0c5837d0cb2 0xe40f383ca8073) (w 0x1a44103873f0d1a 0x10e40c5837d0d0e 0x9ba01cc48b003e 0xd4404480170306)) (q (w 0xc141bd82a704ae 0x62e01c8385003e 0x96c0c5828702bd 0xc1412b837b06a2) (w 0xe41c28089003e 0x38c41980ec82bf 0x84419283670712 0x7c1b3815d070a))) (q (q (w 0x10540af8039070a 0x1c741bc83410112 0x7c0af80890422 0x10e40c684a681db) (w 0xe1439f84b70916 0xa4081858c82bb 0xd04076873f02ba 0x57c1bc82110e3a)) (q (w 0x8a400f832506ce 0x3b601c83850112 0x96c0578287030d 0xc1412b837b06a2) (w 0xe41c28089003e 0x29c2c6410381da 0x5dc39f80cb0052 0xe14076810306f2))))))) (q (q (q (q (q (q (w 0x224114801f0072 0xe24075857c8073 0x19dc255832506ce 0x19ec01a85590d0a) (w 0x13ba044c01f0072 0x1a1433b84ab115a 0x2241bc83410a6e 0x7c33d803506ce)) (q (w 0xcec27c40358072 0x10f417383108073 0x11241b385c1073e 0xc141bd82ab054e) (w 0x22600f80350676 0xe1c04a82c701a5 0xc9404481a90712 0x7c01a80390686))) (q (q (w 0x7341c4408986ce 0xe1c16381d0812b 0x198204ac0950712 0x49c04a84af097e) (w 0xc941b380390112 0xe600f80350686 0x156407d870b0711 0xcec33b8367064a)) (q (w 0x7c01a83430a6e 0xe601c819a8113 0x196c260882b0d29 0x1b6401c83cb0cf6) (w 0xd419f81e306ce 0x24bc4a84039803e 0x2560fe848b07de 0xdec15582a10112)))) (q (q (q (w 0xe422483051136 0x22600f80350676 0x3ec044812702fd 0x195c33b85370ab2) (w 0x226c15582a1012a 0xcec182836706f6 0x7c01a83430892 0x11d431040398072)) (q (w 0x1a1c29d871d0422 0xd0c19f80390796 0x7c19280350676 0x5a4323401f86ce) (w 0x15dc05e848d07d6 0x92431b862f087a 0xd9c00f824d0496 0x149407c8546803f))) (q (q (w 0x129a01ac463087e 0x20fc431403982da 0x196402180cc8113 0x182c21285d88087) (w 0x49204ac6110bfa 0x241c4278037017e 0x2fc09281f4814f 0x22641f80890de6)) (q (w 0x252065c8570c19 0x15c204ac709043a 0x10c430440cd82a2 0x3342fe40d38c16) (w 0x153c08083e8819b 0x1fa406540ed8c06 0xd9c2a7810101da 0x112438485f70c06))))) (q (q (q (q (w 0xf2c19a885881db 0x112406980ed06f2 0x181c10e8709012a 0xdf42ec85fd0c02) (w 0x1b6401c4095803e 0x11642fe860b0816 0x180c30884ab0bb2 0x14aa01cc01f06fa)) (q (w 0x33430540ed81e2 0x33600f854f0c02 0x5b419a885901a5 0x12bc06683790796) (w 0xe422481270c1a 0x17f43008607012a 0x7c1be86030bb2 0xd9c05780ca8073))) (q (q (w 0x153c08085fd0c0e 0x20a04ac01f0c06 0xdec18082f3060a 0xdf412b82fd012a) (w 0x20e00f85f70072 0x1844255876d0429 0x3dc06580958c06 0x71c04183cb0ae2)) (q (w 0x181c1b385f7043a 0x18442ec80390bfa 0x20e00f837d0c06 0x3fa066c1610531) (w 0x95c30380af040e 0x7c1be803905fa 0x153c2b880eb0196 0xdf430185fd06ce)))) (q (q (q (w 0xd7449440af803e 0x34e3e080f50f1a 0x141c085801701d9 0x15c4306840501a6) (w 0x2bc108816d04d6 0xd9c30884590106 0x180c2ec85fd0c02 0xbfc01c801f06fa)) (q (w 0x12b408740398072 0x116433d869d0c42 0x1ffc00e40838d3a 0x8c4116817303fa) (w 0x1c44494878b0b92 0xaf430b866500c2 0x4f404187430cb2 0x244200ec37d0072))) (q (q (w 0xd4c0f740618b6e 0x1d0c030873307ae 0x760cd801d06fa 0x15ba030c7430b6d) (w 0x17942f3854d02a2 0xdf400e85e10bde 0x3f427f401d8992 0xe2041c0f30a8e)) (q (w 0x1a3200ec01d0346 0x22200dc6910036 0x226107871d000e 0x5e421480710a35) (w 0x14a4118878b02e6 0xf5c14980ce80e3 0x20c4038849d027e 0x6ac00d40718f16)))))) (q (q (q (q (q (w 0x1f2c2f3401b80e2 0x5c021801b0bea 0x1d0c10780890b1a 0xe4044801c8037) (w 0x1614397853e80e3 0x1863758060815f 0x1842be872f0a6d 0x1842f740af815e)) (q (w 0x5c02180af0bca 0xd9c00d80710b1a 0x83c38e83cb06ea 0x15fa00dc01d0072) (w 0x22400b81630896 0x7401c83750036 0x53428081f48037 0x83c0d2801a8087))) (q (q (w 0xc6200dc01d0072 0x186398874308d6 0x5c29680d70e5d 0x15cc03080430b1a) (w 0x186c30b85db0c3a 0x83c1ba871d0036 0x6e2648039003a 0x6e00d87810071)) (q (w 0xe400ec37d0b65 0x11dc1ea83fe8087 0x1124107871d066a 0x1c741e5837905fe) (w 0xddc1ba8851041e 0xe400d804306f2 0xe600f88ba8037 0xde4278037120d)))) (q (q (q (w 0x552021c01d0071 0x29c48380371156 0xe40cb8043041e 0x3342c640378036) (w 0x153c2b8833d04ca 0x2d43c685070196 0xdc1b3854f05fa 0x3dc19e85fd0c02)) (q (w 0x17dc1be86030ae2 0x10ec1914043803e 0x73c295809911f6 0x81c13e829b037e) (w 0x181c00d83f9012a 0x180c2b880f70c22 0xf2c065801f06fa 0x15c407b804306f2))) (q (q (w 0x17dc1be8603067a 0x7c1b386070bfa 0x2744674043806e 0xde41078157014e) (w 0x6c01b8043003a 0x14ac0a187ee803b 0x180c2b884ab050e 0x1844303836706fa)) (q (w 0xde00f801b003a 0x7601b87810039 0x7401c88fd114d 0x12ac212401b8036) (w 0x741f58646803b 0x194c1be863b11ae 0x10f42ef848d0892 0x18dc31785fb0f46))))) (q (q (q (q (w 0x92c00780130492 0x7c00d824d0012 0x7612682d48037 0x1fac22483fd04be) (w 0xa042b7401f8e1e 0xd2400f40378bc6 0x1124381801e8073 0x10e4a28052803f)) (q (w 0x12ea00fc039003d 0x7e049801f04ba 0x1b241d682ef0085 0x112400e837106e6) (w 0x11dc1ea870c8073 0x7401c833b128a 0x6b42b7401d8892 0x24c00e801e8073))) (q (q (w 0xce1388032803b 0x10e06d87b31261 0x186196832f09b5 0x37a038c2db060d) (w 0x10436240898082 0xc0c17c40958e92 0x29e03f8000813b 0xada057c44f0fd1)) (q (w 0x4d427640cb80a2 0x33e02d8170819b 0x6e409a81950245 0x4dc1e240d38376) (w 0xa6014861c81af 0x1262075c7a70c51 0x3b61bf829b06e6 0x2b2078c36f117d)))) (q (q (q (w 0x9a079c8bf0962 0xf5413b810d0222 0xb7c12f84d7072a 0x3422782ef0246) (w 0x23f42788011000e 0xdf407983fd025e 0x1c3c45f84ad06fe 0x3c41ba84970932)) (q (w 0x163420f856c804f 0xbbc14983e508ee 0xdfc09780d11222 0x22ec0cd84f107ea) (w 0x1c3c3bd88450926 0x3c445f84ad01e6 0x1644238874681f3 0x4bc16f82250846))) (q (q (w 0x7c227819b046a 0x123c22283750e1e 0x168c07980f909e2 0x12b41be8027041e) (w 0x7e0788375117e 0x23ca013c4ad09e1 0x84a079c2930936 0x3ee38780f983f6)) (q (w 0x3ec1c7894501f1 0x3c445f801f004e 0x1243f984f481f3 0x4c319862f01da) (w 0xe841e38009001e 0x22a42e084230e1a 0xdfc1be84990722 0x3ca024c71d085a)))))))) (q (q (q (q (q (q (q (w 0xfe40458911016a 0x9c00e80491172 0x9e1be85a2803b 0x9c113801d0335) (w 0x7c45f80f101f2 0x7645f84b1015a 0x163200fc3cf048d 0x1b3432340278df6)) (q (w 0x17041d982de8093 0xf3c12387e281db 0x1fa405780ec81e3 0xff413480c681db) (w 0x23f4008800d000e 0xecc06882cf0b82 0x1fa405783cf048e 0x116c4a184a6815f))) (q (q (w 0x13d439b80930902 0x22fc49a877506aa 0x3400385010ffe 0xe9c00e88fd0022) (w 0x3ce00e84a6818f 0x1f62063c0af018d 0xe0431989970b5a 0x10241ee8253049a)) (q (w 0x116c40b40498092 0x191c1aa873b0c9e 0x250c02483f9083a 0x3c00986150c86) (w 0x24b2024c01d0012 0x41c161801d0716 0x3e606382d905ae 0x10e10280430c01)))) (q (q (q (w 0x124a07dc3b312c1 0xd9c02480fb0fa6 0x34406380af01f2 0xdc424686c88093) (w 0xe741be837f107a 0x7446284a6815f 0x3e63c088f8818f 0x45c27e830b0a45)) (q (w 0x1dd207dc0e30232 0x71c3d740fd829a 0x40e22b861a81ff 0x151c2ac87b70a9d) (w 0x43e241819a8217 0x25c0be41118126 0x49619284e28247 0x129a097c1b51339))) (q (q (w 0x1174049413d8222 0x50e00e813c827f 0x31a018c2a50061 0x27423d41518822) (w 0xe64343409d90be 0x5c1c0809e82ab 0x1d5c0eb8668813f 0x576106899482af)) (q (w 0x1d1a0afc14d07d9 0x58623381d5113a 0x58e1d983b11249 0x8cc0fa41698e8e) (w 0x16320b6c56d0ffe 0x5c649684f1033a 0x5840b4816302da 0xe0400d415d82ba))))) (q (q (q (q (w 0x1b4255838882c7 0x1d1c0e981630656 0x125424c83670f12 0x1ff42b6406d8e3a) (w 0x1b603682110ed6 0x2b408a86f10a4d 0x1d1c0c1818103a6 0x13c403683b10ada)) (q (w 0x5c2036c92d02c2 0x8ea0b1c06d02c2 0x192a0b4c1190302 0xbbc23f416d803e) (w 0x1b61bf806c82e3 0x230c462822702b9 0x87c03685fc82bb 0x10e446288c302ba))) (q (q (w 0x2b425484f080db 0x5de113816282bb 0x1ffa097c12f0375 0x5f60cb87910e52) (w 0x1ffa097c12f036d 0x121c0cd417f8762 0x39c28441839222 0x20e04185510ae6)) (q (w 0x39e10689a511d5 0x720c3c2ad07c1 0x49c024418b82c6 0x63610d88088093) (w 0xa2065c4130195 0xeb438340298316 0x7e00f80ec8317 0x27a076c2190de9)))) (q (q (q (w 0x10e40b2409f86fe 0x47e08f814882cb 0x8208ec4390239 0x7411740218036) (w 0x101c07641498452 0x65625486c681db 0x67632284890bf1 0x1562073c0e70db1)) (q (w 0x155a0d1c563090e 0x3e41be811301f6 0x14dc185851281f7 0x205407d41a58cce) (w 0x124a07dc0f901c6 0xecc1d8869b0036 0x58c07d88b88037 0x45c07181a502ee))) (q (q (w 0x3e41be88b90232 0x144207dc17702c6 0x38c1be80f90f42 0x13f405a811709f6) (w 0x3ec02285130226 0x58c08c88b902ee 0x45402288b881c7 0x65208bc17701f7)) (q (w 0x6cc476869301ce 0x13c41f180ad026e 0x6040b4816f0ada 0x1040bb82ad02b6) (w 0x39e08b816301f2 0x39c2c680511171 0x2dc4a540e782ee 0x8e40b98164822f)))))) (q (q (q (q (q (w 0x24440a3811703fa 0x22c3c088bb03b2 0x56c073819b11fa 0x45e0bb80e307c6) (w 0x39c0bb82cd02c9 0x38e071811707c6 0x39e0b588ed0019 0x23f41f1815b03b1)) (q (w 0x45c0718910822f 0x14a071c7811176 0x4661be81178316 0x246c0ff416582c6) (w 0x5960b2811082d3 0x59c0738187094d 0xdf407c815d02ca 0x38c0b18177055a))) (q (q (w 0xe0407340e382c2 0xeec3ff82a281f3 0x31401680d882bb 0x2f42fe402d8192) (w 0x166a062c5790cae 0x11c01940c9817a 0x14005805c81b3 0x222417380c880bb)) (q (w 0x66c45c80d11176 0x6c36c89110022 0x1d1a064c381085a 0x6f20b0c0e303c2) (w 0x140400681610246 0x10b400d830f03e2 0x6c09680c90702 0x28c07c8381085a)))) (q (q (q (w 0x28e1c0842d0036 0x32600e88f9094d 0x352051c8fd0145 0x121c34a402d805a) (w 0x5fc1f940d58cf6 0xae421040f987d6 0x19ec24586068247 0x44430384ba825b)) (q (w 0x58c245819a82c7 0x1c008834c82c7 0x56408f4165801a 0xae0f681eb0056) (w 0x47e2a382030275 0x4ee2bb85810e19 0xfda0acc92f0f51 0x100c349416b83ae))) (q (q (w 0x5fe1bf82e082ef 0xdfc1b983f1063d 0x233c084417f82fe 0x15f4084c0df00fa) (w 0x2314022867b06fa 0x40c1bf86570afa 0x6fc032418786ea 0x186c462801d0462)) (q (w 0x19ec08441958206 0x40c2be88c506fa 0x5cc0ca410386ea 0x94081804100c6) (w 0x18dc38681870a26 0xe441b883750cf6 0xba2031c38f0726 0x13c1ec810384f2))))) (q (q (q (q (w 0x15542a7810b0e1a 0xdfc2ae85490abe 0xdf42d1837506ce 0x203c08187b68213) (w 0x17dc386804f0207 0x188430f85970c2e 0xdfc021810901d2 0x168c462837506ce)) (q (w 0x5d41f7410986fa 0xdb40c8858902eb 0x203c05b811f05da 0x4242a385710ae6) (w 0xbc17b807b00fa 0xfc018800f0016 0xd9c1bf804100be 0xe441b9837106ea))) (q (q (w 0x168c031838f0726 0x5140ba400b86fa 0x24540c8828f0b12 0xd8c17382ed06da) (w 0x203c05b8203023e 0x151c2b885730166 0x18f4070402f86ce 0x24bc14a829104f2)) (q (w 0x153c085870d07b2 0x15242af85530aaa 0xdd41b3837f0aba 0x1c32018c37d0b46) (w 0x185c2fb808f0206 0x1854310861f0b2e 0xc40b480e901c2 0x168c005802f0066)))) (q (q (q (w 0xdd41b3837d06fe 0xa6a005c063118a 0xedc1cb86c9091a 0x1d41e38461007f) (w 0x2bc0bf80210c46 0xdcc1b8837506fe 0x18641c783930722 0x1854310870d06fa)) (q (w 0x17c08880ea80bf 0x185c05a83450c4a 0xdf41bf85510c32 0x17e031837506ce) (w 0x1c3420287f70ac9 0xe441ba85530aaa 0x1d61be837f1312 0x205417682af0cc5))) (q (q (w 0x2d4074836106c6 0x1d42058562811f 0x4fc253808f0aaa 0xdd41b3837f0222) (w 0x72c416854c80eb 0x102c25384650416 0x15542b181a30e1a 0xdd41be837f0aa6)) (q (w 0x1ea047c8c5003a 0x3a406d807d0022 0x98c01f40b3816a 0x841058561078e) (w 0x23c38680af02fe 0x62c05985530aaa 0xdd41be837f00ea 0xe4c1c8837306e2))))))) (q (q (q (q (q (q (w 0x18c462801d071e 0x155a010c00b00be 0x17c010866d0166 0xe4c1b8837506fa) (w 0x2c03188c5071e 0x1ac011400b9172 0x8e1d3818e8043 0xa7c28c882d0a09)) (q (w 0xfe288846108ca 0x205402388f50b19 0x20c03188c506fe 0xe44005802306ea) (w 0x23140fd803080bf 0x1141c8802300c6 0xdfc2aa800b09fa 0x8e45c805f06ea))) (q (q (w 0x2ac034806703ed 0x6440da80388063 0x2314018807d0042 0x1da40328721037e) (w 0x231400e8065037e 0x15ec01785730106 0xe4c1b8837d06fe 0xdd40058063071e)) (q (w 0x1c740f8816e8043 0x23141bf80d88063 0xc201cc3750106 0xdd401c858d0426) (w 0xc601080230016 0x74130851703f5 0x22fc2c681bf0106 0x23c2ab403986ea)))) (q (q (q (w 0x17e1ba837d0abe 0x17c40a80fb01a1 0x1de404188c506fe 0xe4c1c780650072) (w 0x84018837506e2 0x86031800b0046 0x22e408a87c301a1 0x17403d807d118a)) (q (w 0xdfc00580830042 0xe3c1c9837106ea 0x129c2e1817e8017 0xd8402383130b1a) (w 0xd9c1bf80330086 0x24bc245837d0b46 0x25140ee402186ea 0x2d4497854e8047))) (q (q (w 0xa2c39d81dc8063 0xe3c01183b90e1a 0xce3d3860e8047 0x203c17680750c51) (w 0xe6462801d06ce 0xcc01c81590acd 0xbc01880230222 0x168c1ba836706fe)) (q (w 0x8e005806306fa 0xce30a86210e19 0xdd42af85530e19 0x1c32021c3470073) (w 0x10a023c6070bf6 0xcc01c804701d2 0x82021c01d0276 0x20c01788c5003a))))) (q (q (q (q (w 0xdfc1ba837d0b46 0x1763c685068043 0xbc01880210bfa 0xa2c01282830106) (w 0xdfc0df80230086 0x2c03188c506ea 0x172010c37d0b46 0x15c402380b5004a)) (q (w 0xdd41bf854f0bfa 0x8e0058063118a 0x8844a382af094d 0xd9c1be878d007e) (w 0x24bc24588c5003a 0x2c012837500c6 0xdd41bf802f044e 0x8c1be85a300c6))) (q (q (w 0xeec2798646805f 0xfe317824d125e 0x101439386c109c9 0x18bc01f83ab07b6) (w 0x1c34004800f0026 0xdc41b3837f075e 0xfe1ba838f06e6 0x1a6a021c24710c1)) (q (w 0x10c38680478316 0x122c1be85a30d82 0x1c32021c38f08fe 0x10c0bf8989048e) (w 0x741bf802f007e 0xdf42d18063118a 0xe2010c0230042 0x9409d803301d2)))) (q (q (q (w 0x24a011c3750106 0x62c33689890d82 0x2092012c37d06fe 0x1c3400780130186) (w 0x231400e8375004a 0x18c00580230042 0x3c12c81fa801f 0xdd400580230042)) (q (w 0x246c01886008017 0x130c0cd400f8f02 0xd9c1bf80e701a2 0x22e41ba800b001e) (w 0x22ec07287b28017 0x66c3c085270116 0xdf407180371172 0x22a007c00b06ea))) (q (q (w 0xd446280db016a 0x4e1ba800b001e 0x2d404082790075 0x195433985350e1a) (w 0x19b42ab866b0b42 0xd9c1be837f0c66 0x8600983750016 0x14fc20287f70a81)) (q (w 0x14cc38685b7094e 0x4fc042853b0a62 0xe441bf80130042 0x3c462801d0016) (w 0x1a02005c8b90222 0x129c23684050fee 0x19ec31b813f0e1a 0xdfc00586570cce)))))) (q (q (q (q (q (w 0x231400e839106fa 0xdf408b8111001e 0xdf43d085a28017 0xfe4488400f91f2) (w 0x12642058405015a 0x129c1bf80d10016 0x4fc088801d11f2 0x322009c37d0b46)) (q (w 0xe840ae40218222 0x4a011c70f063e 0xdf402940138426 0x46400940258e1e) (w 0x9cc08d84dc8027 0x164445d819b1222 0x39c0068011000e 0xdfc04981f111fa))) (q (q (w 0xdf42d1800b0e1e 0x4e08c801301c6 0x1642017c0bd0335 0x63445f803181c6) (w 0x149c1be85a3005e 0x129c073874a805f 0xbc2b780e3003a 0x168c1bf8111027e)) (q (w 0x3ca017c8f906fa 0x8440ef403381c6 0x94017403581c6 0x88c2a140258016) (w 0xde232877e805f 0x1ab41fc87930389 0x101401b862912d2 0xde00e800b06fe)))) (q (q (q (w 0x185c06280ef001d 0x7240a1802f006e 0x168c23280870232 0xdfc47c802506fa) (w 0x1d2c4ac8770801f 0x3c292858b0e4a 0x2c1bf801d0286 0x168c012846511f2)) (q (w 0x77a007c11906fa 0x4c00782110226 0xe52007c025034e 0x125c23980e70552) (w 0x44c11c82370932 0xbe005837f0422 0x18da01bc1a703b5 0xeac12f840512ae))) (q (q (w 0x1c3c1fc83fb044e 0xdf42d1802508ca 0x113c009802f003a 0xe60058499001e) (w 0xc7a01dc4650285 0xe8c01d84b701e2 0xdf42d1837f0072 0xbc08c802511f2)) (q (w 0xea01cc013001e 0x5c41ea83d305c2 0xdc01c825104aa 0x168c005870f06fe) (w 0x46401288f906fa 0xe60078013005e 0x101431381c50a81 0x741bf82270e4a))))) (q (q (q (q (w 0x5b4177801e807f 0xfc20a802300e2 0xe40fe848f0076 0x168c005870f06fe) (w 0x46401288f906fa 0xe6009800f005e 0x7f401f87390045 0x2c01c8497006e)) (q (w 0x464009800f005e 0x74253837f004a 0x464088800f005e 0xdf42d1802508ca) (w 0x129a007c01311f2 0x8e47c801d02c6 0x1c3c01184bb027d 0x8e1be85a30016))) (q (q (w 0x1c41fc82d3003d 0x102c202860b0c1a 0x2c387802306b2 0xdfc00785fd0bf6) (w 0x102c073860a803f 0x632011c37f0bfa 0xc5c011895306b6 0x7c47086110e3e)) (q (w 0x14ac47c85a30bee 0x3c2ff86010ae2 0xbc01a400f86fa 0x3e009800f0226) (w 0x4422880790059 0x844017849700a6 0x434005870f06fa 0x4fc0108013001e)))) (q (q (q (w 0x3e1be85a30232 0x344073840b1221 0x3e1bf800f0027 0x14043ff823503e9) (w 0x2c0f1870f03f6 0x4fc2d1400b801e 0x79405186dc801f 0x860058382803f)) (q (w 0x33a011c0a30221 0xa42c68025826a 0x1664071862106fe 0x2f41b2402981c6) (w 0xbe02d80cc805b 0x41a01ac3270629 0x55c003403781c6 0x58201dc37f0073))) (q (q (w 0xdfc00b885d075e 0xfc36e80a8807f 0x74156806d0b1a 0xfe01d818301c6) (w 0xbc40d0884705f5 0x1b740c188430066 0x7440c807d0656 0x34a019c17301c6)) (q (w 0xc071803303c2 0x2609a816f0012 0x231c46781f30e39 0x92004c009012e) (w 0x25f4004885d075e 0xec01f805b026a 0x1401482ad00da 0x261bf80370006))))))))) (q (q (q (q (q (q (q (w 0xbc00b80e303c1 0x1fe2012c37f0012 0x21741d780250a02 0x4bc1e783a4804b) (w 0x7409c885d004a 0xc002802901c6 0xbc156806d006e 0x782001c37f0012)) (q (w 0x210c07180170072 0x161bf8009005e 0x1a8c2c188650a79 0x44449f867d0cde) (w 0x1b7419580e3003a 0x5c0018039000a 0xdfc004802f0b1a 0x542001c2ad00da))) (q (q (w 0x1ef449a813f0222 0xeb41d9866d0fca 0x16071858d000e 0x168c49a86df0fb1) (w 0x1cb40c188fd0fca 0x15c002813500aa 0x74156806d0006 0x4b40b2400381c6)) (q (w 0xe08880a30006 0xecc08887bd0259 0x1cc0be4005875a 0x260cb87a30b62) (w 0x65c39480bf03f5 0x52c04f402582fa 0x4a43e480c1119e 0x1ca40c18009004a)))) (q (q (q (w 0x44400181970146 0x66439480108013 0xa609880ec804b 0xc1a680250221) (w 0x4b400640038012 0x214a001c0090006 0x23f445240098806 0x28c2d1402583e2)) (q (w 0xbe22f809308ca 0x122019c0a30125 0x29c0304037855a 0xda41b587188073) (w 0x7409383208077 0xfe1d98500803b 0x24b200ec00b0039 0x2c00e80ad095e))) (q (q (w 0x22e2021c4a7003b 0xe3445c404983f2 0x64c0e0802a80ab 0x10b41d1402b8282) (w 0x16e00e841880af 0x106a02ec01d0715 0x10b41d0405f803a 0x1963f5809280c7)) (q (w 0x1e92033c01d129d 0x21440494069803a 0x1b6364809280d7 0x24a038c01d10ed) (w 0x235404940738f7a 0x1e600e827a80eb 0x28203dc01d0239 0x10b44254083803a))))) (q (q (q (q (w 0x22e216808c810f 0x24a046c42d0539 0x1cec049405380a6 0x25e216809c811f) (w 0x16b204ec17d0125 0x1ca4049409f885a 0x3e216800e8127 0x1af2004c01d0011)) (q (w 0x10b409e40a1803a 0x5dc12f401d803a 0xb8407c82970756 0x116c02140a38dbe) (w 0x2a610b88be814f 0x19da055c40b0085 0x10342c640af9322 0x2d64c0867e8167))) (q (q (w 0x2de47c87811189 0x562d480f50029 0x482050c0a10b19 0x1be432d40bd8402) (w 0x30646085ea817f 0x452061c6fb0d25 0x5cc0bc842b05c6 0x5ec34b83b1075e)) (q (w 0x1bb414d8694818b 0x1cc32d860700a2 0x1a740b3845310aa 0xebc12d83b3075a) (w 0x11a062c0c50762 0x31414685a308ba 0xebc1d686fb0b1a 0x19b2023c8b9117e)))) (q (q (q (w 0x24d41048461051a 0x1cc3034047808e 0xecc1d687b3108e 0xc942d180ef010a) (w 0x5ac4a2828d0a76 0x22e433d88bf0766 0x1a540af858c818b 0xec41d684090822)) (q (w 0x103c05f86968193 0x2fe1d883af0806 0x3361d883af0df1 0x11c303812d00cd) (w 0x1ca033c935017e 0x1a7405f806700d2 0xecc1d68935018a 0x622033c67b118a))) (q (q (w 0xebc21188ef05c6 0x1402140c58762 0x16340628697080e 0xeb402380670df6) (w 0x1b2023c8c5075e 0x57c30388010326 0xec412e83b3075a 0x19e2d184650122)) (q (w 0x3162f58465018d 0x31420080cd0d2d 0x168c033869501aa 0x4c402385eb10aa) (w 0x19e1d683af0782 0x1de0df875700ed 0x3161d4834b1289 0x2fc34980670995)))))) (q (q (q (q (q (w 0x1b2033c0471312 0xecc1d6806700d2 0x1a7433d88c504ba 0x1a52033c047018a) (w 0x227c32d88ed0816 0x19b40118043017e 0x22fc03b88c5035e 0x17ac062869d08b2)) (q (w 0xf043494077808e 0x10c1d783ad017e 0x1dc09880670046 0x31434e8459118a) (w 0x1b2023c0470bd6 0xecc1d6810f0046 0x11c2c0406784ba 0x4cc27b869c808f))) (q (q (w 0x6442c6893500d6 0x24c0af85eb0996 0xeb4087812d000a 0x22fc1d8825d04b6) (w 0x20a42af4005808e 0x19411a832506ce 0xec41d78075011e 0x27c0238687117e)) (q (w 0x19600286950912 0x8d42af810101fd 0x122434388c503fa 0x22fc34e85eb0d2a) (w 0x27c03286d900e6 0x11c1d680050766 0x48c1df40058e3a 0x23bc34986950cb6)))) (q (q (q (w 0x32405984130846 0x16341d883af075a 0x24c02682ca80cb 0x1ae03c858c809b) (w 0x75c29d81050105 0x114c2f5869d113a 0x23bc0b9806b08be 0xeb42c681d90d2a)) (q (w 0x78c0238687117e 0x116c44f866c80eb 0x614172804308ba 0x96403a842311de) (w 0x23141d883af04b6 0x1c7203ac005008e 0x6a03ac07503fa 0xeb403a806d0702))) (q (q (w 0x1d6200dc25d0766 0x181c38e806d841e 0x11c12e825b0036 0x32406180648037) (w 0x1a52032c3af075a 0x1d61d681d90166 0xb9403bc2bb01f1 0x1bec49a84090d2a)) (q (w 0xeb40328075030a 0x108c023825b04b2 0x6c47783b1075e 0x108c1d6807680cb) (w 0x160203bc3b1075e 0x168c09881b10122 0x1024349889f0782 0x61417280770d2a))))) (q (q (q (q (w 0xeb430380750326 0x11c462825b04b2 0xec41d784230946 0x1942f5801b11de) (w 0xecc03684948037 0x11c1d8825d04b6 0x1b400d804c80db 0x101c013401b80ca)) (q (w 0x97412c83ad0146 0x6c34b863f075e 0xa601483c0804f 0xd9c33d83d90b01) (w 0x181c1d883b30926 0x196a026c2cb05ce 0x24021889f080a 0x6c34b8005118a))) (q (q (w 0xd0c1d4400988be 0x1c449a4065928a 0x242f580270df6 0x181c1d783ad0cda) (w 0x9c2f54009809a 0x22e43d9807b0122 0x24387836702aa 0x181c02386870cf6)) (q (w 0x9e22d806a8013 0xeb401380290d25 0x6c34b88bf075e 0x54c34a858d028e) (w 0x181c1d883ad0012 0x30c2f54009809a 0xebc1d6845f08b6 0xa60238154804f)))) (q (q (q (w 0xebc1d988e708f9 0x49400d8697117e 0x1a4c42a865b0052 0x117422d869d0cda) (w 0xecc1d6807308a6 0x240238687075e 0x1a72014c01b0d2e 0x119422c866d00ca)) (q (w 0x1634014804d8bd6 0x9c039804c8053 0x241d983ad0052 0x22e4200887e804f) (w 0xec41d6815f0d2a 0x140238687117e 0x9c004801b0d2e 0x9c00d86970142))) (q (q (w 0x1c3a002c005118a 0x97412d871d03d2 0x1a1a004c005070a 0x10a00dc00906fe) (w 0xa3434e402780ce 0x17ac23284590cda 0x24343800501c6 0x241be86868053)) (q (w 0x244c480268013 0x38c060801b0052 0x541cd4005800a 0x56002856c8013) (w 0x4200dc0050ffd 0x140064011800a 0x1e0028006801b 0x292013c0050a01))))))) (q (q (q (q (q (q (w 0x140fd4029800a 0x136002888c808f 0x14a032c00511e9 0x140124053800a) (w 0x962438634800b 0x19e318809105b9 0xbc2ba80910635 0x1ac1c0863080d7)) (q (w 0x1ac055862c80d7 0x17e40ce8439005e 0x18c2017c3dd0f02 0x1b622f84650066) (w 0xbc05480250156 0x32c2ba40258c5a 0x15d2017c241047e 0x1c61c0806780ce))) (q (q (w 0xa2012c06b0049 0x96012864507f2 0xb2014c0cb0b8d 0xd2016c2430482) (w 0xb201ac243047e 0x19a016c5750916 0x1c431640678046 0x23040338043080a)) (q (w 0x9603680250c92 0xfca033c6b30c59 0x1f54297406b91fa 0x942ee83250652) (w 0xcc156802080db 0x18b400183648043 0x90404e80b10042 0x18d401285dd0486)))) (q (q (q (w 0x8401685f88043 0x91421a40218c6a 0x82016c0210486 0x101c3244071821e) (w 0x75c44589930b8e 0xc9419486510a5e 0xb7418a803500fa 0x1774121823f0c62)) (q (w 0x1c5a039c4a3004a 0x1944297806d007e 0xb740468035010a 0x18e41c086350c62) (w 0x18b4010845b0aea 0x942ee8641081e 0x1ecc07e85f8806b 0x171c01a807d0c6a))) (q (q (w 0x102420886490c8a 0x184c2ba80f70806 0x18e401285dd01c6 0xd601080630c82) (w 0x231403880a70041 0x190401285dd01c6 0x1f742974035806a 0x15d431c823f002e)) (q (w 0x18c4010845d02b6 0xbe017862d0702 0x229413680670c91 0x114c22e86510c62) (w 0x4dc31c8241047e 0x841ee805701ae 0xbc2e380250bba 0x1f4044403f806a))))) (q (q (q (q (w 0x6440a287130e92 0x90401f802d07ce 0x15d407b88c5048a 0x942ee80e30c26) (w 0xbc2e380350c72 0x18b444b8072805b 0xf7402b802d0816 0x171c09b86390042)) (q (w 0x942ee8035005e 0x90c122885a805b 0x25201fc4a30042 0x22ac04d823d029e) (w 0xfc389807d00e6 0x38c309857501ee 0x171c01285dd0c72 0xb43228035005e))) (q (q (w 0x1924396850a805b 0x1acc022803f8082 0x18c41c0862d056e 0x90411f804308ba) (w 0x23142ba86390042 0x942ee813701c6 0xb401a802f0b8e 0x1acc164803e8043)) (q (w 0x90411f82b1056e 0x18b424f8639026e 0x177401080350006 0xc3168029004a) (w 0x90411f85750042 0xe00580250bba 0x8602580bb01b9 0x96001807f099d)))) (q (q (q (w 0x5a014c0330705 0x2dc021402d8016 0xce15f804c805f 0xd6370804100c9) (w 0x52201fc0b701b5 0x2dc06f4043816e 0x13605b80dc808b 0x1312000c0030001)) (q (w 0xc25a40678006 0x1a605b806880db 0x182038c0030511 0x2dc00e40618006) (w 0xee001803a803b 0x29a001c0030071 0x2dc0104039816e 0x1ce045802e8043))) (q (q (w 0x3e201cc10f0071 0xe04009407591fa 0x1de011802e8027 0x1da036c0b900d9) (w 0x1449a40778026 0xa4229845b09e2 0x1dc056837d0702 0x13203cc03d09c6)) (q (w 0xb1c159805d06ae 0x2074038805a809b 0x4ac1e6805e80b7 0x1354275826700b6) (w 0xcb41b5803b00ce 0x13402782c7065e 0xfa02dc2c700ba 0x4dc49a40038006)))))) (q (q (q (q (q (w 0x163402d817302de 0x116c026804100a2 0x12c001404188a6 0x1b2001c2b506d6) (w 0x135413380030176 0x112001c32f0076 0x116c001804f0102 0x22e4009803d00ee)) (q (w 0xc3c1be83810052 0x142de400380f2 0xc01dc5b50b5e 0x1e4020845308b6) (w 0x22e4009803d00ee 0xc3c1be83810052 0x9401f400380ba 0xc16280610042))) (q (q (w 0x8645c803d00f2 0x94000804f0089 0x22e401080bb0172 0xf400182c500c2) (w 0x1e4020803b00f2 0xf400988b9061e 0xa403b845308b6 0x117c2c8837d0702)) (q (w 0xdf41c0802900ee 0x4dc09740018336 0x3400384d08007 0xa000c0010022) (w 0xdf400b800383ae 0x8400085268043 0x9601c853c8043 0x9d4191806f012d)))) (q (q (q (w 0x75c36786fd0686 0x8401280170132 0x4c1be83810052 0x7c01740218002) (w 0x7e01080130046 0x5c04c80270e25 0x151200fc01f06fa 0x8400f853700d2)) (q (w 0x4c1be83810052 0x117c2c840018002 0x1dc1be83810052 0xdf449640018002) (w 0x122000c0010027 0x15400b80150302 0x56000837d0026 0x54009819f0001))) (q (q (w 0x1c00680088003 0x149c19485a2800f 0x26005892d0002 0x3a006c0010705) (w 0x11a007c01d0002 0x4e0a68087041e 0x168c00488650335 0xafc03240098002)) (q (w 0x40048052802b 0x403940099172 0x260048526803b 0x7e111822b0055) (w 0x1aa00dc01b0e91 0x22ec0a684ed057e 0x860048017026e 0x15c06b82c10035))))) (q (q (q (q (w 0x2400b80210037 0x168c01a800d0b22 0x8600480170002 0x4dc3a7803300e9) (w 0x6e00480170036 0x168c38a8795015d 0x211c0cd40238002 0x168c01185910122)) (q (w 0x34010801b0002 0xe00180088037 0x6c00180131175 0x1642009c009002e) (w 0x2f402140218006 0x88c00f81c10386 0x1e5430d85a50cf2 0x56c01080910326))) (q (q (w 0x119c251849f076a 0x4c1ee80010b46 0x2400b800f0036 0x244420080ac8027) (w 0x3400d8013006e 0x16440488019001e 0x5c00d80030b46 0x2d2001c0010012)) (q (w 0x6c0098003000a 0x192001c8b9001e 0x5c002c00d00b2 0xe00181070012) (w 0x18c006801501f1 0x3600480170006 0xc006809f0039 0x3c2048910801f)))) (q (w 0x2c0068003126a 0x22ea006c0310007 0x42d1800d0f2a 0xe3c08002801b) (w 0xe001800d0335 0xc0028011000d 0x22e4004802d0016 0x100a6)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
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
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h79 h84 h86 h90 h95 h109 h119 h123 h125 h126 h128 h136
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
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
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2074841 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1502,(R u63 Z2808 63),(R Z4055 u109 109)⟩,⟨Z517,(R u98 Z1828 98),(R u63 Z3135 63),(R Z4129 u109 109)⟩,⟨Z793,(R u98 Z2148 98),Z3899,Z793⟩,⟨Z1216,(R u127 (R u111 Z2425 111) 127),(R Z3974 u79 79),Z1216⟩⟩,⟨⟨(R u65 Z129 65),(R u63 Z1569 63),Z2901,Z4072⟩,⟨(R Z564 u79 79),(R u98 Z1936 98),(R u63 Z3240 63),Z4154⟩,⟨(R u18 (R u1 Z840 1) 18),(R u111 Z2207 111),Z3916,(R u18 (R u1 Z840 1) 18)⟩,⟨(R Z1286 u90 90),Z2538,Z3995,(R Z1286 u90 90)⟩⟩,⟨⟨Z300,(R u34 (R u1 Z1666 1) 34),(R (R Z2961 u123 123) u125 125),Z4091⟩,⟨Z652,(R u111 Z2002 111),Z3489,Z652⟩,⟨(R u18 Z981 18),Z2258,Z3936,(R u18 Z981 18)⟩,⟨Z1395,(R (R Z2642 u119 119) u123 123),Z4017,Z1395⟩⟩,⟨⟨Z403,Z1746,(R u63 Z3035 63),Z4110⟩,⟨(R (R Z750 u47 47) u143 143),Z2056,Z3729,(R (R Z750 u47 47) u143 143)⟩,⟨Z1145,(R (R Z2299 u47 47) u173 173),Z3955,Z1145⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z2721 u181 181),Z4038,(R (R Z1446 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1525 u62 62),(R u63 Z2817 63),Z4059⟩,⟨Z524,(R u98 Z1839 98),(R u63 Z3139 63),Z4135⟩,⟨Z814,(R u98 Z2160 98),Z3903,Z814⟩,⟨(R (R Z1229 u84 84) u86 86),(R (R Z2458 u47 47) u176 176),(R Z3978 u79 79),(R (R Z1229 u84 84) u86 86)⟩⟩,⟨⟨Z194,Z1606,(R (R Z2910 u119 119) u128 128),Z4076⟩,⟨Z610,(R u98 Z1943 98),(R u63 Z3269 63),Z4159⟩,⟨(R u82 (R u65 Z866 65) 82),Z2230,Z3923,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1350,(R u34 (R u18 Z2560 18) 34),Z4000,Z1350⟩⟩,⟨⟨Z314,(R u98 (R u65 Z1692 65) 98),(R u126 Z2992 126),Z4095⟩,⟨(R (R Z670 u79 79) u109 109),Z2020,Z3496,(R (R Z670 u79 79) u109 109)⟩,⟨Z1046,Z2266,Z3941,Z1046⟩,⟨Z1404,Z2652,Z4022,Z1404⟩⟩,⟨⟨(R u65 Z440 65),Z1778,(R Z3092 u188 188),Z4115⟩,⟨Z780,Z2065,Z3793,Z780⟩,⟨(R Z1155 u151 151),Z2330,Z3959,(R Z1155 u151 151)⟩,⟨Z1467,Z2733,Z4042,Z1467⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u126 Z1542 126),(R u63 Z2824 63),Z4063⟩,⟨Z531,Z1854,(R u126 Z3222 126),Z4139⟩,⟨Z818,Z2180,Z3907,Z818⟩,⟨Z1235,(R u111 Z2463 111),Z3984,Z1235⟩⟩,⟨⟨(R u65 Z227 65),(R Z1631 u160 160),(R Z2934 u185 185),Z4081⟩,⟨Z618,(R (R Z1979 u47 47) u167 167),(R u63 Z3273 63),Z4165⟩,⟨Z917,Z2242,Z3927,Z917⟩,⟨(R Z1367 u155 155),(R u98 (R u82 Z2586 82) 98),Z4006,(R Z1367 u155 155)⟩⟩,⟨⟨Z320,(R u98 Z1730 98),(R Z3015 u90 90),Z4099⟩,⟨Z704,Z2041,Z3613,Z704⟩,⟨Z1069,Z2275,Z3946,Z1069⟩,⟨Z1418,Z2679,Z4028,Z1418⟩⟩,⟨⟨(R u65 Z449 65),Z1792,Z3112,Z4119⟩,⟨Z784,Z2083,Z3843,Z784⟩,⟨(R (R Z1181 u95 95) u119 119),(R u126 Z2367 126),(R Z3965 u79 79),(R (R Z1181 u95 95) u119 119)⟩,⟨(R Z1473 u157 157),(R Z2751 u125 125),Z4046,(R Z1473 u157 157)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u63 Z1562 63),(R Z2883 u184 184),Z4068⟩,⟨Z548,Z1894,(R (R u126 (R Z3227 u125 125) 126) u128 128),Z4147⟩,⟨Z823,(R (R Z2195 u47 47) u171 171),Z3912,Z823⟩,⟨Z1277,Z2499,Z3988,Z1277⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1656 u95 95) u128 128),Z2948,Z4085⟩,⟨Z631,Z1985,Z3325,Z631⟩,⟨Z963,Z2254,Z3931,Z963⟩,⟨(R (R Z1390 u95 95) u123 123),Z2624,Z4011,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z336,(R u98 Z1737 98),(R u63 Z3025 63),Z4105⟩,⟨Z723,Z2047,Z3637,Z723⟩,⟨(R u18 Z1077 18),Z2286,(R Z3951 u109 109),(R u18 Z1077 18)⟩,⟨Z1439,(R Z2697 u84 84),Z4034,Z1439⟩⟩,⟨⟨Z498,Z1799,(R (R Z3119 u123 123) u128 128),(R Z4125 u109 109)⟩,⟨Z789,(R Z2115 u109 109),Z3868,Z789⟩,⟨Z1190,(R u126 Z2375 126),(R Z3969 u79 79),Z1190⟩,⟨(R (R Z1497 u95 95) u125 125),(R u126 Z2781 126),Z4051,(R (R Z1497 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1503,(R u63 Z2811 63),Z4056⟩,⟨Z518,(R u98 Z1829 98),(R u63 Z3136 63),(R Z4130 u109 109)⟩,⟨Z795,(R u98 Z2151 98),Z3900,Z795⟩,⟨Z1217,(R u111 (R (R Z2430 u79 79) u109 109) 111),(R Z3975 u79 79),Z1217⟩⟩,⟨⟨(R u65 Z130 65),(R u63 Z1571 63),(R (R Z2906 u119 119) u128 128),Z4073⟩,⟨Z565,(R u98 Z1937 98),(R u63 Z3241 63),Z4155⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z2220 u123 123),Z3918,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u18 Z1293 18),Z2539,Z3996,(R u18 Z1293 18)⟩⟩,⟨⟨Z308,(R u34 (R u1 Z1668 1) 34),(R (R Z2964 u123 123) u125 125),Z4092⟩,⟨(R (R Z666 u79 79) u109 109),Z2011,Z3491,(R (R Z666 u79 79) u109 109)⟩,⟨(R u18 Z985 18),Z2259,Z3937,(R u18 Z985 18)⟩,⟨Z1399,(R (R Z2645 u119 119) u123 123),Z4018,Z1399⟩⟩,⟨⟨Z404,Z1763,(R u63 Z3036 63),Z4111⟩,⟨Z777,Z2057,Z3745,Z777⟩,⟨(R Z1151 u151 151),(R (R Z2300 u47 47) u173 173),Z3956,(R Z1151 u151 151)⟩,⟨Z1447,(R Z2722 u181 181),Z4039,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1529,(R u63 Z2820 63),Z4060⟩,⟨Z525,(R u98 Z1841 98),(R u63 Z3140 63),Z4136⟩,⟨Z815,(R u98 Z2161 98),Z3904,Z815⟩,⟨(R (R Z1230 u84 84) u86 86),(R (R Z2459 u47 47) u176 176),(R Z3979 u79 79),(R (R Z1230 u84 84) u86 86)⟩⟩,⟨⟨(R u1 Z211 1),Z1617,(R Z2911 u128 128),Z4077⟩,⟨Z613,(R u98 Z1948 98),(R u63 Z3270 63),Z4160⟩,⟨(R u18 Z890 18),Z2233,Z3924,(R u18 Z890 18)⟩,⟨(R Z1363 u155 155),(R u34 (R u18 Z2561 18) 34),Z4003,(R Z1363 u155 155)⟩⟩,⟨⟨Z315,(R u98 (R u65 Z1694 65) 98),Z2994,Z4096⟩,⟨Z671,Z2029,Z3521,Z671⟩,⟨Z1063,Z2268,Z3942,Z1063⟩,⟨Z1407,Z2670,(R Z4024 u109 109),Z1407⟩⟩,⟨⟨(R u65 Z443 65),Z1780,(R Z3093 u188 188),Z4116⟩,⟨Z781,Z2070,Z3794,Z781⟩,⟨(R (R Z1177 u95 95) u119 119),Z2331,(R Z3962 u79 79),(R (R Z1177 u95 95) u119 119)⟩,⟨(R Z1469 u157 157),(R (R Z2747 u119 119) u125 125),Z4043,(R Z1469 u157 157)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1547 u86 86) u90 90),(R u63 Z2826 63),Z4065⟩,⟨Z541,Z1866,(R (R u126 (R Z3224 u125 125) 126) u128 128),Z4142⟩,⟨Z819,Z2186,(R Z3908 u109 109),Z819⟩,⟨Z1248,(R u111 Z2465 111),Z3985,Z1248⟩⟩,⟨⟨(R u65 Z231 65),Z1643,(R Z2935 u185 185),Z4082⟩,⟨Z621,(R (R Z1982 u47 47) u167 167),(R u63 Z3274 63),Z621⟩,⟨Z935,Z2247,Z3928,Z935⟩,⟨Z1369,(R u98 (R u82 Z2587 82) 98),Z4008,Z1369⟩⟩,⟨⟨Z330,(R u98 Z1732 98),(R u63 Z3019 63),Z4100⟩,⟨Z713,Z2043,Z3632,Z713⟩,⟨(R Z1070 u86 86),Z2281,Z3948,(R Z1070 u86 86)⟩,⟨Z1426,Z2681,Z4029,Z1426⟩⟩,⟨⟨(R u65 Z450 65),Z1794,Z3113,Z4121⟩,⟨Z785,Z2093,Z3849,Z785⟩,⟨Z1182,(R u126 Z2369 126),(R Z3966 u79 79),Z1182⟩,⟨Z1478,(R (R Z2752 u119 119) u125 125),Z4047,Z1478⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u63 Z1563 63),(R Z2884 u184 184),(R Z4069 u109 109)⟩,⟨Z554,(R Z1900 u109 109),(R u63 Z3232 63),Z4148⟩,⟨(R Z827 u79 79),(R (R Z2196 u47 47) u171 171),Z3913,(R Z827 u79 79)⟩,⟨Z1280,Z2511,Z3991,Z1280⟩⟩,⟨⟨Z288,(R (R Z1657 u95 95) u128 128),Z2958,Z4086⟩,⟨Z633,(R u111 Z1986 111),Z3327,Z633⟩,⟨(R Z964 u84 84),Z2255,Z3933,(R Z964 u84 84)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2630,Z4012,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z345,(R u98 Z1740 98),(R u63 Z3029 63),Z4107⟩,⟨(R (R Z747 u47 47) u143 143),Z2051,Z3641,(R (R Z747 u47 47) u143 143)⟩,⟨Z1129,Z2295,Z3952,Z1129⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z2699 u84 84),Z4035,(R (R Z1441 u84 84) u90 90)⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R u34 Z1801 34),(R (R Z3120 u123 123) u128 128),(R Z4126 u109 109)⟩,⟨Z790,(R u34 Z2125 34),Z3895,Z790⟩,⟨Z1191,(R Z2377 u109 109),(R Z3970 u79 79),Z1191⟩,⟨(R (R Z1499 u95 95) u125 125),(R u126 Z2787 126),Z4052,(R (R Z1499 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1512,(R u63 Z2814 63),Z4057⟩,⟨Z519,(R u98 Z1836 98),(R u63 Z3137 63),(R Z4131 u109 109)⟩,⟨Z796,(R u98 Z2154 98),Z3901,Z796⟩,⟨Z1218,Z2435,(R Z3976 u79 79),Z1218⟩⟩,⟨⟨Z185,(R u63 Z1572 63),(R (R Z2907 u119 119) u128 128),Z4074⟩,⟨Z597,(R u98 Z1938 98),(R u63 Z3245 63),Z4156⟩,⟨(R u82 (R u65 Z862 65) 82),Z2223,(R Z3919 u79 79),(R u82 (R u65 Z862 65) 82)⟩,⟨(R u18 Z1297 18),(R u34 (R u18 Z2551 18) 34),(R Z3997 u109 109),(R u18 Z1297 18)⟩⟩,⟨⟨Z309,(R u34 (R u1 Z1669 1) 34),Z2965,Z4093⟩,⟨(R (R Z667 u79 79) u109 109),Z2013,Z3493,(R (R Z667 u79 79) u109 109)⟩,⟨Z1023,Z2261,Z3938,Z1023⟩,⟨Z1400,(R (R Z2646 u119 119) u123 123),Z4019,Z1400⟩⟩,⟨⟨(R u65 Z434 65),Z1769,(R u63 Z3037 63),Z4112⟩,⟨Z778,Z2059,Z3756,Z778⟩,⟨(R Z1153 u151 151),(R (R Z2302 u47 47) u173 173),Z3957,(R Z1153 u151 151)⟩,⟨Z1455,(R Z2724 u181 181),(R Z4040 u109 109),Z1455⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u126 Z1530 126),(R u63 Z2821 63),Z4061⟩,⟨Z529,Z1850,(R u126 Z3220 126),Z4137⟩,⟨Z816,Z2166,Z3905,Z816⟩,⟨(R (R Z1231 u84 84) u86 86),(R (R Z2460 u47 47) u176 176),Z3982,(R (R Z1231 u84 84) u86 86)⟩⟩,⟨⟨(R u65 Z225 65),(R Z1629 u160 160),Z2912,Z4079⟩,⟨Z616,Z1958,(R u63 Z3271 63),Z4162⟩,⟨(R u18 (R Z900 u2 2) 18),Z2236,Z3925,(R u18 (R Z900 u2 2) 18)⟩,⟨(R Z1364 u155 155),(R u98 (R u82 Z2577 82) 98),Z4004,(R Z1364 u155 155)⟩⟩,⟨⟨Z317,(R u98 (R u65 Z1695 65) 98),(R u126 Z2997 126),Z4097⟩,⟨Z681,Z2031,Z3582,Z681⟩,⟨Z1064,Z2269,Z3944,Z1064⟩,⟨Z1412,Z2671,Z4025,Z1412⟩⟩,⟨⟨(R u65 Z446 65),Z1789,(R Z3094 u188 188),Z4117⟩,⟨Z782,Z2076,Z3813,Z782⟩,⟨(R (R Z1179 u95 95) u119 119),Z2333,(R Z3963 u79 79),(R (R Z1179 u95 95) u119 119)⟩,⟨(R Z1470 u157 157),(R (R Z2748 u119 119) u125 125),Z4044,(R Z1470 u157 157)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u63 Z1557 63),Z2859,Z4066⟩,⟨Z542,Z1867,(R (R u126 (R Z3225 u125 125) 126) u128 128),Z4144⟩,⟨Z820,(R (R Z2191 u47 47) u171 171),Z3909,Z820⟩,⟨Z1273,(R Z2487 u128 128),Z3986,Z1273⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1654 u95 95) u128 128),(R Z2938 u185 185),(R Z4083 u109 109)⟩,⟨Z622,(R (R Z1983 u47 47) u167 167),Z3317,Z622⟩,⟨Z960,Z2252,Z3929,Z960⟩,⟨Z1370,Z2594,Z4009,Z1370⟩⟩,⟨⟨Z332,(R u98 Z1735 98),(R u63 Z3023 63),Z4103⟩,⟨Z720,Z2044,Z3633,Z720⟩,⟨(R Z1072 u86 86),Z2284,Z3949,(R Z1072 u86 86)⟩,⟨Z1427,Z2690,Z4030,Z1427⟩⟩,⟨⟨(R u65 Z452 65),Z1795,Z3117,Z4122⟩,⟨Z786,Z2106,Z3854,Z786⟩,⟨Z1184,(R u126 Z2371 126),(R Z3967 u79 79),Z1184⟩,⟨(R (R Z1495 u95 95) u125 125),Z2753,Z4048,(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u63 Z1566 63),Z2897,Z4070⟩,⟨Z558,(R u34 Z1910 34),(R u63 Z3237 63),Z4150⟩,⟨(R u18 (R u1 Z833 1) 18),(R u111 Z2197 111),Z3914,(R u18 (R u1 Z833 1) 18)⟩,⟨(R Z1282 u90 90),Z2525,Z3992,(R Z1282 u90 90)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1659,(R (R Z2959 u123 123) u125 125),Z4089⟩,⟨Z634,(R u111 Z1995 111),Z3328,Z634⟩,⟨(R Z966 u84 84),Z2256,Z3934,(R Z966 u84 84)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2636,Z4013,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R Z348 u79 79),(R u98 Z1742 98),(R u63 Z3030 63),Z4108⟩,⟨(R (R Z748 u47 47) u143 143),Z2053,Z3642,(R (R Z748 u47 47) u143 143)⟩,⟨Z1132,Z2296,Z3953,Z1132⟩,⟨(R (R Z1442 u84 84) u90 90),Z2700,Z4036,(R (R Z1442 u84 84) u90 90)⟩⟩,⟨⟨Z512,(R u98 Z1826 98),(R Z3121 u123 123),(R Z4127 u109 109)⟩,⟨Z791,(R u34 Z2128 34),Z3896,Z791⟩,⟨Z1192,(R u127 (R u111 Z2414 111) 127),(R (R Z3971 u79 79) u109 109),Z1192⟩,⟨Z1500,(R u126 Z2793 126),Z4053,Z1500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1514,(R u63 Z2815 63),Z4058⟩,⟨Z522,(R u98 Z1837 98),(R u63 Z3138 63),Z4134⟩,⟨Z797,(R u98 Z2157 98),Z3902,Z797⟩,⟨Z1228,(R (R Z2456 u47 47) u176 176),(R Z3977 u79 79),Z1228⟩⟩,⟨⟨(R (R Z188 u66 66) u84 84),(R u63 Z1573 63),(R (R Z2909 u119 119) u128 128),Z4075⟩,⟨Z598,(R u98 Z1942 98),(R (R u63 (R Z3247 u47 47) 63) u191 191),Z4158⟩,⟨(R u82 (R u65 Z864 65) 82),Z2229,Z3921,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1341,(R u34 (R u18 Z2557 18) 34),(R Z3998 u109 109),Z1341⟩⟩,⟨⟨Z310,(R u98 (R u65 Z1689 65) 98),(R Z2991 u62 62),Z4094⟩,⟨(R (R Z668 u79 79) u109 109),Z2019,Z3495,(R (R Z668 u79 79) u109 109)⟩,⟨Z1038,Z2265,(R Z3940 u79 79),Z1038⟩,⟨Z1401,Z2647,Z4020,Z1401⟩⟩,⟨⟨(R u65 Z437 65),Z1770,Z3071,(R Z4114 u109 109)⟩,⟨Z779,Z2064,Z3765,Z779⟩,⟨(R Z1154 u151 151),Z2329,Z3958,(R Z1154 u151 151)⟩,⟨Z1457,(R Z2726 u181 181),Z4041,Z1457⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u126 Z1536 126),(R u63 Z2823 63),Z4062⟩,⟨Z530,Z1852,(R u126 Z3221 126),Z4138⟩,⟨Z817,Z2170,Z3906,Z817⟩,⟨(R (R Z1234 u84 84) u86 86),(R u111 Z2462 111),Z3983,(R (R Z1234 u84 84) u86 86)⟩⟩,⟨⟨(R u65 Z226 65),(R Z1630 u160 160),(R Z2933 u185 185),Z4080⟩,⟨Z617,Z1974,(R u63 Z3272 63),Z4163⟩,⟨(R (R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86) u90 90),Z2241,Z3926,(R (R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86) u90 90)⟩,⟨(R Z1366 u155 155),(R u98 (R u82 Z2583 82) 98),Z4005,(R Z1366 u155 155)⟩⟩,⟨⟨Z318,(R u34 (R Z1729 u2 2) 34),(R u126 Z3003 126),Z4098⟩,⟨Z701,Z2040,Z3602,Z701⟩,⟨Z1065,Z2271,Z3945,Z1065⟩,⟨Z1413,Z2678,Z4027,Z1413⟩⟩,⟨⟨(R u65 Z447 65),Z1791,(R Z3096 u188 188),Z4118⟩,⟨Z783,Z2077,Z3823,Z783⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2354 u62 62),(R Z3964 u79 79),(R (R Z1180 u95 95) u119 119)⟩,⟨(R Z1471 u157 157),(R (R Z2750 u119 119) u125 125),Z4045,(R Z1471 u157 157)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u63 Z1560 63),Z2874,Z4067⟩,⟨Z546,Z1881,(R (R u126 (R Z3226 u125 125) 126) u128 128),Z4146⟩,⟨Z822,(R (R Z2193 u47 47) u171 171),Z3911,Z822⟩,⟨Z1274,Z2488,Z3987,Z1274⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1655 u95 95) u128 128),Z2947,(R Z4084 u109 109)⟩,⟨Z628,(R (R Z1984 u47 47) u167 167),Z3318,Z628⟩,⟨Z961,Z2253,(R Z3930 u109 109),Z961⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z2615 u179 179),Z4010,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z333,(R u98 Z1736 98),(R u63 Z3024 63),(R Z4104 u109 109)⟩,⟨Z722,Z2045,Z3635,Z722⟩,⟨(R Z1074 u86 86),Z2285,Z3950,(R Z1074 u86 86)⟩,⟨Z1430,(R Z2696 u84 84),Z4032,Z1430⟩⟩,⟨⟨Z486,Z1798,(R (R Z3118 u123 123) u128 128),(R Z4124 u109 109)⟩,⟨Z787,(R Z2112 u109 109),Z3866,Z787⟩,⟨Z1187,(R u126 Z2374 126),(R Z3968 u79 79),Z1187⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z2778 u62 62),Z4050,(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u63 Z1568 63),Z2898,Z4071⟩,⟨(R Z560 u79 79),(R u34 Z1922 34),(R u63 Z3238 63),Z4153⟩,⟨(R u18 (R u1 Z836 1) 18),(R u111 Z2201 111),Z3915,(R u18 (R u1 Z836 1) 18)⟩,⟨(R Z1285 u90 90),Z2537,Z3994,(R Z1285 u90 90)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u34 (R u1 Z1663 1) 34),(R (R Z2960 u123 123) u125 125),Z4090⟩,⟨Z650,(R u111 Z1999 111),Z3488,Z650⟩,⟨(R u18 Z972 18),Z2257,Z3935,(R u18 Z972 18)⟩,⟨Z1394,(R (R Z2641 u119 119) u123 123),Z4014,Z1394⟩⟩,⟨⟨Z401,(R u98 (R Z1745 u66 66) 98),(R u63 Z3031 63),Z4109⟩,⟨(R (R Z749 u47 47) u143 143),Z2054,Z3726,(R (R Z749 u47 47) u143 143)⟩,⟨Z1139,(R (R Z2297 u47 47) u173 173),Z3954,Z1139⟩,⟨(R (R Z1444 u84 84) u90 90),Z2716,Z4037,(R (R Z1444 u84 84) u90 90)⟩⟩,⟨⟨Z513,(R u98 Z1827 98),(R (R Z3122 u123 123) u128 128),(R Z4128 u109 109)⟩,⟨Z792,(R u98 Z2145 98),(R Z3897 u79 79),Z792⟩,⟨Z1202,(R u127 (R u111 Z2416 111) 127),(R Z3972 u79 79),Z1202⟩,⟨Z1501,(R Z2802 u86 86),Z4054,Z1501⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
