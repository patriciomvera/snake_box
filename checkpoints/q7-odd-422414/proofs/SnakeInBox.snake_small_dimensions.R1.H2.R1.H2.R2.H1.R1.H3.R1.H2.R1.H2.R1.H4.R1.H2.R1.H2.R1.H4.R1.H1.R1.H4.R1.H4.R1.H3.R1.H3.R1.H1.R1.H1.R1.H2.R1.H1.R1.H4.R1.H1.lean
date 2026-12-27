import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2527757 : Store4 := (node (node (node (node (node (lf 548871) (lf 4362592315) (lf 1044962122311188646) (lf 15369207836)) (node (lf 12550643859) (lf 15638143177) (lf 1974385) (lf 138551351017536)) (node (lf 837765199746654370) (lf 1089987672217763986) (lf 136905574121688) (lf 136355548954736)) (node (lf 12416622741) (lf 53332555816989) (lf 3350935) (lf 12416622741))) (node (node (lf 13356032135) (lf 614467) (lf 9150634525732254580904) (lf 1335386)) (node (lf 53330676293661) (lf 15906611405) (lf 4501537042520553046098) (lf 16241942642)) (node (lf 495430047092826150) (lf 65426915254355) (lf 2056435) (lf 495430047092826150)) (node (lf 12953526453) (lf 6510338139) (lf 3342709) (lf 12953526453))) (node (node (lf 1695879) (lf 1745101) (lf 1941613) (lf 123156980039726)) (node (lf 1482921) (lf 62127843434569) (lf 112434676543674628493180980) (lf 15369683030)) (node (lf 106114751783081) (lf 66526963769417) (lf 1139548161054572732) (lf 106114751783081)) (node (lf 9150449853405299277976) (lf 123709823844560) (lf 126453501706256) (lf 9150449853405299277976))) (node (node (lf 954862087250813074) (lf 127007486173319) (lf 7584211047) (lf 126456320278586)) (node (lf 3825606697) (lf 132506252353737) (lf 7986896999) (lf 131956428636256)) (node (lf 12550840499) (lf 136904298930329) (lf 909375) (lf 12550840499)) (node (lf 106115557187757) (lf 1892455) (lf 15369175064) (lf 106115557187757)))) (node (node (node (lf 1335431) (lf 4722659250934311747632) (lf 66528037642343) (lf 136349911810076)) (node (lf 414364153214640148) (lf 1663051) (lf 132507192074449) (lf 14362894422)) (node (lf 11879686315) (lf 14564368595) (lf 136904768684216) (lf 138555109113976)) (node (lf 16443154581) (lf 139103322218709) (lf 3227973) (lf 16443154581))) (node (node (lf 756688309946753158) (lf 1663171) (lf 16846266595) (lf 16107462768)) (node (lf 53330676293649) (lf 61028331806795) (lf 134706483716275) (lf 16913031292)) (node (lf 16040452263) (lf 4353854987594686316566) (lf 4722929499901061333084) (lf 16040452263)) (node (lf 12953526425) (lf 6376087631) (lf 85771570872336) (lf 12953526425))) (node (node (lf 11879456905) (lf 1630279) (lf 16980517101) (lf 131953073193006)) (node (lf 1876149) (lf 62128917192777) (lf 139104664576213) (lf 136353804124246)) (node (lf 132503030849681) (lf 119311441764505) (lf 1056887) (lf 132503030849681)) (node (lf 549473243426676778) (lf 123709823844560) (lf 138548129792016) (lf 549473243426676778))) (node (node (lf 48930482233367) (lf 8486466154191170060422) (lf 7449927727) (lf 138550948364346)) (node (lf 15637749927) (lf 8265082710607389065360) (lf 66528440393817) (lf 15436914790)) (node (lf 12550824083) (lf 9150562459341049888920) (lf 2048238) (lf 12550824083)) (node (lf 139100906021037) (lf 4353927054535982366758) (lf 136349643374616) (lf 139100906021037)))) (node (node (node (lf 106663500726406) (lf 106115557171377) (lf 136904835915977) (lf 12483584058)) (node (lf 14832607389) (lf 113263389532354) (lf 132506789224625) (lf 15033983072)) (node (lf 11879686285) (lf 14832836821) (lf 8389615707) (lf 11879686285)) (node (lf 1507506) (lf 139103322218653) (lf 3162439) (lf 1507506))) (node (node (lf 112161729937549) (lf 630851) (lf 16040878251) (lf 16912769148)) (node (lf 1400995) (lf 495447641359466566) (lf 1126034063570518226) (lf 15369617486)) (node (lf 62126769446959) (lf 14497276114) (lf 139105067180221) (lf 62126769446959)) (node (lf 16711622809) (lf 53332555800609) (lf 105562780467216) (lf 16711622809))) (node (node (lf 1220755) (lf 47834057990151) (lf 16980484269) (lf 105565599039546)) (node (lf 127005338443943) (lf 123709085573321) (lf 136905641074869) (lf 1876058)) (node (lf 106114751733905) (lf 136903762043081) (lf 1007735) (lf 106114751733905)) (node (lf 12550824107) (lf 8929260084949279064226) (lf 102264782405656) (lf 12550824107))) (node (node (lf 119309428007049) (lf 5973352521) (lf 16175194319) (lf 117660629778496)) (node (lf 12416524425) (lf 50033618231379) (lf 4722911483303528562776) (lf 16644874360)) (node (lf 3825639445) (lf 4501428942933745877066) (lf 8658067521) (lf 3825639445)) (node (lf 106115557073053) (lf 131407277777063) (lf 102265050841116) (lf 106115557073053)))) (node (node (node (lf 11208302727) (lf 12953551024) (lf 136905372803241) (lf 1597603)) (node (lf 35736342732825) (lf 15906480331) (lf 1085498367650955440) (lf 15436636262)) (node (lf 15906218125) (lf 14832803989) (lf 8255135803) (lf 15906218125)) (node (lf 1515577) (lf 1008927826794610844) (lf 3244397) (lf 1515577))) (node (node (lf 1433745) (lf 1745091) (lf 1071986468854513834) (lf 13087653934)) (node (lf 1384611) (lf 16040714439) (lf 2007157) (lf 136353267253326)) (node (lf 62126769446929) (lf 66526963769431) (lf 139104664395965) (lf 62126769446929)) (node (lf 106115288604825) (lf 4722803383716721328160) (lf 117657408552976) (lf 106115288604825))) (node (node (lf 14161436819) (lf 127008023060679) (lf 132507057627309) (lf 117660227125306)) (node (lf 15503581351) (lf 132505178595473) (lf 9298276040562678857908) (lf 16643981402)) (node (lf 7084346957107568115856) (lf 123709622493337) (lf 974959) (lf 7084346957107568115856)) (node (lf 68723839311931) (lf 1876195) (lf 113259898847256) (lf 68723839311931))) (node (node (lf 118759605084296) (lf 13490512009) (lf 1958063) (lf 126456722931776)) (node (lf 102816082665643) (lf 118211795902611) (lf 136905641238745) (lf 133056342933606)) (node (lf 12685058227) (lf 1810525) (lf 8657969249) (lf 12685058227)) (node (lf 139100905906333) (lf 127008828350631) (lf 113260167282716) (lf 139100905906333))))) (node (node (node (node (lf 548875) (lf 4362592303) (lf 1071984270166769830) (lf 126454307012636)) (node (lf 1532051) (lf 14564270217) (lf 62129856946257) (lf 13825065027)) (node (lf 3288703019) (lf 1744981) (lf 136905574121656) (lf 138554572243056)) (node (lf 16443187381) (lf 68725718605909) (lf 3309861) (lf 16443187381))) (node (node (lf 1122313) (lf 680003) (lf 9150666052578913616040) (lf 15033720928)) (node (lf 35736342700049) (lf 14832738445) (lf 4501537042520552914994) (lf 16643981379)) (node (lf 11879702695) (lf 4353854988144777773126) (lf 16846315707) (lf 11879702695)) (node (lf 12416622745) (lf 6510338135) (lf 3252619) (lf 12416622745))) (node (node (lf 1695919) (lf 1876173) (lf 68727060930637) (lf 11677769774)) (node (lf 1876137) (lf 62128917192783) (lf 139104933028083) (lf 126458199326806)) (node (lf 132503030849705) (lf 66526963769369) (lf 1139548160517701820) (lf 132503030849705)) (node (lf 1531963) (lf 15101296856) (lf 131951059927056) (lf 1531963))) (node (node (lf 954862087519248530) (lf 127008023044231) (lf 7584211023) (lf 131953878499386)) (node (lf 11879653543) (lf 123709085524113) (lf 7986896983) (lf 133055940280416)) (node (lf 12148170899) (lf 136903761928345) (lf 778303) (lf 12148170899)) (node (lf 106115557187741) (lf 65427854647335) (lf 126454038577176) (lf 106115557187741)))) (node (node (node (lf 1597575) (lf 4722659250934311747616) (lf 136905372803303) (lf 138548935098396)) (node (lf 414364153214640140) (lf 50033081294923) (lf 132507057856721) (lf 737347)) (node (lf 12684992683) (lf 14832804051) (lf 1121530463204868280) (lf 12684992683)) (node (lf 12416606375) (lf 123709890928797) (lf 3260741) (lf 12416606375))) (node (node (lf 900812294115631238) (lf 1728707) (lf 15906660523) (lf 16241279011)) (node (lf 319523) (lf 4058707078566841499718) (lf 134706483585203) (lf 117661569302606)) (node (lf 1071953480082866342) (lf 119311441748167) (lf 4722929499901061333052) (lf 1071953480082866342)) (node (lf 16711688377) (lf 6376054863) (lf 10939924496) (lf 16711688377))) (node (node (lf 14026940553) (lf 47834058006599) (lf 16175177933) (lf 133052584837166)) (node (lf 1026919682631073954) (lf 62128917192721) (lf 139104664576181) (lf 138552827412566)) (node (lf 106114751766673) (lf 123709622509769) (lf 1056879) (lf 106114751766673)) (node (lf 103916399648939) (lf 1859683) (lf 85772107743256) (lf 103916399648939))) (node (node (lf 48932092846103) (lf 8486466157489704943750) (lf 7449731119) (lf 12885450816)) (node (lf 12416589993) (lf 8855378520966094717072) (lf 66528440393785) (lf 16108003440)) (node (lf 16308986035) (lf 9150593986187708924056) (lf 8658067577) (lf 16308986035)) (node (lf 139100906021021) (lf 4353927053985891008550) (lf 138548666662936) (lf 139100906021021)))) (node (node (node (lf 2617434119) (lf 106115490054320) (lf 136904835915945) (lf 12886237248)) (node (lf 121508719730829) (lf 5436448781) (lf 1085498367919587536) (lf 827459)) (node (lf 15906250925) (lf 16443449557) (lf 8389615675) (lf 15906250925)) (node (lf 12349489318) (lf 139103053717661) (lf 3318163) (lf 12349489318))) (node (node (lf 1187975) (lf 11953940565911115726914) (lf 16846184619) (lf 102266258800686)) (node (lf 1466531) (lf 114912858300615) (lf 1126034063570518194) (lf 126457662455886)) (node (lf 62125695688721) (lf 14497276102) (lf 139105067049149) (lf 62125695688721)) (node (lf 106115288703129) (lf 4722803383716721393744) (lf 9664225296) (lf 106115288703129))) (node (node (lf 12013707411) (lf 98531217785703672605851654) (lf 15906480301) (lf 12482797626)) (node (lf 11342766215) (lf 132505178595529) (lf 9298276040563618513076) (lf 15435874394)) (node (lf 132504104607913) (lf 119311441666201) (lf 1007727) (lf 132504104607913)) (node (lf 1126003273486450858) (lf 827491) (lf 105563317338136) (lf 1126003273486450858))) (node (node (lf 101165338624136) (lf 14027399367) (lf 16175194287) (lf 12885639232)) (node (lf 15637881001) (lf 63228026216531) (lf 4722911483303528562744) (lf 16912449637)) (node (lf 7852204085) (lf 549490837760467026) (lf 8658034801) (lf 7852204085)) (node (lf 139101174472877) (lf 128108608413863) (lf 105563585773596) (lf 139101174472877)))) (node (node (node (lf 13355786375) (lf 12953518256) (lf 132506789159081) (lf 13825761358)) (node (lf 53328528777241) (lf 14832771277) (lf 1085497268139327664) (lf 16107044931)) (node (lf 1433647) (lf 16443416725) (lf 16980599027) (lf 1433647)) (node (lf 66524816023605) (lf 1135030266232471708) (lf 3285391) (lf 66524816023605))) (node (node (lf 1695889) (lf 1679561) (lf 1126030764565676202) (lf 113261375242286)) (node (lf 1417379) (lf 1071971074416656582) (lf 68727597867123) (lf 138552290541646)) (node (lf 106114751783085) (lf 53332287348761) (lf 139104127525053) (lf 106114751783085)) (node (lf 136902151184553) (lf 4722803383716452892704) (lf 9664413712) (lf 136902151184553))) (node (node (lf 86321931657363) (lf 118210990497927) (lf 139104127393965) (lf 12482986042)) (node (lf 15503515783) (lf 132506252353741) (lf 8121147507) (lf 16912449626)) (node (lf 8855301943827497320616) (lf 136903762026649) (lf 974943) (lf 8855301943827497320616)) (node (lf 68723570860061) (lf 1908965) (lf 117657945423896) (lf 68723570860061))) (node (node (lf 972878684850651272) (lf 14564335817) (lf 16040911055) (lf 131954281152576)) (node (lf 11745468587) (lf 133604958691475) (lf 136905641238713) (lf 136354877866086)) (node (lf 12148170901) (lf 53332555817045) (lf 8657969217) (lf 12148170901)) (node (lf 7084401006900703232156) (lf 131407143297191) (lf 117658213859356) (lf 7084401006900703232156))))) (node (node (node (node (lf 9518817198302440800262) (lf 4228341807) (lf 1071983720075411622) (lf 131951865233436)) (node (lf 12483526802) (lf 15638012041) (lf 62129856716849) (lf 13826023502)) (node (lf 3288702989) (lf 7852466261) (lf 136905573990584) (lf 136355683172466)) (node (lf 12685058197) (lf 68725718605853) (lf 3326245) (lf 12685058197))) (node (node (lf 92919001325703) (lf 811075) (lf 16040960227) (lf 1876131)) (node (lf 53328528744465) (lf 1695823) (lf 4501537041969656250418) (lf 16644595832)) (node (lf 16040468655) (lf 4353854988144777773078) (lf 2056379) (lf 16040468655)) (node (lf 16711622837) (lf 6510338127) (lf 3187075) (lf 16711622837))) (node (node (lf 113261375783046) (lf 1876181) (lf 68727060930605) (lf 15369355310)) (node (lf 1482925) (lf 53331750412305) (lf 136905641320661) (lf 131955757547606)) (node (lf 106114751783057) (lf 123709622509781) (lf 1139544861982818492) (lf 106114751783057)) (node (lf 4501284810151336230954) (lf 15101296848) (lf 133050571571216) (lf 4501284810151336230954))) (node (node (lf 47830433718291) (lf 7896134315035445444742) (lf 7584210991) (lf 133053390143546)) (node (lf 12416524455) (lf 132505178546321) (lf 7986798679) (lf 136354475212896)) (node (lf 16308936883) (lf 9150593986187843240136) (lf 4722915986902753198142) (lf 16308936883)) (node (lf 139101174472891) (lf 4353927054535982596166) (lf 131951596797976) (lf 139101174472891)))) (node (node (node (lf 1335443) (lf 4722659250934311682080) (lf 132506789404873) (lf 11677319203)) (node (lf 12684861589) (lf 50033081278475) (lf 132507057856689) (lf 1597530)) (node (lf 15906218155) (lf 16443416787) (lf 2056315) (lf 15906218155)) (node (lf 12349489318) (lf 139103322218701) (lf 3293509) (lf 12349489318))) (node (node (lf 900812294652502150) (lf 1859779) (lf 16846266571) (lf 16241680498)) (node (lf 811043) (lf 495447641426616394) (lf 138005018468531) (lf 13825163342)) (node (lf 1450033) (lf 118761685926086) (lf 4722929499901061201980) (lf 1450033)) (node (lf 12416524441) (lf 1843297) (lf 95667175669776) (lf 12416524441))) (node (node (lf 114910844559497) (lf 56630151028807) (lf 16175177901) (lf 136351119769646)) (node (lf 1368103) (lf 123709085573325) (lf 139104933028053) (lf 15033172058)) (node (lf 132504104607917) (lf 136904298930391) (lf 1056863) (lf 132504104607917)) (node (lf 12685107379) (lf 13060808269526108487714) (lf 10939990040) (lf 12685107379))) (node (node (lf 48932092846089) (lf 1646665) (lf 1974511) (lf 13087801408)) (node (lf 11879653513) (lf 8855446076609772716176) (lf 66528440164409) (lf 16241279077)) (node (lf 16308920467) (lf 51133398278219) (lf 8658067569) (lf 16308920467)) (node (lf 106115557138589) (lf 128108608643271) (lf 10940022812) (lf 106115557138589)))) (node (node (node (lf 4764917767) (lf 106115490054320) (lf 128108608430249) (lf 548899)) (node (lf 990895282651824268) (lf 14027432139) (lf 1085498367919587504) (lf 1876163)) (node (lf 12684992653) (lf 14564368533) (lf 8255332443) (lf 12684992653)) (node (lf 1507494) (lf 139103053652125) (lf 3162467) (lf 1507494))) (node (node (lf 11745239175) (lf 1646787) (lf 1126030764565872842) (lf 105564793733166)) (node (lf 1859747) (lf 14027448523) (lf 1126034063570387122) (lf 131955220676686)) (node (lf 62126769446957) (lf 14430126278) (lf 139104664527069) (lf 62126769446957)) (node (lf 136902151184565) (lf 3579091739248066953248) (lf 13087408144) (lf 136902151184565))) (node (node (lf 1466515) (lf 118211393167559) (lf 139104396091597) (lf 13087752250)) (node (lf 15503532199) (lf 132506252353743) (lf 9150688575524852891828) (lf 16107044954)) (node (lf 132503030800529) (lf 136903762043033) (lf 1007711) (lf 132503030800529)) (node (lf 1548349) (lf 893029) (lf 10201096216) (lf 1548349))) (node (node (lf 118757524668552) (lf 14564270279) (lf 1958119) (lf 123158187999296)) (node (lf 15637749897) (lf 50033618214931) (lf 4722911483303528431672) (lf 16913309820)) (node (lf 7852236853) (lf 549490837760467018) (lf 8658034785) (lf 7852236853)) (node (lf 139101174472861) (lf 131407143526599) (lf 10469531676) (lf 139101174472861)))) (node (node (node (lf 1368199) (lf 1597507) (lf 136904835670185) (lf 14362632278)) (node (lf 35736342732817) (lf 15906513101) (lf 1990771) (lf 16107724912)) (node (lf 61026184060971) (lf 9003002018649834406036) (lf 2072827) (lf 61026184060971)) (node (lf 66524816023593) (lf 1135030266232406172) (lf 3277173) (lf 66524816023593))) (node (node (lf 13892968593) (lf 1745097) (lf 1126029664382959786) (lf 117659421818926)) (node (lf 1482915) (lf 1712209) (lf 68727597867093) (lf 14362034262)) (node (lf 97318524526737) (lf 66526426882073) (lf 1139548161054703836) (lf 97318524526737)) (node (lf 136902151184537) (lf 4722803382616941264928) (lf 123154966773776) (lf 136902151184537))) (node (node (lf 99516339658901) (lf 127008023109831) (lf 9298240007367613317292) (lf 123157785346106)) (node (lf 8486285992611741450374) (lf 123709085556881) (lf 8121147495) (lf 15369764960)) (node (lf 8855234388183685070992) (lf 136904298930377) (lf 974911) (lf 8855234388183685070992)) (node (lf 68723839311901) (lf 1941733) (lf 10201284632) (lf 68723839311901))) (node (node (lf 1286291) (lf 15638077641) (lf 16040911023) (lf 133053792796736)) (node (lf 12550774955) (lf 133605092909203) (lf 136905641107641) (lf 138553901154406)) (node (lf 16443154611) (lf 53332555817037) (lf 8657838145) (lf 16443154611)) (node (lf 9298023808194401697964) (lf 1071984270166999238) (lf 10469720092) (lf 9298023808194401697964))))) (node (node (node (node (lf 1204359) (lf 1581121) (lf 1908841) (lf 133051376877596)) (node (lf 1286173) (lf 8560262142083443769480) (lf 132507192107217) (lf 14362001475)) (node (lf 7315365933) (lf 5973385237) (lf 1121530463204868280) (lf 138554706460786)) (node (lf 16443220149) (lf 68725987057693) (lf 3178821) (lf 16443220149))) (node (node (lf 92919001391241) (lf 1630403) (lf 16040960171) (lf 15436374118)) (node (lf 53330676293657) (lf 44535523139655) (lf 134706483716307) (lf 16912449603)) (node (lf 11745452199) (lf 4353854988144777674774) (lf 2072701) (lf 11745452199)) (node (lf 12953526441) (lf 6376087639) (lf 83572547584016) (lf 12953526441))) (node (node (lf 360314360616329224) (lf 1026937276964864194) (lf 13429734148748914294828) (lf 126455514972206)) (node (lf 1876141) (lf 62127843434513) (lf 136905641320629) (lf 133055269191766)) (node (lf 132504104607919) (lf 136903762043093) (lf 1056891) (lf 132504104607919)) (node (lf 549473243426676786) (lf 15101264080) (lf 136349106503696) (lf 549473243426676786))) (node (node (lf 31338296188951) (lf 8486430125394151096454) (lf 7449927759) (lf 136351925076026)) (node (lf 11342766217) (lf 132506252353681) (lf 2039929) (lf 138553498501216)) (node (lf 133603213615283) (lf 8265118743802991411352) (lf 2056431) (lf 133603213615283)) (node (lf 139100906021045) (lf 4353927054535982596134) (lf 133051108442136) (lf 139100906021045)))) (node (node (node (lf 1597587) (lf 4722659250934043246624) (lf 132506789404841) (lf 11678277678)) (node (lf 14832345237) (lf 13893214411) (lf 132507057660081) (lf 15033172035)) (node (lf 12685025453) (lf 14295916693) (lf 8389615731) (lf 12685025453)) (node (lf 12349489318) (lf 123709890863261) (lf 3342661) (lf 12349489318))) (node (node (lf 112711552868493) (lf 598083) (lf 16846266539) (lf 16644333688)) (node (lf 1368227) (lf 495447641426616390) (lf 133605898215603) (lf 123159127523406)) (node (lf 35737416622097) (lf 118761685926086) (lf 4722929499900524331068) (lf 35737416622097)) (node (lf 16711622825) (lf 53332555800657) (lf 102264245534736) (lf 16711622825))) (node (node (lf 936845489248239752) (lf 56630687948871) (lf 16980484301) (lf 138550143057966)) (node (lf 11745435815) (lf 132505178595533) (lf 139104933028021) (lf 827482)) (node (lf 132503030833297) (lf 123709622509721) (lf 1056831) (lf 132503030833297)) (node (lf 138001394393259) (lf 16309346531) (lf 95667712540696) (lf 138001394393259))) (node (node (lf 119309428007061) (lf 5436416071) (lf 16175194343) (lf 113262583201856)) (node (lf 15637815465) (lf 1728595) (lf 66528305946681) (lf 16242221170)) (node (lf 8929061900174174208146) (lf 67626206978131) (lf 8658067553) (lf 8929061900174174208146)) (node (lf 139101174472885) (lf 128108608643239) (lf 95667980976156) (lf 139101174472885)))) (node (node (node (lf 1122439) (lf 12953551032) (lf 136905372803273) (lf 1335363)) (node (lf 18143888220177) (lf 14832738507) (lf 1085498367919390896) (lf 15435874371)) (node (lf 15906349229) (lf 16443482325) (lf 8255332411) (lf 15906349229)) (node (lf 1458342) (lf 1135030266232471756) (lf 3309923) (lf 1458342))) (node (node (lf 13892722823) (lf 1679555) (lf 1126030764565872810) (lf 11677491246)) (node (lf 10773348927599370633250) (lf 14027448519) (lf 1126033512673722546) (lf 133054732320846)) (node (lf 62126769446953) (lf 1777753) (lf 139104664527037) (lf 62126769446953)) (node (lf 136901614280857) (lf 4722803383716721393696) (lf 113259361976336) (lf 136901614280857))) (node (node (lf 1728659) (lf 127007486189767) (lf 139104396091565) (lf 113262180548666)) (node (lf 11745419399) (lf 123709085573265) (lf 9298262528114529304756) (lf 16241279066)) (node (lf 132504104607889) (lf 136904298930389) (lf 1007679) (lf 132504104607889)) (node (lf 35738222026781) (lf 958565) (lf 13087473688) (lf 35738222026781))) (node (node (lf 118759605084308) (lf 15638012103) (lf 1958095) (lf 15369502784)) (node (lf 1400875) (lf 133605092925651) (lf 4722911483302723125304) (lf 131956831289446)) (node (lf 12416622771) (lf 549490837693284426) (lf 8658034753) (lf 12416622771)) (node (lf 139100905971869) (lf 131407143526567) (lf 13087506460) (lf 139100905971869)))) (node (node (node (lf 1630343) (lf 581699) (lf 8855486620552901755048) (lf 737315)) (node (lf 53328528777233) (lf 14027432077) (lf 65428794531891) (lf 16241279043)) (node (lf 495430047092826154) (lf 1761367) (lf 16980598971) (lf 495430047092826154)) (node (lf 66524816023577) (lf 1135028616360984732) (lf 3309941) (lf 66524816023577))) (node (node (lf 1433735) (lf 1876169) (lf 1126030763894587562) (lf 11677679662)) (node (lf 1417385) (lf 53331750412365) (lf 68727597867061) (lf 123159664394326)) (node (lf 132503030849709) (lf 66526963769429) (lf 1139548161054703804) (lf 132503030849709)) (node (lf 136901614182553) (lf 123709890961617) (lf 15369109520) (lf 136901614182553))) (node (node (lf 117108525703317) (lf 118211393151111) (lf 1957999) (lf 15369453626)) (node (lf 1384489) (lf 132505178579089) (lf 8121147479) (lf 126458870415456)) (node (lf 1466419) (lf 123709622395033) (lf 909407) (lf 1466419)) (node (lf 106115557187765) (lf 2007269) (lf 123155503644696) (lf 106115557187765))) (node (node (lf 1532061) (lf 14027399305) (lf 16040714415) (lf 136352327729216)) (node (lf 12550791339) (lf 963886882651390098) (lf 136904835801273) (lf 133057014022256)) (node (lf 12685090997) (lf 68725987057755) (lf 3162371) (lf 12685090997)) (node (lf 9298010295745849426076) (lf 1071984270166999206) (lf 123155772080156) (lf 9298010295745849426076))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c2e09981390c69 0x1c2c2d681310b61 0x1c3623182aa8e17 0xb0c23183a50555) (w 0x118423186b28e1f 0x64425583308e23 0x2ac05683e68e27 0xf9e13d82468157)) (q (w 0x191a38ac4dd07c9 0x192238bc6f708ca 0x1c5e38b846108d2 0x1b9238cc12f041d) (w 0x178a38dc6df0812 0xd0c2f2471d8686 0x1b7a38fc7010dc2 0x83a38ec6fb0e3a))) (q (q (w 0xf3c1fe47218272 0xd4e1a982468e47 0x1c9620484dd09e1 0x1592393c0e50321) (w 0x1cae26e872988c2 0x1cb6114822d0869 0xf9a397c0e90845 0x4c41074731852a)) (q (w 0x1b541c086048e67 0x1cde0eb86048e6b 0x13c239cc0cd032d 0x2941dd473b880e) (w 0x81431a473d8596 0x137426f86c28e7f 0xe841d186bc8e83 0x1bec27286c88e87)))) (q (q (q (w 0xe9c36647418e82 0x18f23a1c7430d7e 0x18ca3a2c64d09be 0x10823a3c2030402) (w 0x8223a4c27707e6 0x60c26c474b83b2 0x9cc13d83328e9b 0x1d4620483e88e9f)) (q (w 0x15ac3a9c40909ed 0x43429f475589ba 0x76410547578216 0x1d6e22484928eb3) (w 0xf1a3aec0d907fd 0xb541e3475f86be 0x1a2430e80108ec3 0x1d96100820c8ec7))) (q (q (w 0x1bc40de83610a15 0x86a3b3c3db07be 0xb841e3476982a6 0xe440fa80948ed7) (w 0x196c28886688edb 0x1dc62b886e68edf 0x1dce366857d0ce5 0x188634686210021)) (q (w 0x1dd631886a90021 0x184e33686130021 0x188e31186910021 0x184632a86110021) (w 0x86c3bbc10f03fd 0x16042c74779842e 0x91a3bdc5850466 0xf1c1c6838905a2))))) (q (q (q (q (w 0x97415d477d8786 0x1e0616683c48eff 0xd7c1ac8247071a 0xe2412347838efa) (w 0x44c10c4785871a 0x1e260f985430f0f 0x4aa1a9c34906a5 0x10c356478b81b2)) (q (w 0xeac35e478d8c7e 0x7ec29f478f8752 0x31c06483dd07be 0x1abc02186408f23) (w 0x1e5616682468f27 0x1e5e36083a70da1 0x91c312c6250021 0x1e6e0af81c68f33))) (q (q (w 0x1e761ee83df0a79 0x8623cfc1a900e5 0x1e8e0f987a18276 0x4823d2c0d9032d) (w 0xd5428247a788ca 0x1eae0d881908f53 0x193c3d6c13b0195 0x14b23d7c6f50c62)) (q (w 0x50432747b18a1e 0x187406547af8f5e 0x161c119461d8d82 0xf741ef853e8f67) (w 0x1bd431880ca8f6b 0x1ebc23287028c63 0x1ee60f982188f6f 0x160605b85810b09)))) (q (q (q (w 0x5c611981710b1e 0x14122c2c0550021 0x20c309458f8986 0x15a23dec6510f77) (w 0x5043d647bf8a3e 0xf641ef84b28f5b 0x2bc05981968f83 0x1f1604186208f87)) (q (w 0xcd23e3c0ff0255 0x10ea3e4c2270456 0x19f23e5c52501fe 0x19f23e6c67f09b6) (w 0x6423e7c67109c6 0x130c25945858b0a 0x1f4e1e784368fa3 0x1f562b8856b0cfd))) (q (q (w 0x1c0a3ebc2f306e5 0x1c0a3ecc6bb05aa 0x14023edc64f028e 0x15ec33f47dd8986) (w 0xb6c1e247df8ae6 0x1a0433d82470f0a 0x1b0a3f0c66d0cee 0x1b923f1c6c50816)) (q (w 0x1b923f2c56f0ad6 0x19fa3f3c5730af2 0x1b923f4c6750aea 0x1fa63f4857d0aee) (w 0x346068840f0805 0x1fae323840b0c91 0x14240c380ef0195 0x8623f6c10f0a0a)))))) (q (q (q (q (q (w 0x1fc60f987ef829a 0x1fce05780b3031d 0x139c1b087670fda 0x1d9e0d482170436) (w 0xaec1148297048d 0x5e40c747ed878a 0x1a64230869c8feb 0x1fe616687ec8fef)) (q (w 0x1fcc06c87f50f59 0x14404680628f5b 0x1e418a81850fe7 0x1fd60d482170f3e) (w 0x1fee06c847d0805 0x1ff60ec81d70c15 0x19923ffc50f0ac9 0x19f2400c60703ae))) (q (q (w 0x193a401c67305e6 0x19ba402c5ef03ba 0x1484401480788d6 0x183c31c80109007) (w 0x19c41d386729013 0x20363e180109017 0x23c031480f8f92 0x1b0a408c0510632)) (q (w 0x42409c6ab08ce 0x12c230dc6850c36 0x10e240ac3d907be 0x11fc14780fb08a6) (w 0x205e17c833088a7 0x2bc06e43498692 0x125413e842081bb 0x13843634819892e)))) (q (q (q (w 0x15d4380481b89ca 0x74a3f3c7e70dc2 0x140a40ec1df02c2 0x64240fc3db07be) (w 0xa0424c482182d2 0xce4326482384f6 0xe1436648258c7a 0x10ea413c5ff0dce)) (q (w 0x1172414c10b022e 0x13d2415c3dd053a 0x774105482d8976 0x20c619e84f4905f) (w 0x562419c0070109 0x8ac197483581d6 0xe84310432f844e 0x20e60bf81fe906f))) (q (q (w 0x1b3241dc54d0ea5 0x15fa41ec6af0752 0xc54031457f8b4a 0x2106141802a907f) (w 0x832421c1db0f61 0x4b41074845825a 0x54c0ff8214908f 0x1ab2424c0bf0182)) (q (w 0x20f641e83a1074a 0xf42425c2d3048d 0x10da1e8c0b507b2 0x75c105484d8892) (w 0x2146224853c909f 0x1352429c31309a9 0x21562a1853d030e 0x8321dec2cb0779))))) (q (q (q (q (w 0x20dc311485783aa 0x124a41bc83d0082 0xc5c2a148598882 0x217625d86ba90b7) (w 0x202242fc2d50781 0x13a430c0410086 0x7942a048638506 0x192409785c290cb)) (q (w 0x21a619e84f690cf 0x21ae08d813110cd 0x20ea433c70b10cd 0x12e4279483b8ab6) (w 0x21be249867a90db 0xd141a5828f048d 0x21ce15a83c110e3 0xcc412a8345048d))) (q (q (w 0x19b44394875866a 0x19ca439c80b0cee 0x21e633788778752 0xe84339487390e6) (w 0x21f612a833290f7 0xacc199487f8696 0x91c184830b0782 0x21ca43fc87f10ea)) (q (w 0x19dc336887f052e 0x202c43d867510f2 0x21e643d867490e7 0x154393c72701b9) (w 0x97433786130086 0x21dc337801d066a 0x15c309480b9016 0x1dfa405c01d1016)))) (q (q (q (w 0x76c2f9477f88f6 0x21fe20484f290f7 0xcd2440c3450785 0xc4412348838042) (w 0x19bc0208612910b 0x20ec203886e910f 0x3bc210483b89ee 0x91a437c493092e)) (q (w 0xcd433848898626 0xd141a582469117 0x223e0cc8194911b 0x91a448c25f0669) (w 0x12ec250489386ba 0x225e05f81c0912b 0xcca44cc4410a51 0x1640cb489b911a))) (q (q (w 0x19cc1d488871016 0x19cc1d38671066a 0x227e1858246913b 0x1404284818309ad) (w 0x228e25d84f29143 0x223c2ad854d1075 0x22341a682a10cfe 0x19dc33683c7066e)) (q (w 0x21cc3bf86791016 0xea444e866f0572 0x19cc1d38671078a 0x153602a81968573) (w 0x19bc15c82b71139 0x107a15bc87910ee 0xae6280850501e6 0x1e522adc0ef0a11))))))) (q (q (q (q (q (q (w 0x45c3c3479585a2 0xb5415d47879056 0x149421a480b88e2 0x18841d387629077) (w 0x21de07280dc90e7 0x15443cc727032d 0x175c2e68010913b 0x1ac41d486d08b9b)) (q (w 0x229e25c84f4914b 0x22a610d817f0431 0x22ae06080c502ba 0x8cc002857f0b0d) (w 0x14e40c384d8800b 0x7940f1839e8aff 0x22be18583c2915b 0x2e400848b18662))) (q (q (w 0x18841d4861a8173 0xfec09480dc9167 0x1540d38335032e 0x203c3e1858500ae) (w 0xb8412345858f92 0x14041ef88a08f87 0x2140f88094916b 0x65c0d3816b0196)) (q (w 0xea42ee48b7832a 0x18445b48b98bb2 0xf1414f82db1156 0x229444683090602) (w 0xfc00e8033066a 0xd3c00380090016 0x1614020801f0666 0x22ee0b58196916f)))) (q (q (q (w 0x223445b838f010a 0xccc18488a50602 0x10400e801f066a 0x16162c280070016) (w 0x22de1e3829b0785 0x22f611d824106d2 0x1e3c35683a70d55 0x16162c28477117f)) (q (w 0xf0a460c1330241 0x85a398c3c50e62 0x230e06581ff034e 0x85a3bdc77b016d) (w 0x231e10d88c5821e 0xf0a464c4b90a59 0x14f2465c3c504f6 0x121c12388cd8626))) (q (q (w 0x572243c56705b6 0x140c467c8c701de 0xeac31e48d18436 0xe9c31f48d38c76) (w 0xe9c36a48d58c7a 0xe9432048d78d8a 0x15f434048d98c76 0x9d413248db8ade)) (q (w 0xe6c120839c91bb 0xe7616583ba8737 0x12c246fc3530665 0x75c3b248e1862e) (w 0x155c2a3820a91c7 0x151c19d83b691cb 0xd4428045558aaa 0x3cc28248e7883a))))) (q (q (q (q (w 0x146436a48e98a02 0x1f4e23a87d291d7 0x23b6291816b096d 0x6421fcc3f907a1) (w 0xb741e248ef82c6 0x23ce26d856491e3 0x23d61d0856f0ac9 0x1247bc5190fad)) (q (w 0x100a146c28b051a 0xcc247cc27d04e6 0x15c441748fb869a 0x5f425584d4905f) (w 0x23fe2bb820a91fb 0x13c2480c57b0ac9 0x54c24a49038972 0x6c13c802c920b))) (q (q (w 0x102c24c401b81e2 0x21562b3885484f3 0x1617a82f10009 0x241e1af8359048d) (w 0x1f0a449c3571125 0x148418047c385b6 0x5f40c381d29213 0x10241a184f69217)) (q (w 0x243e2918568921b 0xb2488c51b0a79 0xcd2016c04f002e 0x11ac2b2491384ba) (w 0x245e078802a922b 0x159248cc19f09ed 0x2476323891b89ba 0x18fa48fc16b0965)))) (q (q (q (w 0x57c25a49218a22 0x112432749238972 0x249e22680ca924b 0x141447482b902ee) (w 0x15ac49286489253 0xe041db492b8ae6 0x24be31f85ef125b 0xffa498c5110c9d)) (q (w 0xeda499c0d5081e 0x38c06e493586fe 0x24e60fa8216926f 0xeda49dc37f0a51) (w 0x119c2b2493d870e 0x17ba4a0c647127f 0xdfc1c0864f03d6 0x132449d864e9287))) (q (q (w 0x6b40ca493b8972 0x24ea4a3c0d3128b 0x85a498c4c91262 0x1dc2e7493b83c6) (w 0x1592033c0671293 0x1c94324494b8a26 0x253e2908568929b 0x11dc2b4495188ee)) (q (w 0x2556204871492a7 0xae24abc6490e2e 0x191a493c8e9124e 0xaf41dc495792ae) (w 0x256e245850092b3 0x193c4aec37f0765 0x2586212856892bf 0x14442b249638962)))))) (q (q (q (q (q (w 0x19041ab892892cb 0x119c20483e49253 0x24c4290896292cf 0xc5c1e149318882) (w 0x14844b1831312d3 0x24c631f89310c82 0x191a4b1c4e50ac9 0x76c0e3494d929a)) (q (w 0x25b605383b692d7 0x25be4ab824f0c75 0xeca4b8c01f0575 0x6c42824973857a) (w 0x25de0cc84f292eb 0x16b24bcc6450571 0x86a01bc2cb006e 0x3cc10d497b8332))) (q (q (w 0x25fe19b83c292fb 0xae42bc88930c81 0x260631c86450c92 0x1124327856f1251) (w 0x12c425a83cf1302 0x24c4495864d098a 0x1484322860f0482 0x24ae25c85289253)) (q (w 0x193c2b685210962 0x260e01d85ac9263 0x9a615d897104d1 0x24c24c2c3370765) (w 0x1924220852112c2 0x193c1bf85110896 0x18e44948247089e 0x261415c49318c8a)))) (q (q (q (w 0xd3415c49878c8a 0x262e1a683c09313 0xa7449883c50c81 0x191431c82470542) (w 0xeca494c63f1252 0x12ac4c349318586 0x24aa4c3c6490af2 0x261c259492b8af2)) (q (w 0xb0c4958569084a 0x110429089510c76 0x712212c6491252 0xdfc21241c583b2) (w 0xe84227864f0a22 0xc2418682b8884b 0x18e43228425048e 0xe841b944259252))) (q (q (w 0x193c1bf85111257 0x190449482ef089e 0x26361278322930f 0xc941dd819900cd) (w 0x9a415e806789ee 0x20944c6863b08ee 0xbdc18783090c7a 0x13742048987048e)) (q (w 0x19242bc84250c9a 0x24a417786390c8a 0x109632083a10c8e 0x183c28281a5124d) (w 0xe844b949278c8a 0x18ea4c3c37f0ade 0x20944c38269131a 0xc3431e84e5124e))))) (q (q (q (q (w 0x193c12382f70612 0x109423684490896 0x24a417786390c8a 0x109632083a10c8e) (w 0x24a4186830912f1 0x25e61d08370924f 0x4403380370c91 0x2094204898d0c76)) (q (w 0x19242bc89270c9a 0xbec1d082ef0c1e 0x18f42728309061e 0x18e414c824705ee) (w 0xde32389290c8a 0x193c288837f06e1 0x109414480370892 0x190449482ef0742))) (q (q (w 0x19e23b8268806f 0xf1201bc0370c7d 0x161a187c29d0542 0x109611985950b4a) (w 0xdc2187c30f006d 0xc2445745878512 0x191418782470b2b 0xde01b89290c72)) (q (w 0x18ea187c46d0ad1 0x253a457c37f1262 0xde01b892788ea 0x8ca494c0d507fd) (w 0x8413245898b12 0x10124c3c3fd07fe 0x1cbc202426184c2 0x102c280472f87fa)))) (q (q (q (w 0x25e61bf8978931f 0x25724c8c2c31309 0xde41d949938742 0x193c2618911132b) (w 0xcdc1d080371326 0x192431d82c30662 0x130c488499788ee 0xeda4afc95f1333)) (q (w 0xde41ca85ef0136 0x265c4a7499b9332 0x23ec32049978c7e 0x13f40c84997932e) (w 0x19043c2899889fb 0x19142b685790c9e 0x2a42d6499d8c72 0xb0c1d183b2933f))) (q (q (w 0x1e5414782688747 0x15924d0c24708ee 0x3a420f49a38e2e 0x6544d3c509134b) (w 0xcdc19d85cf0362 0x19144a8863b0746 0x18f401b8649133a 0x26744cb863f06fe)) (q (w 0x268a4d4c0370c92 0x139401b8649133a 0x12d24d5c5110c8e 0x13f6290816b09fa) (w 0x26b626381650969 0x18d40d588c71185 0x183c1e384fd0e8e 0xa6c29089ad0c8a)))))))) (q (q (q (q (q (q (q (w 0x2322461c527071e 0x6ac10b88d103aa 0x13f416e87470c6a 0x267446183c3078a) (w 0x652461c0370c92 0x23460ae88c981c6 0x6ac4d6c21b118e 0xb743a38635135f)) (q (w 0xde41e183c509fa 0x234c12389ab1186 0x18e44d486411342 0x26744cb863d0c8a) (w 0x18fc28880370c92 0x19041d1863a89fb 0xa6c1c6833700ce 0x266415c8379052e))) (q (q (w 0x91c27e864f0986 0x265c31e86450c72 0xe8e01b8649133a 0x8ca27ec9a50329) (w 0x15cc1d9458d8b1a 0xdfc31f48c38586 0x13624d4c8c3132f 0x26ae25884b702fa)) (q (w 0x26ac1e589570c99 0x26c632285210a4e 0x26c44d9c2490669 0x25cc03349b18746) (w 0xdfc461863b051e 0x19342b98639104a 0x1c52461c63d074e 0x268431d8715849e)))) (q (q (q (w 0x18e412388c30c82 0x192432684090e2e 0x149c4d583cb0c8e 0x18f432285210746) (w 0x12c2461c63f1362 0x15cc29083cb1206 0x1924323840909ba 0x240c4d989569207)) (q (w 0xe8c3268331066e 0x93c48189569363 0x191c41289530c76 0x240e290863d0c9a) (w 0x102426e857309e1 0x12e44bf864d1367 0x240c32087851222 0xdc461864f1362))) (q (q (w 0xe8c32286390c8e 0x26542a143a38c92 0x230c4a183b29187 0x240e4b1863c9187) (w 0xe8c4b1c46d129d 0x26c605489828747 0x16b403e80330021 0x183c05080a90bde)) (q (w 0x15d41d949b58c72 0x26e619b83b6936f 0x257a4ddc3470661 0xae416183370622) (w 0x11b431d86491302 0x90401b864508ee 0x190446a894f098a 0x224c18782b892bf))))) (q (q (q (q (w 0x18e432289bb12be 0x14841d184c50482 0x11b4437495f8c7e 0x1c9415e86491303) (w 0xdfc1988825136e 0x193432380370c8a 0x193c18984b912be 0x26ee31f83a30992)) (q (w 0xc4c4dd83c30c81 0x23524ddc3a3062e 0xe8c18989bb0662 0x11b44d486489377) (w 0x19044a9863b0ad2 0xcdc4af864d068a 0xe8c188853d0c9e 0x26a601b89bb0a42))) (q (q (w 0x25ba4dec24f12ad 0xf2c323847708da 0x18f42b485210962 0x26ec4af864d1352) (w 0x13744b3496f8a42 0x18f4204871492cf 0x11b431d83310c92 0x1934323845f08ee)) (q (w 0x26ec25883cb12be 0xc7238ac96f0a42 0x1c542b4405f80be 0xd14198431d8a42) (w 0x236646c88d30e2b 0xe8c290831d12a6 0x25be0b58746863b 0x10d2176c03b05d9)))) (q (q (q (w 0xe2448849a98522 0x15d432786410992 0x14f432749bb8ad6 0x26dc4dfc37906fe) (w 0x19344dd831c9383 0xc7601b83a312be 0xf141d1c311078d 0x21bc15e89c092bf)) (q (w 0x27063c289109377 0x72e0e5810b0201 0x1d144c388250e75 0xcb24e1c64d0c72) (w 0x11d42b449c584ba 0xc76290831d138f 0x18f24e4c40b0925 0x18ec2368647137a))) (q (q (w 0x740cb49bd88ee 0x183c31c80111397 0x26f418e82fd095e 0x13944c649bd8796) (w 0x262419b863d11a6 0x129c4de864d0572 0x191c18e82ef0c8a 0x234e23684770c76)) (q (w 0xf1a2cac5950639 0x15c17f49bd8536 0x165618e86390b2a 0x148421e82970e61) (w 0xbdc12388d3006e 0x191431c831d0b2a 0x7460e88084939b 0xbdc123838f05fa)))))) (q (q (q (q (q (w 0x91a4e7c6450c72 0xc742ca82f7137a 0x19324dec6450c72 0x274619b834d129a) (w 0x273c25984b9137a 0x1654469846d0a42 0x2524dec9cd063a 0x744030829f0396)) (q (w 0x18d447888ab078a 0xd3c2b2860f12de 0x193428884dd116e 0x12ac4e089890c9e) (w 0x18fc1d4845f0c8e 0x18e417b824705fa 0x117c2b241cb8c8a 0x12e44e883c283a3))) (q (q (w 0x27344de81cb0966 0xc7401b85210b2a 0x234c23b863b08da 0x26742b9864c8397) (w 0xdc23686490396 0x16560d585048397 0xf420e5c1cb129d 0x89c1fc43d1845a)) (q (w 0x5be059816e87f3 0x135217fc22b05fd 0xf7c26b44d587be 0x9ae113826a89af) (w 0xc02132c22704c9 0x2c408043018456 0xa4611482908203 0x99a307c3db0e91)))) (q (q (q (w 0xf7c2694267844e 0x1d261ef874c89a7 0x107a26cc3df09b1 0xf6c211441f87b6) (w 0x11761ee845c8847 0x219a210c3db0841 0xf7c429474d840e 0x219e11388dc90a7)) (q (w 0x1f4a455c3df11f9 0xc5c2bf47d38a42 0x234e11589088aff 0x111a1ebc3d70981) (w 0x87c12943d587aa 0x2b605683cc84a7 0x1d2a1e6c5790e79 0x15e41ce44478402))) (q (q (w 0x1cc611487308983 0x1eb2392c5770e49 0x144447a473d8422 0x1eb63e488748e97) (w 0x121a146c2210519 0x14441b84487877e 0x23762be83b690eb 0x24d247ac3a50775)) (q (w 0x88c00248fd8742 0x1fe611d87f8800b 0x26da484c5751219 0x15e41de490d8672) (w 0x2de2c180b6877b 0x1642119c58b0465 0x168c2c445838b4a 0x8ce2cd82328b13))))) (q (q (q (q (w 0x422c5c5930b19 0x2f400840af815e 0x2d605a8010817b 0x42058c0b10021) (w 0x2ec00840b38166 0x163630b80108177 0x422c8c6270021 0x18a400845938c5a)) (q (w 0x168e2f680108b37 0x422d2c62f0021 0x2406540118b56 0x3600680ca8013) (w 0x2b2065c6190195 0x1892056c3d3044a 0x3a430745ab8d2a 0x17b618688aa81d3))) (q (q (w 0x2d22bfc3df0afd 0x8742c640b5845a 0x32e34a80ca8b1b 0x164a2c8c6990b21) (w 0x1a742cd45938d42 0x168e2fb85a28b37 0x422d2c6a50b49 0x15c422340118b6a)) (q (w 0x121e1708486888f 0x1fe22dac56f11f9 0xe9c47b460f8486 0x186626e89088c2f) (w 0xaea312c3ab1219 0x98c17f46278492 0x72a314c0590166 0x6ac31a41cb924e)))) (q (q (q (w 0x18be28d85688c5b 0x2ca3fcc01f04cd 0xde41b948ab8012 0x243615084969213) (w 0x21e249ac877032d 0x7643b2499d800e 0x26f622a886e936f 0x12da470c30b11c1)) (q (w 0x15a24e6c4b3061a 0x11ec2b449cf88de 0x27164e2863a93a3 0x263a4e9c19f0415) (w 0x7c410c49d5898a 0xf124ecc00913af 0xf2c39749db85aa 0x16417f49dd8492))) (q (q (w 0x27861c788f093bf 0x2022423c847092d 0x5344f1c00d0012 0x85c10c81b90366) (w 0xbbc25a49e58c8a 0xf124f4c15f13cf 0xb1c15649eb853a 0x27be0b6819093db)) (q (w 0x211620588450931 0x20224f8c1e50a85 0x98c19a49f384c6 0x27561ab89d493eb) (w 0x25dc10d804d00f5 0xbac4d9833d0b9e 0x11dc324840909b6 0x13625d85690c8e))))))) (q (q (q (q (q (q (w 0xc4402683310c79 0xe24327830b0632 0x192c31c8645048e 0x2014296404d8396) (w 0xe2c1bc804d0c6a 0x192c25d863f0a2a 0x91c1c4864f0396 0x193418786390c8a)) (q (w 0x1ee1d18246809b 0x21ba1d1c6390c8a 0x11c42b448999132 0x13602683a292ef) (w 0x1321d1c3cb0941 0xea44e2404d938e 0xae24e2c63f11aa 0x191412383170622))) (q (q (w 0x27de4e3804d0c72 0xb544ad84891351 0x14040e5898f07a2 0x19141238311062e) (w 0xc444fb83c70c72 0x13431c8645048e 0x6d40dd89e2809b 0x110424b495b8c8a)) (q (w 0x149431949f78a5e 0xde429681db13f3 0x18fc28a838b0bde 0x192c32684bb009a) (w 0x91c1c4864f0396 0x18b2026c6390c8a 0x14541b9462d8e8e 0x18f41bc89fb85e6)))) (q (q (q (w 0x27f60e5864b0c7e 0x125a4ffc5150ac9 0xcc44fe4a01889a 0x191412383110616) (w 0x1d8415c49fd8c72 0x1344fe89c511b2 0x91c188830b062e 0xf0c026c6390c8a)) (q (w 0xe140ee852c91b3 0x27f625d89c58a2a 0x193425d89c50c69 0x18d403f8746938b) (w 0x6640cf89489407 0x118c2b249498c6a 0x281e26d898c940b 0x18ec50384750c8d))) (q (q (w 0x2532503c2f3066e 0x11dc5034a098976 0x18f40e5864b0ad2 0x18e43228247068a) (w 0x282e00e80ae940f 0x74626d81d10ad1 0x20b2506c0a3041d 0x14544794a0f89b6)) (q (w 0x74628a81d09423 0x281e46c8a070c99 0x191c509c19f0ea5 0xf2c25c84a0942b) (w 0x28664c68646942f 0x263250dc4491351 0x12ec4d9498d85e6 0x287e28788f2943b))))) (q (q (q (q (w 0x2812510c199041d 0x28963268a2389b6 0x145c2b24a278c92 0x281e503863e9453) (w 0x2352515c0ef12f9 0x281c516c3c3068a 0x13431c8645048e 0x210e1c28842940f)) (q (w 0x92c032828d06ed 0x196191832504a2 0x143426d860d0c86 0xc0c31d863d05e6) (w 0xd642e783370c9a 0x91c46c8345140e 0x72c32586390c8a 0x1114221877a84a3))) (q (q (w 0x1040d380dc8607 0x57c3978191032e 0x128425182490796 0x193426d84bb0646) (w 0xbcc19b85670a1a 0x91c46c83450c7a 0x72c32586390c8a 0x281c1e2825105aa)) (q (w 0x43c0ae4443809a 0x193a222c21b042e 0x110e50384430a3a 0x17bc28f89c50c9d) (w 0x110c31a8a030e8e 0x110e50381cb0c96 0x192c3bdc8f30c99 0x277425049c58a1a)))) (q (q (q (w 0x147432784bb0646 0x136c32289c50e2e 0x159c286864b0c9a 0xbcc12882d50886) (w 0x18f419b81cb0c96 0x191412388d9068a 0x13450383c50c72 0x28b412342518c7e)) (q (w 0x94402686390c8a 0x5340f08218809b 0x110e502864884a3 0x91c026835711b1) (w 0x83246cc6390c8a 0xd5c1e149c583ae 0x280e0d3815c93bb 0x2672503c8b711b1))) (q (q (w 0x28b6180899d80b2 0x1352517c1870a85 0x26cc3234a31830e 0x15a432484bb08ea) (w 0x28ce19b864b0c9a 0x28ca51ac51506e1 0x85a519c56908da 0x1440304a378352)) (q (w 0x72c5194a39812a 0xa7442a4a33940e 0x193c1c68569078a 0x9040e586451466) (w 0x210c4fc485591b2 0x17bc4fcc64b0976 0x215431f88d9071e 0x1932519c64d0396)))))) (q (q (q (q (q (w 0x3b40ae49f993f2 0x6a410b821b021e 0x1d1c31a8a3b8fea 0xcd251fc07f147b) (w 0xc044048a41803e 0x17bc51f88bd00fa 0xf1416e82db13f2 0x236412081cb1466)) (q (w 0xcd24fcc8550c7e 0x114003801f0602 0xb7416d8a3d117a 0x193c1c6851f078a) (w 0x9040e5885513f2 0x1cec249485591b2 0x117c23186490e77 0x136c150829b1422))) (q (q (w 0x19224fcc4bb066e 0x14541e282db1446 0x192c46c863b13f2 0x112c39d49f98396) (w 0x193239dc4bb09b6 0x28c42a149f993f2 0xe344f54a118a7a 0x147450849eb91b2)) (q (w 0x72c12089eb1447 0x27e432788d9071a 0x2156503863f10aa 0x91c2648037137d) (w 0xecc4f5c6390c8a 0x27e632482c30c96 0x192c1e784751385 0x27ce4f9872e9387)))) (q (q (q (w 0xc741e7847505fa 0x1934322894d1386 0xa5c21a49c38c96 0xf3c23a853d1463) (w 0x110c26e8647006e 0x19344fc89c30972 0x270e325863f0c76 0x4b416f899f0ec9)) (q (w 0x10da4cfc4950926 0x250c0fc89f98202 0x26fc2a185ef094e 0x26ea519c3790702) (w 0x193432283cf094e 0x26ee236831d006e 0x26ec21a8a330b0d 0xdc18e846d05de))) (q (q (w 0x26ee327864b0c7e 0x66422a8713137d 0x278e32289e28e27 0x18d44f1840f133d) (w 0x250c0fa81f90c66 0x26fc2a184cb03aa 0x17bc1bc846f08aa 0x28446e499f8702)) (q (w 0x28fe08789e2947b 0x129c437829b10a1 0x10d2521c46d079e 0x26ec4e14a458b0e) (w 0x250c2a149bb8c9e 0x11d44f9494386f2 0xc7417e8645079e 0x27ce49886489387))))) (q (q (q (q (w 0x214420784cb13c5 0xa5c07e886f0926 0x26a421a8437052a 0x11b401b86450c72) (w 0x290c44f8850948f 0x250c4f98a47094e 0x14643198037063a 0x18ec32286391376)) (q (w 0x26ee325864f0c7e 0xc8c1b882a70765 0x28141878648854f 0x18ec32684db0a2a) (w 0x292e17982a69493 0x18fc3208a491375 0x292622486489377 0x29361c98395048d))) (q (q (w 0xbbc1b94a4f8a86 0x14fa529c33114a3 0x83c0ea89490312 0x53c4f18635041a) (w 0x16b4096815502ae 0xee415e82c5092e 0x19340e8863e8313 0x11d41778a4483a3)) (q (w 0x18fa4a4c31d079e 0x1fe41994a4594a6 0x291a52ac9c30ff3 0xbdc1238a551486) (w 0x14643198037063a 0x18fc3228639148a 0x193c0e8864b104a 0x125c0878542948b)))) (q (q (q (w 0x10d414a82970202 0xdc4d48a47086e 0x118c3238649079e 0x18ec31c845f08ce) (w 0x255c124833294ab 0xc740568a3308ea 0x165c32580370c96 0x18dc321837d0b16)) (q (w 0x17a4abc341067e 0x82a02fc4c905ee 0x7d431a81d50e26 0x17bc1bc84550a86) (w 0x255c02f82470702 0xde41d883810bde 0x173c0e8864b148a 0x18e44dd88250686))) (q (q (w 0x18fc32686410c8a 0x2644324405f8c9e 0x289c31d41d18c82 0xdc32547138a2a) (w 0x278c06a894492af 0x12e426581f9129a 0xdac4ab89bf0a86 0x1c4c32589eb0482)) (q (w 0x7441bc83810bde 0x193c31d864d0c82 0x7dc29f41d1866e 0x13c405084b90bde) (w 0x55c20389e30c6a 0x125c2498155029e 0xaf416285ad08da 0x136c32783b70766))))))))) (q (q (q (q (q (q (q (q (w 0x233618888cc8e27 0x193432089250e25 0x25244374925866e 0xecc15e864508da) (w 0x25360a789e2928b 0x251601b83371289 0x18cc5238a430639 0x233412389450a32)) (q (w 0x18e4492864b006e 0x193c31d86410c8a 0x249631f805f03a2 0x127422488cd1421) (w 0x14644cf891c928b 0x250c4668633048e 0x25143258a5512ae 0x17c0e8892506f2))) (q (q (w 0x193432086450c72 0xab202fc64f0c7e 0x29c2e741d1875e 0x193c28e805e875f) (w 0x2476288844280bf 0x1374492c9c70c8d 0xcca48ec64d123a 0x26a41e8894584b2)) (q (w 0x17c28e84490476 0xcdc1d686390c9e 0x18d24abc46d104a 0x1ec40ea89b513ca) (w 0x173c24e89570976 0x6224abc64d0686 0x626236851d0892 0x14a43d8810707a9)))) (q (q (q (w 0x16640c4864f0976 0x255c1dc82bf0b12 0x192415286370c86 0x193419f8341066e) (w 0x11bc20683fc820f 0x2894083418984b2 0x14742248712820f 0x101c42c43d58c9e)) (q (w 0xf5425d84f10a52 0x11b41d982bd09b6 0x2894324864d020e 0xf560ab8218820f) (w 0x18d42d685ef03ea 0x162605380a50136 0x112402f823d1445 0xde424e83ad054a))) (q (q (w 0x1924083837f0c9e 0x9641fe4107944a 0x13744a286468b33 0x1c4e19b8037140a) (w 0x192c327851b1291 0x13743238945020e 0x209419b87130886 0x192432681070c96)) (q (w 0x216611d89a88e27 0x192c38985211239 0xf3c0c44713820e 0x24760d989e28313) (w 0x1d2c32749578372 0x62432384670892 0x124a4c8c64b006e 0xccc4ddc27704e6))))) (q (q (q (q (w 0x288e528831c93d7 0x289624b827d0929 0x192c23689eb1445 0x20943898991066e) (w 0x62401b4991820e 0x288e0d1819093d7 0x202413180db0809 0xf3c0c4831d05fa)) (q (w 0x264426e864708de 0x1934083864b104a 0x11d439147138e26 0x1c4e38989308e47) (w 0x192a4c8c1570931 0x41c389864912c6 0x14841e789aa8e27 0x4c1468374944f))) (q (q (w 0x165c056832707d6 0xbd41d982bf0b16 0x119c12782a705e2 0x281452440138c8e) (w 0x10d2146c37f0c9e 0xbc623a82bf879e 0x146c32381d10512 0x1d920e8c37f0c9e)) (q (w 0x40c0e442f5825a 0x82c106819b016e 0x18cc31a89e301be 0x7540fc81f503ee) (w 0x183414685431286 0x146c1c085ef06f2 0x192c1d8837f0c9e 0x19341a0858b020e)))) (q (q (q (w 0xdec1be86370c86 0x251401b40b78e26 0x192c0e88647066e 0x209405b855909ba) (w 0x2de38981070c9a 0x37e27b817307ad 0x100a081c2f70961 0x29520b9c25901aa)) (q (w 0x146c15285650312 0x193c22181070c96 0x40a0c4c71306fe 0x13c2081c51b0992) (w 0x6244a040df81be 0xc8c1b6870e8313 0x74639186468337 0x37c203824f0c96))) (q (q (w 0x92412582330b3a 0xdf431b86430336 0x286a119c37b06fe 0x191c4cf846f079e) (w 0x192c28d82a50c72 0x62431e82330c92 0x193c3268107016e 0xac2119c71306fe)) (q (w 0x119c127832306da 0x1c4c0c4863d0466 0x27ac3234189816e 0x19340c4874509ba) (w 0x5ca119c1070c96 0x13244f18247081e 0x150c4df81f903ee 0x18e44cf846f0466)))))) (q (q (q (q (q (w 0xe042f783790c8a 0x1c4c1bf864f0a36 0x191c3a281070c96 0x5ce326818909ba) (w 0x594119c4cb0965 0x1c8c228841513c6 0x192c28d8259079e 0xeb4152805f0c8e)) (q (w 0x1c4c1bf864f020e 0x19340c4874509ba 0x18d44da83ba80bf 0xb0c28d854303ea) (w 0x2dc0b9805f0c92 0xdfc1c0864f0bde 0x41c325871306f2 0x2de0a889e280bf))) (q (q (w 0x1e2410b821b03de 0x28404f86350b5a 0x18d44ab85ce820f 0x41e050809b020e) (w 0xc720b9c46d0eb5 0x6263228a27047a 0x96439182810659 0x17c31f424b863a)) (q (w 0x101413b83fe80bf 0xc9e16183ba851b 0x2894265841b147d 0x112442881730a86) (w 0x189415e82c30c92 0x18fc23684491286 0xc8c1b783b286db 0xb0c4e38647049e)))) (q (q (q (w 0x143418e836d0c92 0x192c28c86330aa2 0x18fc288864f0a2a 0xdbe2a8832286db) (w 0xdd602f850d138d 0xdbc1ba824f0c8d 0x17c326836d05de 0x291a1b6c8250c7a)) (q (w 0x112442884a710b2 0xc3c4f943758c72 0x17c412850d0763 0x26a21b6c36d06f2) (w 0xafe1e782bf052e 0x91a20dc2630665 0x26ec19644c984b6 0x9ec14081728b2f))) (q (q (w 0x11b422485970b3b 0x162c2cf80de8b2f 0x10241d9837d06f6 0x2b4145842481bf) (w 0x2b616189670e1a 0xcfc196828b8492 0x192416180df066e 0x92c13685970c8e)) (q (w 0x18fc31b8643063a 0xdd2125c64b0c9e 0x1434461437588da 0x144432785190c66) (w 0xa2c19944258586 0x109419b8341067e 0x190c4e180370c8e 0x92c1ba86490c6e))))) (q (q (q (q (w 0x193c326855106da 0x18cc28a864b0a22 0x17c286863f0a32 0x59c2594425854a) (w 0x105422889e30996 0x11d412c87231352 0x59e11d8639079e 0xa2c20ac3370665)) (q (w 0x59c32380df067e 0x1924161842504da 0x18dc321824b06ea 0x1544286864d054a) (w 0x192c28c863306da 0x18fc288864f0a2a 0x290c12340df80be 0x18e418e8a4705ee))) (q (q (w 0x14fa125c4490c8a 0xe644d481eb094e 0x92c11d823d0b2e 0x92e31c846d0892) (w 0xa2e1bc84150765 0xd04056c33f0159 0x190c4e1864713e6 0x1454325864d0c6e)) (q (w 0x2b44f9433f8c92 0xcfc13681670c8e 0x1924161828b0492 0xa9431b86430496) (w 0x18cc28683ad0c9a 0x192c288864f0a32 0xdb402f863f0a2a 0x64202fc0df06f2)))) (q (q (q (w 0xcdc39d40ad80aa 0x193423682db140e 0x110c02f864111b2 0x1f0c1e240df8e8a) (w 0x193c46580de82cf 0xbcc484805f0c82 0x37e325863d0c7e 0x3425981830321)) (q (w 0x1264071844d00b2 0x103414689a905fe 0x191431c83cf0312 0x11b4290823d0476) (w 0x1f0c3a282a51282 0x72c11e86450c72 0x110c02f864101be 0xbbc50c40df8e8a))) (q (q (w 0x67409b82088313 0x14b425f84bd0606 0x248406f419d8a5e 0x22040b340df8c9e) (w 0xb8416d88d88497 0x9cc199428b8782 0x21541a5876a8607 0x190406f82a5067f)) (q (w 0x118c50f434180be 0x193432583410c92 0x118c48d43418c9e 0x9f4139892103a2) (w 0x19343b583c70c92 0xd040e5834b0c9e 0x37e02f864101be 0x1daa0e8c8cb10a9))))))) (q (q (q (q (q (q (w 0x25144d143418b3a 0x27ec31e834b067e 0xde43c2863f0a2a 0xa94322863903a2) (w 0x136c02f864101be 0xf420e8c64d0c96 0x11b40b989a9081a 0x72a19fc51d0892)) (q (w 0x17c32081d10682 0xdd6221836d81be 0x33420ac16b031d 0x27410783e90332) (w 0x10242d686350e16 0x1144436853e884b 0x85c0cc80eb02ba 0x18f2253c8ad0432))) (q (q (w 0x109412784bd8e9e 0x1c8c3238409094e 0x146c13e82e304e6 0xe442f7823d0476) (w 0x192423181cb1196 0x129e50a8648884b 0x85c25fc19909ed 0x10242538635115a)) (q (w 0xa042e787230c8e 0xf1c19b835f04ea 0xdd428c8633084a 0x18fc11e823b0c9a) (w 0x19040e881cb1196 0xdb432480df00be 0x191c1a5894481bf 0x193406f84dd0e8a)))) (q (q (q (w 0x17c32081d10396 0x37e0f489e280bf 0x82a0e8c3870771 0x55c10d436d8332) (w 0x10964ac884486eb 0xcca253c2c30771 0x138449f458b84b6 0x8522cfc6470b2f)) (q (w 0x5dc0b746258356 0x36c386c197032a 0x2843c486348e27 0x25341744107820e) (w 0x1cee24a849301d6 0x91a3a2c44b0869 0xd1c123475b882e 0x10441fe484586a2))) (q (q (w 0x1666208859890ab 0x21661fe8275130d 0x21b61b1835b048d 0x2282440c1bd0435) (w 0x102c4c788ad862e 0xc4414d83e69187 0x8f420b88a087cf 0x25062258492927f)) (q (w 0x14224a6c17f13c5 0x6942814957837a 0x7a42a14967899e 0x79c2a0499f88a2) (w 0x11d41e849a9899e 0x26ee2708924936b 0x1cec0df844d13c5 0x24fc450850909a2))))) (q (q (q (q (w 0x191c324840b131e 0x191422f846708c6 0x102c450473b854a 0x1cec32386490482) (w 0x1d2c322846708c6 0x292c19d85cf00be 0x1454271864f06fe 0x1cee320864b0c7e)) (q (w 0x18fc4e1c9ff0c95 0x28560b4819693d7 0x135a50cc1a50a09 0x14545294a1b830e) (w 0x18f431f837f0c96 0x1cee320864f0e76 0x150a2cbc5150b2d 0x287e28e845103f2))) (q (q (w 0x271a519c1af0a11 0x1cee39d8a3f8a3a 0x106424a80eb0a11 0x278a521c44908da) (w 0xebc31a4a45899e 0x145439d859e875f 0x5622cfc64b0c7e 0x2424145473b8212)) (q (w 0x192c179859f0a2a 0x90446c428b8c7e 0xa2c2214909847a 0x18fc32584e30a2a) (w 0x119c23187ea8517 0xa5414b898a8887 0xccc13b8a068fd7 0x18f448486451142)))) (q (q (q (w 0x281e2cf805f0516 0x291e20f80c109ad 0x278a524c4cf1431 0x113c22888d9083a) (w 0x11d41f6843494ab 0x1fac2b284e10c8e 0x110c13b88d9089e 0x281c28e864b0a2a)) (q (w 0x18f42cf863f0666 0x5ca145c05f0516 0x118c4f547eb8f86 0x281c14587eb0c92) (w 0x18e4322859f1212 0x192c503851d1376 0x167e28f89428517 0x1fae0fb81f913c5))) (q (q (w 0x18d42d682df1321 0x173c2da80a7014a 0x102c237884506aa 0x281452586490c7a) (w 0x145402f86450c72 0xdfc14583370c96 0x14942b449438c7e 0xcdc20589f29377)) (q (w 0xa2c02f863f06fe 0x27ce19b88dc93d7 0x11bc4c88635014e 0x19242d683550b9e) (w 0xecc15e82c3058a 0x250c271863d13d6 0xcdc325863f06fe 0x15a24a1c05f0516)))))) (q (q (q (q (q (w 0x28fc32749918a3a 0x17ba4a1c6411286 0x27ae1bc8381143e 0x2632503c2bd0931) (w 0x165c3234a4b89c2 0x165e325863f1286 0x1924a0c7c31281 0x183432189fb0706)) (q (w 0xd842e783370a2a 0xd3431e82f309c6 0x192c145805f0b2e 0xe8c42c40658c7e) (w 0x1e1429e84b909f2 0x194327851d089e 0xd7428a82a508ea 0x138c31c86451126))) (q (q (w 0x18f4525864705e6 0xa2c19b8597069a 0x19602f864b0c7e 0xa2e01b85211291) (w 0xa2c2b4846d09f9 0x2164195831c8517 0x1c8c1e7847504ea 0x14841d843838c72)) (q (w 0x18fc1bf8065066e 0x104401b89488763 0x193c1bf85210aa2 0xc7413b832c89fb) (w 0x165e2638a18865b 0xb1424b814f0b59 0x15445294943857a 0x2526327837f0762)))) (q (q (q (w 0x191c4a484e50c79 0x13f6032805f09fa 0x18cc0b580fd03a5 0x278c29681d503b2) (w 0x14840d581af0c6a 0x140428484b9098e 0x17c1bf84fd0aa2 0x18fc32783b100ca)) (q (w 0x26fc14543b18c82 0x191427f8281006e 0x24aa145c5210aa2 0xc744df84fd85de) (w 0x18f44228351089e 0xa2c1c1864709ca 0x154415286450c72 0xe62145c4c30a42))) (q (q (w 0xcb415c82f70476 0x14fc3e9846d03f2 0x11443ab8999129e 0x1484322859713c6) (w 0x190414588e90a02 0xafc4cc432d8986 0x18e423a8411006e 0xcb431e40378a42)) (q (w 0x140401b864709ca 0x130c32082a50516 0x17c03283b10c7e 0xcb605388dc8517) (w 0x17ba1d8c1d90849 0xde41c085410fd6 0x7cc05086349293 0x5fc3f589e30bde))))) (q (q (q (q (w 0x28660888094937f 0x2814324896300c9 0x4a529c28b0a22 0x190c18e838304da) (w 0x1274152860d0c6e 0x190415382ef00ca 0x18fa009c28b066e 0x173a136c64f14a6)) (q (w 0x21141aa844f1336 0xcdc32086450c72 0xa9e032826d00be 0xa0401b81890639) (w 0x62631e8337054a 0xcdc320819b0025 0x6241c18647049e 0x19402f828b04da))) (q (q (w 0x66e153863d054a 0xbbc18ec16b0969 0xcdc28c836f0c66 0xde4428864886df) (w 0x93c1b780130336 0xa940c483830c8e 0x146c02f84c30516 0xa9c31e806504da)) (q (w 0x6dc1d740138c7e 0xe620c4c9e312b6 0x130c4cc853f03d6 0x6241dc419b8a36) (w 0x8ec11e819b08a2 0x146431980370572 0x23a432086450c7e 0x120426185010a0a)))) (q (q (q (w 0x190415282c30aca 0x130c28084430516 0x17c13680650026 0x66e22b853e806f) (w 0x37a0c4c189137e 0x250c4a640df82fe 0xee4224846d0a7e 0x190401b86490312)) (q (w 0x130c28288e90a36 0x17c032801304da 0x150408b894c806f 0x141401b83791332) (w 0x9b4261851b11d2 0x4e02f80650026 0xde27283330c79 0x62625889df0965))) (q (q (w 0x6420dbc1e10429 0x1484032426d82d6 0xf3c23a85988517 0x191c1ae8036854f) (w 0xf1a01bc1cb054e 0xd7401b836f84e6 0x17c00980650396 0x18f42728924806f)) (q (w 0x118c2b2828b006e 0x192201bc64f1242 0x72c1ae80370ed6 0xde02f801300ca) (w 0x1404145c2770665 0xd7401b84c30707 0x17c03280130396 0x104432384431206)))))))) (q (q (q (q (q (q (q (w 0x72c1ae84c30a02 0xdc009805f00ca 0x5dc4b084b2875f 0x18cc06f853f14aa) (w 0x141428d83af0a32 0x130c280863f11d2 0x17c03281cb06ba 0x189a009c0370026)) (q (w 0x42408040378512 0x125c41d805f8872 0x1dfc1e887170896 0xdc2032c28f08ee) (w 0xcdc01bc323006e 0x12d6077841e875f 0xff22ccc44b048d 0x260a306c47b04ba))) (q (q (w 0xbcc1914627814a 0xaec13a82689207 0x173c31383b69243 0x4c31d8355124b) (w 0xeba4a1c3370c82 0xbcc2b2897308be 0x14544a1863d09c6 0x192c32080130c76)) (q (w 0xcca1d7c63f066e 0x18f4323894384ba 0x253632584e309c2 0x21824cdc4b90f61) (w 0xaec12a8247102e 0xcc24dfc6450c72 0x4024efc37105de 0x26fc31d4a53821a)))) (q (q (q (w 0x14124dfc45f0026 0xa244ef44d189a2 0x1943258515137e 0xcca4dfc0130c76) (w 0x26fc4e1425f84be 0x8f426682b8937f 0x173c4ab863493bf 0x295622f899092af)) (q (w 0x4c31d894d1385 0x220431a49c3875e 0x256431380a90b9e 0x18ec16c85ad0922) (w 0x2a44ab4a578026 0x16b452b89590c4e 0x26fc4a1871705b2 0x1904009863b129a))) (q (q (w 0x3721d7c9c3075e 0x91a4a6c4190816 0x114429f4957899a 0x18f44fd864a937f) (w 0x9f428043af875e 0xb2c04f83b89387 0xebe1d7863e93f7 0x24924ffc71713fd)) (q (w 0x1dfc147892586a6 0x4c31d86450c72 0x541294a57866e 0xda00ac3250646) (w 0x295c31e825385e6 0x193426d8641066e 0x4c31d8477075e 0x94a52cc64b0a2a))))) (q (q (q (q (w 0x29644a1863d104a 0xebc32684db0c82 0x1454009863b08ee 0x113c50842538c96) (w 0x261252cc51d048e 0x20941d94a5b857a 0x94c15e8a5b1286 0xebc32080130c76)) (q (w 0x193426d89ff0c7e 0x94e31f864b075e 0xccc19b897314ad 0x295e009863b04ba) (w 0x191431c80651249 0x136c2b28973066e 0x192c28a80130c76 0x2262032c64d066e))) (q (q (w 0x4c31d84770c8a 0x147432784bb0a2a 0x218244cc64b0c9a 0x256431385cf0692) (w 0x18e444c82cf048e 0x15a4009863b0c8a 0x11dc52b806510fa 0x19631f80130c76)) (q (w 0xbcc4b98477006d 0x94c032863d104a 0x136c320863f0a2a 0x18ec32583af0c9a) (w 0xa3c3a240658026 0x12ec3d8425388ee 0x7cc0f789e2875f 0x1d1611e83988c4f)))) (q (q (q (w 0x4d609a81370b01 0x12ec1d984830a51 0x120e3138540826f 0x4c31d895100c9) (w 0x14a60d5821680cb 0x18ba2c0c2971109 0xbf4198488588ee 0x131626284b09133)) (q (w 0x102c3bf82990925 0xaea492c2cf08e2 0xb3c4254973851e 0x8ec14780669097) (w 0x1674466824680cf 0x3ac24c4a578892 0x297608b821894b7 0x279244fc297113d))) (q (q (w 0x27c31a85ef03ea 0x16262c485cf0152 0x129248ec14b1239 0x12401549e582be) (w 0x98606d826094bf 0x19432089970c9d 0x138451f864694c3 0xc241804a638c96)) (q (w 0x1924260898294cb 0x299e32080130c76 0x103c24a80e30805 0x112428e85430fd6) (w 0x17bc530837914ce 0x1904032863f0702 0x4c31d825d08f6 0x15c48947eb8c7a)))))) (q (q (q (q (q (w 0x27ac2cf89f894cf 0x167e238851d0892 0x192c3f583d113fe 0x2984320863f14c6) (w 0x1fae009863b00ca 0x268a4ffc3371285 0x29ae1e88a698b3e 0x298c325851513fe)) (q (w 0x18ec03286410c7e 0x298431e87eb0026 0x1ecc2c180148fd7 0x138c00986370c86) (w 0xb241dd464385e6 0xf841bd837d0c86 0x192c31f87eb0c92 0x2142164c64100ca))) (q (q (w 0xde4164859f142e 0x138c32080650a2a 0x18fc32587eb05e6 0x298428e80130c76) (w 0x2984009863b14d6 0x138c32080650a2a 0xb2631f864b0fd6 0x167e12084551421)) (q (w 0x6fe20981bf0a11 0x14744f58a451291 0x6fe3208065037e 0x14540098a690c75) (w 0x1943208a6109c6 0xcec2e781bf07a2 0xc7c1648337104a 0x2984320863f0fd6)))) (q (q (q (w 0x95c42a41bf8c96 0x18bc0df42c988f6 0x4c31d847714c2 0xc961798324837f) (w 0x572321c91d0b9d 0x7d410b82190372 0x2a42e786350f12 0x29823f5c5ad014a)) (q (w 0x2da42ac5690a3a 0x85c10c85410306 0x18d205bc1f50f12 0x41c2f780b71362) (w 0x11c408385ef0fd6 0x6fc53088550ace 0x18ec320806506f2 0x20b432540658026))) (q (q (w 0x41e3a08564816f 0x4c31d807d10c1 0x1e26124880a837f 0x974326886f1411) (w 0x1944848795069a 0x18e432280130c76 0x138c01b47eb866e 0xa843f5863d05e6)) (q (w 0xcdc1cf823b0c1e 0x24243ca83c7078a 0x1914009863b00ca 0x18fc1c2850f0c72) (w 0xde0df85ef0c9e 0xf12307c3850a59 0x18ec4848795073e 0x6fc31c86450026))))) (q (q (q (q (w 0xdc32581cb0476 0x4c31d847700ca 0x6fe1ae83c6806f 0xdc28e89c71341) (w 0x18ec31c86451212 0xd741a680650026 0x1e1452c47eb80ca 0x21864c8803690ab)) (q (w 0x192c28a845f0ef5 0xf1c31f87eb10c2 0x4c31d89090f2a 0x221403286390c8a) (w 0x4e01b80130c76 0x3bc27f8627042d 0x85a01bc4970926 0x19622b853112b6))) (q (q (w 0x19342b7864f006e 0x19242be86350aea 0x133c28240378af2 0x278c01b895b0a63) (w 0x125c24980ef029a 0x19342be863500ca 0x193c2bc86490aea 0x189c29f40378ade)) (q (w 0x5cc224841909f2 0x106427c84828ef7 0x189c26785408907 0x126422b815313c6) (w 0x14fa241c4830926 0x13e412386270542 0x191431c82810832 0x256c28147eb8622)))) (q (q (q (w 0x1fac249853508ae 0x19342be86350906 0x193c2bc86490aea 0x255a241c0370ade) (w 0x189c2a1854108aa 0x191431c84170832 0x278c267850a8fd7 0x126422b815312b6)) (q (w 0x53452248618926 0x221631384970a7e 0x115c246895b0429 0x218420c8627110a) (w 0x18d401b8483091b 0x19242ba864d0afa 0xde2b7864f0af2 0x13fc20c86270429))) (q (q (w 0x133c2a244838922 0x24140a6862713c6 0x18e41f38483092a 0x862241c0650c8a) (w 0x221624884190c4e 0x1254284814d12b5 0x22160328483110a 0x24762a189050c4d)) (q (w 0x140a4a4c98d0c95 0x115c123895b0626 0xf9c3f5891d08aa 0x18d4322863904f6) (w 0x19242ba864d0afa 0xdc2b7864f0af2 0x255e18b8246923b 0x1fac313829b0a7e))))))) (q (q (q (q (q (w 0x18e413e848b0832 0x133c29f448b8c8a 0x24140a6862713c6 0x14dc10a47eb892a) (w 0x123c22b895b0a16 0x221448e848b0fd6 0x19342be8635006e 0x193c2bc86490aea)) (q (w 0x140201bc6410ade 0xda245c53d07ce 0x19042bc864908da 0xd34525863c806f) (w 0x72c3258647066e 0x15ac32684170816 0xf1c009856d0c92 0x4c01b863b0c7e))) (q (q (w 0x224c1ab89408a17 0x5344ad85090fd7 0x191431c850b0932 0x19342b68649006e) (w 0x4c2b886350ad6 0x185c319450b8c9e 0x256c47d81e10c7a 0xde418582190436)) (q (w 0x18d431f84910786 0x18e43e183570ae2 0x192c2b5864d0c8a 0xdc28582e10396) (w 0x4c327856d0c92 0xd5c4b48500910b 0x4c2b5864d120b 0x192428587c3110a)))) (q (q (q (w 0x191431c864f0ada 0x1e12285c013006e 0x22161e383c506ba 0x191a48ec6450c72) (w 0x1e141e149699496 0x142e4c8850a931b 0xf0a4d8c51d14ad 0x18e44e3c7c30712)) (q (w 0x252431e49eb8c8a 0xcdc1ae834d0396 0xf1c2b5864d0a92 0x15b4324846f0c8e) (w 0x247432749498026 0x11b4324491d9292 0x142c48e864d0ae6 0x18fc31d8013006e))) (q (q (w 0x1f0c2448904923b 0x15b42b586490c9a 0x122600986450c72 0x18f4325847512d1) (w 0x19242b9864d069a 0xcdc13d84870396 0x193c00986450c72 0x130c4e144878912)) (q (w 0x121c1e149058396 0x142c48e863f0c76 0x10f24a4c013006e 0x151c23a83d10b0e) (w 0x18fc32582f30ace 0x14e44ad82190212 0x1404284863d0a6a 0xde43c2827d0606))))) (q (q (q (q (w 0x15ec31a89051292 0x191431c89eb0c92 0x247424384890c9e 0x18ec00980370a16) (w 0x271c32443038c7e 0x121c181864d0ae6 0x142c48e84890c9e 0x191431c863b006e)) (q (w 0x1dea01bc63f0026 0xa8424943038a3a 0xc0c31a4487848e 0x193c2ba864d0afa) (w 0xc0e2bc86490ade 0x7d42f783810769 0x91c2c484cd0a82 0xb4c1f384830b5a))) (q (q (w 0xc0c15e82d9059e 0x18fc3228639066e 0x15d4326857d0c6a 0x1924238856f0c9e) (w 0x14c44f143038af2 0x106424b814d12b6 0x196246886100ca 0xb4c12384cd0b29)) (q (w 0x11c41818065059e 0x18d432686490c9e 0x15f42ba85790ade 0xdc00986450c72) (w 0xa844e4892080cb 0x224c1a683c5052e 0x15ac32686450c72 0x15b432482d508e2)))) (q (q (w 0x19432080370026 0x15b432482d5078e 0x1904009864f006e 0x1e143c0430380ca) (w 0x18e41dac35d1126 0x19432080370c8a 0x276c32444838606 0x120c32680370ae6)) (q (w 0x1e1403286410026 0x19342b986490b3a 0x4c32286390906 0x1df418180650c82) (w 0xdc31c83030c8a 0xff2009c0650c82 0x378816 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2028466291749516060052333485178886),(4,1026919682631073927),(6,1026919682631073939),(8,80274013601808),(9,95663820357678),(10,6612357715470792692375182931247176),(13,109413823348873),(22,62871522110316104501043340),(27,9187564047074940698822),(38,74961702769784464954359854),(47,71939794148197805747216558),(51,8486466158589753532610),(61,68917073748276912806494402),(85,531485236149411875),(86,1507475),(87,106663836270726),(88,106664104706182),(89,106664641577094),(90,15234908294),(91,4908773965907614013617892688855086),(92,106663970488454),(93,106664238923910),(94,106664775794822),(101,107214464712872),(104,8892402627246200053929),(110,1035923583082487942),(111,76471531802160004332847150),(116,136355079839911),(128,102266259734699),(129,1139544311555875029),(131,614087780615959448905094774846),(154,123616834470152191827386402),(155,174245343525708220499559552772610842132568),(179,8892357587952868163778),(183,1089973376486105234),(184,16617053857906804222971012032785301525),(185,139104396050640),(196,9224471048769685340372),(205,9335178535360469106861),(206,11693407061300033432589942695273096705749320957986),(219,869297544769175725),(223,136904298856649),(226,37783433161279211439538218),(229,1094498417932353582),(232,38690238350587407248916509),(281,9335178534809706602674),(293,8892357587952868188354),(296,132504104689837),(297,1126032413162070221),(303,118761685901447),(304,1071983720075485319),(306,963883583378350214),(307,1035941177416278150),(308,589328979830612178112720994498),(309,1035945575865442438),(310,16308986040),(316,9187564047074940551344),(325,128107601912009),(326,1071983720075436198),(328,13826097355),(339,1121529913381937353),(347,12885680192),(348,75264635363109006095352008),(351,619043470667944881778157273282),(356,1121523315976560841),(374,8855446076609974075592),(376,1126033513344983242),(378,6530723898583639613472),(383,117661972979858),(384,133055135768722),(391,2048241),(398,1126034063570387131),(402,35667554853156912508887062),(403,38689795628729638756933664),(406,3579091739248066830361),(407,14497276099),(415,626470808782756609677913039042),(416,139104395993289),(420,118211795427475),(425,8412692696941886718105),(438,6825871803763126665248),(439,123709555286215),(442,132504104665233),(449,1121530462131118281),(461,138553499295900),(462,38689795628729638756548625),(465,8375371313497647243346),(471,4722929499351238279228),(472,22747306794745796968203050523316419566357688311840),(474,76473745596118427319787714),(478,4169401060405654323217),(486,4169401061505165893649),(488,16242229475),(490,132504104698001),(491,13724936101522781667380),(499,1026942225639678146),(508,133056142303399),(522,133603213639846),(525,127008090284167),(527,1080992019110232232),(528,1117020816129196200),(529,1117024664621220008),(530,2776770848967992793961636349407734983503085600),(545,9187527983085495377966),(546,8855306451275415355536),(547,562985691509096496),(553,1017927328997957805),(558,1135039063399170220),(579,4888650044064862661540323073261762),(581,5132068675008150652491811234914498),(595,38689795628729639025369120),(602,1080992019110232241),(606,941362834716672046),(607,6825871834553210699864),(608,4169401061505165950993),(610,9224493566767822184658),(612,68916704772860842610278535),(616,1121515068766748853),(617,1135043461982863540),(618,1117027414004367540),(619,1135041812513849524),(620,1135043461982617780),(638,950326598094782555),(660,16711688380),(678,1360019),(682,4538335941879778246681),(685,1121515066820534441),(703,136355885326525),(704,8412710712439840768194),(705,3187015),(706,131406740594783),(709,118761685852295),(710,9798991939),(711,1139547611231617208),(712,126453636186214),(713,133050705952882),(714,136905573990593),(715,136905506881717),(716,8892398121998244970690),(717,131951194325104),(718,139104395927753),(719,76473782579687914745856205),(721,85771705958428),(722,136349240836216),(725,15369126022),(730,563003285842886688),(742,83572682702872),(758,136355885244595),(774,1044962122311327951),(775,38690238463189493299511325),(776,102264380375098),(777,105562915258432),(779,517964540790104123),(780,4464621029226963206169),(781,113259496652878),(782,963869287847886934),(784,9798991962),(785,123155101302880),(786,136902151209136),(787,9334921799940642766894),(788,8523350641186648375475),(790,9187316319954550644782),(791,16980533486),(792,1135006073687965820),(801,477900774514245083507443744792),(901,864786795631353905),(902,133053390569618),(903,508960089509019718),(904,126457662546031),(905,1089998115900113031),(906,123709488275666),(907,131956831797359),(908,38688024583651682209234961),(909,9150621011627119288416),(910,9150621011629736509529),(911,9150666047626010296409),(912,38689795484596856347164689),(913,133606233923782),(914,4464634545523806371905),(915,1035925782508396678),(916,38690127764709004070862910),(917,38690127778219802952974398),(918,137454927315139),(919,614090803816416130059610947782),(920,1026944424864284875),(921,38689795484596856347287584),(922,1080949679992873053),(923,8855139778499468304443),(924,1458215),(925,7084346957107501006992),(926,8523422688884410425519),(927,864786790262235195),(928,136354878636151),(929,15034138719),(930,1008927826257715356),(931,102266258858047),(932,1135043461982617785),(933,4612217503663067455550),(934,1080959577744744497),(935,14430118089),(936,36574359983911165934223398),(937,38690090871220856651710520),(938,4612231016111619637304),(939,1139548161054187691),(940,38690238206454625577926688),(941,75264524651118265860980930),(942,1071984270166999215),(943,123709018415257),(944,132506252411087),(945,117657543163990),(946,4722659249834732945440),(947,136904298733721),(948,132504104665257),(949,132506252411081),(950,9335065917326600863884),(951,138550948356154),(952,1135030260057505857),(953,123158188269658),(954,138548264091772),(955,9298010295745849467036),(956,9298028310144627409052),(958,9335079445721628926146),(959,1040449725382910154),(961,9335079445721024839833),(962,9335079445721964413122),(963,1135039063399211201),(964,1085491219147604039),(965,1071983716719780010),(966,6040436782),(967,14362075215),(968,9335178527110843547804),(969,123151745400878),(970,8412728724089973891266),(971,15369683039),(972,7822338331541016559750),(973,806211407669854267),(974,139105000005852),(975,106113140949128),(976,106115489980589),(977,139101174358189),(978,15503605935),(979,508940845974937638),(980,1121530462063755417),(981,16711565465),(982,8412728725739308441804),(983,9298028306845622304814),(984,4722929496602459209788),(985,14315123807345938333762),(986,139105000005820),(987,76171181942170714599555183),(988,139101174366381),(989,105565666721856),(990,105562109378618),(991,16980492475),(992,137455262802098),(993,8892357587952331268290),(994,12550455386),(995,1071959527463968934),(996,1761475),(997,1071986467243778223),(998,1117025761380720704),(999,1089988770453708864),(1000,9335178538109382705330),(1001,133606502359210),(1002,136352327803005),(1003,4501523519625499467863),(1004,9298172437973059895374),(1005,9298028305192797995054),(1006,1139547611231748312),(1007,136352327802993),(1008,68009899673635630839889984),(1009,9187528005075795230806),(1010,136354475286653),(1011,136355549806721),(1012,136354475802753),(1013,616566986126446297866263273666),(1014,589328375773548755368344617158),(1015,132504104698029),(1016,139104395731117),(1017,116560917594261),(1018,12953264264),(1019,131956831969391),(1020,1035946675981107400),(1021,127558852591791),(1022,1134992872366907451),(1023,38690238445174546309562430),(1024,8929061886975671803965),(1025,1130509065425412160),(1026,9297942725251046023214),(1027,927847083804196911),(1028,95667310608430),(1029,1085491219147604166),(1030,13020315782),(1031,14429601926),(1032,14832533653),(1033,1035945575864721494),(1034,137455262802130),(1035,118761685950611),(1036,614091106047893552814687125672),(1037,133055269232743),(1038,1126006022265544874),(1039,16711983288),(1040,12550865043),(1041,1085498366644265136),(1042,9150548926544216793134),(1043,1135030261869445213),(1044,1126030762283868333),(1045,1135039063399211180),(1046,38690238458686994794610744),(1047,4611978786491785805853),(1048,38690090871222504845148185),(1049,12483526791),(1050,7084382987553988771984),(1051,15033581663),(1052,9298010295746184970396),(1053,1071986468854513851),(1054,15034073183),(1055,977380085656101010),(1056,977373487780929670),(1057,38690238436167345779466269),(1058,9187505488733838868674),(1059,4888650045273050192476414616731680),(1060,76171218835662161023672476),(1061,8892357580805304344770),(1062,9335178533711000649898),(1063,38688024583653332080656413),(1064,1139548161054744796),(1065,1117027414004408500),(1066,626472622208469602207538938050),(1067,6973445756352802979872),(1068,589329584920792354225089265858),(1069,9335178535909889581244),(1070,9298086821201158496334),(1071,1085491220020134095),(1073,8006823787225169404044),(1074,9335178535359059861691),(1075,977398780709625990),(1076,38690090871215907775381529),(1077,1080943079768596527),(1078,9187505488733100589209),(1079,614091106047893552814687387848),(1080,68917073730266362789060802),(1081,117657543163999),(1082,4612109407376003186762),(1083,1035929630799093894),(1084,126455783997574),(1085,7084252354570109820987),(1086,118761685901513),(1087,38690090871222506590363704),(1088,136902151110809),(1089,118211594215559),(1090,9335174022963675136194),(1091,105562914799680),(1092,9039931536143424225474),(1093,945864786284560448),(1094,8412728726839155589314),(1095,1359929),(1096,118211594543239),(1097,9187505493132019597506),(1098,37783433413511580656353362),(1099,9150449853405299318936),(1100,133605160050835),(1101,8412728725738905714882),(1102,126455515340934),(1103,8412710709141305884866),(1104,76171514204269013838266580),(1105,38690238458686994794741816),(1106,15369617503),(1107,9039481123398356762680),(1108,12953493680),(1109,68915929865480813025755282),(1110,623997044472097264001439473880),(1111,34231150347683052276248167665195745326),(1112,123709555400917),(1113,113259496652895),(1114,9298280542513307254996),(1115,15101264077),(1116,113259898986520),(1117,16308986022),(1118,1117016417008984216),(1119,14362984543),(1120,4169459590705384308753),(1121,623997044361412295409798979800),(1122,106115221561517),(1123,12953518253),(1124,12349481129),(1125,15101296841),(1126,1139548160517677269),(1127,72544146228911994165379216),(1128,8855265915030478356624),(1129,138002938093714),(1130,117659421892654),(1131,131955757547615),(1132,8301953677456122576942),(1133,138551351058529),(1134,3579091739248066830368),(1135,8412683683694915371161),(1136,1126033512673812693),(1137,4722659249284238802973),(1138,553978492321464352),(1139,1121530462063894697),(1140,136905573990569),(1141,131949650640955),(1142,133605831098555),(1143,12349513875),(1144,123709823754385),(1145,38690127778220902934364222),(1146,4722803380417381130272),(1147,4243174525901812195387),(1148,1071983718934585510),(1149,136904298914002),(1150,4722929486155488100384),(1151,4464404833902378024992),(1152,36876591438814822623879230),(1153,35667554853156912508887110),(1155,8412728726838417309849),(1156,1013427025824710702),(1157,1126034609567867050),(1158,8892402621749313249456),(1159,16309403835),(1160,1139544862452711644),(1161,127008023134415),(1162,38690127764698557099524143),(1163,900821639964467334),(1164,38690090871215907842564121),(1165,38690127778218153685532734),(1167,1126034063570518203),(1168,589328979941319664702833901762),(1169,1126033511599218739),(1170,9187564043225576104141),(1171,1990887),(1172,1071984270166999209),(1173,549492487027908690),(1174,38689205319406831901343773),(1175,430850286501080689919161384992),(1176,38689795628729639025442895),(1177,1085498367583994025),(1178,1035929631067586694),(1179,1035925232752582790),(1180,139101174431901),(1181,106115422945437),(1182,38690238350587407785787421),(1183,76171514204273961640591561),(1184,596759038582136557562832199874),(1185,127008090284239),(1186,127008090284233),(1187,11342651527),(1189,38690238445171796456489019),(1190,9187564044322335940742),(1191,1990894),(1192,1990863),(1193,2048207),(1194,4464621033075656900678),(1195,9039931538342447481026),(1196,7711315536895518933024),(1197,9187347845151943131182),(1198,38690238350587407987572816),(1199,15101239504),(1200,16779157731),(1201,1990897),(1202,38690238445171796456726590),(1203,139104932921525),(1205,4612235491670747398173),(1206,38689205319407381657427993),(1207,1094473127419191359),(1208,1071971074416656519),(1209,1071971074416681158),(1210,136905573990553),(1211,16779190479),(1212,4612235510914348630090),(1213,12953452601),(1214,128106058088617),(1215,15101296729),(1216,74962293209726508034818248),(1217,113811130794000),(1218,8006463442074871758928),(1219,589329584920792352575284904130),(1220,616567892894588977933727752392),(1221,1121520017039089872),(1222,9335079445721628868802),(1223,1121530463808970968),(1224,2072814),(1225,4722929486155488100432),(1226,8154037394664548139088),(1227,783695061149524014),(1228,1139547611231781084),(1229,9039481125597178724412),(1230,126457998590099),(1231,1139548159443689645),(1232,569521335144991680368236626114),(1233,594280738511653838610481528894),(1234,8855486620552901755047),(1235,616566683599825468032359530663),(1236,9335178538107838881973),(1237,623997346814237133501460283602),(1238,1080970025790455952),(1239,1121528261564022928),(1240,9335137994166119268546),(1241,544999334170386520),(1242,16242303203),(1243,4722929468561154244640),(1244,8006463442074871758880),(1245,1949883),(1246,5132063720829920483788770644697288),(1247,1139548161054310573),(1248,626471413319579506172942155970),(1250,38688024583653331543785501),(1252,9187564047075276284112),(1253,1458311),(1254,1126033512673747122),(1255,16779190503),(1256,16779108559),(1257,38690090632502035968426009),(1258,9187573055923462873301),(1259,106114684657821),(1260,68915892971991016070684807),(1262,136904298954965),(1263,76473745650164372365574357),(1264,123708816728209),(1265,810743601982406702),(1266,6604483882421463040082),(1267,1126034063570124883),(1268,1126034063569346611),(1270,4169459608299718131729),(1271,16308961427),(1272,9335178530961013350587),(1273,8006323828837021392928),(1274,127008023134343),(1275,4888650036809388863586282358145084),(1276,75566645439067178522755244),(1277,38689795628729639024959505),(1278,38690238458685343916367901),(1280,1085498366040080557),(1281,72542670453353451890245776),(1282,38690127764709003466760254),(1283,1085498367650693201),(1285,13020487826),(1286,38688024583651682276286481),(1287,4722929499351238246456),(1289,316949224417041257690812653593),(1290,12550717587),(1292,8117414166480538542228),(1293,1135041812513849533),(1294,4612231017211802476632),(1295,139102986281117),(1296,6825871803763126566944),(1297,12148162713),(1298,1085498367919333552),(1299,76171477315283916290687186),(1300,38689980177243965640654907),(1301,15637946537),(1302,1089997567889662126),(1303,9335178535909889638581),(1304,9224444023323630477517),(1305,136904768684201),(1306,4243174525901812154442),(1307,12953551001),(1308,66498742345067553988214924),(1309,1080970025119195280),(1310,3579091739248066830365),(1311,2072807),(1312,14430126215),(1313,1139547611097399465),(1315,623995835435588178280642674888),(1316,139104932790453),(1317,34760417766588171598618703),(1318,9335079443521531822237),(1319,626473226450018466892508266653),(1320,950326597893455963),(1321,130304611565739),(1322,2072687),(1325,8892402627796627038377),(1326,130305081344173),(1327,900817243528568966),(1330,133055471313042),(1331,127008023109779)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2527757,get4 s2527757 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2527757 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1422032c2cd1125 0x5e40c843038376 0x3bc08789e30907 0x122627f821b042e) (w 0x12241408a2b0845 0x123618984d68913 0x61c281450b8a06 0x14d646489e28a63)) (q (w 0x14c410d8539821e 0x16b2244c489042e 0x173c10c814b079a 0x18b44ad81bd03c2) (w 0x190432480130912 0x22bc31f4489866e 0x43c0f685348b0f 0x17bc1c387b08a6b))) (q (q (w 0x153c32584bb0a6a 0x161a29ac1d50026 0xcdc2a7853512a2 0x190410b80130436) (w 0x25229ac6490c9a 0xecc2e7837900de 0x4442d682cb079a 0x20b22c3c9e30296)) (q (w 0x161a2c4c55d0a9e 0x3ac19b854f0342 0x13da2c3c0130432 0x4c3bdc55d0a9e) (w 0x16b23c0c199066e 0xedc04f809b0c86 0x3ac2c385ef070e 0xcdc009854f0432)))) (q (q (q (w 0x7c40d389e28b0f 0x153c1d7464382fe 0x102449386468f63 0xe1c3d8864b0f02) (w 0x161c0ea86430bde 0x193429a86490026 0x1226320864f0912 0xb2c29ac9830c75)) (q (w 0x4c2a783b30586 0x61c2ad89e28b0f 0x85c10d810f0a0a 0x3b402484448ab7) (w 0xd0c2e7878180f2 0x265c2c3855b0c9a 0x18f22adc6490436 0x12242ad45878676))) (q (q (w 0x278a244c64f0c82 0x16b40a5855b8342 0x86407583b30596 0x256a416c0130a9e) (w 0x14d2430c62d03c2 0xedc1d9809f0586 0x153c41686430bde 0x14d632489970026)) (q (w 0x16b416580a50771 0x256c0de814b0b9e 0x173a416c0130a9e 0x22be32683430352) (w 0x218410c89971059 0x19240098535115e 0x1226320864f0912 0x237229ac3cf0e5d))))) (q (q (q (q (w 0xc1c0b8482d86fe 0x22407081050526 0xd3c19940898116 0x3861c388dc8117) (w 0x10fa082c3810771 0x67c2234171879e 0xc1e098820c8527 0x21861c7838b048d)) (q (w 0x28a2457c3811479 0x146c4e7490589c2 0xc4c18484b0923b 0x157c2a5895c9293) (w 0x10a6214849492b7 0x25224aec12f136d 0x147c2a14969879e 0x265e28e88509307))) (q (q (w 0x125c217c42f0ad1 0xa6414849c38256 0x85a4e3c43f086e 0x275a4edc1ed0366) (w 0x7b410b49d78296 0x27fe028809493d7 0x13c07a82850059 0xa1600f833281eb)) (q (w 0xc92504c05503a5 0x334090432589c6 0x22b645685009423 0x22864508a470571) (w 0x206250bc19f0e65 0x482515c0bf027e 0xba2522c55f0ac6 0x10c41e4a47852a)))) (q (q (q (w 0x2966532833294af 0xcc4530c27504cd 0x3640ca4a63866a 0x20f4533883694d3) (w 0x29c2ee47438e86 0x20dc020889c94d7 0x1d0e3a1883d14ae 0x113424788390431)) (q (w 0x27447148378f0e 0x6540d0816e907b 0x3ac10b48e3832e 0x294c21a4a5782ba) (w 0x9641234a53887e 0x29be0b7819094db 0x1c3406e80c101ca 0x29ce52c833494e3))) (q (q (w 0x148425b83cb07d5 0x29de23b899094eb 0x150429f82a10731 0x29ee098876494f3) (w 0x26ea451c71b1145 0x207c3784a7d88ee 0xf6c30686e894ff 0xb640ac4a8187b2)) (q (w 0xa2e140828a9507 0x2982542c46d14a5 0x298619a8331003e 0x2a1e538801d0e19) (w 0x2a2600e801f0809 0xffa545c0590661 0xe2c3ca4a8d8816 0x254445f4a8f878e)))))) (q (q (q (q (q (w 0x2a4e097820c9523 0x188254ac45b0a85 0xe9c45f80ad0082 0x240068872952f) (w 0xed43be47978f2e 0x2a66508818c876b 0x24d23cbc1170f2d 0x188402a8a970236)) (q (w 0x2a6e45f8041074e 0x1540cb80cd1489 0x22fc02083a70c42 0xb543cb8496948b) (w 0x19cc46b81a10432 0x2914096812f0266 0x2a6c23d819701ca 0x188402a8a970e86))) (q (q (w 0x22fc01d85bb0082 0x208c2cc4797874e 0x1e32522c4970b33 0x1e363cb878f074e) (w 0x1e3e28f84c3123d 0x11c43cbc4170925 0x10dc14c843e952f 0x2a6e2b6894a8533)) (q (w 0x2a7635d85b50d59 0xc9a54fc24f055d 0x16d433943278af2 0x11b422684369543) (w 0x2a962bd87029547 0x19f20e2c5130389 0x27c2553c5c5028a 0x242c949f18a3e)))) (q (q (q (w 0x4ec0044aa98dde 0x4ec5544aab8282 0x243084aad8282 0x243104aaf8cbe) (w 0x2ace25d88429563 0x2405880af0255 0x282c0954ab58196 0x2ade179892a9417)) (q (w 0x62255cc00d155d 0x282a55dc3df048a 0x3455a4abd9412 0x2afe1858300956b) (w 0x2b0629f831709a9 0x19dc004800d0c25 0x12cc4e687489587 0x2b1601f86128e93))) (q (q (w 0x2f2563c4730255 0x2acc33e4ac9807e 0x22ec251867c9597 0x2b12251c55d0aae) (w 0x10c06e4acd80ae 0x8143284acf8082 0x36406d86350f76 0x2b4e16283b895a3)) (q (w 0x99239fc73f0ca1 0x743dd4ad5851a 0xbbc179888a95af 0x1eec2518673003e) (w 0x65c0af88bb0cfa 0x19fc45d867d0976 0x8143288ad70362 0x1012251c1a90c6a))))) (q (q (q (q (w 0x93c338488b879e 0xf3c1ff4ad78cf2 0x3ec0d18ac295b3 0x29d45654adb8352) (w 0xf845308671049e 0x19bc2b0855d0a9e 0x19e253ac197019a 0x19fc0cb8a7515a2)) (q (w 0x1ef42f986730362 0x2b1402a807d00ae 0x6a42518043007e 0x158c2b089ec8947) (w 0x28aa4f6c2890cde 0x27b433d813f0f16 0x2b0c56d84510876 0x19dc0d181b1035a))) (q (q (w 0x11e425186810a3a 0x6a401c85b10086 0x1474560899e8f17 0x5ac4f6c1e908a2) (w 0x2b0c07e81e903a6 0x68c0d881ad0ca2 0x14743c58635040a 0x128e0d484a30d02)) (q (w 0xbfa3c5c557156d 0x216c26a4a2b8616 0xb2c35a44d389a6 0xe04305485b858a) (w 0x20c3114a7586fe 0x2a40824ac18cba 0x16bc2f8865b0596 0x153c041807d0cc6)))) (q (q (q (w 0x1842082c2010ac6 0x2062082c1050402 0x198a565c0c7089a 0x19641278acb0ea2) (w 0x364091866114c2 0x157423c8197019a 0x80432b86670ac2 0x6c4041805500ae)) (q (w 0x2b6e2518043035a 0xcdc50789ed0d51 0x23b403180750d42 0x8ac11c807f0056) (w 0x2ec2d28611046a 0xfc01c8adb016a 0x128c10081990a9e 0x2b6e0d681b10346))) (q (q (w 0x37c28f845b0a7d 0xcdc4838a0f0c9e 0x242403184d500ea 0x193431c80c70332) (w 0x27d453040638c96 0x1e2c31e84fd01bf 0x192c03186410702 0x10400b801d1176)) (q (w 0x6b40d185570a9e 0x20c404863f0362 0x80c3a3807f0bde 0x32031cadb0946) (w 0x203a22dc0830cbe 0xfc4f144fd807e 0x32c22d880d0406 0x68c251820100c6))))))) (q (q (q (q (q (q (w 0x8145604063835a 0x36402244a38c82 0x244c567478b94c2 0x17c4496865a93eb) (w 0x283e2b1854f125b 0x153c5078205125d 0x26c2e7492f8ac6 0x26c2f84a0f8bde)) (q (w 0x24bc50782050ba2 0xbc027492f866e 0x223456dc14b05ba 0x13222dc65f08b6) (w 0x116c10289e315b6 0x6ac0d0892f0946 0x9d403e87c90a9e 0x1e2c031801b0662))) (q (q (w 0x3944fa8a6101b2 0x15c19a8055032e 0x1d1c568401b901e 0x27d453080d90036) (w 0x15402b819701ca 0x694561401b901e 0x158c2ab8372809b 0x1b641a185dc88b7)) (q (w 0x1cfe3a3873e8947 0x65a497c7c30931 0x1cfc0e080d702ee 0xfc39f49f580c6) (w 0x276256dc1a715a3 0x2766031836b047e 0x86410281f1155d 0x1c4ec834b0396)))) (q (q (q (w 0x4441c7809493b3 0x81432f8aaf111a 0x10f2557c34b0396 0xa4400481090226) (w 0x2abc1b5823b047e 0x21403089d90422 0xccc25684af05ee 0x10401f801f01be)) (q (w 0x1f24031819711c6 0x2b6c4fa81a1000e 0x238e00d801d0036 0x6c47181ab15a1) (w 0x238e08582188037 0x2524ecc4490929 0x27d61c783c5053e 0x42557c2fd14c5))) (q (q (w 0x13f2568c03f0072 0x271a27ec01b0106 0x24aa4e3c4790a4a 0x80c4f1492b86fe) (w 0xcc4074adb9586 0x7c52c80de95bb 0x296640780df8082 0xc0256fc4750805)) (q (w 0x1b6a570c3091176 0x29d653a85fd070e 0xeda42ec85d0d6d 0x12ec2e24ae394ea) (w 0x153c27a4ae58b92 0xd0c2c44ae78aba 0xcd457083328b13 0x203c041801f003a))))) (q (q (q (q (w 0x29ca570c01b0106 0x130c29f4a738a46 0x2bae188839e95d3 0x9403c883f00e5) (w 0x20fe0ef8216804b 0x10fa4e3c0ff138d 0x12e44f34aed81fe 0x8ec11e839e93cf)) (q (w 0x209e53a882695df 0x86a53acaef1195 0xde44bf4af18376 0xb74171824692ff) (w 0xa6c3c2839895e7 0xf4257ac317149a 0x2bde21d84390a42 0x269257cc0fb1545))) (q (q (w 0x2bee28185050502 0x135c189823d134d 0x90417449a795f6 0x12a625483d095fb) (w 0x214257fc1e50429 0x150a428c449145e 0x1252517c53f15ea 0xdca57ac40b08de)) (q (w 0x11bc2104b018a32 0xf02581c4970936 0x5fc2814b058f86 0x91a583c4cf0a8a) (w 0x1c1334b0985ca 0x20b2585c3010666 0x1502416c3ad0e86 0xa0421141f783ee)))) (q (q (q (w 0x1c8a586c4ff01e6 0x642587c28104ea 0x11c424c4b118e92 0x6de0d581b69627) (w 0x1f9437385750e11 0x236c3b886748fcb 0x29340fc85448ee3 0x1f4628d87d091b7)) (q (w 0x190258ac1ab031d 0x18c03b4825904a 0x199c19e85d0962f 0x2c6e54f86b89633) (w 0x6c0ca81230435 0x49c41b8af68037 0x15410d819701b2 0xa44175814708e6))) (q (q (w 0xfc02180390ec6 0x91c3c2838b0036 0x70c00d86c10d12 0x173419e85a4824f) (w 0x31c08b8818906f 0x1f40cb883901b2 0x6ac299883700aa 0x51c239821b0ad2)) (q (w 0xfc021803905d6 0xcdc1e188b7078e 0x51402182ea963b 0x49c58e8219028e) (w 0xf0c45b83c70386 0x7bc5774127866e 0x2c760d0821703da 0x20da58fc1ab0a11)))))) (q (q (q (q (q (w 0x2c74555861d001a 0x8fc10b821b021e 0x4ec3dc8a74963b 0x1ee611f800d00fa) (w 0xfc3dc88370ec5 0x6c58f8b1d0342 0xf1c1e1812704fa 0x652093c1c3066e)) (q (w 0x32c0068837815e 0x86c0c3810f1556 0x6ac40f8505042e 0xce419e85de963b) (w 0x17a419d86e49643 0x6c3644b219642 0x1afc1a185da9647 0x2c84591801b164b))) (q (q (w 0x70c19b8127163a 0x49e0d3821a8037 0x6e00d8b1d8282 0x6bc338833d0cfd) (w 0x2c9e067819509fa 0x19ba594c54d1589 0x36433c8acf153e 0x19d41e382bd1652)) (q (w 0xcdc27e86710676 0x255a27ec5630ac2 0xf1c45b83c304fa 0x2b3656683309653) (w 0x19d42828b290a11 0x19c419e833b0cfe 0x174c59384fd159a 0xcdc00d86770cda)))) (q (q (q (w 0x1640b7401b8402 0x2b360be84ab09fb 0xbaa593c24f07d1 0x1b22595c23d0482) (w 0x2c02590cb21164a 0xcec3554b258702 0x5f40c74b2d8bb2 0xcc45668190965f)) (q (w 0x2cce40787629663 0x1b8a59ac0570661 0x85259bc5e70676 0x264259cc13b03e6) (w 0xcf425e4b3b88f2 0x91c13e8b1f0c9a 0xcdc48488b7078e 0x165225ec6450c72))) (q (q (w 0x193431e862d1662 0x12f432083430676 0xcdc00d873f0b9e 0x6e102854f0386) (w 0x43c0c280ed13c5 0x2c5c03c82170436 0x12f603183370e7e 0xe405782350055)) (q (w 0x18c58b807900a6 0x6540c880cf01ae 0x70c25e8063066e 0x1daa00dc01b040a) (w 0x1662029c23b120e 0x12f628485030626 0x271a2ccc51b15d1 0x18b604180b50086))))) (q (q (q (q (w 0x9141ed83670a01 0x15a231cc23f07be 0x22341e34ae988fa 0x1f0c579815c962f) (w 0x1e3618f878c9663 0x2afa2c2c5850e85 0xf6c4d24abf80ae 0xbc629082f0934b)) (q (w 0x26a2221c46b0885 0x11e43e549a98a3e 0x25a629089688f97 0x16024e4c46f1391) (w 0x8ac44f45818452 0x2cf62b889b6913f 0x3424cfc51d133d 0x11dc4b940d188de))) (q (q (w 0x2cfe236899092e7 0x2a5a455c00d1155 0x15ac1d742d385a6 0xc961d38324875f) (w 0x21424ecc46d13b1 0x8ac31448518a3a 0x25ae288896a8c53 0x24fa525c3a91495)) (q (w 0x138c481493f847e 0x12263a18488952f 0x129a193c3a5064d 0x3144f644a78af2) (w 0x2d0600588de93db 0x277a40ac8151355 0x1c38949ab848a 0x1fae23687ea8e27)))) (q (q (q (w 0x2bea4efc3db1651 0x2840704afb903e 0x2b2e05f8aca81c3 0x9246dc0c711b5) (w 0x15ac47940258182 0x27f62b589fc91e7 0xafa502c5791409 0x15c429642bf8a42)) (q (w 0x250623689409653 0x274a19fc235067d 0xe841dc49d38aea 0x71610081c49687) (w 0x284a5a2c4730ad1 0xeac1914a138aee 0x1cce1018732968f 0x4da3c5c01d0f15))) (q (q (w 0x15dc42341378abe 0xec610083b0908f 0xeda212c46f0849 0xa4421a4b498742) (w 0x22ae06588aa9697 0x21f254bc3a7152d 0xe94253487d86a2 0x22be1d088ae894f)) (q (w 0x2b2a4aec57112b9 0x1c0124acb88da 0x23ce28788f2804b 0xafa1d2c3a51409) (w 0x15bc0e842bf88ea 0xcfe11d833e83a3 0x274a4dbc57d136d 0xe9c48149d3814e)))))))) (q (q (q (q (q (q (q (w 0x14d623a8534874f 0x1cca481c4dd1425 0x152c09b47338af6 0xec62be83b0826f) (w 0x2ae2212c57d0849 0x13642594a058cbe 0x35c38644d9939a 0x255623089549427)) (q (w 0xf6c08b8ab513c5 0x190255cc499092e 0xa042d683c7058a 0x45c24d8b0301ea) (w 0x11c44f1863b022a 0x69c0d58ab908e6 0x86c10c88a900c6 0x19325a6c2bd040a))) (q (q (w 0x153c0cc81ab09ee 0xb142e44b4f8aba 0x68455a4b518d76 0x3c3094b53834e) (w 0x2d5e44983c696ab 0x16c25acc1db075d 0x10c33782c50072 0x11cc15e89c296b7)) (q (w 0x270e5a681c30e7e 0x33c2108823078d 0x2d6c33a89c301b2 0x70c39f8473057a) (w 0x22aa4e1c201169a 0x6540c880cf1402 0x281a5adc47311de 0x2d340e1873f08e6)))) (q (q (q (w 0x2d6c226804c940f 0x281c4e18419092e 0x19dc39f8473158a 0x8040e182bd169a) (w 0x10640268b5a9387 0x125c22684990cee 0x12fc5ad404d88e6 0x19dc00d855d0a9e)) (q (w 0x19fc2398499080e 0x8040e1873f009a 0x3cc2178494809b 0x65c07d81771586) (w 0x11cc100812b032a 0xeca217c1c30e7e 0xc8a25fc5630a9e 0x19c400d85630aba))) (q (q (w 0x19ba503c20115c2 0x281c1278b4d8086 0x2b8433885691006 0x1cfc06c867908e6) (w 0xa42503c2010386 0x2bdc0218b5b852a 0x23bc561844d01f6 0x10bc06c80cf140e)) (q (w 0x70c39f84730402 0x70c39f8ac5009a 0xf745a5404d8402 0xbcc25f86e2885f) (w 0x281e2b1855706e6 0xeea2adc1a70ab5 0x153c10d8063141e 0x1344e1801b0ac6))))) (q (q (q (q (w 0x862507c641040a 0x372321c21b0c86 0x12525aec16f000e 0x1325afc3db07ba) (w 0x6ac10d4b619152 0x289406c842116c7 0x42c08b812b092a 0x1345af8b61156a)) (q (w 0x1aec12786fc8843 0x134210821896c3 0x2362210c04d024e 0x6ac55c88bd05c2) (w 0x22a40318ae1034e 0x8142a7821b0432 0x190c5078421009a 0x108602682050842))) (q (q (w 0x18f2026c21b0099 0x18ec0268ae1153e 0x11bc23984710c8e 0x8142b185610842) (w 0x99c199404d9386 0x364067881884cf 0x2a7c338442188e6 0x2bea321cae10cf2)) (q (w 0x15c25b49c381b2 0x5b405d8ac2941f 0x190a55ccb5502ca 0x15840cb819101b2) (w 0xe42d882c70ac6 0x70c39f80430cde 0x13433d80550402 0x8040e1873f158a)))) (q (q (q (w 0x2ba5aacb630c87 0x270c0ca4b658196 0x23d616188f496cf 0x108a5b4c09b0be5) (w 0x16aa146c3ff051a 0x1d4a211cb53007e 0x6c5b5c55d0a9e 0x4ac471864296db)) (q (w 0x238c2a6842291c7 0x166a211c1950c86 0x11e421148e3807e 0x1dee00d877a8847) (w 0x1c225b7c8ef0019 0x190a5b8c6fd0812 0x18642e64b738436 0x2dd62cd85910b4a))) (q (q (w 0x8e41758369078d 0x188c05788bd046a 0x2dd65678b750072 0xf141e3853315d5) (w 0x2bae3dc88bd05d6 0x1b7c35f8b270d5d 0x15a457586e10e36 0x3342b0855d0432)) (q (w 0x2b845ba807d159e 0x3640cc80630342 0x2d5432180cf01ae 0x2dcc01c8129009a) (w 0x2a7c3624aeb8846 0x2a7e2b185610d6a 0x2a7c5b58b1b1645 0x6c0e185630ac2)))))) (q (q (q (q (q (w 0x3640cc8ae1159e 0x1345aa8643019e 0x281a54fc42316e6 0x1b4c30183810a42) (w 0x6c2b48a9f0d86 0x2dd403e8aeb075a 0x3640cc806315c2 0x1345aa80cf01ae)) (q (w 0x4a62118b730252 0x1ae416380390b8d 0x1ec1e24a078e02 0x1ee00787b9117a) (w 0xb143dcc0390b85 0x1bac35a807b0dc2 0x2dd45b58a9f857a 0x6840cc80d70036))) (q (q (w 0x33c5678a0715c2 0x4a4211821b01b2 0x281e0268b550c86 0x1acc03d82c30dbd) (w 0x2dd45038a9f0dd2 0x6845708acf00c6 0x4a415e821b0332 0x33c3218b55009a)) (q (w 0x1ee21180d901ae 0x90418582eb0781 0x2db43244129847a 0x2d5403d864d009a) (w 0x12243214423840a 0x1ec1028527009a 0x1ec4493864a809b 0x22f446c88cb06f2)))) (q (q (q (w 0x8640318ae103aa 0x108c323804d0436 0x1ec32686430a9e 0x156a026c20516aa) (w 0x193c10d821903e6 0x81403d8643009a 0x12fa026c64312f6 0x156c10b407b8036)) (q (w 0x5440a586270847 0xb2c2d684bf8912 0x12fa2d6c3ad0902 0x156c46844bf875a) (w 0x13410086350902 0xc6c0304643840a 0x24e404a89ff00c6 0x151431f83810bde))) (q (q (w 0x444089848906f2 0x12fc32180c5021e 0x1341d685ad00f6 0x120410282010c6a) (w 0x157449380b680f7 0x6ac32681990036 0x81410086350a9e 0x146c453853e816f)) (q (w 0x19340cc801b0aba 0x18d42a782170356 0x14fa18dc2050402 0x193c18d84d50a3a) (w 0x44c10b81ab016e 0x18d402680c5021e 0x1ec32089090402 0x189a05bc2050a9e))))) (q (q (q (q (w 0x18d410b804d1192 0x193218dc2050402 0x192c50d8503075e 0x7542a78909124e) (w 0x156c18d864f042e 0x12fe10282010c6a 0x236411b88c91661 0x12fc1bc83c51196)) (q (w 0x190448480b70ab6 0x18d4026854f00f6 0x101c10286450402 0x2de241821680f7) (w 0x5340a989e30ab6 0x18d403d8649097f 0x1ee102804d0402 0x85c087831b03fd))) (q (q (w 0x80431a81c3009a 0x6c5a7431b840a 0x135610282010c6a 0xc6a2d6c40b0a05) (w 0x8141008635016e 0x85a18dc07b09aa 0xc6c02689eb0a72 0x135410282010c6a)) (q (w 0x12fc026407b80f6 0xc6e10282010c6a 0x13205bc1a1016d 0x23144f144bf9192) (w 0x80431a80b7097e 0x135205bc205009a 0x2dc0d5864d0812 0x1ec32382010c6a)))) (q (q (q (w 0x1ee102831b0c92 0x2de0ca80d7015d 0x8162de82c70d5d 0xc6e281817d0321) (w 0x59426389c3031d 0x10dc14c845c897f 0x1be4204870488bb 0x2aac006859089ab)) (q (w 0x68429cc1410276 0x32313c6e90cf2 0x342d246438342 0x6ac322c6f10012) (w 0x229e075813b0342 0x23161008ac500f5 0x1292468cad50809 0x15742ab85691006))) (q (q (w 0x5b433e815f0ce2 0x10c46883cb032e 0x13403d81250402 0x236657088c5000e) (w 0x10dc401c803168d 0x236431383d1049e 0x2b84338801b0aba 0x65c0b681130212)) (q (w 0x69456180430cde 0x134462812501d6 0x19fc091820100f6 0x1ec0268201114e) (w 0x8045a6807a824b 0x298c56689c2918b 0x70c0c8819501ae 0x15a246cc48100f6))))))) (q (q (q (q (q (q (w 0x19c412784791006 0xf8446282a511b2 0x80403d801b0aba 0x6c53486788037) (w 0x80433f807b0402 0x2c2d2401b824a 0x200e3788b6f016e 0x231600587c90ec5)) (q (w 0xde41c083c50c45 0x168c46282f308b6 0xbac25f89eb0b26 0x8dc02180cb0c42) (w 0x2dbc05b800b046a 0x4942408803103e 0x6c0a0813b028a 0x1afa00dc04d00f6))) (q (q (w 0x22aa092c6cd064a 0x3640cb83ff07b2 0x101c204862708fa 0x6c10081990ef6) (w 0x13403d81410276 0x12fe091819488b7 0x116e026807b08b6 0x13422d81a1097d)) (q (w 0x12fc026445b80f6 0x36433c44bf80f6 0x1dec0bb8409032e 0x66403180eb0382) (w 0x134100845b097e 0x6e00d84e700f6 0x116e36384bb0d95 0x8ca25fc6430329)))) (q (q (q (w 0x2b840c842338a36 0x48c0b181968c87 0x50c09f8ac3158a 0x13403d801b0cf6) (w 0x123c21a42018402 0x48c25f859a891f 0x1bac0a0813b007e 0x93c1d34123828e)) (q (w 0x1ec0918200874f 0x85a00dc01b009a 0x3ec563404d8342 0x48e0a681b680f7) (w 0x74a0dbc385075d 0x115c2a142018a46 0x115c269819a897f 0x200e1c7888c8ef7))) (q (q (w 0x23661ec847916a5 0x1bc437784bb0de9 0x1dd425d8aa89213 0x2424004800d0b4a) (w 0x2400680b49213 0x584455497b87b2 0x286e00680ae940f 0xc3426b4a9f8196)) (q (w 0x171416386b689af 0x1c0c25d86fe9557 0x18241c286d8959f 0x248411382ba95ab) (w 0x158c2a789fa9243 0x2bae06a83d093f7 0x26d621d89b50879 0x642100c16b0401))))) (q (q (q (q (w 0x2c8e0698b1b940e 0x14fa593cb21076d 0x149421b4b318a3e 0x2d3e2698b30969b) (w 0x78407e820113d9 0x2d4e00e819493db 0x2d5622e8113086d 0x14b25b5c33d1365)) (q (w 0x2c7a4f3c37313ce 0x2db620c850b8a16 0x14225b9c339076d 0x104c5bac503091a) (w 0x3b403c4b778376 0x159c01b4b798436 0x6940d7897a806f 0x2df61a683c696f7))) (q (q (w 0x242f0800d0b99 0x240584b7f8bc2 0x25ec26c4b81801a 0x186a5c1c1ab034e) (w 0x2e16358800d0012 0x18ca0e4c01b0391 0x21325c3c0130036 0x147c0e9484d8a3a)) (q (w 0x2136236884c9713 0x34004897b0162 0x7cc06584e714fe 0x140a5c5c21703de) (w 0x54c5784b8d8986 0xf225c5cb8b171f 0x7945c44b918f0a 0x2e2e0d58b8a9713)))) (q (q (q (w 0x18825c9cb5f1569 0x2e562d186230702 0x2e5e00680090c45 0x2e662d1809f0021) (w 0x2e6e04f809b0b4d 0x47a018c0310129 0x1b745cb4b9d8036 0x340048590972f)) (q (w 0x7bc10b4b9f8dd2 0x2aa60068aa89743 0x2c4a1ffc46f07fd 0x6c54d4b1385b2) (w 0x71e00d81c69537 0x8025d1c1310411 0x6c2b24ba581fa 0x14144ef8508974f))) (q (q (w 0x1d0c2b24ba986c2 0x9fc025802a9757 0xf7c1ed85008097 0x21ac385867a975b) (w 0x111c552820890d7 0x2ec6075815a975f 0x2ece2bd85770e01 0x17ec1c78689120d)) (q (w 0x20525dac34f0d82 0x2056116822b0472 0x8622c2c5850ad1 0x119c1574bb78296) (w 0x31444b4bb9849e 0x91c13a83c6912f 0x1b0434487c31016 0x4d609a85a09777)))))) (q (q (q (q (q (w 0x1686363881b0ffd 0x1b2a3ffc37f0d79 0x2043b14bbd967a 0x2f060cc8208977f) (w 0x23425e1c1990e65 0x13ac10548d19512 0x13ac2a8852c89d7 0x2f1600e88ba89d7)) (q (w 0x2cf2409c8130ac9 0x118454d4bc7825a 0x2f2e1b085049793 0x15c45e6c01b0415) (w 0x144c5d34bcf83b2 0x9a411e8bba97a3 0x2eaa5ddc2d50d12 0xe2c5794bd38036))) (q (q (w 0x2f5e1e38bd58786 0x2ca25ecc9e1120e 0x1f42fd4bdb86fe 0x2f762dc8763013a) (w 0x15a25efc039007e 0x273417f4be188f2 0x14845f04be3896e 0x27564ea87c297cb)) (q (w 0x18725f3c1f10c39 0x86410d81f10372 0x4ec30e4be993b6 0x2fa65f489db0282) (w 0x14125f3c1ed17cd 0x13d25f5c4c7036a 0x6d44f54bed9642 0x2fc60ed81c697df)))) (q (q (q (w 0xbd635f857d05e9 0x1af25f9c40f13b1 0x644204bf58a32 0x5fc0c2807700e6) (w 0x2fde2be820c9083 0x1b0a5fcc30b0731 0x145c5d34bfb88c2 0x2ffe20b892e97fb)) (q (w 0x1d8a4eec9dd02cd 0x300e01f8c0180fa 0x2bca602c3150129 0x301e1e183c506b2) (w 0x302628d84c30a81 0x1502605c8bf1025 0x145c3634c0d8a3a 0x30460f9861c981f))) (q (q (w 0x2cf2609c4690ac9 0x1ffc1d84c158262 0x119423486c50d86 0x6c1b647ff88be) (w 0x305e0ec857106db 0x1f8c57a846f0979 0x1b0c34486c10d8a 0x16e40198c00897b)) (q (w 0x2840548c198bf6 0x1ffe31e87ff1837 0x21b422582df1391 0x1b0436287e30a12) (w 0xf1a3f1c3e10d12 0x11b4173895f148a 0x4c409786c50b72 0x291634486c1025a))))) (q (q (q (q (w 0x125c41182a1048d 0xa8c07a849a983b 0xf1444983610542 0x1b142dc82e7078e) (w 0x1b040968131025e 0x14840b840f58d12 0x1b0c29089ce82e3 0x307e23284690d8a)) (q (w 0x224a610c4651535 0x308e1e283c7071e 0x125a608c1ef1821 0xb9c612c44908da) (w 0x4c409786c50b72 0xb9c1e24c27825a 0x30761888c1c9853 0x1262615c14d0d89))) (q (q (w 0x7540e34c2d85aa 0x221413e8784985f 0x151426780609863 0x27d414f829d13fe) (w 0xf0c449836106ae 0x75c2fd83911846 0x27fe34486c103aa 0x20ba4e0c44f1381)) (q (w 0x6c60185fb0142 0x2f4a601c6590d7e 0x196428986bf0afa 0x30ce493874097a7) (w 0x300c31e8c1f17a6 0xdfc1d74bd38d96 0x76436386bd1807 0x1b2c5e986590d7e)))) (q (q (q (w 0x15f45d34bd38d92 0x6440af81c6983f 0x196436581d90a26 0x300a5e9cbd30332) (w 0x6bc30e4c0383b2 0x44c21d4c35834a 0x11643ad4c378212 0x2c2222cc4970932)) (q (w 0x2c2622c875b85be 0x76435f857d06d9 0x6421b6c6590d96 0x15f44ac4c3982ca) (w 0xdfc4db812d13ee 0x1afc2be87430d7a 0x196436581d90a26 0xcc3b1495988da))) (q (q (w 0x16e40d889ef13ef 0x256405380a90bb6 0x2da4accbd30d7e 0x1a24105819913de) (w 0x19640ec857d0036 0x18f261dc6cb0d7e 0x196461d8c3d982a 0x25664ac86c50d96)) (q (w 0x64261dc0390b71 0x29c2ed81b10f36 0x144c35f801b12b2 0x2f4c32c86cb03b2) (w 0x1b2c0ec82f48f37 0x10c52342f58cb2 0x2bd424b8a2515ee 0x256607d844d0072))))))))) (q (q (q (q (q (q (q (q (w 0x33c30e8b6f1591 0xbd44ac8c35032a 0x18f45e986890d82 0x6544cd89c292b3) (w 0x15f435e837f06da 0x196436581d90d7e 0x18f43cd86c717a6 0x2414361495992b2)) (q (w 0xbd617a86709337 0xdb425e84691209 0x15f43a1801b05ea 0x1b1c5e986590d7e) (w 0x29ec33889590f36 0x1b2c0ec86bf0afa 0xbd633889590cb2 0x15f41b6c01b1209))) (q (q (w 0x6c23e899a897b 0x1b1c35f857d0e86 0x12f4361495988be 0x1afc3a186c508de) (w 0x18f460a845f0d8e 0x1b2c32c82f512b2 0x266a17ac6710f36 0x15f43a1801b0fc6)) (q (w 0x6c435f86c70cb2 0x2bec0be89a6897b 0x256600d81208fc7 0x18f43ff84bd0262) (w 0x6c40ca80cd0072 0x29c05485db0b72 0x1b2c5e9879b05ea 0x1afc3a186710cb2)))) (q (q (q (w 0x15f43b2865885eb 0x1e6e0bf853e897b 0x1e6a210c421158d 0x136c514479b8306) (w 0x2fd42b247ff8d8e 0x266e3a086590036 0xbd2514c4db0d8d 0xa0425a4a479322)) (q (w 0x293225ac58f171a 0x163c5c68c090502 0x241648286c694f7 0x8ca494c0f31251) (w 0x2b261e7823382ca 0x2f4e3a08bf5183d 0x13cc27b830507ad 0x10341728498860b))) (q (q (w 0xf5e53d890485cb 0x126623a845f17a5 0x17ec107819907ad 0x126425e81d503ae) (w 0x18f436286c30262 0x1b0423c846d08ea 0x15f432c801b0d12 0xcdc19343d788be)) (q (w 0x12f61bc84a68933 0x19c435f874307ad 0x1afc60d8a4705ea 0x241c3b042f58ce2) (w 0x19c47f819f0bb6 0x6c34486c105aa 0x19c432c81d905ea 0x241600d872887af))))) (q (q (q (q (w 0x291e0bc817f031d 0x144c00d83d71025 0x19c432c86cb0ae2 0xebc4bf89b287af) (w 0xf5c39486c49027 0x1b2c2b885130036 0x1d0436186710cb2 0x66453443d78d92)) (q (w 0x2f4e00d897f8416 0xf5c5fac1d90ae2 0xf5e33886590d96 0x18f41eb8043117d) (w 0x304e3a08c1287af 0x8324fec9fd0bf5 0xbd400d8571148a 0x1b2c338865903b2))) (q (q (w 0x2eea1ebc3d7148b 0xb540338497085a 0x6c1878c0b0d12 0x206c36585710a26) (w 0x253c5de812d0d86 0x2fd432c867105ea 0x2eee33886590d96 0x1b1459e81391875)) (q (w 0x19c432c86cb1776 0x2eec522863c9777 0x18f407a8b3c948b 0x112422782ea9777) (w 0x1e0c1e288cb17b2 0x17ec2ed83910a86 0x83c0ea81d7033e 0x6c34486c10eca)))) (q (q (q (w 0x29123c1c51d0aee 0x309c3c149919322 0x29163a08c0a8f07 0x2eea5dec0cf0329) (w 0x224c5ea4bbb88e6 0xf0a5eac9e11846 0x30f25fac2dd1126 0xbd45dd86c508f2)) (q (w 0x19c432c86cb1322 0x2fd41e243d787ae 0x11f423f8a449777 0x15dc35e85190036) (w 0x1e0c364447f8d92 0xbd4338847f0c7a 0x11fe32c83d71322 0x1e123c1c46d1321))) (q (q (w 0x29164428bbb05c6 0x1b144ff857b0ec9 0x19c432c847f0f06 0x18f21ebc3d705ea) (w 0xf5c23f847901ea 0x3d64c882f50ce2 0xf5e1d7894f0d8d 0x196436581d90d92)) (q (w 0xbd416a83c506f2 0x2724490447f8ce2 0x11fc44982a1052e 0x1b043b082d5078a) (w 0x176a23fc2f50d12 0x16e41ac87658146 0x1b0461483c302ce 0x7641eb47838d12)))))) (q (q (q (q (q (w 0x1b0a1ebc6710cb2 0x19642b8801b0b42 0x102c3f588c28b43 0x1a24360894f0b42) (w 0x11ac17a87830d96 0x19c407a8bdf0c7a 0x308a23fc47f0d56 0x1b222d0c38b0f86)) (q (w 0x1e0c1bc83d708fe 0x19c436580f505ea 0x2643af85da88ff 0xe443c285fb05c2) (w 0x11fc34486c10f06 0x11fe07a82f50ce2 0xbfc3b18a270e25 0x176c2fd835900fa))) (q (q (w 0xf0c36080a3013a 0x1aae33882f501ea 0x16e460382930bb5 0x1b04364899b0d56) (w 0x1b2c2bd86590d12 0x3d45ef863d08ca 0x11fc362867105ea 0xd843b285b88527)) (q (w 0xf0c34486c11776 0xbd407a82930d57 0x2f7c31e81310ce2 0x11fc36280f50ce2) (w 0xf5e1bc83d68527 0x308a3b2c1b11751 0x16e42fd838b15e6 0x1d942ed80a30132)))) (q (q (q (w 0x1b223c1c6890d82 0x19c4149878307ae 0xa4e36580f505ea 0x1b24232862f0ffd) (w 0x6c5ef86ab0c7a 0x15ec07a82f50cb2 0xa4c338847f0d8a 0x11fe171875e87af)) (q (w 0x26404e85db0b72 0xf5c1c887850bf6 0x19c434486c10526 0x2f72149c0f505ea) (w 0xa4c45f80410076 0x30ba149c0f50ce2 0x1af40af89f50a32 0x745a9819700de))) (q (q (w 0xb3404e80450bf6 0x1b0460389070b72 0xf0c1e286590d12 0x19c417a80f517be) (w 0x28c04c8c1887af 0x3d433883d70bb6 0x91c13f807487af 0xe2c1c7808f078e)) (q (w 0x1a2436085fb176a 0x15dc5d186c4811f 0x6c443b86c908de 0x1c056854d0332) (w 0x23c04381d7010a 0x196400d8bdf0c7a 0x19c417a80f50526 0x1b140988446810f))))) (q (q (q (q (w 0x67c23c846d0c7a 0x1b2c5798c230d92 0x16e42fd83910716 0x21c2ed80a30132) (w 0x196434486c107ae 0x3d4338829305ea 0x304420818c810f 0x2edc30e408f82f2)) (q (w 0x21c0d081a717ce 0x86c0a88be681eb 0x3d604380f5042e 0x2eda13fc1ab0321) (w 0x6840d3861d1822 0x5446084293810e 0x21c14982170436 0xbd655086808527))) (q (q (w 0x1c121ebc50f0dad 0x1882355c4df09c6 0x209c1db47838b6a 0x21062078b128fff) (w 0x14b2490c51113cd 0xf5a296c37f0a22 0x12e459443d78a22 0x45c0878af49323)) (q (w 0x1c1c28a86da9337 0x16dc16185c293cf 0xf5c4f3485b90b6 0x11ac23486b287af) (w 0x27ee1c389fa93cf 0x1ab24ffc33b0ba5 0xedc1dd837f058a 0x174c10185ce9543)))) (q (q (q (w 0x2e060658b809653 0x2e8e1ef83dd1661 0x2aa25d4c4c30311 0x216c1dd4aa98dde) (w 0x11ac23286b4976b 0x24057818e9777 0x2f761cc879c831f 0x190633a82030c81)) (q (w 0x202640482030c25 0x1b525a1c37f1685 0x16ea5efc70306fe 0x12fa5fac5c906fe) (w 0x144c36d44bf83f2 0x306606a81949817 0x6524e2c9c50bf9 0x3344474aeb95d6))) (q (q (w 0x142260dc121041e 0x89c1fe4c1f8816 0xe043034c27845a 0x30d619c85b4985f) (w 0x4261dc3d70ac9 0x198a61ec009001a 0x1740394c3f9296 0x63e455818e80bb)) (q (w 0x302a620c0e70329 0x136c35b4c0b8a32 0x31160f48ba49887 0x311e22881f90b31) (w 0x1b32420c1551081 0x246c36f4c498a32 0x28405485a89897 0x164c3eb8762989b))))))) (q (q (q (q (q (q (w 0x28a43644c4f8f8a 0xc6403a46ab8d56 0x259436a4a298622 0x2400685a298a3) (w 0x1b0c27186f898a7 0x80c106481b9036 0x315e22589c898ab 0x3166004800d0b35)) (q (w 0x2bea62dc0a10bf1 0x131c2d644a98952 0x317e14b854298bb 0x1e20c7cb6f031d) (w 0x131c2814c419882 0x318628a8672898f 0x1592192c3250ce5 0x11544e44c638e7e))) (q (q (w 0x21b44258c5698cb 0x6c4205850906b6 0x315e08b849486b7 0x2e02633c5170ca1) (w 0x31ae0778c698212 0x2f8a636c1f30ef5 0x199a637c8ab001a 0x21fe330866310fe)) (q (w 0x31c60f981ef12f5 0x1c0a639c8ab17c5 0x63a63ac5790ade 0x3140ae418f8196) (w 0x302c3b74c778182 0x1c1a605c5650edf 0x199263cc5170a26 0x31e663c86690a1e)))) (q (q (q (w 0x2eda63dc4650b35 0x29c33d4c7d83c2 0x14643324c7f8bca 0x145c36b4c818a2a) (w 0x1742640cc810cb6 0x179a641c5dd0a32 0x31ca642c5dd0a2a 0x2ac2639c00d12f6)) (q (w 0x1bac62c4ab1801a 0x321e355856498b3 0x32262ec83430d71 0x169a558c6d11561) (w 0x322416285c70686 0x2e22644c3b70772 0x2e8c645ca071702 0x176c05285b8991b))) (q (q (w 0x30f62df8c3c991f 0x2e6c2e580a50b51 0x2dfc04d8c529737 0x324e0f98bb69923) (w 0x5c60b8810d05e1 0xbc62f583430e11 0xeec1db837f16a1 0x2fd42608bde96a3)) (q (w 0x32241bf82f097bf 0x17ac19d86ca992b 0x52c0ab8c58992f 0x2d4664a8b509933) (w 0xeba64ac4df0c39 0x5445784c9b904e 0x3bc20a850a95e3 0x10560d380c101c6))))) (q (q (q (q (w 0x2c9a64ec4a70da9 0x69c3b44b27904e 0x1b2c27286fc8ed3 0x328619d85e2993f) (w 0x17e20c5c18b0519 0x17aa651c5d90136 0x2fd405285dd06fe 0xeb4590885b0766)) (q (w 0x329e4798aa8994b 0x32a62f2809b0c09 0x32445bf809b0c01 0x32ae53f88aa9923) (w 0x1f42109c14b0425 0x10741b347d19156 0xd9e5c6858f1292 0x27e24a4c0c518d9))) (q (q (w 0xf44636c46d0892 0x252628e89cf1292 0x1bf25d2c1e11749 0x26ea47ec6d311fa) (w 0x146c1b34cad88ea 0xcd40108a6286cf 0x128c5504caf832a 0x32245a88bf50db6)) (q (w 0x6844558b829543 0x32c60f8821296a3 0x32c410b81ed16c9 0x198426e866696cb) (w 0x2e0e0d08b829967 0x329e3188ca70c89 0x32d626d84dd0df1 0x142a65bc4e10e09)))) (q (q (q (w 0x171265cc1ab0636 0xcd265dc6b7058a 0xb7c074824705f2 0x342268497092a) (w 0x68406d82e5015e 0x11b40ab8b5f0f92 0x1b0c22d89b285cb 0x116e3648b210d8a)) (q (w 0x32f638188f30dfd 0x32fe35b88f30d75 0x2cca660ccb50ac9 0x29c2661c70d01b6) (w 0x33164ce870d0042 0x6ac40f81231635 0x32d465b86fa8247 0x32d665f86b89637))) (q (q (w 0x159265bccbd0e01 0x69c60c4cbd9636 0x69c0608b6c997f 0x32d41618cb696db) (w 0x32de26d8700996b 0x1ada621cc430d71 0x21e2663c6b309c2 0x286a664c8ab0012)) (q (w 0x65250dc0cb0012 0xdaa1f8cb8d07e2 0xcd413a83f50206 0x7cc4df4ccb8662) (w 0x195c28c86ac937f 0xcd413a836a999b 0x134c4df42758662 0x134e28e81f308a2)))))) (q (q (q (q (q (w 0x8cc5c081a704d9 0x8045d18ba50862 0x38c503423383ca 0x2e8c57f8191032a) (w 0x69c664443183ca 0x332626e83a495ff 0x48a0c5c18b0e91 0x7c462c474996da)) (q (w 0x2bc58a4b6d93b6 0x22ac667c009001a 0x33464ed81f10196 0x14a2669c11302b9) (w 0x334410b4cd5830e 0x31e42b24cd1903e 0x33662058b1e99af 0x31de63b81870c49))) (q (q (w 0x159409083e3055d 0x220266dc13308d2 0x276c2858cd101de 0x207c4d3819499bb) (w 0x337e26e894a934f 0x86a670c02101b9 0x30e40ff48c99192 0x338e10b88c71873)) (q (w 0x2d760c88b5d0329 0x314a672c15118a5 0x7841094c538c02 0x77c0f08ce48427) (w 0x339630082170436 0x2e6c673c3ad164d 0x33ae26e86e899d3 0x33b60ca8b5301b9)))) (q (q (q (w 0x29be03e89eb14dd 0x2c9c65cc40b1971 0x1644694b27875a 0x97448983330612) (w 0x2e6c59381911912 0x273c65c8a6f104e 0x2d72469c3ad12c6 0x29be4f5821b02a6)) (q (w 0x46c537884919d9 0x335a424c8d312c6 0xb2c30248d39636 0x32941dd4a6f8b52) (w 0x21244d64b2790b6 0x139436248498236 0xcec32c4c898dee 0x24f45374ca58ba2))) (q (q (w 0xe743814a6f8776 0x2c841ceca6f0b92 0x140a65ccb9b075a 0x20da63bc50b18ee) (w 0x2e6c1ce4ced96a6 0x33be3e48cec873b 0x27bc6764cf180fa 0x27ac0a880ca99e7)) (q (w 0x33d66588cf30436 0x85c10d814b1871 0x33de4248c3999ea 0x33e641b80db0329) (w 0x32c457889eb0195 0x30645b2840095e3 0x26cc2788591080e 0xcec57885a50976))))) (q (q (q (q (w 0x20dc07a822709c6 0x166c05a859319e2 0x173403e803306ea 0x2124019807d0eea) (w 0x120c0ff40f599ee 0xeba578c21b0296 0x6dc32d4cb1870e 0x2bc410b4cf78be2)) (q (w 0x328a07ac84901ea 0x21261db8ca9074a 0x2bc666880e31101 0x32a603c8c410055) (w 0x14a44408af10eed 0x8d411c8ca906ca 0x2d4c41b8165101e 0x2bc64f78191032a))) (q (q (w 0x8d411c836500ed 0x20dc678816f02f6 0x337403e819116a6 0x86c047877682f7) (w 0xd96578817b042e 0x1dde4f78cf50109 0x1dd42d1815f17e1 0x31e405681910c22)) (q (w 0xd94019877702f6 0x1e0a07ac3ad01ea 0x443ba8343014a 0x6ac0d485cd0b4a) (w 0x2c9a0bdc07d01ea 0x6a41d68b2112c6 0x3d40bd80410356 0x7c450c82188eef)))) (q (q (q (w 0x8ec11f83970012 0x290417b836b00c2 0x6841d687770666 0x1f40d381ab0352) (w 0x5ee07a817b003e 0x10020c5c3cf0315 0x315c10c4401895e 0x1c02244af829a)) (q (w 0x339c0428a670eef 0x5ec5cd81ab0236 0x203a3c1c0f50352 0x153250cc04514ce) (w 0x212578c00701ba 0x69c3c18af102f6 0x62a0bdc11b01ea 0x69c4b1852108ea))) (q (q (w 0x18420c5c0f50356 0x1d044b18717174e 0x1dbc0c58af115ba 0x6ac08d817b0066) (w 0x23ca0bdc0f5034e 0x169430887750036 0x1624333418b8b26 0x6c2e886690cca)) (q (w 0x1e0e1778b008b13 0x10123f7c1f10fdd 0x2ac454b8249015e 0x1f43898b210c3a) (w 0x2c9e4bd8aa90196 0x1fbc593831f1985 0x6ac0d481a100fa 0x33a2593c46f034e)))))))) (q (q (q (q (q (q (q (w 0x2c9c07a81a90356 0x1c4c50c80f5075a 0x62a5f8c11b02f6 0x31ee03e8c5798f6) (w 0x28645908bf1073a 0x6a41d6811b0e26 0xe760bd80f50356 0xe745f8caf1150d)) (q (w 0x5ec07a81a70236 0x11ac6518a9c873b 0x2a761d68b21190e 0x2b74172c2e50a99) (w 0x2c9c01d8589153a 0x6ac0d48199075a 0x5ec63c80f5034e 0x11a42c84a9d873a))) (q (q (w 0x2c9e019807d0316 0x206422f8af10315 0x2c9c41c80c7022e 0x46c1ea8157153a) (w 0x5ec07a81a70356 0x31ea54ec39d0066 0xec4244b278066 0x2c9c2c48c79104e)) (q (w 0x2c840cc839d153a 0x6ac35581a9075a 0xeca424c17b01ea 0xcc45dd8337196a) (w 0x209c5f8805714ce 0x2c9c2c4884915ba 0x69c0bd839d153a 0x3d40cc81a90356)))) (q (q (q (w 0x26ea07ac3ad0236 0x5c025417b88da 0xc76291831c8097 0x24ca1cec11b10d5) (w 0x11d40b843b388de 0x16260a88c9882e3 0x25aa424c51d137d 0x1ba429c486b8036)) (q (w 0x247e291891e8a73 0x2ee23aec47d0eb9 0xe8459243ab8756 0x134e06284d28743) (w 0x19a499c2431281 0x69418d4067846e 0x14e11a80528637 0x2dda418c4df1061))) (q (q (w 0x6e45bc49418182 0x1c66101871892d7 0x20624dfc51d18d9 0x5fc241481996be) (w 0x1dee062877a94cf 0x2d3a094c3090251 0x6c5d74a9d8a3e 0x23e0bf808e964b)) (q (w 0x822593c23d17fd 0x31c22c4b4f8406 0x2c260638b0888b3 0x142a5bbc4dd09ed) (w 0x1524275450b8356 0x1f8e40f87e289d7 0x12c20cec57b0339 0x23125bcc3cf0a42))))) (q (q (q (q (w 0x8dc49948c5801e 0x14e11f80529267 0x2c9a296c56f0a59 0x154c09b4b27846a) (w 0x2ebe5af8c1c826f 0x13aa584c14f1611 0x11bc1d844eb8aba 0x2ee665680f48763)) (q (w 0x10dc0e983dd1155 0x8f457e41d3903a 0x19146588c5295fb 0x77c0a986311552) (w 0x85c10d81d503c6 0x24245f64bff84a2 0x69c0d081a90c8a 0x2ee458d8bff0332))) (q (q (w 0x9441d689630e92 0x20c52c474981ea 0x3d44b1874914b3 0x29f43f18aa08e93) (w 0x2a866568191032a 0x233e63b88cf0435 0x29be0418a6f0ee9 0x2a8607a87491541)) (q (w 0x16943b1833914dd 0x942224a6f8106 0x46c5508a6f004b 0x2e62537c74901ea) (w 0x965cd8083004a 0x46c01288cf14dd 0x9607a87491276 0x20c2d28b730ec5)))) (q (q (q (w 0x20c62748cf8066 0xcc1d6882707ae 0x9b407a893b004a 0x1fc65c402581ea) (w 0x940d481ab0e92 0x31f4648474981ea 0x69c1d68827119e 0x940d481ab0342)) (q (w 0x3d403f874901ea 0x1d265d28b82804b 0x1c5c467cb1b1875 0x9452c80f49277) (w 0x5ac3a48190804b 0x3d401287498a46 0x3d60868b80804b 0x2e543b18ab70b25))) (q (q (w 0x322a086c3ad0f8a 0x14a40d381a113da 0x940f28ba3042e 0xcdc3c08b2094b3) (w 0x2e9c50247818436 0x2a86066818c94df 0x145c0e3815f1531 0x281455484650036)) (q (w 0x7bc09688c918b2 0x296410b821b03aa 0x2ff254cc02509a6 0x31645028aa908ca) (w 0x2a640d381a116e7 0x1aac52c802509a6 0x2964012811b1292 0x32c5b78cf89533)))))) (q (q (q (q (q (w 0x7cc0ca80e316ba 0x207c294821b03de 0x46c52c8a990356 0x325432241ef804a) (w 0x2c840d4878094b3 0x49e0a881268f03 0x287a54cc1a11741 0x7d410c815d132a)) (q (w 0x26b40d381a91736 0x1e044a8885b176a 0xeb401281ef167e 0x146455849958236) (w 0x49c502801b0aca 0x1d0411989951926 0x7bc317845f124e 0x12d24cac0251532))) (q (q (w 0x6ac5c5821b07e2 0x940f7862f132a 0x27b457f843083df 0x32ba1f8c1e51746) (w 0x280a218c19109fa 0x85c10c811315ba 0x2a640f28a9d0106 0x2a1c0d380ac896b)) (q (w 0x91400644fd97e2 0x324c09381a904ea 0x330c50c80ad00ae 0xc7c25a84fd0e26) (w 0x28fc1f844b59532 0x2b467743f19532 0x14fc6698218932b 0x65c04284ab03ea)))) (q (q (q (w 0x2b744078a41003a 0x27b628d8995034e 0x27b417e8ccb15e1 0x69c25a862f07e2) (w 0x6ac59f89950352 0xeb401281ef132a 0x1c6c27841ef8236 0x1b9c25d8cad0dca)) (q (w 0xeac36f43f18dca 0x29dc51f86af040a 0x1c6e42185dc896b 0x16ea501c1991061) (w 0x1c5a50fc5af0a32 0x8ac2584aff947e 0x1b943c089b296df 0x6a41b247818dc2))) (q (q (w 0x1b9c25d878086cb 0x1b823c0c6e50dc6 0x33e21f8c1ef07e2 0x2c841f84b95815a) (w 0xfc40d48b9487e3 0x1b7c37186910d56 0xfc60f7811b0f02 0x1b9c28786ab1755)) (q (w 0x6c37084650dc6 0xfc60f783f10cba 0x17fc3c0c07d0c45 0xcc56086cd1086) (w 0x20fe0d0883e9733 0x2e863b48251172e 0x27ac36688430bfd 0x85c10d810f172e))))) (q (q (q (q (w 0x19743b486e70976 0x177c50181ef1742 0x2e641f88ba106ca 0x1afc37186e70976) (w 0x26b21b2c1ef0dca 0x1ec447943f18236 0x314c3228ab1070a 0x26d23d8c1d503c2)) (q (w 0x334c2928a7d0522 0x1ec410c815d0212 0x69c1b288bd0e2e 0x46c1f8807f0342) (w 0x21a65b888688f63 0x26b638485eb0e06 0x1bfc19e84d509ed 0x26b43d885e70e0a))) (q (q (w 0x135635583f10332 0x91c4a982eb12bd 0x1b04292807f14ea 0xd9445e84d50d12) (w 0x1ec64af836889ab 0x32b426a4953878e 0x254a26ac11b1476 0x19a24d6c8bd05d6)) (q (w 0xad421c4a03974e 0x11dc0ae8109056b 0x20e408582b496e3 0x1e1c23b8b710432) (w 0x22f453a895305d6 0xa4215ac1a71476 0x1e1e4da843708ee 0x8a414880410175)))) (q (q (q (w 0x4243c385670872 0x2dc610c815d19a6 0x191400d88f30c61 0x1f45b881f1140a) (w 0xd9451d88bd056a 0x46c38b83d109aa 0xad61f881a1034e 0xad41f8cba70cc9)) (q (w 0x31e408d86ab0e2e 0x306422242b589aa 0x2c6438d85ca96e3 0x13d625d84f5067a) (w 0x199c38dc465174d 0x1c4c62b4b998e02 0x199a5d0c4d5056a 0x2e9627a87011842))) (q (q (w 0x4b433487b712b1 0x25660ed81b68f6f 0x1b2432c86bd0bf6 0x1f406687b7174a) (w 0x1aac10c8ba10a9a 0x2dc40d081991476 0x1ede26a82b50236 0x17ea27ac4f51731)) (q (w 0x1b2435e8be7036e 0x2e860ea8b998d96 0x1c0c099801b0f4d 0x33427a85c90cd2) (w 0x2e8462b854d00fa 0x31e451d86ab0f6e 0x2dc40d381990e26 0x4ce26a82b50236))))))) (q (q (q (q (q (q (w 0x4cc332871b0dfd 0x4ce35584d518f2 0x18c432281b71561 0x77c67282b59552) (w 0x84c10b81d503c6 0x1914418861c8427 0x68426acb7f1212 0x49c109871b8332)) (q (w 0x86a109c13318fa 0x1260d487f50092 0x46c06e8a4716b9 0x85c10981270066) (w 0x2e523d3c1330092 0xe142f847b78196 0x2dc65d38a3b8cb6 0x1b6456a88f70ccd))) (q (q (w 0x1e9c24187b691ef 0x86c0878133024e 0x1aac53747a7842e 0x1194537cc790f6f) (w 0x162610c8bb70b12 0x29bc4eb84f51405 0x16245d08c790d56 0x49c3d381990342)) (q (w 0x13d609980490426 0xfc22c4c03b1775 0x84c63c858909ea 0x4ce35581330092) (w 0x78c0ef82b518a5 0x78e38d821703aa 0x1fd400b80490055 0x78a024c76900a6)))) (q (q (q (w 0x78e024876904a2 0x6640d0814d09a9 0x1243b482170432 0x112109c3650266) (w 0xde41e282d516a6 0x18c432281d5075e 0x86c08787690236 0xfc65b883ae856b)) (q (w 0x17e226ac8f70e11 0x195c356885d1086 0x84c53382b489eb 0x1ada15ac3650266) (w 0x29d44a982d5122a 0x2aa400d89eb0e37 0x86c08782b50cca 0x31e402487690d56))) (q (q (w 0x84c1b2813303c6 0x13541f88a02856b 0x31e43558a6f0fde 0x13d435c43f183aa) (w 0x29d44a982d50fb2 0x208c3d844f58902 0x1fbc5c2876105aa 0xfc422f846b09ea)) (q (w 0x1c6a1f8c1d51732 0x1994554801b0fde 0x1aac0d0821107e2 0x78c63c80490ed2) (w 0x78e10983650266 0x78c10d81570569 0x31e464341338266 0xe2c60283c283c7))))) (q (q (q (q (w 0x1b8c64d86e68427 0x69c53742b58dca 0x7840ef8aa886cb 0xf0c1ac81668717) (w 0x32c6558cce87e3 0x207c27381df082a 0x142a20ac10f0356 0x2d9227ac0c101de)) (q (w 0x7fc0ca8009001a 0x43c20a84450906 0x86c27a8529103e 0x1c6e099811b0356) (w 0x2d723d3c17904fd 0x1c6c3d3850b0816 0x14a410d841509ea 0x4ce08d81330356))) (q (q (w 0x7940f988c916e5 0x1aac0998a99042e 0x3d45038b8889eb 0x142e5d18a9d08a2) (w 0x303238dcc810f6d 0x1c6a3d8c3c310a6 0x13d40d3850b09a6 0x281238dc1331532)) (q (w 0x7940f98aa917fa 0x13d40d38aff0e36 0x1aac0998a990236 0x32345808a0489eb) (w 0x1ec41bc8ab105e6 0x1fc455481ef172e 0x252238dca990ed2 0x1da430e871b03ca)))) (q (q (q (w 0x2a6408d84f50fe2 0x38c50d44f58266 0x14a410d81f3032a 0x2a6427a81ab103e) (w 0x4245c141338266 0x13d60b585230402 0x249c38dc7530cc1 0x196433386631632)) (q (w 0x2c6438d47538036 0x196433386630e37 0x1f6616383aa8f6f 0x1c24411c8690bd5) (w 0x21a62b285130d96 0x21a447bc94b0e05 0x13d43a989270f6e 0x86410b81990352))) (q (q (w 0x13d60998c330266 0x13d43a9c45f129d 0x13d609989630266 0x16bc33087d90cad) (w 0x2a6a434c6590cc6 0x4cc49389158e82 0x1bf43ec86ba9293 0x21a44a486cb0b92)) (q (w 0x9b44938951024e 0x23dc09984f50422 0x9b409388690036 0x1d044a884f50422) (w 0x1112434c133124e 0x84413688691872 0x84627a81330236 0x5ac29181e11705)))))) (q (q (q (q (w 0x196438d866690d3 0x218c016471b8e82 0x208c3654863878e 0x1c22411c741122a) (w 0x66438d88231536 0x84410d88690352 0x4cc493874109ea 0x1c0c5e886628e37)) (q (w 0x21a449387410e36 0x13d409982110436 0x4cc4b181330ea6 0x2e5c0a584b48423) (w 0x232225ac6bf0dc2 0x1d043db44f5834e 0x1af441886d88e37 0x12e40838c830a32))) (q (q (w 0x6c08d815d1092 0x30341c48188820f 0xf7c63747b78a36 0x41c0a5897b0f6e) (w 0x6640d484b50e36 0x146c0f782170432 0x18bc119845f1532 0x13d41088133124e)) (q (w 0x12d628d8aba820f 0x14dc2bf87310879 0x2e0445589cd0966 0x7cc6388b97096a) (w 0x146c0f784f5020e 0x11b41088a990266 0x41e09982110c5e 0x193c2f781b70c7d)))) (q (w 0x11e43e341338c96 0x287436f41b7819e 0x84637386e30dc2 0x2b9c57283bd159d) (w 0x11f414643bd97be 0x3fc0e944b381b2 0xe9c4790a4a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,2028466291749516060052333485178886),(4,1026919682631073927),(6,1026919682631073939),(8,80274013601808),(9,95663820357678),(10,6612357715470792692375182931247176),(13,516155),(18,9298028278252951027759),(22,62871522110316104501043340),(24,66498447197157976588845200),(27,9261387053816065310918),(36,132506252222617),(37,14027128969),(38,12953551029),(41,132506252288153),(46,828761847775830152),(47,71939794148197805747216558),(49,12416393279),(50,75264044999737504878420162),(51,1035945575999725773),(61,1085464278965002406),(67,117660630597718),(68,1115162498626862568999740453831568170053533725),(69,123709488152729),(71,103915996782736),(85,531485236149411875),(86,1507475),(87,106663836270726),(88,106664104706182),(89,106664641577094),(90,15234908294),(91,106664977358994),(92,106663970488454),(93,106664238923910),(94,106664775794822),(101,107214464712872),(104,1085494517078286505),(110,1035923583082487942),(111,133055336562823),(112,4612122919274195460125),(116,136355079839911),(122,1067478468093370536),(128,102266259734699),(129,1139544311555875029),(130,72542412014265190566076479),(131,9150548936991657672751),(134,599227663445258361094607421537),(145,1121528811319943336),(146,8265105178570498179094),(147,12953395345),(148,8855450582408893153424),(153,76171255643565418619568174),(154,112736502093620529255030818),(155,309521584070648515997811310680),(179,8892357587952868163778),(183,1089973376486105234),(184,133606166577325),(185,139104396050640),(189,1974459),(196,9224471048769685340372),(197,623996742129709647037446602846),(199,1026921882191233192),(205,9335178535360469106861),(206,1393962652810086960464033542832548501860614178),(219,102816149790889),(223,136904298856649),(226,562985691509047338),(227,67074236309554),(228,67074236309546),(229,1094498417932353582),(232,4612122919273658318877),(233,68311430098218546286133416),(241,5111781311527614626339576865341502),(247,869265103337013295),(251,9335178535359059763357),(256,133603280773290),(258,8265069165717538734161),(264,623994928667391450062531592280),(265,1013427026764472460),(281,1139544312428110011),(293,8892357587952868188354),(296,132504104689837),(297,1126032413162070221),(303,118761685901447),(304,1071983720075485319),(306,963883583378350214),(307,8486475169637231820934),(308,589328979830612178112720994498),(309,1035945575865442438),(310,16308986040),(314,9150593985088197378200),(316,9187564047074940551344),(319,16711688370),(322,14497276039),(325,15638126793),(326,74962256325246109491724454),(328,13826097355),(329,1139528365952344150),(332,1126030763894612138),(339,1121529913381937353),(346,76171477310776463539830844),(347,12885680192),(348,75264635363109006095352008),(351,8966180596343327277250),(356,1121523315976560841),(361,1121528814205788361),(370,5030634338627948870424393826853009),(374,8855446076609974075592),(376,9298275989428407902297),(378,9298023757610289201184),(383,117661972979858),(384,133055135768722),(385,1121523865061171369),(386,7545373322689643506665528953864244),(387,38689795484596856615723040),(391,2048241),(397,16712007861),(398,134156727763131),(402,7084067686645966045206),(403,508960090113040416),(406,3579091739248066830361),(407,14497276099),(415,9335142504911968256201),(416,139104395993289),(420,118211795427475),(425,8412692696941886718105),(429,75264524642111066270613657),(434,2810231495336331872839219823650070288812327006),(435,5132066197314019215469570044534936),(438,4722884457306845331515),(439,123709555286215),(442,132504104665233),(449,1121530462131118281),(453,8929093430319905046642),(461,138553499295900),(462,1080969473349263407),(464,436899197137412125),(465,8375371313497647243346),(466,4501537040870077489214),(467,35667554893689309155221583),(469,56630687957071),(471,563016481593065532),(472,41377110001486067257503549450413891616),(473,132506655146153),(474,9335174022963675128002),(478,343044839871313333057537170800886994632736),(486,4169401061505165893649),(488,16242229475),(490,132504104698001),(491,16913416315),(499,1026942225639678146),(504,8892357587952868016281),(508,133056142303399),(511,1085495069049110694),(512,73450803871286449283686566),(522,9298280515572386455729),(525,127008090284167),(527,1080992019110232232),(528,74962293209725405033259178),(529,869298093853868078),(530,41377110001477604666076760561070604320),(532,9261351023369846022320),(535,9224444019475339657420),(536,73148498557346153529540788),(545,1121524411997741135),(546,8855306451275415355536),(547,562985691509096496),(553,1017927328997957805),(556,616566986126356214876518875309),(557,5111781311528574055242576904257622),(558,76171551088753260402933930),(575,123708548259985),(577,12685082805),(579,4888650044064862661540323073261762),(580,9298240000218438680622),(581,5132068675008150652491811234914498),(582,1135041812513890484),(583,75566756128538821578539185),(588,977343248056573984),(593,1116976276981891161),(595,508960090381475872),(596,75264487744118767924699303),(599,1085498367650832557),(601,9150666051479267565736),(606,995357646566055968),(607,9335178533709792256157),(608,4169401061505165950993),(610,9224493566767822184658),(611,1121529913448792245),(612,68916704772860842610278535),(616,1121515068766748853),(617,1139547061408506029),(618,623996740063539188498229346391),(619,1135041812513841332),(620,76171551124784806201032882),(629,37783396511001936975593504),(638,1089997566614388910),(645,626472622208311955877937971368),(660,16711688380),(662,563013731606028348),(664,1121523863249158325),(666,74962367014717751138255046),(668,8486371567602402451558),(678,1360019),(682,4538335941879778246681),(685,869296444586426414),(703,136355885326525),(704,1026942225639629000),(705,3187015),(706,16778797151),(707,7895990143215137570841),(708,131951127027759),(709,118761685852295),(710,9798991939),(711,1139547611231617208),(712,126453636186214),(713,133050705952882),(714,136905573990593),(715,136905506881717),(716,1139547611231781052),(717,131951194325104),(718,139104395927753),(719,76473782579687914745856205),(720,75264524628598619060584605),(721,85771705958428),(722,136349240836216),(725,15369126022),(726,1121530463808970936),(730,563003285842886688),(742,83572682702872),(758,136355885244595),(774,1044962122311327951),(775,38690238463189493299511325),(776,102264380375098),(777,105562915258432),(779,517964540790104123),(780,4464621029226963206169),(781,113259496652878),(782,963869287847886934),(784,9798991962),(785,123155101302880),(786,136902151209136),(787,8486335537155981230144),(788,1040448076316729523),(790,12550791302),(791,16980533486),(792,1135006073687965820),(796,1121522216330772632),(800,1008911881324986431),(801,14429863999),(802,1116991675178483832),(853,136355683942519),(901,864786795631353905),(902,133053390569618),(903,508960089509019718),(904,126457662546031),(905,133056410632327),(906,123709488275666),(907,131956831797359),(908,4722659247634904252433),(910,9150621011629736509529),(911,9150666047626010296409),(912,38689795484596856347164689),(913,133606233923782),(914,4464634545523806371905),(915,1035925782508396678),(916,38690127764709004070862910),(917,38690127778219802952974398),(918,137454927315139),(919,614090803816416130059610947782),(921,508942495779250208),(922,1080949679992873053),(923,8855139778499468304443),(924,1458215),(925,7084346957107501006992),(926,8523422688884410425519),(927,105565599940671),(928,136354878636151),(929,1835103),(930,1008927826257715356),(931,102266258858047),(932,138554774134971),(933,4612217503663067455550),(934,1080959577744744497),(935,14430118089),(936,36574359983911165934223398),(937,1990767),(938,4612231016111619637304),(939,1139548161054187691),(940,38690238206454625577926688),(941,8892357580805304238225),(942,127558852821167),(943,123709018415257),(944,132506252411087),(945,117657543163990),(946,136904298741913),(947,136904298733721),(948,16174817449),(949,132506252411081),(950,9335065917326600863884),(951,16912957563),(952,138553499058305),(953,123158188269658),(954,138548264091772),(955,113261375807632),(956,9298028310144627409052),(957,76473782579687914745594029),(958,9335079445721628926146),(959,1040449725382910154),(960,123155839500384),(961,950311204596441147),(962,9335079445721964413122),(963,9224462037722139820202),(964,1085491219147604039),(965,968389382431367312),(966,778327),(967,1139547611231699131),(968,9335178527110843547804),(969,123151745400878),(970,8412728724089973891266),(971,9187564047075276095689),(972,7822338331541016559750),(973,1139548160517415093),(974,139105000005852),(975,106113140949128),(976,106115489980589),(977,139101174358189),(978,15503605935),(979,136902151217333),(980,1121530462063755417),(981,16711565465),(982,8412728725739308441804),(983,9298028306845622304814),(984,76473708765680674885042356),(985,14315123807345938333762),(986,139105000005820),(988,131953140301840),(989,105565666721856),(990,105562109378618),(991,16980492475),(992,137455262802098),(993,8892357587952331268290),(994,12550455386),(996,1761475),(997,129755929600175),(998,1117025761380720704),(999,1089988770453708864),(1000,626472924476817994559859818664),(1001,133606502359210),(1002,136352327803005),(1003,4501523519625499467863),(1004,508963388580814865),(1005,9298028305192797995054),(1006,1139547611231748312),(1007,136352327802993),(1008,68009899673635630839889984),(1009,623997044361407791257462661287),(1010,138555109933185),(1011,136355549806721),(1012,136354475802753),(1013,75264524646614667106132162),(1014,589328375773548755368344617158),(1015,132504104575133),(1016,139104395731117),(1017,116560917594261),(1018,12953264264),(1019,131956831969391),(1020,1035946675981107400),(1021,127558852591791),(1022,1134992872366907451),(1023,623989485401690742865248583712),(1024,8929061886975671803965),(1025,68917073748281861346967709),(1026,9297942725251046023214),(1027,927847083804196911),(1028,864786795765743679),(1029,1085491219147604166),(1030,13020315782),(1031,14429601926),(1032,14832533653),(1033,557110801074918627490304679996),(1034,1135044561695826115),(1035,118761685950611),(1036,74962293218737005958398120),(1037,133056343752823),(1038,1126006022265544874),(1039,16711983288),(1040,12550865043),(1042,9150593984535890436142),(1043,138553498763357),(1044,1126030762283868333),(1045,1135039063399211180),(1046,4612122917624928018464),(1047,4611978786491785805853),(1049,12483526791),(1050,7084382987553988771984),(1051,106664977121414),(1052,9298010295746184970396),(1053,1071986468854513851),(1054,4722659249284238778385),(1055,12953542837),(1056,1085494517682217105),(1057,38690238436167345779466269),(1058,9187505488733838868674),(1059,4888650045273050160951217225138208),(1060,139104597057709),(1061,8892357580805304344770),(1062,139104396001450),(1063,38688024583653332080656413),(1064,139104395952309),(1065,1117027414004408500),(1066,626472622208469602207538938050),(1067,6973445756352802979872),(1068,589329584920792354225089265858),(1069,1080977169931051089),(1070,9298248997517256466510),(1071,1085491220020134095),(1072,8412728729037172129949),(1073,68009751991583457846370444),(1074,9335178535359059861691),(1075,977398780709625990),(1077,562999985160208413),(1078,9187505488733100589209),(1079,614091106047893552814687387848),(1080,68917073730266362789060802),(1081,117657543163999),(1082,4612109407376003186762),(1083,1035929630799093894),(1084,126455783997574),(1085,7084252354570109820987),(1086,136903627759817),(1087,5030631862444568640833098671931448),(1088,136902151110809),(1089,118211594215559),(1090,9335174022963675136194),(1091,105562914799680),(1092,9039931536143424225474),(1093,1094505566838505638),(1094,8412728726839155589314),(1095,1359929),(1096,118211594543239),(1097,9187505493132019597506),(1098,37783433413511580656353362),(1099,1116998273120706712),(1100,133605160050835),(1101,8412728725738905714882),(1102,126455515340934),(1103,1026942225236975816),(1104,5111783787408652626005325860470984),(1105,337598327834026473738441333850840543002680),(1106,15369617503),(1107,869296444787777656),(1108,12953493680),(1109,1026919683100868776),(1110,76171514204269013838307544),(1111,436899197540114461),(1112,123709555400917),(1113,113259496652895),(1114,9298280542513307254996),(1115,15101264077),(1116,113259898986520),(1117,16308986022),(1118,1117016417008984216),(1119,14362984543),(1120,4169459590705384308753),(1121,623997044361412295409798979800),(1122,1597526),(1123,12953518253),(1124,12953518249),(1125,15101296841),(1126,1139548160517677269),(1127,623996742129907795523835510846),(1128,8781690634858846077094),(1129,5111781311528204922149935570993214),(1130,117659421892654),(1131,131955757547615),(1132,8375691105908857102508),(1133,76473561164692741804105885),(1134,3579091739248066830368),(1135,8412683683694915371161),(1136,1126033512673812693),(1137,131953140580464),(1138,553978492321464352),(1139,1121530462063894697),(1140,136905573990569),(1141,131949650640955),(1142,133605831098555),(1143,12349513875),(1144,123709823754385),(1145,4612231017211601076286),(1146,4722875442959758254112),(1148,1071983718934585510),(1149,136904298914002),(1150,76170812714512378306953248),(1151,4464404833902378024992),(1152,36876591438814822623879230),(1153,4464621029226359300121),(1154,38690127764709004070862907),(1155,8412728726838417309849),(1156,76171477310752275358351477),(1157,1126034609567867050),(1158,8892402621749313249456),(1159,16309403835),(1160,1139544862452711644),(1161,127008023134415),(1163,900821639964467334),(1164,38690090871215907842564121),(1165,38690127778218153685532734),(1166,139104530342119),(1167,134156727894203),(1168,5071204093573932203135918358093884),(1169,1126033511599218739),(1170,9187564043225576104141),(1171,1990887),(1172,1071983720075305129),(1173,563017030140911698),(1174,460560847443929816516740464672),(1175,596759038582136557562832109744),(1176,38689795628729639025442895),(1177,1085495068646342861),(1178,1035929631067586694),(1179,1035925232752582790),(1180,139101174431901),(1181,5111781311528574055215083341725758),(1182,38690238350587407785787421),(1183,9298280542513911234761),(1184,9298280542513239957673),(1185,127008090284239),(1186,127008090284233),(1187,11342651527),(1190,9187564044322335940742),(1191,1990894),(1192,1990863),(1193,9150598488137800417432),(1194,544997684231815238),(1195,9039931538342447481026),(1196,4612231017210325721117),(1197,4612185971318447603792),(1198,4611978784841914384401),(1199,15101239504),(1200,16779157731),(1201,1990897),(1202,38690238445171796456726590),(1203,139104932921525),(1204,133606166700245),(1205,118760209195161),(1206,38689205319407381657427993),(1207,1094473127419191359),(1208,1071971074416656519),(1209,114363102503110),(1210,136905573990553),(1211,16779190479),(1212,4612235510914348630090),(1213,124806650757288),(1214,128106058088617),(1215,69821923019667123774914592),(1216,74962293209726508034818248),(1217,1139540462862303419),(1218,8006463442074871758928),(1219,589329584920792352575284904130),(1220,616567892894588977933727752392),(1221,1121520017039089872),(1222,9335079445721628868802),(1223,1121530463808970968),(1224,9039467613147485446204),(1225,4722929486155488100432),(1226,1761464),(1227,139104597450972),(1228,1139547611231781084),(1229,1121528813870096557),(1230,126457998590099),(1231,139102986395821),(1232,569521335144991680368236626114),(1233,594280738511653838610481528894),(1234,1080992019110232231),(1235,76171514204273412018733236),(1236,1139547609687875765),(1237,9335174029561080512725),(1238,614090803336724210853124178064),(1239,1121528261564022928),(1240,9335137994166119268546),(1241,544999334170386520),(1242,1126032963588931754),(1243,4612122903329330561056),(1244,8006463442074871758880),(1245,1949883),(1246,5132063720829920483788770644697288),(1247,9335137993064527020204),(1248,626471413319543475725313573058),(1249,9187577558970179903655),(1250,386275981203973015234436005920),(1251,124258639896751),(1252,1121528814205984976),(1253,1458311),(1254,1126033512673747122),(1255,16779190503),(1256,16779108559),(1257,4464548950739855573017),(1258,616567590700032066023480500418),(1259,106114483200145),(1260,139104396050608),(1261,106115020071065),(1262,9187564041576979857602),(1263,1103510016911671490),(1264,123708816728209),(1265,810743601982406702),(1266,6604483882421463040082),(1267,126457662529583),(1268,1126034063569346611),(1269,106115221594269),(1270,626471110977349543237145444498),(1271,16308961427),(1272,1139540462862344379),(1273,8006323828837021392928),(1274,1013422628717961364),(1275,117657543254102),(1276,75566645439067178522755244),(1277,4612194978515822813201),(1278,529885489533338745404964651073),(1279,7084234324780115484736),(1280,1085498366040080557),(1282,837768498281513018),(1283,1026923531391565992),(1284,1126003273486385299),(1285,8781523974182225133714),(1286,38688024583651682276286481),(1287,1126033512673460371),(1288,752161615071543343),(1289,1089973376150290567),(1290,12550717587),(1291,316949224232357621628863250457),(1292,1040449723100692614),(1293,1026919682631073959),(1294,4612231017211802476632),(1295,102264246067216),(1296,6825871803763126566944),(1297,12148162713),(1298,1085498367919333552),(1299,76171477315283916290687186),(1300,121510330310792),(1301,121510397894802),(1302,1089997567889662126),(1303,626473226450018471840713294012),(1304,9224444023323630477517),(1305,136904768684201),(1306,4243174525901812154442),(1307,12953551001),(1308,66498742345067553988214924),(1309,837755300987248698),(1310,3579091739248066830365),(1311,2072807),(1312,14430126215),(1313,1139547611097399465),(1314,9335174022963675021457),(1315,12685058214),(1316,139104932790453),(1317,4243215057748501389391),(1318,9335079443521531822237),(1319,626473226450018466892508266653),(1320,950326597893455963),(1321,9224444017824461439150),(1322,2072687),(1323,72542670466864250772357264),(1324,9150548929847785488503),(1325,8892402627796627038377),(1326,130305081344173),(1327,900817243528568966),(1328,126458267320526),(1329,1035946125889749126),(1330,133055471313042),(1332,15503655087),(1333,684600475714592801),(1334,69823878766432928203858114),(1335,343045836833048322205352222321278221926494),(1336,8929260061855977717894),(1337,1130521717259067538),(1338,138553566240924),(1339,2072783),(1340,76473782561663618685304988),(1341,626472924476817976968210743453),(1342,1695931),(1343,15369437304),(1344,125908511481958),(1345,596750272947444991838423187624),(1346,9224457528623343550638),(1347,1089997566144528530),(1348,130857387704455),(1349,118761685672083),(1350,9187564047074940698790),(1351,68917073748281311054282909),(1352,16309207135),(1353,38688024583653881232490513),(1354,9335178522163913654445),(1355,517963990832963654),(1356,16980123829),(1357,4612217505313207337019),(1359,8412526040113757872262),(1360,12349489191),(1361,1126032413161791658),(1362,1135039056150757441),(1363,8929021365024385925136),(1364,1089970077414260850),(1365,8929151952371149840465),(1366,73147133340642768407642226),(1367,8966153565948462915718),(1368,98967590600794),(1369,38690238458685343916318749),(1370,71939498793112749145948328),(1371,4501523521274766909527),(1372,8965982409368863293504),(1374,619041957887140688030858600618),(1375,16242155731),(1376,123154295685178),(1377,864790096045736000),(1378,105564861513792),(1379,1085464278964977830),(1380,139104530260149),(1381,1117025214175510701),(1382,134704335896755),(1383,9298249016208954138736),(1384,11745247248),(1385,38689205319407381053177873),(1387,8486466149785069477952),(1388,1094505566905884838),(1389,7084360467906450227263),(1390,14429601937),(1391,127558852591782),(1392,14429921343),(1393,76168082596386720312918048),(1396,16779108527),(1397,133056142180521),(1398,9224444017824461447343),(1399,138553297805468),(1400,126455515512979),(1401,8412728724089973784721),(1402,1121528814205984944),(1403,1071986469122949290),(1404,1126032413161808045),(1405,9187577558973266985127),(1406,1008923428546789520),(1408,423388948615282747),(1409,74962293209714411527602344),(1410,72846193360509896266252482),(1411,9335174027362191507637),(1412,75264524673627466696597649),(1413,599232500218713724553526886600),(1414,131957033476281),(1415,133606166700233),(1416,9298285049412207788210),(1417,1085495067438088337),(1418,136902151127206),(1419,8412728725739174199490),(1420,9150422813659485626426),(1421,136355684073591),(1422,12953444521),(1423,136904768684225),(1424,1117015867252736089),(1425,8412557571908487667847),(1426,76171181365643983679062064),(1427,75264524673636264870224048),(1428,864786796167815192),(1429,1080981022584717456),(1430,7896134288640320413774),(1431,134702523916454),(1432,1139544861982556347),(1433,9798991958),(1434,14497276051),(1435,8929233021562488823895),(1436,1139516820946280621),(1437,2072751),(1438,562985691509030944),(1439,2072817),(1440,8412683683694915035271),(1441,4722929486155488034848),(1442,16779190447),(1443,4353827965996922167366),(1444,4722803382617142657056),(1445,9224444023323630354636),(1446,1071986468854390954),(1447,4722659249834531618863),(1448,623997346629702119525748932776),(1449,1507463),(1450,76171551088753260402974890),(1451,9187505493131415617730),(1452,4612231017210392829981),(1453,14027440331),(1454,73148498426729669305155752),(1455,132507124932784),(1456,9298194954321929101383),(1457,16711688368),(1459,1121530463741477039),(1460,7084252339176946802713),(1461,4464634545523806363673),(1462,72542670471362901456396400),(1463,1126034063570518211),(1466,9298280542513306992820),(1467,4722911475606074622008),(1468,134156727935186),(1469,136904432885932),(1470,136904298914000),(1471,810742502202212376),(1472,1026919682631098536),(1474,927840490828922958),(1475,102266259095598),(1477,139104932995265),(1478,1139547611231748280),(1479,136905372475561),(1480,76472970819351584230146242),(1481,72846562092705195218010280),(1482,15503737016),(1483,1008905284121591904),(1485,702645114417979425),(1486,495428397825384490),(1487,1035926881885814886),(1489,139103590383803),(1491,4722915986902753198139),(1492,76473782584192063122358484),(1494,16711983320),(1495,72846562277375322143342768),(1496,8855301948225745174700),(1497,136355549028417),(1499,106115489964177),(1501,131955220668463),(1502,12349464745),(1503,963873135131672662),(1504,6825871803763126665264),(1505,833228057832972320),(1506,16308985991),(1507,797205857883873312),(1508,4612217505312737574971),(1509,1121530462734844057),(1510,4722659249834733010976),(1511,562985691509096480),(1513,69821923019667123640688672),(1514,9187505493130475708561),(1515,8412728726287990104209),(1516,8412728714190879137937),(1517,37783433390982036036526140),(1518,76473782494109624274878620),(1520,2048175),(1521,9224466535823403532434),(1522,1990831),(1523,7896075762190894997590),(1524,7896075754493575372886),(1525,1121529912375124149),(1527,136902151151773),(1529,1139543212379472041),(1530,1134986277444886544),(1531,3578961118364319481888),(1532,1008927826727501980),(1533,1035945569623597142),(1536,117658281361494),(1537,37783396492990288990052411),(1539,8412728728487013326993),(1540,1139547611231649980),(1541,76169189401042688831897662),(1543,1089988765822926907),(1544,9335016377732847435862),(1545,5030607098805939805426688104841263),(1546,4612194960923368480800),(1547,833234654902837280),(1548,15503655081),(1549,38689684804132413553106976),(1551,1121528813870317752),(1553,9187505493131415535773),(1554,139104395854000),(1555,130857454854339),(1556,132506252443793),(1557,7896075755594160406614),(1558,8892402627797768069296),(1559,8928926755895965884507),(1560,76473745618638075261067458),(1562,4612231007314721300512),(1563,1126030762283770029),(1565,76171255436378944301678654),(1566,810742502202146832),(1567,4868238857261253508382499824975934),(1568,118759605215385),(1569,1117025762320244814),(1570,139104529899693),(1571,1139547611231264925),(1572,123153557487675),(1573,4665508844667611826089175819206718),(1574,702640713217089569),(1576,594249909095427704848621748286),(1577,810742502202245148),(1578,4722659249833994739744),(1580,1080962878159519856),(1581,7600761173241754034209),(1582,9187573055923462537397),(1583,9335178530960006799548),(1584,105561371598912),(1585,475425196556241571299243966558),(1586,9335174030110903369933),(1587,864793391291850816),(1588,1026919682966642856),(1589,1049464069583937707),(1593,75566829870472521126871208),(1594,138554572284001),(1596,138554706968699),(1598,106115422855313),(1599,8855301930079440609313),(1600,16241868923),(1601,102264782938136),(1602,133051108515864),(1603,614091407393418292792618893374),(1604,1080990368768385136),(1606,76471679380617293550944424),(1607,7895891089862395871265),(1609,139101174341777),(1611,9298122867041077305433),(1614,8854874055128015036448),(1615,1135033564296872055),(1616,8486186877131357364311),(1618,7896044216647773003834),(1619,5111781311526360184714160065200190),(1621,6789212565475876470904),(1622,1892539),(1623,1035946125889749176),(1625,1117019163908300858),(1627,1117024656970113136),(1629,8929151952371149709393),(1630,614091407983714103151324545086),(1631,15503728809),(1632,599232496971667882780742369342),(1633,1089998115900112982),(1634,8929260075601551114414),(1635,1089997567486255182),(1636,36876702119275416791932990),(1638,113262180917326),(1641,8855504605810728960144),(1642,136905640911029),(1643,623994926674683664665053741118),(1644,1121528813870317761),(1645,21270122666335881656951870620048941073),(1647,316950433453527825963765186619),(1648,1035937327380496551),(1649,9298253493974420881564),(1653,126459206115447),(1654,13020627090),(1656,14429913245),(1657,16309043384),(1659,56220806559247735596744762)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2527757 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x198c2d784c10cb9 0x118447e44b58036 0x196419c865c89eb 0xce45fd86c48a6f) (w 0x1c6e63c8cc10ffe 0x1b3432e8ab30bfd 0x1c6e38d86e70dc6 0x1c4437b84670d69)) (q (w 0x2daa398c5650e23 0x18f432385cf0976 0x192c324864d0c9e 0x198458c8a1c8f6f) (w 0x196433486650cc6 0x27ec2f846598036 0x19a4331865d0b5e 0x3fc22e47c78036))) (q (q (w 0x1ffe23c852503c2 0x31e4333801b190d 0x208e38086fb08c2 0x2e1c0ef81e113c5) (w 0x1b7c23386ae9063 0x23de23386ba90d3 0x4ec0a083d103a5 0x8620e9c3d10ffe)) (q (w 0x74e1e881d30ffe 0x122247ec3391365 0x74e0838cad03a6 0x189c537846118b1) (w 0x4ec0a082070342 0x8445cd871a922b 0x51441182118f8e 0x1cf4026471b9642)))) (q (q (q (w 0x50425983d912f6 0x23c0ff404d8276 0x1c6c0d482170e7b 0x1c6e0a2813b009a) (w 0x84659080390421 0x116c10884d50e09 0x36423e812a8423 0x7fc0d4810b0422)) (q (w 0x1c6c45482190436 0x24244d9853883ff 0x85c0f68c590c8a 0x5040ff8b21122a) (w 0x14e2108c04d0276 0x2e5c322890911fa 0x28dc5f489db16da 0x50409d804d0422))) (q (q (w 0x1ba455a421183fe 0x3164259845f08c2 0x7c40d388d906ca 0x84445482190436) (w 0x41c24481d303fe 0x7fe08387b683a7 0x316430e833d0ea9 0x229c31387af16fe)) (q (w 0x81c10b81990342 0x7fc3ff813b0282 0x7fe656810707a2 0x75408381330c99) (w 0x1ffa099c1a9042e 0x85c0998cad07a2 0x4ce03f81ff0352 0x7842ad88d90ffd))))) (q (q (q (q (w 0x41c09982190436 0x13432c81e28267 0x7860998107170e 0x7840f1c0430e21) (w 0x4cc0838b87009a 0x1c1426a86c883c3 0x2daa0f0c13303c2 0x2dfc62c86451212)) (q (w 0x7840f68be70a72 0x4ec0a08915042e 0x41c0998b87009a 0x4ec0a2873c83c3) (w 0x2aa20ffc1a9042e 0x1ebc29c89091026 0x74c0ff81ed16da 0x2e1c026813b0282))) (q (q (w 0x85c0ea81070266 0x19120e9c1e10352 0x6a410b81d3011e 0x5040a2813b03c2) (w 0x23e0838133170e 0x31e435581e30ac9 0x241433341458cb2 0x1aac0a287010df6)) (q (w 0x41c0998b8718f2 0x516047821b0352 0x11f42b484330255 0x69c0a284b301b2) (w 0x4cc5c3808f0436 0x20c4211408f820e 0x11cc4548b928267 0x4ce3b48133028e)))) (q (q (q (w 0x2e1c08b810b0841 0x31c0a682510432 0x23e083808f0266 0x1b2a0a2c50d17c1) (w 0x1bf20e9c6e70672 0x7b462c41e19236 0x86c10b81410276 0x7fe0f887a083c7)) (q (w 0x41c3a48be5170d 0x13dc333408f811e 0xd964ca808e8423 0x1b8437288a30dcd) (w 0xc02210cb1b0dc6 0x20c56e8a610252 0x4a60cc808f0842 0x108653e81ef06ca))) (q (q (w 0x12241d681291329 0x1d240478a7d0842 0x2b840b480b68253 0x108618f88c50c86) (w 0x4a4211c4791375 0x6540718b5c8253 0x12261bf86d288b7 0x1b4a259c5b50da9)) (q (w 0x21fa26ac6031566 0x2c6c0cc86650976 0x1be426a866089ef 0x181442186d489ab) (w 0x118437f8acf0cc6 0x2e9c27b44d589aa 0xd9458d812918f2 0xdb226ac12909aa)))))) (q (q (q (q (q (w 0x1bf4334870708c2 0x4a426a84f78e06 0x14e63b7872a89ab 0x1cac36f455b8cc2) (w 0x2c0232cc5130c4f 0x1b4a38dc1c713d2 0x180c0ed85130c1e 0xe1425c871a8c1f)) (q (w 0x180c0ed86d30c1e 0x156c2898a9b09ba 0x14841b28ae10ea6 0x183e09484d5011e) (w 0x183c37b84dd18a1 0x23c1b28ae10ea6 0x14e437e44d589aa 0xd9457084d50e06))) (q (q (w 0x85226ac129011e 0x4da10ac1f10276 0x1c7409bc6d306fe 0x14e623086f90dbe) (w 0x5045028bc9173d 0x86c0f881ed08b6 0x4a426a8b1b042e 0x1984570872a8283)) (q (w 0x4a463c8b1b174e 0x2e7a307c141011e 0x183c38b846103fe 0x13540a081a1034e) (w 0x78c0f6845a8283 0x78e09482170436 0x69c62c81ff1345 0x198c00d81e30342)))) (q (q (q (w 0x31e458d84d50282 0x50609484f70252 0x19720f1c4dd1535 0x226a0ffc6e10cb2) (w 0x114030801f13ea 0x864088821300fa 0x2e7c088c1f113ae 0x25442ad81e30dd2)) (q (w 0x6a40d08521102a 0x23c5f28ae1034e 0x1bdc66f86628427 0x265457081ff0426) (w 0x7bc047875309aa 0x4a40a08be5170e 0x69c0888b5083ff 0x4464ca81a10352))) (q (q (w 0x7bc0ff86f50dce 0x14844a88b87102a 0x23c26a814117ca 0x118465e41418252) (w 0x144c00d87010df6 0x50438481290cce 0x69c578808483ff 0x4a40ff8be519c6)) (q (w 0x2e1c0f786e50222 0x7fc5f2852112a2 0x4a40a086f10d4a 0x76c15a4111811e) (w 0x4a637385ff0cba 0x4420a0c3f50669 0x223445841db995a 0x7fe16e87c915e6))))) (q (q (q (q (w 0x2edc0ff81150059 0x29d465380c70296 0x286401d8bbb0252 0x69c0d481a10e26) (w 0x2e1c0f7836515c2 0x249c047811103b6 0x42c41c402d8222 0x86c10c812b039e)) (q (w 0x364574847d009a 0x2cca016c111005a 0x13618f871300fa 0x76c0168111011e) (w 0x2c3420081968253 0x290420d80db04c6 0xc7c4ca807d1666 0xccc45b8a6c839f))) (q (q (w 0x73c09441db8f92 0xb60168111011e 0x2862088c1a714d1 0x7bc37341298e26) (w 0x5ec01641cf8c9e 0x98e0d089ea8427 0x2842109c21309f9 0xb946614365825a)) (q (w 0xc7c4ca817b0252 0xb40478213197e 0x1bf2047c02d12c6 0x2974099412991ee) (w 0x51c08d8b1d1032 0x84e016808f08e6 0x29a40d080fb1569 0x84c06c8ac70222)))) (q (q (q (w 0x23c0a3847316be 0x69c285402d805a 0xb40f2883f042e 0x446119890e811f) (w 0x13f4047c02d011e 0x198428c86d28427 0x2e1c4ca81068467 0x2bc44f642e5811e)) (q (w 0x2e1c08382e5034e 0x23e0168213011e 0x41e32e85170dc5 0x199a109c5170cc5) (w 0xfd638282e58a2e 0xfd419c8c0f0a6d 0x14dc33343f5820e 0xb459d808e8803))) (q (q (w 0x1e8c58e8c58811f 0x23c59f802c88b7 0x2652047c02d147e 0x287433244d595c2) (w 0x13de33486630cc2 0x1c7a27ec0b108b9 0x842285c71d08c2 0x189c37042118812)) (q (w 0x156e3a08c3a8a6f 0x1732307c19f0e65 0x37232cc613033e 0x287433e40e781ce) (w 0x1c5c2ad471d8d02 0x16c22adc08f1012 0x20842ad471f814a 0x19e438e867a8ab7))))))) (q (q (q (q (q (q (w 0x1c5c39f8cd68e3b 0x23c50a88088e7b 0x1cf42ad88cf10ee 0x156e3a0808f0e2e) (w 0x2c8404786590779 0x130400843bd875a 0x156c01c83bc8983 0x2a456843bd8106)) (q (w 0x1d26041873d958a 0x149407f8b551415 0xf44467845f0fee 0x117408b8a088eab) (w 0x117c29280ff086e 0x1d241de8755119e 0xef62ad83d1011e 0x24f42f8807d0315))) (q (q (w 0x2c8400d85610cd2 0x14b20c5c3bd075a 0x117656786d503b2 0x32f427a852d8e06) (w 0x2c840c584f70e3a 0xef463c808f075a 0x194405385d08317 0x32f423085e289eb)) (q (w 0x13d400d871d014e 0xef463c818b18fe 0x62e1d68b21011e 0xef60b587271175) (w 0x62c2adc90f08f2 0x1d560cf86188e4f 0x194433186610ba2 0x302a3d0c08f0036)))) (q (q (q (w 0x1c9c3d7c7a10e2e 0x7644e947b78e82 0x15923fbc5e50f8f 0x1edc0a287ff8ea6) (w 0x62c3a087270f42 0x190c0b488088317 0x62c210818b011e 0x1c9e0b488788c87)) (q (w 0x190e21186431275 0x190a3dbc47910f1 0x14e437e46438ab6 0x1fdc381453988c2) (w 0x32f427b871d0a72 0x128a29ccc79075a 0x14e4178850b0e96 0x23c1d68b1b09aa))) (q (q (w 0x142e32187ae85e3 0x1bf433c87c70bc5 0x142c29cccb309ba 0x142e32187a1011e) (w 0x142c0a285390ffd 0x62c17887a1011e 0x2084404418b8c86 0x12ec39242f180c6)) (q (w 0x184c2c985910eea 0x166a285c0631042 0x62c28580631042 0x310406e450b811e) (w 0x14e619b8063032a 0x190e33d82030c91 0x18c41084210ec5 0x62c28583390a72))))) (q (q (q (q (w 0x142e2ad84231276 0x2c6c047871718c5 0x41229cc50b18f2 0x6c082c6510072) (w 0x1bf409b86f88ab7 0x31e458d856508c2 0x23c28585390ab6 0x142c27b871d0a5a)) (q (w 0x1643864137811e 0x68c00644f7832e 0x164123819108a6 0x9543748b330692) (w 0xf44469871108c2 0x33c19987c90ab6 0x62c19b833109ee 0x23c09b8339010e))) (q (q (w 0x198a09bc5390a16 0x4dc33d870308ba 0x12d209bc50b011e 0x18c4f780390e7a) (w 0x194212ac3ad0e7e 0x78e33c868103c6 0xd2648d889d0b21 0x4dc12a87170ede)) (q (w 0x114e047818b0a16 0x196a22ec91b0cf1 0x122427544b58b6a 0x12d40ec856509ba) (w 0x1cac01c85c0896b 0x12d40f0452d8152 0x5143a9845d0a5a 0x142c09b825508a6)))) (q (q (q (w 0x30fa0a2c08f0316 0x78637b84dd0e2e 0x78425980a90f71 0x9540a2867b0e06) (w 0x4dc285818b011e 0x62e5f2873e828b 0x13a40ec8bdb0da5 0x1dbc2b28cb309ba)) (q (w 0x78426e86fc83c3 0x1dbc38b81e30aca 0x142c09b81450316 0x51609b8be5011e) (w 0x1b5426e87530e95 0x62c0a287030dee 0x4de047850b026e 0x19c20a2c08f0f75))) (q (q (w 0x2464594418b89aa 0x191c204808f0aba 0x23c17881450406 0x78426a882483c3) (w 0x5161d681450406 0x173432c86190b21 0xe426041e18106 0x7860f080631042)) (q (w 0x2c8403188210ec5 0x78e21083ad0672 0x5140f1874903c1 0x41439f4145811e) (w 0x41600d808f028a 0x198c0a2c0830b35 0x432082c01b020a 0x1fc40785930a2a)))))) (q (q (q (q (q (w 0x4361de80830f8a 0x78635b85150d59 0x78e041807f0b45 0x194433985191235) (w 0x1cca12ac7170cf2 0x174a178c56509da 0x146431044538e3e 0x16c039445d8c22)) (q (w 0x24b428c89c480b7 0x5b40c980e700b6 0x67c6408c8308ba 0x19ca02dc7330332) (w 0xcc404340e78a32 0xd220c9c3370672 0x16a1a4c1050e2e 0x4c422e80570326))) (q (q (w 0x43412a83490026 0x180a02dc08f020a 0x284395859100fa 0x414086825500b6) (w 0x227422e405b811e 0x16e086805b04ab 0x41438b88eb1235 0x16c37b810d0cc6)) (q (w 0x5d409a830480b7 0x664279820b041e 0xf4c3868195093a 0x2ac3a88955019a) (w 0x83a055c2490812 0x4da082c3bb090a 0x194202dc05b1676 0x145c32b40e781ce)))) (q (q (q (w 0x4160828564821b 0x1b6209acc150e11 0x169209bc6670a32 0x18220bac05b0106) (w 0x2b403e8199109e 0x19fc2d286670036 0x5d60ba805b011e 0x1824182c07d0b49)) (q (w 0x19fc0ba83498142 0x99a02dc08f00b6 0x5d6180823d0612 0x298a133c727101d) (w 0x26f4123417582ea 0xf4e0ec84ea8613 0x26fc426810b0ef5 0x213426c44858a3a))) (q (q (w 0x2d405880bd0166 0x300c3ba44b38a42 0x12d630986110b26 0x4aa260c5b50cd1) (w 0x13a62398143019e 0x26fa276cb3f0edd 0x195a279c84d0216 0x642285c66108ce)) (q (w 0x2674538452d80b2 0x156e0eb81c88a73 0x1bf230ccad70cdd 0x32cc26e867907a6) (w 0x19260408ae287a7 0x17ca25ac4b50c41 0x99a38ec681070e 0xbcc49542678846))))) (q (q (q (q (w 0x18842c987750ec6 0x1b1a324c64907ae 0x1af45df867113fa 0x99c32481d30672) (w 0x2b8a0e9c3ad011e 0x23c0e984b500fa 0x64c02b880e84cf 0x23c1338339010e)) (q (w 0x8a405841d383a6 0x11b4224884d1076 0x20c0e983d100b6 0x11cc49a80ac84cf) (w 0x2cec24244b580aa 0x99c02d81d307a2 0x99e02a8a0e83a7 0x74e0e9896300b5))) (q (q (w 0x121605480a70b4d 0x78e3dd80a103c5 0x11b4184828b02e5 0x203c60985908613) (w 0x227439f8b8704aa 0x78e0e9808f03c6 0x16c212ac8e1072d 0x192662685f3013e)) (q (w 0x23c39e807d0072 0x2a820e9c1e303a6 0x10445f41e38332 0x1af41a682848d7b) (w 0x67c38c47258e86 0x1d460ec81c88e93 0x1d0c23b879512e1 0xbdc26447538016)))) (q (q (q (w 0x1d0c44683310666 0x12b40cb44c98016 0x1af42c2801d1482 0x37e00380de895b) (w 0x1616120828f0ea5 0x1ad23a9c23b1381 0x16a21d4c6d50752 0x7f4051809913ea)) (q (w 0x225c3a980610e66 0x22c2f681651172 0x29040cc88bb032e 0x72c5a9801d003e) (w 0x8ec00580070e86 0xadc01987250482 0x13242c283a9095a 0x27e2045c03f0d7a))) (q (q (w 0x229448f8477007e 0xf641ef80c707ba 0x1af406f85210116 0x22e35e80df12c6) (w 0xb343ca82f70f59 0x5b417e84b68397 0x298c17e8b32856f 0x22c3c68a9112a2)) (q (w 0x12b601482868753 0xaea264c34d1759 0x22722c2c2270452 0x1d8c04585ed8086) (w 0x203a35ec78d0116 0x17b635e808b0bda 0x22fc531805702e9 0xea604583a90bda)))))))) (q (q (q (q (q (q (q (w 0x124a2f6c3c50e85 0x1cba35ec3db07ba 0x16ac4068235044e 0x2bbc4a94725816a) (w 0x21cc5ca807d0352 0x22c6568a3f010e 0x1d0c1d483c50d12 0x6ac04341a98f1a)) (q (w 0x6a44398b950106 0xea43c686890116 0x250c4b9888c8353 0x2a043bf825d0452) (w 0x6a41d483e10e86 0x1e2c02f88628ea7 0x35406c83fb07f2 0xcd4407854d0106))) (q (q (w 0x2afc2c082a10546 0xf1c1a7834b111a 0x2314452808b0e86 0xea40d4831f0ea6) (w 0x15c459405f8bda 0xea4493805e8353 0x3642a688b280bf 0x1d0c1a28af31432)) (q (w 0xc7c462805f0116 0x6a21fcc8a50752 0x6a61fc83310116 0xb34540825d1135) (w 0x1d0c18f88c50352 0x6a602f83a907c2 0x24a460c43f9917e 0x36446088d48bdb)))) (q (q (q (w 0x158c3b1854d019a 0xb5c2dc808b0abe 0x6a446b83a90f1a 0x17c3a183f905aa) (w 0x22e114887080bf 0x21bc113844b1119 0xd2c045877f1016 0x91a045c47710be)) (q (w 0xd341a586f10d4a 0xea60ee8c548353 0x16a21fcc09d0b4d 0x172a2afc0990146) (w 0x28c2f243f987f2 0x2ec27e45638b86 0x2bc05c828c89fb 0x13f605a84fc8b4f))) (q (q (w 0x14022d4c0a30021 0x102c42c47439322 0x1bac34e82468ea7 0x1e362248b4a8f17) (w 0xfe23d0c74f0f09 0x2642f843f98abe 0x17c2b247ad8ba2 0x15cc2b587028f5f)) (q (w 0x1d0e28687428f73 0x1eee2b5856d0e01 0x1f1e35c84dd0d65 0x1abc33780a90b6d) (w 0x16ec05486728fef 0x1d6600d87588fff 0x204e2ee80990bf9 0x26e240cca6b0ce5))))) (q (q (q (q (w 0x17c1db482380be 0x1e0e3c18330904b 0x259241cc76b10c1 0xe7a41dc05f0036) (w 0xafc1e782a111c2 0x10be1ec842e90b3 0x21c611d823d072d 0x16f2439c05f15a5)) (q (w 0x121624285df0146 0x125a43fc0a70c45 0xa8412a489b978e 0x243212ac2bf079e) (w 0x119c33c48a38536 0x119c36948a58cde 0x9409948a78d5a 0xa6c15089809163))) (q (q (w 0xa5c61b88a29167 0x22c602f88b09147 0x19e245bc4191465 0xf1a45cc67f09ba) (w 0xde43c142e385c6 0x2e9a45fc05f0f07 0xa1402d48cf80be 0x6c493873091a7)) (q (w 0x258c3dd81c30ede 0x934157473180be 0xb0422082bf0da6 0x6c1bc819d0a5e) (w 0x118c30f86cf0d16 0x1dbc02f81d90d5a 0x1b6436a87bb0386 0x1b4c26e8730833b)))) (q (q (q (w 0x93645f86d9124e 0x216412a83dd10c1 0x93429082bf054e 0xccc1b78860854f) (w 0x70c44c82c1810a 0x1fe2126c24d175a 0x9361268871054e 0x19ea153cbad0571)) (q (w 0x216215cc56d0ae2 0x1e0c36d436f8a42 0x1ee4384452f80be 0x936126852e8c3f) (w 0xafa1dcc05f0771 0x9341b7880307ba 0x298417e80848a5f 0x1cc629781c30d9f))) (q (q (w 0x1ca4375846d085d 0xe3c37886e909ba 0x1f5429787311006 0x70c3b7801b0a42) (w 0x14be02f824d069a 0x1bc4398c56b011d 0x21bc388478380be 0x17c04748d588be)) (q (w 0x235c4c087ba91af 0x200c446836f0542 0xd341a5852f0f06 0x20ea1b7c24d077e) (w 0x29c4db452f8ee2 0xdbc29082548f07 0x238626e86f691b3 0x90c46a87c70a5d)))))) (q (q (q (q (q (w 0x14da297c2a10536 0x170229bc05f0036 0x137403e8add0152 0xf4e0e1883b07a6) (w 0xf4c33d8cc90cf1 0xf4e3b8801b0a6e 0x1dc438089310dc9 0x1c441e9453780be)) (q (w 0xcdc1bc89810a6e 0xa8414d82430a5e 0x19cc4c0819c87a7 0xe6c0e1876f07a6) (w 0xa8414d824310e2 0xdbc1268311072e 0x6644ca419d91b2 0x14be03e8adc87a7))) (q (q (w 0x2e1c09883d31649 0x76418786e117c2 0x14de02f81c30cea 0x121241dc46d175d) (w 0xde441288d58a5e 0xbd246cc355066e 0x16c2475c24d066e 0x23ac47bc0a50a5e)) (q (w 0xe6c29b88d90ba6 0xdbc0ce877106aa 0x13a0cec521049a 0x33c2013cb03004e) (w 0x24c436a45378356 0x17c5288a6091b3 0x17c3f2808e91d7 0xdbc1cd853711fb)))) (q (q (q (w 0x12a40c8419d833a 0x1c0a1b7c1ab032a 0x22cc37e87b90e56 0x200c446870910b2) (w 0x6c290834d0696 0x1bd412681c30ede 0x1c0a1cdc05f033a 0x1bf426e83a51302)) (q (w 0x6c290870904aa 0xf9c35d81c30ede 0xa8437a88710dce 0x6741268311072e) (w 0x25b42f544a98736 0x1a043b884a906aa 0x674373833706f2 0x12a602f824d0736))) (q (q (w 0x73e02f8be1039d 0x4b43ed80f71739 0x15e4236883b0876 0x1b9c1f381cf18ea) (w 0x119c15086f50b02 0x12a412a86fd0d76 0x6741cd8871072e 0x676290824d0622)) (q (w 0x73e1c487c3078d 0x237a126c05f06e5 0x1ae2139c75f04e6 0x19ca1b9c66f0aee) (w 0x19ea1cdc6d90aee 0x2d0221dc7df1766 0x128c1db425b84b6 0x1762251c05f0d9a))))) (q (q (q (q (w 0x206425144a9865a 0x14de47087008947 0x2c02395c4750c5d 0x11b451247db80be) (w 0x40c1cc47df8892 0x40e15f83cf0542 0x1b545c38a170bb9 0x148459f8be104e6)) (q (w 0x1b443c281c30036 0x206602f819d071a 0x206246fc1d71799 0x1b6433986cd0736) (w 0x8ec3a2439b917e 0x70c44c80848e8b 0x1d3c18488d29033 0xc2602f823f0726))) (q (q (w 0xeb43f4872b0ff2 0xe6e0ce88190736 0x2fe2469cceb0de1 0x23863c283311166) (w 0xafc47083410e89 0xe4429084490f22 0x16ea1a0c7e90876 0xf1c2fe8af3013a)) (q (w 0x19cc36683890722 0x6741cd88bf0da2 0x19cc05085fc8737 0xf7415f87f88fd3) (w 0xd0418448bf949a 0xe6c40c88bf0e56 0x30c2184c1c3033a 0xd062618501175a)))) (q (q (q (w 0x5fc236882903f5 0x1d1453c82a7113e 0x2eb426181c30682 0xd06185858f147e) (w 0xe6e2bc857d0cf5 0x114e24284530ce9 0xcc41a0828b1499 0x130c2808bad0a42)) (q (w 0x23a184c19d0612 0x1e143c586f10ae6 0xd0602f838d0712 0x206635c85730d69) (w 0x20a65cb85750c89 0x227e37d85730ded 0x22fe2b982c70b8d 0x2cec44c896313d9))) (q (q (w 0xc260ce83090386 0x19ba470c34b0f09 0x40c459490598b6 0x23841cc89098e8a) (w 0xc440e185210f22 0x26c2486c19d0612 0x128a217c46d085e 0x128e36886cd06a6)) (q (w 0x14844868395085d 0x2382486c309033a 0x28430247918f22 0xedc48283a50cf6) (w 0x1cdc33d491580be 0x26cc49181c68e6f 0x1f6c36f81d705de 0x1b9433a85ff0dc2))))))) (q (q (q (q (q (q (w 0x24c43e349198a32 0x246448a85378a6e 0x6c1bc85190206 0x1e44486843b066e) (w 0xc2429081c3033a 0x28f42fe491580be 0x1e4448a86730d9a 0x6740e1852106f2)) (q (w 0x245602f8309066e 0x189e5268b0f0c4d 0x6c36e86e50dc2 0xe44486843b0612) (w 0x17c28c819d122a 0xe94254866e9233 0x10ec19b83b718fe 0xe9437544a980be))) (q (q (w 0x12a625483530d62 0xde41b58b0f0a6d 0x17c21d8311066e 0xf7415f88d286d7) (w 0x2464254836b06a6 0xc2400d83790a32 0x24541ca8391121a 0xe441ca84a3033a)) (q (w 0xde4486843b122a 0xd0215fc309033a 0x14841c6842f0696 0x26c41ca89088683) (w 0x6c0818c4a86d7 0x118c3f386e50a32 0x1abc36e836b0dc2 0x67418482bf0682)))) (q (q (q (w 0x1f9c370862700be 0xd0436e86e506d6 0x67415f83090036 0x99a1a0c05f0a32) (w 0x18bc04282fd0282 0xde428c88eb0386 0x23a0a0c19d0a42 0x10bc02f83ad0fce)) (q (w 0x14841a08141072a 0x50615f8309033a 0x1b342ba836b11b1 0x1b4435686d911c2) (w 0xcdc0ce83790282 0xeda0a0c05f0612 0xcdc2fe809b0ee6 0x17741a686cd06f2))) (q (q (w 0x17c184814106aa 0x754261871a857f 0xafc1a0c05f0a32 0x674261831114f2) (w 0x5041a683790a42 0x2e2c64e42bf8612 0x17742fe809b057e 0x29e41a086ad0d9a)) (q (w 0xd34188852106f2 0x5041aa819d0986 0xcb433b42bf8612 0x1b742f087b503ea) (w 0xd541a882bf149a 0xc2419b8141069a 0x17c2908379033a 0x1a020a0c31f118a))))) (q (q (q (q (w 0x6763ea87090aee 0x7d62d180990b99 0x20c0fa803307f1 0xafe185871483eb) (w 0xc2629088590d9d 0xc240418bc51019 0xc1e10183068613 0xcb6581897d0935)) (q (w 0x19ca1a0c7bb0c3d 0x2c21dbc6db0ae2 0xdc2217c2010102 0x2a94340437180be) (w 0x32cc2b242b98572 0x200c43089450947 0x15ac3b7865f0612 0x2e1c23586690cce))) (q (q (w 0x2f9439f81410cae 0x15ac25144a980be 0x1cfc5c3846b0cd2 0x95402f86670cae) (w 0x12a40a0876f0a42 0x1cc433344a397ca 0x128c02f81410cd2 0x4b40ea8abc8947)) (q (w 0xa5c3e544a98416 0xc4419845378542 0x1fc18445658616 0xe5a251c4a30c3f) (w 0xc72313c243048a 0xb0218ec30b062e 0x128c1a68899175a 0xb04048842e8583)))) (q (q (q (w 0xd345d688610b16 0xa9a048c4a30612 0x21c41cb8845062e 0x11b445142c18c4e) (w 0xde44c287f8872f 0x17c32b86630586 0x21c40a0865d12c6 0x2443b8852104aa)) (q (w 0x129c331442f8c3e 0xa5c1b784348c4f 0x85445882c10542 0x15bc0128b8708f2) (w 0x17c0d586690cba 0x24412a842f0c3e 0xc240a085210946 0x2464848626804b))) (q (q (w 0x73a10ac72b0049 0x12a410741cf91c2 0xb0648286ae84ab 0x124a184c97b0fa1) (w 0x2c21b7c46d0832 0x1e1447082010b16 0xadc48f83df0afe 0xccc3d680aa856f)) (q (w 0x198c2bb865f04e6 0x28fc3308cb3167e 0xe343c887851132 0x197c01285270a42) (w 0x11ac39f86670ca2 0x50432b8be5170e 0x2441cc40ab80be 0x2ac32e80a10aca)))))) (q (q (q (q (q (w 0x195c32f802506f2 0x2460a085f10ca2 0x1744331819f0421 0x162c12d833706d6) (w 0x8540e986611966 0xe541c88a4d0cba 0x15dc32f80250122 0x17c0a086670ca2)) (q (w 0x22642c5880e8123 0xadc1ec878511c2 0x2ae04880250a42 0x14dc45d801d0779) (w 0xc7405581030732 0x24403f8091004a 0x19740e786628123 0x197c04785750ae6))) (q (q (w 0x244012805f0cce 0x9404881110282 0x1e441c18784811f 0xa9a048c65f0986) (w 0x40c050830f13e6 0x17c4048865d0e8a 0x1944261852106f2 0x17c012808f0282)) (q (w 0x239c2cb8a048123 0xe546238a4d108a 0x504048865f0986 0x642048c025011e) (w 0x1e3c0b58c4516f6 0x7bc5b38b868157 0x198c470865d0af2 0x2440d58b8b0b2a)))) (q (q (q (w 0x23c26180ab0cbe 0x9602f8141004a 0x8b411588ed0ca9 0xcc2012c141004a) (w 0x1594585408f957e 0x1ae2048c0250662 0x200c4a240ab90ba 0x17c191410390c2)) (q (w 0x50602f83ba8223 0xca20e7c05f0799 0x17c1bb421180be 0x96e02f82ac842b) (w 0xaaa139c05f055d 0x17c15842ab80be 0xabe02f8874855b 0x23ca158c05f11b9))) (q (q (w 0x17c51a42b780be 0xc8e02f83b0863b 0x10920e8c05f03a1 0x17c1b6432980be) (w 0x4e02f801286d7 0x38200ac05f0029 0x17c51e40e180be 0xdde02f892086db)) (q (w 0x246a1c1c05f1201 0x17c0f743b180be 0xeee02f872883df 0x336a1e6c05f0fad) (w 0x17c49e442580be 0x4ce02f8132885f 0xb2251c05f1061 0x17c0e9402d80be))))) (q (q (q (q (w 0x16e02f805a83a7 0xbc2082c05f0209 0x2e2c383405f80be 0xbc62bc856f0dfe) (w 0x12a615089c904d1 0x142426780eb1551 0x1e5c20b81130a02 0x14de377835d164e)) (q (w 0x159637786a11721 0x151408784831551 0x125c20c84f909fe 0x159444984550926) (w 0x1a8437785370f0a 0x24fc46180908907 0x1bbc363834d1316 0x77c0808af68a6f))) (q (q (w 0x272455484ff042e 0x54c0a3814d0926 0xd745d785810542 0x1bbc1e383c51126) (w 0x1c1c2b8867d0d42 0x2fbc55444838906 0x265a2b2cb8f0fde 0x1f0c1708785099a)) (q (w 0x15fe24186a10dde 0x1c1c2b88b630cf9 0x1064181458b8afe 0x13460da84d08607) (w 0x1344554814d0b15 0x120c3e183570606 0x15c433e86a10dde 0xc0e236857f0e0e)))) (q (q (q (w 0x19c2241c22d16dd 0x19e2268c6cb0ae2 0x4422bfc6fd0ae2 0x89c3a9458b8a92) (w 0x1f0a01bc567006e 0x19da2cbc22d07b2 0x19b230fc6f50ae2 0x19ba313c6a90ae2)) (q (w 0xc0a367c6bb0ae2 0x9ac256430392c6 0x7c00b828684d7 0x6440bc8b5c895b) (w 0xe143ed41238246 0xc2c0ed471585e6 0xdfc36b41db8786 0xf0c3d083c68e37))) (q (q (w 0xc1a394c6a10dde 0x15c2c9472b83aa 0x1d4e0cc8b248e63 0x19923b9c1310a0a) (w 0x28342e2478f8eb2 0x113457a812d029e 0x60c0d88aa90bce 0x263c45b867d0332)) (q (w 0x15742a48cd90a12 0x1a8437787eb0816 0xb6c63247918816 0x206c1a687288f2f) (w 0xafc12547298f22 0x1a8437782bf8f86 0x28b23d0c7911036 0x262c198830b0086))))))))) (q (q (q (q (q (q (q (q (w 0xd3439487a10a6e 0x1e4437c881b09ca 0x1ca653480128a6f 0x147c4e847918332) (w 0x181c0ee88010e0e 0xc1c3c8820a8f43 0x69459785048f23 0x86c0878aa88f5b)) (q (w 0x1ed60d581270a52 0x262418687951615 0x14dc35086ef0e9e 0xf1c40d834d0662) (w 0xcc2186c81b069a 0xc34377834d03b6 0x15742a4872083b7 0x2c7c33e85370dfe))) (q (q (w 0x992390c5090332 0x1c823ddc2e30066 0x76c3dd85c50146 0x6c42f38b1f0cfa) (w 0x28c38c41db8a12 0x22b23ddc5490e43 0x171417183c30f0a 0x76c3fd864b0f76)) (q (w 0x19f40cc81b10bce 0x1a843778b1f0a12 0x1dcc33241db861a 0x181c33e808303ba) (w 0x21842ca85930e0e 0xf0c4ef864b0f0a 0x1a8437780390066 0xc3420885370dfe)))) (q (q (q (w 0x83c05185e68ee7 0x15742a481990362 0x48432547bb8272 0x1eec0ca8a69019a) (w 0x17142ac855d0272 0x19f44ef85948f77 0x1a840ed87730f76 0x76e18685370dfe)) (q (w 0x65453480db0089 0x76c1868537161a 0x1eee0d58b948ee7 0xc6c2818a3f0919) (w 0x28840ed830d0ee6 0x15242e281390146 0x179c29b86ff0aba 0x1eec33e81db06c2))) (q (q (w 0xea23b9c6a1061a 0x181c09887070132 0xb744f0864b110a 0x1eec33e87730072) (w 0x76c1b088930bce 0x1bfc2a486a10dde 0x1eea0edc30d0a6e 0xec0ed43a98d42)) (q (w 0x157c3d08c548ee7 0x164c0d8807d0bce 0x10c020864b172a 0x171409c85490d42) (w 0x76c1d4867d0ee6 0x76e29b86ff061a 0x11bc4e7842907fd 0xd3c04783c2861b))))) (q (q (q (q (w 0xea62a68adc811f 0x19f42ae8bc11329 0x76c355854911ae 0x5dc2078ab487ff) (w 0x23c0cb830d112e 0x4c23780d914d2 0x1bbc09c812f0dfe 0x235c33e8b1b0aba)) (q (w 0x4b40ed86ab0a92 0x3a449786fe811f 0xcd4098834507f6 0xea4398864b0662) (w 0x23c2e280330072 0x2c6c35086ef025a 0x1aac2a488d70cfa 0x20c400408f83b6))) (q (q (w 0x2862186cadd00fa 0xea6003854d01b2 0x2c6c1d480df0b25 0x19f404783ff061a) (w 0x76c355854911ae 0x281c07581b6811f 0x3645348197112e 0x76e38c864a836f)) (q (w 0x19f2186cbaf078d 0x1b8c2a481ef0262 0xcc436343a9811e 0xc8619b82ef0642) (w 0x1aac59b81b1183d 0x1544190824c87f7 0xffe59c8aa88643 0x29a40c887e302fa)))) (q (q (q (w 0x15240f78013032a 0x6ac2ae808f0dc6 0x15240f787288853 0x6ac2ae808f0dc6) (w 0x73c55345378cfa 0x7bc00981870c4a 0x1b8c2ae85490cfa 0x206c1aa85e7011e)) (q (w 0x12320e7c3370a6e 0x107c28181cf07fe 0x4c29b881b06a2 0x23c371854903de) (w 0x19f40d584810aba 0x6540678428839f 0x1b8c2a481ef0026 0x12040d5855d011e))) (q (q (w 0x73a1ffc67d0b2a 0x4c0d583ff177a 0x1b8c2a4867d03de 0x19f20e7c55d011e) (w 0x73c1ffc54911ae 0x51c5b183fe839f 0x7bc00981cf0dfe 0x1b8c2ae85490cfa)) (q (w 0x14b40ba41cf811e 0x65406b804314c6 0x107a1ffca691036 0x1c6c1dc428b8516) (w 0x171409c86fe8853 0x164c00e8035158e 0x181c33280f90102 0x83c4178759025a)))))) (q (q (q (q (q (w 0x2aa40cc855d0a92 0x179c05381af034a 0x23c37183ff0362 0xd659d8707039e) (w 0x83a040c5490f1d 0x2aa409e85c50152 0x6640cb80eb02ee 0x1524095812d07fe)) (q (w 0x73c04786e30aba 0xd458d80d908fa 0x1d64527870681f3 0x1994400842b04b2) (w 0x3cc0db84330ff6 0x1a8437781ad1252 0x11f407c86ab040e 0x15742a4820b03aa))) (q (q (w 0x2c6c06c81950332 0x2aa209cc1cf006a 0x5dc07c813901f6 0x2c6c06c8195032e) (w 0xe42e24035806a 0x23c37180350152 0x2cbc2d64035839e 0xaf40a040f9834a)) (q (w 0x4f623782788273 0x263a0dbc4491391 0x10a43834259899a 0x1b5c1bf832084f3) (w 0x1b1a190c08f0dc6 0xfee19b808f07f6 0x106c1ffc7310661 0x150a1fdc3fb0853)))) (q (q (q (w 0x281c22b81e9157e 0x338466281970a3e 0x2c6c45b83330662 0x10ce01a86ef1036) (w 0xcdc190870707f6 0xfee21484328643 0xfec3558139036d 0x23c37185490866)) (q (w 0x44c09e43fb8642 0x2aa409c81139392 0x152420588b70636 0x10ce190808f0dc6) (w 0x10a621984290d55 0x384219c07f0c0d 0x206c1998331198a 0x1b8c1fd87070852))) (q (q (w 0xc8401a81cf011e 0x26745398a8681c3 0x2040e743fb8656 0xd439385928103) (w 0x6544a685028853 0x2040b18199091a 0x224443c8429150e 0xd4238856907f6)) (q (w 0x149c58d80e11036 0x1c4ce8a628103 0x17140cc871887f7 0x73c2a48add16a6) (w 0x5d4214c0350c96 0x206c01a808107f6 0x206c21485928103 0x106427f8b5c8853))))) (q (q (q (q (w 0x11c442581630926 0x1c39383fb10f2 0x20438384550852 0x206c58d8347108a) (w 0x38401a86a10dde 0x22bc02686068103 0x1b5c0e7808f0dc6 0x273a026c3210102)) (q (w 0xca438241638a3e 0x15740ee838709d6 0x2040e7808f0dc6 0x2040b187070866) (w 0x26ea026c04d068f 0x113457a442988de 0x100c06a8aa9029e 0x1aac205846f10ce))) (q (q (w 0x2c4c0a78aa88807 0x1aac20584031082 0x123441a85ac8807 0x4e409e81b70226) (w 0xc6c1a387130806 0x20402686ab0816 0x1b8c2a4832101c2 0xd40e78207011e)) (q (w 0x152402f8140809b 0x17e2a885590aba 0x15642ae85491835 0x13437f83a9039e) (w 0x164a01ac0350c96 0x20603e804d8066 0x2a4070c6070b8a 0x73c01a81398142)))) (q (q (q (w 0x1eba01ac08f0dc6 0x6de37f808f88ca 0x23a0e7c0350f5d 0x6cc5544321806a) (w 0x15bc4c941b38372 0x24e403c8707066e 0x1c142ba87ae8373 0x32ec23581b9037a)) (q (w 0x5c00d864b0d6e 0x1b5c640803f0082 0x1fc04085930cca 0x1eba0dcc03500fa) (w 0x52c64988810fca 0x192c23583ad006a 0xe9437f414b8036 0x6c0a581b306ea))) (q (q (w 0x1adc04186651902 0x171401c803b009a 0xd40dc8607013e 0x38209cc1390cfa) (w 0x4e42f380a50136 0x3862b987ae8137 0x1c1437f8573039d 0x233c332413987ae)) (q (w 0x12043dc88d68297 0x1a8461187050722 0x26c37183c50dde 0xfc03e85928373) (w 0x1c142b988d6868f 0x25042b38af686eb 0x7c40808aa9136a 0x1fc03089f50eda))))))) (q (q (q (q (q (q (w 0xa5414e829f00fa 0x1b8c5f7889306ae 0x1bbc35081b90136 0x2aa2030c375068e) (w 0xc5401881ed0ed2 0x1bbc1258167117a 0x1bfc2b287ef0d42 0x20404d86e300c2)) (q (w 0x6e60a9883a8063 0xe44383856b11ad 0x1bfc2b287050062 0xc604d86e300c2) (w 0x15b4030cb1f11ad 0x20e4383827d0dfe 0xf0c1e3839110c2 0x1b8c35086ef0062))) (q (q (w 0xd5c46b40318136 0x85c0ef814a83db 0x1ed42318035036a 0x171429383d711ae) (w 0xc42f38607012e 0x221446b414b8d6e 0x26c37186a10dde 0xe240f683c283e3)) (q (w 0x1a8437781f115e6 0x25c2e2809b0dc6 0x1c1c2f380310c0e 0x2914383414b8296) (w 0x1bbc2b9856d0e0a 0x7b604d86e30d42 0x17140f6803b0295 0x179c0188607012e)))) (q (q (q (w 0x2aa408a88628297 0xf5445483c70372 0x1bfc0ab82e71852 0x181c04b85c50296) (w 0x1b8c35085e70062 0x12437140318136 0x1c120a5c0310136 0x52c37f81bd01c2)) (q (w 0x3860188063006a 0x4c0dcc0430d6d 0x1bfc070846508c6 0x31e401880630296) (w 0x38605f838b03e6 0x7b61e1881100e9 0x4e20f8c3d70f5d 0x12c0f683e70f62))) (q (q (w 0x2fc06286a10dde 0x1b8c01881bd00c6 0x4ec32584650136 0x7c205fc14b0dfe) (w 0x2fc3af83c50f0a 0x86409d864b08ca 0xd435086ef01c2 0x15cc031809b0dc6)) (q (w 0x1bfc01881bd0e0a 0x1e205fc8c70296 0x3861e3896b0096 0x614039801714bd) (w 0x1fcc03941399552 0xd6409c80c101da 0x86c10b80e106be 0x26c37180bf0366))))) (q (q (q (q (w 0xb8c2e240318062 0x1e14303835f013a 0x1b8c35086ef0722 0x2fe018867d0136) (w 0x1992070c571119d 0x1c1c01a80e100fe 0x27430380bf07ae 0x1adc23180310cfa)) (q (w 0x14c37f875f05a2 0x1bbc04e860710c2 0x19f404d86e30d42 0x482070c5c50062) (w 0x1d1c098820903c6 0xe404180550c96 0xcc2b884630b26 0x384040860703ba))) (q (q (w 0xc433e80bf0e0e 0x4ee01d86b68273 0x21ba09cc0e10272 0x6640268b95096a) (w 0x241c150803300a6 0x1bfc17383c706c2 0x1a8404d86e30272 0x192a0a5c0e10dde)) (q (w 0x9c0968149169e 0x77415082a30296 0xf1c3038361120e 0x1bfc02982e717b2) (w 0x1c1c2b880e10272 0x1b8c35086ef017e 0x2fe018867d0136 0x1b8c35086ef180d)))) (q (q (q (w 0x1eba070c0bf0136 0xb6c16685771776 0xf0c1b089070e0a 0xd435086ef078a) (w 0x320405f809b0dc6 0x192c03f86650036 0x181c03e8593007e 0x19f407085c5013a)) (q (w 0xe432540bf8062 0x17140e780e18406 0x15c405f85e70146 0x4ea09cc0310cfa) (w 0x28c2e2813908d6 0xc433e80bf0bce 0x1bfc2bd808e8273 0x4e438383911852))) (q (q (w 0x26c37180e1006a 0x26430380a30b8a 0xc433e80bf0bce 0x4e401c80128273) (w 0x179c05185c501c2 0x386018867d017e 0x264303839107ae 0xc433e80bf0bce)) (q (w 0x320209cc09b0dc6 0x14341eb854103d6 0xf14579831301c2 0x17143038bd70272) (w 0x2fc2f380a30132 0x26c37180310cfa 0x3202018c6a10dde 0x80c1c140bf80fe)))))) (q (q (q (q (q (w 0xc447a813a81c3 0xffa09cc7050aee 0xcdc19c86c70066 0x1bfa09cc7050272) (w 0x219433e413b8e66 0x52e00d82030cca 0x1ebc15880bf185d 0x11942bd8337006a)) (q (w 0x1b5c18983110296 0x67c104409b8136 0x150438285e703aa 0x26c371835706b2) (w 0xc440a5857b0262 0x265c37f409b8626 0x26e18883130136 0xf420a5c7670059))) (q (q (w 0x7a45a58aa917e6 0xb7c51782d903ce 0x11b42248c250fbe 0x4bc09885c50dfe) (w 0x143435086ef025a 0x1b1a0c2cc8107ae 0x6ce19b83391286 0x1c12070c46501c1)) (q (w 0x2da0dec57505e2 0x7c603181e39042 0x21e2155c2bd0555 0xe141bb42b19396) (w 0xbc623e840485bf 0x1942189c1d30cfd 0xdc218ac01b0a4a 0xa24156434785e6)))) (q (q (q (w 0x19440418ac486c3 0x6c3de43758036 0xcc3ec85b086ef 0xc54187867b06ee) (w 0x19e41588169110e 0x32b41ba801b0ca2 0x62e0c5801b0ca2 0xdc218ac5150f5d)) (q (w 0x454027437586f2 0xe141e64115821e 0x21c4d4861c86ef 0x102c3f5898e8707) (w 0xea6060848c8717 0x11c40b382970951 0xb6c1ab835d069a 0x187c0ce86271126))) (q (q (w 0x162a1eac7710572 0xcdc18183b705e6 0xae40ce834d09a2 0xd342688b610ee2) (w 0xf563b8819d07aa 0x189c1ea840b0fd5 0x1dc40ce82b90c3e 0x268452586ce87ab)) (q (w 0x1fac1db840b0cf2 0xd5c1ae83370606 0x674313834d09a2 0x15c43b882b90c3e) (w 0x22b442f43d587aa 0x674181849d0c3e 0xffe3b882b907aa 0x9a41db8289068d))))) (q (q (q (q (w 0xde446183ff082e 0x151c16a847110be 0xc0c24e861f0c4e 0xf543b8819d0572) (w 0xa5c148426989a2 0x19442b886688523 0xae430b8302868f 0xffe1db8771033a)) (q (w 0xde41ff89bb068d 0x1dc426883d50782 0xffe1d5857e868f 0xaf413486cf09a2) (w 0x101609080128807 0x263c25c83a3130d 0xc0c2a485470806 0xb8413483d5033a))) (q (q (w 0x1dc431382b9068e 0xe8c17983b68747 0x1dc40ce82b90606 0x102c1ff43a389a2) (w 0x1b3c268819d0746 0xae41a382bd04d2 0xafa0cec2b908da 0x1dc40ce861f0c4e)) (q (w 0xf543b883c70572 0x1b842bd8674833b 0x29dc0ce42698736 0x1bfc2bd867c8573) (w 0x91c4e48066857f 0x672169c2d31096 0x15ec5614347967e 0x10c3a6439b98b2)))) (q (q (q (w 0x10ec1ae82688747 0x19142bb8ac2876f 0x16942bb861287ab 0x100e28d84b087ff) (w 0x15ec33b866d048d 0x15ec36a448d8f16 0x15ec36244a98ce6 0x15f435744b18ce2)) (q (w 0x9a225ac2b90cde 0x14740ce44d1868e 0x1a14449837289d7 0x224a1b9c4d10572) (w 0x19e42bb86fb0d32 0x15dc35244ff89a2 0x14f40b387e109f2 0x12040ce8527119a))) (q (q (w 0x14b626882e1077e 0xffe005800f07fd 0x2d7c24a851d0a59 0xf5224ac473033a) (w 0x13441df819d10a2 0x2ac41d38b9e8a5b 0x32c449879d006e 0x2c1c1c18597170a)) (q (w 0x14b4181834d06ae 0x1254248813f0286 0xcdc15c819d0a92 0xde26882db077e) (w 0xde01b84490339 0x67412282391361 0x59a065c4d105b6 0x309a11cc3ff0de2)))))))) (q (q (q (q (q (q (w 0x13fa1c1c40b08de 0x1f0c34483830756 0xb6c0d482bd06e6 0x149c3f085770472) (w 0xefc24082e1033a 0x159c5af423989a2 0x30c063879d02b2 0x32c11c42db833a)) (q (w 0xefc173803705b6 0xe341e2403789a2 0x30c06383d48197 0xe342cf42398192) (w 0x13ac11c89b105b7 0xdce268819d07fe 0xf6c27c8785132d 0x11240b9846d0e5a))) (q (q (w 0xdcc1ae8037033a 0xdce0ce851d09a2 0xde26880370789 0xdc1d3c59d0f09) (w 0x127418183ff0472 0xde268819d06e6 0x8e633c857b0ded 0xae4337857b0d69)) (q (w 0xefe51f823886e7 0x266415f84a91496 0xd342588337089e 0x10ec1ab848d071a) (w 0xdcc0ce84d1076e 0xe441e14037806e 0xd5e2a58272857f 0xccc2d88249058e)))) (q (q (q (w 0xdc0ce878505c6 0x19ec336867704d2 0xede13480370786 0x9a21eac75d0025) (w 0xd5a1ffc0370786 0x16c416382b90c32 0xedc0ce8a3f0cf6 0x1236171898c876f)) (q (w 0x9a433b866d076e 0xefa1dbc19d006e 0x6742588357049e 0xf2c1f2823886af) (w 0x1f745d484070822 0x10ec2a585490a36 0x1bac34e83890f0a 0xffc1db857b006e))) (q (q (w 0x10f21dfc19d04d2 0x6521b0c54b06c2 0x11441b0875709f6 0xfa406687ad0736) (w 0x8e401b854b0a92 0x10ec20e840707a2 0x9a40ce83ff0f0a 0xedc2bd86eb0d3a)) (q (w 0x9aa1b0c19d0a3a 0x123421d81af095a 0xd5c15e875f006e 0x15ec375869d0f0a) (w 0x67413483ff076e 0xefc1b085090572 0x67451f80370876 0x3c400c802884d7))))) (q (q (q (q (w 0x1044284828715be 0x9ac124824f0472 0x12341ab82bd0ebe 0xffc3c2843b006e) (w 0x1bac34e8269033a 0x6625883b70af6 0x1e1400c874f1109 0x15ec34e86eb07fe)) (q (w 0x67421d8269076e 0xa619786888033 0x263200cc3470031 0xf7c3e140f18ed6) (w 0x3c00842399392 0x263c12c823884d3 0x12d407883728473 0xdc00c86850d62))) (q (q (w 0x18ea00cc19d0572 0x16dc3fb813f0e32 0x115c584823915ea 0x96400c866f170a) (w 0x290c205846f184e 0x307c0cc898f099e 0x11541648798806f 0x27244bd800d0012)) (q (w 0x133c01b884b0226 0x11bc6138a4307be 0xde4c782590816 0x17fa0cec0190f5d) (w 0x6433a865d109e 0x11243968a2e84d7 0x2e6c2428674850f 0xd1e28e89768573)))) (q (q (q (w 0x2d2a1abc0070e19 0x195a14ac435052a 0x66c0ea81e9179a 0x17642fc80990a3a) (w 0x105c0cc81b111b6 0x115c34285010a0a 0x66e45b8a49170a 0x2c2431d87210b6d)) (q (w 0xd86342846d15f2 0xdce00d85170f5d 0x133426183d106c1 0x22dc5248b850336) (w 0xe5c085854286c3 0x105c1238457109a 0xd840cc839b8a12 0xf4426686b10d0a))) (q (q (w 0x64337819b0986 0xd1c45b8a49170a 0x6c41cd4361806e 0x1ac434283610bb2) (w 0x133445b8a49170a 0x19bc0cd84c307a2 0x14741a38019006e 0x66e10187ae806f)) (q (w 0xee21a3c1e91529 0x15ac01643618142 0x1b2c10d81ab0d92 0xb6043829302ae) (w 0xb40abc08313ed 0x6ac0568762805b 0x1b2c2b688d70066 0xb601686c50526)))))) (q (q (q (q (q (w 0x31f4093883f0c39 0x55c043402d805a 0x30042fd402d805a 0x1afc2dc809f02af) (w 0x23451b4293805a 0x17ec14980170f3e 0x2a404f8c8f0ce2 0x23601685b90d7e)) (q (w 0x5c03f87f5010d 0x19c400b87f4813f 0x16e404f85fb013a 0x15cc615409f805a) (w 0xa4e36488d70c3a 0x86410b8529034e 0x17ec051867104c6 0x16e404f85db012e))) (q (q (w 0x69c5a9439b805a 0x19c42fd839b17ce 0x27c2ed80a3012e 0x55a04fc02d0b72) (w 0x16e43fa85db012e 0x86c076809f005a 0xd040a540ed834e 0x25c2ed80490ece)) (q (w 0x3b45f38c110bf6 0x126046802d0b72 0x14a40d381a10525 0x1260248219042e) (w 0x236029886107e1 0x19c404e8bbf0bf5 0x16e404f8049010e 0x64412402d805a)))) (q (q (q (w 0x27e0bf85308093 0x131a076c2cb0771 0x15e4076414b836a 0xa4e23288c082af) (w 0xe6e603847f0f09 0x95607f847904a9 0x147c0f3890b1661 0x147c224879a876f)) (q (w 0x8621f2c217077f 0x318433e43e983ca 0xffe2b7842e87e3 0xf120cec2070339) (w 0x140884411975e 0xe446118340800b 0x105e1e286eb0d3a 0x1a741a688e10681))) (q (q (w 0x11d43db441d8dd6 0x105c042883300aa 0x2a5c45d86fe885f 0x1ad423a86f7049e) (w 0x10bc0a28041003a 0x107436286d5066e 0x1b8415e83c7078a 0xf1420e83c6849f)) (q (w 0x6ec4dd8778883b 0x231c00c442f8032 0x316422ac1ab0877 0x221420b8019085e) (w 0x1bfa20bc6eb0d3a 0x1b541bc8617129e 0x77c331841d0d8a 0x105c00c81b5042e))))) (q (q (q (q (w 0x2bac21b41b5878a 0x14cc0f2853b0202 0x2a6462c81a7042e 0x214c1e288490c5e) (w 0x116c31783c71532 0x93c0da83411532 0x6d63708019057a 0x5120efc4791699)) (q (w 0x6ac46b424f81ae 0x65c0b488e2882f 0x61c4e1424f849e 0x14a420a821a883b) (w 0x26c401b44158356 0x304140841e885f 0xb4a21bc9a70a06 0x6cc41242d38896))) (q (q (w 0x1cac2a141b38062 0x1bfc181870488b7 0x2aa2181c56d0ad6 0x2aa2248c14d02a6) (w 0x86410b80eb0306 0x30940778172892b 0x2aa428a8ab081df 0x75422789828953)) (q (w 0x61404d820d048e 0x32042ab85470a1a 0x12b635086ef07ae 0x27c4432844f1111) (w 0x12c425683f08963 0x320428687850782 0xc41eb86a10dde 0x1c14018860e895b)))) (w 0x1bfc1af8c8506ba 0x258c3d70b3a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,160629894382547443879281153818676974141446),(4,1026919682631073927),(6,1026919682631073939),(8,80274013601808),(9,11677450286),(10,807172572689278726433099333704),(12,1572993),(13,516155),(18,133605495595214),(19,5030634340138847922045896944132236),(20,14497112150),(22,14362001441),(24,16241279009),(26,16241320050),(27,9335174030109896605774),(36,864744460943818784),(37,14027128969),(38,133050706042994),(41,132506252288153),(45,9150666050923337351265),(46,828761847775830152),(47,299617459219596615550576746528),(48,127557845917824),(49,12416393279),(50,75264044999737504878420162),(51,1035945575999725773),(61,1085464278965002406),(64,133051444240498),(67,117660630597718),(68,1115162498626862568999740453831568170053533725),(69,614091105678909126246164725967),(70,8892357587951122882713),(71,4722915986902954262575),(72,8486497688185728516296),(77,626473226671329863322577674287),(79,136904768463029),(85,9298276038911934242894),(86,1507475),(87,106663836270726),(88,106664104706182),(89,106664641577094),(90,15234908294),(91,106664977358994),(92,106663970488454),(93,106664238923910),(94,106664775794822),(95,16241631355),(101,139103322112205),(104,1085494517078286505),(110,1035923583082487942),(111,16242106503),(112,549504033309073455),(115,105565599522880),(116,136355079839911),(118,4722875442960026304529),(119,139104395853993),(120,9335137994166656237762),(122,1067478468093370536),(124,1121528813870031014),(128,102266259734699),(129,69823878811473873018044573),(130,21270122678718304475071195484671901728),(131,1089994267609227360),(134,927843786075037774),(136,531473140380483654),(137,1121528813870252205),(138,936852637952909448),(145,5050919227134547062969875196919976),(146,8265105178570498179094),(147,12953395345),(148,1135033563760001135),(153,132504104566830),(154,623996737628375285744263356448),(155,136351925100664),(156,74962329693323309970366529),(157,73148867037286541061120032),(158,1121528813870252208),(160,576514084523606048),(162,131953945788528),(165,1121529913448865973),(171,508960090381090833),(177,139104396042427),(179,8892357587952868163778),(183,1089973376486105234),(184,133606166577325),(185,139104396050640),(186,8929260077801043804294),(189,1974459),(194,8928778137106114813999),(196,9224471048769685340372),(197,12885426239),(199,1026921882191233192),(201,7748497304349169164377),(205,4722915986902752960559),(206,549504033107746878),(212,8302012232500166361208),(217,599232802117735371682177884252),(218,1080934836585889873),(219,599235519286216917704679866415),(220,133052651946062),(222,1089977221353717857),(223,136904298856649),(226,562985691509047338),(227,67074236309554),(228,67074236309546),(229,73450656270314461604733122),(231,8928800659505587011646),(232,563003285104230429),(233,9150620962150102802529),(237,599215572010157218385327554577),(239,1062973769424167082),(240,133054732394574),(241,106665178759343),(246,1013428675495010440),(247,106111462809647),(248,873801143792377919),(250,842258902426329121),(251,9335178535359059763357),(255,1026944424528715921),(256,133603280773290),(258,8265069165717538734161),(264,531472590289027094),(265,1080966173405634672),(266,67076316872778),(281,126456320450662),(284,626472924403067049813839904962),(293,8892357587952868188354),(294,67076384055378),(295,131953946124400),(296,132504104689837),(297,1126032413162070221),(298,5071082778171899337439676534816800),(300,9335174030110903435477),(301,60478508884042),(303,118761685901447),(304,1071983720075485319),(305,12953493661),(306,963883583378350214),(307,137455262777491),(308,107212048482320),(309,554655172902083275097735888928),(310,16308986040),(313,60478508884038),(314,9150593985088197378200),(316,76171255436376744405893152),(319,16711688370),(322,14497276039),(323,626473226634530959020047007932),(325,1080992019110355112),(326,74962256325246109491724454),(328,14832746699),(329,508940845907755025),(330,9224444023323630379214),(332,1126030763894612138),(339,9187577558973267247304),(341,941312800562167878),(342,60478441734214),(343,563000537063768138),(344,15436497070),(346,76171477310776463539830844),(347,563016481593212990),(348,8265006121922442952737),(351,139103322177693),(352,8265069192108703334433),(356,1121523315976560841),(361,616566985757430342801478492354),(365,76473782579687914745897165),(367,619043468453849145890413445149),(369,123709555286161),(370,1116994970424639603),(374,8855446076609974075592),(376,1040455772025512102),(378,9298023757610289201184),(383,117661972979858),(384,133055135768722),(385,1089994813539852402),(386,136349979033720),(387,4722875425365692899360),(388,76473745663674068514472104),(390,72846562295391919676080304),(391,2048241),(393,74961887183145719550451776),(394,4722897970854976249918),(397,16712007861),(398,517964540790063178),(400,73144735002669769000730671),(401,5050916748228279694518374927654944),(402,7084067686645966045206),(403,508960090113040416),(404,5050916748227246654317405447618592),(406,74962293209714411527741616),(407,14497276099),(415,9335142504911968256201),(416,138555110064257),(419,9335178522163913646253),(420,9150188608887213006881),(425,8412692696941886718105),(427,133053390569607),(429,75264524642111066270613657),(432,4722803382616404271133),(434,797228950647980079),(435,5132066197314019215469570044534936),(437,576523981604839483),(438,436899747295928349),(439,1121528814205796521),(440,549489738181656650),(441,576525631207882811),(442,995362593965752394),(443,4612235520809953320989),(449,136905372786883),(453,75264635367613155478610114),(459,1126032412826509485),(461,9335079445720152088721),(462,1080969473349263407),(464,436899197137412125),(465,1080977719686602801),(466,4501537040870077489214),(467,76473450448213248235479234),(468,1135041812513890473),(469,56630687957071),(471,563016481593065532),(472,4722915988552020713534),(473,132506655146153),(474,9335174022963675128002),(475,1139540460647653546),(476,576514084792041504),(477,4722915986902954598462),(478,1094501165839007878),(479,1139543209426755765),(486,549502382632558679),(488,16242229475),(489,1761337),(490,1044962122310074414),(491,16913416315),(498,9335137974922719486133),(499,1026942225639678146),(500,139101174456496),(504,133053792870464),(506,74962330049162661013184601),(508,702645114417717281),(509,1035946125621051539),(511,563003285641101341),(512,9150593984536695742522),(513,1139544862452629714),(514,783686812463136806),(520,72846562295389720652824752),(522,138555176788155),(523,12953526400),(525,127008090284167),(526,75264487559447543501152423),(527,1080992019110232232),(528,118210050777151),(529,1532079),(530,2596450520792954240776186964074513),(532,16175128763),(535,626472924403031006171333394510),(536,73148498557346153529540788),(537,133053457252380),(539,623997044435203780252201066680),(541,12349448321),(545,1121524411997741135),(546,8855306451275415355536),(547,562985691509096496),(553,1008911879848984609),(554,136902151086209),(556,616566986126356214876518875309),(557,5132068671078255808574536720703520),(558,102264380375163),(575,123708548259985),(577,137455330025667),(578,1008889889078911009),(579,4888650044064862661540323073261762),(580,1035896640617848925),(581,5132068675008150652491811234914498),(582,9335079445721628819601),(583,75566756128538821578539185),(584,8929309605300572397682),(586,9039994573342993907826),(588,977343248056573984),(593,869298643609649198),(595,508960090381475872),(596,1089970077414260859),(598,73148314058376916279115823),(599,1085498367650832557),(600,599230989098269595084916269103),(601,9150679567773560094854),(606,995357646566055968),(607,9335178533709792256157),(608,76169189261416255499747360),(610,9224493566767822184658),(612,136904567431383),(617,1139547061408506029),(618,1761343),(619,1135041812513841332),(620,76171551124784806201032882),(628,132502896591017),(630,16174760059),(633,9335137993064728445102),(634,7084387477404552478753),(635,133055068455078),(638,76171551088753258255237254),(645,1035941176476033082),(660,16711688380),(663,14429692049),(666,74962367014717751138255046),(668,8929260075600678600838),(678,1360019),(682,4538335941879778246681),(685,549474892626870301),(689,8855121781696299016225),(704,1026942225639629000),(705,3187015),(706,130855844044995),(707,7895990143215137570841),(708,131951127027759),(710,9798991939),(711,1139547611231617208),(712,126453636186214),(713,133050705952882),(716,1139547611231781052),(717,131951194325104),(718,139104395927753),(720,75264524628598619060584605),(721,85771705958428),(722,136349240836216),(723,614090803816416128957951393926),(724,5387097861541171830809),(725,15369126022),(726,1121530463808970936),(730,563003285842886688),(742,83572682702872),(758,130857387704489),(774,1044962122311327951),(776,102264380375098),(777,105562915258432),(781,113259496652878),(782,963869287847886934),(784,9798991962),(785,123155101302880),(786,136902151209136),(788,1040448076316729523),(790,12550791302),(791,16980533486),(792,1135006073687965820),(796,1121522216330772632),(800,1008911881324986431),(801,1080969475363045439),(802,1116991675178483832),(804,864776900026572833),(812,7084234351721170542649),(853,136355683942519),(862,132507124932816),(901,864786795631353905),(902,133053390569618),(903,508960089509019718),(904,131956832059503),(905,133056410632327),(906,4612203982418153529373),(907,131956831797359),(908,4722659247634904252433),(910,9298023790046486437952),(911,7084198295981418356761),(913,133606233923782),(914,9150666055327893569670),(915,1035930730310557830),(919,614090803816416130059610947782),(921,508942495779250208),(922,1080949679992873053),(923,8855301932278463569979),(924,1458215),(925,7084346957107501006992),(926,864787345521254433),(927,105565599940671),(928,136354878636151),(929,621521163913794005111881080892),(930,123160135016604),(931,102266258858047),(932,38690090632493787752112145),(933,4612217503663067455550),(935,14430118089),(936,563017027993165866),(937,76171181906078687809724464),(938,4464621029226963279897),(939,1139548161054187691),(941,8892357580805304238225),(942,127558852821167),(944,132506252411087),(945,117657543163990),(946,136904298741913),(948,16174817449),(951,16912957563),(954,138548264091772),(955,113261375807632),(957,76473782579687914745594029),(958,9335079445721628926146),(959,1040449725382910154),(960,123155839500384),(961,4612122903329330561049),(962,9335079445721964413122),(963,9224462037722139820202),(964,1085491219147604039),(965,1080980472493310064),(966,76473782548160517324259532),(968,69820188958170200666505248),(969,123151745400878),(970,8412728724089973891266),(971,9335174030110903509197),(972,7822338331541016559750),(973,1139548160517415093),(974,139105000005852),(977,139101174358189),(978,15503605935),(979,136902151217333),(980,1121530462063755417),(981,16711565465),(982,136903694655654),(983,576527830432464958),(985,14315123807345938333762),(991,16980492475),(992,137455262802098),(993,8892357587952331268290),(994,12550455386),(995,1117019165250478158),(996,1761475),(998,1117025761380720704),(999,1089988770453708864),(1001,133606502359210),(1004,508963388580814865),(1006,1139547611231748312),(1007,139104395796656),(1009,623997044361407791257462661287),(1010,138555109933185),(1011,136355549806721),(1012,864776896872398881),(1013,75264524646614667106132162),(1014,589328375773548755368344617158),(1015,132504104575133),(1016,139104395731117),(1019,8265069192107898028065),(1022,1134992872366907451),(1023,864770299802632225),(1025,68917073748281861346967709),(1026,9297942725251046023214),(1027,927847083804196911),(1028,864786795765743679),(1029,1085491219147604166),(1030,13020315782),(1031,14429601926),(1033,702645110793838625),(1034,1135044561695826115),(1035,118761685950611),(1036,1117024662808698958),(1037,133056343752823),(1038,1126006022265544874),(1039,16711983288),(1040,12550865043),(1041,977351494393888800),(1042,576514084792107040),(1043,138553498763357),(1044,9150593965844059193473),(1045,1135039063399211180),(1046,4612122917624928018464),(1049,12483526791),(1050,7084382987553988771984),(1051,106664977121414),(1054,4722659249284238778385),(1057,38690238436167345779466269),(1058,9187505488733838868674),(1059,4888650045273050160951217225138208),(1060,139104597057709),(1062,139104396001450),(1064,139104395952309),(1066,626472622208469602207538938050),(1067,6973445756352802979872),(1069,1080977169931051089),(1071,1085491220020134095),(1072,8412728729037172129949),(1074,9335178535359059861691),(1076,1035951073422860384),(1077,562999985160208413),(1078,9187505488733100589209),(1079,614091106047893552814687387848),(1081,4722803382616336891921),(1083,1035929630799093894),(1084,126455783997574),(1085,7084252354570109820987),(1086,136903627759817),(1087,8264798944239116623897),(1089,118211594215559),(1090,9335174022963675136194),(1091,105562914799680),(1093,1094505566838505638),(1094,8412728726839155589314),(1095,1359929),(1097,9187505493132019597506),(1098,37783433413511580656353362),(1099,1116998273120706712),(1101,596759038729620383174513614880),(1102,126455515340934),(1103,1117024664419311718),(1104,5111783787408652626005325860470984),(1106,1035941176878686272),(1107,126457662529626),(1108,12953493680),(1109,1026919683100868776),(1113,74962293182703810289180872),(1114,9298280542513307254996),(1115,136905372663977),(1116,1117019164310954048),(1117,16308986022),(1119,9150233649832362909775),(1121,623997044361412295409798979800),(1122,1597526),(1124,12953518249),(1125,15101296841),(1126,1139548160517677269),(1127,576527830432464955),(1128,8781690634858846077094),(1129,136354878759031),(1130,8265109705263627640865),(1131,16644579456),(1135,4722659249284775673885),(1136,76472970819354333613318338),(1138,553978492321464352),(1140,136905573990569),(1142,133605831098555),(1143,12349513875),(1144,123709823754385),(1147,64986847061129094714630169),(1148,1071983718934585510),(1149,136904298914002),(1150,138555109933249),(1151,4464404833902378024992),(1153,4464621029226359300121),(1155,8412728726838417309849),(1159,16309403835),(1160,1139544862452711644),(1161,127008023134415),(1163,900821639964467334),(1166,139104530342119),(1167,134156727894203),(1170,9187564043225576104141),(1171,1990887),(1177,1085495068646342861),(1179,1035925232752582790),(1183,9298280542513911234761),(1185,127008090284239),(1187,11342651527),(1191,1990894),(1192,1990863),(1193,9150598488137800417432),(1195,9039931538342447481026),(1196,4612231017210325721117),(1197,4612185971318447603792),(1198,4611978784841914384401),(1199,15101239504),(1200,16779157731),(1201,1990897),(1203,139104932921525),(1204,133606166700245),(1207,1094473127419191359),(1209,114363102503110),(1210,136905573990553),(1211,16779190479),(1212,4612235510914348630090),(1213,124806650757288),(1215,69821923019667123774914592),(1221,1121520017039089872),(1223,1121530463808970968),(1226,1761464),(1228,1139547611231781084),(1229,1121528813870096557),(1231,139102986395821),(1234,1080992019110232231),(1236,1139547609687875765),(1237,9335174029561080512725),(1238,614090803336724210853124178064),(1239,1121528261564022928),(1240,9335137994166119268546),(1242,1126032963588931754),(1243,4612122903329330561056),(1245,1949883),(1247,9335137993064527020204),(1249,9187577558970179903655),(1251,124258639896751),(1252,1121528814205984976),(1254,1126033512673747122),(1255,16779190503),(1258,616567590700032066023480500418),(1260,139104396050608),(1262,9187564041576979857602),(1266,6604483882421463040082),(1267,126457662529583),(1271,16308961427),(1272,1139540462862344379),(1276,75566645439067178522755244),(1279,7084234324780115484736),(1280,1085498366040080557),(1284,1126003273486385299),(1286,38688024583651682276286481),(1289,1089973376150290567),(1293,1026919682631073959),(1295,102264246067216),(1297,12148162713),(1299,76171477315283916290687186),(1300,121510330310792),(1301,121510397894802),(1303,626473226450018471840713294012),(1304,9224444023323630477517),(1308,66498742345067553988214924),(1309,837755300987248698),(1311,2072807),(1312,14430126215),(1315,12685058214),(1317,4243215057748501389391),(1318,9335079443521531822237),(1321,9224444017824461439150),(1322,2072687),(1323,72542670466864250772357264),(1324,9150548929847785488503),(1325,8892402627796627038377),(1329,1035946125889749126),(1330,133055471313042),(1332,15503655087),(1336,8929260061855977717894),(1338,138553566240924),(1339,2072783),(1340,76473782561663618685304988),(1341,626472924476817976968210743453),(1342,1695931),(1343,15369437304),(1344,125908511481958),(1345,596750272947444991838423187624),(1346,9224457528623343550638),(1347,1089997566144528530),(1348,130857387704455),(1349,118761685672083),(1350,9187564047074940698790),(1351,68917073748281311054282909),(1353,38688024583653881232490513),(1355,517963990832963654),(1356,16980123829),(1359,8412526040113757872262),(1361,1126032413161791658),(1364,1089970077414260850),(1365,8929151952371149840465),(1366,73147133340642768407642226),(1367,8966153565948462915718),(1370,71939498793112749145948328),(1371,4501523521274766909527),(1372,8965982409368863293504),(1376,123154295685178),(1377,864790096045736000),(1378,105564861513792),(1379,1085464278964977830),(1380,139104530260149),(1381,1117025214175510701),(1382,134704335896755),(1384,11745247248),(1388,1094505566905884838),(1389,7084360467906450227263),(1390,14429601937),(1392,14429921343),(1396,16779108527),(1398,9224444017824461447343),(1399,138553297805468),(1401,8412728724089973784721),(1402,1121528814205984944),(1403,1071986469122949290),(1405,9187577558973266985127),(1406,1008923428546789520),(1410,72846193360509896266252482),(1415,133606166700233),(1416,9298285049412207788210),(1418,136902151127206),(1419,8412728725739174199490),(1421,136355684073591),(1425,8412557571908487667847),(1428,864786796167815192),(1429,1080981022584717456),(1430,7896134288640320413774),(1434,14497276051),(1435,8929233021562488823895),(1436,1139516820946280621),(1437,2072751),(1438,562985691509030944),(1439,2072817),(1441,4722929486155488034848),(1442,16779190447),(1443,4353827965996922167366),(1444,4722803382617142657056),(1445,9224444023323630354636),(1449,1507463),(1451,9187505493131415617730),(1452,4612231017210392829981),(1453,14027440331),(1455,132507124932784),(1457,16711688368),(1459,1121530463741477039),(1460,7084252339176946802713),(1466,9298280542513306992820),(1467,4722911475606074622008),(1468,134156727935186),(1469,136904432885932),(1470,136904298914000),(1472,1026919682631098536),(1474,927840490828922958),(1477,139104932995265),(1478,1139547611231748280),(1482,15503737016),(1487,1035926881885814886),(1489,139103590383803),(1494,16711983320),(1495,72846562277375322143342768),(1496,8855301948225745174700),(1501,131955220668463),(1502,12349464745),(1505,833228057832972320),(1506,16308985991),(1509,1121530462734844057),(1511,562985691509096480),(1513,69821923019667123640688672),(1514,9187505493130475708561),(1515,8412728726287990104209),(1518,76473782494109624274878620),(1521,9224466535823403532434),(1522,1990831),(1525,1121529912375124149),(1530,1134986277444886544),(1531,3578961118364319481888),(1539,8412728728487013326993),(1540,1139547611231649980),(1546,4612194960923368480800),(1547,833234654902837280),(1549,38689684804132413553106976),(1551,1121528813870317752),(1553,9187505493131415535773),(1554,139104395854000),(1556,132506252443793),(1558,8892402627797768069296),(1562,4612231007314721300512),(1566,810742502202146832),(1569,1117025762320244814),(1570,139104529899693),(1571,1139547611231264925),(1572,123153557487675),(1577,810742502202245148),(1580,1080962878159519856),(1582,9187573055923462537397),(1583,9335178530960006799548),(1587,864793391291850816),(1588,1026919682966642856),(1589,1049464069583937707),(1593,75566829870472521126871208),(1596,138554706968699),(1599,8855301930079440609313),(1600,16241868923),(1601,102264782938136),(1602,133051108515864),(1604,1080990368768385136),(1606,76471679380617293550944424),(1609,139101174341777),(1611,9298122867041077305433),(1615,1135033564296872055),(1616,8486186877131357364311),(1618,7896044216647773003834),(1621,6789212565475876470904),(1622,1892539),(1623,1035946125889749176),(1627,1117024656970113136),(1635,1089997567486255182),(1638,113262180917326),(1641,8855504605810728960144),(1642,136905640911029),(1648,1035937327380496551),(1654,13020627090),(1657,16309043384),(1659,56220806559247735596744762)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2527757 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x67c25882550c95 0xd741af8705190a 0x32042ab85470a1a 0x192a12ac0310d42) (w 0x8c03c435f9676 0xfc41078199008e 0x241c01885570a8e 0x1714350823b0dde)) (q (w 0x8e23f86ff1556 0xf5a258c3910789 0x95425644b59676 0x151c44988d6895b) (w 0xf5c37786a1071a 0x9541e344c7878e 0xf5c3c284c707e2 0x320212ac6ef0d42))) (q (q (w 0xf02263c4771376 0xfc4256c4ad04aa 0x67c2848704899f 0x134601887330332) (w 0x9f426880230bcd 0xe243c283e70f2a 0x6141eb86a10dde 0x8e26786ff07e2)) (q (w 0x116c22789070785 0x1a8437785470a1a 0x13ae37f803107ae 0x134613d827d09a1) (w 0x1434175844f08b5 0x116e37f83d70a8e 0x116c579809b0919 0x14342758c8509a2)))) (q (q (q (w 0xc41eb86a10dde 0x133c01184c70dfe 0x215c143402387e2 0x155c2a3850d05c2) (w 0xf5c23681850dde 0xc41f88023095a 0x26e12a83c48047 0x28bc1f3827d00c1)) (q (w 0x1bbc2a3850d13e2 0x320401181e50d42 0x862030c09b07ae 0x9561c48af314ae) (w 0x954170c49510c9 0xc3c04d806108a2 0x143408d802303ca 0xf5c35086ef1902))) (q (q (w 0x3b2011c3d706be 0x2a405f86070702 0x1bfc09c85470b8a 0xf5c64088511352) (w 0x18601186e30dae 0x181c15e838106c1 0x150c55481eb01de 0x151c2868449133e)) (q (w 0x1b8c36b83d71902 0x29f40f0409b8046 0x8c37180bf8586 0x18404d86ff1902) (w 0x181c1c080a10772 0x1b5c640854700fe 0xb82030c0230dc6 0xfc44cf81e50a1a))))) (q (q (q (q (w 0x18664083d700c2 0x26e1eb83e91901 0xfc40c2803d0c95 0xb0c2e281e10136) (w 0xaf461286ff0596 0x4b401186e307ae 0x8c37185470772 0xee201ec06106f2)) (q (w 0xde401186e30a8e 0x154c08f409b80c2 0x3dc2ab8013007a 0x309405f86fe807b) (w 0xf5c01186e3057a 0x1b8c2a383b91902 0x2fe03083790046 0x7bc40e8aad0c95))) (q (q (w 0x1b8c2a3850d1412 0xfc40f280bf0046 0x171208fc3d71902 0x2e0437f815101da) (w 0x1841bc86ef0922 0x320408f80fd017e 0xfc401186e30a8e 0xb0c01d81e081db)) (q (w 0x1b8c240815d0136 0x3fc07e80bf0046 0x3b40608c81023e 0x26c1f286fe8137) (w 0x32041f881e501da 0x6cc57e409b87ae 0x9640aa80ef0e0a 0x1fc1db839912f6)))) (q (q (q (w 0x26d41e882971362 0x151c286803d109a 0x1b8c35086ef1902 0x2fc03083790046) (w 0x10ba01ec3d70892 0x1dec1cb85c510e6 0x143401e81e9029e 0x1bbc1eb8c810a8e)) (q (w 0xde401186e30d42 0x26c10380bf00c2 0xa5c03f8398807b 0x114429f89b5062e) (w 0x320428681e901fa 0x8e030802307ae 0x56c0718bb10329 0x26c103803d0046))) (q (q (w 0xc46408423017e 0x79c0f484a88047 0x105a01ec3d71902 0x79410b40618a8e) (w 0x18603083d71902 0x26d402082910a85 0x12a407e84510176 0x1a341eb850d007a)) (q (w 0x5a40bb80230a2a 0x28342dd403d9902 0x8c28a85470066 0x4c03083f10262) (w 0x32043e28557096a 0x1b5204dc0230a2a 0x6b4642809b13b2 0xf5c01e80eb01e6)))))) (q (q (q (q (q (w 0xf60cc80230a2a 0x2d4c01185150c41 0xf601e8c8102d2 0x7410781990319) (w 0x188401985bb025e 0x155c25a80130106 0x1841f8803d0a8e 0xf601185151902)) (q (w 0xf404e807f0bf9 0x20c31080330b76 0x1841f880230a2a 0xce40a040239902) (w 0x18609f88aa807b 0x1eba04dc47915d9 0x1c5c3d740bf8046 0x3be192867081db))) (q (q (w 0x47e1c6851f068d 0x2a8a09cc46f1519 0x80c0c541518a4a 0x2ca4320858702ab) (w 0x216c10286e082b7 0x207c0d8863882bb 0x63607f81de830b 0xeea0d9c1651445)) (q (w 0x29fc0c741df89ba 0x1a120c7c4e70356 0x275408941e18b0a 0x69462e41e7818e) (w 0x36423e88d083df 0x6c53e8632840b 0x73430842558c76 0x2b400d8b530a52)))) (q (q (q (w 0x235c0d581910356 0x79420a41cd8a9e 0x7340aa42598a52 0x95602181cd84aa) (w 0x6c12a80830cad 0x73412a803f0c36 0x2ce45f287e2839b 0x29a4067817d1956)) (q (w 0x139c0ca819116ce 0x14a212ac8d70356 0x43c6554291948e 0x86c0718444852f) (w 0x49c0bc829681c7 0x6ac27385290436 0x235c12a89ae82f3 0x9540bc819084ab))) (q (q (w 0x191212ac8d70356 0x324c14bcc590ae6 0x49e1a081271532 0x954093817904fd) (w 0x5e406780e282f3 0x33e0d38195034e 0x95440c8a770681 0x111420e8a4681c7)) (q (w 0x6ac22a8c590a52 0x38c067817904aa 0x33c0bc844484ff 0xb2e59d80e30356) (w 0xb860d5843b0c61 0x52c58a82811349 0x2bea0a5c16517d6 0x10da18bc1ab19aa))))) (q (q (q (q (w 0xc5c58a87ad02fa 0x29a40d582e10296 0x15b416584450356 0x33c07181ab04fe) (w 0x32aa067c25502f2 0x6ac58a82910876 0x291c10b40e389ce 0x15ac318414b8342)) (q (w 0x5340a581798c8a 0x7843b083c5175e 0x11c407187e505aa 0x53465540e3819e) (w 0x6ac58a814b0436 0x33c07188d709ce 0x266c4a8812281c7 0x139c31281911956))) (q (q (w 0x53450d41238356 0x48e0d5881f0246 0x48c0bec7a70a51 0xa841f984928247) (w 0x98c53a839f0fda 0xf1400e8937153e 0x11c416a86bd12be 0x48c46b87e5029a)) (q (w 0x3a421682ba842f 0xb5410b8c2d092e 0x38c09188d70fca 0x38e067847112ee) (w 0x38a074c3030e0d 0x20a2071c0cf0ed2 0x2e2c3b487f11532 0x38c5c588d70247)))) (q (q (q (w 0xe9c1e24217819e 0x11c416a86bd0efa 0x85c16a81e104ab 0x38e067847101c6) (w 0x1da43f88a991709 0x1ae210bc0e3019e 0x2e12131c8d70ad6 0x14a410d87a7029a)) (q (w 0x1aec13181ab0ed2 0x38e07180cf042e 0x33c07181470435 0x2ad43f886ba842f) (w 0x6840d581a704c6 0x11cc0a38b5f042e 0x280210bc0cf01c6 0x6840d38ab505aa))) (q (q (w 0x98e239814716be 0x98c3f2862f09a5 0x6ac0d388d7156a 0x11cc0a38b5f0342) (w 0x38c0a382170436 0xfcc4d240cf819e 0x51e28883b081c7 0x2c405a822b11d9)) (q (w 0x11e41fb83bc8343 0x148c003819704ce 0x6bc0ca421782d6 0xf7407a40d381a6) (w 0x155c2aa826a81eb 0x6f60de801884c7 0x6a2133c2411265 0x130c20141a9868a))))))) (q (q (q (q (q (q (w 0x6fe16881be84d7 0x26a13fc47515b1 0x3f40a8409b8a4a 0x49e093801882a3) (w 0x1c9a148c1a311dd 0x15ec18342bb800e 0x79e1c181e68597 0x74a091c1230031)) (q (w 0xe0c1c541d38aea 0x8e61c1823885a3 0xd6a170c6bd10dd 0x15e40a043038706) (w 0xc5e003889c860f 0x22ca045c2d50115 0x14743c643258476 0xc562718314868f))) (q (q (w 0x672189c0190625 0x2e2c217419d8036 0xd7e2bd879086b7 0x10921b0cbad1141) (w 0x15f408242c7858e 0xe261018c1a820b 0xe2e10380190419 0x77a0e9c4e703a5)) (q (w 0x90c19241df8ae6 0xd1e2368346864b 0x1f9a143c51d050d 0x48e46b88fd0246) (w 0xcb20dac8bf0369 0x45c3f887ef14ea 0x33a196c14d0432 0x152c19682bd04b6)))) (q (q (q (w 0x1c3212dc8d70246 0x10e425783ef0a9a 0xa242368acb129e 0x45c085825104b6) (w 0x52a128c14d0432 0x153c0bc88a906ca 0x4cc235876911ae 0x32320bcc0cf04a2)) (q (w 0x2a644bd89bf03ca 0x4cc08d876902f2 0xeac364413384a2 0x28fc44f899502f3) (w 0x48c1d68127036a 0x4cc1a080cf034e 0x79646b857311ae 0x2654128c3ab0d89))) (q (q (w 0x69c51f889f03ca 0xeb409381b50682 0x4cc46b80cf0246 0x796128889e834f) (w 0x940f2857302f1 0x1474269889f0a86 0x1e8c10c8cd3147e 0x2a640d3829703e6)) (q (w 0x235c0938341036a 0xa9409183ad0266 0x3340ca4123819e 0x4ce0c78122824f) (w 0x128a071c27701c5 0x61c4e184430242 0x4cc0a580cd013e 0x86c0968529021e))))) (q (q (q (q (w 0x33e06781230356 0x96400d86551729 0x2bec06781230356 0x43c099814b030e) (w 0x48c29481ab0436 0x33c0d588c8819f 0x2d8c09140cf8246 0x1b9c289865c821f)) (q (w 0x54c0be81328297 0x33c091810f029a 0x43e27a865c819f 0x124a091c0d905e1) (w 0x112c14a849718d6 0x67c33341338532 0x129c337414d8ba2 0x19cc340815386fe))) (q (q (w 0x4cc1a341798cf6 0x302408b89988267 0x5f659e86e6822f 0x16d20c3c37f0d75) (w 0x774334418f866e 0x7da0d3c7fd0be2 0x61c35641ab8996 0x1860a18060830f)) (q (w 0x6d635c84670df5 0x3d621a80f5087d 0x796170834b0781 0xf02052c0a50281) (w 0xb443f581bf12ae 0x6fe20582d504ce 0x7de33d84610cf1 0x1a8210cc2b3091d)))) (q (q (q (w 0x121a10dc6550a2e 0x21a128c31107ce 0x146432f4087819e 0x2b2420f42598da2) (w 0x7ea060c0c1013e 0x964526825b819e 0x143406084c30906 0xdb213bc02309da)) (q (w 0x1f4c07382a7066e 0x17f413b87571092 0x13b41bc85190d9a 0x120c12c8785149a) (w 0x14ec011850d0986 0xa9c050882284ef 0x1d5c42487d301ce 0x8c26185470a1a))) (q (q (w 0x9dc2f8865d04b6 0x13b41bc853b0182 0x120c12c8785149a 0x96e011850d0986) (w 0xc441858b791355 0x29343c2825b14f2 0x130c24184ed04b2 0xc2212dc0230a1a)) (q (w 0x163c13bc8e9034a 0x120c3a284511126 0x8ec011850d0986 0x8c2cc825b047e) (w 0x8fc13b8a7a8513 0x1434261848304b6 0x8c2cc828908a2 0xd445bd818884ef)))))) (q (q (q (q (q (w 0xa2453d845104ee 0x143426184830b32 0x96c11f823d0046 0x13c24288e4847b) (w 0x3ac0fd809301ce 0x75401183090376 0x143429d879b0332 0xd740cc82628127)) (q (w 0xae2075c351010e 0x82c2e94115822a 0x7e40f9811501d6 0x9ec1ae82830126) (w 0xde42ab854706c6 0x6640ea825b047e 0x2742de4093847a 0x3ae32485ff0cea))) (q (q (w 0xc240fc88850e89 0x24c3ee88e904fa 0x143426184830f36 0x14ec12d823f0046) (w 0xa042c74093847a 0x96c0498b8d022b 0xb0c33740938046 0x24c3b741bb8cf6)) (q (w 0x7ce225836e8127 0x224c0d7896106cd 0x1e74474886d108a 0x113c28684c30906) (w 0x24c011876f1332 0x27c08a80c083f7 0x11240fd830902fe 0x45c4cc8c090f3a)))) (q (q (q (w 0x143401180930ede 0x22204fc1370127 0x6c45e5408984e2 0x45623086e88183) (w 0x1d603c818100e9 0x1e633686770f09 0xe4430085f70f09 0x60626188e8826f)) (q (w 0x7ee2fc81d70cdd 0x114407e83d10f0d 0x47e08f851f147e 0x80410b8bc50341) (w 0x47e0f4811f121e 0x80637280a90b8d 0x24fa10bc007155d 0xa7409e423d893a))) (q (q (w 0x904169425b95ea 0x2eb40bf830884c7 0x5fe604858f0302 0x172c2ef80a10ba5) (w 0x9c604c85fe8303 0x222a13bc8610789 0x2f14073427b88ea 0xc3c163867a84fb)) (q (w 0x62c00986790032 0x7c13d852104fa 0x1c443803f003a 0x5fa00fc0330b62) (w 0x28c41a34117822e 0x5fe236851d0892 0x9f64b48b0f048d 0xf600c803d0cfd))))) (q (q (q (q (w 0x982052c2c50149 0xce4088426188f6 0xa0e1478a528503 0x172144c0071425) (w 0x4642a2405d8346 0x197204ac1f9012a 0x29f43b741199892 0x247c12c429594ee)) (q (w 0xa5e1ec83df0046 0x5ac476805717c5 0xace67083328533 0x7fe5d681ff078d) (w 0xf1c60382a3120d 0x17e02f819a8547 0x4e20cdc3af0c15 0x142215cca1b12f6))) (q (q (w 0x244a168c41914b6 0xb4e02080b505fa 0x1cfa178cca10dbd 0xfc30842fd80fe) (w 0xc2603f807d0036 0x35e0cb80d70c59 0xa9404180b5138d 0x1992185c03f039a)) (q (w 0x28ec28883cd17ca 0xc2c26a80870612 0x148c16f43098036 0x17bc2a7864b12de) (w 0x149c39f818b100a 0x18f216fc1550612 0xe1416f83cd09aa 0xc240aa85110bde)))) (q (q (q (w 0xb7e067830905fa 0x164a17ec56f1685 0x33c0aa864b007e 0x35c325430980aa) (w 0xc2400d866502aa 0x640e78309819e 0x19f40538048839f 0xc241904049819e)) (q (w 0xc2e06780190c96 0x1c1a187c46b039d 0x1b5c024837f167e 0x192c1848035036e) (w 0x12601180cf0032 0xc4660f80dd0329 0x2f3c33282bb0175 0x44c067867d0d42))) (q (q (w 0xc440cc81a51552 0xb6401b82d10e0e 0x97c18586ff08e2 0x2cdc1a186c70e0a) (w 0xeb41528049066e 0x33c33e85e7014e 0x33c0e740378046 0xdc18786b68093)) (q (w 0xde06780230c96 0xc240cc81270525 0x29c00c87190c96 0x192c067867d0bce) (w 0x562093c0370b8a 0x16b460f81730752 0x1c1409e840b0226 0x33c33e8199033e)))))))) (q (q (q (q (q (q (q (w 0x73e32584690df2 0x5642d683a9183d 0x102c0898173106a 0x73c38c4113827a) (w 0x179c0538019057a 0xdc2e280cf0cfa 0x4f632581270dfe 0x9e212fc0a70e91)) (q (w 0x1c1408982cf06b6 0x11a437c813d04be 0x6432586a10dde 0x33c33e85e7014e) (w 0x49c37f80370b8a 0xa5402441138d6e 0x11a089c6b70226 0x29c052871900da))) (q (q (w 0x6432582c5025e 0x44c2e280cf0cfa 0x76a01bc5e7006e 0x179c2e280a30032) (w 0x1eba023c0cf0cfa 0x11c0e7806d852a 0x64184803505aa 0xdc37180cf0bce)) (q (w 0xc2401a806c808f 0x11c37f84650032 0x2fa023c0cf0c96 0xd402386b708d6) (w 0x33c32580190612 0x64184820e808f 0x1b6067867d0062 0xf12052c4110ec1)))) (q (q (q (w 0x1b8c35080bf861a 0x11b4036812d006e 0x11c01b86e305ce 0x19f4018864b0276) (w 0x2b40264037819e 0xde02380370332 0x257c01382a1073d 0xe6c23f8c070546)) (q (w 0x1bfc2e282e7011a 0x1bbc0968131025e 0x33c33e864b0d42 0x32b43324027806e) (w 0x33c33e8019107a 0x11a437c81bf004e 0xec2e2808d0c0e 0x119437f846b0d6e))) (q (q (w 0x1bbc35080370c96 0x9c0118048804f 0x7742198664804f 0xde067867d03b2) (w 0x19f40188309041a 0x1712023c0cf0032 0x192c18480811526 0x33c33e80310032)) (q (w 0x2241054049806e 0x11c1c383ff03a2 0x18ac01b80490c0e 0x6418486ed0d3e) (w 0x33c33e80310dc6 0x2cfc0db4027804e 0x6401387070046 0xc2401a864b019e))))) (q (q (q (q (w 0x6f407486e2804f 0x9c184897e806f 0x199438381d9006e 0x11e28987ae806f) (w 0x12661287df050d 0x2ba2026c1770f49 0x25ca036c0270a4a 0xdc33e4081859a)) (q (w 0x1b451f8031019e 0x1be423381b88063 0xd43d780270062 0x8c06780190612) (w 0x33c0b48ac4804f 0x15440640318f4a 0xc43d2866d0e26 0xc60678635019e))) (q (q (w 0x29a454480f31571 0x9fc1e7847d019e 0x18d401887a501b2 0x11940fb8031819e) (w 0x29dc2f540358902 0x1dfc2f185dd028e 0x17842eb888d051e 0x7341a685e90ae6)) (q (w 0xc9404540378bb2 0x1794230803680db 0xa3c3bf85e300da 0x22341a685d90f2a) (w 0xde1a285e10bae 0xf4c204857316ed 0x178c1a685e9066e 0xc9422581e480db)))) (q (q (q (w 0x1b42f2846d0f86 0x17842eb888d069a 0x15ac278406d868a 0x215426d85eb0976) (w 0xd2c19b8927004e 0x99c203834d0bd2 0x17842eb8345111a 0xadc013408980da)) (q (w 0x1794231834d0bd2 0x289a01bc0370112 0x149c01b85350656 0xd141a5834d0bc2) (w 0x215201bc08900da 0xd1401b85eb0c5e 0x175c1a6806d08ea 0x174201bc34b0bc2))) (q (q (w 0x1b401b801b195a 0x2c1417b8330806f 0xa1459a85cc80db 0x1d3c1754089806e) (w 0x23341b4408b8536 0x3a628e84490b3a 0x1eca079c27b004d 0x1732089c37b06fa)) (q (w 0x81c0c0803300fa 0x14840134127890a 0x4f64b180268277 0x51e09380cf0ba5) (w 0x26e11682290135 0xcc200cc0cf0031 0xb540524169959a 0x5de25b8026814b)))))) (q (q (q (q (q (w 0x89c114880b0d09 0x6de31780268303 0x9a0dccba30cbd 0x253c01341bd924e) (w 0x74600c87ae839f 0x11a0edc217004d 0x49c2e940478032 0x7de16f866883cb)) (q (w 0x1ea103c2f31129 0x641b9407b827e 0x645dd8372841b 0x5be24e816e841f) (w 0x9a0b2c165004d 0x641044217879e 0x97e24e83008413 0x20920a0c0190281))) (q (q (w 0x146c01342678032 0x9ee261802684f3 0x9a13fc2f7004d 0x12ac013428785f6) (w 0xa6e00c852a8527 0x9a151c0190771 0x5b4013416b82d6 0x82e00c820a82db)) (q (w 0x1f32162c49d0f9d 0x12741e842cd893a 0xbde24e88b485a3 0x9a17dc999004d) (w 0x22ec01343019222 0xc2e51380268613 0x210a186c723004d 0x27bc013430f8032)))) (q (q (q (w 0xc8600c88ce8623 0x230a195c9cd004d 0x1274389432d893a 0x6260c480268683) (w 0xdaa19fc49d067d 0x254401343438032 0xd6e4b48026868f 0x29c21aec0191691)) (q (w 0x12743864363893a 0xd8624e836086cb 0x9a1b3c49d150d 0x9b4013436989b2) (w 0xdae48f802684db 0x26d21b6c815004d 0x3024013436f893a 0xdee564802686e7))) (q (q (w 0x1c621becb11004d 0x127435543978032 0xe9e24e881a8733 0xec20b8c171004d) (w 0x127458d43a98032 0xede24e84308763 0x310a1dcc49d198d 0x6416343bb893a)) (q (w 0xad624e82b4858f 0x1e1a1decbe5004d 0x33cc01343cf893a 0xf4e24e8c7887a3) (w 0x16a083c49d020d 0x127429c405b8032 0x37e24e80de87af 0x9a1f2c49d09ed))))) (q (q (q (q (w 0x72c01343e78966 0x5d624e81748397 0x2f4a1f4c49d07e9 0x9401343ef8032) (w 0xfc66238026804b 0x2aa1f9cc45004d 0x12741ab40ab893a 0xb6e24e82da86af)) (q (w 0x9a18ac0190629 0x641c443f598e6 0x9ae13580268713 0x135a1fbc7dd004d) (w 0x127464043ff893a 0x101e00c88de8807 0x8a0f7c1ef004d 0x12745ba4023893a))) (q (q (w 0x79e0f380268813 0x29920d0c1a1004d 0x1f040134411893a 0x105e2628026882b) (w 0x86a0d5c1ab004d 0x2474013421b893a 0x9f613e80268833 0x23a169c2d3004d)) (q (w 0x64076408f8032 0x7e00f802681db 0xa2200cc01900bd 0x45c013405f893a) (w 0xa2614c8026822f 0x9a036c06d004d 0x1c2c20240278366 0x12623680488367)))) (q (q (q (w 0x91a14cc7370cc5 0x3d4147878b022a 0xd540b440f58e22 0x4560d887a90f56) (w 0x7420b4c0a70e3d 0x1384190440589b6 0x1b7c43480930cba 0x10c53488210622)) (q (w 0x24a188c03f0c46 0x13840e8441d8106 0x13840ed86be883f 0x2b020edc6df09ca) (w 0x1543d24425800e 0x1b820edc04303b6 0x21a423180d900f6 0x3421281db0642))) (q (q (w 0x1e4c18881af034a 0x1b7408d841d0086 0xec03e80ea83b7 0x107622f81d08623) (w 0x203a212c71103a1 0x8c0e8442f8106 0x4c16f863e8863 0x7dc32d42df8c9e)) (q (w 0xe8430441f78036 0x29c09343a18dca 0xa6e220829a824f 0x832219c4e30861) (w 0x2a3c1e1420d89c6 0x19fa032cc2300ca 0x2a450f42018402 0x151221ac0e70232))))))) (q (q (q (q (q (q (w 0x28432e4437826e 0x175a21dc6510be2 0x110633685f70132 0xc6403b89171451) (w 0xc6653b802480ef 0x3be07780a70249 0x8c19d83cd0d99 0xe441bc802d028e)) (q (w 0xe44067814701de 0x31fc3ad833e81df 0x19b4011866f074a 0xc4430941258cee) (w 0x19dc12381250082 0x138c05381690cda 0x1b7c1a08780824b 0x121401d86af1496))) (q (q (w 0x1a409286cd0cea 0x51c087801b01de 0x33c1c98395005a 0x19d2077c07f0722) (w 0x3bc1c881e511ee 0xe4407780cf11aa 0x43e053827081df 0x7940878b690ce9)) (q (w 0x292c51f8678821f 0x49401d866e824b 0xb8c19b888d005a 0x1e433980970b62) (w 0x110433b85f30ba6 0x1e6077810f071a 0x4962f080990c01 0x17bc23581550629)))) (q (q (q (w 0x51e01d80390bf2 0x2ca42e7846b0629 0xe40a380990bb2 0x22341fc802d0076) (w 0xfe40928813091a 0x1104087838d00f2 0x314a03cc0cf01de 0x3be5618c3d013a)) (q (w 0x1c2c0a3c0330c25 0x23a0b4c11b0262 0xb12138c6350316 0xb1600e830901be) (w 0xc24162802304e1 0x9c63098ac5003a 0x1a0200ac2f30029 0x1ffc5fa837f0152))) (q (q (w 0xfc39e8622858b 0xcfe231866285c7 0xbcc1b882a912b5 0x188c05486128553) (w 0x2cb4357438d8022 0x263c0c182b88727 0x60e0a1813f183e 0xe560d3887b0d01)) (q (w 0x197a1d2c3150c39 0xf6400d8adb031a 0x31c06480c307ba 0xf641ee818c879b) (w 0xf3420e89ba8883 0x31c30e84e30046 0xf7c1b580c30192 0x6a417b444387b2))))) (q (q (q (q (w 0xf6c12282430de2 0x18041c281dd075e 0x2b0c318844300fe 0x1b4406380c90186) (w 0x110e1ec83df06d6 0x10441a781c1195d 0x11bc23883fb0122 0x139c26d808f0dd6)) (q (w 0x8c06480c3047e 0x110400983d906d6 0xf7c2b4879d079a 0x2eb2048c4430a3e) (w 0x90c04886f10352 0x147c2b4845f074a 0xf7c1ec836b0886 0xf3406380c90186))) (q (q (w 0xcc3cc40918da2 0x494051807d187a 0x914121823f0416 0x3240618ac30d2a) (w 0x3042f083cd018e 0x49640f819907be 0x7640eb84370de9 0xf741ef823f03aa)) (q (w 0xe9609d81888383 0x24432f81c10249 0x30c06480c71586 0xf7c1ec83a4824b) (w 0xf3420e43a5848a 0x10de1e681d0883b 0x4c220c75d0dd1 0xf6421b846508c2)))) (q (q (q (w 0x11161e6844387b6 0x5641048199016d 0x124c5af82e7025a 0x180403e84450dd6) (w 0x15a428e863112b2 0x1a541ee83db083a 0xe9456181c1079a 0x96409286f114b2)) (q (w 0x32406380910cbe 0x822092c6d10186 0x4b41db81598332 0x11cc2498b5f05aa) (w 0xf741ed83d90eba 0x2b0c32f81c1079a 0x70606380c90186 0x11ac2348a810d61))) (q (q (w 0x73a1d2c3cd03a2 0xe9400984730382 0x7061e684450dd6 0x132437884db0379) (w 0x49404882590382 0x4940e084c911a6 0x4a048c09104b2 0xf741ec8469031a)) (q (w 0x6361a78330824b 0x16fa0e0c297086d 0xaf40a482fd0152 0xf6c239849316be) (w 0x24436e8ac307ba 0x32406380c30c62 0x149410c42598da2 0x2d7c37486b107fa)))))) (q (q (q (q (q (w 0x117c092846b0926 0x4c1ee83db07b2 0xcdc09385b4824b 0x1bc453f82f70362) (w 0x91409281c109b6 0x1b741e68ac307b6 0x31c06186310122 0xdac12c86d10192)) (q (w 0x1ac2092c3df07b2 0x11ac2498b5f1506 0xf6c06380c308be 0xf3412c801307ba) (w 0x136c3a586d0824f 0x24436e83cd0de2 0x32406380c30c62 0x7040ac881e8383))) (q (q (w 0x18c456181d9079a 0x4ec06480c70186 0xf645af812d13f2 0x31c092865f07ba) (w 0x496236812704b2 0x49406383d9137d 0x2a0436041278386 0xba40e884e309c2)) (q (w 0x11cc2498b5f0292 0xf6c121823f024e 0xa5c04883cd07ba 0x9e45a289be824f) (w 0x31c1ec81c3024e 0x7ac5ee4127824a 0x49c32f81b90a3e 0x49404882450486)))) (q (q (q (w 0xf52092c12514aa 0x32422f80f508ca 0x914061823f07b2 0x1bac1e6869507b6) (w 0xc640c440f5824a 0x9141ef83d90602 0x129a093c27907ba 0x2a040d886b100f2)) (q (w 0x13843788a7f0d82 0x24436e84db09c6 0x10741bc81250dd6 0x15a43ce8127052e) (w 0x5662708440824f 0xd0a093c51d024d 0x4943758b9f08c2 0x197c06380c90186))) (q (q (w 0x4c23280468313 0x18c409286eb079a 0x31c06480c3024e 0xf6c1ec875d0cbe) (w 0x3d40e840478312 0xa5c1e680470276 0xd543c185e0808f 0x11d446982a7030a)) (q (w 0x8fc1ec813b13f2 0x24436e83dd07be 0x11c09386310cbe 0x2b0c1e680130262) (w 0x1bac06380c90186 0x1d4c53f40f5824a 0x4c09880f509b6 0x76409286eb079a))))) (q (q (q (q (w 0x30c56181270c62 0x11c32f80c70192 0xf6c1ec815881eb 0x16ac0208b4a824f) (w 0x49c09d841502da 0x90c1ec80f508f2 0x1802023c04707ba 0x30c56180a100fe)) (q (w 0x24436e80c70192 0x2f0c28340f5808e 0x30c56183db07be 0x49437580c70192) (w 0x183435880f50932 0x138437886c10dd2 0xf641b584db09c6 0x24436e83db07be))) (q (q (w 0x4c09286eb008e 0x49c1b54091879a 0x11c1ef83d90122 0x49422186ea808f) (w 0x11e14b83cd008e 0x11a048c0a902ad 0x138c1084047819e 0xe540d386508187)) (q (w 0x32612f8024818f 0xd4a07ac047048d 0x11c3f64125808e 0x55e023888c824f) (w 0x1f0a0acc0470e5d 0x11c4494185808e 0x69e02389068313 0x320dcc0470615)))) (q (q (q (w 0x11c004400d808e 0x706023832c8013 0x26c20f5c0471089 0x11c1254211808e) (w 0x59e02381668433 0x221211fc0470915 0x11c3f54243808e 0x91e02388aa848b)) (q (w 0x2c12125c04715e5 0x11c2c04259808e 0xa5e0238b2284bf 0x72a153c0470605) (w 0x11c47041cb808e 0xbde023880285d3 0x1d6a17ec04710c1 0x11c1fa4301808e))) (q (q (w 0xc2e023848c8607 0x3c218cc04717ad 0x11c04640f1808e 0xcb60238b16811b) (w 0x31a21a9c0470735 0x11c50d436b808e 0xe6e02383b4872b 0x6fa128c04704a1)) (q (w 0x11c5ea41bf808e 0x1860238060874b 0x4ca131c04704c5 0x11c13e4133808e) (w 0xae602382b884fb 0x277213bc04704ed 0x11c03643b5808e 0x40e023810280db))))))))) (q (q (q (q (q (q (q (q (w 0x1221dbc04716ad 0x11c2d04049808e 0x1960238064879b 0x59a023c0470305) (w 0x8dc120823b05fa 0xcdc1bc811682cf 0x69414b81948307 0x89444a40c5818a)) (q (w 0xf56353823b8446 0xf6649281eb1285 0x25e211dc50f0475 0xa021edc2230442) (w 0x852140c223043e 0x1a9a10ac2230442 0x1a42ea43dd836e 0x88410f870e80d3))) (q (q (w 0xfd61a6894287bf 0x129210ac5190429 0x55a1fec223044a 0xf6c35340818102) (w 0xaae1558682882b 0x87c08843c18782 0xa04351441d8446 0x110626f8280886f)) (q (w 0x14440f383db0d1d 0xfdc45b86a70572 0x79e345840b03de 0x12fc00680090b19) (w 0x1a9c2fa82790356 0xa8c1bc837f0702 0xc0434785b30152 0x33c335821d030a)))) (q (q (q (w 0xbfa0d5c2bd0d16 0x9042c681b90836 0x5b4123844d1696 0x4ec0f3846f02ca) (w 0x1a3a0f3c2170766 0xabc1bc837f04b2 0x88435381e70656 0x4ec3458223043a)) (q (w 0xdec09941e7842e 0x11bc09d821703ce 0x5941be41e7868e 0x163406d80f283df) (w 0x7bc1b4816d0c52 0x112c0d589c90372 0x85c13e835b0766 0x10640f3821d0276))) (q (q (w 0xcec4ba85d481b7 0x4ec5a240f3866e 0xde442f83c08357 0x6e60028371066e) (w 0x87c288874b0d1e 0x185434982310442 0x8bc11180030002 0x6e20f3c0cf02aa)) (q (w 0x1a4c1188221043e 0x88c00180010c2a 0x5ec32941b9845e 0x18dc23481b90a32) (w 0x36c34b84e50356 0x3ca0dcc68b0d0e 0x1414086a304f6 0x79c35381b90d1e))))) (q (q (q (q (w 0x13940d5863708d2 0x1a4c118821f0d0e 0x8bc00180010c2a 0x606d86970d16) (w 0x1a3c3458b3f0829 0x144423683dc8007 0x11b40db40058d16 0xd341ba806c81e7)) (q (w 0x1a2c111821d0442 0x6ae00280030002 0x8840368379055d 0x43458223043a) (w 0x3cc35380050006 0xb84150821880db 0xd2c1a28157030a 0xc000821d00da))) (q (q (w 0x11b406d81ab000a 0xe1a386828003 0x1a6c00184630559 0x6110821f0002) (w 0xe110821f0559 0x220c01084110665 0x1fc03e83650b1a 0x63c35340058002)) (q (w 0x1a5c59f89430d16 0x18dc23284690d36 0x1104351406d8086 0x81403d819516f6) (w 0x1a6c34b863701b2 0xa94231846708d6 0x1042c640db8d0e 0x87c5a340f380fa)))) (q (q (q (w 0x1434384e30446 0x3ce07986830002 0x17543d5802313c9 0x3cc19c833b0d46) (w 0x1a1c2718223044a 0x1752002c001000a 0x194c10e833b03e2 0x19ac10186370036)) (q (w 0x1a3a079cb47019e 0x3cc3434005800a 0x80c32986370842 0x87c00d855d039a) (w 0x3ce067866b0446 0x6ae00084e30839 0x307c12382d102a1 0x5460b08001116e))) (q (q (w 0x5440b0c70f0d35 0x20a8c221043e 0x54434141b787fa 0x57c0db82950126) (w 0x1a8c2ea81b10f56 0x6ac19b83390676 0x5820a8c00109c6 0x143c34186a7167e)) (q (w 0x4110821f052a 0xf7c214869a8357 0xc6c02a816e8373 0x6e40b080010816) (w 0x1a5c110821f0d06 0x6dc26d86a309c2 0x4347815f0356 0x244c02c858c82c3)))))) (q (q (q (q (q (w 0x138434b81610082 0x40af81ab036e 0x16634781510d0e 0xec31b83970b65) (w 0x664067866b0f4a 0x13841f541518322 0x87c0a8869702c3 0x65c0668001044a)) (q (w 0x89410f816082a3 0x8c00041618002 0x1a9c0b186528357 0x23c0ee81d70d36) (w 0x6e6067866b0416 0x1a9c1c381dd0651 0x3cc1ef869b02c6 0x58e067866b0142))) (q (q (w 0x1a8c0b184070ca5 0x18dc0d581b909b6 0x1a0c0b086970f4a 0x65c0cc80cd02a2) (w 0x407980590322 0x19ac00285f50142 0x1a0a02cc68f019e 0x1e9431b846b00da)) (q (w 0xe1c194843680db 0x119434d8b3f0d4e 0x33c33580a10c6e 0x1a0c02185590ac2) (w 0x284036868701b6 0x33c33580050bea 0x18da036c0590d1e 0x119c34184690086)))) (q (q (q (w 0x1efc32940db80b2 0x1b40ee81d70d4e 0x142fa80db0d2e 0x16422f80cf0cd6) (w 0x1642a9855913ca 0x160008223044a 0x4111821f0185 0x17d418c85b280b3)) (q (w 0x19ac10e81b9072e 0xa540888337000a 0x33c0aa80030d06 0x87c111800109c6) (w 0x1a8c06085d480db 0x44403684ef00d6 0x138c02c84a10972 0x41118225043e))) (q (q (w 0xc3418295000a 0xd3420286a280d7 0xa5403586871286 0x1400080030d06) (w 0x16ca035c0cf02aa 0x40c2fa809d03fe 0x19ac10e834d0786 0x1a9a036c005019e)) (q (w 0x136c061c23b147e 0x1ac000806d0d46 0x1a1c27180c280db 0x30e000863700da) (w 0x87c1cd82ab0485 0x36e002821d0442 0x12e408880c100d1 0x1a9c28784a100b2))))) (q (q (q (q (w 0x87c06186a301b6 0x1ac0028223044a 0x18dc036868709c6 0x232c13b40598002) (w 0x256418e85f506f2 0x8843458a3f0d4e 0x1a8c16a80010446 0x5ec329821d037e)) (q (w 0x11ac34d8683000a 0x16631b805908ca 0x6dc0af873907d5 0x42708225043e) (w 0x18dc02c869708d2 0x2cec02cc0010046 0x435184db07aa 0x194c10a868a80d3))) (q (q (w 0x2b1c122804680d7 0x1a6c06c80ff0816 0x87423384630d2e 0x1ac0018059000a) (w 0x1ac53e868300d2 0x51a000c0010046 0x6bc204400380fa 0x34c00440058826)) (q (w 0x1661278662808f 0x3b2034c8f102ad 0x164321406b8236 0x1d1a00dc01b019e) (w 0x166067818b1676 0x7da036c17f10a1 0x306656805980b2 0x11441e78c5f06dd)))) (q (q (q (w 0xb7c28f81e901fa 0x55402c8809052e 0x65406082d1019e 0x30c13680588187) (w 0x30606080590576 0x164060809b03c5 0xa9416889c68183 0x30e0e683e100b2)) (q (w 0x164061816b01ad 0x6c19e89028187 0x25ec5bd83bf0c9a 0xc2414480e507e6) (w 0x18c5948ae10316 0x55416f851f0182 0x11a00dc059019e 0xcf408f864d018a))) (q (q (w 0x2b8402c815502b6 0x33c06080631652 0xb7c31f801b1496 0x5540e680c31012) (w 0x6e06780590106 0x1640aa8cad0c8d 0x1642023c01b019e 0x73415280b5040a)) (q (w 0x16404180c115c2 0x6e00d8047007e 0x6c31e803f0ec5 0x2b8402c81550106) (w 0x74400dc0c1019e 0x16617886c2808f 0x4a031c06d0265 0xa64105406d8f4a))))))) (q (q (q (q (q (q (w 0x21e2060c01b0cf6 0x11a402340c38236 0x34e0cc820a818b 0x13e15e812d009d) (w 0x198c37b87110685 0x1c445dd806c81af 0x36e00d842480db 0x99a036c01b00d9)) (q (w 0x181439a80a10326 0x28638080cf0cf6 0x51403e80cf0181 0x1540c88199000e) (w 0x1b418a81bc8183 0x170c01c803b10ee 0x63436280c1013a 0x181436a8191032e))) (q (q (w 0x28437080cf0cf6 0x51403e80550f56 0x27600d800700ae 0x6c01c85890025) (w 0x6c1d1838a8143 0x33c036867b0532 0x170c04b8055028a 0x1c03e86050142)) (q (w 0x2b2036c09d0bca 0x19ec14c809901a6 0x70c04e85e5019e 0x27600d807d0c0a) (w 0x27604e80830cc5 0x482050c0cb0659 0x6c10440c18036 0x34e00d820a8197)))) (q (q (q (w 0xada072c01b11fd 0x6c42340ed8036 0x4e00d801281e7 0x77a07ec01b0751) (w 0x6c16340ff8036 0x41600d81048207 0xd7a088c01b0629 0x6c5fb411f8036)) (q (w 0x23e00d808e8243 0x6ca000c0010225 0x6c20f41138036 0x51600d84308267) (w 0x1aa0a3c01b0865 0x33c01a401b8036 0x1ae0648a2a806b 0xed2001c0cf0005))) (q (q (w 0x33c0c940c9879a 0x18e28e806282a3 0x81a0aac4770505 0x1044489415b89be) (w 0x138c02341619286 0x5fe644804682c7 0x11a0c5c3b1008d 0x11ac02341938126)) (q (w 0x6ce3b780468357 0x6de21c85670879 0x3e2099c0230265 0xf8c13940f981b2) (w 0x66406941b98182 0x70e231870281a7 0x11a0e6c9e7008d 0x10c2db41d1874e))))) (q (q (q (q (w 0x118c2cd41dd8072 0xe400941df8c36 0x79e30d846b03c7 0x7a62a9837f0551) (w 0x1dd406787510c25 0x48c23a8a530a3a 0x89c05a80f70436 0x7be30880b10452)) (q (w 0x7bc09181710201 0x2c41148227016a 0x4443b14171995a 0x7c6047859a83df) (w 0x684270845f0289 0x156a0fbc1710b22 0x16c348813708ba 0x714354826b0a86))) (q (q (w 0x5dc067815f0c26 0x18441158235016a 0x2a14213810b0686 0x7dc30884790202) (w 0x2d407b856708be 0x5c42c880b10452 0x40614a804681ef 0x164400984690265)) (q (w 0x684529410b82e2 0x42c09d80b50452 0xc8207bc0b101ee 0x1a12085c61108ba) (w 0x4ce07b80b10086 0x13743b188fb0d49 0x4de2c8822b09ca 0x11a04dc09b08b9)))) (q (q (q (w 0x13944624177826e 0x4cc23380470b22 0x3dc04d81710b22 0x136c023409b8162) (w 0x96c0f5898e8163 0x1ab423186d481ef 0x1c0c23186ba8267 0x4a4233848882e3)) (q (w 0x70c0c341a1830e 0x29a2099c13306fe 0x764072404d809a 0x70e05886e4830f) (w 0x6f20e2c0cd0181 0xba403441f781be 0x25cc19640698616 0x1812101c2d504ba))) (q (q (w 0x1702102c5c3012e 0xa207fc5c701fe 0xa611b831f0352 0xbf20d4cbbb008d) (w 0xd3c0f642078e9e 0x1ffc162824c8413 0x23c370420b85de 0x1b7c23684dd042b)) (q (w 0x82c09d81bd0ad2 0xa1452083550402 0x10d401f801301be 0x33c01980eb00fe) (w 0x9fc03580948403 0xa1403780090526 0x251c0cb8a4106ae 0x3ac03f8201032a)))))) (q (q (q (q (q (w 0xcc00380cf0412 0x26020801d002e 0x1d41a7805d01d5 0x5c01980cf0012) (w 0xccc20883348013 0x170405486de802f 0x9c4102401d8cf2 0x1fc044821903ea)) (q (w 0xcc0208453004a 0x240058007019e 0x16c404b85f2800f 0x225c0fe405d87f2) (w 0x20cc1a68a390a7a 0xa1452081650526 0x2cac0fb89950562 0xbac003829d053e))) (q (q (w 0x72c012874f0432 0x2401984530016 0x4ea035c0df019e 0x3fc2b1406f81be) (w 0x8644c5801f0146 0x2240fb8041004a 0x28406f80070ede 0x114c01f806f00d6)) (q (w 0x2c06780090066 0x9cc02780c0800f 0x9241ca802f08d6 0xcd406680d500e2) (w 0xa442a680ad062e 0x49416080390026 0x15c01d8331001e 0x33c08780eb010a)))) (q (q (q (w 0xe32017c52f0013 0xbc067800700fa 0x81c1e140098012 0x174044402f82ae) (w 0x16bc05186508073 0xdc2d48612809f 0xe3c03e83c9069e 0xda035c007019e)) (q (w 0xde067834f00ba 0xf1a01cc0cf0071 0x1ac1964037806e 0x7b201bc7c9006e) (w 0x28c044834f0096 0x184c00880bd0172 0x1f43e48007019e 0x15c0c64011806e))) (q (q (w 0x240088039010a 0xcc417c8adc8023 0xf1c1a7832f0496 0x941e24037869e) (w 0x19fc5ac86808073 0x1822025c6510be6 0x31c02580990336 0x2841e2837905ee)) (q (w 0x1ae1a680cf001e 0x3b42d184b10ee9 0x184c2d281e70132 0xf1c1a6803900d6) (w 0xdc0448007019e 0x20ac0db40378076 0x205c05a809b0176 0xb9c003824b0616))))) (q (q (q (q (w 0x3c56e4039865e 0xb745ad803902ae 0x44004803705ae 0x4654588788013) (w 0x4a01bc3ed036d 0x1c21740398292 0xbc19640078012 0x113c17d400982ce)) (q (w 0x1662338058805f 0x11a035c13f0025 0x39c023406f8732 0x542c1800080e3) (w 0x99c0a08a9704de 0x119c0f486d28003 0x1d60ec811e802b 0x64a03fc3270219))) (q (q (w 0x10042604089874e 0x26c21f40958cb6 0x1aea04bc00f0452 0x17e40558657061e) (w 0x25432e40998d5a 0x26e0d88a68812b 0x2c2050c3ef0025 0xf940a840a98046)) (q (w 0xb6c10880f08157 0x2ac35c40b18a3a 0x95c206830c8157 0xf9c0b6832b01ea) (w 0x4ec130825306da 0xa6c44d40b9842e 0x21a05ec4bb03b2 0x30619b83391286)))) (q (q (q (w 0x2064a1825d0101 0x4a06ac4650221 0x257435d40ed877a 0x3fe1e9804681e3) (w 0x364055888f0209 0x1aea055c3bb0d6a 0x48c0094105817a 0x47e23e8012821b)) (q (w 0x62a091c46d00c5 0x17c02d41258046 0x5061728046827f 0x4a40ec83af0369) (w 0x11cc00941498a16 0x55e23385f882a3 0xc4a038c8b900e1 0xc020b2c6750082))) (q (q (w 0x14740b9823f099a 0x58c04341678892 0x6360d288ee82e7 0xbe01781eb022d) (w 0x3dc0f583ff0661 0x42402440f784b6 0x126279884d137e 0x2ef2084c3510479)) (q (w 0x102c0b34117835e 0x127c43541678706 0x118c3704197861e 0xcfc32b419b8d5e) (w 0x8d41138158836f 0x25642ff41cb845a 0xe0c1ec41e78dce 0xf1446582ea83d3)))))))) (q (q (q (q (q (q (q (w 0x25e005809683db 0x1b4c330886b0c05 0x169461a862083eb 0xc9c0c182a283ef) (w 0x11dc17685848307 0x180a0fec237046a 0x7d437e415782ae 0x16602c839283eb)) (q (w 0xd345be808b0785 0xb5413183b68117 0x81605a85a68403 0x4a103c4790025) (w 0xfc00940fb81f6 0x11608d8044807f 0x4a095c12b0025 0x36400941438286))) (q (q (w 0x82608d871681b3 0x372021c0430025 0x46c41a40dd8236 0x34606880128417) (w 0xd9a108c11b06c5 0x2b4400942198236 0x2de05b80128437 0x4a10ec75d0025)) (q (w 0x46c1eb421f8846 0x88e08d83168443 0x4a112c4e90025 0x46c02442299676) (w 0x8be08d873a8093 0xfea118c11b0561 0x46c3bb42358236 0x8ee3d28012846f)))) (q (q (q (w 0xaca030c0610025 0x46c0aa423d8236 0x1ee03d801282ab 0x4a089c11b0225) (w 0xb8c00941db83b6 0x3e607c8012847f 0x4a04dc09b0025 0x46c008404d809a)) (q (w 0x46e0ee80128023 0x4a09fc13f0025 0x29a40094117822e 0x2ae055801283bb) (w 0xb2009c05f0025 0x8b404b402d800e 0x1b940f386cc80bf 0x49c2258036812f))) (q (q (w 0x14c0d3825104be 0xb544af83c50ec2 0x2404680e8806f 0xc941cf4009857e) (w 0x3a616a83c512be 0x16d2012c025005d 0x31433c402f994a 0x6040038200818b)) (q (w 0x78c0754127854a 0x1a044ac867283cf 0x23c33142018be6 0x5e60bc86748483) (w 0x198a121c37f0645 0xe0c0df424981c2 0x92e1438416837f 0x4ec125815501e9))))) (q (q (q (q (w 0x75425e837282ab 0xe4446541d58596 0x92e00383f9135a 0x9362e480a30bd5) (w 0x12c40f6829d0a85 0x13c2e841ed8722 0x5440358458809f 0xb9c01c80be849f)) (q (w 0x2bc09c403982a2 0x3f43724139816a 0x205c1b040fd8dbe 0x3d2129c34d10fa) (w 0x3d608481eb102e 0x10c14a82090315 0x20340b680c28213 0x42409d805f0082))) (q (q (w 0x10a02fc4770086 0xa5406788b9018a 0x11c41d881ce818b 0x95405e86fc8213) (w 0x74c36f82d5039e 0x11a433086990df6 0x11c402181090202 0x104062829500be)) (q (w 0x1f412a80e8818b 0x74c308865d0203 0x426333865500be 0x5b618981d30691) (w 0x19b40b281010c25 0xc4431141018082 0x19642d241658082 0x93403e81d90196)))) (q (q (q (w 0xec0d3812d01d2 0x1d84052825500ce 0x4040b282d50302 0x33c020810902da) (w 0x1c02f8471054a 0x1b42cd405f818a 0xd04021804708ca 0x17a033c29500be)) (q (w 0x19e033806d837a 0x32dc062c1310711 0x1b40338559059a 0xbd2033c043019e) (w 0x17c0608b3f019e 0x244c02b816080db 0x1f440640e980be 0x1b6c1ae88270203))) (q (q (w 0x17c0608341167e 0x6645ca40c180ce 0x3a404a80c1030e 0x19c036805f167e) (w 0x3c0fb86a880db 0x17c1a08b3f00da 0x1b603380e9010e 0xd040368781012d)) (q (w 0x17c59f80e9012a 0xc141d0406d80ce 0x25403686d905e6 0x2cfc1a080e9010e) (w 0x2e2036c05f00ce 0x1b404ac05f167e 0x1f4057406780ce 0xf2c2f985ed051a)))))) (q (q (q (q (q (w 0x19cc340815b12b2 0x72c1a08295019e 0x166a036c05f08f6 0x1b407080af813a) (w 0x72c04080870482 0x29dc14a847b0086 0x2e602f834100ce 0x29401b81ad06d5)) (q (w 0x60423d8291172a 0x5340724037854a 0x172a060c0cf0ca2 0x3962f585dd12b2) (w 0x10b436d8789152d 0x67c19e80f3017a 0x31c060820101ca 0x21c406803700fa))) (q (q (w 0xb540c082030ad2 0xa9406783410172 0x19c53b829508f6 0x2e602f81bd00be) (w 0x169403e83770c11 0x1c0404a83410db2 0x2043848087182a 0x199c033804314ee)) (q (w 0xa5435280cf0cfe 0x2e605c808180be 0xd2c169809502b1 0x137c043825d1286) (w 0x19c02f847b09b6 0x812033c0810172 0x206020847b00fa 0x78204ac03b01d5)))) (q (q (q (w 0xe34392880d05b2 0x11ec152809500fa 0x33dc33440b98082 0x2b205ec0cf018e) (w 0x4c406580850332 0x10c05e806d015e 0x31c0de8041005a 0x29dc23d81cb0102)) (q (w 0x1b6067805f00ce 0x1b436c80d50e01 0x19c0de802d0086 0x225c105406d80be) (w 0xec4068b95006e 0xa940368181014a 0x2e4020847b0086 0xde067805f00ce))) (q (q (w 0x17e02182090326 0x10a033c3430cf1 0x21c27180930492 0x11a41a1406d87ea) (w 0x86419b80108103 0x19e436986fd105a 0x17c27083a70dbe 0x10c067804114ee)) (q (w 0x24c0f84011868e 0x17e01b80430082 0x272052c0cd0225 0x24c021805f011e) (w 0x29404e405f806e 0xec489801707ca 0x1564271808704ba 0x4402180cf00be))))) (q (q (q (q (w 0xb240aa84fc80bf 0x28fc02f82170276 0xdc02181fd0082 0xcc2008c01108f6) (w 0x10c0f48221031e 0x17e01b80410022 0x19e41ae82a713fd 0x17c043811108d2)) (q (w 0x33c340867306fe 0x11c40e78a770086 0x2bda02fc0370022 0xb3c0f98497045e) (w 0xec07a828f0896 0xc7c0f488c50422 0x29dc0208043019e 0x29601b8471039e))) (q (q (w 0x4423881cf02e6 0x30a057c0370126 0x2bc234859100aa 0x196a02ac0410086) (w 0x2017c669005e 0xa9437986db192e 0x1882000c3e109c6 0xc8c121882700fa)) (q (w 0x154153802f0002 0x21c53b804100be 0x4423881cf014a 0x20436f4001806e) (w 0xc6c60b8408805f 0x19d4373802f0816 0x29dc0e780010cba 0x442388043019e)))) (q (q (q (w 0xe0c09c4001806e 0x33c03386508023 0x10c0208210805f 0x17e1d3808e80ab) (w 0x29dc02a809d04a6 0x10c00080370126 0x11a40174055868e 0xbe02180cf0cf2)) (q (w 0x22dc06e80d30329 0x29406382630312 0x32402180cf0092 0x604017804105a2) (w 0x402a8037054a 0xd4023402f868e 0x24c06780558cf6 0xbc1fa808709c6))) (q (q (w 0xba040c0370002 0x20401b800100da 0x1b541bb860480db 0x24c02180e10e06) (w 0x21c2718a770102 0xdc000802f07ea 0x1a7460a86a8814b 0x29dc03680a500ca)) (q (w 0x20401b80010086 0x6fc000406d868e 0x60368037005e 0x25403e803b0719) (w 0x1d941fc402f8082 0x1a7201dc0650076 0x138c02a803b011e 0x10c017802d068e))))))) (q (q (q (q (w 0x401b80cf0126 0xdc000802f024e 0x19b40128001819e 0xc4033402f819e) (w 0x33c328867b006a 0xcdc19380aa806b 0xd94198809d0046 0x409f80d907ca)) (q (w 0xee01a806f006f 0x401d83e900fd 0x2aa01dc035006e 0xec2a9871108c6) (w 0x36a01dc0350002 0x274109859b0682 0x401b83990076 0x305c2844037806a))) (q (q (w 0x198424c82290dfa 0xa2c0c983b909c2 0xdc08b80350002 0x195c4db86ba8077) (w 0xcdc0958327025a 0xf94123833101f6 0xec06c823b009a 0x81c08b80350002)) (q (w 0x46a01dc0370452 0xec23181330122 0xee11480350002 0x6dc388807502e1) (w 0xec04384e30326 0xdc01a80010452 0xd9406c8174806b 0x35a01bc0010026)))) (q (q (q (w 0x166a01dc0350002 0x27401d80438682 0x76c0e14035806a 0x2da01dc107006e) (w 0x8a43738bcf0332 0x5ca02ac1db0d22 0xd40cd81070076 0x8c04780358002)) (q (w 0x28fc4db87088077 0xb341d881310cce 0xd4067803b09b6 0x40d480348077) (w 0x54a032c03b0126 0x1a0433980cf0002 0x13840678679147e 0x2f0c0c8406580ca))) (q (w 0x5c071831b02de 0x2f0c056406786ca 0xd401d806500ce 0xd401181a88077) (w 0xec04384e30002 0x2eec1a186f68077 0xec0008663006a 0xee01d809d0086)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1695930),(1,10537279552),(2,9298280536462503256179),(3,1761313),(4,9335169526510873231517),(6,98967590600851),(8,1121528813869744262),(9,102263642021934),(10,569490201246388973459361947727),(11,118210788737139),(12,2474753587291223978450729214271520),(13,1080990362594361391),(14,8486511185785705512993),(15,105562176897088),(17,1007731),(18,9335174015815574372466),(19,12147957874),(20,123709488128120),(22,704545),(23,9335174015814231539776),(24,15502671918),(26,8855446063959415046176),(27,968376184264876078),(28,1085491218274721838),(29,8855446063959415463968),(30,74960484802728311279583264),(31,1105966),(34,113259362435119),(35,8188248174),(36,1139543212044009519),(37,623996740285035245162774364224),(38,15503630382),(39,7084387477407706595361),(41,132506252288153),(42,75263896844736990319853600),(44,69521499733069779581132889),(45,1117024664419352673),(46,7084252369418885275673),(47,8486466111304578768943),(48,1085466478256726062),(49,1139543212849643726),(52,1139534415212855441),(53,132503030833198),(56,9150620994039832232000),(59,66801121486524786490343558),(60,1139532211961094177),(61,132502762340398),(67,14362820694),(68,9187514494281879281774),(69,9187559536327413842064),(70,1085491218274820249),(71,67078129066031),(73,16711630971),(75,76171477229674284100354107),(76,76171477148625986233720910),(77,136904701059118),(78,16107331696),(79,12483256440),(80,8522688529018900561952),(84,8121114734),(86,1507475),(88,9335169526510873231475),(89,106664641577094),(90,15234908294),(91,106664977121326),(93,106664238923910),(95,8892402623948336414896),(98,508967235394854944),(99,1135012671697158205),(100,1121528813467484317),(103,193),(104,1085494517078237230),(105,101709188136992),(108,15503515694),(111,14429511795),(112,549504033309073455),(115,105565599522880),(117,1008911880117420065),(118,933934),(119,58035080944080241179099169),(120,623984042357526653864872509457),(123,5111783787106089062135653270421619),(124,1121528813870030894),(126,9150621011627723309152),(127,1135009368598536302),(128,13020405894),(129,4501514517373174276113),(130,2810221966765322426379258849516640974359978016),(133,837749804033294446),(134,127008761233454),(135,1008911880117485601),(136,63229301317719),(138,136903627587737),(139,16711491630),(140,123157785567328),(143,16040910894),(144,436884902009765920),(145,139104396001486),(146,136354877825134),(148,1135033563760001135),(154,623996737628375285744263356448),(155,8486515691034734805111),(157,2056306),(158,1974386),(160,9150422796069245968494),(161,132503030800430),(162,7919788142),(163,7718420567),(164,5111781307900542019583363229909057),(165,1135030263882932320),(168,16175194158),(171,1035941174462767132),(174,1080987069696835665),(177,67077927714903),(179,1139547611097522321),(180,864771400387665967),(181,12550824050),(186,8486470661085775052915),(187,69521536540956547523493998),(188,76171182081796597705343008),(189,1974459),(190,76170591209447962200899616),(191,8855473100950812360814),(193,626472919717040038660436254752),(194,1085491219483205826),(196,1121520016837673154),(198,16711590035),(201,136901680873582),(203,4612222010011070980125),(205,1080987069696565344),(206,549504033107746875),(208,9298194954321056768093),(212,1080977168454828079),(213,67078128787503),(217,138550948315246),(218,1117019165250486383),(219,1080977172749738042),(220,35969601881146181435129903),(221,8855365002463449587776),(222,1892466),(224,76171514199764863985320051),(226,91816603287599),(227,67074236309554),(228,67074236309546),(229,1117024664957018307),(230,1035941172181123119),(232,1035945570227609710),(233,126452830773345),(234,5132066158321991996705743103713312),(238,15503654958),(239,1080977170065571951),(241,1187886),(242,1008911879848075288),(243,1008911880116617249),(246,626473226597578911981434544272),(247,7895864062768281665627),(250,9298194943328960430130),(253,7600923335263932358715),(255,1121520016770654353),(258,74962256325246107344060550),(260,131956831281199),(262,63229301284923),(263,8855364961782727139375),(265,1080966173405634672),(266,8855446028775244693551),(268,1035930178675433519),(269,9798270992),(270,127558852821038),(271,1531950),(273,15436242991),(274,132502561038382),(276,2072622),(280,15436496943),(281,126456320450662),(282,1035946125620830255),(283,113259563843631),(284,76473745654671270729228504),(285,15503605806),(286,8486475169634681413679),(287,1008911879445528609),(289,5050916748228279694517825171841056),(290,9187564043776003088578),(293,5132063720527209305411020107816993),(294,9297843639466133561377),(295,75264524556531677361709102),(296,72846562326917117671702722),(306,963883583378350214),(307,53332488683552),(308,107212048482320),(309,1139547610090717298),(314,9150593985088197378200),(346,76171477229674284100354108),(348,9187564043223227007144),(352,8265069192108703334433),(357,508942496047685664),(358,1116998268691046464),(360,15436898419),(385,9224335906142623694962),(386,136349979033720),(387,508960090113048608),(397,16712007861),(416,127006076362867),(425,1139534413803233425),(427,102265722560627),(434,102265722650739),(449,136905372786883),(452,495431696360267808),(460,136353804116083),(462,1080969473349263407),(466,1121520015293784209),(467,126458199466099),(469,56630687957071),(471,563016481593065532),(472,136354877857907),(473,132506655146153),(474,1121528813467697346),(488,13020627058),(489,138550948356211),(498,116010960339059),(504,1139547606533513330),(508,702645114417717281),(513,12483256435),(541,8265006138415385100321),(547,562985691509096496),(553,1008911879848984609),(558,102264380375163),(645,1035941176476033082),(678,1360019),(742,83572682702872),(777,105562915258432),(785,123155101302880),(904,131956832059503),(906,4612203982418153529373),(910,9298023790046486437952),(921,508942495779250208),(928,136354878636151),(929,621521163913794005111881080892),(938,4464621029226963279897),(946,136904298741913),(971,9335174030110903509197),(981,16711565465),(994,12550455386),(995,1117019165250478158),(1004,508963388580814865),(1012,864776896872398881),(1019,8265069192107898028065),(1027,927847083804196911),(1030,13020315782),(1031,14429601926),(1035,118761685950611),(1043,138553498763357),(1049,12483526791),(1051,106664977121414),(1076,1035951073422860384),(1087,8264798944239116623897),(1106,1035941176878686272),(1107,126457662529626),(1115,136905372663977),(1128,8781690634858846077094),(1148,1071983718934585510),(1149,136904298914002),(1187,11342651527),(1193,9150598488137800417432),(1196,4612231017210325721117),(1203,139104932921525),(1213,124806650757288),(1243,4612122903329330561056),(1255,16779190503),(1267,126457662529583),(1311,2072807),(1329,1035946125889749126),(1338,138553566240924),(1371,4501523521274766909527),(1390,14429601937),(1399,138553297805468),(1406,1008923428546789520),(1438,562985691509030944),(1439,2072817),(1482,15503737016),(1501,131955220668463),(1556,132506252443793),(1587,864793391291850816),(1601,102264782938136),(1615,1135033564296872055),(1622,1892539),(1627,1117024656970113136),(1638,113262180917326),(1654,13020627090)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2527757 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1b840988bbb0711 0xec06786750002 0x60c0bc4035806a 0x40dd866f006a) (w 0xd4076403b819e 0x8ec01f80b28087 0x2eec067807080cb 0x23c02140678002)) (q (w 0x66411e819480db 0xc1c3998947066e 0x27c16187551906 0x1be0008ccd0466) (w 0xb0c00c81b90df5 0x4c4037806d0f8e 0x10c5dd805b00ce 0xbc0bc40198002))) (q (q (w 0x6401a8001019e 0x40218bbb018a 0x33c0dd803c8033 0x10c5dd80c50002) (w 0xbe00c80870002 0x1394047403b8076 0xf604980010d66 0x1982033c0010351)) (q (w 0x19c2728c9f167a 0xec098803d03aa 0x64043802f0126 0x6f200cc043006a) (w 0x6600c802f806a 0x19ec019839d0711 0x16c0008bbb019e 0xd40de80190086)))) (q (q (q (w 0x19ec1ce89b68077 0x10c00c8663019e 0x94381809d15ba 0x401a869d0076) (w 0x2eec00c817f0032 0xec04980010086 0x8a40a54019805e 0x19d402a865c805f)) (q (w 0x66c01780fd019e 0x6a017c0190002 0x1b9426e802f0232 0x5f200dc0190dbe) (w 0x4348865d004a 0x1b840178131006a 0x6c06780190cea 0xbc00c8214804b))) (q (q (w 0x21a00dc01b0126 0x1b7c00d84e5004a 0x6601a81bd0032 0x6e00087110249) (w 0xe9c01b805711f5 0x438880190326 0xfc40640258036 0x94076402f80fa)) (q (w 0x43888388804b 0xd60678025073a 0x16c401982230c25 0x19bc33c80e70206) (w 0xee00080cf0cf6 0xf601982231019 0x841b24043804a 0x411a801702ea))))) (q (q (q (q (w 0xec0218034802f 0x5c1d34021804a 0x4dc22e80e0802f 0x2c007866d0d3a) (w 0x6406780250042 0xd5c2a682048043 0x3b401080d9023e 0x234201ac193004b)) (q (w 0x403e8037016a 0x10e06c8357023e 0x3b402181fb0141 0x33c01a81b708c6) (w 0xd601080310002 0x8401a809d00c9 0x15600081a9006b 0x194402a85170379))) (q (q (w 0xd40708021019e 0x1b651f83d280ab 0x1b4037c1bd0041 0x1ba02ac02100aa) (w 0xd402a80670426 0x33c16681bc806b 0x199a02ac021006a 0x1bc51f84db026a)) (q (w 0x8401a802500aa 0x9465b81bc804b 0x7fa012c0350042 0xd42718087069a) (w 0x21c0458019004a 0x9401a800109c6 0x72a012c06f0032 0xd6010802508ea)))) (q (q (q (w 0xb2c13581d90d51 0xa404380e109c6 0x43401a84e70126 0x89c33686550d3a) (w 0x84012822d0456 0x3f200cc0cf0032 0x1c44019805b0232 0x5741d540218002)) (q (w 0x406787f7003a 0x760108019005a 0x3b2010c03d03c5 0x7e418140258036) (w 0x21405981ed128e 0x412580270462 0x88c09d803b000e 0x1c4400d81b30032))) (q (q (w 0x6400387410002 0x6e00e80250042 0x76271806d008d 0x192010c1630059) (w 0xb2012c0d90a9a 0x940008bbb003a 0x6c0de80190036 0x7604980208037)) (q (w 0x960d880ad106d 0x43c03e887f0005 0x9e019802503ca 0x2dc1e88b950431) (w 0x3ac229807d0362 0x82013c0cf004e 0x6c04980010e22 0x88c04240218032)))))) (q (q (q (q (q (w 0x6c01383a503c6 0x740de40298032 0x401481e31776 0x33b200ec0190036) (w 0x2ec181402980fa 0x6940d780070276 0x6c010807d0052 0x111c12640358032)) (q (w 0xf6067804e8077 0xc0c1f8803b003d 0x3b409d8035073a 0xf406780070042) (w 0x6940d781990eca 0x6c013801d0052 0x83c021401f8032 0x1d9401e802d09c6))) (q (q (w 0x6400d8027003a 0x7c0de801f0002 0xfe402e85d2803f 0x743b2801f0043) (w 0x64067801b004e 0x40ef810a8037 0x137c00d800b001e 0x6c3528019005a)) (q (w 0x1f640868698803b 0x8b40168269008a 0x7e34282270016 0x78c0b481c50329) (w 0x5da014c00f0362 0x29c348800f0016 0xd410681bc806b 0x7404980290bae)))) (q (q (q (w 0x3c00081df003e 0xb432a869d0016 0x6c00c80cf0cda 0x45c03d897a8033) (w 0x102c10e80f901b2 0x115c15c401b8032 0x1e5c0c488b70472 0x229200ec40b12ce)) (q (w 0x4031401f8292 0x188a014c01902a2 0xfc03e830503a6 0x7c1d880fe806b) (w 0x40678035104e 0x3fa00fc2d10052 0xec416880190092 0x7e00f800113ce))) (q (q (w 0x2bf447c827504c9 0x6b41d9842b0936 0x18411280d1081e 0x13411d83e5001a) (w 0x403d81dd101a 0x3641a0801908de 0x12a014c01f03c6 0x28fc06786750e3a)) (q (w 0x65c51f8708806b 0x199c36c86090077 0x474090403d89b6 0x11ac32b81fb0392) (w 0x33c01a803d028a 0x40401180290002 0xad2014c01f0682 0x19d42ff81d7147e))))) (q (q (q (q (w 0x33c08080290cba 0x12a00fc01f0682 0xde406780030162 0x11a001c0191852) (w 0x65c38440298806 0x199c36c860900d2 0xcc26d83990202 0x195c08286b88067)) (q (w 0xa422f846b167e 0xb9c20180030066 0x6400f80010072 0x33c01888a48007) (w 0x1dc1e140298002 0x14c05f818506b2 0xce0eb80a08063 0x19fc092802f0c12))) (q (q (w 0xd606780a90cce 0x6459e80090e11 0x171c0978667003e 0x33c054867f0006) (w 0xec1d84009806a 0x1b640048609033a 0x33c05486670cfe 0x256409440098046)) (q (w 0x142c45381570246 0x7e00c800105a2 0x28fc06380d303b9 0xbc014801f019e) (w 0xcc0da401f8012 0xbc00f86090cce 0x7e00480010052 0x195c2db8a3f01e1)))) (q (q (q (w 0x7c4f3880708d6 0x406780030012 0x23405185cc8007 0x1f411f86130436) (w 0x2601f8019019e 0x33c6338029008d 0x7e00180070732 0xa600480cf03cd)) (q (w 0xac02881a300e5 0x1ac0a1808501de 0xe41fc80530062 0xfc004801f0052) (w 0xc00c80cf02a2 0x7e1a0880c8013 0x1f400f807d0431 0x4443f4401f8012))) (q (q (w 0xb400c8b3f012e 0x2400082c108d6 0x7c06780030876 0x4441d786da8053) (w 0x30a41a98379018e 0x6400080cf008a 0x7c0048003005a 0x29d44a9402b8052)) (q (w 0x1c61482e700f2 0x33c01580210032 0x86014801f0006 0x423580b10131) (w 0x64014801f0012 0x2401081408013 0x1c1cc801f1066 0xdc0e840038006))))))) (q (q (q (q (q (w 0xc00d809300fa 0x2603e8036800f 0x94004805904cd 0x21a411480130342) (w 0x9c000801b000e 0x1e00180190192 0x732004c07d101d 0x21c271801f8002)) (q (w 0x6400880090126 0x26003807d0006 0xd044f38017008d 0x24c00080070012) (w 0x7ec0e340078006 0x24c00080cf0cae 0x26c08a80888013 0x8a40fa40118006))) (q (q (w 0x57c004801108ce 0xc003809b0f56 0xdc02b8a628013 0x1ab2008c0130002) (w 0x41148827156e 0xeb400880870126 0x8a400a86fc8027 0xe9c0c9805908ce)) (q (w 0xeb400880870026 0x2400180070002 0x4443481d08013 0x2400180930002) (w 0x340c2824e8013 0xdc1a6818d102e 0x3600181170032 0xe9c008c1930005)))) (q (q (q (w 0x229a009c009001a 0x142c11481290e2a 0x1c000801302ae 0x6c004800d010e) (w 0x24c00f80098006 0x3600480170006 0x1d0a009c0010089 0x90c1c286af048a)) (q (w 0x17e40fd86bb0d5a 0x201c2358a3f0cae 0x102c00080cf0022 0x1c004800d139e) (w 0xae2008c0190006 0x59c07b8005029e 0x4427180870636 0xc00680190816))) (q (q (w 0x3400483410026 0x7045778250800b 0x1401383b5003a 0x1c006840b08de) (w 0x62001c0190006 0x42a001c003027a 0x1a1434c84e508ce 0x3c40780870002)) (q (w 0x432002c0030016 0x117434282270356 0x1a9426f8001045a 0x21c00c80050706) (w 0xc007800b101e 0x2001c0830003 0x1f14000400582d6 0x260bd8000800f))))) (q (q (w 0x2005ccad0001 0x2c1044001843e 0x3e1118adc801b 0x3c008c05f0d89) (w 0x3e01180010016 0x8dc00880df101d 0x4011800f0016 0x203c0f7400b828e)) (q (w 0x2c0208003000e 0xe0048001001a 0x1400081bd0461 0x6) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h75 h79 h80 h91 h95 h109 h111 h117 h123 h128 h184
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u77 := (R (R (R (R u79 (R Z773 u75 75) 79) u80 80) u95 95) u111 111)
  have u71 := (R (R (R (R u79 (R Z775 u75 75) 79) u80 80) u95 95) u111 111)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u69 := (R u77 (R u71 (R u65 Z231 65) 71) 77)
  have u7 := (R u71 Z300 71)
  have u13 := (R u77 Z618 77)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have good : Claims4 f s2527757 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R u63 Z1557 63),(R Z2644 u123 123),Z3954⟩,⟨(R u77 Z650 77),(R u98 Z1839 98),Z2859,Z4078⟩,⟨(R Z1070 u69 69),(R Z2115 u109 109),(R (R Z3118 u123 123) u128 128),Z4163⟩,⟨(R u82 Z1328 82),Z2333,Z3328,(R u82 Z1328 82)⟩⟩,⟨⟨(R u65 Z130 65),(R u34 (R u1 Z1666 1) 34),Z2697,(R Z3998 u109 109)⟩,⟨Z793,(R u98 Z1948 98),(R Z2933 u185 185),Z4098⟩,⟨(R (R Z1154 u7 7) u151 151),Z2173,(R u127 (R u117 Z3161 117) 127),(R (R Z1154 u7 7) u151 151)⟩,⟨(R u91 Z1421 91),(R u63 Z2385 63),Z3849,(R u91 Z1421 91)⟩⟩,⟨⟨(R u79 (R u71 Z344 71) 79),(R u98 Z1739 98),Z2753,Z4025⟩,⟨(R u82 Z907 82),Z2017,Z2990,Z4117⟩,⟨Z1213,Z2240,(R Z3226 u128 128),Z1213⟩,⟨Z1446,(R (R Z2482 u111 111) u128 128),Z3912,Z1446⟩⟩,⟨⟨(R Z509 u66 66),Z1791,(R u63 Z2811 63),Z4059⟩,⟨(R u18 Z981 18),Z2054,(R u63 Z3029 63),Z4137⟩,⟨(R u91 Z1262 91),Z2268,(R u63 Z3245 63),(R u91 Z1262 91)⟩,⟨Z1528,Z2594,Z3933,Z1528⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1628 u160 160),Z2652,Z3959⟩,⟨(R (R Z694 u13 13) u142 142),Z1852,Z2891,Z4082⟩,⟨(R u82 Z1103 82),(R u98 Z2145 98),(R (R Z3122 u123 123) u128 128),Z4167⟩,⟨(R u82 Z1334 82),Z2367,Z3635,(R u82 Z1334 82)⟩⟩,⟨⟨(R Z188 u66 66),(R u98 (R u65 Z1692 65) 98),(R u117 Z2731 117),Z4010⟩,⟨Z797,Z1961,Z2947,Z4102⟩,⟨(R u71 Z1174 71),(R Z2196 u171 171),(R Z3198 u190 190),(R u71 Z1174 71)⟩,⟨(R u91 Z1426 91),(R u63 Z2396 63),Z3896,(R u91 Z1426 91)⟩⟩,⟨⟨(R u71 Z385 71),Z1746,(R u117 Z2781 117),Z4030⟩,⟨(R u82 Z914 82),Z2028,Z2997,Z4122⟩,⟨Z1218,Z2253,(R u63 Z3233 63),Z1218⟩,⟨(R (R Z1471 u13 13) u157 157),(R (R Z2487 u80 80) u128 128),Z3917,(R (R Z1471 u13 13) u157 157)⟩⟩,⟨⟨Z572,Z1796,(R u63 Z2824 63),Z4064⟩,⟨(R u82 Z1000 82),Z2059,Z3074,Z4142⟩,⟨(R u91 Z1273 91),Z2273,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128),(R u91 Z1273 91)⟩,⟨Z1535,(R Z2619 u179 179),Z3938,Z1535⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z1643,Z2681,Z3986⟩,⟨(R u77 Z707 77),(R (R Z1900 u69 69) u109 109),Z2904,Z4086⟩,⟨(R u82 Z1114 82),(R u98 Z2154 98),(R u63 Z3127 63),(R u82 Z1114 82)⟩,⟨(R (R (R u91 (R Z1390 u75 75) 91) u95 95) u123 123),Z2371,Z3642,(R (R (R u91 (R Z1390 u75 75) 91) u95 95) u123 123)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u34 Z1715 34),(R u117 Z2739 117),Z4016⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z1984 u7 7) u167 167),(R Z2959 u123 123),Z4107⟩,⟨Z1191,(R (R (R Z2219 u75 75) u111 111) u123 123),Z3212,Z1191⟩,⟨(R u91 Z1430 91),Z2448,Z3903,(R u91 Z1430 91)⟩⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z1764,(R u117 Z2788 117),Z4050⟩,⟨Z950,Z2042,Z3007,(R Z4126 u109 109)⟩,⟨Z1225,Z2257,(R u63 Z3237 63),Z1225⟩,⟨(R u77 Z1490 77),Z2538,Z3924,(R u77 Z1490 77)⟩⟩,⟨⟨Z611,(R u34 Z1810 34),(R u127 Z2840 127),Z4068⟩,⟨(R u82 Z1010 82),Z2065,(R Z3092 u188 188),Z4150⟩,⟨(R u18 Z1302 18),(R Z2297 u173 173),(R u63 Z3268 63),(R u18 Z1302 18)⟩,⟨Z1540,Z2627,Z3945,Z1540⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z1656 u80 80) u95 95) u128 128),Z2691,Z3992⟩,⟨Z789,(R u98 Z1937 98),(R Z2910 u128 128),Z4092⟩,⟨(R u82 Z1121 82),(R u98 Z2161 98),(R u63 Z3140 63),(R u82 Z1121 82)⟩,⟨Z1394,(R Z2377 u109 109),Z3813,Z1394⟩⟩,⟨⟨(R u79 (R u71 Z334 71) 79),(R u98 Z1732 98),(R u117 Z2749 117),Z4021⟩,⟨(R u82 Z901 82),(R u71 Z2003 71),Z2965,Z4112⟩,⟨Z1202,Z2229,Z3222,Z1202⟩,⟨Z1437,(R Z2459 u176 176),Z3907,Z1437⟩⟩,⟨⟨(R u65 Z452 65),Z1780,Z2795,Z4054⟩,⟨(R u91 Z961 91),Z2047,Z3017,(R Z4131 u109 109)⟩,⟨Z1229,Z2262,(R u63 Z3241 63),Z1229⟩,⟨Z1504,(R u98 (R u82 Z2577 82) 98),Z3928,Z1504⟩⟩,⟨⟨(R (R Z616 u75 75) u80 80),(R u98 Z1829 98),(R u127 (R u117 Z2847 117) 127),Z4073⟩,⟨Z1051,Z2094,Z3111,Z4155⟩,⟨(R u82 Z1319 82),Z2329,(R u63 Z3272 63),(R u82 Z1319 82)⟩,⟨Z1546,Z2636,Z3949,Z1546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u63 Z1562 63),(R Z2645 u123 123),Z3955⟩,⟨(R u79 (R u77 Z656 77) 79),(R u98 Z1840 98),Z2862,Z4079⟩,⟨(R u18 Z1077 18),Z2117,(R (R Z3119 u123 123) u128 128),Z4164⟩,⟨(R u82 Z1329 82),Z2335,Z3495,(R u82 Z1329 82)⟩⟩,⟨⟨Z141,(R u34 (R u1 Z1668 1) 34),Z2699,Z4000⟩,⟨Z794,(R u98 Z1949 98),(R Z2935 u185 185),Z4099⟩,⟨(R u71 Z1161 71),(R Z2191 u171 171),(R u127 Z3163 127),(R u71 Z1161 71)⟩,⟨(R u91 Z1423 91),(R u63 Z2388 63),Z3854,(R u91 Z1423 91)⟩⟩,⟨⟨(R u79 (R u71 Z346 71) 79),(R u98 Z1740 98),Z2767,Z4026⟩,⟨(R u82 Z909 82),Z2019,Z2992,Z4118⟩,⟨Z1215,Z2242,(R Z3227 u128 128),Z1215⟩,⟨Z1447,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3914,Z1447⟩⟩,⟨⟨(R Z510 u66 66),Z1792,(R u63 Z2814 63),Z4061⟩,⟨(R u82 Z997 82),Z2055,(R u63 Z3030 63),Z4138⟩,⟨(R u91 Z1264 91),Z2269,(R u63 Z3246 63),(R u91 Z1264 91)⟩,⟨Z1529,Z2614,Z3934,Z1529⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1629 u160 160),Z2678,Z3960⟩,⟨(R (R Z695 u13 13) u142 142),Z1854,Z2897,(R Z4083 u109 109)⟩,⟨(R u82 Z1107 82),(R u98 Z2148 98),(R Z3123 u128 128),(R u82 Z1107 82)⟩,⟨(R u91 Z1369 91),Z2368,Z3637,(R u91 Z1369 91)⟩⟩,⟨⟨(R Z190 u66 66),(R u98 (R u65 Z1694 65) 98),(R u117 Z2733 117),Z4011⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1979 u167 167),Z2948,Z4103⟩,⟨(R Z1177 u95 95),Z2198,(R Z3199 u190 190),(R Z1177 u95 95)⟩,⟨(R u91 Z1427 91),(R u63 Z2399 63),Z3899,(R u91 Z1427 91)⟩⟩,⟨⟨(R u71 Z386 71),Z1751,(R u117 Z2782 117),Z4031⟩,⟨(R u82 (R Z916 u66 66) 82),Z2031,Z2998,Z4123⟩,⟨Z1222,Z2254,(R u63 Z3234 63),Z1222⟩,⟨Z1478,Z2488,Z3918,Z1478⟩⟩,⟨⟨Z575,Z1798,(R u63 Z2826 63),Z4065⟩,⟨(R u82 Z1007 82),Z2060,Z3075,Z4146⟩,⟨(R u91 Z1274 91),Z2275,(R u63 Z3265 63),(R u91 Z1274 91)⟩,⟨Z1536,(R Z2620 u179 179),Z3939,Z1536⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1653 u80 80) u95 95),Z2682,Z3988⟩,⟨Z717,(R u34 Z1918 34),(R Z2906 u128 128),Z4087⟩,⟨(R u82 Z1115 82),(R u98 Z2157 98),(R u63 Z3128 63),(R u82 Z1115 82)⟩,⟨(R (R u91 (R Z1391 u75 75) 91) u123 123),Z2374,Z3756,(R (R u91 (R Z1391 u75 75) 91) u123 123)⟩⟩,⟨⟨(R u79 (R u71 Z331 71) 79),(R u34 (R Z1729 u2 2) 34),(R u117 Z2744 117),Z4018⟩,⟨(R u82 (R u65 Z864 65) 82),Z1985,(R Z2960 u123 123),Z4108⟩,⟨Z1192,(R (R (R Z2221 u75 75) u111 111) u123 123),Z3213,Z1192⟩,⟨Z1432,(R Z2456 u176 176),Z3904,Z1432⟩⟩,⟨⟨(R u65 Z440 65),Z1769,(R u117 Z2789 117),Z4051⟩,⟨(R u91 Z951 91),Z2043,Z3013,(R Z4127 u109 109)⟩,⟨Z1226,Z2258,(R u63 Z3238 63),Z1226⟩,⟨(R Z1495 u95 95),(R u34 (R u18 Z2551 18) 34),Z3925,(R Z1495 u95 95)⟩⟩,⟨⟨(R (R Z612 u75 75) u80 80),(R u98 Z1826 98),(R u127 Z2841 127),(R Z4069 u109 109)⟩,⟨(R u82 Z1011 82),Z2076,(R Z3093 u188 188),Z4151⟩,⟨(R u18 Z1303 18),(R (R Z2299 u13 13) u173 173),(R u63 Z3269 63),(R u18 Z1303 18)⟩,⟨Z1541,Z2630,Z3946,Z1541⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z1657 u80 80) u95 95) u128 128),Z2692,Z3994⟩,⟨Z790,(R u98 Z1942 98),(R Z2911 u128 128),Z4095⟩,⟨Z1129,(R u98 Z2163 98),(R u127 Z3151 127),Z1129⟩,⟨Z1407,(R Z2378 u109 109),Z3823,Z1407⟩⟩,⟨⟨(R u79 (R u71 Z335 71) 79),(R u98 Z1735 98),(R u117 Z2750 117),Z4022⟩,⟨(R u82 Z902 82),(R Z2005 u111 111),Z2966,Z4113⟩,⟨Z1210,Z2230,Z3223,Z1210⟩,⟨Z1438,(R Z2460 u176 176),(R Z3908 u109 109),Z1438⟩⟩,⟨⟨Z486,Z1781,Z2799,(R Z4055 u109 109)⟩,⟨(R u91 Z963 91),Z2051,(R u63 Z3019 63),(R Z4132 u109 109)⟩,⟨Z1230,Z2265,(R u63 Z3242 63),Z1230⟩,⟨Z1510,(R u98 (R u82 Z2583 82) 98),Z3929,Z1510⟩⟩,⟨⟨(R Z617 u80 80),(R u98 Z1836 98),(R u127 Z2849 127),Z4075⟩,⟨(R u117 Z1053 117),Z2100,Z3112,Z4156⟩,⟨(R u82 Z1322 82),Z2330,(R u63 Z3273 63),(R u82 Z1322 82)⟩,⟨Z1547,Z2639,Z3950,Z1547⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u63 Z1568 63),(R Z2646 u123 123),Z3957⟩,⟨(R (R u77 (R Z669 u69 69) 77) u109 109),(R u98 Z1841 98),Z2869,Z4080⟩,⟨(R u18 Z1088 18),(R u34 Z2131 34),(R (R Z3120 u123 123) u128 128),Z4165⟩,⟨(R u82 Z1331 82),Z2339,Z3496,(R u82 Z1331 82)⟩⟩,⟨⟨Z175,(R u34 (R u1 Z1669 1) 34),(R u117 Z2727 117),Z4004⟩,⟨Z795,Z1958,(R Z2938 u185 185),Z4100⟩,⟨(R u71 Z1165 71),(R Z2193 u171 171),(R u127 (R u117 Z3165 117) 127),(R u71 Z1165 71)⟩,⟨(R u91 Z1424 91),(R u63 Z2390 63),Z3866,(R u91 Z1424 91)⟩⟩,⟨⟨(R u71 (R Z349 u69 69) 71),(R u98 Z1742 98),Z2768,Z4027⟩,⟨(R u82 Z910 82),Z2020,Z2994,Z4120⟩,⟨Z1216,Z2250,(R Z3229 u128 128),Z1216⟩,⟨(R Z1469 u157 157),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3915,(R Z1469 u157 157)⟩⟩,⟨⟨Z516,Z1794,(R u63 Z2815 63),Z4062⟩,⟨(R u82 Z998 82),Z2056,(R u63 Z3035 63),Z4139⟩,⟨(R u91 Z1265 91),Z2270,(R (R u63 Z3247 63) u191 191),(R u91 Z1265 91)⟩,⟨Z1530,(R Z2615 u179 179),Z3936,Z1530⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1630 u160 160),Z2679,Z3981⟩,⟨(R u77 Z703 77),Z1867,Z2898,(R Z4084 u109 109)⟩,⟨(R u82 Z1109 82),(R u98 Z2151 98),Z3124,(R u82 Z1109 82)⟩,⟨(R (R u91 (R Z1388 u75 75) 91) u95 95),Z2369,Z3639,(R (R u91 (R Z1388 u75 75) 91) u95 95)⟩⟩,⟨⟨(R Z191 u66 66),(R u98 (R u65 Z1695 65) 98),(R u117 Z2734 117),Z4012⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1982 u7 7) u167 167),Z2957,(R Z4104 u109 109)⟩,⟨Z1182,(R (R Z2217 u111 111) u123 123),(R Z3200 u190 190),Z1182⟩,⟨(R u91 Z1428 91),Z2435,Z3900,(R u91 Z1428 91)⟩⟩,⟨⟨Z398,Z1752,(R u117 Z2783 117),Z4032⟩,⟨Z917,Z2039,Z3003,(R Z4124 u109 109)⟩,⟨Z1223,Z2255,(R u63 Z3235 63),Z1223⟩,⟨(R u77 Z1479 77),(R Z2513 u53 53),Z3921,(R u77 Z1479 77)⟩⟩,⟨⟨Z585,Z1799,(R u127 (R u117 Z2834 117) 127),Z4066⟩,⟨(R u82 Z1008 82),Z2063,Z3081,Z4147⟩,⟨(R u91 Z1277 91),Z2281,(R u63 Z3266 63),(R u91 Z1277 91)⟩,⟨Z1538,Z2623,Z3942,Z1538⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1654 u95 95) u128 128),Z2683,Z3989⟩,⟨(R Z723 u80 80),(R u98 Z1932 98),(R Z2907 u128 128),Z4090⟩,⟨(R u82 Z1119 82),(R u98 Z2158 98),(R u63 Z3136 63),(R u82 Z1119 82)⟩,⟨(R (R (R u91 (R Z1392 u75 75) 91) u95 95) u123 123),Z2375,Z3765,(R (R (R u91 (R Z1392 u75 75) 91) u95 95) u123 123)⟩⟩,⟨⟨(R u71 Z332 71),(R u98 Z1730 98),(R u117 Z2747 117),Z4019⟩,⟨(R u82 (R u65 Z866 65) 82),(R u71 Z1988 71),(R Z2961 u123 123),Z4110⟩,⟨Z1197,(R (R (R Z2222 u75 75) u111 111) u123 123),Z3220,Z1197⟩,⟨Z1433,(R Z2457 u176 176),Z3905,Z1433⟩⟩,⟨⟨(R u77 (R u65 Z449 65) 77),Z1777,Z2793,Z4052⟩,⟨(R u91 Z952 91),Z2045,Z3015,(R Z4129 u109 109)⟩,⟨Z1227,Z2259,(R u63 Z3239 63),Z1227⟩,⟨Z1500,(R u34 (R u18 Z2560 18) 34),Z3926,Z1500⟩⟩,⟨⟨(R (R Z613 u75 75) u80 80),(R u98 Z1827 98),(R u127 (R u117 Z2843 117) 127),Z4070⟩,⟨(R u82 Z1012 82),Z2077,(R Z3094 u188 188),Z4152⟩,⟨(R u18 Z1306 18),(R (R Z2300 u13 13) u173 173),(R u63 Z3270 63),(R u18 Z1306 18)⟩,⟨Z1542,Z2632,Z3947,Z1542⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z1659,Z2693,Z3996⟩,⟨Z791,(R u98 Z1943 98),Z2912,Z4096⟩,⟨Z1133,Z2166,(R u127 (R u117 Z3152 117) 127),Z1133⟩,⟨Z1412,(R Z2379 u109 109),Z3847,Z1412⟩⟩,⟨⟨(R u71 Z336 71),(R u98 Z1736 98),(R u117 Z2751 117),Z4023⟩,⟨(R u82 Z903 82),Z2011,Z2977,(R Z4114 u109 109)⟩,⟨Z1211,Z2233,(R Z3224 u128 128),Z1211⟩,⟨Z1439,(R Z2461 u176 176),Z3909,Z1439⟩⟩,⟨⟨Z497,Z1789,Z2805,Z4056⟩,⟨Z966,Z2052,(R u63 Z3023 63),Z4134⟩,⟨Z1231,Z2266,(R u63 Z3243 63),Z1231⟩,⟨Z1516,(R u98 (R u82 Z2586 82) 98),(R Z3930 u109 109),Z1516⟩⟩,⟨⟨(R u79 (R u77 Z645 77) 79),(R u98 Z1837 98),(R u127 Z2850 127),Z4076⟩,⟨(R u117 Z1058 117),Z2106,Z3113,Z4157⟩,⟨(R u82 Z1323 82),Z2331,(R u63 Z3274 63),(R u82 Z1323 82)⟩,⟨Z1548,(R Z2641 u123 123),(R Z3951 u109 109),Z1548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1606,Z2647,Z3958⟩,⟨Z671,Z1850,Z2888,Z4081⟩,⟨(R u18 Z1094 18),(R u34 Z2132 34),(R Z3121 u123 123),Z4166⟩,⟨(R u82 Z1332 82),Z2345,Z3632,(R u82 Z1332 82)⟩⟩,⟨⟨Z184,(R u98 (R u65 Z1689 65) 98),(R u117 Z2730 117),Z4006⟩,⟨Z796,Z1959,Z2946,Z4101⟩,⟨(R u71 Z1167 71),(R Z2195 u171 171),Z3177,(R u71 Z1167 71)⟩,⟨(R u91 Z1425 91),(R u63 Z2394 63),Z3895,(R u91 Z1425 91)⟩⟩,⟨⟨(R (R Z378 u7 7) u136 136),(R u98 (R Z1745 u66 66) 98),(R Z2776 u53 53),Z4028⟩,⟨(R u82 Z912 82),Z2021,Z2995,Z4121⟩,⟨Z1217,Z2252,(R u63 Z3232 63),Z1217⟩,⟨(R (R Z1470 u13 13) u157 157),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3916,(R (R Z1470 u13 13) u157 157)⟩⟩,⟨⟨Z571,Z1795,(R u63 Z2823 63),Z4063⟩,⟨(R u82 Z999 82),Z2057,Z3071,Z4140⟩,⟨Z1268,Z2271,(R u127 Z3254 127),Z1268⟩,⟨Z1533,(R Z2616 u179 179),Z3937,Z1533⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1631 u160 160),Z2680,Z3982⟩,⟨(R u77 Z704 77),(R u117 Z1881 117),Z2901,Z4085⟩,⟨(R u82 Z1113 82),(R u98 Z2152 98),(R u63 Z3125 63),(R u82 Z1113 82)⟩,⟨(R (R (R u91 Z1389 91) u95 95) u123 123),Z2370,Z3641,(R (R (R u91 Z1389 91) u95 95) u123 123)⟩⟩,⟨⟨Z289,(R u34 Z1714 34),(R u117 Z2735 117),Z4014⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z1983 u7 7) u167 167),Z2958,Z4105⟩,⟨Z1190,(R (R Z2218 u75 75) u111 111),(R Z3201 u190 190),Z1190⟩,⟨(R u91 Z1429 91),Z2446,Z3902,(R u91 Z1429 91)⟩⟩,⟨⟨(R Z405 u80 80),Z1763,(R u117 Z2787 117),Z4033⟩,⟨(R u91 Z948 91),Z2040,Z3004,(R Z4125 u109 109)⟩,⟨Z1224,Z2256,(R u63 Z3236 63),Z1224⟩,⟨Z1482,(R u117 Z2525 117),Z3922,Z1482⟩⟩,⟨⟨Z607,(R u34 Z1800 34),(R u127 Z2837 127),Z4067⟩,⟨(R u82 Z1009 82),Z2064,Z3087,Z4148⟩,⟨Z1286,Z2282,(R u63 Z3267 63),Z1286⟩,⟨Z1539,Z2624,Z3943,Z1539⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z1655 u80 80) u95 95) u128 128),Z2690,Z3991⟩,⟨Z788,(R u98 Z1936 98),(R Z2909 u128 128),Z4091⟩,⟨(R u82 Z1120 82),(R u98 Z2160 98),(R u63 Z3137 63),(R u82 Z1120 82)⟩,⟨(R (R (R u91 (R Z1393 u75 75) 91) u95 95) u123 123),(R Z2376 u109 109),Z3773,(R (R (R u91 (R Z1393 u75 75) 91) u95 95) u123 123)⟩⟩,⟨⟨(R u71 Z333 71),(R u98 Z1731 98),(R u117 Z2748 117),Z4020⟩,⟨(R u18 (R Z900 u2 2) 18),(R u71 Z1991 71),(R Z2964 u123 123),Z4111⟩,⟨Z1200,Z2223,Z3221,Z1200⟩,⟨Z1436,(R Z2458 u176 176),Z3906,Z1436⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z1778,Z2794,Z4053⟩,⟨(R u91 Z960 91),Z2046,Z3016,(R Z4130 u109 109)⟩,⟨Z1228,Z2261,(R u63 Z3240 63),Z1228⟩,⟨Z1503,(R u34 (R u18 Z2561 18) 34),Z3927,Z1503⟩⟩,⟨⟨(R (R Z614 u75 75) u80 80),(R u98 Z1828 98),(R u127 (R u117 Z2846 117) 127),Z4072⟩,⟨Z1023,Z2093,(R Z3096 u188 188),Z4154⟩,⟨(R u82 Z1316 82),(R (R Z2302 u13 13) u173 173),(R u63 Z3271 63),(R u82 Z1316 82)⟩,⟨Z1545,Z2633,Z3948,Z1545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u34 (R u1 Z1663 1) 34),Z2696,(R Z3997 u109 109)⟩,⟨Z792,(R u98 Z1944 98),Z2916,Z4097⟩,⟨(R (R Z1153 u7 7) u151 151),Z2170,(R u127 Z3154 127),(R (R Z1153 u7 7) u151 151)⟩,⟨Z1413,(R Z2380 u109 109),Z3848,Z1413⟩⟩,⟨⟨(R u79 (R u71 Z343 71) 79),(R u98 Z1737 98),(R u117 Z2752 117),(R Z4024 u109 109)⟩,⟨(R u82 Z906 82),Z2013,Z2978,Z4115⟩,⟨Z1212,Z2235,(R Z3225 u128 128),Z1212⟩,⟨Z1440,Z2472,Z3911,Z1440⟩⟩,⟨⟨Z498,Z1790,Z2806,Z4058⟩,⟨Z970,Z2053,(R u63 Z3024 63),Z4135⟩,⟨Z1235,Z2267,(R u63 Z3244 63),Z1235⟩,⟨Z1527,(R u98 (R u82 Z2587 82) 98),Z3931,Z1527⟩⟩,⟨⟨(R u79 (R u77 Z647 77) 79),(R u98 Z1838 98),(R u127 Z2852 127),Z4077⟩,⟨(R u117 Z1064 117),(R Z2112 u109 109),Z3117,Z4162⟩,⟨(R u82 Z1325 82),Z2332,Z3317,(R u82 Z1325 82)⟩,⟨Z1551,(R Z2642 u123 123),Z3952,Z1551⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
