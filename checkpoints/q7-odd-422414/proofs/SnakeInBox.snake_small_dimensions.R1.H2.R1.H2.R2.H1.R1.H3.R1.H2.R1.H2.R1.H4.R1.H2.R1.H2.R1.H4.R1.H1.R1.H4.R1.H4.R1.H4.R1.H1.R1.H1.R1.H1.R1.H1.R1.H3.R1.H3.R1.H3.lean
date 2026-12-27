import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2577046 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1360121175480778766) (lf 6510338139) (lf 3506553)) (node (lf 87420906365063) (lf 11658900734476825231388) (lf 62129722712109) (lf 15369207836)) (node (lf 14563877015) (lf 7315529805) (lf 8658034785) (lf 1597494)) (node (lf 53328528793617) (lf 66526963769429) (lf 3350935) (lf 933989))) (node (node (lf 4764852231) (lf 63225878454323) (lf 123709890961617) (lf 83572547584016)) (node (lf 3422724115) (lf 11953940565911115726914) (lf 62129722695761) (lf 15369224222)) (node (lf 87421711769739) (lf 12322848423588385046542) (lf 3490059) (lf 15369453626)) (node (lf 1417379) (lf 51133398212635) (lf 3490127) (lf 983154))) (node (node (lf 1812062219) (lf 1482901) (lf 1908965) (lf 9664610320)) (node (lf 15944596496403) (lf 13490512007) (lf 66528306159669) (lf 14631067738)) (node (lf 8043618171440365453450) (lf 123709085524113) (lf 3490079) (lf 15705071722)) (node (lf 32438747504683) (lf 53332555817037) (lf 3514795) (lf 32438747504683))) (node (node (lf 95118293049483) (lf 11584834534455803985946) (lf 66528037642281) (lf 128653061865496)) (node (lf 30238650327047) (lf 14564270217) (lf 14020102025498824769596) (lf 11677384750)) (node (lf 17044242358287) (lf 6241820693) (lf 3522863) (lf 14630715482)) (node (lf 8633913991695749628042) (lf 139103053766861) (lf 3441009) (lf 8633913991695749628042)))) (node (node (node (lf 1597575) (lf 96218677297294) (lf 6376087583) (lf 3375485)) (node (lf 711647915559436422) (lf 4228309039) (lf 110016824868412175078228012) (lf 10469916700)) (node (lf 17044376608787) (lf 15906480331) (lf 3195139) (lf 1876022)) (node (lf 53328528744465) (lf 53332287234073) (lf 3227973) (lf 15704342630))) (node (node (lf 10134610055) (lf 92487031301390908245950482) (lf 15101264080) (lf 10939924496)) (node (lf 5570256915) (lf 1679561) (lf 1657395039200673872) (lf 10604134430)) (node (lf 120407060603027) (lf 1712209) (lf 3178773) (lf 12483182650)) (node (lf 1876149) (lf 12765570287405265141786) (lf 3293523) (lf 1876149))) (node (node (lf 5033385995) (lf 1396149973036711958) (lf 57731273482279) (lf 86871619387416)) (node (lf 86321931657363) (lf 5973286983) (lf 112434676557187076642734132) (lf 1876131)) (node (lf 85835946946058649289785356) (lf 63228026200147) (lf 3195173) (lf 1597554)) (node (lf 58827831861259) (lf 68725987057749) (lf 3342691) (lf 58827831861259))) (node (node (lf 25839664226315) (lf 12550815914) (lf 59930565173291) (lf 138548666662936)) (node (lf 87421443301511) (lf 6107521035) (lf 16980541676) (lf 119858445107246)) (node (lf 86441664369572064459407374) (lf 16443416787) (lf 3408183) (lf 15033221216)) (node (lf 7315234859) (lf 123709890928797) (lf 3539313) (lf 7315234859)))) (node (node (node (lf 1335443) (lf 16174669969) (lf 53332555800609) (lf 3539325)) (node (lf 1187857) (lf 581699) (lf 139104127639725) (lf 10940039198)) (node (lf 50031738724379) (lf 15906611405) (lf 3326211) (lf 933942)) (node (lf 352291) (lf 14564368537) (lf 3211591) (lf 16912449638))) (node (node (lf 13745036271623) (lf 102266662445218) (lf 106994141352965631956762658) (lf 9664225296)) (node (lf 12013707411) (lf 1876173) (lf 64329148424243) (lf 11678277678)) (node (lf 102815008776339) (lf 7584096337) (lf 3490073) (lf 15033172035)) (node (lf 56628540153895) (lf 120960977617098) (lf 3473755) (lf 56628540153895))) (node (node (lf 10403045515) (lf 1474712) (lf 1612345848116068390) (lf 10200989720)) (node (lf 954862087250813074) (lf 7047159881) (lf 13872528070710125199448) (lf 15704809578)) (node (lf 121506572181645) (lf 14698586323) (lf 3522857) (lf 16913031292)) (node (lf 129205167038635) (lf 68725987057693) (lf 3211625) (lf 129205167038635))) (node (node (lf 3154255887) (lf 33539064504349) (lf 1630361895557480490) (lf 95667980976156)) (node (lf 10671546503) (lf 981896882577490058) (lf 1056863) (lf 11677777966)) (node (lf 10671571086) (lf 16443482325) (lf 3522871) (lf 15033368672)) (node (lf 15906218155) (lf 139103053717661) (lf 3178869) (lf 15906218155)))) (node (node (node (lf 1006706695) (lf 131953073684624) (lf 106390194929471084095537184) (lf 3441023)) (node (lf 14026940559) (lf 1630403) (lf 8855504637150434525356) (lf 13087522846)) (node (lf 50029859659787) (lf 5436399631) (lf 3482023) (lf 13087752250)) (node (lf 1400995) (lf 123709622493337) (lf 3359055) (lf 138554169589866))) (node (node (lf 109960827576454) (lf 7852171315) (lf 860261) (lf 15369109520)) (node (lf 12013756563) (lf 6912811079) (lf 1666395090623021106) (lf 12483584058)) (node (lf 120409073901723) (lf 62128917192721) (lf 3359007) (lf 1876163)) (node (lf 11208507526) (lf 990912328639266970) (lf 3318163) (lf 11208507526))) (node (node (lf 13624369291) (lf 33539064422427) (lf 62129454243881) (lf 123155503644696)) (node (lf 30238247673875) (lf 13490512009) (lf 2072701) (lf 1335410)) (node (lf 120956816359564) (lf 5973385299) (lf 3408175) (lf 14630568026)) (node (lf 129205167022219) (lf 139103322218715) (lf 3244397) (lf 129205167022219))) (node (node (lf 25840603750407) (lf 68723570860061) (lf 129758144315562) (lf 13087506460)) (node (lf 48929945346057) (lf 5436448843) (lf 8658067577) (lf 11677925422)) (node (lf 18144022470673) (lf 1777815) (lf 3522875) (lf 15704342629)) (node (lf 1433647) (lf 9298167940976811344028) (lf 3408249) (lf 1433647))))) (node (node (node (node (lf 1138823) (lf 11142112669538808283150) (lf 794719) (lf 3539321)) (node (lf 96217938927759) (lf 4228341815) (lf 68726792478765) (lf 10469818396)) (node (lf 14563877013) (lf 7315628109) (lf 8657969249) (lf 14630469686)) (node (lf 18143888220177) (lf 53332287332377) (lf 3547567) (lf 1876082))) (node (node (lf 4764917767) (lf 32439284424723) (lf 123709823844560) (lf 85771570872336)) (node (lf 3422740499) (lf 1646787) (lf 13577380161132188991568) (lf 10604036126)) (node (lf 102815008792731) (lf 1504253957957566478) (lf 3326221) (lf 12483084346)) (node (lf 1482915) (lf 12765570287955625001034) (lf 3539279) (lf 16912449650))) (node (node (lf 2885804043) (lf 2007221) (lf 1941733) (lf 9664659472)) (node (lf 46731190542357) (lf 109964519030918) (lf 68727597867093) (lf 15033172003)) (node (lf 8043618172539877081226) (lf 132506252353681) (lf 3522847) (lf 16107044931)) (node (lf 58827831877675) (lf 68725987057755) (lf 3539297) (lf 58827831877675))) (node (node (lf 112711552966797) (lf 11584834533905444192282) (lf 108807456308923179341512744) (lf 131951596797976)) (node (lf 10256632912558071889926) (lf 1663051) (lf 14020102025498287898684) (lf 102266258800686)) (node (lf 86441664369572614550798358) (lf 7852433429) (lf 3162419) (lf 138553095848026)) (node (lf 1417261) (lf 121510733389981) (lf 3457393) (lf 1417261)))) (node (node (node (lf 1204363) (lf 1433773) (lf 778271) (lf 3391869)) (node (lf 783705509597364358) (lf 4228309023) (lf 139104396091627) (lf 10469965852)) (node (lf 17044376608779) (lf 14832771277) (lf 3227907) (lf 835638)) (node (lf 10625756950164884652048) (lf 66526963769369) (lf 3260741) (lf 16107044966))) (node (node (lf 13355835527) (lf 92487031319405306755432466) (lf 1859683) (lf 95667175669776)) (node (lf 5570453523) (lf 1745097) (lf 16175177961) (lf 10604183582)) (node (lf 102814874558603) (lf 6510223437) (lf 3277077) (lf 12483231802)) (node (lf 125356406571170) (lf 121510733439131) (lf 3342675) (lf 125356406571170))) (node (node (lf 80396297311661228071944203) (lf 1396149973036613654) (lf 57731273252903) (lf 10200834072)) (node (lf 99516339626131) (lf 5973352521) (lf 138554908639412) (lf 835619)) (node (lf 85837127663781805736280076) (lf 63228026183699) (lf 3260709) (lf 983107)) (node (lf 90067113590792198824411146) (lf 53332555767837) (lf 3359079) (lf 90067113590792198824411146))) (node (node (lf 17043571204103) (lf 12550815898) (lf 1630362445917470794) (lf 86871887822876)) (node (lf 10671562903) (lf 99740291233316286277107722) (lf 16980541660) (lf 123156980039726)) (node (lf 87421577519247) (lf 14832836821) (lf 3424567) (lf 128657893703776)) (node (lf 4094009357) (lf 139103322218701) (lf 3359091) (lf 4094009357)))) (node (node (node (lf 1597587) (lf 1417361) (lf 53332555735073) (lf 3359103)) (node (lf 10035389081661512728584) (lf 614467) (lf 139104396091597) (lf 95668115193886)) (node (lf 32437673615379) (lf 14832738445) (lf 3350935) (lf 983094)) (node (lf 417827) (lf 15101272265) (lf 3342663) (lf 131957099724906))) (node (node (lf 40133852274697) (lf 98968060313746) (lf 125359560868002) (lf 13087408144)) (node (lf 10403111059) (lf 1876181) (lf 1666395641519816786) (lf 442403)) (node (lf 120407194820755) (lf 6510223377) (lf 3522841) (lf 15033983072)) (node (lf 30239724199943) (lf 990912328639266970) (lf 3490139) (lf 30239724199943))) (node (node (lf 11476787339) (lf 1531963) (lf 1612345298024710182) (lf 102264782405656)) (node (lf 954862087519248530) (lf 5973286921) (lf 1693423836756607080) (lf 16107044899)) (node (lf 86321998758028) (lf 14698569875) (lf 3244331) (lf 123159932829786)) (node (lf 102816082649227) (lf 105181121517887267174711324) (lf 3359083) (lf 102816082649227))) (node (node (lf 25840603750411) (lf 68723570860085) (lf 129758144512202) (lf 10469425180)) (node (lf 711652314142883974) (lf 1053954476615417994) (lf 1056831) (lf 128654538260526)) (node (lf 10671538318) (lf 14832803989) (lf 3359035) (lf 138553498501216)) (node (lf 1417357) (lf 139103053652125) (lf 3309941) (lf 1417357)))) (node (node (node (lf 2617319431) (lf 1466419) (lf 106390194929471084095471648) (lf 3473791)) (node (lf 936828446616682632) (lf 1663171) (lf 9298226494919463764140) (lf 119857371365406)) (node (lf 50031738740763) (lf 6375956551) (lf 3514795) (lf 119859250413626)) (node (lf 1466531) (lf 123709622395033) (lf 3408207) (lf 16107061360))) (node (node (lf 109961364447366) (lf 7852236853) (lf 893029) (lf 9664512016)) (node (lf 14161240211) (lf 4899528711) (lf 2007157) (lf 1597475)) (node (lf 120409073868947) (lf 132506252353741) (lf 3408159) (lf 835651)) (node (lf 7046766601) (lf 120410617757850) (lf 3375457) (lf 7046766601))) (node (node (lf 13624500363) (lf 32439015923739) (lf 66527500755017) (lf 10201374744)) (node (lf 30238650343447) (lf 14564335817) (lf 68727329235005) (lf 1335416)) (node (lf 1302559) (lf 7852433491) (lf 3440943) (lf 128657491050586)) (node (lf 6862972516324592599178) (lf 123709890977949) (lf 3285391) (lf 6862972516324592599178))) (node (node (lf 2080497671) (lf 68723570810909) (lf 129207784521898) (lf 119857237147676)) (node (lf 10330573015638421454868) (lf 6241755211) (lf 8658067569) (lf 138550143057966)) (node (lf 53328528793629) (lf 1728663) (lf 3178813) (lf 15705350250)) (node (lf 25841409253391) (lf 9298167940976811278492) (lf 3424633) (lf 25841409253391))))) (node (node (node (node (lf 1204359) (lf 11745452199) (lf 6510338079) (lf 3187075)) (node (lf 96217938911371) (lf 4228341807) (lf 68727060930637) (lf 128653330300956)) (node (lf 972861642219094152) (lf 14027432139) (lf 3162371) (lf 15033172022)) (node (lf 53328528777241) (lf 66526426865689) (lf 3178821) (lf 1876088))) (node (node (lf 9597689991) (lf 63225878470707) (lf 15101296856) (lf 86871082516496)) (node (lf 5570224147) (lf 1679555) (lf 1657395039200706664) (lf 128653464518686)) (node (lf 120407194837147) (lf 1504253957957533710) (lf 3490065) (lf 128655343566906)) (node (lf 1482925) (lf 12765570287955625000986) (lf 3162451) (lf 16912449656))) (node (node (lf 5033287691) (lf 16443154581) (lf 2007269) (lf 138548129792016)) (node (lf 10182981059645284720658) (lf 1646665) (lf 68727597867061) (lf 15033720928)) (node (lf 1286173) (lf 1080978823225868432) (lf 3178785) (lf 16107724912)) (node (lf 32438747488267) (lf 53332555816989) (lf 3162467) (lf 32438747488267))) (node (node (lf 918828891648401546) (lf 102816351084699) (lf 15638233288) (lf 10201481240)) (node (lf 87421443301523) (lf 6107537483) (lf 139104664527069) (lf 11677491246)) (node (lf 86441664369572614550798350) (lf 14564368595) (lf 3309875) (lf 15033213024)) (node (lf 4094009387) (lf 139103053766813) (lf 3482023) (lf 4094009387)))) (node (node (node (lf 1335435) (lf 1433745) (lf 1843297) (lf 3416479)) (node (lf 783713206245908618) (lf 4228243487) (lf 132507057873101) (lf 138548935098396)) (node (lf 32437673631771) (lf 15906513101) (lf 3260675) (lf 15704342582)) (node (lf 1335331) (lf 66526426767385) (lf 3293509) (lf 933990))) (node (node (lf 11208417415) (lf 102816485367955) (lf 63229100089443) (lf 9664118800)) (node (lf 10134659219) (lf 1876169) (lf 16175177937) (lf 138549069316126)) (node (lf 120407060603019) (lf 7583965261) (lf 3211543) (lf 138550948364346)) (node (lf 1368103) (lf 121510733373595) (lf 3359067) (lf 1368103))) (node (node (lf 9597722763) (lf 11437260579116744491030) (lf 1612345848116297798) (lf 10939990040)) (node (lf 99516339658901) (lf 7047094345) (lf 134705476960436) (lf 1335398)) (node (lf 121506572230805) (lf 12470404363979179180050) (lf 3309861) (lf 1597560)) (node (lf 90068884478223274941366282) (lf 68725987057741) (lf 3424615) (lf 90068884478223274941366282))) (node (node (lf 25840603766799) (lf 12550750362) (lf 1630362445917470762) (lf 10469269532)) (node (lf 10268893319) (lf 129207314784459) (lf 16980476124) (lf 11677769774)) (node (lf 87421510402190) (lf 16443449557) (lf 3473719) (lf 131956428636256)) (node (lf 7315365933) (lf 123709890863261) (lf 3391859) (lf 7315365933)))) (node (node (node (lf 873787397950750854) (lf 1974445) (lf 53332287299617) (lf 3383707)) (node (lf 9731956877) (lf 680003) (lf 139104396091565) (lf 10603642910)) (node (lf 50029859659795) (lf 5436432455) (lf 3416479) (lf 16912449590)) (node (lf 811043) (lf 15101272217) (lf 3244363) (lf 15704408170))) (node (node (lf 110510650499207) (lf 1482805) (lf 1876069) (lf 119856431841296)) (node (lf 12013723795) (lf 1026937276964864194) (lf 1666395641519816754) (lf 1335350)) (node (lf 102815008776331) (lf 7583965201) (lf 3244315) (lf 1876035)) (node (lf 56628540203047) (lf 120960977617050) (lf 3244381) (lf 56628540203047))) (node (node (lf 13624270987) (lf 33539064487979) (lf 66528037642343) (lf 13087473688)) (node (lf 1237015) (lf 7047028745) (lf 1693423836756607064) (lf 16107462768)) (node (lf 120956816408724) (lf 981901281160872082) (lf 3309867) (lf 14630559834)) (node (lf 129205167055019) (lf 123709890978005) (lf 3391851) (lf 129205167055019))) (node (node (lf 2080497675) (lf 33539064438813) (lf 129758144512170) (lf 102265050841116)) (node (lf 1253401) (lf 8634058123378647646346) (lf 778303) (lf 131953073193006)) (node (lf 87421510402190) (lf 1777875) (lf 3391803) (lf 835685)) (node (lf 1941677) (lf 9298167940976811344076) (lf 3252619) (lf 1941677)))) (node (node (node (lf 1543626759) (lf 32439284441139) (lf 106390194929471083827036192) (lf 3506559)) (node (lf 1204243) (lf 1728707) (lf 9298240007367613317292) (lf 123155906297886)) (node (lf 85232590957988797898440714) (lf 5033746447) (lf 3547567) (lf 123157785346106)) (node (lf 1859747) (lf 1008925627771322520) (lf 3440975) (lf 16107110512))) (node (node (lf 109961364504713) (lf 1482931) (lf 958565) (lf 128652524994576)) (node (lf 14161436819) (lf 6912794631) (lf 68727597867123) (lf 1597603)) (node (lf 6862900449933387776138) (lf 123709085556881) (lf 3440927) (lf 1597542)) (node (lf 1333122667058085896) (lf 1810525) (lf 3440993) (lf 1333122667058085896))) (node (node (lf 7453250302387237781643) (lf 11584834534455804051498) (lf 66527500754985) (lf 15369175064)) (node (lf 30238247673863) (lf 14027399305) (lf 14020102025498824900700) (lf 16912449571)) (node (lf 18144022454295) (lf 6241853525) (lf 3457327) (lf 131956025983066)) (node (lf 8633859947400709554314) (lf 139103053766869) (lf 3375473) (lf 8633859947400709554314))) (node (node (lf 3154370575) (lf 68723570745373) (lf 1941613) (lf 123155772080156)) (node (lf 10330573015638421454856) (lf 7315497035) (lf 8658067553) (lf 12482723894)) (node (lf 18144022437905) (lf 118761350283414) (lf 3277117) (lf 16107044965)) (node (lf 1360121175480811558) (lf 9298154428528259072156) (lf 3449251) (lf 1360121175480811558))))) (node (node (node (node (lf 1335431) (lf 11745452175) (lf 778331) (lf 3219847)) (node (lf 96217938911367) (lf 4228341791) (lf 68727060930605) (lf 131951865233436)) (node (lf 1269787) (lf 14832738507) (lf 3187075) (lf 827446)) (node (lf 53328528777233) (lf 66526963769417) (lf 3195205) (lf 16913309820))) (node (node (lf 13355786375) (lf 63225610002451) (lf 15101296848) (lf 9663963152)) (node (lf 3422773267) (lf 1745091) (lf 1657395039200706640) (lf 131951999451166)) (node (lf 102814874558611) (lf 1504253957554880526) (lf 3522833) (lf 131953878499386)) (node (lf 1876141) (lf 12765570287955624935450) (lf 3277139) (lf 1876141))) (node (node (lf 2885902347) (lf 1396149973036711974) (lf 57731273482311) (lf 85772107743256)) (node (lf 10182981059645553156114) (lf 5436416071) (lf 112434676543674628493180980) (lf 1335397)) (node (lf 51131384602653) (lf 1728595) (lf 3178789) (lf 933955)) (node (lf 58827831894059) (lf 68725718605853) (lf 3309923) (lf 58827831894059))) (node (node (lf 1171471) (lf 102816283967642) (lf 1925227) (lf 10201530392)) (node (lf 10268893331) (lf 7181393995) (lf 139104597410012) (lf 13087653934)) (node (lf 86441664369572614550765582) (lf 14832804051) (lf 3359031) (lf 15369764960)) (node (lf 3020251149) (lf 139103322218709) (lf 3506545) (lf 3020251149)))) (node (node (node (lf 1597579) (lf 1974447) (lf 53332555800657) (lf 3473789)) (node (lf 783713206245908614) (lf 1597507) (lf 139104127639757) (lf 10603487262)) (node (lf 50029859676187) (lf 14027432077) (lf 3293443) (lf 16107044918)) (node (lf 319523) (lf 15101272277) (lf 3342661) (lf 983142))) (node (node (lf 7305658333200028598407) (lf 837768498751226002) (lf 106993846205060452603936802) (lf 102264245534736)) (node (lf 10403094675) (lf 1745101) (lf 132506990739664) (lf 11677319203)) (node (lf 120409073885339) (lf 6510223433) (lf 3375385) (lf 14631329882)) (node (lf 30239724216359) (lf 120410684874907) (lf 3391835) (lf 30239724216359))) (node (node (lf 10403029131) (lf 1482905) (lf 1612345848116297766) (lf 95667712540696)) (node (lf 117108525703317) (lf 5436416009) (lf 66528306077785) (lf 15704342563)) (node (lf 121506572230797) (lf 12470512450370236071954) (lf 3326245) (lf 16912449603)) (node (lf 102816082665643) (lf 53332555702301) (lf 3457383) (lf 102816082665643))) (node (node (lf 2080514063) (lf 102816283967642) (lf 1630362445917274154) (lf 10940022812)) (node (lf 10671546515) (lf 129207314768011) (lf 139104597410012) (lf 15369355310)) (node (lf 10671571094) (lf 14564368533) (lf 3506487) (lf 15033319520)) (node (lf 1417387) (lf 139103322218653) (lf 3424627) (lf 1417387)))) (node (node (node (lf 1105927) (lf 1974417) (lf 106390194929471084095537232) (lf 3408255)) (node (lf 114908697059465) (lf 811075) (lf 139104127393965) (lf 102265185058846)) (node (lf 32437673615371) (lf 5436432399) (lf 3449251) (lf 12482797626)) (node (lf 1368227) (lf 14564270233) (lf 3342667) (lf 15704457322))) (node (node (lf 110511187370119) (lf 4094074931) (lf 827491) (lf 123154966773776)) (node (lf 14161207443) (lf 1630279) (lf 1666395641519685682) (lf 12482723875)) (node (lf 120407194820747) (lf 62128917192777) (lf 3375389) (lf 1597541)) (node (lf 56628003266567) (lf 120960977551514) (lf 3342685) (lf 56628003266567))) (node (node (lf 11476885643) (lf 33539064487963) (lf 62129454243913) (lf 119856968712216)) (node (lf 17044108140563) (lf 14027399367) (lf 1693423836756508760) (lf 933923)) (node (lf 120956816408716) (lf 1744981) (lf 3359023) (lf 15369715802)) (node (lf 129204361715851) (lf 123709890977997) (lf 3457387) (lf 129204361715851))) (node (node (lf 3154239499) (lf 68723570860077) (lf 1062978719843958954) (lf 10469531676)) (node (lf 48930482233367) (lf 1679437) (lf 210015311609918) (lf 11677876270)) (node (lf 18144022470681) (lf 1777863) (lf 3440955) (lf 1876070)) (node (lf 15906218125) (lf 8265136760400524181660) (lf 3375481) (lf 15906218125)))) (node (node (node (lf 2617368583) (lf 63225610018867) (lf 106390194929469984315408416) (lf 3539327)) (node (lf 1812111379) (lf 1859779) (lf 1974385) (lf 10604027934)) (node (lf 87421711769747) (lf 1504253957957566534) (lf 3383707) (lf 12483076154)) (node (lf 10773348927599370633250) (lf 1794139) (lf 3457359) (lf 138554572243056))) (node (node (lf 1138699) (lf 16443154611) (lf 1876195) (lf 131951059927056)) (node (lf 7748434236364146507923) (lf 12027736542807803314182) (lf 66528306159701) (lf 14630469667)) (node (lf 8043492070650799079562) (lf 132506252353737) (lf 3473695) (lf 15704342595)) (node (lf 1400875) (lf 53332555817045) (lf 3490145) (lf 1400875))) (node (node (lf 9887797121271134814221) (lf 11584834534455804051482) (lf 66528037642313) (lf 10201382936)) (node (lf 30238650327059) (lf 15638143177) (lf 14020102025498824900668) (lf 16912769148)) (node (lf 18144022421519) (lf 7852499029) (lf 3506479) (lf 14630666330)) (node (lf 8633913990596238000266) (lf 121510733455517) (lf 3408241) (lf 8633913990596238000266))) (node (node (lf 87420906365067) (lf 95509714816837451367415836) (lf 68727060930667) (lf 10469810204)) (node (lf 10268893333) (lf 6241787981) (lf 8658034801) (lf 548918)) (node (lf 53328528793625) (lf 1777753) (lf 3309885) (lf 16108003440)) (node (lf 1360121175480811534) (lf 9298167940976408625308) (lf 3473785) (lf 1360121175480811534))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e9e1988403063d 0x172a3d4c2db0569 0x185429c47ab8c2a 0x1eb62fe855a8a73) (w 0x1ebe3b484550ee1 0x11543d8c38b0cbd 0x1db41c586628f67 0x1ec43b447b58f3a)) (q (w 0x41c13547b18f1e 0x1ee62fe85fa8f6f 0x17862fd85fd0bc1 0x46c38e47bb8952) (w 0x1efe1cb82b48f7b 0x16f22abc6150aad 0x10742dec5fb0bfa 0x1f0622a84d08bf7))) (q (q (w 0x1f0e3ac811b0e45 0x1f1628f861309ed 0x16ea3e3c6150bed 0x185430947c98c2a) (w 0x1f3627b85bb0f97 0x18542b947cf883a 0x1f4e28c85ce8fa3 0x1f2c2fb47d588a6)) (q (w 0x159a3ebc4f70f97 0xc143d447c78f8e 0x1f6e30a85dc8fb3 0x13dc25487dd8c26) (w 0x150e28e85428fbf 0x12242c485f50bb1 0x170429244898542 0x75410445258bce)))) (q (q (q (w 0x1f860da81fc8bb3 0x1a1a2abc5570bb9 0x13da3f1c75d078a 0x150428d861d8c3a) (w 0x13dc28e861e8fcb 0x15742f2853e8fcf 0x1a4c0ea86968fd3 0xa6c14f84728fd7)) (q (w 0x1fbe08d81648fdb 0x158a3f8c1c703fd 0x1f6c2e545638c0a 0x135c2f084a48b97) (w 0x1fce27c847f08aa 0x59a3f4c7e902c9 0x1fd6145817f01b6 0x13a2117c23d045d))) (q (q (w 0x122c25747f783e2 0x109c1b287d88ff3 0x1fee1db83b5084a 0x6aa3fec48b08e5) (w 0xe6c21447ff849e 0x200e07581729003 0x1a4c402c0eb02dd 0xe540758104900f)) (q (w 0x1ad404280149013 0x1822405c6e10e02 0x17042df480d8a3e 0x20462f2859e901f) (w 0x1682409c33f0851 0x157e2af85a18b82 0x1a5a40ac5170ad5 0x18542d648178506))))) (q (q (q (q (w 0x15d240cc5bb0b5b 0x1b0400a481b8c1a 0x1d4400a46c18e5e 0x1ccc00a481d8dbe) (w 0x1ae400a481f8d8a 0x47c09088218e32 0xa84289858e9047 0x186427b48258a9e)) (q (w 0x1f9e3f385708c33 0x209e1f583e70569 0x1efa414c1f509d9 0x14642ae43918722) (w 0x3c009813c8f7f 0x1b263648014827b 0x4dc00a482b856a 0xa6c14e83b0905b))) (q (q (w 0x110c22284e6905f 0x14f640a853c9063 0x1ad638086b50029 0x13dc2ae85e50c35) (w 0x1582419c2010abb 0xf8415a45618a3a 0x20d6306860a87c3 0x6aa28dc51b0a81)) (q (w 0x82c37145418416 0x1c8437e87ff0512 0x161415048378d72 0x6640cd82689073) (w 0x110c22284e89077 0x1ffe41d87ff107b 0x1b7e3c386df0355 0x153a41dc24f0ffe)))) (q (q (q (w 0x5c2289c19f0a26 0x3940b7454f810a 0x207a420c131107f 0x1b02421c6eb03a6) (w 0x211609c81350262 0x5ba423c1d508f1 0x18542cc48498266 0x16ba426c5bb1097)) (q (w 0x13e4356484f8c1a 0x14fe408853e90a3 0x214e27e84f90ee1 0x215627f85030ee1) (w 0x215e38285010e25 0x1b143b385410dd5 0x1eb63d6856a8a83 0x115422848598402))) (q (q (w 0x216e20586aa88a3 0x522e5c5cb0951 0x34a42ec6b10dce 0x217e0578373029a) (w 0x1aa4430c42d0d49 0x1da4280878e90c7 0x1a8c086868290cb 0x1f940b348678e46)) (q (w 0x1db4280879c90d3 0x14642f1485590aa 0x1dcc1e387528bc7 0xc3424e486b8cfa) (w 0x90c128486d8886 0x21c630a85d290df 0x178426b48738bee 0x71c13048758946)))))) (q (q (q (q (q (w 0x694128487784f2 0xadc1a3837c90f3 0x21f6205869c90f7 0x1d4a43fc5fd0bdd) (w 0x220e09c8881880e 0x17aa2e9c7db0ba5 0xc1c17946158c2a 0x5c2442c3b50776)) (q (w 0xa741be488780a6 0x6d43ac48898532 0x18342b4488b8e06 0x20342f5488d8bda) (w 0x89413c84b509c2 0x16f420f45eb89e2 0xeec09283fe883f 0xa7415282a7105e))) (q (q (w 0x17dc26b480d8536 0x129c2e9846e911f 0x3c407780148ba7 0x224e221849a9123) (w 0x13c423f845510e9 0x2cc078882c90eb 0x9aa416c17302e2 0x20d42fc4895847a)) (q (w 0x226626984dd112f 0x5cc0b880f11089 0x80c3d682469137 0x1eb627a8225038e) (w 0x1412441c88304d5 0x42a3889d8c0a 0x220c43e489f833e 0x19c3b787ad0e3a)))) (q (q (q (w 0x12fc26a47ad8436 0x1eb620187ac897f 0x1eb4441c4030ed5 0x22861c584d48f5b) (w 0x1eb442cc859048d 0x1aaa3d6c4f500ce 0x18342f648a3897a 0x229e201887c914b)) (q (w 0x207c09983531109 0x101c04280870ea6 0x221620187330dd6 0x1eb63d688a9914e) (w 0x13d425a888d0491 0x1eb40da88a8911b 0x80a3d6c4030ed2 0x100c38248a9838e))) (q (q (w 0x1ab23d6c7ad1157 0x141400048a39146 0x4940b845058a0e 0x177e41a85de8a0f) (w 0x207a456c4bd096d 0x7bc0ef48af8266 0x22c6306855883bf 0x8220efc1df0411)) (q (w 0x77c459c1970332 0x1cac0e386f883bf 0x22de201876e916b 0x100c45cc6c51059) (w 0x22023d6c7ad101a 0x1eb63d6880d8806 0x21f2440c37f09a9 0xadc1be47ad8f5a))))) (q (q (q (q (w 0x1eb620187ac9177 0x22f627a822504c5 0x15e245fc1b50405 0x107c450451d8a3a) (w 0x6d4229441f8716 0x67421f84328af3 0x1f463e886089183 0x1c72461c3d109b9)) (q (w 0x231610d822504de 0x231e02b805908f5 0x22041be802b1059 0x17bc25b83470ee2) (w 0x15dc28f85170bee 0x13c4112825f0ae6 0x100c362873309ea 0x15ce201876f101a))) (q (q (w 0x4dc2bbc0f1103d 0x17be201880d0266 0x15cc3b884bd0edd 0x207c13c87050bde) (w 0x49409b871d0cfa 0x100c3b981390266 0x100c43e8107101a 0x1dbc46287048ae7)) (q (w 0x1b14448816e8bdf 0x15cc205869d10fb 0x11ea440c4030e66 0x2204462c05300aa) (w 0x100c39987ad1182 0x22041bd81749103 0x229c40685730776 0x232417788909193)))) (q (q (q (w 0x15cc44088a702ea 0x100c39986c5101a 0x122c23a45738f5a 0x1bac0da88588f5b) (w 0x1f6c2cc485989ea 0xbbc201887c8b33 0x21623edc80d0536 0x207c3b48067010e)) (q (w 0x1c7411280590266 0x1c1445387db0272 0x12ec27347db8ede 0x1b143ed882c90b3) (w 0x1c72362c8a70536 0x1b1440647db844a 0x21f625d84ea8d8b 0xddc01782e10079))) (q (q (w 0xb8619c84a8807b 0x521bbc4030d89 0x4e409981db010e 0x20b4029889102de) (w 0x11ec23981990922 0x15c44346c59182 0xf761ee83e09103 0x22fa1f0c4030e65)) (q (w 0xf84362488789ea 0x20341bb8573114e 0x2de05b816e86ef 0x1b160d284cd0fed) (w 0xdf2448c36d0999 0x22fe009839101ce 0x17b2464c23f09d5 0xef443e45ed9162))))))) (q (q (q (q (q (q (w 0x175e2f285d69197 0x2336104802d0371 0x233e0ef80570411 0xbd4183830909d9) (w 0x229a17ac3770ae6 0x89412f48b99172 0x234e0e3846e91a3 0x16417a84031171)) (q (w 0x22e6200870285eb 0x1754235847d09d1 0x22342b484bb0a2a 0x1dbc2f7842d0492) (w 0x16c201876b0ed2 0xddc2b984f5002a 0x3c407780d505c6 0xbd445588a702ea))) (q (q (w 0x223630685d48bdf 0x71c12584710ad2 0x10b442e86b9036a 0x1b3436c88b304de) (w 0x340cc819b0da2 0x3bc07888ab0bde 0xb8c17a817501aa 0xbd6453837709ea)) (q (w 0x15a60ba837b0775 0x20b22f7c403103d 0x4dc09985ef000e 0x229c17a880d0ad2) (w 0x12b424c42f587c2 0x15a623e84ec87c3 0x17522abc55703fd 0x100c3b446b99162)))) (q (q (q (w 0x22c6201871c905b 0x2034458813904d9 0x6fc0e388b1914e 0x1d62441c3771106) (w 0x1c1246ac7690802 0x3bc0b748b99172 0x1d7a46cc8a711af 0x15d445e876f0802)) (q (w 0x22e444385590a2a 0x2364083813311aa 0x220c17a8067114e 0xdc427648b99162) (w 0x1fdc0f886c511ab 0x4445c81dd034e 0x7e41bb85730016 0x9ac0d282328ae7))) (q (q (w 0x14c0f081dd0272 0xa741dd41e18332 0x221c41646c58536 0x22f42ba85150ab2) (w 0x41c0b747f7916e 0x19c2f780f10fee 0x20340f088b11156 0x7e41bb88a705ea)) (q (w 0xeec1bd816e83c3 0xbd4453805100aa 0x220c2b9880d03c2 0x15ce30285a483c3) (w 0x78444245a58b0a 0x78617a88a706ee 0x114a17ac47f09c5 0x17542e684710636))))) (q (q (q (q (w 0x15642ad85150a2e 0x13d421681c70406 0xdde23f84a68637 0xad228ac5fd0b99) (w 0xdac15a45cd87ae 0x113c23484a48bab 0x1194257446983fa 0x17f61b682b48bdf)) (q (w 0x1fde1c783930569 0xf542e6480d86fa 0x156c2e78468905b 0x147c28b85190bba) (w 0x92c2b3856b0ada 0x6d427a84f108aa 0x145e0eb820888d3 0x21b228cc5d708dd))) (q (q (w 0x193400a451f83ea 0x101c360455b8caa 0x15ae20387568acf 0x26a2b6c1a50431) (w 0x161201dc07f0076 0x16161508001113a 0x30c06080330062 0xce0c180fb01fa)) (q (w 0x30610e8223113d 0x11540da85cb089d 0x18603081528187 0x30a2e5c4070ec1) (w 0xcfc15a40c389e2 0x193603f81708b9f 0x1092436c4070e05 0x5ca441c4290616)))) (q (q (q (w 0x67a442c1710166 0xb6c2124825904a 0xdb42734887884e 0xfe415783fa89cf) (w 0xfee19c841c87f3 0x13aa44ec5c10bcd 0x1b431648a787b2 0xc1c1da48ab8dc2)) (q (w 0x183429d48b18776 0x22e619e8426916f 0x1f2e27b87cb09a9 0x1f3420c48d9897a) (w 0x2376427861691b7 0x161246fc4f70746 0xbca172c2e505d2 0x23861da83b100b2))) (q (q (w 0x238e124853d02cd 0x11aa24dc3110935 0xa1c0b148e588fe 0x22dc2d748e78236) (w 0x16be08d83a711ce 0xe6e1cd83990569 0xe9a2e7c33b0b9d 0x11da45bc2e7021e)) (q (w 0xb6c3ec82b5061a 0x23ae11f826891d3 0x23b6143810d02c5 0x11541c585fb09ad) (w 0x18840bc86468bf7 0xe9440c841891df 0x16fe44e85be91e3 0x115e22b83370945)))))) (q (q (q (q (q (w 0x106a44ec331094d 0x1f9c12448f38662 0x5b603f816c8fcf 0x179430dc61b09ed) (w 0x1f940b1459f8b3e 0x23d603788688bcb 0x107247bc3310945 0x185c27b48f9865e)) (q (w 0x23f61e888da91f7 0x13dc305860d0c2d 0xa8230bc4dd0c17 0x182426f458f8b1e) (w 0x240614586e091ff 0x184e30987c9082d 0x13dc131851d0c3d 0x1f042f084a28f93))) (q (q (w 0x178637886f508aa 0x97a2b8c5830ae1 0x1ac40d5490384f2 0x5ba482c6ef0d63) (w 0x15c4126490781aa 0x1f5e3eb87c09213 0x108a40cc8190835 0x13da485c311061a)) (q (w 0x16e42f947dd8fba 0x131e15084c70b1a 0x18aa2f9c4550899 0xb8c23d490d842e) (w 0x16262c482a0921f 0x244625185df09b9 0x15d62ba860d11f5 0xb8c23c460d84c2)))) (q (q (q (w 0x46c1314913837e 0xbb41eb83b0922b 0x246608d83a6922f 0x13da2c6c58d0541) (w 0x169415046138c26 0x16ce2e085b28b4b 0xbc248dc2830dc5 0x247623a847300b6)) (q (w 0x1a4a2bac57504bd 0x1f3420d49019202 0x13dc46e83a4923f 0x109c1b5842891bb) (w 0x5bc02881729243 0x249603781649247 0x1332460c29f1181 0x66c11944cd888a))) (q (q (w 0xd5614e83548467 0x7720edc19903b5 0xa6c17841dd8332 0x6e60cb81b885e3) (w 0x132a161c2990585 0x66c11844cb888a 0x126622184988463 0x1f62179c29b05e5)) (q (w 0x110c24e47d98536 0x11962208464893b 0x2242117c19b045d 0x6742194891888a) (w 0x7360c881cc8867 0x118a3e0c4ff0f81 0xa4415f44638872 0xbae14982ea857f))))) (q (q (q (q (w 0x8aa264c43d0991 0x64c114422b8326 0xd3614a834c8453 0x72a1a7c295069d) (w 0x65421841cb8322 0x10be0ca842e8863 0x2282202c4050fe9 0x110c1f047f58a02)) (q (w 0x228620488e687c3 0x233228bc0850a2d 0x140c1fd48b39166 0x107e280841e87f7) (w 0x238a01ec3790079 0xa4c17248cd8516 0x238e20088f085cb 0x22fdc5010bf5))) (q (q (w 0x1444000450f8a1e 0x142628480008a23 0x2285c50b0001 0x148402540018a1a) (w 0x14362a3819e8097 0x67a290c549033d 0x15340cf45478a96 0x6f62a881bc833f)) (q (w 0xa822a4c5870541 0x187c27b42a18b16 0x14c62e0853089ef 0x149a025c5c10095) (w 0x160c29945278b06 0x6f62c181bc8a67 0x14222a5c6050b89 0x181c29045098c0e)))) (q (q (q (w 0x152630385488a43 0x1622285c5f50a15 0x176c000454d8bea 0x151e2ed85468003) (w 0x16a2150c5db0541 0x16e428745518b72 0x160e2dc858c8a1f 0x1442291c5810a45)) (q (w 0x65c00a45118b02 0x68e0d18014832f 0x520cec19d0029 0x66400a418d831a) (w 0x66e0cd80148333 0x520d0c1a10029 0x1a4400a45818d8e 0x162636680148b0f))) (q (q (w 0x522c5c6d90029 0x19bc00a458d8daa 0x16e636d80148b53 0x522e0c6d10029) (w 0x1c0d540158c52 0x3600681aa800f 0x6aa008c0110355 0xa5c21841ab8d7a)) (q (w 0x10be14b842e8863 0x10ba218c4370861 0x1ce4364442f886e 0x10ce14f84328b8b) (w 0x6320cec29f0339 0x1cdc2c0418d8d76 0x6ae39c81aa8b03 0x161a1f0c30d07c1)))))))) (q (q (q (q (q (q (q (w 0x1cf42c445878d32 0x162e3a4858a8b13 0x16a22c6c7450b19 0x1d342dc45a98cf2) (w 0x17063a085c08b73 0x21da00ac6330029 0x10242d745db850a 0x166e427859a8b5f)) (q (w 0x17bc2fac1f51125 0x181e08889028c0b 0x187e00680070335 0x1ba2314c3bd084d) (w 0x213c47d466f880e 0x1af617388de8d23 0x116e22d845d1049 0x9aa363c05703b9))) (q (q (w 0x1f7425346c98176 0x1b4628785648d9b 0x59236ac05304d9 0x41c0b846d98a7e) (w 0x22dc1d380670d26 0x187440885b30646 0x12ba36dc2e70c36 0x1f7425148778bea)) (q (w 0x237e1e388b69127 0x183c19a85e3094d 0x167e2cf83228c1f 0x772473c3ed1171) (w 0x85435848f180a6 0xc8a358c6ef049e 0x140a046d98db2 0x249e03381729207)))) (q (q (q (w 0x1b6603783350db1 0x1b32348c691074d 0xd1c1da46cd88fe 0xec2495c1071253) (w 0x11f448e492d860a 0x1154488847f0de6 0x12f41ea83bd0dea 0xad41f386fb0dee)) (q (w 0x230437886e70dde 0x21fc2ce492f8652 0x24ce15e83249263 0xe9c49ac34b05c9) (w 0x247249bc407074a 0x24e646086e7095a 0x19c25a89310645 0x24c613581710436))) (q (q (w 0x204440682b7063d 0xe9c42e85b101e2 0x24c40838131026a 0xa2c14186930dc6) (w 0x10b436d82e70dc2 0xd9c1de89390de6 0x1bdc25e83e90ce2 0x1bc419483e70df6)) (q (w 0x1ba437c892f080e 0x1b9c37782b507aa 0x1bbc49082b4925f 0x179a497c92f0dce) (w 0x12c41d245e78b66 0x1382498c4e10c0e 0x11f448849398962 0x1bc44608455123a))))) (q (q (q (q (w 0x1bdc25e839f0dce 0x24f623e84a69277 0x109249fc1f10939 0x11f4251492f925e) (w 0x12f423f85e09283 0x1bbc1c782b48bc3 0x118a497c92f0dce 0x1bd2231c5210ba2)) (q (w 0xd1421145218bc2 0x178604081728ba3 0x10b43e0887311c9 0xe3c2124873897a) (w 0x251623986f29287 0x20924a3c7e51249 0x241a4a4c487090a 0x11fc2514907820e))) (q (q (w 0x253617183b09297 0x24c61e381111261 0x3424a7c883125d 0x25460ac8157015e) (w 0x1bd437982e710e5 0x10cc37885ef08e6 0x1bbc18883070616 0x254e37c892f0dee)) (q (w 0xcec21985211289 0x109c1948305061a 0x24bc37b86ef12a6 0x13b2290c37f0df2) (w 0xfac2138945861a 0x1ba449785210df6 0x236437b4521929e 0x12f41bf87ca929f)))) (q (q (q (w 0x2556183847292a7 0x13b21a7c5a5069d 0x8415f45a5877a 0xcc419187a712af) (w 0x1f142ee889c92b3 0x15a61de8569113b 0x11aa309c3310c25 0x122c37982e7085a)) (q (w 0x2576378895b88fa 0x22342b486f50b4a 0x24324afc6eb11f6 0x203c20b89618666) (w 0x184c37a89638c3a 0x1ba437586f712be 0x10b44ab495f8df6 0xb9c2358323063e))) (q (q (w 0x227437a848b0de6 0x22342d085a508fa 0x15242c888fb0c3a 0x1b9437683c1081e) (w 0x152637c8381070e 0x10401085110b25 0x1e9c19189590696 0xe8e19883a3074e)) (q (w 0x164e1f883f30569 0x1b9c0bd867109da 0x258420d45a58dde 0x255e22a84a8913b) (w 0x24cc49b49598662 0x201c401810700ce 0x22742d284150d26 0x1bc44ac86f512b6)))))) (q (q (q (q (q (w 0x22342d0880f0bba 0x23ec30e87c5109e 0xe041c386af0dda 0x1ba42a4838b0c9e) (w 0x257c37d86f70df2 0xdac27345498dd6 0x169623084a889cf 0x201e2698455085d)) (q (w 0x16940cf8237096a 0x121c24285830b8e 0xe1c1c084dd09c2 0x21fc3dc88350bc6) (w 0x186447d861b0c26 0x137244ec331097a 0x12f444e893388fe 0x227647d88350786))) (q (q (w 0x22741cf840d0a91 0x1bb437286af0df2 0x128c22a86f08a93 0x10cc48e49378662) (w 0xe7c37786e70de6 0xe8a4adc47d0552 0x16844ad82e712b2 0xb1437286af0b66)) (q (w 0x178c49b861d0a92 0x1bec2b486f90c36 0x1b9435786f9113a 0x1ac432743a38dda) (w 0x1bd437c85498716 0xe8c37a89630746 0x1ac64ae86fa8ad3 0x223435884ed0df5)))) (q (q (q (w 0x15a41e183bd11f6 0x1bc21d1c3a30dea 0xe8c37b456992b2 0xc5618a844c8747) (w 0xf4a358c1871219 0xd322dac54d0b6a 0x2ae25a84b30156 0x227624682ed08e5)) (q (w 0xc9418f804505d5 0x1bdc46c86f8921b 0xef443e87ca926f 0x24de49b86f90df6) (w 0x10b4486844709a5 0x15342ca840f0de2 0xe1c1c086e50dda 0x134a2cac4bd079a))) (q (q (w 0x1654055490d88aa 0x187443f87b90b42 0x12f441c85730c32 0xe1c37286ed079a) (w 0x122c27645958702 0x1be44ab86f512b3 0x2aa4adc6fb077a 0x1bb441c857310fa)) (q (w 0x11aa4aec42d0dca 0x25724afc30305f6 0x257c379861910fe 0x1bc44ad86f3085a) (w 0x23ec30d888d0bc6 0xe8c1de85950df6 0x24dc2078381070e 0x19c22cac6f70df2))))) (q (q (q (q (w 0x1be2358c3e50d62 0x125427449378f96 0x12ec35884ea92b7 0x236c4a786fb126e) (w 0x165437c86130dea 0x1be42a483a30dd2 0x178c2b486f88747 0xe8e1d186f50c36)) (q (w 0xeda2a4c4bd1265 0xb7c3fc456985de 0x4ac136459585b6 0xe6c21246b183b2) (w 0x24ce2e784268ff3 0x24de25782df0851 0x9b2364c0bd0d91 0x250c499494f83a2))) (q (q (w 0x25861c9881292bb 0x1bbc4ae49638a42 0x25961d186eb0dce 0x24bc4b283d712c5) (w 0x1bac4b083a30dd6 0x254c21249618746 0x259617183b692a7 0x1be41d189530dd5)) (q (w 0x14824a9c6fb0dee 0x1bac497895307ae 0x10bc25945218746 0x144c22a83590b92) (w 0x169425488d91292 0x21fc25e84290652 0x121c30d85e30c32 0x1bb41ed867104f6)))) (q (q (q (w 0xe4c16286af0dca 0x13741d186eb0a42 0x254c1de84e10a92 0x258437a88fb106a) (w 0x1bec37b86f9097a 0x10a4194893a84f7 0x1524379827b0dd2 0xaa41c98953077a)) (q (w 0x1bd447d88350a42 0x1bec37c86f712c2 0x24ba13dc3a30dd6 0x14864438427128a) (w 0x178c37989411239 0xca422a861b0db6 0x10a437a86f11182 0x19c4374839312c6))) (q (q (w 0x209c1f583ef07b2 0x1bbc3738521077a 0x1be41d186eb04f6 0xe8e24984ec84f7) (w 0x148624588c11239 0xf7e1f183df0569 0x11cc23d8311127d 0x1abe033817087c7)) (q (w 0x1b6e1b5830b0f51 0x13b2376c48d095d 0x2e411946f18922 0x12ca379c26904da) (w 0x24d23d4c61910fe 0x173c376491d8692 0x24d606d81628ddb 0x24ee18883090761))))))) (q (q (q (q (q (q (w 0x24c249fc3311295 0x7c40ed493184f2 0x252e2df84a69283 0x254e15a848f09d9) (w 0x10624b0c4bd09c1 0xaac1fb45bd8b7a 0x11740d8844e87ef 0x175618385d488bb)) (q (w 0x12ba4b1c2131075 0x139c15a49678612 0x5c2273c48b0b2a 0xc242fa405980b2) (w 0x17d64b388768b2b 0x11322cac5950bdd 0x17dc2684967859a 0x25a6157849889a3))) (q (q (w 0x1be24a9c82712a5 0x1be24b5c6eb0a02 0x25b637d827b09f2 0x23324b7c8270849) (w 0x13fc37c48cd81b6 0x109a37ac27b0dea 0x1bbc37382df104e 0x12bc24987f692e3)) (q (w 0x10a437786e712e2 0x1bd44b6827b12d6 0xdb61b684ea92e3 0x1bbc37385cf07ce) (w 0x25c42e783e7084a 0x1bbc373896d0dea 0x13a213dc27b12d6 0x90c27446e783ea)))) (q (q (q (w 0xce44a583fa8ddf 0x1314261894887f7 0x252e08883a48deb 0x138a4b5c11f0d69) (w 0xb9c1d3496d84f2 0x117c230894892e3 0x25ae090896a92e7 0x25d608981170a21)) (q (w 0x25de1f683e90569 0x1ad24bcc1390775 0x25ee3848011001a 0x18b24bec3e709d9) (w 0x4bc136497f8666 0x260e1e288e29303 0x17324bdc00712f5 0x48c0b845cd86d6))) (q (q (w 0x261e1738470930b 0x1ad24c4c13102dd 0xbc24c5c1350262 0x263623d84750612) (w 0x25ea4c7c37902e5 0xe2c389497b8e12 0x264e26784dc9323 0x265613680b904d1)) (q (w 0x25fe370808312fd 0x18b22edc1110bb5 0x25ea4cbc70f066a 0x10240b24999849e) (w 0xda4266499b821e 0x267e0d68208933b 0x12d24d0c1870cd5 0x8fc11949a3844a))))) (q (q (q (q (w 0x2d4014819a934b 0x26a62b081fe934f 0x155e1bb81c70aad 0x212245ec1bf1179) (w 0x74c136484981de 0x6640cb82089357 0x3c407786c0832f 0x26be0788172935b)) (q (w 0x11ca457c137115d 0x11ba4a0c47b1282 0x3bc2ad49b18d72 0x26d621684b29367) (w 0xb8c4dbc47d08f1 0x12de45284b69373 0x91a452c56103f9 0x10dc44f49bb844a))) (q (q (w 0x6d421749bd852e 0x27060388200937f 0x9724e1c1b50ed1 0x876141821d04e6) (w 0x1d8a4e2c49709d9 0x12d24e3c75f097a 0xc2423d49c9885a 0x1f431249cb88ea)) (q (w 0xcd425449cd80e2 0x27462ae8202939f 0x274e14682890d29 0x20ca4eac07d10d1) (w 0x270c3824833836a 0x275e19a86369387 0x1a1a4ecc12302dd 0x276e39386a7021a)))) (q (q (q (w 0xc8a4eec3d10831 0x140c47b49df8662 0xf1440c83a691ef 0x155240cc4f509e6) (w 0x162a4f0c1cb0a1e 0x278e3c1800d000e 0x20824f2c20b000d 0x279e390800d000e)) (q (w 0x5ca4f4c2831041 0x27b607489eb810e 0x1c0a4f4c9e90d69 0x1a524f7c71b0506) (w 0x4cc41f4817902e 0x246e144891a93e3 0x13d41d3859b0645 0xa2c14386fc93e7))) (q (q (w 0x27de00889e693eb 0xa144cc820b0dc1 0x66c13349f98506 0x27b40b88207010a) (w 0x9a24fdc8410356 0x4d40cc89fd8336 0x6ac42089fb13da 0x442c349fb8416)) (q (w 0x27ec35089e5001a 0x93c105897b0516 0x24024fdc9f9106e 0x8cc134490193a6) (w 0x240448281ef1082 0xf1c27687149083 0x11e43864905877a 0x1c44f982e305ce)))))) (q (q (q (q (q (w 0x19cc48283350512 0x41c09c81230e06 0x84c387862d04da 0x26640f781f5042a) (w 0x27ec48088410512 0x20de12789f9106e 0x205a420c13504d9 0xd9c1aa481793ea)) (q (w 0x342c349058756 0xc8a4e9c6a1000e 0x444e945998b32 0xdc426649d38d42) (w 0x27ce276837189d2 0xdf24fcc3350c49 0xccc40c49fb86a6 0x16f426a481985ce))) (q (q (w 0x12441b886f08b7b 0xeec45882f286e3 0x124646a84cc85e7 0x5d201bc0370209) (w 0x8f41344175810e 0x124624884ca9163 0x132e1e183c50d19 0x1c7409a8131103d)) (q (w 0x4c4390801091ab 0x19c40c2864e93ff 0x260e27989829403 0xe2c3234a038716) (w 0xe2c32b4a058d16 0x280c3274a078ec2 0x280e37c86e90ce2 0x27a2504c3350bf5)))) (q (q (q (w 0x25ea505c087010a 0x19d24f3c9e70506 0x1c82506c71d078a 0x283e008897b0506) (w 0x15c508c1b90411 0x5c407780f113d2 0xa1437089e982e6 0xb9c2cc4a138506)) (q (w 0x263422a870d0952 0x13d4279870b0866 0x1c3c19a80670e12 0x214389820f040e) (w 0x21c405884913de 0x1b8450980830c5a 0x2032141c283050a 0xb8c15b8473091e))) (q (q (w 0x10ce27a8323064a 0x107e25e8333083d 0x83c3938a090e45 0x1cac37e891b09ea) (w 0x123e41b82830ca6 0x11542ccc20f0e4d 0x13cc26b880d8e46 0xa0c37e891b0e56)) (q (w 0x284e22a87229413 0xc7a406c80d0e55 0x233c0b84a1585ce 0x28661738322942f) (w 0x6b450b8067066a 0x13d4392842d089e 0x10ca3d5c7ab1096 0x3bc19a816f0176))))) (q (q (q (q (w 0x1c8438c80671416 0x22ca219c6fd1236 0x1eac4f74a1780ae 0x27a450584331092) (w 0x1c9c39187291182 0x212c37e891b041e 0xa0c37e891b101a 0x13cc50984a88867)) (q (w 0xa0c39584290652 0x27a608f88d68f57 0x227a509c83704a1 0xba423084870062) (w 0x27bc25484a70126 0x27442483350646 0x13d427980671416 0x246c35b871f0e2e))) (q (q (w 0xcc33a4a1b8dfa 0x3c4410803f0242 0x5cc0b880d501de 0x1eac3fb82f71436) (w 0x1c7c39087170e32 0x1cac41b86530d6e 0x212c30185330a4e 0x8d439685ff0bc6)) (q (w 0x28242fb84331426 0x1664141848f0e3a 0xce14186fd1236 0x4841fe82ab0689) (w 0x3bc0788821026e 0x27ba2ccc17302e2 0x2124018832305ca 0x19c5058093013a)))) (q (q (q (w 0x1774293884b0b32 0x83c39387ab0bd2 0x246c35b871f09ea 0xe341c280910dfa) (w 0x109441b86530e56 0xdfc21483291106 0xa0c247871d0066 0x177425487268063)) (q (w 0xc44068433041e 0xcc1bf84290652 0x246c279848f0e3a 0x135a018c2830dfa) (w 0xfbc2fb842506fe 0x1cac279880d0866 0x60c33a86fd1236 0x194c01881890e3a))) (q (q (w 0x562019c283106e 0xb961f68427061e 0x282c032811f02a5 0x10942148599010a) (w 0x90410782e50fee 0x1c7433a80331426 0x21e401881890306 0x20dc32987210e32)) (q (w 0x24414186fd1236 0xce106862e8063 0xa0c37e891b0062 0x4d410680148063) (w 0x5cc0b880ef01e2 0x4c446b42838062 0x20c0428014870b 0xe141418433810e))))))))) (q (q (q (q (q (q (q (q (w 0x3c40ba42838062 0x6641a982f282eb 0x74c09c86c502ea 0xf4420f417583aa) (w 0x123e199841c883f 0xd1442183790851 0xa8c15281831032 0x6642e085a9041e)) (q (w 0x26cc4d681070246 0x81c0b9817101e2 0x74c0ea8175070a 0x2440fc8031106e) (w 0x22c412842838506 0xc441b82830a4f 0x2254119826e8507 0x2254119826a8b33))) (q (q (w 0x1ba414487028bd3 0x1ba602d81988bff 0x1eae42e82890d69 0x203637582890e09) (w 0x132c33d83d10ec5 0x191425e86409033 0x13d427985bc9087 0x1b540b845bd897a)) (q (w 0x90c248484b826a 0x864245885d89d2 0x20429381ef03ba 0x212c3d580f102e6) (w 0xc41c28283106e 0xc441b85269237 0x26b65008a028a4f 0x19cc4c881831305)))) (q (q (q (w 0x26b4144862d0ca2 0xdd44828425101a 0x17fe2ff8107068e 0x1c5438881830b79) (w 0x18b432886730e26 0x280420f45bd906e 0x19c437d86f90dee 0x16f4144864f0c56)) (q (w 0x1bb220fc8371032 0xe3c1c987f708ca 0xdf41bf841f101a 0x20dc12881a90bfe) (w 0x149c0f7821903ba 0xc48d83850506 0x5cc01580810012 0x3c40b781230272))) (q (q (w 0x220c1fe441f8062 0x14c2cc4465884a 0x107c3d5813502e2 0xa0e01883850506) (w 0x9aa20fc23d04cd 0x1c2a293c171134e 0xa0c4804599885a 0x17fe12188908b7b)) (q (w 0x198a293c84b0a4d 0x129a315c20f106e 0x11fc19a83a70bce 0x8240ea866105ce) (w 0xf1c106862b0c42 0x195c3238669005a 0x27b40b981070272 0x21c27a84f302e2))))) (q (q (q (q (w 0xc4424c45e78b7a 0x13ac27481d50c57 0x1eae12186719162 0x1974107820b13ca) (w 0x179e2de85e713da 0x1922480c8370ca1 0x2406480828b106e 0x4d40b845e78bce)) (q (w 0x4411682669237 0x4c44c1c2070416 0x16f4042855b0cba 0x269e2f38901106e) (w 0x156a4d6c13102e1 0x179c48088371236 0x24044d389ad134e 0x2144c1855a8bcf))) (q (q (w 0x19240918171010e 0x16f4328865d0516 0xa2c4bd45e78bce 0x20dc2f3490193a6) (w 0x55418980648bcf 0x7544c6491b82a6 0x269e04389ae9307 0x13cc17383350ba5)) (q (w 0x21be43784ea8ba7 0xbca2e9c47f0ba5 0xff205bc00b016e 0x211a4d6c2a90556) (w 0x206443549ef88fa 0x26b64d6888690d7 0x280e387828b0d4d 0x282600581271235)))) (q (q (q (w 0x137417189ef0d49 0x1a6c1e383a70a92 0x17dc2d681070276 0x16b644a85f9106a) (w 0x16b426984550d45 0x1aa44518a090cd6 0x82c10682410d56 0x280c27a84f30d5a)) (q (w 0x16f41058901041e 0x18ac27545ad8506 0x18ae12185f989d2 0x1c0a4f7c99503aa) (w 0x75409d870d0ba6 0x1c544ca826b037e 0x18b41168a030516 0x24044f785ad0516))) (q (q (w 0xa0c106820b041e 0xe2c1fd45ad8b7a 0x27be3f9870a8ba7 0x1c2c25e84551221) (w 0x10943888329077a 0x1c144f7837f0852 0x754386847f0ba6 0x179c27a84f31162)) (q (w 0x280c106862d0e26 0x174e14185bd041e 0x5f42e986710e29 0x16f4106820f0c5a) (w 0x90c0d2828b0bce 0x174c10589008ba7 0x1aa22e9c2830b7a 0x1a9427983bd0a92)))))) (q (q (q (q (q (w 0xe2c0c483fa8ce3 0x19c401e842487f7 0x1aac1fd869d01ea 0x81410384f50bce) (w 0x1a642d681990c1e 0x1eac356847f03a6 0x280c10589010d4a 0x16f41068625041e)) (q (w 0x9a427982830ba6 0x16f41058901047a 0x1fac134403d8506 0x7e4129823d007a) (w 0x16f410589010ba6 0xd0415a403d8506 0x11542524205867a 0x101c173859e867b))) (q (q (w 0x129643f84b887f7 0x25c22cfc48b09d1 0x1a6a2d6c8fb109e 0x4bc1da45e785ce) (w 0x13ec23f88928c1f 0x1fae0e3846c8ce3 0x1e92449c3c30d35 0x214e42987730a02)) (q (w 0x1f5621687d50c35 0xa1614281110d21 0x205a348c20708f5 0x1922018c2530062) (w 0xabc1a249018716 0xe6c40949118556 0x8544e949ef8552 0x24d60bb89349407)))) (q (q (q (w 0x25ea504c2d90071 0xcc43874a0b842a 0x286e08686729427 0x1fea50ec21312f5) (w 0x1fdc21447fb87b6 0x173c1028218943f 0x288e03e81669443 0x1ad2512c3930b99)) (q (w 0xf82513c0e501d2 0x174c4fa43e183ea 0x241605d89048ba7 0x175224dc4430935) (w 0x102448c45d58536 0xdde27d83769233 0x258230fc0110c3d 0x13ec17a496189f2))) (q (q (w 0x27d607485e085eb 0x22da4f3ca0f13cd 0x102c49248b7880e 0x237e20388de924b) (w 0x26f2204c4090fdd 0x140c47947ef832a 0xdc60d2837091e7 0xd3a4dec82f11c1)) (q (w 0x140c49f434f852a 0x27860c889e0927f 0x2da3d5c1a50f55 0x13fc3eb40b78266) (w 0xee001803a8faf 0x184a46cc4f911b1 0x102c36c46138a06 0x169627f85a48db3))))) (q (q (q (q (w 0x14824a4c43b1291 0x10e44b945218546 0x1bd621d86f492e7 0x223a22dc43908b5) (w 0xc0474a0f89fe 0x16c178408d811a 0x187a047c47308ea 0x140c22b461f8356)) (q (w 0xa1e143840888af 0x23ca204c40313bd 0x13fc2a448f38806 0x184e20186128a93) (w 0x148235ec4070d79 0x13ec2ab45218552 0x255e27f89568aaf 0x27da4efc1f10931))) (q (q (w 0x47c48d49f78e42 0x113a065c00b0196 0xc481491b885a 0x83410789969207) (w 0x28a61998644932f 0x1e92515c3330c45 0x5c2516c79108aa 0x28c60428a2f8242)) (q (w 0xaac15783670ba1 0x11cc02d81da8ba3 0x20c0b9405b88ea 0x28d613c89609467) (w 0x272e23a89cb0939 0x28de3c684550f41 0x1c00680110b71 0x23040474a398f0a)))) (q (q (q (w 0x1254248895a9477 0x28f61f687f692b7 0x1e143c184bd0f0d 0x207425e89e2947f) (w 0x1c00680110b72 0x14940494a3f947e 0x75423a4093939e 0x34008819c8a4b)) (q (w 0x1902520c43f000e 0x12f43cd4a43866a 0x151c2be4a458f3e 0x15f625e87128a8f) (w 0x1442523c03d102d 0xeda084c10b0212 0x177c1bb410b825e 0x18ae0d2862a8bbf))) (q (q (w 0x2926018803d0d2d 0x1332525c4c51049 0x25a62fc89f312d2 0x29364b481f513e5) (w 0x293e4e581f508e9 0xeea4fcc9f90951 0x182c4b04a5185c6 0x894124460b89f2)) (q (w 0xc401e865294a7 0x295e21481e094ab 0x156a4d9c0f11365 0x1c32e800d0022) (w 0x1c2e04a598cba 0x296e3bd8011001a 0x297600880070331 0x1b8e13d80310dc5))))))) (q (q (q (q (q (q (w 0xa1c52fc10d0cf5 0x26c43f84a6182ca 0x7f24d8c031038e 0x1d620fec4b50bda) (w 0xb9c3a945ed885a 0x297e08d8a5e94c7 0x299637e81c70e19 0x1b02533c501123d)) (q (w 0x29a62d4881f078a 0x340088007103d 0x16a40c3801494d7 0x61c0c2862094db) (w 0x554027806494df 0xc44dd4a7182b2 0x44408d866a9377 0x28562038a1494e7))) (q (q (w 0x18da50cca190e19 0x5253ac17d02fe 0x1d9c5354a77801a 0x44003858894d7) (w 0x278a53cc777001a 0x157c19149e38022 0xb8c237455f83fe 0x229427b4a7b88fa)) (q (w 0x1c4c0da878e914b 0xc427d861a94fb 0x15d6018857494ff 0x5ba540c07d0d39) (w 0x25c01c4a838052 0x6d43c4409785ba 0x8043f8870d150b 0x13ec19a86cc950f)))) (q (q (q (w 0x2a2e1e485829513 0x163a293c52702dd 0x11ea546c3cd0792 0xe1c47c42ef85de) (w 0x2a2e1e68a8a91f3 0x5c24c9c993082d 0xc0c2444a8f8106 0x2a462eb846c8913)) (q (w 0x1932549c3c30835 0x15cc0554a958242 0x2a6608b8504952f 0x1f3a54dc0310f89) (w 0x2a4453f4a9d8662 0xbb423c4a9f88fe 0xfa410242ed891a 0xe6c246c429084a))) (q (q (w 0xce45494aa191ce 0x3842824a9389f6 0x2a9605c816e9547 0xe6a553c1f302a5) (w 0xf144a54aa9861a 0x13261ad84c89557 0x782062c3610189 0xc44684aad884e)) (q (w 0x109c1cc820491a3 0x8942ba4aaf884a 0x2ace12184ea9563 0x247a55ac4ff1219) (w 0x1faa55bc031078a 0x58412644318862 0x44c54c4ab98406 0x6cc0d7850d1533))))) (q (q (q (q (w 0x97410e8ab904ee 0x14742b885610f92 0x2a8a10ec03109ee 0x6bc060427781be) (w 0x2a8e0e081c50366 0x12e255dc387082d 0x12d2264c4b50992 0x171c0cf842f0982)) (q (w 0x1e4039850e957b 0x2b061a18426957f 0x2b0e194837f0851 0x109c2128aa909d9) (w 0xcbc18f4aa987b2 0x165c2c782eb0572 0xbae03883228573 0x1f7a2cbc3bd11e5))) (q (q (w 0x1f414347df88aa 0x234e17388d2958b 0x5ba563c3411001 0x1c40ff4ac9824a) (w 0x1b46368822a9597 0x2b363d283c30ec1 0x47628585350239 0x142e0c980a70da1)) (q (w 0x18fa13fc54704fd 0x1a5229ac3330662 0x3452e454780fa 0x3409f46d18356) (w 0x122c31e4a5d8022 0x1e0c4f14acf8c7e 0x2b46038864093c7 0x2b4e32283c30c69)))) (q (q (q (w 0x1d72449c8930d59 0x9ba56ac687021e 0x163a56bc61f0da2 0x179256cc3cf0796) (w 0x146c4cd4adb8236 0x7460e886f29337 0x247c42782f9074d 0x26a56ec3c111f6)) (q (w 0x1409f409b8652 0x4453b413f8006 0x8fc30f4a77800e 0xc002814295bf) (w 0x2b8608d86fc8287 0x38a45ac8b50f2d 0x49c40f40e38a5a 0x25cc254452d8256))) (q (q (w 0x2aee1978aba95c7 0xe961d3891d0749 0x24761b583730209 0x2b9600780130b11) (w 0x3400380110b51 0x5b6090816c95cf 0x3400380110b19 0x1df43a1882495d3)) (q (w 0x6bc23148258da6 0xee61de83b888c7 0x1b4248ac1c71229 0x6d448d4aeb83de) (w 0x2bbe41e861e95db 0x1b66173810f0db1 0x1e243c9890d0f2d 0x1c9c486872a95e3)))))) (q (q (q (q (q (w 0x6043114af38e46 0x6942fc4af582f6 0x1a2c2ed876095ef 0x176e39587970f4a) (w 0x268657a89a10c49 0x298257ac07d0d2d 0x286c37e47e58fca 0x29860bc867c9437)) (q (w 0x4400680070d81 0x18841098a5895f3 0x191a57dc18102fe 0x19aa57ec17f02f6) (w 0x2bfe57e8649030a 0x2be2574c77f15d1 0xe2c3954af98eae 0x190c1c586209603))) (q (q (w 0x2c0e20c841b0666 0x29da582c6d104d1 0x6243114b078c72 0x1e92537ca6f0c8e) (w 0x194a584c6690716 0xf443454b019602 0x10641e18a289617 0xcc43bf4b0d883a)) (q (w 0x2c0c1e18b08961f 0x84c10b8ae89623 0x2c2e58587a49627 0x1ed2586cb111619) (w 0x103420c841b0662 0x6040c486488f6b 0x18940bf86209623 0xf0c3344b119622)))) (q (q (q (w 0x2c5656981890cae 0x184c33181850d0d 0x55c1b980d0962f 0x6944ad40d182a6) (w 0x2c66245805a92b7 0x2c345698a07091d 0x46c3b1448f9606 0xabc1ce4a078e5a)) (q (w 0x2c361998640873b 0x1e743cf88d90f35 0x223e3e2888e9637 0x223a58ec6e70bf1) (w 0xda44de4b1f88aa 0x13ac27684cd092e 0x2836506871a86d3 0x29da590c3310d4d))) (q (q (w 0x29de0c08639049e 0x129a591c1f50431 0x1f744e74ae395c6 0x18fc23f833c8fbb) (w 0x2722592c6450c7a 0x27263cd8793148a 0x23ca593c47f0c2d 0x1fa40ff4b0b9616)) (q (w 0x2b9e3408ae68fd3 0x28ae51483d11455 0x5c20edc88103b5 0x162440c07f026e) (w 0x2c5c46d405980fe 0x2ca6028808a962f 0x342595c0510281 0x25a596c171009a))))) (q (q (q (q (w 0x3ac4d94025804a 0x97e018825e812f 0x98a130c03104c1 0xc412e42638062) (w 0x181e018860684bb 0x2aaa3f8c0310fe1 0xac437649b38802 0x24d614589348ddb)) (q (w 0x27ba065c1a50195 0x100c47c49ef8546 0x230e27e88c291f3 0x2a4a19ec4ff0679) (w 0x140455d44018802 0xd961b285d09527 0x12222abc0310aad 0x64c55144898876))) (q (q (w 0x20ce14488328ba3 0x1f2236cc1790db1 0xc454347c98062 0x3060c980c0950f) (w 0x18320c9c40b13a9 0xc4498460d8062 0x251e20589469263 0x264a4eac28d1571)) (q (w 0x13e457149938a02 0x1bb615286ec9547 0x294a4f7c2ad13dd 0x140447c4a538062) (w 0x2a4e2018a9291f3 0x24524b8c40712e1 0x13ec36649158062 0x64e14681928d9b)))) (q (q (q (w 0xae21d2c4070749 0xccc19142b98806 0x1e744e4878a8807 0x34604a80d09393) (w 0x2c12555c1f10da1 0x10b42c44ab98c3e 0x18bc0c486529577 0x2c160f781dc95c7)) (q (w 0x9aa597c47f0ed5 0x2a5440f4b31825e 0x2cd610d82669667 0x28b22efc5df0a91) (w 0x188a516c88f11b2 0x23bc324462382fa 0x1ab40bb868c91df 0x1a9c0bb8686966f))) (q (q (w 0x23b60bb88ec9673 0x81459dc39b0851 0x2cf655783d507ae 0x188e47781770c45) (w 0x109459fc3991265 0x5cc594816e9683 0x109444884ea9653 0xf9c2668b1c9687)) (q (w 0x155e19a8556968b 0x2d1e34181110eb1 0x28b64478a2d146d 0x1a72585cb0b0f39) (w 0x29864d0863714c2 0x198a516ca2d1635 0x5dc33e4b1b9672 0x2d260be86429673)))))))) (q (q (q (q (q (q (q (w 0x28fc269845514f1 0x1bc3224b4b95d2 0x4444b84b4d8d5a 0x2d461a28428969f) (w 0x25c251ac3c71469 0x60c3124b538b66 0x188e31188ef0cd6 0x2c92335c3ef1685)) (q (w 0x272a170c45505c2 0x48c2d448ef8332 0x75c1774b258262 0x2d561f283b485df) (w 0x2c625abca950b71 0xc1c1784b5992b6 0x2d6e4b886a4860f 0x1a6a5aec42d130d))) (q (q (w 0x1a825afc4070816 0x102c3514b618816 0x2d9620586a696c7 0x1d725b3c4070eb1) (w 0x101c4e34b69880e 0x2dae2058586938f 0xda25b6c40b0d59 0xf642768499034a)) (q (w 0x102c431436983c2 0x128c2ee887111ca 0x1a92431c4f108fe 0x102c35448718816) (w 0x18541a389b48817 0x128c17185dd0762 0x13c422a84bd10c6 0x218e205887108fe)))) (q (q (q (w 0x2dbe00780130b19 0x16562ca84410be9 0x17d643b84410c09 0x11062208443095d) (w 0x1d8a302c4070e35 0x4c5b54877880e 0x101c33d4b6b801e 0x25164a287f696e3)) (q (w 0x245b54b73884a 0xd1c2ca83b096d7 0x13542fb8615136a 0x13c41d18b6d097a) (w 0x2dac3fb839306fe 0x78442d842316c2 0x16565b1840b10e2 0xda2470c92d11c1))) (q (q (w 0xda60f084ed1216 0x21ca496c0d514a5 0xdfc1ba8b65129a 0x102c0f084230b2a) (w 0x16564388b6310b6 0x218c1a885cf16c9 0x7842ca832911c2 0x2d8c42d8b6b16c2)) (q (w 0x13b41ba893a8b2b 0x21c60f088638fee 0xd441b4c5cf06d1 0x2db4438842311c2) (w 0x2dac5b081e10b2a 0x1fdc1ba89168b2b 0x2dac2ca842510e3 0x16565af81e116c2))))) (q (q (q (q (w 0xf5c5b58b61143d 0xad2439c1e10b2a 0x25361c987850e9a 0x1dec5a588970a91) (w 0x1dfc3c387830f0a 0x134a3c3c1a9034e 0x2d8c25e84550f76 0x2db42e78b6510b6)) (q (w 0x13c45b0840b16d6 0x21cc19483d507b2 0x294a205c59503c2 0x13c444c45958f8e) (w 0x102e2058b5e8f77 0x1e742abc0710aad 0x1e5c32186f90e56 0x4c2b346f98f4a))) (q (q (w 0x149a3e3c009001e 0x3c42f0485b8272 0x55a439c40b0bc3 0x20c44a94897823e) (w 0x1fcc5724899871e 0x245b787410ea2 0x13c42fa87870b9a 0xf5c1ec83bd06fe)) (q (w 0x1a444a045cd83c2 0x4e409b83ad0b9a 0x23041bc817302de 0xe3c20583d7129a) (w 0x101c3ad437983c2 0x17d6078816e8b9b 0x2d9c5b487f30b99 0xc4446085ef08e6)))) (q (q (q (w 0x175441387f710ee 0xde42b585cb0f8e 0xde60f0837f155a 0x17120bac17504dd) (w 0xde452b45d59092 0x1a460758a3286f3 0xdf23c3c90502dd 0x68447747f381e2)) (q (w 0x159c16087f28343 0xe4c155840b06aa 0x101c3af42c183c2 0x1fce1c98428880f) (w 0x15a20d0c19d0341 0x1fcc0f04569826e 0x216c205437986f2 0x216e2a7840a8fe7))) (q (q (w 0x102c40180251011 0xdf2477c37903c2 0x295e0b989b58056 0x159a556c40b01e2) (w 0x18141c28aad1096 0x271c5b883670bd6 0x209c4bb82b510ee 0x21b43e3856b0816)) (q (w 0xc2c0f08421077a 0x101c21685cb06f2 0xdf2425cb670b9a 0x784210840b0f0e) (w 0x285c42d478786f2 0x19ba5a5c40b010a 0x3bc1608b4b08d2 0xb5c5b4878701aa)))))) (q (q (q (q (q (w 0x172c5b3884b067e 0x78443685cd0816 0xe5421242c186f2 0x2da41bf88749097) (w 0xca40f0895d084a 0x172c3e3856b06f2 0x212c0f0487590ee 0x3bc078856696bf)) (q (w 0x2dcc43a4b618816 0x17341bc81e116ce 0xb0616087c70ad6 0x16322e6c42503c1) (w 0x30a43ac131026a 0x2572061c3790652 0xde40f0833f105a 0x1c642f585a896c7))) (q (q (w 0x49425e83bd085a 0x20bc57286b50272 0x1d343a086c50e92 0xb042058009001e) (w 0xdd61ba88e095cb 0x1a1c2f587f30e4d 0x10b438783bd07b6 0x2d8c3c9879b0f16)) (q (w 0x17322f5c2c103c2 0x29142f5837586ea 0xde45728b630f3a 0x17ae160840b1092) (w 0x17ac3a88b630f3d 0x23c413745eb8582 0xc6c39081391136 0x24bc0388777036a)))) (q (q (q (w 0x8cc1a1820f0c72 0x1c243bd877f0f06 0x6a415681a70562 0x78427888490bd6) (w 0xb041cf83790816 0x4dc42d86f684df 0x1e543c6858b08d2 0x102c42487110f42)) (q (w 0x1654578431b8582 0x13c42ef870d0e4a 0x12f424f83790652 0xeec02a82f288d3) (w 0xe7c20581391136 0xef423445df8582 0x1be45a585b888d3 0xdec18d85df08d2))) (q (q (w 0xb5c3c380d501e2 0xde41ea882d040a 0x2124572826f093e 0xdd4160840b03c2) (w 0xde4205884915ca 0x2d2c40e431b8582 0x1e1c06180f10df6 0xde40f0882d05ae)) (q (w 0x21243c887150ea2 0x1e4421683750816 0x1d443d287990f46 0x9bc16083790636) (w 0x220443985d48187 0xab415883450816 0xde4137849f0186 0x25141b440c38582))))) (q (q (q (q (w 0x20bc41888e106a2 0xde40f080c307b2 0x241c46840c38582 0x18442b8851d14a6) (w 0x2dc413c840712c2 0x21b443b83bd0816 0xcfc28f8a3a84df 0x172c302826f12ee)) (q (w 0x784061856b0f8e 0x1ba2137c3790616 0x1e1c23a83e301e2 0x30c20588491182) (w 0x20b42e782d70a3e 0xb060f083d506f2 0xf8a18dc1a904a1 0x3c14d8941041e))) (q (q (w 0x9bc460831b0582 0x41c45e426f8186 0x354215816f11d2 0x147430a8a53096a) (w 0x135430185f70ae2 0x8942e6837f071e 0x13c42e58407138e 0x30c1bc840b03c2)) (q (w 0x21b43e3856b04de 0xc6c43842c18c0a 0x30c41781e10b9a 0x22b2137c26f0582) (w 0x1b143f942c19252 0x5c218dc40b0272 0xda64638351918a 0x173c1b38aad0ace)))) (q (q (q (w 0x11f43dd845516d2 0xe144608b67011e 0x7841de84210616 0x15ac061840b06f2) (w 0x2d8449343758f8e 0x6fc0ec856103fe 0x211c23c86030cde 0x1fdc3ec84d5061a)) (q (w 0x13d4278837f071e 0x30c205837903c2 0x17344e387c70ad6 0x21dc2e589c706ea) (w 0x9be137831b04de 0x173c4ae837311dd 0xf8a18dc1e106f2 0x23045af888305e2))) (q (q (w 0x30c0b9816f00a2 0x102c07581e1072a 0x9bc2b587c70636 0xdce5af826e8637) (w 0xdf442f802b0345 0x5bc02883ab11de 0x3ac44489f102e6 0xdcc0f083950816)) (q (w 0x904069426f84de 0x9bc18d4373820a 0xc6e245808e84df 0x9bc0f08b7306f1) (w 0x1e1c1b48b6086eb 0xdd441388c105ae 0x9bc1bc840b03c2 0x30e3e3856b0186))))))) (q (q (q (q (q (q (w 0xf64418882f06e9 0x30e06181e104de 0x13e43cf41e18f8a 0x13ec3ce426f89fe) (w 0x1bc31a437589f2 0xde60618adb10d2 0x2c4432c8a750d39 0xeae409897686f7)) (q (w 0xf5615482ab07e9 0x30c51482eb0c89 0x30c0da89d085d7 0x101e2d6876a87eb) (w 0x101a205c2170c59 0xc442f744078186 0xd0421444698616 0x13d60d8824a89e3))) (q (q (w 0x2a6a2b3c0b5045d 0x9bc3d2456b8186 0x172e061891e8b5b 0x522e6cb2f0ed9) (w 0xcc43ae45d580e2 0x32407381048bbf 0xfde15483f68bd7 0x180e3cb84ff0f25)) (q (w 0x18163b084ff0eb9 0x184635584ff0d4d 0x1daa30ac1790029 0x1b8c0e388b50a02) (w 0x1d4a337c0c304a6 0xdea374c7610a02 0xe4c41346f9841a 0xdd61ba85ac8df7)))) (q (q (q (w 0x1a343cc88b70d59 0x18ec0da862c8b5b 0x1576061855c8eef 0x1e4a3c3c1231009) (w 0xc9c19282e70662 0x17343b947bb8186 0x74e0e981988b9b 0x1f163c581b50e1d)) (q (w 0x1ed230cc0c30c31 0x9423e3c0c30f9a 0x30c46e47cd8ada 0x179e2f386a48fe7) (w 0x181e51a87d10c0d 0x59a0b1c0c302c5 0x30c20e41678186 0x10660618418883b))) (q (q (w 0x5a20b2c0c302c9 0x30c1d341698186 0x106e061841a874f 0xea220bc0c3082d) (w 0x30c19143a98186 0xc9606183248647 0xc7a190c0c30641 0x30c193431f8186)) (q (w 0x1f460618868864f 0x2362423c0c311b5 0x30c2fd485b8186 0x1f9e06187e68bf7) (w 0x13da3e5c0c30f95 0x30c47d44f78186 0x1876061861c90d3 0x1f2230dc0c30c35))))) (q (q (q (q (w 0x30c2f247c98186 0x21b606189308bcb 0x1f3a13dc0c304f5 0x30c14247cf8186) (w 0x21c6061894a850b 0x1f52338c0c30ce1 0x30c3d447d58186 0x1f5e06187d68f53)) (q (w 0x2862439c0c31269 0x30c2af48778186 0x185e06186168abf 0x182a371c0c30dc5) (w 0x30c2ba460b8186 0x226e0618a888aeb 0x29fa45ec0c314cd 0x30c54f48c58186))) (q (q (w 0x1b3606186cc91a3 0x264a10ec0c30439 0x30c55b48d98186 0x229606188a491b7) (w 0x2b72419c0c31065 0x30c30648dd8186 0x238606188f48c1b 0x1ed2474c0c31605)) (q (w 0x30c46647b58186 0x23be0618ab0919b 0x1fa247ac0c3163d 0x30c51647e98186) (w 0x241e0618b2691f7 0x1f923eec0c30fb9 0x30c20147e58186 0x23b606188ec8807)))) (q (q (q (w 0x123a48fc0c313b9 0x30c447448f8186 0x23f606188fc911f 0x2a72493c0c3162d) (w 0x30c3ef49298186 0x24c60618ada8fbf 0x1872061c0c31445 0x83c13d49359336)) (q (w 0x1a0c13c87229297 0x264e52e8ad692c3 0x163a4cdc06f02cd 0xc921c1c3830712) (w 0x3bc2c542b7856e 0xe26517817301e2 0x157e17381c70abd 0xc924e3c07d0d51))) (q (q (w 0xf0420d49d180fa 0x4340b249dd8656 0x35e06b85109433 0x27e1b0809f0b09) (w 0x162a1b0c84d0835 0x5b44fa816f023e 0x20403f858a82db 0x62407586648103)) (q (w 0x162a426ca950c82 0xe22511c0e901ca 0x19940c486410102 0x54a514c84d1446) (w 0x2b40598171012a 0x19940c486411452 0x278a04ac84d1446 0x2ce10980ad849e)))))) (q (q (q (q (q (w 0x28a6332884d8c82 0x2543448185030e 0x5fc0c08a28812b 0x213204ac0950d52) (w 0x5bc3548a298302 0x26dc3ca4a2d812a 0x1fc425382e3037e 0x15842ee840303fe)) (q (w 0x187427b81e10b42 0x1e8410a85010f36 0xc437b8b0d015a 0x162c3948641010e) (w 0x19c08f812302da 0x21320b6c17300a2 0x1aa40b68689030e 0x5b604a8a2d1452))) (q (q (w 0x5bc08f808102e5 0x1aa432086890103 0x19940bf8189030a 0x55204ac09502da) (w 0x85c3cd416d86de 0x239c3fb848c86df 0x1d2404a876f091b 0x150c27b484d8f06)) (q (w 0x109a0b4c16911cf 0x1dbc3a48783147a 0x225c2c549b7812a 0x1fdc0428087061e) (w 0x1aa404a876f0712 0x1994426864102fa 0x1e0c3a489b70db6 0x1c44419878c912f)))) (q (q (q (w 0xe2403387a109fe 0x1bdc332817d0d52 0xe264268641112e 0x257244bc4790f29) (w 0xe243cd87490f06 0x118a4dbc0950ede 0x7fc10084e303ca 0x78444785610c12)) (q (w 0x1e04568883309ee 0x11f414484f90dae 0x8d410786f7095e 0xb1416f871113c6) (w 0x10841f789770f46 0x8543d089b7077a 0x1e0c1bf83890f36 0x213404a876f0e92))) (q (q (w 0xc8c48981fe85bf 0x28dc4e7438995a2 0x17741f787a309f6 0x1e8c27d864103c2) (w 0x12be04a876f07de 0x26de018803d0e51 0x10941d5879b095e 0x1d243c1884d05be)) (q (w 0x1bd216fc0950ede 0x128c07b838d09ea 0x1e3451b88fb09a6 0x136424f86d70e8e) (w 0x177427b85710f42 0x1c444db81e10bee 0x129a1c6c6650652 0x9f40cf8583065a))))) (q (q (q (q (w 0x1314261894909c6 0x1774304846108be 0x26dc0f0888f0f96 0x1b5c3a387810f42) (w 0x10a4213837f077a 0x1a2404a876f071a 0x1bec213427d85be 0x1dbc3a487830852)) (q (w 0xf9c4a1432d812a 0x1d243c1832d040a 0x60c32080950ede 0x1e8c33282df0d12) (w 0x13fc3d0427d84fa 0x19041b7827d065b 0x199416f86890306 0xb7e10a80ac84fb))) (q (q (w 0x217c082438d84fa 0x1b3444b44af884a 0x1f645a1879b0f46 0x9425783990db6) (w 0x6943a487830652 0x7bc0fa816f106e 0x2543b7817304fa 0x117c5254399871a)) (q (w 0x223c3e5835b08c2 0xbdc3af87f30f46 0xe6c41683bd104e 0x10a4400842706fe) (w 0x1e0c0b781070732 0x1b5c3a387810e92 0x20dc0f180950ede 0x1e6c13e87a109fe)))) (q (q (q (w 0xdc452642f7871a 0x4d44a74399834a 0x6cc0d780c10e52 0xddc3ca85170dee) (w 0x92c0d683990f46 0x13dc0f085710bba 0xfc21483290fce 0xbdc06a8a230202)) (q (w 0x20dc38887a109fe 0x2543b787470f02 0x78c1c6879b04fa 0x1a2201fc27d015a) (w 0x84c172864102f2 0x1d243c1839b015a 0x9f408180950ede 0xe22080c03f0d52))) (q (q (w 0x13dc3ca85a10ac2 0x19ac3d186cd0c3a 0x1bdc32081790d12 0xca40fa820b0426) (w 0x1e8427f81010852 0x1dbc41b824f015a 0xe343cd827d012a 0x1f2201fc03f0d52)) (q (w 0xadc1be4095838e 0x78e161837c8203 0xc8a13ec5010f41 0x10b43cb42b78b36) (w 0x168c2a1816485ef 0xe3645886f28713 0x7f21ccc20904f5 0x7f627981b5044a)))))))))) (q (q (q (q (q (w 0x138e0f681e904c1 0x109a1d1c3eb0745 0xfbc21244f5840a 0x166e278896e8a2f) (w 0x25ba069c0d30209 0x1fb43a045a39026 0xc8c29f89248fdb 0xe261c483228a7f)) (q (w 0x200600780130029 0x1bf241bc06d02c9 0x213654387231066 0xc162398305011d) (w 0x186a42fc3bd0835 0x22dc2d445e38bc6 0x225e004800f0e82 0x251a25bc4b710d1))) (q (q (w 0x204430d48b782f2 0x146628c861a9287 0x25260918a831309 0x25be4f789771681) (w 0x26a4e7c3c30831 0xb6c069409b80ce 0x1f40b240d38556 0x28a62eb861a85b7)) (q (w 0x11fc27d81e111fd 0x28b619886cc91ff 0x209a525c3390835 0xe3252ecaaf158e) (w 0x7c44f94a67837e 0xf141d341f1871a 0x29d608383a693e7 0x22c444a848b0d8d)))) (q (q (q (w 0xb9c28c4a7f8dde 0x34e16e80d28a33 0x5940b380e10211 0x9ac36382688213) (w 0x1b1e1e185ca82cf 0x1482428c8510d55 0x1fb4276882707b2 0x1c24290c4670916)) (q (w 0x282a543c7150e1e 0x1c3c27c87150dde 0x1bf2544c71309fe 0x18b403889b114fe) (w 0x282c10782170dc2 0x1c0c173849508fa 0x1c54386885707b2 0x1c4c27f870f09f2))) (q (q (w 0x26c425684269363 0x215c38984ff0e1e 0x13fc27c8a871512 0x1bf24d8c8570e26) (w 0x161253fc031007a 0x24640528359008a 0x742d988dd10e2 0x179430e851b02ca)) (q (w 0x172c42382cb021a 0x740e1889e8597 0x17940b282610086 0x21a440d861d0a36) (w 0x1bc29f42618062 0x21c608883a68a7f 0x237601889b1108d 0x2a1e27e83d10b95))))) (q (q (q (q (w 0x5ca4f9c11113e5 0x221435a8171142e 0x1c343668714942f 0x1c3c53f85d90f56) (w 0x9e427d860c9513 0xf644374a9b820e 0x1bf40a08a9b0e2a 0x83c4cb870f1512)) (q (w 0xb410481bf13ca 0x14001870901d2 0x5cc3398171142e 0xc8c4dc84a6805b) (w 0x7842d085dd10ee 0x265c38789b10c3a 0x1c0c0338207041e 0x21c04286b50266))) (q (q (w 0x1ad2074c02d14fe 0xb4043808511ae 0x261c381402d81d2 0x82c065897a81d3) (w 0x21c2a786b5151e 0x25aa065c02d02e2 0xb601680cb134e 0x264410889290e1d)) (q (w 0x289c3398651030a 0x20c44081730a0e 0x29fc01687051362 0x4cc46d87028197) (w 0x202c31686fd030e 0x28cc4c5867312fe 0x3ac4f6896b02e6 0x1c144d881f9100a)))) (q (q (q (w 0x32c3164877805a 0x10741e283330e06 0x26444d8818511ba 0xb438288770ca2) (w 0x5bc077880a805b 0x16ec01640cb82e2 0x262c33986fd0ad6 0x26c40fc80cb12d6)) (q (w 0x12f430b402d934e 0xcfe19f882c8197 0x14fa405c3931131 0x18fc3c9853505ce) (w 0x21de31589688a7f 0x80244cca2908e1 0x93c4c9455d8aba 0x1d7408d872691af))) (q (q (w 0x242648484f691bb 0x25fe429895b10a9 0x17324c5c1a50de5 0x13a444687eb042a) (w 0x6944bf849110d2 0x7d40f7898b0e3a 0x10b43b441ef8ed6 0x1bac40681ef0ede)) (w 0xf7c20b0ed6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,125356406571143),(6,125356406571147),(8,125356406571155),(10,657604719695413264),(18,14026924169),(22,11745353782),(24,516155),(25,102266325909520),(27,7969898747490334834823),(29,62871522033746114272919691),(30,1531967),(31,933921),(37,129660024460957366941220875),(44,111611101716619),(45,8707921672960638042284),(48,779209057533853835),(64,716158662482206834),(70,95668115996815),(71,1062978719844090060),(73,316946806048744536543464636424),(74,4722848400468722704410),(75,87421308977176),(77,653098920910135311),(79,16617236399593237087901235419493253126),(85,111838108835827811588194388),(86,11543978098),(89,10268844146),(91,128657558593683),(96,2028404386284037923462673126735878),(97,10551816859179431485462),(98,10183021592041931055122),(101,38690238458685345057439806),(104,54407454853935372958834831),(105,63173790476715710720688274),(107,1012654900665982928595003195398),(113,14462490561363849658374),(116,13356424552914931335210),(128,12323397934216280408078),(132,67962582217077293945117595999240691726),(133,990912328102273181),(142,1825580289944514897476308764278790),(158,878304192523108507),(159,981871590655615111),(161,981886983952621703),(177,10551816850933027127318),(178,10551816850933027127310),(179,1053945129088696492),(180,4722645723090717425678),(182,990911229328597146),(186,8080516175283382116506),(198,80273610948643),(201,576486592974413846),(203,7158124910807975280774),(204,873792345753075846),(205,873796743799586950),(206,124804368777350),(207,14905419600110310195234),(208,76171182131329593450250374),(209,873797843311214726),(213,13087703212),(220,1368198),(222,1950115816007843848),(229,10994520702001000833034),(230,10994736874783114616842),(232,129205167095981),(233,7158178969948368552070),(237,837765199746654367),(238,1053937981860438154),(239,8633913992245169733770),(240,27717009470),(241,972892981655945350),(247,128657894252640),(248,139100771745965),(254,2616718075720597477497947719852074),(258,8412728724089973784721),(270,174245343079359018887799839951105105870879),(276,11289920813158069854226),(277,11289920815357093109778),(279,12483715218),(280,12483723443),(281,12081062034),(302,1414163272303001642),(303,1414163272303001626),(304,11693206324639258850398830625206598190873434079250),(305,1414162721943142426),(311,138554572284025),(315,117570471175457090184601610),(317,11677450286),(318,8657977441),(319,2515266397298923014271456770277404),(321,1302591),(322,38689020838445948128845853),(323,10551947470165694996494),(336,14794739153262386675778),(347,190770636734478),(348,555396320233986056471815510634630354583562),(351,1468229558448218118),(352,916142128071627735384957280306),(353,13423403142),(357,1427383821771483912344348945554979221552750621),(365,10551816859179431485466),(367,16174489714),(368,61149599567608196705190767747211780193),(370,123708816728212),(373,100954603745421208274419759),(374,1085496717511073962),(375,1058470171944280203),(376,119860459298954),(377,1053962723422060682),(378,14020088508102268911676),(379,1053908291220725859),(386,1062978719844090065),(387,121510666264714),(394,13208337187768711651403),(397,9335137998015014060236),(399,183623811153990),(400,1504246260973486094),(401,183623811153934),(402,183623811121166),(403,183623408467982),(406,8657977457),(414,1657391190910009447),(415,72846193360510446223368386),(422,1522266157712302098),(423,34458075586179676921987090),(424,1058470167917576331),(426,119860996235410),(432,12359895043470191624224),(434,1080987619922960528),(436,129207784169611),(438,139102986641621),(439,9731719280),(440,16980467885),(441,65289816381322892860866696),(442,16913399937),(443,1657393389933256784),(444,539785383180577664990590525462),(445,1008893188151312417),(449,123314123386405014953541657),(450,12550660243),(452,24181246789656263671365646),(454,1532074),(456,1026940025743884441),(460,765703205648056366),(461,8412728726838417309849),(462,1008925627301560472),(465,139104395993293),(466,7017998479299053705291418459914246),(467,1558296054712582170),(468,1558295504352788506),(469,72846193360510446021918877),(476,986403780672307293),(490,1135030266232520905),(494,9335079443522806939842),(495,8412710713539151020189),(496,15906717905),(497,9298240006267967611082),(506,38689426536200734379425806),(507,1008927827197239452),(508,1135030266232520860),(509,4722848418062922137614),(512,106390084321065885076029457),(513,1504255606821888014),(514,10551974489564368805902),(515,579423642954255266904088756250),(516,1504264404458881038),(517,16173678608),(523,12987084341976316444752),(524,12987084341976316444704),(525,12987084341976316379168),(526,12987084341976047943712),(527,102816485294234),(535,194620672491619),(536,896375582583995310105178890287),(537,788217355763310608),(544,16175112400),(552,13208413754460270542886),(555,13577312604388663763017),(557,2454431560583041301546289728946210),(558,13208413748962376736809),(561,152463948567078497995445275019153089290274),(562,9298172442927037055132),(564,1085492869354594504),(580,307042076882487431396084695084),(582,1026944423119003793),(583,871585958027008477621142691872),(588,1080994218401956012),(589,1135037413930541228),(590,1135039063399170220),(594,1896078671618916402),(599,68010047157495888950247560),(603,4722888963653842223154),(607,13872528070710057959509),(611,2515308503280075497729613917339700),(612,921139219441970303187357696050),(613,1134992874514653275),(614,16443408564),(616,15200693644017212915800),(625,1414190210337841178),(627,76473450479740094625972418),(632,123709555286161),(634,8412728728488221622417),(635,28992077886),(642,14351864145614343323654),(643,120407194837134),(644,14499438098204019736582),(645,282270278373146871828672757766),(646,14315123789751604543522),(647,14942159955973048975366),(648,15089733908562725388294),(649,15089887040847405711394),(650,3449191),(651,139103322177693),(652,4722852930459380727850),(653,3514655),(654,3547451),(655,138554573168849),(656,1139543212648333537),(657,3350797),(658,1062978719843836079),(659,106665178554522),(662,8264983604474263158880),(664,3514649),(665,3547417),(666,131951059804241),(668,3383583),(670,2547999),(671,39881586313955315494210356205802741786),(672,123157382692910),(673,3547423),(675,86865042857999),(676,114852565094406983399596124),(677,3187043),(678,14647165200672710262850),(679,96217939001483),(680,3318099),(683,4612194984013112664081),(685,684627416971264024),(686,576494840318312462),(687,32342123342434804571693070),(688,3547439),(689,3186995),(691,12483715223),(692,1058466873409265803),(693,27717009467),(694,131953543463056),(696,3547447),(697,3187027),(698,576493741612089370),(699,8264857500385557954656),(700,13208332681418425950255),(702,68727329415222),(704,80273610948709),(705,14942313105852063088706),(706,2028448957264014187361744988487686),(707,711649014735487006),(708,80273610948710),(709,80273610948722),(710,1080944184179867760),(711,15052993570294320398402),(713,9335079443521531822237),(714,1697920285397147670),(715,1585388572453380128),(716,63229100056630),(717,9335079445721628819601),(719,139104597450987),(720,3514703),(721,9335137994166656237762),(722,1657391190909780009),(724,702641815480746012),(726,856730678145906752875624366171),(727,27808651491856696322809878),(729,3514715),(730,2515266406971510306941989988876316),(732,80273610948728),(734,1425471),(735,3023201),(736,1053922586415644778),(738,125903880405126),(741,4722803382616404246560),(742,9298240005718076661856),(743,8892357587952331268290),(744,247607957310063223079140941863),(745,516127),(746,5387097863744825712655),(747,3481963),(748,1058448728514674830),(749,777502515631912647754544775215),(751,1080983763846643793),(752,10671497351),(753,24764219454),(754,4722645723640808816662),(755,1053962170175938590),(756,12550619282),(757,972863841443668104),(758,981847947866824794),(759,1085497267870892232),(761,13208413754460270772294),(762,10671571079),(764,1139544862251368620),(765,36574175471427284195606553),(766,9039931536143424225474),(767,2007257),(769,131957099864170),(770,131956026122330),(771,37783396492986988307562525),(773,4612231017210392854588),(774,576493741612023834),(775,990912328639144093),(776,131951999590430),(777,508960090381549630),(778,44131105699797611298676765),(779,4722929496601989447742),(780,28186771518),(781,28455206974),(782,28723642430),(783,125356406628524),(785,711654513233231905),(788,15101198429),(789,139104328958133),(806,87421510361227),(821,139103321882781),(823,8634085128478770290731),(824,4612194984016132833342),(840,96217938993297),(855,10671570959),(856,129205166907531),(858,80273610948662),(860,2973999),(862,4722848418613416312894),(864,981864992377716826),(866,14698438810),(867,38690238350585757981720608),(868,14161502355),(870,563012083009585214),(872,125356406571179),(874,102814673133707),(876,34156102417206701061283857),(877,1026942225639678146),(879,138550546104444),(881,12483674158),(883,16980541613),(884,123159933100122),(886,8892389116998885998797),(887,16980476085),(888,139103993299117),(889,12550832298),(890,2535600817311215543840439949131810),(892,1008902534402867233),(893,9335079445721964552386),(955,79167991635984),(963,102815008792729),(979,1504264404458881094),(980,4722888963654916128830),(981,1139542659670909103),(982,1139543212648317098),(983,123152886472800),(984,123155503693913),(985,5608355196092069716057),(986,106394327247860266573725728),(987,12550815771),(988,3449209),(989,100954161428872561898864654),(990,8264979067335235330075),(991,3481903),(992,13872496542763753201752),(993,981886980193509403),(994,131948911910951),(995,72541157563590242977955872),(996,576493191252230170),(997,576527280542253118),(998,131953073520784),(999,4722803380417380991008),(1000,4722645723640808783886),(1001,3481959),(1002,38689869460746876463071270),(1003,4464634545523806371902),(1004,1026940026280878283),(1005,8264979077780931534899),(1006,576522881690222609),(1007,4722911480553876881470),(1008,11142297325370740170794),(1009,8855419025868775497821),(1010,539789009958036508878114643982),(1011,576494840855281686),(1012,18740084387138459521990670),(1014,15839289450),(1015,29922832695026112912244742),(1016,1360145915297783822),(1017,4722780864068645797914),(1018,1693419988130209817),(1019,1026944424662892738),(1020,8412728728487684751513),(1021,8412728727937257545882),(1022,1139543212648317130),(1023,139100771680409),(1024,107212048482320),(1025,10671562894),(1026,10671571097),(1027,931037904200553343609918537827),(1028,1013397337601638536),(1029,9335110970919289036994),(1031,3514721),(1032,3481935),(1033,132506252411081),(1034,3449143),(1035,12483543103),(1036,1135026963334570077),(1037,3416379),(1038,1134987379708313724),(1039,1008886590141939808),(1040,837749804301860922),(1041,6862904954082770862138),(1042,594245071879327059109264850984),(1043,9335079445721964413122),(1044,16980345005),(1045,64080595611984007657504902),(1046,8412728729038447247554),(1047,14765744323),(1048,16980418780),(1049,576517380843626510),(1050,3416445),(1051,86440483710397902728937489),(1052,14315123807345938333762),(1053,102815881175164),(1054,2072805),(1055,87421510426771),(1056,102815747006603),(1057,1134986279055695888),(1058,842260551895662682),(1059,4722803382616941117472),(1060,14698143891),(1061,15101296793),(1062,11142887365096545574926),(1063,3416411),(1064,138549069357086),(1065,16913268865),(1066,16107962497),(1067,15033442358),(1068,139104060407925),(1069,563016481593032766),(1070,2072812),(1071,12987503193784427610144),(1072,8633787858466026315806),(1073,76472970819353783991738562),(1074,15033442406),(1075,837756402579324955),(1076,27918336062),(1077,1135030266030686301),(1078,7708172398800220013494626989596701),(1079,16980344984),(1080,12765561280205473407005),(1081,10551785325185745502233),(1082,8855279415932480438384),(1083,139104328958124),(1084,1417368),(1085,118757322809415),(1086,16980344949),(1087,3449203),(1088,120407194738827),(1089,15101264077),(1090,10671513742),(1091,15101296841),(1092,14497112214),(1093,119852807610407),(1094,3416427),(1095,576527279736946750),(1096,16443449524),(1097,9298140884736309698590),(1098,12550840474),(1099,856725236540863436596032790559),(1100,4722848421910810181674),(1101,563012083009437713),(1102,1085496717980950733),(1103,2028404384168011861222355525255174),(1104,10551947470165694996502),(1105,1134993975368638494),(1106,576494840318345254),(1107,139104597319899),(1108,91277847263391892178780174),(1109,783705503623798799),(1110,13651153631026661179442),(1111,8265127720761850642528),(1112,12550840490),(1113,96218677174414),(1114,1053944579064004651),(1115,4722645723090918785041),(1116,123709823754385),(1117,118761349890119),(1118,4464548965584470523936),(1119,8412661165696778182803),(1120,227),(1121,14020088509751603503133),(1122,233104854622267),(1123,129207784136843),(1124,139102986346675),(1125,16979501149),(1126,2029367045683685826574),(1127,8633913992245169840270),(1128,4612194984015730008106),(1129,13355929156955450859567),(1130,8264857502583775559738),(1131,68916815340717699245506713),(1132,7708187196958688130282974519984208),(1133,38689205305889983759122461),(1134,8855419042361449373723),(1135,12765709907790410276893),(1136,4722645723640808783889),(1137,316941969902793790644325449754),(1138,13356005721448725102666),(1139,19261292606),(1140,106391080584874496673677344),(1141,134702725243050),(1142,10551803339584254976022),(1143,4722884429816101527578),(1144,1053937981860438159),(1145,1585329197751697440),(1146,4722911480553876947006),(1147,1657386792527921249),(1148,1585333595798052896),(1149,9298239947437048004670),(1150,38690238350584107506073629),(1151,4612208498113751007292),(1152,5829855740962542395422),(1153,981886983818403975),(1154,14832787611),(1155,38690238436166247341850686),(1156,4722645736286467702806),(1157,130307229155533),(1158,13872528070710125273191),(1159,129207784259659),(1160,131955691233424),(1161,129758143275051),(1162,94904624852840169098043423),(1163,1058469622188753101),(1164,12765561280205473407007),(1165,13208386729564038815782),(1166,995412625906122888),(1167,106390195055573522660458525),(1168,15101239504),(1169,10671538315),(1170,10551816850933027127313),(1171,594258372572334214981888966718),(1172,4722875442959758114848),(1173,120960976576539),(1174,1396198905330753591),(1175,8301953677456122576942),(1176,38688983814345163366719510),(1177,8892357587952868163778),(1178,38688983814330319892619278),(1179,1085497267669565641),(1180,940873120095320660024565923891),(1181,130306826453197),(1182,1657454963591094352),(1183,13577366650333239771233),(1184,8670987639222433071242),(1185,22482518078),(1186,76472970819353783857455298),(1187,4722645723640808816657),(1188,102815008792711),(1189,16173744174),(1190,1013429227398725752),(1191,129205167038618),(1192,8117522254519789093004),(1193,76473229087284363116740802),(1194,1062978719844114637),(1195,1657391190909968464),(1196,139104396075228),(1197,16980517037),(1198,1085492869623152834),(1199,1630361895557636173),(1200,837755300987322429),(1201,102814606041212),(1202,120960977158219),(1203,13208332681419164295238),(1204,1139542662825017516),(1205,716158662817660982),(1206,114852675792881974466011165),(1207,8892357587951122882713),(1208,1558304301117038618),(1209,2535600816102142132265419658395682),(1210,123615100291544634567647238),(1211,8412728729037172129949),(1212,986403780672577695),(1213,12081004598),(1214,139104060448981),(1216,120409073991837),(1217,8670987648018593210506),(1218,102815008792718),(1219,1630361895557619754),(1220,102815008735379),(1221,12550774954),(1222,1058470171877130378),(1223,14563926158),(1226,12550750355),(1228,11543978038),(1229,10551816850933027094545),(1230,16443400372),(1231,96218677100583),(1232,711654512695975969),(1233,13651113095330338922551),(1234,16443138194),(1235,11745353863),(1236,1950092726666346510),(1237,102816082509963),(1238,1135030815786868892),(1239,10671472775),(1241,12765583798204147130397),(1242,972892978300444807),(1243,933951),(1245,1396179110363324454),(1246,1053963273782313164),(1247,13060772240176380764199),(1248,1360121175480778769),(1249,123151745146919),(1250,139102986543277),(1251,86869069389839),(1252,13651725653608265285682),(1253,9298240006267967209642),(1254,86871082655759),(1255,106390195055573522862243872),(1256,1504246260704862239),(1257,98967590518814),(1258,6288294709540321106910483858055195),(1259,1008885488952279121),(1260,102815008792726),(1261,8855274911783164182555),(1262,12987084341976249245728),(1263,1080994218401956011),(1264,163425616307353245215308726278),(1265,12081004658),(1267,102266662387775),(1268,10671595667),(1269,96217938968711),(1270,96217938993287),(1271,132506252288153),(1272,120407194804371),(1273,12765583798203610259485),(1274,87421443252359),(1275,102266662387770),(1276,111227005224261898960961566),(1277,986407078938722451),(1278,7158178967197911695494),(1279,6641602573092923793466),(1280,6420169582762187407393),(1281,132503232036894),(1282,702645111263797276),(1283,9298140900131283918875),(1284,109411071762566),(1285,16174710838),(1286,8265123232005697019962),(1287,1855549574514278488),(1288,96218677100678),(1289,131947905556534),(1290,1504261105521393734),(1292,86440483764441098257408014),(1293,837755296222011419),(1294,12080783414),(1295,1026944424058912962),(1296,68917073707745065244672172),(1297,716156463526002802),(1298,8412728729038447386818),(1299,716156463526002742),(1301,9297861653862831333457),(1302,563012083009724478),(1303,87421711663243),(1304,96217939026059),(1305,96217938968721),(1306,114852565094406981922807837),(1307,7651336297),(1308,12081004664),(1309,129758144446668),(1310,8412728729038312980637),(1311,138550546104437),(1312,15235186860),(1313,79172488536145),(1314,1135039055613829232),(1315,1294399),(1316,10603716638),(1317,106390195001530327400448017),(1318,139104328958132),(1319,1135039063265132714),(1320,120410617364555),(1321,1396179110363324438),(1322,10201063448),(1323,972892978904481927),(1324,98967590469656),(1325,128654941454442),(1326,9335079445720152088721),(1327,981870484633411611),(1328,1008893188419747873),(1329,1008926170479853643),(1330,1053944571010342955),(1331,1531947),(1332,67707889381477186628796509),(1333,123157383315552),(1334,47153494062834282639663137),(1335,702645114417979425),(1336,8117486221324723585168),(1337,711654509138894875),(1338,1558330689396105290),(1339,6346369091270420471839),(1340,12081004646),(1341,1630433370859986986),(1342,8053448743),(1343,516150),(1344,1008893184392421391),(1345,87421510344839),(1346,1053900590612340775),(1347,4612122911575868964893),(1349,122408351372412926619615298),(1350,123315045737123898500644930),(1351,96217939001489),(1352,1914089222441812010),(1353,1585333595798208585),(1354,87421711687819),(1355,117581687070618017579352148),(1356,117570471193471488694116358),(1360,8412728714190879137937),(1361,7464236255727811446930857741680674),(1362,98416962224275),(1363,95118293155988),(1364,9335079445721830146201),(1365,130307430187179),(1367,8412728728487013326993),(1369,16980345013),(1370,1693419988130340967),(1372,125356876398764),(1373,5387070839946763657315),(1374,549957784193497929607120731413282958934050),(1375,122406174417886809864421391),(1376,132506252443793),(1377,15100223569),(1378,10551947470166701637663),(1379,123708548259985),(1380,120407194837142),(1381,1360121175480811537),(1382,1135026960918650973),(1383,9335119933581074186256),(1384,79172487995407),(1385,9298140877039728304144),(1386,8855419025868774957083),(1388,123314123386407213708361757),(1391,134705476690092),(1392,837719562094108699),(1393,6862873421734660751393),(1395,98967590502428),(1396,131953476337776),(1397,15302295723),(1398,108203104088588605979025455),(1399,139100301975724),(1400,13873032535991603069034),(1401,13873032509603324002362),(1402,837756396002205711),(1403,1139544862251368629),(1404,119858848432218),(1405,810731502320230431),(1406,702645111263338527),(1407,711654513232846881),(1408,837753100084912186),(1410,128654538793098),(1411,98967590404112),(1412,1134990677303369817),(1413,106394770366050197517901856),(1414,79172488405073),(1415,131956764057681),(1417,12080783472),(1418,76170370100764090078830625),(1420,76473450479738993033724076),(1421,8855148809893817745441),(1422,139104597442794),(1424,1080950778497736734),(1425,131957301559440),(1426,6899798441129537486876),(1428,783713756404383878),(1429,8043618171440365453455),(1430,54407528654423566593441931),(1432,120409074057373),(1433,67705712670180088998838368),(1434,102815746965555),(1435,9297870667660967288857),(1436,8264843959342521901081),(1437,8412728721890614984857),(1438,8412728727937257513105),(1439,72846193360509896333213849),(1440,8892357587952868016281),(1442,9335133493865563791540),(1443,981870487519322139),(1444,648584319253864473),(1446,1134993977180651535),(1447,12765628834750780629021),(1448,8855450584057690783888),(1449,1932103070188789786),(1450,1139531116342124698),(1451,5866771760855215292536),(1452,9335137998015013798062),(1453,104580717184511244448808986),(1454,13355960682153648021546)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577046,get4 s2577046 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577046 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15b2248c2250f91 0x2aac1c647eb8f56 0x1cfa3f5c7eb10ba 0x1cfe149829708d6) (w 0x2922406c4f90f41 0x1b24179485d8516 0x24c2364c00b0276 0x278a4bfc03101b6)) (q (w 0x225457549918486 0x1fa24c9c12304da 0xfbc21347e980da 0x26c651b84a8932f) (w 0x21024dcc23d15d5 0xc1c23941d983b2 0x7660ec848b09da 0xc9a2fdc3310bf5))) (q (q (w 0x122c3f6484180fa 0x27964d484f68fdb 0x27124fcc9f90d4d 0x178c25449c587d6) (w 0x224e449869c942f 0x14d629a89d70ed9 0x1862375ca010dd5 0xe2c3094a018f72)) (q (w 0xa1e47382869453 0x22d433785010e39 0x22d6037862c8cdf 0x5a60ad885d02d1) (w 0x239e57484ff1471 0x28de51c84f90dbd 0x190a406c80d0f45 0x1fa251cc6370a02)))) (q (q (q (w 0x4e40ba47e9821a 0x277c4c5849882eb 0x218e431842493bf 0x1bb2544c4431555) (w 0xe3c4a646ed855e 0x2a6e09a8b24929b 0x30a48fc4fd123d 0xa243f040c3851a)) (q (w 0x1f862818a4a851b 0x28624e7c4fd139d 0x11042f74a198062 0x24c601889308bdf) (w 0x157a234c2a908d1 0x4c44b455f8062 0x13ee27d8906912f 0x1f7a483c4fd11f9))) (q (q (w 0x3ac0f147df89fe 0x426145810883c7 0x23ea170c50105c1 0xc4165426f84de) (w 0x23d627f88f48597 0x11a21fac28907e9 0x13e406544698562 0x23ee3018af08197)) (q (w 0x2512281c5031251 0x6940f844218842 0x1f9601887e483e3 0x2baa494c24f000d) (w 0x44433e4945849e 0x2a760f78a6a9497 0x2a7e32184ff0c7d 0x2aae3b084f90ec5))))) (q (q (q (q (w 0x2ab639584f90e59 0xc1215bc2b7074d 0x18a44b84305895a 0x1fc41948559109e) (w 0x20f455c455f8abe 0x2ac65a288288c53 0x2ade34584ff0d0d 0x2ae639384ff0e55)) (q (w 0x6aa4e0c9c10c6d 0x28ac4234ad78416 0x2ce432c4a2b8f9e 0x12740474adb95fe) (w 0x195c06d870295bb 0x196406d87e695cb 0x16b62d6876295e3 0x2bc63828af10d39))) (q (q (w 0x5fc581c0db0fa1 0xd3e1ac834e9623 0x1ecc26940a98152 0x1ece30c87b90f96) (w 0x2c5e351890d0d55 0x2c5a165c3c50595 0x146c16d4b1f9402 0x10244eb42db8c3a)) (q (w 0xe442f549d78646 0x2c9e03e86a6964b 0xdea05fc0e7017d 0x2a2423d4b2f849e) (w 0xe4c2114a8988e6 0x6d41cc4b398bde 0xcc43934399835a 0x10741978a8c9687)))) (q (q (q (w 0x221c2fe4b458832 0x181a2fec3ef0a2e 0x27344194607844a 0x292410b820f04f6) (w 0x1a5441388510d46 0x1a9a5a5c6a10d32 0x21445248b4b163e 0x1a8434c88271146)) (q (w 0x93c50148518d52 0x185630a85a89493 0x2400780130d32 0x2c1c0bc8ae6963f) (w 0x188c105824f13a6 0x2ac25a5c3ef041a 0x2d7e10c81a506e2 0x1b643864b4b9696))) (q (q (w 0x1b6638786730c5a 0xf9c5b0c4cd09d1 0x2d8e0d281f51052 0x19d25b2c2e70645) (w 0x209a087c10f14e6 0x29ce1f786810cf2 0x2d9e3908719104d 0x2da61098215153d)) (q (w 0x43e52f810f0e35 0x1c0a52fc1c70c19 0x13342754ae195c2 0x1bb43fb4b6b8556) (w 0xa7c14d847a8ddb 0xc042354b6d83aa 0xb4c049430185f2 0x10b4391409385a2)))))) (q (q (q (q (q (w 0x166438642d18e4a 0x16660e3828c85a7 0x11ea5b7c2cf013d 0x255418d4b719182) (w 0xaf42c249558916 0xd2c1a48987008e 0x25c41938301058e 0xb9c5b286bd085a)) (q (w 0x16cc30d85d71022 0x174430642c78c3a 0x16845b243018aea 0xccc0c487ce8b0b) (w 0x494541850696e7 0x2c5e4518b169507 0x32a5bac5010f2d 0x7842dd84170942))) (q (q (w 0x2dde42d868a882f 0x21fc05586cd085d 0x7842fb890d0c32 0x2a2c41c85c70ae6) (w 0xf345bb8387081e 0x19dc33f84cb0792 0x1a2c25e84d909fe 0x8dc55e45738cfa)) (q (w 0x134c486846112e6 0x160c24384bd09fe 0x182c065887f090a 0x19dc336867f0c32) (w 0x121625e84fb09fe 0xe041c381e10bee 0x15cc33e868b09fe 0x78420b84d0921b)))) (q (q (q (w 0x13fc33e8573121a 0x135220bc68b097a 0x13fc50084bd09fe 0x117c26944d18d16) (w 0x152c40344d589fe 0x10a419485a50a1a 0x8dc27f866d0cfe 0x12141ac84b70f52)) (q (w 0x17742fb848709aa 0xdfc0f0860b0196 0x12f427f84fb09a2 0x216a1acc4170d16) (w 0xef4212848586fe 0xd663458359082e 0x105e35686710d4d 0x121e07880ef0b71))) (q (q (w 0x3c404b81890029 0x21c41044d181de 0x27da26ac1710a9e 0xa0c523454b8416) (w 0x16961c587968ae7 0x6440ca89870d9d 0x1b1e27e86c68cdb 0x746056824f03a1)) (q (w 0x201e4ae833f143d 0x5c407881350b15 0x764478490d82e6 0x20343cd821504d2) (w 0x1c44419808709fe 0x76604386f700ce 0x76411982651161 0x162c3c688c10f42))))) (q (q (q (q (w 0x24340b78139026a 0x1b542c541d9870a 0x24340ec816b0052 0x178c5514029870a) (w 0x99656889e483b3 0x178454a89e90b15 0x178e0ea8a4e8b17 0x8f411980b51311)) (q (w 0x23c64668710816b 0x290c30e85850ebd 0x1e6c3ca86c909fe 0x2b410a894f0f42) (w 0x1b401f88f10cca 0x86c37b89b70c82 0x2d605c80b50d52 0x8b405a821313c5))) (q (q (w 0x161611e8232816b 0x13fc27b40b5816a 0x1b262a187a1136e 0x13da3ffc95b0ffd) (w 0x1e8c27c88f1936e 0x1e84364879b0ffe 0x13e447e46c98a86 0x190401f88368fff)) (q (w 0x1bdc4db86c90166 0x99e4a282668167 0x2ce05a87b70165 0x5bc0b886d51445) (w 0x2d458282688d93 0x1aa4364813503a2 0x26dc58140b38166 0x1aa20e8c6650e22)))) (q (q (q (w 0xcb405981d10052 0x13aa059c03f0f36 0x9040a941d19322 0x2cc01489c68d93) (w 0x299c13240298dee 0xa437b8217136e 0x19941c587a08167 0x59c27385a28dab)) (q (w 0x1dbc406895b0746 0x2d401480b304fa 0x742014c7490f06 0x157a059c21507de) (w 0x1a24088821715a2 0x9f43b7880d0166 0x2d62059c75f0e52 0x1bdc05987951182))) (q (q (w 0x1e6a059c029101a 0x10c2059c0b3065a 0x30428784e30b8e 0x5c408387c90446) (w 0x19c03680690d52 0x16640ff81b3035e 0x1e043a386d7114a 0x14742b081c70e22)) (q (w 0x26dc30d85d711e2 0x46c0b886a880d3 0x138c3f740b5820e 0x88c28c898700ee) (w 0x19c11a80b50f92 0x7fc4f181b3035e 0x1a43208213114a 0x1ca40e3875f0e22))))))) (q (q (q (q (q (q (w 0x175c478851d0ac2 0xa1a034c9b70c36 0x26dc354806d007e 0x1f9a03bc6410ebe) (w 0x15840ff82010ba2 0x6fc4c640b589ee 0x4843c688c107ea 0x1d1c05a80d502de)) (q (w 0x26dc03b87110f02 0x1ca4034879515a2 0x1a637b80290166 0x3540b789031651) (w 0x1dc0348ad1016a 0x1c444db87810e8e 0x1bdc01480b30e52 0x6bc11a889e80d3))) (q (q (w 0x278c0e281c10366 0x1b5c10981ff0402 0x1c444db87810e8e 0x1440a08067013a) (w 0x158406a816f02e6 0x1de39489b709ee 0x13dc2b883010495 0x1d1c3c089b70e22)) (q (w 0x166c37d84ea8183 0x30413c89910f46 0x1d243c180770426 0x1d7c39486890222) (w 0x30601f8ac480ef 0x1d7c39480770d52 0x1de4db861d0a36 0x35406080810d51)))) (q (q (q (w 0x1f42c586a88103 0x1c443c08747016a 0x26dc30e851b0102 0x1a43af872900ee) (w 0x1a605980290dee 0x26cc423832f069d 0x16cc3c083c511b6 0x26dc30e880f13ba)) (q (w 0x1e8c37881d080ef 0x2d941de83c30f2a 0x162c5868ad10b96 0xfc4db861d0b42) (w 0xc5c05280b48103 0xa1446d89b300ee 0xfc0408689078a 0x16cc38887810e8e))) (q (q (w 0x1ca203bc9b70c3a 0x146c3af80290182 0x26dc05986f70c3a 0x20403b86a88103) (w 0x1d7c05980690ede 0x1a601487290dee 0x201203bc8290159 0x1e8c1e88689024a)) (q (w 0x1b541de806900ee 0x9f401f85cb0f9e 0xdbc5864077936e 0x1de03b80818662) (w 0x9f438889b71621 0xb2441c40ad80fa 0x23cc4e8835d05f6 0x1f419885030812))))) (q (q (q (q (w 0x2cc16f879a8167 0x203c07081651532 0x18743e8851b0b42 0x1f40568665007e) (w 0x1b5c13e80770d52 0x1c444db87810e8e 0xfe37b80290e52 0x1de4f7882d1681)) (q (w 0x1e5413289130645 0x23142ab851f1022 0x10a43208ad11486 0xe6c56387a3101a) (w 0x212c1eb882d07b2 0x1d2403b879b136e 0x218a056c7290f06 0x2ce3a4878307b2))) (q (q (w 0x1f2c26284c303b1 0x109c212832906fe 0x20343d187470dae 0x1dbc3d089b70166) (w 0x3063cd8069007e 0x223c0de80f90495 0x130c37a8973035e 0x9e44b684e1098a)) (q (w 0x20b41ed82c50d12 0x1b5c3cd80c1077a 0x13dc2b887a30e8e 0x2cc4068869106a) (w 0x1e0c3a489b70e52 0x2b433287110f42 0xa4034803f0ede 0xf5c40340298dee)))) (q (q (q (w 0xa44ae87830e92 0x1d24034803f0ede 0xcbc2c740298f06 0xe0c42387cf077e) (w 0xfe30e880f13ba 0x1a61de89650811 0x4542f280a50751 0xc8a056c61d0b66)) (q (w 0xed417183bd06c2 0x217c1d840b38776 0xe2429c82e30b76 0x2ce059810702ca) (w 0x2140eb80031421 0x3e61988a868183 0xe0a0dec1d511d5 0x26c43cd40d781ae))) (q (q (w 0x7842ee8029041e 0x206040827d136e 0x23a014c20f0051 0xca425441d188fa) (w 0x1774040876f0852 0x115447a81e106fe 0x2063c689b709fe 0x1e8404080290f35)) (q (w 0xaa424985ee8053 0x75e13c860a8103 0x109a111c4bd11fd 0x12f433488270842) (w 0xe4c1bf8a550fae 0x199c331865d0caa 0x19a2132c65f0052 0x199c014808110b6)))))) (q (q (q (q (q (w 0xe3c2e786530062 0x197432a87f704ca 0x2043fb427d86fe 0x19541c782650b9e) (w 0xf43e540818cba 0x19a427c827d06fe 0xa2132c6670102 0x19a4132827d897a)) (q (w 0x59a040c6670102 0x6d4123821b10f2 0x13dc2b8820f0c9e 0x199c27c865114aa) (w 0x191a132c6690cbe 0x12b421142858756 0x12f423e8617077a 0x20446080290a4a))) (q (q (w 0xb7e52a866909f2 0x6fc196c2e316e1 0x188403883f50646 0x20421183290686) (w 0xd3e52a861b1022 0x11f423a81bf0519 0x18241a783bd09ba 0x230427b81e10ac2)) (q (w 0x2954333866909f2 0x199c16f864f0ca2 0x994333866904fa 0x9e414242658cbe) (w 0x195432e83bd09c2 0x78430484250102 0x199c33484f90102 0x9f413286530062)))) (q (q (q (w 0x2852132c6670cd2 0x2042d1427d9286 0x99613286550cba 0x99433187df0cbd) (w 0x199c214832914aa 0x11f446940818102 0x25c42d885d709d2 0xefc1e0883884cb)) (q (w 0x2a544f4855a850b 0xf940ab42df8bc2 0x8760e3821c869f 0x12da1b0c5010ccd) (w 0xdbe11284911256 0x13ac1c1c24315f5 0x12f43d9438987ca 0x19a427e8a550052))) (q (q (w 0x23621cdc6630cb2 0x1054208838112e6 0x16ec25e885b09a6 0x13f40f086090bee) (w 0xe241cd86668763 0x85c32c82df0c92 0x9340da865e8713 0x194c27b82250ae2)) (q (w 0x19a4014826d09fa 0x13406a864f069e 0x156c029816f0a9e 0x2a0c4248507024a) (w 0x194432c838906f6 0x21242ad434f94aa 0x2bfc53788810bc2 0x2521a7c659069e))))) (q (q (q (q (w 0x199c330864f0a02 0x89446088c71166 0x5cc32886590052 0x4d43298057020e) (w 0x17842ad807f02e2 0x16841bf81008713 0x198c198861d124e 0x5bc03380bb042e)) (q (w 0xf141c480ef02e6 0xd8452a864715fe 0x4061a786570cb2 0xdfc06a88bb13a1) (w 0x184c0b483470b42 0x1f419887f30c3a 0x196432483610ca2 0xd3c32b811b14aa))) (q (q (w 0x85c33143898c92 0xe2608082df0712 0x193c08082df0df1 0x198c49e84ee8737) (w 0x104c33482170706 0xe6c1c483bd0786 0xd8452a81e10bba 0x19241a786570cb2)) (q (w 0x26a1c4c10105be 0x7fc2ad84a7006a 0x49c23e8593029e 0x1bbc27586b1037e) (w 0x17e433188b1112a 0x85c12883830c9e 0x2bf41bd86f90426 0x19641b086550cba)))) (q (q (q (w 0xd6328828b02b6 0x83c10587ab0c51 0x190c0c087708137 0x8fc2fc41278d56) (w 0x10720a7c16712d2 0x1bec4ae428b8a02 0x1dec3a083618b46 0x2cfa1c1cb750ed6)) (q (w 0xe6e4f785a3104e 0x1e5a1c1c3830f25 0xe0c1ebc79909f2 0xe0c24f86028707) (w 0x10460fc866e8707 0x1c8438c83611571 0x18a2209c383038e 0xe34209443196c6))) (q (q (w 0x13e43a64413837e 0x6a451b44c38ea2 0x104c5338aac89bb 0x18a21c1c383038e) (w 0x215410a88531162 0xe0e0df83830822 0x1c4a208c0db0101 0x1daa209c70f09fe)) (q (w 0x111456f44e196ea 0x85411e8aee888b 0x85411e8a3689fb 0x1c5427c87128a0f) (w 0x13f627e85068aaf 0x141e2b38aa5045d 0x1fa22afc4fd06e9 0x2a9c5b48ab702f2)))))))) (q (q (q (q (q (q (q (w 0x8f405c80b111ce 0x13cc55c8611045e 0x10c2058c4fd0706 0x13f40588b1d047e) (w 0x10c428340b18abe 0x21542af80b1047a 0xf641da40b189fa 0x1c74280872a845f)) (q (w 0x1e4427c878e8863 0x1c3416980e889f3 0x13f60fc816681d3 0x14064c3842d0051) (w 0xcfc416849b126d 0x22342808aab12ba 0x214c27c828d0ab2 0x13742ab84c30706))) (q (q (w 0x59a19fc3d7042a 0x1ae423643d792b6 0x13cc0da842d0406 0x13841c188650052) (w 0x85c51c44dd90ae 0x7f421844f980e2 0x10b427484bb02ce 0x138405881f910ca)) (q (w 0x854014838310ae 0xcfc27c84dd08fa 0x1c64088826482cf 0x1cbc33c81dd04d2) (w 0x2c40fc800f0e82 0xef42728361067e 0x12541f08997084e 0x2c619f81670886)))) (q (q (q (w 0xf6441787f70845 0x110c24983e10162 0x1332058c167067e 0x59c4be84e90dde) (w 0x20ba058c0b1067e 0x90c473416787b2 0x6a40d388e683bb 0x7741218ab083fb)) (q (w 0xdd40588b1d10aa 0x220c5a840b18162 0x22140a0817084cb 0x9c4110825e867f) (w 0x287c2568a3a8707 0x130c4ae8469100e 0xf860d480b106ea 0x1482218c4ff0cc5))) (q (q (w 0x124e1f080b10352 0xf9c24aca21143d 0x7e40d481a507d6 0x22e43fb43e187c2) (w 0x15b40d483e1084a 0x1d121f0c1f90926 0x124c1f0874d09fe 0x13fc3f6874487c3)) (q (w 0x124e233874d0986 0x7e452086291631 0xf8412844c38162 0x10c6218866687c3) (w 0xdd452e81f916bd 0x2c424983e103fa 0x124e1278a3683fb 0x854249824f0985))))) (q (q (q (q (w 0x1ba20fec3e103fa 0x213c08383ad074e 0x111402d855904d6 0x167c1de8215051a) (w 0x122c42b81f909da 0xb8c3d681bf10ca 0x7f442988550ffa 0x215202dc8c10162)) (q (w 0x13cc02d827b041e 0x82c3d588e68163 0x13cc02d827b041e 0x82c31588e683fb) (w 0x13cc02d827b041e 0x83c10581dc87c3 0x776279805b04f6 0x98c222c1bf16e1))) (q (q (w 0xb8c40d8029044a 0x36c47685af0a76 0x60c1f083bd0826 0x83454f824f0862) (w 0x13ac1f78ab70222 0x229c30281fd1572 0x83c47380b103ba 0x13cc02d827b0416)) (q (w 0x81c1788b7084c7 0x98c30880c1067e 0x229c27583eb07de 0x7f405883e103ba) (w 0x13cc02d827b041e 0x13cc02d894a8163 0x153a02dc0b106ea 0xfec3b040b1826e)))) (q (q (q (w 0x9f20eec05b0f2e 0x154c15e854d12ce 0xb9c44c81cb13c2 0x72e02d86190a2a) (w 0x24e20fec05b116d 0x7842ba87f30c12 0x16c16d426380b6 0xbc653b89d285b7)) (q (w 0x285a1bac05b0c39 0x16c47043e180b6 0x10c602d89468827 0x124411281fb1211) (w 0x1dda245c05b0512 0x354245449380e2 0x19c0b88173020e 0x137603e86988987))) (q (q (w 0xe2c3e588cb108d 0x240435544e180b6 0x107602d841c89cb 0x135a20cc05b0831) (w 0x16c26944d780b6 0x129e02d84a689a7 0x137a251c05b0945 0x16c20d44df80b6)) (q (w 0x12a602d84a88837 0x12fa274c05b0fa1 0x16c42344bf80b6 0x13e602d87e689e7) (w 0x24ba27fc05b11c5 0x16c0f0450180b6 0x141e02d87ca83c3 0x186227bc05b09ed)))))) (q (q (q (q (q (w 0x16c434452180b6 0x153602d861a8a77 0x1f222a7c05b0d79 0x16c2f2455380b6) (w 0x156602d886c8aaf 0x1f3a2afc05b0ad5 0x16c1fd456780b6 0x15ae02d87d487f7)) (q (w 0x172a2b6c05b0f51 0x16c2ba458b80b6 0x167e02d88a48aeb 0x64a2d7c05b1065) (w 0x16c306419380b6 0x172e02d88e88b63 0x2bca2e8c05b0f69 0x16c47745e580b6))) (q (q (w 0x181602d87dc8c07 0x123a306c05b0fc9 0x16c447448f80b6 0x185e02d89268c23) (w 0xfd230cc05b1261 0x16c3f943f580b6 0xde602d83788c37 0x213230ec05b13b9)) (q (w 0x16c248462180b6 0x98602d82608923 0x24d2320c05b12fd 0x16c44c464780b6) (w 0x146602d85188c9f 0x5a2165c05b0595 0x16c4fc416980b6 0x199602d8a2a8cab)))) (q (q (q (w 0x1f1a25bc05b096d 0x16c04a466f80b6 0x1a2602d8af0812b 0x2d12143c05b050d) (w 0x16c04946a980b6 0x1ac602d8a5e8127 0x101a180c05b0601 0x16c163440780b6)) (q (w 0x76602d81d8858f 0x2c5a01fc05b007d 0x16c05a46b980b6 0x1af602d8b72816b) (w 0x2b2059c05b0165 0x16c13e40ad80b6 0x157602d855c84fb 0xdba10ec05b0439))) (q (q (w 0x21ac203405b80b6 0xd961b2835486df 0x754098813513f9 0x269c0ea826d16da) (w 0x1b5e58487728dab 0x86c5b281750d81 0xdd427c83350b42 0x1ad400a85c10b1a)) (q (w 0x21401e838501aa 0x5c4547816f00ce 0x5d610786d5134e 0x15cc1e38b5306e9) (w 0x171457586f28dd3 0x1bc610787aa8ddf 0x41c374881d0dde 0x1b542e088451536))))) (q (q (q (q (w 0x5d409889a7026a 0xa455d864e82eb 0x1bbe11284f88dab 0x1bd62a6842d1521) (w 0x175c28c85ed08d9 0x158427b446d8a9a 0x17b622a891a8a33 0x1c943918aed0df9)) (q (w 0x1ca61de84f28def 0x1c723a3c5e11665 0x1c3a3a4c7270a06 0x140c382475f8a06) (w 0x89404a476f8e1e 0x1e0e482837c8f03 0x22c42484f107ed 0x1444b582c30d6a))) (q (q (w 0xdf401681730056 0x25ac2f0862c8f1b 0x1c1453f83f70d7a 0x19cc0c284f287ef) (w 0x1c1432883f7024a 0xef453f8393072e 0x182c38943f786fe 0x1c5433986fd04f2)) (q (w 0x1c241ee81250272 0x1c3a1eec3bd0e02 0x1e560c3840b8816 0x1c143cdc4f30c26) (w 0x1e86339837f077a 0x1c4c3d1c85b0e29 0xdfc53f83eb0f53 0x203c54983a48f57)))) (q (q (q (w 0x5c38983750b66 0x1eac38287a112d6 0x1c1c15a83dd0e06 0xef40838a7f0d66) (w 0x1e341b587090e02 0x24143c683f7120a 0xdfc53f879a802f 0xf7437d870487bb)) (q (w 0xef438487010ce6 0x19cc37e81d70e2a 0xf7653f83bd0e26 0x1bec382837f0e51) (w 0x18b21fbc7010e12 0x6140c3865112c6 0x136437d870507ee 0x241a1fbc7010e12))) (q (q (w 0xfdc3d14729830a 0xfde339837f0e26 0x6fc38686f50e15 0x224423e88eb037a) (w 0xdfc3d184eb09da 0x6f63898a7f07ee 0x254c4e283a3029d 0x1f5c499870e829f)) (q (w 0xe3c0a787150afa 0x1c0438487f70726 0x29fc0de83f706fe 0x1e520a7c70b0e26) (w 0xdfc2be87ff0fae 0x6f63898a7f0ce6 0x6f438a85ff09d5 0xfdc385814f0e0a))))))) (q (q (q (q (q (q (w 0x6f61ee814f94fe 0xe8e3898a7f0909 0x109c1d184210e29 0xe8e3808709037a) (w 0xc521cec2a90739 0x11ac0e184c108b6 0x1c2c16986f50156 0x148443f85150d66)) (q (w 0xa842d3854d0bae 0x159c23386ff0e0e 0x1d7a162c2c506fe 0x1c24162870d09ce) (w 0xad2162c37f0e02 0x11f41ce82c506da 0xf141e783cb09da 0x1ca42798715077a))) (q (q (w 0xdfc38087090e26 0x3d40a786fd14fe 0x19cc1d18705030a 0xb161e881d681eb) (w 0x18b418ac2131331 0x13b424b899886db 0x1c4c1628715037a 0x1c1407a86510722)) (q (w 0x1c240a786fd0746 0x3d653f86730e02 0x27d44f888810d69 0x61c34a86510c5a) (w 0x55a0a7c17b030a 0x109c0b682b5061e 0x55e09283db110e 0xe54172824112a1)))) (q (q (q (w 0x1c241c782b5061e 0x3d421388870e02 0x5b41f787a882db 0x5b607a8a7f06fe) (w 0x1a54382818106d9 0xd8452e8b4a837b 0x6f63848701037a 0x1b6c16b87831009)) (q (w 0xb1607587090e02 0xad448e80251005 0x1c040de80eb058a 0x1c120dec30b0e12) (w 0x164c4138673030a 0x1ad215ac7010e12 0xb162f089e9152a 0x85c3878a290e25))) (q (q (w 0xef453f81890c5a 0x18b437d84f08617 0x1c141f786730306 0x1c2432882b50616) (w 0xfac50f42b58e02 0x18b40de81870e0a 0xad43808709062a 0xc2e3ef870a837b)) (q (w 0x1c4c10a870f0672 0x1c1415a8a7f1332 0xdb40de867307de 0x2acc50e41bd856a) (w 0x17f427542b5837a 0x90c0818250861f 0x90e21284eb05ca 0xe7632888291331))))) (q (q (q (q (w 0xe740c482430e09 0x90e15a862d037a 0xc3c38281890739 0x6f438087090486) (w 0xe72121c2b50c5a 0x18b412186730306 0x1c2a0dec1bd056a 0x1c4c0f08a0f08aa)) (q (w 0x220c499837f0e1e 0xabc53f87010e12 0x6144cc86508487 0x18b415ac2130e0a) (w 0x19cc1218705030e 0x2abc15a86728487 0x76215ac7010e12 0xca43898a1d046a))) (q (q (w 0x2b0421383570e1e 0x19440c2870509ea 0x1c2437f86b3056a 0x6f438a8a7f0e02) (w 0x1fe438242b58ce6 0x18b40c181870ca2 0x19cc3808709056a 0x53c1fc42438486)) (q (w 0x19cc12181bd0e0a 0x220c0b68028829f 0xca40ec42b5829e 0x1acc1fe83571242) (w 0x6f438a8a7f0dfe 0x1c3c15a814f0486 0x1c4c50e8235042e 0xad61c984f083b3)))) (q (q (q (w 0x1c0438481d9105a 0x19420ecc14f0486 0x76431681831006 0xe54214430f8ce6) (w 0x76431681830ca2 0x20121abc673029e 0x9412780eb095e 0x194418783570db6)) (q (w 0x1c240ec862d0306 0x53c33982430e02 0x19440bc836c804b 0x9434a867302ee) (w 0x26640f98158804b 0xc2c389414f804a 0x7661948a7f0e1e 0x7660ec82151331))) (q (q (w 0x54a121c3ed1675 0x1a540908a2f009a 0x76412187050302 0x1c243808025029e) (w 0xa2187c3150c5a 0xc3c513816f002e 0x90c38281810d2a 0x1c04384814f03b2)) (q (w 0x5e18a862d004a 0x109438785350615 0x29fc0818a0b0e26 0x5c0a680cd062a) (w 0x53e0128a2702de 0x53c09080ff02dd 0xada0a7c017004a 0x1bf402e811b05c6)))))) (q (q (q (q (q (w 0x1c0c105826d011a 0x5341ed897b128a 0x33421283bd02a2 0x1c3c19a88b5002e) (w 0x1a540c0870512de 0x1c243808025029e 0x1c141ca83150c5a 0x18b40a786950302)) (q (w 0x6b42ae405d862a 0x82c370808d005e 0xb5c16e899901fe 0x29fc212842912ee) (w 0x1a540c08705116a 0x18b43848701029e 0x32402e86b5062a 0x5c0818025002e))) (q (q (w 0x1092017c251002f 0xb1434a405d8756 0x624316802502fe 0x23638280170ca2) (w 0x1252066c2c50049 0x33453883e9005a 0x1c04384824105ca 0x23401781a5004a)) (q (w 0x1c04384848c805b 0x1a540be862d011a 0x9400b8651005a 0x96106827a802f) (w 0x2ad2016c8c107c5 0x1c3c53f81e10bee 0x1c5438587130afa 0x1c2402e816d0a2e)))) (q (q (q (w 0xa4017c16d0e02 0x2363e9854c80bb 0x16ba066c0710b5d 0x292c3a9406d80da) (w 0x1a2c08887608207 0x53e01c891c829b 0x1bf438182870d29 0x7660098b2482a3)) (q (w 0x1a02121c24f0021 0xade3b386a102f6 0x16a2162c24f0019 0x52185c81f02f6) (w 0x1dea187c81f0302 0x274a18ac27b0f02 0x1a4c1068b2f0416 0xdb60da89ba86af))) (q (q (w 0x217427b839d8ae2 0x1a8a1d1c6970d46 0xe8c1c681bf051a 0xa41ab84f70ac2) (w 0x1a021abc1bd10ba 0x287a1d1c65d02ee 0x2040bb8679040a 0x2b6c1f383eb0746)) (q (w 0x92a102c15b0c46 0x5fc27b85711386 0x1be413d81bd01b6 0x56c10283ef0ba6) (w 0xb8c22286608747 0x46c48c89150922 0x16cc01a8653044a 0xdd42b0851d0bba))))) (q (q (q (q (w 0xe8c32b84f703c2 0x9ec0de83e5077a 0x8141f785d30df2 0x2b8c38e420582b6) (w 0x26ec0da85888747 0x264c41084f70ae2 0x2a542f0827b0b8a 0xeae14189e9041a)) (q (w 0x1e042d78b590f11 0x18aa1e5c27b0f9a 0x83c10383cf931a 0xf2e12880670796) (w 0x26bc0b984d1103d 0x194083815287bb 0x94443c83cb0482 0x264c1d183dd1182))) (q (q (w 0xf944f483f307de 0x1960de83ab0506 0x1d9c32e81890c71 0x1343648b2c8507) (w 0xa0c0328121145e 0x6f41f789e90756 0x1961f7820506ae 0x166a141c0ef0aed)) (q (w 0x91a1abc3eb0fee 0x3c0048589036a 0x140427b85710026 0x502123c2a30b7a) (w 0x3c1238a8f02ea 0xa342c442478026 0x13dc28081bf0ac2 0x2d9c01e817504d2)))) (q (q (q (w 0xfac123821b044a 0x3c151800907b2 0x19441e83570026 0x60c32b4247837a) (w 0x13e2146c6350cf6 0xc411288f501ee 0x190c3f5862f06af 0x18cc1b0863f0c76)) (q (w 0xe8e0de81830c72 0x1a2c3f583570ce9 0x6f41b086870d06 0xe8c03286790d02) (w 0x287a123c081048e 0x1a6435086230682 0x8141f5824710a2 0x2bfc34e424780ca))) (q (q (w 0x89427c81bc8683 0x185a1abc6750062 0x1bac05a80f7042e 0x5cc01880670106) (w 0x19fc1c280ef0cea 0xd5a07bc1850cee 0x5c40b9813501aa 0x178407b85a900fe)) (q (w 0xd041de8185037a 0x3de1028065048e 0x207a1abc0310ddd 0xe8e2f088811092) (w 0x101c1d5c8c11319 0x2354041803103b6 0x5bc0b98385020e 0x17841098283103e))))))))) (q (q (q (q (q (q (q (q (w 0x2d21e5c3a30ea6 0x1d940de86eb0916 0x35410680310e62 0x5c40b9810711aa) (w 0x3dc2f083cb00fe 0x1941238341077a 0x1941238101040a 0x19640c1867c81ef)) (q (w 0x91c07b8a6f0c6e 0x7c441d406580ca 0x1daa07bc4d90e3a 0x29ac2a083710f02) (w 0x5bc08380f7049e 0x3de0de806501d6 0x816583818715cd 0x91e33a81870c5d))) (q (q (w 0x25434281870c79 0x20140838247044a 0x82c1b881f10dc6 0x6f407b824f040a) (w 0x1dea07bc06514c2 0xe6c2618b590fe2 0x6ac52089f70432 0x133437384f70ac2)) (q (w 0x19407b83e7049e 0x61e0de828903f2 0x10a43c182d703c5 0xd1c075839502de) (w 0x27dc4f381110c36 0x1b8c4f68af915ce 0x133437383bd030e 0x3dc1ec83e7049e)))) (q (q (q (w 0x1334373883b00ca 0xf9c03284d9049e 0x27bc5a5418781ee 0x6f607b818700ca) (w 0x209c42881790c71 0x61c58f81bd14e6 0x20f452e40f781ee 0x6aa0dec065030f)) (q (w 0x16cc44b8371049e 0xf6439783bd06ea 0x2b1c42885d3037a 0x1a620dec0f700ca) (w 0x2400780130616 0x86626c896283e3 0x9dc28681af0401 0x26fc25a415f82be))) (q (q (w 0x57c2e3823b1376 0x12440e081c50a1e 0x37c0ae80950c06 0x15c443f86ef01c2) (w 0x89427b85210ac2 0xcc4199840a82bb 0x1c141bf80170ace 0x1dba0afca7f02da)) (q (w 0x2b343b84247802e 0x4cc09b88208737 0x6a401e89e68797 0xf6441843e7834e) (w 0xfce55a878487db 0x18e410780cd04f5 0xfcc3bf85ef0686 0x29e451f85210f72))))) (q (q (q (q (w 0x69c22182ad0e12 0x1c82066c3e70352 0x213c4b881110c52 0x29cc0d381a90a76) (w 0x1d5c41883bd055a 0x1dec06683ed07ce 0x110c158843f011e 0x1bd2066c0cd07da)) (q (w 0x2c3c3b343ed88fe 0xfce1948441019a 0xb8c18f844709a5 0x2ac216877b1512) (w 0x20441c382a10b4e 0xf241e687b910fe 0x22f4290854d0ace 0x1cd421a843f147e))) (q (q (w 0x3343b386c70f0a 0xfcc53c883d0dbe 0xf2601481a9034e 0x1c84083808f0629) (w 0x1e1c4028a8313da 0x197422182b1087e 0x1c2429087b90fea 0x28fc06687670f0a)) (q (w 0x69c0d4883d0052 0x6a455a8b12862b 0x1fd432e8a7914ee 0x1d9c3c285210f72) (w 0x6a441e8a3f019a 0x20aa1f9c3c9034e 0x200c402831500a2 0xab41f986a113d2)))) (q (q (q (w 0x197439c82b30562 0x1e1429087b90fea 0x20f451f80cd0ece 0x1712156c1a70352) (w 0x5bc4fa807f13fe 0xf440eb880301d6 0xab434082b7040a 0x14843dc87f50cba)) (q (w 0x1d9c3c28029147e 0x69c41e86df019a 0x3361f383c90352 0x20ba0d3c3db0c1d) (w 0x161a09ec13d07b6 0x5fc32941a9861e 0x89425242058d2e 0x1624410842d0a42))) (q (q (w 0x16fc20042ad8b82 0xf143f042b186ee 0x1c3c31687030ce6 0xce415842b38e0a) (w 0x33410982c48563 0x3cc03082c4856f 0x1882030c0cd0006 0x18218ac27b0a32)) (q (w 0x18600180f301fe 0x205c34a801709d1 0x13e4112869681ff 0x205c06a802902d2) (w 0x3fc030812b020e 0x3fe030812b01aa 0xf26066820b0589 0x205c13d89cd01fd)))))) (q (q (q (q (q (w 0x3cc030812b0792 0x33424640618006 0x3cc15b806081ff 0x124c4d440618006) (w 0x1f62079c59f09ee 0x334413412b819a 0xe460668390856f 0x1fda1e4c0cd117d)) (q (w 0x3342e743d1819a 0x46066801087cf 0x1a006c0cd0019 0x3344ae4007819a) (w 0xfde066893287e7 0xf7a1fcc0cd0db5 0x3344a943df819a 0x10d6066861e8817))) (q (q (w 0x2aba21fc0cd1551 0x3345504441819a 0x111606686d08887 0x1bea210c0cd0841) (w 0x3344164447819a 0x12160668a3c88b7 0x166a245c0cd12ed 0x3342d1448d819a)) (q (w 0x125606689928927 0x235a24bc0cd12dd 0x33450f44a5819a 0x130e0668aea895f) (w 0x1fea266c0cd1289 0x33443144e7819a 0x1406066892889eb 0x99a28bc0cd0dd9)))) (q (q (q (w 0x33403b4267819a 0x146606689b880ef 0xd822aec0cd100d 0x33459e4361819a) (w 0x55e06681568aef 0x90a0ecc0cd03b1 0x3341624243819a 0x3360668a24858b)) (q (w 0xabc154848b07ed 0x158456542af854a 0x9ec31b81c709ee 0xc43b5820f042e) (w 0x2dc53143f78e3a 0x20c4eb881f0afb 0x16840338085010e 0x1c74018876b06ea))) (q (q (w 0x166e4dd80288b27 0x148440a88cf035a 0x168e382871d0062 0x48c09c836f0ea5) (w 0x26e083803d0136 0x168c1b7c5930ed9 0xdba04dc09b07ee 0x15f44eb436f87ee)) (q (w 0x83c1ba876d0b42 0x20c40f836f007a 0x1dac0338085010e 0x1f6a042c09b02e2) (w 0x26e38280290de2 0x1dc43b6833d0ed1 0x1a242ee809b0b9a 0x1c1442e824f03c2))))) (q (q (q (q (w 0x2161078a9d010a 0x26e31b806f13ad 0xbfc07d8b6f01f9 0x82c12789d2867b) (w 0xa5c25e856c86df 0x83c3724295852a 0x6d404684528adb 0xa5c148820f0dca)) (q (w 0xa242b6457d8e76 0x17cc3a5456d8afa 0x23414b82910e76 0xa5c1488578811b) (w 0x123422384268afb 0x1c439883290c62 0xa4419387a7063e 0x15f2038c28f0526))) (q (q (w 0x1c439d859d0a2a 0xa2038c56d0e86 0x1d2c038874f052a 0x232038c6e50512) (w 0x1c5c2b687430062 0x12842ec873e8063 0xc9c18f81ad00ce 0x20442eb844d08a6)) (q (w 0xa44290854d0a2a 0x1cec03882970526 0xf4018856d0e86 0x26f2018c6ff0062) (w 0x4640b2403d87fe 0x21ec25c407180ea 0x2324119408d889a 0x141c3098a448467)))) (q (q (q (w 0x9cc1d842898716 0x19a432586630c16 0xa2601882890ca6 0xa3e4f485e116ad) (w 0xa2433381890c86 0x6fc19683a68513 0xdd420384910b66 0xa408187530e0a)) (q (w 0xf041df84c68523 0x22e41e842938062 0x1dcc07f8644852b 0x1ab459b817f02fa) (w 0x108421242978ea2 0xefe1ec84f4865b 0xdd21ffc95512b1 0x15cc27b444d8ae6))) (q (q (w 0x12862b981e088a7 0xa12263c5730acd 0x9f22b3c07104ee 0x15cc20782850592) (w 0x14f40b1440f8062 0x1bca29ec5730492 0x18fa2b6c24f099a 0x5ec0bc876d030e)) (q (w 0x15f634386a71636 0x141428681b11375 0x155c50c80e10086 0x9e4138879f0afa) (w 0x124428d881504ea 0x8941ba85210aea 0x1df4369809d0026 0x1c9c09986a7020e))))))) (q (q (q (q (q (q (w 0x1e2c09486870276 0xa42b980310e1e 0x1db42bb863e8267 0x1a9c58d817b02f2) (w 0x15cc27c41b18d0e 0x9d62b98a8684e3 0x2ba2118c23d0461 0x2c179822d129e)) (q (w 0x2f61188133017a 0x1e4a118c13304d6 0x93c57442f3885a 0x198c06d84f88aeb) (w 0x15cc38782250d4e 0xb6c012863e8afb 0x3240d889db124a 0xdd428d857d017e))) (q (q (w 0x8c439381330026 0xd4c05e86a70052 0x35427c40bd8ae6 0x1c3c112813302de) (w 0x2f401482310e4e 0x22c0b840bd8ae6 0x140c3808a817f 0x1db2099c00b0026)) (q (w 0x2f41de87e31096 0xdf20d8c83f023e 0xe5440481e305b2 0x1405d80af01ca) (w 0x7d42ba40af907e 0x25c4171879308f2 0x12442d981bf13e6 0x1d74014857306ea)))) (q (q (q (w 0x1443a8727020e 0x20fc08f8687017a 0x2bc3b681b10e1e 0x1e7c1e78250815f) (w 0x23042488559037e 0x182428e85b30052 0x2c0f084f706ea 0x27a43438111015e)) (q (w 0x15cc38780bd0eba 0x2bc1c28726815f 0x3960098442815f 0xe415482dd095d) (w 0x1407283950bd6 0x104420940e58026 0x198c31f817d0e1e 0x15cc05786a701ca))) (q (q (w 0x155a072c01301fe 0x2bc35380e515aa 0x5a2088c573017a 0x18fc01286a7164e) (w 0x2b54343811102f2 0x2f405786a701ca 0xc1c01640258ae6 0x4c0c3800b0882)) (q (w 0x61c3cf86e90f26 0x2b54343875d0026 0x9420880bd01ca 0x191a012c0af0d4e) (w 0x9431f817900de 0x2f407286870eba 0x962b980af0d4e 0xb625783eb084d))))) (q (q (q (q (w 0x159a05ec5730aad 0x802072c0310ae6 0x15cc0ff41118ae6 0x6c62b98202823f) (w 0x5920b1c57302c5 0x15cc12441658ae6 0x7fe2b9824a83c3 0x13a2100c5730499)) (q (w 0x15cc27942038ae6 0x9262b9885a8463 0x184a125c5730a0d 0x15cc290424d8ae6) (w 0xc1e2b9853a8553 0x153a1bac5730a99 0xc400043cf8ae6 0xfae018850e8003))) (q (q (w 0x16d2209c0310a21 0xc415044e98062 0x13ce01885828543 0x163a27bc0311071) (w 0xc428244f98062 0x141e01885088a0b 0x9ea284c5731249 0xc44ba427b8ae6)) (q (w 0x144601889e08a1f 0x19c21fdc57307f5 0x15cc2b545218ae6 0x15362b9858a8a77) (w 0x182a2a7c0311515 0xc454645578ae6 0x15ae2b9889a8acf 0xae22bec5730d99)))) (q (q (q (w 0xc455f42b98062 0x9de01882768b07 0x1222218c5730861 0x15cc2cf44898062) (w 0x163e0188ad88b17 0x142a08ec0310239 0x15cc47a450b8062 0x9be2b9826e8b27)) (q (w 0x181227dc57309f5 0x15cc308459d8ae6 0x168e2b989068b3f 0x1f7a281c5730a05) (w 0x15cc1bc45a98ae6 0x16d62b9899a86f3 0x14fa04fc031013d 0xc4130453f8ae6))) (q (q (w 0x7f62b981fc84c3 0x32a084c0310211 0x15cc32740cb8ae6 0xb2e01882ca8b7b) (w 0x19922dfc5731381 0x15cc25b45c58ae6 0x173e2b986d8896f 0xa1a2e9c5730cdd)) (q (w 0xc435442878ae6 0xe662b983988bfb 0x101a180c0310601 0xc416344078ae6) (w 0x15cc41b42c78ae6 0xc42b9803e8bff 0xf862b983e0807f 0xd6220bc573082d)))))) (q (q (q (q (q (w 0x15cc05a43598ae6 0x15cc35e40b58062 0x2ce2b980b28c0b 0x3e2056c5730159) (w 0x15cc16d40f98ae6 0x98e2b9826285b7 0x72a305c5731459 0xa120e5c0310ae6)) (q (w 0xc406b42858062 0x7762b981dc81af 0x9f202dc57300b5 0x15cc1d8427d8ae6) (w 0x15cc11143b18062 0x876018821c8447 0x1b52270c57309c1 0x15cc079460f8ae6))) (q (q (w 0xc562b9831481e7 0x5421f6c57307d9 0x15cc0eb41518ae6 0xab62b982ac83af) (w 0x1b1a308c5730e91 0x15cc37a46138ae6 0x11b62b9846c8c2f 0x91a30dc5731151)) (q (w 0x15cc0ae42478ae6 0xc419e415d8062 0x1c62b980708063 0xa42144c5730511) (w 0x15c40ff42918ae6 0x86c138433d88a6 0x187e0ad8ada8ae7 0x182087c15b021d)))) (q (q (q (w 0x187c1a040618016 0x10fe0b3843e8683 0xb2a30fc0cd1015 0x127c170417b82f6) (w 0x2e0058b2c8597 0x18ba170c56108a5 0x17fc455863d0f02 0x9ec226851b02ca)) (q (w 0x18a60c9827a8bff 0x89c315c50509ed 0x144225fc1e1097e 0x261c235863183d2) (w 0x1f4c1ba463985ce 0x41c16d46479236 0x641e0809e8c9f 0x3ec20c841d059e))) (q (q (w 0x15bc298880f01fa 0x23340f0853d0082 0xc2020c0db02fe 0x106420e80190232) (w 0x203c07e8163080a 0x36c0bf85310a36 0xf0425884fe8033 0x1414150822b0232)) (q (w 0x31c294852b0ac6 0xb5400d80a106c6 0x8e40bf80fd01f6 0xb3425f850a8037) (w 0x107408c801f0782 0x170c0b184050832 0x6c29785330a72 0x1fd426b81ff0472))))) (q (q (q (q (w 0x10400c86010ade 0x661c5817f01b6 0xbc200dc5050a19 0x10341bd8215049e) (w 0x18fc0c086a68063 0x27e08384908083 0x2ca050c7b90551 0x6d42c540b38662)) (q (w 0x6fc35a827b0233 0x1244014422b8b12 0x41c09188230473 0xb360df86b50d5e) (w 0xb341158175067d 0x83411542cd80ce 0xbc62c3806f0c66 0x662166c199059a))) (q (q (w 0x4f436242f185e2 0x41c11c86b4827b 0xd8e41081bf0d8a 0xa74178840592f2) (w 0xb360cc82cd0536 0x66414d829d0809 0xd8e1b1819885e3 0xa74362812f0079)) (q (w 0x10345b682a5054e 0x3541bf837c807b 0xf940f882030462 0x103401e882f077a) (w 0x161c1668299053a 0x664115836305e2 0x5941068b1e807b 0x1ccc0d386c5020e)))) (q (q (q (w 0xa74226851b007a 0xd8c1788587059a 0x183a01ec1990456 0x2db42e082e7037e) (w 0xf4360822b0332 0x41c103817083e3 0xa414cc1bf0922 0x8ac0f886b51042)) (q (w 0x161c08d8238854f 0x7c441086b5054e 0x7c60df803d0d82 0x1141a483870c55) (w 0x26cc20c841b05f2 0x16cc40781651232 0x153211cc3c50a36 0x1684195832305f6))) (q (q (w 0x1ec1d242a7889a 0x122425342cd82ca 0x1ec15e832685e3 0x1eec2ef832485f3) (w 0x2f407282cc85f7 0xb24282828481cb 0xe8418f83230042 0x38a08ac071022a)) (q (w 0xf0c06540e38a0e 0x146c19780e4850b 0x1bca072c44d0b66 0x29dc1b742cd8986) (w 0x1aaa18fc20d0416 0x92a193c66702fe 0x92414b806510fa 0x5fc19384e50052)))))))) (q (q (q (q (q (q (q (w 0x20741e186c082ff 0x27a45698a950bc2 0xc9e032886e852f 0x190c421838b0495) (w 0x20741c5824886c7 0xd8c2f08a95051e 0x5fc0c489e9064e 0x194275417f8052)) (q (w 0x924125868d0976 0xa40bf8a050d16 0x28bc268417f830a 0x57400b418582e6) (w 0x10341c4837a82bb 0x21e452c418982fe 0xd4334428f82fe 0x114c1d885dd0ac2))) (q (q (w 0x81410b86630942 0xa414782350312 0x192c1bd86490cce 0x29ba01ac40d02fe) (w 0xa22080c40d0202 0x118a0c4c49f092a 0x9ec1c381110b5e 0x83c11a824909a6)) (q (w 0x7b40c4866304a2 0x2c5425e8557050a 0x196c33383270cd2 0x12842fb86570c96) (w 0xd3c00b84530ac2 0xb7c0c28067081a 0xa401a817f0202 0x4060408658806b)))) (q (q (q (w 0x2a0bfc9e90e8d 0x5c4141804d0d92 0x15c42cd404d82de 0x21c13d89c308a6) (w 0x48438e881f07ba 0x5fc4f480170246 0x13601a804d006a 0xe1446a864d103d)) (q (w 0xa420c2c5e104a6 0x40c0148603028e 0x18dc1d181850e3a 0x5c026867d0306) (w 0xa52026c0350202 0x1432081c48d088e 0x71425a8505087a 0x51e0c882250382))) (q (q (w 0x61639582490e59 0x7040e287ef028d 0x4440d981af030a 0xdfc2b0887f023e) (w 0x114c15482350052 0x84c04c80110852 0x19c009809d0206 0x114a04cc33f0282)) (q (w 0xa42c4809d873a 0x51e00b88490796 0x71406e80d90a09 0x1514014849106ae) (w 0x27a4411818b031a 0x41c0a38099028a 0x56c01a8101002e 0x2662f08091009a))))) (q (q (q (q (w 0x20840a3c3570051 0x2640b780d501de 0x9a204cc5e1002e 0x17841c281f90456) (w 0x61411e8434830b 0x1c9204cc0990426 0x1cb42ee837716e2 0xa41ab84a10e4e)) (q (w 0x35401d83290686 0x4d402b804f135a 0x2204326810302e6 0x3c02c807f152a) (w 0xee02680170132 0x15e31781830ce9 0x15c02cc0d5028d 0x5c090805102e6))) (q (q (w 0x1fe01d80350202 0x19c0fc8b710629 0x1fc0b8805500a6 0x18fc0c1868680ab) (w 0x7e424f87cc80ff 0xc442f740998076 0x4861c983d107f2 0xcfc04589030be9)) (q (w 0xfcc09088830aba 0xd4080809900fe 0x15401d81f9009a 0x18cc0c1867880ab) (w 0xd408080550133 0x3541ab40558076 0x1c6402c88888243 0xc9c124875080b3)))) (q (q (q (w 0x1641bf894d0052 0x1660268017054a 0x7e41e882af0f99 0xfa41f387cc830b) (w 0x1640c284250852 0xec0fc804d00aa 0x19140c1868c80ab 0x6260fc87cc830b)) (q (w 0x2cd4138418b8076 0x2ca40b880d500a6 0x5c0fc8003026a 0x2fe2fa80be8007) (w 0xac1be837f0491 0x5ae0fc808b02d6 0x3c400a81831535 0x24140c2816b02e6))) (q (q (w 0xe140fc80bf0246 0x2641b083f30052 0x62c00180bf0246 0xec0fc80350202) (w 0x190a001c04d00aa 0x40404cc68b0306 0xe001803b006a 0x22c029841f0015)) (q (w 0xc4c281231292 0xe02a803b03f2 0xc13d817500b1 0x269c0d182508017) (w 0xd6201dca3113d2 0x264107807f03ae 0x15c0148065030a 0x9ec0ba800b0076)))))) (q (q (q (q (q (w 0xef401a81010006 0xd62029c04d084a 0x1fc014828d0c0e 0x109c1078185019a) (w 0x2640ba8057005a 0xd408080170076 0xc13d800b00a6 0x263c0294055809a)) (q (w 0xdfc42c824a80af 0x18f40c1868480b3 0x614103857d08f2 0xc3403f805700b2) (w 0xca419d83f90256 0xe3c1e8809900aa 0xd4080803b00a6 0x2c001827b009a))) (q (q (w 0xe001827b041a 0x2e34c817d0c65 0x12bc19485a90c75 0x18fc120864305ca) (w 0x82c0be820f160e 0x188c01a81010016 0x1ae2026c003041a 0x29c401483ef0142)) (q (w 0x274c353824105ca 0x188c026820b041e 0xc37c8003041a 0xd5c4588718809b) (w 0x6ac01481f101b6 0x2400780130d32 0x270c0ff405381fe 0x1a7406d84530ae2)))) (q (q (q (w 0x40413d80530202 0xc01a80170426 0x6d419e4053809a 0x5c0bb80db0d06) (w 0x9ec02980350202 0x214445c4055809a 0x15e34c839307a2 0x15c21284f110a1)) (q (w 0x14c1a0805500af 0xa5421240538006 0x121440987cc80ab 0xd4080800b0916) (w 0x134029837b0c46 0x2d2435540598006 0x124283859080cb 0x164c22f81b3057e))) (q (q (w 0x7fc05383250646 0x5a4313863f03c2 0x16842cf817d01b6 0x1fe2298571089a) (w 0x1fc35385930d45 0xdfc1948065139a 0x164212842707e6 0x9ec029837b0016)) (q (w 0xd40808003009a 0xe642c44003802e 0x1840ff808903e2 0x15c41be80d501da) (w 0xb742f5845306ca 0x10a424b848b05ae 0x2e1ca842507b6 0x6ac27d82150e89))))) (q (q (q (q (w 0x93c25e8b710e82 0x1d343a8802903e2 0x2400780130536 0x10941de83ef0016) (w 0xd64343400b872a 0x15b431740358d1a 0x5e4321864503ae 0x75c2b68696809b)) (q (w 0xd402686ab0d5a 0xe5421281bd077a 0x13600b80030016 0x140416183c90c29) (w 0x21444418215058a 0x1341f3836713de 0x10a400b800b163e 0xa40018395084a))) (q (q (w 0x12f40eb85e4809b 0x12842fb80350bb6 0x16cc2d684530a3a 0x83413d4053889a) (w 0x1292029c05300b3 0x147c04780530426 0xef444185771182 0xa42148343084a)) (q (w 0x2dc43a04053872a 0x1d140f884bd09f6 0x4c14d874d0ea2 0x6f40298009001e) (w 0x10a41a18425077a 0xc1ca804d0052 0x93c10981aa80cb 0xc02680650886)))) (q (q (q (w 0x9ec04e89f6809b 0x29e4222820d0de6 0x5c014824f0426 0xc3c34c40658006) (w 0x1fe004800f0026 0x6a2044c24f0005 0x298400180e700c2 0x1402030c04d00ca)) (q (w 0x28241e4408f83e6 0x2ec008806303b2 0x564027808f0352 0x194530800302aa) (w 0x6a2027c089009a 0x18e530812d0252 0xde1cb80ed006d 0xd4c0d48aa70589))) (q (q (w 0x18c08282d906fa 0xf7c1cb803700c2 0x19403f8a610006 0x90a01bc04f009a) (w 0x54c5b0835503ee 0xf5416c878306fa 0xc01c82ab072e 0x224026806514c2)) (q (w 0xe60308037009e 0xc610a803114d5 0x1c7413d815d0051 0x1a74535852d0416) (w 0xc4c0a986c30eca 0x13c03f81050722 0xc030803914c2 0x18e02680650112))))))) (q (q (q (w 0xc4031824d0081 0x18401c810506fe 0x22402680650006 0x50a01cc04f077a) (w 0xdc0f981530ada 0x1340328a610a02 0x6a201bc0030072 0xc2003c007001a)) (q (w 0x3602680650112 0x1dcc32281810d59 0xe62a7819e8063 0x10542d4857d0f11) (w 0x23042668249149e 0x49c00680410052 0x134032800309b2 0x7bc2668a4e8083))) (q (q (w 0x32400380411182 0x298400684d90112 0xc01b804d00ca 0x1da40368636800f) (w 0x13403280170d3a 0x10602680890a82 0xc7c027cb2316c1 0x33c044800d0082)) (w 0x194003803114c2 0x1e0018037009a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805962143481282566),(1,1245217),(3,1294369),(5,8301746488232354381879),(8,12081004691),(10,657604719695413264),(11,442401),(12,20106601917395090568542511879615119385),(13,247603725516224686323537100806),(18,1080987615492964407),(20,114),(22,139103322112194),(23,123705595158582),(25,102266325909520),(26,1135039057962623004),(28,2535548817784198423388617124937762),(29,873794545648902296),(30,986382336437338246),(31,15052993577442152284185),(37,129660024460957366941220875),(39,9335133481767915602064),(41,76170628544340006903423121),(42,123709823664273),(43,123705662513182),(44,1187886),(45,66499000275189672045895722),(46,15100780598),(52,100953386305342292403920910),(56,1288079523354763275),(59,1085491219952844953),(64,15100739608),(66,128657894269024),(68,1482785),(70,7505377983706775189520537713655858),(73,34155438284886498997313550),(74,481917599077490714),(75,87421308977176),(77,100953570727747033158467615),(79,698121168120897578),(84,34458075608697675058839579),(85,111838108835827811588194388),(86,409868250168680467),(87,131952066846832),(88,120408268595339),(89,66196436765371991681392654),(90,3689614557359649243150),(91,128657558593683),(94,17594266632214),(96,129204361617547),(97,1288055334098952214),(98,10183021592041931055122),(101,563016481593196636),(104,54407454853935372958834831),(105,63173790476715710720688274),(107,16617317561419300461217300369379508230),(113,16321753051493542756696070),(114,19109680920556404512414883975111368730),(116,13356496671533005455402),(121,9664061482),(122,119307481538614),(123,9335047882586253582369),(124,563012082338103325),(127,123708078530705),(129,139103321997457),(132,1012721392360838498943123038222),(133,990912328102273181),(135,981886983817388059),(136,166029410222094),(138,3724613747799689189566023328769605180508594203),(140,56628540203050),(142,222846737750257574251306500102),(143,166029410254862),(144,83020845899831),(153,9335065906880971956367),(158,1013430325769355422),(159,981871590655615111),(163,3959873558),(166,981870488727281691),(167,66801010747487710352638086),(168,8043618172533098151950),(171,8302021240797724401821),(175,14563565622),(177,1288047087694594070),(178,1288047087694594062),(179,139103322202307),(182,123709621690422),(186,12550791327),(189,30226724568576032986357789),(191,1008893738242678880),(195,1139534413803233425),(196,131951597060143),(198,80273610948643),(201,25840670990358),(203,7158124910807975280774),(204,873792345753075846),(205,873796743799586950),(206,124804368777350),(207,14905419600110310195234),(208,76171182131329593450250374),(209,873797843311214726),(211,1013430326775996573),(213,13087703212),(216,1360112928808026126),(220,1368198),(229,1193230081073897613502191509241534831472558090),(230,10994736874783114616842),(232,1058470171877408877),(233,7158178969948368552070),(235,4612231017210392829981),(237,837765199746654367),(238,1053962167625842702),(239,8633913992245169733770),(241,7969939305726108442758),(248,94018043199622),(254,17044376600593),(255,170427993604118),(256,1396146124410372118),(257,17594266599438),(258,6862900447730471485473),(268,139100771524753),(270,2535566149850188328264132368547871),(273,4612231017211802509372),(276,11289920813158069854226),(279,1139534415481421978),(280,53332488683552),(281,139102986330258),(284,321026965525019457111936381779941646952060755439140870),(291,131956428439606),(293,8121122904),(302,1414163272303001642),(303,1414163272303001626),(304,145657469609199642671983077534381105168402),(305,37783175028475312430604314),(306,1080987620124197008),(307,102816283836569),(311,138554572218456),(312,3691397142),(314,563003285104230429),(315,14351814606019314769930),(317,1425454),(318,58829979648070),(319,2515266397298923014271456770277404),(321,1008893737839968352),(323,409860003831472142),(325,12987052816778656350240),(329,2515308503280075556285756197109812),(331,76170370132296434296004624),(332,6457130628753515831351),(336,1805998431794724936),(339,53331481591822),(340,420),(342,579412158823240888856177426487),(344,37783101309056312617992209),(345,871582331471207806791682801696),(346,15101141137),(347,1139534415615557826),(348,67797402372312751034157166825516400650),(352,916142128071627735384957280306),(353,13423403142),(355,284758551601791844287768707086),(357,911200039874400415334211051617),(358,1532084),(360,1053944575104409658),(361,128650578780214),(365,25840670990362),(367,716158662616424472),(368,303),(373,100954603745421208274419759),(374,1085496717511073962),(375,1058470171944280203),(376,7464233777429623023058614269575212),(377,8855491060922825105507),(378,14020088508102268911676),(379,1053908291220725859),(380,1504258905356886023),(381,100954161428939082754998286),(384,30225359365397192252907546),(386,1085496717980942545),(387,416),(389,67705601940171652054917151),(394,128655344123918),(397,9335137998015014060236),(400,1504246260973486094),(401,183623811153934),(402,183623811121166),(406,1139534415548522690),(422,1522266157712302098),(424,1058470167917576331),(427,63225878470678),(432,139104395993282),(434,8855450585157671731344),(436,129207784169611),(438,11437499296285878313007),(440,16980467885),(441,65289816381322892860866696),(442,424),(444,8043428966921446613014),(449,11585073224685896048666),(450,12550660243),(454,1532074),(460,765690008891220007),(461,1135030266030391389),(467,1558296054712582170),(468,1558295504352788506),(469,129207247388810),(476,986403780672307293),(479,139103322202306),(485,8080511661237051899962),(487,58830046847058),(491,9335137997462640672942),(496,7584153680),(497,9298240006267967611082),(501,1823976541990764550),(502,4612203994514123972650),(505,132506252443842),(506,463901001343385614),(507,1085496168090648672),(508,121510599205058),(509,58829979648014),(511,1139543212648317146),(512,106390084321065885076029457),(513,1504255606821888014),(515,8634085085595334041626),(516,1504264404458881038),(517,9335110970918752026818),(519,117269752556264099083411545),(520,1013393482733314071),(521,1841990940500246534),(523,76171181784504590567866398),(524,1585320401323098144),(525,1585320401323032608),(527,102816485294234),(528,1139534415347196098),(535,194620672491619),(536,17594266632209),(537,788217355763310608),(543,139103322202265),(544,1013430875457790097),(546,12081004715),(550,428),(552,13208413754460270542886),(553,432),(555,13577312604388663763017),(557,1013431426891710658),(558,13208413748962376736809),(562,9298172442927037055132),(564,16175046861),(566,981847947933999146),(579,87421308977272),(583,106394770266968808303108128),(584,517946396431958042),(585,1139543211977146562),(586,12550660253),(587,1085491218274820249),(588,1080994218401956012),(589,1135037413930541228),(590,1135039063399170220),(592,413),(593,1657386792527921232),(595,202317723697232),(596,202317723664464),(599,123709018439874),(603,63779392602162),(609,1474731),(611,53332220182560),(612,921139219441970303187357696050),(613,1134992874514653275),(614,1400985),(617,206716307144808),(618,6862977012776253407290),(619,206716307046488),(622,107212987293711),(623,1711436585663037500),(624,1139477232688037913),(625,1414190210337841178),(627,1013430325702008986),(628,307039356319764441765379637276),(632,123709555286161),(633,1824012830304206920),(634,1139534415548604610),(635,1747451636638908488),(636,1837523629186318408),(637,563013732679901276),(638,1053945129088679983),(640,11543978119),(641,62128917250080),(642,1751918947952836614),(644,1288047087694594065),(646,14315123789751604543522),(647,15089702383366206349318),(648,17531121683048928624328710),(649,15089887040847405711394),(650,3449191),(651,8892389116998886039746),(652,1466539),(653,3514655),(654,3547451),(655,138554573168849),(656,563012083009781840),(657,3350797),(658,1062978719843836079),(659,106665178554522),(666,131956428898385),(669,517972787932479526),(671,4868357704340248473414348109504538),(673,3547423),(675,86865042857999),(676,114852565094406983399596124),(677,102266662412346),(678,53332488618016),(679,14942425704640249831496),(680,3318099),(681,32438948806682),(684,940939013525403965817992208413),(685,684627416971264024),(686,1085491219952926914),(687,3383355),(688,3547439),(691,15053106169082507141192),(692,1058466873409265803),(693,68727060914193),(696,3547447),(697,12012937238),(698,131952939311216),(699,1013430325701976209),(700,13208332681418425950255),(704,80273610948709),(705,14942074387581001416719),(706,1466514),(708,80273610948710),(709,3154460710),(710,1080944184179867760),(711,15052993577442286829597),(713,66528037625944),(714,1697920285397147670),(715,1585388572453380128),(716,11142315362309506523183),(718,7584153617),(719,8121024600),(720,3514703),(721,563003285641101341),(722,1053900593431257113),(724,66528037625936),(727,56628540203022),(728,32989308600346),(729,3514715),(730,1288047087694561297),(732,80273610948728),(734,58830449360938),(735,11142842306008380203046),(736,1053922586415644778),(738,9297861653862831292448),(741,12987192454206232166432),(742,9298240005718076661856),(743,72544182955744959366873119),(744,12987588775371487281184),(745,1080947479962943520),(746,5387097863744825712655),(747,3481963),(748,1058448728514674830),(751,1080983763846643793),(752,10671497351),(753,9298240006267967332527),(755,1053962170175938590),(756,12550619282),(758,108203325485551235583762470),(759,132506990543048),(761,13208413754460270772294),(764,1139544862251368620),(765,4464621029226963009561),(766,123323420671525002857349152),(767,579412159856285568130745622554),(769,517946946456313882),(770,53332219731985),(773,68727060914273),(774,8043483010116975058958),(776,8855446063957603205152),(777,563003285842821152),(779,517973337956999210),(780,409860003831472150),(781,11142315338119445266446),(782,1585320401255899168),(783,9335110970919221928130),(784,1360215742808973326),(785,711654513233231905),(788,95659659354134),(792,32945368614000418885812230),(796,7342497225312351914061631659786246),(800,3357573164031870754841),(803,517972787999858726),(806,87421510361227),(807,85215305531423),(810,13577884589031882031134),(821,139103321882781),(822,199027308847139),(840,96217938993297),(856,481918149437284378),(858,80273610948662),(860,13873086537404817219614),(864,981864992377716826),(875,1135030261601239129),(883,16980541613),(884,563008783400542234),(889,12550832298),(891,108207494769468566795665455),(955,79167991635984),(960,4243233054552609906714),(961,995414278193504406),(963,102815008792729),(979,1504264404458881094),(983,123152886472800),(984,123155503693913),(990,8264979067335235330075),(991,3481903),(992,13872496542763753201752),(993,981886980193509403),(994,131948911910951),(998,131953073520784),(1001,3481959),(1008,12987016787981905428497),(1016,1360145915297783822),(1018,1693419988130209817),(1024,107212048482320),(1025,10671562894),(1026,10671571097),(1031,3514721),(1033,132506252411081),(1034,3449143),(1036,1135026963334570077),(1038,1134987379708313724),(1039,1008886590141939808),(1040,837749804301860922),(1042,594245071879327059109264850984),(1044,16980345005),(1047,14765744323),(1056,1504242962169978911),(1058,842260551895662682),(1060,14698143891),(1064,1013431425616298014),(1072,8633787858466026315806),(1075,837756402579324955),(1077,1135030266030686301),(1079,16980344984),(1080,12765561280205473407005),(1081,10551785325185745502233),(1083,139104328958124),(1087,3449203),(1089,15101264077),(1091,15101296841),(1092,14497112214),(1093,119852807610407),(1094,3416427),(1097,9298167939323516395550),(1098,12550840474),(1102,1085496717980950733),(1104,10551947470165694996502),(1105,1134993975368638494),(1110,13651153631026661179442),(1111,8265127720761850642528),(1112,12550840490),(1114,79168461332495),(1120,227),(1121,14020088509751603503133),(1123,129207784136843),(1128,4612194984015730008106),(1134,8855419042361449373723),(1135,12765709907790410276893),(1138,13356005721448725102666),(1145,1585329197751697440),(1147,1657386792527921249),(1148,1585333595798052896),(1149,1693485416991064170),(1153,981886983818403975),(1154,14832787611),(1157,130307229155533),(1159,129207784259659),(1160,131955691233424),(1162,94904624852840169098043423),(1163,1058469622188753101),(1166,995412625906122888),(1167,12987070831177165439005),(1169,10671538315),(1174,1396198905330753591),(1181,130306826453197),(1183,13577366650333239771233),(1184,8670987639222433071242),(1195,1657391190909968464),(1199,1630361895557636173),(1200,837755300987322429),(1208,1558304301117038618),(1212,986403780672577695),(1216,120409073991837),(1217,8670987648018593210506),(1221,12550774954),(1222,1058470171877130378),(1226,12550750355),(1228,11543978038),(1230,16443400372),(1231,96218677100583),(1232,711654512695975969),(1233,13651113095330338922551),(1234,16443138194),(1235,11745353863),(1237,102816082509963),(1238,1135030815786868892),(1242,972892978300444807),(1245,1396179110363324454),(1246,1053963273782313164),(1249,123151745146919),(1252,13651725653608265285682),(1253,9298240006267967209642),(1254,86871082655759),(1255,12987070831177367224352),(1258,6288294709540321106910483858055195),(1259,12323433926726932578318),(1260,102815008792726),(1261,8855274911783164182555),(1263,1080994218401956027),(1268,10671595667),(1269,96217938968711),(1270,96217938993287),(1275,102266662387770),(1277,986407078938722451),(1281,132503232036894),(1283,9298140900131283918875),(1286,8265123232005697019962),(1289,131947905556534),(1292,10551803340134145040398),(1293,837755296222011419),(1305,96217938968721),(1306,114852565094406981922807837),(1312,15235186860),(1314,1135039055613829232),(1316,132501755600926),(1318,139104328958132),(1319,1135039063265132714),(1320,120410617364555),(1321,1396179110363324438),(1323,972892978904481927),(1325,128654941454442),(1330,1053944571010342955),(1332,67707889381477186628796509),(1334,47153494062834282639663137),(1336,8117486221324723585168),(1337,1139534415615557660),(1338,1558330689396105290),(1340,12081004646),(1341,1630433370859986986),(1342,8053448743),(1344,1008893184392421391),(1345,120407194837127),(1346,1053900590612340775),(1354,87421711687819),(1355,117581687070618017579352148),(1357,842260551895662620),(1369,16980345013),(1370,1693419988130340967),(1376,132506252443793),(1377,15100223569),(1379,123708548259985),(1380,120407194837142),(1382,1135026960918650973),(1383,9335119933581074186256),(1385,9298140877039728304144),(1387,13087703215),(1390,76171182131347190468673708),(1392,981886976972283931),(1394,981868287690530839),(1402,837756396002205711),(1403,1139544862251368629),(1404,119858848432218),(1408,837753100084912186),(1411,98967590404112),(1413,106394770366050197517901856),(1417,12080783472),(1424,1080950778497736734),(1429,8043618171440365453455),(1432,120409074057373),(1436,1085497267669663952),(1441,1080966171660525626),(1443,981870487519322139),(1446,1134993977180651535),(1447,12765628834750780629021),(1450,1139531116342124698),(1452,9335137998015013798062),(1453,104580717184511244448808986),(1454,13355960682153648021546),(1458,1504261105521393678),(1461,139102986510516),(1462,129205704024239)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577046 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x200c02885010115 0xc6414800d900a 0x3dc10a83f1009d 0x1c1278031001a) (w 0x1702006c0290006 0x16841fd89d7121e 0x15d4226866b066a 0x19c564820f15f2)) (q (w 0x82c58384451482 0xefc4574037849e 0x6ac01b814114da 0x5d410589ed0022) (w 0x200c02880eb001a 0xc003824f100a 0x442d78588801b 0x28cc2f0821304f6))) (q (q (w 0x3ac00b824f001a 0x2014401805100ce 0x296a006c003000e 0x10cc52785750ad6) (w 0x16bc13d820b041e 0x19c0f8881d0b12 0x293c18a4037802e 0x10626182150416)) (q (w 0x230401b83850022 0x2014401805100ce 0xc003800d0112 0x19c4608040806f) (w 0x130c4c686208083 0x201402880670f0e 0x2304401808704f6 0x1341668902809b)))) (q (q (q (w 0x104280404d900a 0x10640188050272 0xdc02082e10099 0xc003800d0112) (w 0x1e35c86a68007 0xecc14d81570849 0x942c6400d87b6 0x106108827a806f)) (q (w 0x342026c2c30f05 0x2a540b881f1083e 0xe143c3812301e2 0x51c35a404f93b2) (w 0x17844f480d51042 0x7ac02f4051952a 0x714174804b0b62 0x37406c85230826))) (q (q (w 0xfe22682a7007e 0x7941c0861305e1 0x140c19888f30602 0x2c4c08887f1023e) (w 0x114c2b084a10bba 0x16e4226880f11f2 0x2d401f82df049e 0x1ad404881450006)) (q (w 0x27a454a818d0b02 0x20c360827b0bc2 0x5cc083812500ce 0x2a54410805102de) (w 0x13c0bf85e113d2 0xe62628038807f 0x12e47d821514b5 0x1e5c3cc84bd049e))))) (q (q (q (q (w 0x1b9a027c4a10bee 0x93c0258a5b0976 0xa402784a10bee 0x13e03d850e8097) (w 0x14602585a50cc1 0xc281820f0f25 0x12c128405180a2 0x9c405385b080bf)) (q (w 0x136c29581c1018e 0x6ec27482a10072 0x135c16782ff06be 0x3f414584190fea) (w 0x14bc2dd85f701f6 0x1b3c1cf84a10716 0x14413d80030ef2 0x1c3402586610f2e))) (q (q (w 0xa4a01cc05f046a 0x1fd426b82d506ae 0x17dc07e89cf0832 0x1d6c250852f0b76) (w 0x1c3400187790072 0x12c33087970716 0x1a9201cc05f046a 0x1b3c3ad8019092a)) (q (w 0x19843cb870d0ef2 0x6639286850096 0x1c9400c85731661 0x66342870d0072) (w 0x1a9401f86050c79 0x1034342801901b6 0x19843cb838b0e1a 0x13843cc40198096)))) (q (q (q (w 0x1e5c1c580030b46 0x6602586610032 0x2ac4dd8449085d 0x17242c783c104fe) (w 0x67c289855109e6 0x7c010853a8073 0x11c02485bc803f 0x11e105827a8043)) (q (w 0x2f2025c1cf04f5 0xf9433e4051821e 0x1863de875280bf 0x11ea031c5b50c5d) (w 0x196009829b03e2 0x131a036c5030f15 0x63c0d8407f866e 0x5ec38140878322))) (q (q (w 0x1c1c35986fd0ce6 0x160c2b240898e0a 0xbc339408b8452 0xcac1e6841a811f) (w 0x7341f585548123 0xcbc15d83208133 0x171c1f5854f00f6 0xd1c17184b9085e)) (q (w 0x119c1de83b5076e 0x10e421d88f6813b 0x13e41c085fc8143 0x2f2053c09111f2) (w 0x104a027c203009e 0x13e02780e101be 0x13d2055c25b0401 0x1d4a05ac3d902ce)))))) (q (q (q (q (q (w 0x1bc20140bb880e 0x2fe19885a880df 0x191a063c33112ad 0x95c16040c9933e) (w 0x12f406584df077a 0x45447940cd820e 0x2d5433e40cf8662 0xf6402f40d1845e)) (q (w 0x36657a827a80bf 0x39206ec53f0eb9 0x177c46e86d30efa 0x16dc15383d281cb) (w 0x1c6c309872c81cf 0x2b4038850481db 0xb9c28d840f057a 0x1134263827d0a9a))) (q (q (w 0x1adc3918b430e4a 0xf8c1db40718e3e 0x3ee171884081ef 0x1b72073c35d01cd) (w 0x6440ca86cf11a2 0x1c5427882b681fb 0x3fa080c8b5084a 0x41632083790e5e)) (q (w 0x47e21284f108b5 0xb6a093ca19116a 0x1bf402e8673021a 0x228410686348253) (w 0x4b6042827a8257 0x22d20a0c03304f5 0x16543fa4143841a 0x1d8432b8763097a)))) (q (q (q (w 0x12da0aacae502a7 0x221c1a241578976 0x93c2a54159884e 0x5a610b862e82bb) (w 0x5ae109824f13ed 0x1c3c53288d10e29 0x1daa0bbc2d30e1a 0x8743c840198032)) (q (w 0x27540c781b50eea 0x71c0bb82250f02 0x114c2b082a9102a 0x5e61f284ec82ef) (w 0x185c50c847d0ce6 0x71c0ad870b0a8e 0x23cc03e80e682f7 0x1f140da804f00da))) (q (q (w 0x43408b818f1386 0x5ec112878113aa 0x146c2af85bb038e 0x15841548815089a) (w 0x640bb84d908a6 0xfac2bf404f873e 0x1cc05182210502 0x245435884e300f2)) (q (w 0x54430b81450c32 0x1acc044870315c2 0x14740e3815b0e16 0x2752036c00308a6) (w 0x8943c089151116 0x1364001804f00da 0x20542b0851d02ee 0x640e382a908a6))))) (q (q (q (q (w 0xeda027c27b0052 0x1b61f2817914f6 0x12e417a83470771 0x239412d825905c6) (w 0x41c38582d307da 0x182438780190052 0x2234154887f0942 0x13a039c715060e)) (q (w 0x1cc0b280798286 0xa2039c44d0a36 0xd1c12d84bb096e 0xf945aa806d09d6) (w 0x2234083810d0ce6 0x35c118407d860e 0x11427680e3077a 0x11c423e82fd0146))) (q (q (w 0x1acc38386170aa6 0x59400e8307111a 0x11605e844d0a36 0x29411d84590035) (w 0x97c25c84b5011a 0x1474154887f0a2a 0x32200dc0d508a6 0x88412a826108b2)) (q (w 0x7240e1801b0146 0xb4c0af8045037e 0x19c35987070e16 0x113428d8165003a) (w 0x1cc03e8029017a 0x1c3c02780850032 0x56c03c8150808b 0x3343c74045808a)))) (q (q (q (w 0x1284304879108fe 0xd32039c2a910fe 0x1e625c84b506b6 0x143c2d58073085a) (w 0x46c154887f01c2 0x294c07e82250226 0x8944e482a9102a 0x6401482a910fe)) (q (w 0x159c4794073808a 0x1d5425085bb00fb 0x80c035812a8113 0x115c044850f01c2) (w 0x237450386bf08fe 0x6408d80730f86 0x12842ee804f010a 0x1ae022844d0a36))) (q (q (w 0x1e3c25e846109a5 0x1dd43c882730a1a 0x169c03c842d0f16 0x6440e485050002) (w 0x180c112849103ca 0x12842fb839f0052 0x1e3a039c2a910fe 0xf0c27d8029097a)) (q (w 0x2263ac87910f16 0xdfc22e839b0461 0x10f411d801b0a1a 0x7940e484b504ee) (w 0x180c1128491085a 0x384154887f0a2a 0x104c03e401b817a 0x3f400d802880fb))))))) (q (q (q (q (q (q (w 0xa200dc0850032 0x1e7c3ae861301ca 0x38403980890036 0x6403580bd01be) (w 0x6e022804f010a 0xedc184820b0931 0x219c035c3e502f2 0xed2039c10702b6)) (q (w 0x10b425c83470b2e 0x21fc25085bb044a 0x22608380290552 0x1cc044806b13b5) (w 0x1d82035c10702b6 0xef427584bb156a 0x237410686350fc2 0x16ec08d806b0f86))) (q (q (w 0x29e2035c4a10bee 0x1ce32f824f0416 0x1324140823900f1 0x8ec2bd85f10b4e) (w 0x12d413b8001087a 0x10b40f281910392 0x21fc30182250922 0x38406f844d0552)) (q (w 0x36c0398029017a 0x6c26c806b017a 0x13c0428019008a 0x27447940018006) (w 0x44c08b8107044a 0x16ec3c586cb0eea 0x21fc22685a10942 0x55a00dc7910552)))) (q (q (q (w 0x2d54022c4eb068e 0xa4112801b07ca 0x1c2c0ad8867020e 0x6e00087690f86) (w 0x131c02d84db0dad 0x8342e98535077a 0x8940df825d099a 0x82c4e584530a3a)) (q (w 0x552027c0011182 0x410589cb099a 0x13e08d804f1182 0x1ec3d382c900f9) (w 0x3dc17182470812 0x1acc3878ae10e2a 0x16ec2d0804f0e0e 0x4460855f089a))) (q (q (w 0xa40898117020e 0x93c4ce84ea809f 0x1a2c33383e516aa 0x43408380db018e) (w 0x205452984a10bba 0xb8c037405b8552 0x5e410683b7159e 0x56c02d89db07ca)) (q (w 0x11342d0801b08ce 0x6e000804f020e 0xb8c19c88b50645 0xf9410683b70c5a) (w 0x41c00d870f0ce6 0x13c22685a1021a 0xef45598af88037 0x237410686350fc2))))) (q (q (q (q (w 0x16ec08d820b0036 0x6e014804f0942 0x3dc171820d0135 0x342027c76d020e) (w 0x894027805f008a 0x43438281071182 0x184014844d0b42 0x26200dc0010036)) (q (w 0x37c0c8804303ca 0x11600e86030922 0x1c2c38780c70e25 0x177428d8165008a) (w 0x119c2af844d017a 0xa400d800103f2 0x5940228028809f 0x1c1422680bd0a36))) (q (q (w 0x40fc8467009e 0x16bc217401b8036 0x143c2e485ab00f2 0x44c022c161010e) (w 0x114c2b0887f08ce 0x40c980e1073e 0x6c13d82a9044a 0x600d827b05b6)) (q (w 0x9ec08d888b1375 0x13e16d82a9102a 0xa400d827b0002 0x151c03488f28003) (w 0x9ec0ad810715c2 0x17e1c3807e80b7 0x16ec2d0805b05b5 0x1c3c13d855f089a)))) (q (q (q (w 0x6000801b0e0a 0x6e0da80ab07e9 0x83c000c0030001 0x874036879080b7) (w 0x222c0da877510ce 0x41c08d89d5031e 0x71c0ad8781044a 0x114c2b082a9102a)) (q (w 0x9ec0148307111a 0x56c2a3861a80c3 0x35c071406984f6 0x1c540c985fd00d7) (w 0x2b84287867300da 0x41c08681170226 0x157c2dd86b30e0e 0x71c385861705fa))) (q (q (w 0x6dc16d8307111a 0x114c2de856100d2 0x1c2c13d81c705a6 0x584310406980c2) (w 0x146c06184530ac2 0x592036c27b089a 0x146c05182370116 0x113404a86b1017a)) (q (w 0x184359806900da 0x18600c805b04f6 0x46c11280e10089 0x1584154887f0226) (w 0x9ec233862908a6 0x18402d827b05b6 0x3ec23940458052 0x334287847d0046)))))) (q (q (q (q (q (w 0x2b840c98713014e 0x18242dd86b30e0e 0x23045ac87150abe 0xaa443f844d0b42) (w 0xa413d82db04f6 0x184000805b008a 0x9ec54085ae8047 0x1c143b4815b041e)) (q (w 0x600180010046 0x114c13d85610b31 0xc94164858e8047 0x2d0c30888f3023a) (w 0x16ec38e871f00e2 0x1c9c22685a10942 0x37c070841302c2 0x1c9416880210dfa))) (q (q (w 0x89c31840458d6e 0xb8c25c85bd08d6 0xef41da83b7068e 0x1bf403888f30e36) (w 0x21fc25085bb0e3a 0x1c9c183888d0552 0x1c94101801f05a2 0x8402280010e46)) (q (w 0x7e4000872505a2 0xca00fc029020e 0x400f80218862 0x1c942f6872a803f) (w 0x1bf40da82a90a2a 0x7c13d80290e46 0x81200fc0010e4e 0x604317815b02d6)))) (q (q (q (w 0x7e000871d003e 0x16ba022c20f04f5 0x1bf4391815b15ea 0x7e00f80450002) (w 0x59202dc1610b5d 0x1c8c0ad805b15ea 0x437e844d0a36 0x12420982b880c3)) (q (w 0x102415380cf06ba 0x1c7c0b0861111e6 0x119c38e87230d6e 0x12842dd8727003e) (w 0x38422685a10a36 0x8400086fd01be 0x7e030827b0002 0x2bd4010c5b50281))) (q (q (w 0x146c0ad801f0406 0x83c0018001089a 0x9ec02d82da803f 0x1bf4391801f0093) (w 0x7c06c405b8002 0x40ad805b0406 0x57420840018006 0x1c8c02480010dfa)) (q (w 0x64c010401f8dfa 0x7e226851b003e 0xb7416b89fb06e5 0x10a44418911068a) (w 0x10442bb83950016 0x8606a800102b6 0x5b401781270ce5 0x40ad813d0042))))) (q (q (q (q (w 0x440694049803e 0x16e12783ef056e 0x354444820b15ba 0x10441ca88830852) (w 0x184027827a80c3 0x42088395084a 0x146c02488c1003e 0x1564080404f889a)) (q (w 0xbc38186730c1a 0x124027870102da 0x182428d85b30a3a 0x42af844d08a6) (w 0x23a024c029003e 0x405e810d06ae 0x12600f80490052 0x4f4460889d0ab9))) (q (q (w 0x13e0ad80010092 0x10a2019c5b50065 0x1044030c395060a 0x13c460806080d3) (w 0x142030c0010092 0x1a40308081020a 0x12402788c10002 0xf1c1314051803e)) (q (w 0x2b84339871504f2 0x7c028802f0e06 0x13c46083ff0002 0x3c032401f8092) (w 0x7c014402f8012 0xbe14f802e803f 0x1261bf811f0c5d 0x7a027c10709cd)))) (q (q (q (w 0x84019401f8006 0xce226851b0dfa 0x174010804f0179 0x840a3404f8002) (w 0x50c50c40518066 0xcc02780510ce6 0xce001844d0a36 0xcc13d80210325)) (q (w 0xcc13d80010252 0xf6c1f940218006 0x592019c0010042 0x64c4e684111436) (w 0x56c10b820f04f6 0x113428d802100ee 0x188a027c0330002 0x1dc019804f042e))) (q (q (w 0x86000815b0042 0x2019c3950821 0x2c208404f81fe 0x2e000805d02b6) (w 0x13c005837900c5 0xc226851b0042 0x10440c380528017 0x43c000815b017a)) (q (w 0x152027c0210016 0x11342d98971077a 0x4027870d0e06 0x84005810f003e) (w 0xff4105805a809f 0x109421488831222 0xa420880330bfe 0x7c00080bd01aa)))))))) (q (q (q (q (q (q (q (w 0x13c010800b021e 0x1442e7870280a3 0x2c010801f009e 0x13e10b801f8006) (w 0x24740a7802706f9 0x204c249846506ce 0x3540198411084a 0x7c005810f017a)) (q (w 0x2e02780010042 0x1bf438188b5050d 0xc010804f0016 0x19e41ed83b28017) (w 0x41c08d810d0e5e 0x222200fc29b053a 0x2f4010c0d50066 0x1c040018719003e))) (q (q (w 0x5ba000c0010016 0x2e3c08107125a 0x7e0e381190d45 0x1ddc3e284010f21) (w 0x71c2c54027836a 0x13e1078b588067 0x1a9c59085a90d55 0x146000869d0d46)) (q (w 0x2d0c029c5a90e55 0x14d202dc7230e4e 0x1862e9854d0d22 0x18e24389eb0b71) (w 0x27ac2c480c70b19 0x12842ee838b012e 0x17840cb406580c6 0x19426385350106)))) (q (q (q (w 0x19646082ef1092 0x1e3c0f484cf0071 0x129c04986030706 0x41c03380f307c2) (w 0x1a0c0b781730c76 0x162454180f10bc2 0x114c28e85711092 0x28419882a910fe)) (q (w 0x23cc1ae84a10bba 0x15a4281844d101e 0x6d40d788f3077a 0x63c032827b0f8a) (w 0x203c2b8805b1376 0x144233844d08a6 0x27ac457403989b2 0x9ec13880d502de))) (q (q (w 0x114c2b889bb1386 0x14401c871d044a 0x21244d381a08073 0x196460805b85de) (w 0xbaa034c03900a2 0x178401a853504ea 0x25040d082e31506 0x212413d844d0b42)) (q (w 0x16241b6882080db 0xe4460806c80df 0x174a034c05100d2 0x4dc2b48805077a) (w 0x9ea034c05100d2 0x23044dd89c300b6 0x1a438e84530ae2 0x192201cc0510072))))) (q (q (q (q (w 0x1aac45187f51492 0x1a7402dc55f0bee 0x230402780010d2e 0xdfc1d789b480d3) (w 0x17842e2816f02e6 0x25040378a8301e2 0x15c4424820f04f6 0x13e460804f08a6)) (q (w 0x2304027813706a1 0x270c022404f80d2 0x1c7422985711376 0x5ba01cc039009e) (w 0x27a40778a0d013e 0x26340df81f100c2 0x13e46080c1134e 0x1a626181a503b5))) (q (q (w 0xeaa036cb010c21 0x13c037c06906d2 0x1b02027c0511182 0x27a4199881d0c26) (w 0xeaa038c819052e 0xe4027407380d2 0x1de5a180ec809f 0x26340b781bf013d)) (q (w 0x270c13d80c10506 0x114c2b888c11376 0x3044d3881e80f3 0x13c03c871c80fb) (w 0x1a5a027c03900a2 0x1ba028c00100b6 0xffc02888c1041e 0x1f413d40519182)))) (q (q (q (w 0x26ec33e89c313d2 0x16cc2b8851d0ab2 0x157c22684530c12 0x1a7438e87530ee6) (w 0x23041ff800100a2 0xf2a01cc039009e 0x1532027c16f13d6 0x132a028cb211126)) (q (w 0x123c0a985d1007e 0x144a02dc0d501d6 0x23dc27c84c10902 0x11744af84b506ba) (w 0x140c479845500be 0x1a9c355822510c2 0x1a7c34786970d46 0x12842ee844d101e))) (q (q (w 0x2234154887f0a2a 0x13c13d406f860e 0x1b42f680eb036a 0x13e39187270e56) (w 0x2dac2ad837f03c5 0x68c1a385fb0a06 0x269c15685890b1a 0x2c40308063077a)) (q (w 0x15c4027800b04f6 0x1bc154851508a6 0x2dc00080390032 0x401c801900de) (w 0x2d94033880280c3 0x1b638d8b4300da 0xbec254844b0eb1 0x6b40ef806716ca)))))) (q (q (q (q (q (w 0x177422685a10662 0x2bc2c640798942 0x403789a700f2 0x1e4090892280f3) (w 0x1b400589bb04f6 0x114c2b8844d0b42 0x184000801900de 0x115449f40618072)) (q (w 0x269c031881d0b12 0x1b4005827a80db 0x12842ee84530ae2 0x1ec400d878080db) (w 0x201406a827b00ce 0x4dc49180b102e2 0x8944e4850300da 0x114c2b88849009e))) (q (q (w 0x1bc154887f0a2a 0x1b200dc0010032 0x248c4798071000a 0x1dc112805b1392) (w 0x403780610036 0x21fc226880f0032 0xca00dc0390552 0x1c74042827b1386)) (q (w 0x6e01c801b0032 0x434b801f0089 0x269c1e5401f8032 0x13da027c84909aa) (w 0xd74267895f152e 0xaa443f84c70a9a 0x5a202dc307111a 0x9ec37b805b0666)))) (q (q (q (w 0xaa428a839f009e 0x203c47c82d10e3e 0x85c018404f889a 0x15340768b01077a) (w 0x1882018c3f7098e 0x9ec2bc80310632 0x158400c804f041e 0xfdc154851508a6)) (q (w 0x1cac1688723003e 0xc400580448063 0x114c2b88019003e 0xa400d8039003f) (w 0xc60da80328037 0xce4028b2b1005 0x284c38785a90e25 0x181201cc70b0e0a))) (q (q (w 0x85c328862d0716 0xe410a87131332 0x129a00dc01b0e0a 0xe619884a10bba) (w 0x29c2027c02f0035 0x8342778ad7048a 0x29a413d847d0416 0x244de800b0072)) (q (w 0xa94009800f053a 0x23cc1de84530ae2 0x1a64226880f0e66 0x13c00c87190002) (w 0x1d4201cc01b0e8a 0x6439980390c16 0xa400d8745009e 0xe4027801e8073))))) (q (q (q (q (w 0x6d4088401f8052 0xd1c52885bc8073 0x13e154887f0972 0x157c2ee80570ca9) (w 0x1a9c35184550d2e 0xca02dc0010d56 0x93c33580118022 0x1861b8805b087e)) (q (w 0xf64036c61f0849 0xfbc437406f82ce 0xca40e884a280e3 0x164c1bf84291106) (w 0xdf203bc8c108aa 0x108406a840b05ae 0xb41b28a531222 0x1d1401287270206))) (q (q (w 0x1774229857100ee 0x2632012c06f0942 0x124406a81bf1246 0x1cac0a6835700ef) (w 0x1dc529407980de 0x1e40128723168e 0x230403784530ae2 0xa402d806100e2)) (q (w 0x2a144dd4025803e 0x2e22985710016 0xcc008820b0265 0x93c335824f1006) (w 0x772008c05b016a 0xe6403384a908aa 0x15c402989bb0532 0xce25085dd08a6)))) (q (q (q (w 0x1d743438b4f0f25 0x16cc1de80330e4e 0xb419480b5089a 0xb6196802c8067) (w 0x1d645a389710f11 0xb41de80330e46 0x2d422685b30076 0x1bda008c05b0022)) (q (w 0x1c9c391872b08aa 0x2e15485150016 0xb9c1de887114e5 0x1cbc3a0820d02b2) (w 0x4415182a50e32 0x16c05a800b04f6 0x94014844d0b66 0x27342d74011803e))) (q (q (w 0x12842fb8006804b 0x1f02016c0290002 0x115425e859d0092 0x1c9c39687230e56) (w 0x12bc28f84748067 0x1e444568347122e 0x9ec03481b514fa 0xcc11289bb00ca)) (q (w 0x17dc22985711182 0xb4154887f0942 0xa6c01e847a8093 0x124004800f0026) (w 0x7c00880291182 0x12651a8790807b 0x10a43c182d70689 0xe5440284251106))))))) (q (q (q (q (q (q (w 0x2b0c2cf405381d6 0x177422a84a900b7 0x15643b040618942 0x1d62032c72b0f4a) (w 0x19403087230092 0x834029803b006a 0xb406089a7006e 0x114c28e844d0b66)) (q (w 0x193201bc4a10c12 0x248c07587cd118e 0x2304016803700e6 0x4401e801f0052) (w 0x11dc0fa849c805b 0x4c14d82a503e2 0xb414f8009001e 0x228c4d1402d8022))) (q (q (w 0xde34b86a310c2 0x105c19a80570c49 0x1a8c35586a508aa 0xcd4290403d8d4e) (w 0x115400a881d0b82 0x2c41068063134e 0x2c112827b1392 0x17dc01488490066)) (q (w 0xf4154887f0942 0x49400640158002 0x88c4568961068e 0x1e440148723044a) (w 0x543c5878f0f12 0x401e82a910fe 0x178448281e2801b 0xe544028055056a)))) (q (q (q (w 0x56000803d00a6 0x194137837f04c9 0x83401d89ad006a 0x114c28e844d0b66) (w 0x2c13d84a10c12 0x540068001007a 0x16c290400b8052 0x1cf43a8874108aa)) (q (w 0xb400587450e9a 0xd84005c011003e 0x8c3a0400d803e 0x1cf40b3831b041e) (w 0x3414f82a50e32 0x9ea006c00b003e 0x1a8c10b820f004a 0x1572008c00b0002))) (q (q (w 0x56107806905da 0x11a425788c10609 0x7c008801507e6 0xdc01440118016) (w 0x600082a910fe 0x7ec0b980d503fd 0x85c079862100ce 0x15c42b0820f04f6)) (q (w 0x2c008800108a6 0x11ec3a04001801a 0x7c4107827b0062 0x4c14d87190e7a) (w 0x414f8009001e 0x75413d40018016 0x36104827a8017 0x9ea008c9ab04f5))))) (q (q (q (q (w 0x176413d40159306 0x96292827a8047 0xf5a016c5e304f5 0x2db413d403183f2) (w 0xde0e9827a8067 0x7a01dc17504f5 0x854280401f8006 0x5c380801a8093)) (q (w 0xc0004017803e 0x177419484a88003 0x17407a855f0852 0x115400b86fd0052) (w 0x438587130e1e 0x1c541de81d68037 0x1bf407a8493084a 0x5c02e86730e02))) (q (q (w 0x1c4c00d87110002 0x10dc25a40018002 0xbcc3c54017887a 0x7e24188248037) (w 0xe32029c2530001 0x21da02bc0010016 0x17e202dc0010096 0x9a44ca8061934a)) (q (w 0x16e000805b1316 0x23cc18e81090b1d 0x19602b805a80c7 0x11bc1de82e30215) (w 0x1e3c3c8847f0196 0x86c4e4804f085a 0xdd42eb812f1662 0x13e00082a910fe)))) (q (q (q (w 0x1a63c783ed0f49 0x1c5435686dd00c5 0xfb42de85f30876 0x12842dd842d0c2e) (w 0xdd43e984530a86 0x3e43c8406380be 0x422031c06300df 0x29c13a85bd062e)) (q (w 0x1df4353879f0036 0x16ec031870f0da6 0x18e22985430942 0x2682034c0690f39) (w 0x1a4031807180b2 0x64096804f006a 0x173430b404f837e 0x260400040738ed2))) (q (q (w 0x1be05f806e80ef 0x87c4618381003d 0x24447c891f08ba 0x1e7c00d89c9148a) (w 0x16ec037870f0f16 0xdd43e984a10c12 0x1c458582a910fe 0x640968077006a)) (q (w 0x19402784a10b76 0x9b4000401b80ae 0x13e1f686ac803f 0x202bc0730ed5) (w 0x2c0004065845a 0x1be09d80008017 0x2038c12f0001 0x4d400040738272)))))) (q (q (q (q (q (w 0x1e6091800080ef 0x203ec1310001 0x9ac000407f84d2 0x12e02580008103) (w 0x2041c8450001 0x26540004085912a 0x460088000810f 0x2044c0530a21)) (q (w 0x17a4000408b8a4e 0x5600a8000811b 0x2011c0230001 0x2a6c000408f9162) (w 0x24e37980008123 0x204ac4fd0001 0x277c0004025804a 0x2664bc8000812f))) (q (q (w 0x204dc2670001 0xc4000402d805a 0x27602981ca8063 0x2019c0330001) (w 0x69c0004037806e 0x29e10c8000813f 0x201dc03b0001 0x14c31c4001871a)) (q (w 0x29416984b880a7 0xa2051c0df0146 0xbdc3c7401b8036 0x6e022801a814b) (w 0x6c008801500b5 0x152432240ab9182 0xac43c840af95a6 0x2be16580af0eb2)))) (q (q (q (w 0x2c638583ed0e29 0x11fc2748b5d0f21 0x17c23683810606 0x272400b850311e6) (w 0xdd42eb84a10b76 0x5e03482a910fe 0x86c04d8059091d 0x12842dd8063002e)) (q (w 0xc03488c1005a 0x230401680570032 0x7c00d80ab037e 0x231c00a40178052) (w 0x16405780dc80af 0x17e25086090bba 0x17c3ce8acd11e5 0x41c00c805b00a2))) (q (q (w 0x230402b84a10b76 0x1fa00cc01b002e 0xa2028c08700c2 0x8a00cc0030032) (w 0x5942278067035a 0x114c1ba85430fa6 0x41c09680570856 0xc3b687af0ed2)) (q (w 0x6c00b80190d3a 0x15c0088014802f 0x23cc33681148023 0x114c2a183310a06) (w 0x11342d084a10b76 0x177405083750bae 0x230400840158942 0x5e02280168023))))) (q (q (q (q (w 0xb9c21682f900a5 0x24437480828033 0xec00b401b820e 0x2040328444802f) (w 0x232011c04b006e 0x1a92002c023000a 0x1a6a011c6a3009e 0xde35186a516ba)) (q (w 0x1c52002c005003d 0x174386867311be 0x2c4387401f8e06 0x8c353404f8e1a) (w 0x12cc12580a48047 0x24ec485834706fe 0x17e427684bb012e 0x14e154887f07b2))) (q (q (w 0x18fc31e83ed0c75 0x10442bb8057969a 0x146c0b280bd0a12 0x14c0278023089a) (w 0x41c00b80450047 0x2c002804b037e 0x2b1c09f804c809f 0x15c1ca80ff0882)) (q (w 0x146c0b288770a12 0x3a420880d5089a 0x175c01b8107017a 0x12c027804506ea) (w 0x1400b81bf0016 0x12e03680168017 0x12ac25685170845 0x941d6804b005a)))) (q (q (q (w 0x96460801708f6 0x5c1ec823300fd 0xb6002800b00de 0x1c3438a82230e1d) (w 0x21cc062404b8e26 0x79c025814b0292 0x1414044852903ca 0x8d401181910086)) (q (w 0x28c00e8093034a 0x41c00b8165017a 0x113428d84a10a6e 0x2c01282a910fe) (w 0x14038802d006a 0x940168017007a 0x7602280050016 0x44005804700a1))) (q (q (w 0x93c0494023803a 0x5c00f80bd0822 0x16cc0058005020e 0x8c00e8011089a) (w 0x4400b8023007a 0x125c09f401f803a 0x3445a84110372 0x2f40b280670082)) (q (w 0x113428d8107002e 0x2ce419483fa801b 0x11f40f4809d0086 0xef418183490696) (w 0x2d6c43083a908d6 0x1a9434d85e7006e 0x7c006869f0d46 0x11341ba85b30bae))))))))) (q (q (q (q (q (w 0x5c005801d0022 0xc0148005020e 0x146404040058076 0x222c01389c28017) (w 0x2140058092801b 0x25411f8af68017 0xb6c3514011834a 0x5e0058107000a)) (q (w 0x1408c81bf011d 0xb6c34a4017802e 0x2c0838005002e 0x14327800a802f) (w 0x5e00b8a03003b 0x12842fb801d000d 0x214402a4007802e 0x1aaa00bc69d056a))) (q (q (w 0x29c324801709c2 0xdd43df8039139a 0x1c002801d0d46 0x143278694800f) (w 0x1612003c0070016 0x1a005c0310172 0x6fc07940078006 0x760458006802f)) (q (w 0xacc2a6800d0b7d 0x1584226880f10d6 0x1fa006c53508a6 0x1f403b819b0332) (w 0x263200fc007003a 0x144608077002e 0x7c2f0801d00e6 0x445264017800e)))) (q (q (q (w 0x1242e5400b8016 0x2c435800d0176 0x113440785e1002e 0x1cc03c8107000a) (w 0xc00f8007003a 0x6740cc898c8017 0x74039807d00ee 0x6c40e400d800e)) (q (w 0x4603e80770b82 0x1408183610311 0x178400f40178016 0xdac52b401b800e) (w 0x3c4482846907fa 0x7403c807307e6 0x340c4800b000e 0x3600b80050036))) (q (q (w 0x126c3c183f90bdd 0xac0c4821507e6 0x442f080f102e6 0x1400b89ad001a) (w 0x74005807300f2 0x130c0004005800e 0x60148005049e 0xa7400040058012)) (q (w 0x260078000800f 0x2005c0130001 0x1aec000400d8536 0x4639b8000801f) (w 0x1c4399830b0165 0x2c00280070776 0x4e00680010012 0x200bc0591001))))) (q (q (q (q (w 0x16bc380401b805e 0x76000873d09ba 0xcc40098b650e5d 0x1532009c0010e66) (w 0x20bc03883bd0616 0x2c00287330776 0x1c00680010012 0x103c13b806a803f)) (q (w 0x187400a8163015a 0xb9c00185030a9a 0x1d403d801f0e5e 0x146c2d0880f0026) (w 0x16343998331089a 0x7401987410d32 0x240008011001e 0x5a009c00b000a))) (q (q (w 0x27c083867903fa 0x1c00280010776 0x841014015801a 0xa200bc0010006) (w 0x1a6400180ad0032 0xc1c446844d0b42 0x4019874105ce 0x54397801700ea)) (q (w 0x4c38080010d32 0x4e000873d003a 0x11442d783190b51 0xaa428a858d0e9a) (w 0x14000873d036a 0x2435a800b0012 0x4c01d800b000a 0x4c00e80448027)))) (q (q (q (w 0xe9c0548230802b 0x1cf453482c7079e 0xcbc2d98003007e 0x100c4008b650656) (w 0x1cbc173844d0b42 0x6c3a080150132 0x2400780110e66 0x1c000800b000a)) (q (w 0x29a44b84003801a 0x19c0b8810700f2 0x5404c872f0006 0x6c3a0844d0b66) (w 0x400580050012 0x1cf2001c00d000e 0x2400086b50b5e 0x29d2007c0050016))) (q (q (w 0x17545608171077a 0x16cc001800f00ce 0x26439782e7089a 0x4c00d8741002a) (w 0x400580050012 0x4c022800d000e 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  intro h39 h55 h59 h61 h80 h94 h95 h96 h107 h123 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u92 := (R (R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96) u128 128)
  have u88 := (R (R u96 (R (R (R Z1656 u80 80) u94 94) u95 95) 96) u128 128)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u84 := (R u92 (R u88 (R u82 Z1007 82) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have u124 := (R u127 (R u123 (R u107 Z3050 107) 123) 127)
  have u121 := (R u127 (R u123 (R u107 Z3056 107) 123) 127)
  have u115 := (R u127 (R u123 (R u107 Z3061 107) 123) 127)
  have u91 := (R u127 (R u123 (R u107 Z3063 107) 123) 127)
  have good : Claims4 f s2577046 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1154 u24 24) u55 55),(R u63 Z2385 63),Z3863⟩,⟨Z331,(R Z1526 u32 32),Z2757,Z3954⟩,⟨(R u92 Z601 92),(R u34 Z1917 34),(R u63 Z3270 63),(R Z4037 u91 91)⟩,⟨Z786,Z2235,Z3613,(R Z4147 u121 121)⟩⟩,⟨⟨(R u1 Z101 1),Z1242,Z2472,Z3895⟩,⟨(R u1 Z414 1),(R u34 (R Z1729 u2 2) 34),Z2871,Z3974⟩,⟨Z646,(R u39 Z1980 39),Z3368,Z4058⟩,⟨(R u82 Z902 82),Z2285,Z3686,(R (R Z4165 u121 121) u124 124)⟩⟩,⟨⟨(R u1 Z205 1),(R u92 (R u82 Z1328 82) 92),(R u98 (R u82 Z2583 82) 98),(R Z3915 u121 121)⟩,⟨Z460,(R u107 Z1781 107),Z2969,Z3998⟩,⟨Z669,Z2055,Z3465,Z4094⟩,⟨Z1025,Z2331,Z3763,Z1025⟩⟩,⟨⟨Z281,(R Z1471 u61 61),Z2665,Z3935⟩,⟨Z529,(R u98 Z1840 98),(R Z3200 u61 61),(R Z4017 u91 91)⟩,⟨Z735,(R u34 Z2135 34),Z3543,(R Z4131 u124 124)⟩,⟨Z1075,Z2363,Z3828,Z1075⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1181 u95 95) u119 119),(R u63 Z2398 63),Z3873⟩,⟨(R Z348 u103 103),(R u63 Z1571 63),Z2778,(R Z3958 u121 121)⟩,⟨Z619,(R u98 Z1937 98),Z3319,(R Z4043 u91 91)⟩,⟨Z795,Z2241,Z3635,(R Z4153 u115 115)⟩⟩,⟨⟨(R u65 Z125 65),Z1259,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3899⟩,⟨(R u1 Z424 1),(R u98 Z1735 98),(R (R Z2884 u24 24) u55 55),(R Z3978 u121 121)⟩,⟨Z651,Z2011,Z3412,(R Z4062 u121 121)⟩,⟨(R u82 Z914 82),(R Z2302 u61 61),Z3704,(R u82 Z914 82)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1364 u28 28) u59 59),Z2598,Z3919⟩,⟨Z486,(R u34 Z1801 34),Z2991,Z4004⟩,⟨Z692,Z2070,Z3489,(R Z4098 u121 121)⟩,⟨Z1043,Z2341,Z3774,Z1043⟩⟩,⟨⟨Z303,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2707,Z3939⟩,⟨Z543,(R u39 Z1867 39),(R (R (R Z3225 u94 94) u125 125) u128 128),Z4024⟩,⟨Z750,(R u98 Z2151 98),Z3574,(R Z4135 u115 115)⟩,⟨(R u18 Z1083 18),Z2368,Z3832,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u88 Z1218 88),Z2448,Z3879⟩,⟨Z353,(R u34 (R u1 Z1663 1) 34),Z2788,Z3962⟩,⟨Z628,(R u98 Z1948 98),Z3327,(R (R Z4047 u91 91) u121 121)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u107 Z2253 107),Z3644,(R Z4157 u115 115)⟩⟩,⟨⟨Z146,(R (R Z1283 u91 91) u121 121),Z2512,Z3904⟩,⟨(R u65 Z440 65),(R u98 Z1740 98),Z2922,Z3982⟩,⟨Z656,(R u39 Z2019 39),Z3437,Z4085⟩,⟨Z926,(R (R Z2323 u111 111) u125 125),Z3738,Z926⟩⟩,⟨⟨(R u65 Z231 65),(R (R u92 (R (R Z1444 u84 84) u91 91) 92) u124 124),(R (R Z2619 u55 55) u59 59),(R Z3923 u91 91)⟩,⟨(R Z509 u66 66),(R u34 Z1813 34),(R Z3092 u59 59),Z4008⟩,⟨Z715,(R u107 Z2091 107),Z3515,Z4102⟩,⟨Z1058,Z2345,Z3794,Z1058⟩⟩,⟨⟨(R u39 Z310 39),Z1506,(R (R Z2726 u55 55) u61 61),Z3943⟩,⟨(R u107 Z556 107),(R Z1900 u103 103),(R u63 Z3235 63),(R Z4028 u115 115)⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u98 Z2160 98),Z3579,(R Z4139 u124 124)⟩,⟨(R u82 Z1109 82),Z2374,Z3842,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u88 (R Z1231 u84 84) 88),Z2458,Z3883⟩,⟨(R u88 Z389 88),(R u98 (R u65 Z1689 65) 98),Z2802,Z3968⟩,⟨Z633,(R u39 Z1965 39),Z3335,Z4052⟩,⟨(R u82 (R u65 Z862 65) 82),Z2262,Z3680,Z4161⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R u18 Z1297 18),(R u34 (R u18 Z2557 18) 34),Z3911⟩,⟨(R u65 Z449 65),(R u39 Z1752 39),(R (R Z2938 u59 59) u61 61),Z3986⟩,⟨Z660,Z2031,Z3460,Z4090⟩,⟨(R (R (R Z967 u84 84) u91 91) u115 115),(R Z2327 u125 125),Z3756,(R (R (R Z967 u84 84) u91 91) u115 115)⟩⟩,⟨⟨(R u65 Z238 65),Z1455,Z2654,Z3931⟩,⟨Z515,(R u98 Z1829 98),Z3177,(R Z4012 u121 121)⟩,⟨(R (R Z723 u80 80) u94 94),(R u34 Z2119 34),Z3538,(R Z4127 u115 115)⟩,⟨Z1069,Z2358,Z3813,Z1069⟩⟩,⟨⟨Z317,Z1510,(R (R Z2750 u119 119) u125 125),Z3948⟩,⟨Z574,(R u34 Z1906 34),(R u63 Z3265 63),(R Z4032 u124 124)⟩,⟨Z779,(R u123 (R u107 Z2206 107) 123),Z3596,Z4143⟩,⟨Z1129,Z2378,Z3859,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1155 u55 55),(R u63 (R u39 Z2390 39) 63),Z3864⟩,⟨Z334,(R u63 Z1566 63),Z2762,(R Z3955 u115 115)⟩,⟨(R u92 Z607 92),(R u34 Z1922 34),(R u63 Z3272 63),(R Z4040 u91 91)⟩,⟨Z788,Z2236,Z3620,(R Z4148 u121 121)⟩⟩,⟨⟨(R u1 Z103 1),Z1247,(R (R Z2482 u111 111) u128 128),Z3896⟩,⟨(R u1 Z420 1),(R u98 Z1730 98),(R Z2880 u55 55),(R Z3975 u115 115)⟩,⟨Z647,(R (R u39 Z1982 39) u55 55),Z3380,(R Z4059 u115 115)⟩,⟨(R u82 Z903 82),(R Z2297 u61 61),Z3688,(R Z4166 u121 121)⟩⟩,⟨⟨(R u1 Z206 1),(R u92 (R u82 Z1329 82) 92),(R u98 (R u82 Z2586 82) 98),(R Z3916 u124 124)⟩,⟨Z472,(R (R Z1795 u103 103) u115 115),Z2977,Z3999⟩,⟨Z670,Z2057,Z3467,Z4095⟩,⟨Z1032,Z2332,Z3764,Z1032⟩⟩,⟨⟨Z293,(R Z1473 u61 61),Z2670,Z3936⟩,⟨(R Z536 u43 43),Z1852,(R Z3201 u61 61),Z4018⟩,⟨Z747,(R u34 Z2137 34),Z3553,Z4132⟩,⟨Z1076,Z2364,Z3829,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u96 (R u88 Z1210 88) 96),(R u63 (R u39 Z2402 39) 63),Z3874⟩,⟨(R Z349 u103 103),(R u63 Z1572 63),Z2781,(R Z3959 u124 124)⟩,⟨Z620,(R u98 Z1942 98),Z3321,(R (R Z4044 u91 91) u115 115)⟩,⟨(R Z801 u32 32),Z2242,Z3637,(R Z4154 u115 115)⟩⟩,⟨⟨(R u65 Z127 65),Z1260,Z2488,Z3900⟩,⟨(R u1 Z426 1),(R u98 Z1736 98),(R u88 Z2898 88),(R Z3979 u124 124)⟩,⟨Z652,(R u39 Z2013 39),Z3417,(R Z4063 u124 124)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u84 84),Z2309,Z3706,(R (R u82 (R Z916 u66 66) 82) u84 84)⟩⟩,⟨⟨Z218,(R (R Z1366 u28 28) u59 59),Z2604,Z3920⟩,⟨Z491,(R u34 Z1810 34),(R (R Z3013 u121 121) u124 124),(R Z4005 u115 115)⟩,⟨Z695,Z2083,Z3493,(R Z4099 u124 124)⟩,⟨Z1044,Z2342,Z3784,Z1044⟩⟩,⟨⟨Z305,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R Z2721 u55 55) u61 61),Z3940⟩,⟨(R u107 Z545 107),Z1877,(R (R (R Z3226 u94 94) u125 125) u128 128),Z4025⟩,⟨Z761,(R u98 Z2154 98),Z3575,Z4136⟩,⟨(R u18 Z1093 18),Z2369,Z3833,(R u18 Z1093 18)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 (R u88 Z1222 88) 96),Z2450,Z3880⟩,⟨(R Z378 u24 24),(R u34 (R u1 Z1666 1) 34),Z2793,Z3963⟩,⟨Z630,(R u98 Z1949 98),Z3328,(R (R Z4048 u91 91) u124 124)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u107 Z2254 107),Z3651,Z4158⟩⟩,⟨⟨Z159,(R (R Z1285 u91 91) u121 121),(R (R Z2538 u115 115) u121 121),Z3905⟩,⟨(R u65 Z443 65),(R u98 Z1742 98),(R (R Z2933 u59 59) u61 61),(R Z3983 u91 91)⟩,⟨Z657,(R u39 Z2020 39),Z3439,Z4086⟩,⟨Z934,(R Z2324 u111 111),Z3739,Z934⟩⟩,⟨⟨(R u65 Z232 65),Z1447,(R (R Z2620 u55 55) u59 59),Z3924⟩,⟨(R Z510 u66 66),(R u34 Z1814 34),(R (R Z3093 u28 28) u59 59),Z4009⟩,⟨(R (R Z718 u80 80) u94 94),(R u107 Z2103 107),Z3521,Z4124⟩,⟨Z1063,Z2354,Z3801,Z1063⟩⟩,⟨⟨Z314,Z1507,(R (R Z2747 u119 119) u125 125),(R Z3944 u91 91)⟩,⟨(R Z559 u91 91),(R Z1901 u103 103),(R u63 Z3236 63),Z4029⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u98 Z2161 98),Z3589,Z4140⟩,⟨(R u88 (R u82 Z1114 82) 88),Z2375,Z3848,(R u88 (R u82 Z1114 82) 88)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1235,Z2459,Z3884⟩,⟨(R Z401 u80 80),(R u98 (R u65 Z1692 65) 98),Z2804,Z3971⟩,⟨Z634,(R u39 Z1969 39),Z3337,Z4055⟩,⟨(R u82 (R u65 Z864 65) 82),Z2267,Z3682,(R Z4162 u121 121)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R u18 Z1306 18),(R u34 (R u18 Z2560 18) 34),(R Z3912 u115 115)⟩,⟨(R u65 Z450 65),(R u39 Z1753 39),Z2965,Z3990⟩,⟨Z663,Z2051,Z3462,(R Z4091 u115 115)⟩,⟨(R u18 Z986 18),(R (R Z2328 u111 111) u125 125),Z3758,(R u18 Z986 18)⟩⟩,⟨⟨(R u65 Z239 65),Z1464,Z2655,Z3932⟩,⟨Z518,(R u98 Z1836 98),Z3196,(R Z4014 u124 124)⟩,⟨Z724,(R u34 Z2125 34),Z3539,Z4128⟩,⟨Z1070,Z2359,Z3823,Z1070⟩⟩,⟨⟨(R u39 Z318 39),Z1519,(R (R Z2752 u119 119) u125 125),Z3951⟩,⟨(R Z588 u28 28),(R u34 Z1910 34),(R u63 Z3266 63),Z4033⟩,⟨Z781,(R u123 (R u107 Z2212 107) 123),Z3598,Z4144⟩,⟨Z1141,Z2379,Z3860,Z1141⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u88 Z1156 88),(R u63 Z2392 63),Z3866⟩,⟨Z340,(R u63 Z1568 63),Z2767,Z3956⟩,⟨(R Z613 u80 80),(R u98 Z1932 98),Z3317,(R Z4041 u91 91)⟩,⟨Z790,Z2239,Z3632,(R Z4150 u124 124)⟩⟩,⟨⟨(R u65 Z115 65),Z1248,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3897⟩,⟨(R u1 Z421 1),(R u98 Z1731 98),(R (R Z2881 u24 24) u55 55),Z3976⟩,⟨Z648,(R (R u39 Z1983 39) u55 55),Z3397,Z4060⟩,⟨(R u82 Z910 82),(R Z2299 u61 61),Z3697,(R Z4167 u124 124)⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1334 82),(R u98 (R u82 Z2587 82) 98),Z3917⟩,⟨(R Z483 u2 2),Z1799,Z2978,Z4000⟩,⟨Z671,(R Z2060 u103 103),Z3469,Z4096⟩,⟨Z1037,Z2333,Z3765,Z1037⟩⟩,⟨⟨(R Z296 u66 66),Z1490,(R (R (R Z2697 u84 84) u115 115) u124 124),(R Z3937 u121 121)⟩,⟨Z539,(R u39 Z1854 39),Z3220,Z4020⟩,⟨Z748,(R u98 Z2145 98),Z3560,Z4133⟩,⟨(R u18 Z1081 18),Z2365,Z3830,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u96 (R u88 Z1216 88) 96),Z2435,Z3875⟩,⟨(R Z350 u103 103),(R u63 Z1573 63),Z2782,Z3960⟩,⟨Z621,(R u98 Z1943 98),Z3323,(R Z4045 u91 91)⟩,⟨Z830,Z2243,Z3639,(R (R Z4155 u115 115) u121 121)⟩⟩,⟨⟨(R u65 Z128 65),Z1267,Z2499,(R Z3901 u91 91)⟩,⟨(R u65 Z434 65),(R u98 Z1737 98),(R u88 Z2901 88),Z3980⟩,⟨Z653,(R u39 Z2014 39),Z3424,Z4064⟩,⟨Z917,Z2311,Z3733,Z917⟩⟩,⟨⟨(R u65 Z221 65),(R Z1367 u59 59),(R (R Z2615 u55 55) u59 59),Z3921⟩,⟨Z497,(R u34 Z1811 34),(R (R Z3015 u121 121) u124 124),(R Z4006 u115 115)⟩,⟨Z704,(R Z2086 u43 43),Z3495,(R Z4100 u124 124)⟩,⟨Z1046,Z2343,Z3787,Z1046⟩⟩,⟨⟨Z308,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R Z2722 u55 55) u61 61),Z3941⟩,⟨(R u107 Z547 107),Z1886,(R (R (R Z3227 u94 94) u125 125) u128 128),Z4026⟩,⟨(R (R Z771 u80 80) u95 95),(R u98 Z2157 98),Z3577,Z4137⟩,⟨(R u18 Z1094 18),Z2370,Z3835,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u96 (R u88 Z1223 88) 96),Z2453,Z3881⟩,⟨(R u88 Z382 88),(R u34 (R u1 Z1668 1) 34),Z2794,(R Z3964 u91 91)⟩,⟨Z631,(R u39 Z1959 39),Z3331,(R Z4049 u91 91)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u107 Z2256 107),Z3665,(R Z4159 u121 121)⟩⟩,⟨⟨Z174,Z1288,Z2541,Z3908⟩,⟨(R u65 Z446 65),(R u98 (R Z1745 u66 66) 98),(R (R Z2934 u59 59) u61 61),(R Z3984 u91 91)⟩,⟨Z658,(R u39 Z2021 39),Z3445,Z4088⟩,⟨Z935,(R (R Z2325 u111 111) u125 125),Z3745,Z935⟩⟩,⟨⟨(R u65 Z233 65),Z1452,Z2652,Z3927⟩,⟨Z512,(R u34 Z1815 34),(R (R Z3094 u28 28) u59 59),Z4010⟩,⟨(R (R Z720 u80 80) u94 94),(R Z2115 u121 121),Z3524,Z4125⟩,⟨Z1064,Z2356,Z3803,Z1064⟩⟩,⟨⟨(R u39 Z315 39),Z1508,(R (R Z2748 u119 119) u125 125),Z3945⟩,⟨Z565,Z1903,(R u63 Z3246 63),Z4030⟩,⟨(R (R Z776 u95 95) u111 111),(R u123 (R u107 Z2199 107) 123),Z3591,(R Z4141 u115 115)⟩,⟨(R u88 (R u82 Z1115 82) 88),Z2376,Z3854,(R u88 (R u82 Z1115 82) 88)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1236,Z2460,Z3885⟩,⟨Z406,(R u98 (R u65 Z1694 65) 98),Z2805,Z3972⟩,⟨Z643,(R u39 Z1971 39),Z3339,Z4056⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z2275 u124 124),Z3683,(R Z4163 u124 124)⟩⟩,⟨⟨(R (R Z193 u66 66) u84 84),(R u92 (R u82 Z1316 82) 92),(R u34 (R u18 Z2561 18) 34),Z3913⟩,⟨(R u65 Z452 65),(R u39 Z1765 39),Z2966,Z3992⟩,⟨Z665,Z2052,Z3463,(R Z4092 u115 115)⟩,⟨(R (R Z995 u24 24) u28 28),Z2329,Z3760,(R (R Z995 u24 24) u28 28)⟩⟩,⟨⟨Z244,(R Z1469 u61 61),Z2656,Z3933⟩,⟨Z520,(R u98 Z1838 98),(R Z3198 u61 61),Z4015⟩,⟨Z725,(R u34 Z2128 34),Z3540,Z4129⟩,⟨Z1072,Z2361,Z3826,Z1072⟩⟩,⟨⟨(R u39 Z320 39),Z1520,Z2753,Z3952⟩,⟨(R Z590 u28 28),(R u34 Z1911 34),(R u63 Z3267 63),(R Z4034 u91 91)⟩,⟨Z782,(R (R u107 Z2218 107) u111 111),Z3602,Z4145⟩,⟨(R (R Z1151 u24 24) u55 55),Z2380,Z3861,(R (R Z1151 u24 24) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u88 Z1158 88),(R u63 (R u39 Z2396 39) 63),Z3868⟩,⟨Z343,(R u63 Z1569 63),Z2768,Z3957⟩,⟨Z618,(R u98 Z1936 98),Z3318,(R Z4042 u91 91)⟩,⟨Z792,Z2240,Z3633,Z4152⟩⟩,⟨⟨(R u65 Z118 65),Z1251,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3898⟩,⟨(R u1 Z423 1),(R u98 Z1732 98),(R (R Z2883 u24 24) u55 55),Z3977⟩,⟨Z650,(R (R u39 Z1984 39) u55 55),Z3399,Z4061⟩,⟨(R u82 Z912 82),(R Z2300 u61 61),Z3703,(R u82 Z912 82)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1363 u28 28) u59 59),Z2597,Z3918⟩,⟨(R Z484 u2 2),(R u34 Z1800 34),Z2990,Z4003⟩,⟨Z687,Z2064,Z3488,(R Z4097 u121 121)⟩,⟨Z1038,Z2339,Z3773,Z1038⟩⟩,⟨⟨Z300,(R (R Z1494 u94 94) u95 95),Z2700,(R Z3938 u124 124)⟩,⟨(R u107 Z542 107),(R u39 Z1866 39),(R (R Z3224 u125 125) u128 128),Z4021⟩,⟨Z749,(R u98 Z2148 98),Z3572,Z4134⟩,⟨(R u18 Z1082 18),Z2367,Z3831,(R u18 Z1082 18)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u96 (R u88 Z1217 88) 96),Z2446,Z3877⟩,⟨(R Z351 u103 103),Z1659,Z2787,Z3961⟩,⟨Z622,(R u98 Z1944 98),Z3325,(R Z4046 u91 91)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u107 Z2250 107),Z3641,(R (R Z4156 u115 115) u124 124)⟩⟩,⟨⟨Z139,(R Z1282 u91 91),Z2511,Z3902⟩,⟨(R u65 Z437 65),(R u98 Z1739 98),(R (R Z2906 u119 119) u128 128),Z3981⟩,⟨Z654,(R u39 Z2016 39),Z3432,Z4084⟩,⟨Z922,Z2320,Z3735,Z922⟩⟩,⟨⟨(R u65 Z225 65),(R u96 (R u92 Z1432 92) 96),(R (R Z2616 u55 55) u59 59),Z3922⟩,⟨Z498,(R u34 Z1812 34),Z3085,Z4007⟩,⟨Z706,(R Z2088 u43 43),Z3496,Z4101⟩,⟨Z1051,Z2344,Z3789,Z1051⟩⟩,⟨⟨(R u39 Z309 39),(R (R Z1499 u95 95) u125 125),(R (R Z2724 u55 55) u61 61),Z3942⟩,⟨(R u107 Z551 107),Z1898,(R (R Z3229 u94 94) u128 128),Z4027⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u98 Z2158 98),Z3578,(R Z4138 u121 121)⟩,⟨(R u88 (R u82 Z1103 82) 88),Z2371,Z3837,(R u88 (R u82 Z1103 82) 88)⟩⟩⟩,⟨⟨⟨Z88,(R u96 (R u88 Z1228 88) 96),Z2456,Z3882⟩,⟨Z386,(R u34 (R u1 Z1669 1) 34),Z2799,Z3965⟩,⟨Z632,(R u39 Z1962 39),Z3333,Z4051⟩,⟨(R u82 (R u65 Z859 65) 82),(R u107 Z2258 107),Z3670,(R Z4160 u124 124)⟩⟩,⟨⟨Z176,(R u18 Z1293 18),(R u34 (R u18 Z2551 18) 34),Z3909⟩,⟨(R u65 Z447 65),Z1746,(R (R Z2935 u59 59) u61 61),Z3985⟩,⟨Z659,Z2028,Z3451,Z4089⟩,⟨Z936,(R (R Z2326 u111 111) u125 125),Z3749,Z936⟩⟩,⟨⟨(R u65 Z237 65),Z1453,Z2653,Z3930⟩,⟨Z513,(R u98 Z1826 98),(R (R Z3096 u28 28) u59 59),(R Z4011 u121 121)⟩,⟨(R (R Z721 u80 80) u94 94),Z2117,Z3536,Z4126⟩,⟨Z1065,Z2357,Z3806,Z1065⟩⟩,⟨⟨(R u39 Z316 39),Z1509,(R Z2749 u119 119),Z3947⟩,⟨Z572,Z1905,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R Z4031 u121 121)⟩,⟨Z778,(R u123 (R u107 Z2204 107) 123),Z3593,(R Z4142 u115 115)⟩,⟨(R u82 Z1121 82),Z2377,Z3858,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1239,Z2461,Z3886⟩,⟨(R u1 Z411 1),(R u98 (R u65 Z1695 65) 98),Z2859,Z3973⟩,⟨Z645,(R (R u39 Z1979 39) u55 55),Z3341,Z4057⟩,⟨(R u18 (R Z900 u2 2) 18),Z2276,Z3684,Z4164⟩⟩,⟨⟨Z194,(R u82 Z1323 82),(R u98 (R u82 Z2577 82) 98),Z3914⟩,⟨Z455,(R Z1770 u43 43),Z2968,Z3997⟩,⟨Z666,Z2054,Z3464,Z4093⟩,⟨Z1023,Z2330,Z3762,Z1023⟩⟩,⟨⟨(R Z273 u2 2),(R Z1470 u61 61),Z2664,(R Z3934 u115 115)⟩,⟨Z524,(R u98 Z1839 98),(R Z3199 u61 61),Z4016⟩,⟨Z729,(R u34 Z2134 34),Z3542,(R Z4130 u121 121)⟩,⟨Z1074,Z2362,Z3827,Z1074⟩⟩,⟨⟨Z328,Z1525,Z2755,Z3953⟩,⟨(R u92 Z594 92),(R u34 Z1916 34),(R u63 Z3269 63),(R Z4036 u91 91)⟩,⟨Z784,Z2223,Z3603,Z4146⟩,⟨(R (R Z1153 u24 24) u55 55),Z2381,Z3862,(R (R Z1153 u24 24) u55 55)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
