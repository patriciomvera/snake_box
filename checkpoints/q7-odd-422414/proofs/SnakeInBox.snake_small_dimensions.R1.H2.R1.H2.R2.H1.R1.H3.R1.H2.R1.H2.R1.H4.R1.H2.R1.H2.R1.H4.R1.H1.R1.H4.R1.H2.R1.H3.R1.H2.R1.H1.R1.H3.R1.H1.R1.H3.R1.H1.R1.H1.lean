import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s2546962 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 138553095848026) (lf 155655) (lf 155655)) (lf 11342766215) (lf 15906480269) (lf 3522845)) (node (lf 113809185431687) (lf 35737416622125) (lf 14832804051) (lf 3490139)) (node (lf 48929945346057) (lf 35737953542169) (lf 139103053717661) (lf 15033171992)) (node (lf 720663361889681550) (lf 680003) (lf 1974479) (lf 113261375242286))) (node (node (node (lf 10134610055) (lf 131957099724906) (lf 10134610055) (lf 10134610055)) (lf 58827026571307) (lf 53331750412361) (lf 3162411)) (node (lf 7600842271574514024582) (lf 106114751783081) (lf 53332287348821) (lf 3506539)) (node (lf 50029859659787) (lf 103366643826842) (lf 15101296848) (lf 10469818396)) (node (lf 18143888220177) (lf 118210990497927) (lf 7718199347) (lf 12483084346))) (node (node (lf 11476770955) (lf 8633859947400709554314) (lf 123709085556881) (lf 3326269)) (node (lf 5570453523) (lf 1466419) (lf 120960977617098) (lf 3416479)) (node (lf 120409073901723) (lf 106115557187765) (lf 1974441) (lf 10604036126)) (node (lf 106113677893777) (lf 58829979639883) (lf 205616325640278) (lf 13825065027))) (node (node (lf 918820095555379338) (lf 15906250925) (lf 133605092925651) (lf 3162443)) (node (lf 17044108140563) (lf 4094074931) (lf 68725987057693) (lf 123154966773776)) (node (lf 121506840682637) (lf 9298023808194401697964) (lf 62129722712141) (lf 15033172003)) (node (lf 368675) (lf 1053962173263995018) (lf 3416479) (lf 133054732320846)))) (node (node (node (node (lf 1204359) (lf 131956428636256) (lf 1204359) (lf 1204359)) (lf 3288670247) (lf 1504246261309063238) (lf 3473695)) (node (lf 96217938911371) (lf 62126769446959) (lf 1761367) (lf 3375457)) (node (lf 84628054144109948558278664) (lf 33539064422427) (lf 9298167940976811344028) (lf 16241279000)) (node (lf 87421510402190) (lf 1745097) (lf 1695919) (lf 11677777966))) (node (node (node (lf 13355901063) (lf 138554572243056) (lf 13355901063) (lf 13355901063)) (lf 58827026554891) (lf 62128917192781) (lf 3457327)) (node (lf 6493974569610265067656) (lf 132504104607919) (lf 53332287332377) (lf 3408241)) (node (lf 87421711769739) (lf 35738222026805) (lf 123709823778976) (lf 138548935098396)) (node (lf 53328528777233) (lf 1646665) (lf 133605831098546) (lf 138550948364346))) (node (node (lf 13624270987) (lf 4094009387) (lf 132506252353681) (lf 3440961)) (node (lf 10403111059) (lf 11289920812058490978322) (lf 120410617757850) (lf 3383707)) (node (lf 8043492070650799079562) (lf 103916399665309) (lf 59930564976683) (lf 138549069316126)) (node (lf 864779649745649808) (lf 99740291233316286277107722) (lf 208915598639164) (lf 835651))) (node (node (lf 43432789811215) (lf 1433647) (lf 120410953375891) (lf 3457359)) (node (lf 47830836371463) (lf 11363464596172608782356) (lf 139103322218715) (lf 131951059927056)) (node (lf 8117414157133615939724) (lf 35738222010417) (lf 110016824868412175078228012) (lf 1335398)) (node (lf 1417379) (lf 6241787981) (lf 3383707) (lf 14362124374)))) (node (node (node (node (lf 1335443) (lf 15704342629) (lf 1335443) (lf 1335443)) (lf 11879653543) (lf 14027448519) (lf 3195173)) (node (lf 113810124955783) (lf 62125695672337) (lf 5839151127) (lf 3514795)) (node (lf 17044376608779) (lf 1414163272302936090) (lf 1843297) (lf 95667980976156)) (node (lf 35736342749213) (lf 47834058006599) (lf 202317723697200) (lf 138550143057966))) (node (node (lf 109962438189190) (lf 96218878664843) (lf 123709085573325) (lf 3195187)) (node (lf 7674638256168252850312) (lf 132503030833297) (lf 50033349713947) (lf 3539313)) (node (lf 120407060603027) (lf 33539064504349) (lf 16242204834) (lf 102265185058846)) (node (lf 53330676293657) (lf 1646791) (lf 2072789) (lf 119859653066816))) (node (node (lf 7453250302387237781643) (lf 3288702989) (lf 8855446076609906933904) (lf 3547567)) (node (lf 14161240211) (lf 133603213615283) (lf 68725987057755) (lf 10939924496)) (node (lf 85835946946058649289785356) (lf 139100906021021) (lf 1630362445917274154) (lf 12885426211)) (node (lf 319523) (lf 120410282221707) (lf 139104060407996) (lf 16912449603))) (node (node (lf 25840603750407) (lf 1360113478899384334) (lf 981902380739747986) (lf 3342675)) (node (lf 14429642899) (lf 1548469) (lf 139103053766861) (lf 10603446296)) (node (lf 10551681742394114621454) (lf 1441187618644951072) (lf 130307900154029) (lf 16107462768)) (node (lf 1482925) (lf 14027432139) (lf 3457297) (lf 133055269191766)))) (node (node (node (node (lf 2617434119) (lf 15704342630) (lf 2617434119) (lf 2617434119)) (lf 1450153) (lf 936862535504150670) (lf 3162407)) (node (lf 7600770206283894702214) (lf 62126769446929) (lf 14430126278) (lf 3359079)) (node (lf 50031738724379) (lf 103916399583387) (lf 1585320401323032608) (lf 113260167282716)) (node (lf 53328528793625) (lf 56630151012359) (lf 1974449) (lf 117660227125306))) (node (node (lf 2885902347) (lf 102816082649227) (lf 132506252353743) (lf 3391803)) (node (lf 3422740499) (lf 132504104607889) (lf 1558295504352788506) (lf 3187075)) (node (lf 102815008776339) (lf 68723839311925) (lf 6913024039) (lf 117658348077086)) (node (lf 123705863954589) (lf 1646729) (lf 138554707181748) (lf 128655746220096))) (node (node (lf 112709673787531) (lf 12684992683) (lf 50033618214931) (lf 3293509)) (node (lf 46730922074131) (lf 133603213598867) (lf 68725718605853) (lf 9664225296)) (node (lf 103914654638235) (lf 139101174472877) (lf 15772442795) (lf 14362001443)) (node (lf 1368227) (lf 129206509461643) (lf 3227907) (lf 13825253454))) (node (node (lf 96216999387275) (lf 96218744414351) (lf 5973385299) (lf 3211609)) (node (lf 14429642887) (lf 1458326) (lf 123709890928797) (lf 12885426200)) (node (lf 1288046537603203086) (lf 106115489988768) (lf 1135039063399415980) (lf 16912769148)) (node (lf 56628003266567) (lf 15906513101) (lf 3424537) (lf 14630568026))))) (node (node (node (node (node (lf 155659) (lf 15033213024) (lf 155659) (lf 155659)) (lf 11745419399) (lf 8707854109071898132620) (lf 3359007)) (node (lf 96217938927759) (lf 35737416622121) (lf 1745107) (lf 3539291)) (node (lf 48932092846103) (lf 35737953443865) (lf 139103053652125) (lf 835608)) (node (lf 87971601793174) (lf 811075) (lf 1974447) (lf 117659421818926))) (node (node (node (lf 11208351879) (lf 133056611369066) (lf 11208351879) (lf 11208351879)) (lf 58827831877675) (lf 62128917192783) (lf 3244331)) (node (lf 1187857) (lf 97318524493969) (lf 53332287348809) (lf 3244397)) (node (lf 50031738740763) (lf 103366643761306) (lf 15101296800) (lf 128653330300956)) (node (lf 35736342732825) (lf 118211393151111) (lf 16309313747) (lf 128655343566906))) (node (node (lf 13624254603) (lf 8633913990596238000266) (lf 132505178579089) (lf 3350935)) (node (lf 82814444134824463330082835) (lf 32439150206995) (lf 120960977617050) (lf 3473789)) (node (lf 120409073868947) (lf 106115557187757) (lf 1646761) (lf 128653464518686)) (node (lf 123705863938193) (lf 50033081278475) (lf 2072701) (lf 14362001475))) (node (node (lf 1171471) (lf 12684992653) (lf 118211795902611) (lf 3342667)) (node (lf 17044108140551) (lf 4094107701) (lf 105181121517887267174711324) (lf 9664503824)) (node (lf 121508719763613) (lf 9298010295745849426076) (lf 62129722712109) (lf 15033720928)) (node (lf 434211) (lf 1679437) (lf 3482023) (lf 138552290541646)))) (node (node (node (node (lf 1335431) (lf 133055940280416) (lf 1335431) (lf 1335431)) (lf 3825541159) (lf 1504246261309063182) (lf 3490079)) (node (lf 113810124955787) (lf 62125695688721) (lf 5973401683) (lf 3408225)) (node (lf 84628054252200188107210772) (lf 11584825526706189451290) (lf 9298167940976811278492) (lf 16912449560)) (node (lf 1318945) (lf 1745101) (lf 131957100495022) (lf 128654538260526))) (node (node (node (lf 13356032135) (lf 138554706460786) (lf 13356032135) (lf 13356032135)) (lf 90068884478223274941366282) (lf 53331750395921) (lf 3506479)) (node (lf 7674566190327676371080) (lf 132503030849681) (lf 53332287234073) (lf 3457393)) (node (lf 102815008792731) (lf 35738222026797) (lf 1859683) (lf 10603487262)) (node (lf 53330676293661) (lf 5973352521) (lf 2072819) (lf 12885450816))) (node (node (lf 11476885643) (lf 3020251149) (lf 8855446076609906966728) (lf 3473729)) (node (lf 12013723795) (lf 12550840499) (lf 1810525) (lf 9663873040)) (node (lf 8043618171440365453450) (lf 139100906021045) (lf 58830516477995) (lf 11678277678)) (node (lf 1008894837821505680) (lf 120410416455883) (lf 1711436585126035516) (lf 15704342595))) (node (node (lf 43433863553039) (lf 26941189349391) (lf 133605092909203) (lf 3490127)) (node (lf 10256777027746147745798) (lf 12685058227) (lf 123709890977949) (lf 133050571571216)) (node (lf 8117414155484147122316) (lf 35738221944865) (lf 110016824881924623227781164) (lf 15704342563)) (node (lf 1482915) (lf 7315529805) (lf 3211529) (lf 14362132566)))) (node (node (node (node (lf 89070240874630) (lf 16107044965) (lf 89070240874630) (lf 89070240874630)) (lf 11342766217) (lf 14027448463) (lf 3227941)) (node (lf 113811198697607) (lf 35737416572945) (lf 5839052823) (lf 3539297)) (node (lf 32437673631771) (lf 1414162721943142426) (lf 53332555800657) (lf 102265050841116)) (node (lf 53328528793629) (lf 56630151028807) (lf 1657386792527724592) (lf 105565599039546))) (node (node (lf 1138699) (lf 102815948431499) (lf 114912858316945) (lf 3473717)) (node (lf 7674638256168252833928) (lf 106114751733905) (lf 1558296054712647754) (lf 3252619)) (node (lf 102814874558603) (lf 68723570860085) (lf 827491) (lf 105563719991326)) (node (lf 53330676293649) (lf 13490512009) (lf 2072757) (lf 123158187999296))) (node (node (lf 9887797121270329483274) (lf 7315267629) (lf 1728595) (lf 3178821)) (node (lf 14161436819) (lf 12550824083) (lf 53332555816989) (lf 95667175669776)) (node (lf 85837127663781805736280084) (lf 106115557138589) (lf 1630361895557480490) (lf 12886237248)) (node (lf 352291) (lf 129206375243915) (lf 3162371) (lf 117661569302606))) (node (node (lf 43432789794823) (lf 1360112928808026126) (lf 1089988771796639890) (lf 3359063)) (node (lf 10671546503) (lf 1482901) (lf 121510733389981) (lf 1335320)) (node (lf 1288047087694594070) (lf 106115557105825) (lf 139104396091597) (lf 16241279011)) (node (lf 98967590600866) (lf 14832738507) (lf 3522833) (lf 138552827412566)))) (node (node (node (node (lf 9597689991) (lf 16107044966) (lf 9597689991) (lf 9597689991)) (lf 1384585) (lf 1712209) (lf 3211559)) (node (lf 7600842263877932630150) (lf 106114751783085) (lf 14430126230) (lf 3359083)) (node (lf 32437673615379) (lf 102816351084699) (lf 1585320401054597152) (lf 117658213859356)) (node (lf 35736342749201) (lf 98531217785703672605851654) (lf 1990771) (lf 119859250413626))) (node (node (lf 5033517067) (lf 129205167055019) (lf 123709085573265) (lf 3473723)) (node (lf 5570224147) (lf 8855234388183685070992) (lf 121510733439179) (lf 3219847)) (node (lf 120407194820755) (lf 68723839311917) (lf 6912794663) (lf 119857371365406)) (node (lf 106113677910161) (lf 1663051) (lf 942183) (lf 131954281152576))) (node (node (lf 112710479093899) (lf 15906218155) (lf 63228026183699) (lf 3342661)) (node (lf 46731190542357) (lf 8929061900174174208146) (lf 68725987057749) (lf 113259361976336)) (node (lf 121506840682651) (lf 139101174472861) (lf 1062978719843958954) (lf 14362632278)) (node (lf 1400995) (lf 129207314768011) (lf 3293443) (lf 13825261646))) (node (node (lf 113809185431691) (lf 11745419407) (lf 6241853525) (lf 3359067)) (node (lf 963857191810515078) (lf 11946737814) (lf 139103322218701) (lf 13825064984)) (node (lf 88521357615255) (lf 12953452704) (lf 1080994218401956012) (lf 102266258800686)) (node (lf 10846892702916925472774) (lf 14027432077) (lf 3522841) (lf 128657491050586))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15033221216) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 783718705347707014) (lf 1695823) (lf 3408159)) (node (lf 113810124972175) (lf 62125695688745) (lf 1810645) (lf 3244381)) (node (lf 48932092846101) (lf 1405154423310975000) (lf 9298167940976811344076) (lf 15704342552)) (node (lf 87971601793166) (lf 11953940565911115726914) (lf 1925327) (lf 119858445107246))) (node (node (node (lf 13355835527) (lf 138554169589866) (lf 13355835527) (lf 13355835527)) (lf 32438747488267) (lf 53331750412305) (lf 3359023)) (node (lf 82209907429036952849072140) (lf 132503030849705) (lf 53332287348761) (lf 3309933)) (node (lf 85231410240267290920763402) (lf 102816283967642) (lf 123709823778976) (lf 131951865233436)) (node (lf 53328528777241) (lf 113263121064070) (lf 16309313715) (lf 131953878499386))) (node (node (lf 10403045515) (lf 1417261) (lf 132506252353737) (lf 3375425)) (node (lf 10134659219) (lf 63225878454323) (lf 120960977551514) (lf 3506557)) (node (lf 120409073868939) (lf 106115557187741) (lf 16107765928) (lf 131951999451166)) (node (lf 123708011454621) (lf 99739700883462732043010058) (lf 208915598770268) (lf 14630469699))) (node (node (lf 43431850270727) (lf 15906349229) (lf 133605361361107) (lf 3359055)) (node (lf 47830836387863) (lf 3825639445) (lf 123709890978005) (lf 9664512016)) (node (lf 6936696433977169445004) (lf 9298023808193998979228) (lf 68727060930637) (lf 1335397)) (node (lf 10773348927599370633250) (lf 5436448843) (lf 3514795) (lf 119861129461846)))) (node (node (node (node (lf 1204363) (lf 138553498501216) (lf 1204363) (lf 1204363)) (lf 2751782921) (lf 1504246261309030414) (lf 3522847)) (node (lf 113811198697611) (lf 35737416605713) (lf 5973401671) (lf 3473761)) (node (lf 1269787) (lf 1414163272303001642) (lf 9298154428528259072156) (lf 86871887822876)) (node (lf 18144022470681) (lf 14228750536) (lf 1974385) (lf 131953073193006))) (node (node (lf 9740205152083120300038) (lf 90068884532266470469812234) (lf 62128917192777) (lf 3522863)) (node (lf 7674638247921714299016) (lf 106114751766673) (lf 12691760790363645214744) (lf 3482023)) (node (lf 120407194837147) (lf 35738222026781) (lf 106994141352965631956762658) (lf 10940039198)) (node (lf 35736342700049) (lf 5973286921) (lf 1990869) (lf 113262583201856))) (node (node (lf 13624369291) (lf 7315234859) (lf 8855378520966094717072) (lf 3506497)) (node (lf 14161207443) (lf 12148170899) (lf 53332555817045) (lf 85771570872336)) (node (lf 1286173) (lf 103916399599773) (lf 1630362445917470794) (lf 12482723875)) (node (lf 1008911880453079196) (lf 113813212455051) (lf 16980484317) (lf 16107044931))) (node (node (lf 25840603750411) (lf 1360113478899417126) (lf 133605361344659) (lf 3539279)) (node (lf 10671546515) (lf 1482931) (lf 139103053766869) (lf 138548129792016)) (node (lf 1302559) (lf 1441187618913452064) (lf 139104127639757) (lf 15704809578)) (node (lf 1417385) (lf 5436448781) (lf 3293449) (lf 128657222615126)))) (node (node (node (node (lf 2617319431) (lf 16241279077) (lf 2617319431) (lf 2617319431)) (lf 1384615) (lf 13893198023) (lf 3309861)) (node (lf 113811198828687) (lf 62126769446953) (lf 12617969311018801217558) (lf 3195235)) (node (lf 50029859676187) (lf 103916399648939) (lf 1585320401323098192) (lf 105563585773596)) (node (lf 18144022437905) (lf 56630687948871) (lf 202317723467824) (lf 12482797626))) (node (node (lf 1812062219) (lf 129205167038635) (lf 123709085573321) (lf 3211577)) (node (lf 1812111379) (lf 132504104607913) (lf 1558296054712647706) (lf 3342711)) (node (lf 120407060603019) (lf 68723570860077) (lf 893029) (lf 10603749406)) (node (lf 88521357631633) (lf 1712329) (lf 1745077) (lf 12885729344))) (node (node (lf 86321394720907) (lf 7315365933) (lf 63228026200147) (lf 3195205)) (node (lf 15944596496403) (lf 16308986035) (lf 68725718605909) (lf 102264245534736)) (node (lf 85837127663781805736280076) (lf 139101174472885) (lf 130307900137643) (lf 1335363)) (node (lf 417827) (lf 129207314800843) (lf 3187075) (lf 119860592590926))) (node (node (lf 43433863667727) (lf 97318524510375) (lf 1089990970819895442) (lf 3424599)) (node (lf 118208171532423) (lf 12013854871) (lf 139103053766813) (lf 11677319192)) (node (lf 1288047087694594062) (lf 12953551024) (lf 139104396091565) (lf 16241680498)) (node (lf 1368103) (lf 15906480331) (lf 3424531) (lf 123159932829786)))) (node (node (node (node (lf 11208302727) (lf 16241279078) (lf 11208302727) (lf 11208302727)) (lf 1400875) (lf 53331750412365) (lf 3309863)) (node (lf 7600842271574581174410) (lf 97318524526737) (lf 14430027926) (lf 3391851)) (node (lf 50029859659795) (lf 846779546229620890) (lf 12986944727638820388896) (lf 119857237147676)) (node (lf 53328528793617) (lf 98531217821732469624815622) (lf 7718330451) (lf 123157785346106))) (node (node (lf 9597722763) (lf 129205167022219) (lf 132505178595473) (lf 3506491)) (node (lf 3422773267) (lf 8855301943827497320592) (lf 121510733439131) (lf 3375485)) (node (lf 102815008776331) (lf 68723839311901) (lf 1612345298024710182) (lf 123155906297886)) (node (lf 123705863954577) (lf 50033081294923) (lf 942167) (lf 133053792796736))) (node (node (lf 95118293082253) (lf 12685025453) (lf 102158438002440724053245970) (lf 3162439)) (node (lf 116560313360530) (lf 1482805) (lf 53332555767837) (lf 117657408552976)) (node (lf 121508719730843) (lf 139100905971869) (lf 1941613) (lf 14630469667)) (node (lf 1466531) (lf 981897982156300426) (lf 3326211) (lf 128656685744206))) (node (node (lf 87420906365063) (lf 792729753094504590) (lf 5973385237) (lf 3391835)) (node (lf 31337759301653) (lf 1360022) (lf 123709890863261) (lf 14362001432)) (node (lf 88521357615247) (lf 581699) (lf 1135039063399170220) (lf 105564793733166)) (node (lf 10847144904496058220550) (lf 15906611405) (lf 3244315) (lf 131956025983066))))) (node (node (node (node (node (lf 1138823) (lf 128657893703776) (lf 1138823) (lf 1138823)) (lf 1384489) (lf 44535523139599) (lf 3440927)) (node (lf 113811198713999) (lf 35737416622097) (lf 14832803989) (lf 3318163)) (node (lf 48932092846089) (lf 1531963) (lf 8265136760400524181660) (lf 16107044888)) (node (lf 87971601760398) (lf 1679561) (lf 1925295) (lf 123156980039726))) (node (node (node (lf 11208417415) (lf 133057014022256) (lf 11208417415) (lf 11208417415)) (lf 58827831894059) (lf 62127843434513) (lf 3408175)) (node (lf 82209907429036952849072136) (lf 106114751783057) (lf 48934106505241) (lf 3375473)) (node (lf 87421711769747) (lf 1548349) (lf 15101198496) (lf 133051376877596)) (node (lf 35736342732817) (lf 117661167575174) (lf 16309182643) (lf 133053390143546))) (node (node (lf 11476787339) (lf 3288703019) (lf 123709085524113) (lf 3408193)) (node (lf 14161191059) (lf 63225878437907) (lf 990912328639266970) (lf 3539325)) (node (lf 6862900449933387776138) (lf 139101174472891) (lf 1925227) (lf 133051511095326)) (node (lf 123708011454609) (lf 99740291179273090748661770) (lf 208915598770236) (lf 15033172035))) (node (node (lf 25840603766799) (lf 8707709976289488486540) (lf 133605361377491) (lf 3408207)) (node (lf 47830836371475) (lf 4094074901) (lf 123709890977997) (lf 128652524994576)) (node (lf 8117288054694580748428) (lf 1581121) (lf 110016382146554406048989228) (lf 835619)) (node (lf 1384611) (lf 6241755211) (lf 3547567) (lf 123159664394326)))) (node (node (node (node (lf 1335435) (lf 835685) (lf 1335435) (lf 1335435)) (lf 3825606697) (lf 1504245711217672206) (lf 3178789)) (node (lf 96217938911367) (lf 62126769446957) (lf 5973401623) (lf 3490145)) (node (lf 17044376608787) (lf 1414163272303001626) (lf 9298167940976408625308) (lf 10940022812)) (node (lf 18144022470673) (lf 1630279) (lf 202317723697232) (lf 133052584837166))) (node (node (lf 9740205152083657170950) (lf 102816082665643) (lf 62128917192721) (lf 3162419)) (node (lf 7674638256168252850316) (lf 132504104607917) (lf 1794139) (lf 3506545)) (node (lf 102814874558611) (lf 68723839311931) (lf 15705333922) (lf 95668115193886)) (node (lf 53328528744465) (lf 14027399367) (lf 1990837) (lf 117660629778496))) (node (node (lf 13624500363) (lf 4094042157) (lf 8855446076609906966672) (lf 3522881)) (node (lf 12013756563) (lf 16308936883) (lf 53332555817037) (lf 86871082516496)) (node (lf 51131384569883) (lf 139100906021037) (lf 1630362445917470762) (lf 12483584058)) (node (lf 1008911880453079184) (lf 129207314784459) (lf 16980353213) (lf 16241279043))) (node (node (lf 43432789794827) (lf 1360113478899417102) (lf 1089990970954121427) (lf 3162451)) (node (lf 118208171532435) (lf 12685058197) (lf 121510733455517) (lf 10469212184)) (node (lf 17044242358287) (lf 1441187618913386528) (lf 139104127639725) (lf 16107044899)) (node (lf 1482921) (lf 7315628109) (lf 3293453) (lf 131955757547606)))) (node (node (node (node (lf 2617368583) (lf 16912449637) (lf 2617368583) (lf 2617368583)) (lf 11879653513) (lf 13893165199) (lf 3326245)) (node (lf 6420178585566483398790) (lf 62125695639569) (lf 118211661586583) (lf 3342691)) (node (lf 50029725442067) (lf 103916399648923) (lf 1585320401323098144) (lf 10469531676)) (node (lf 35736342749209) (lf 47834057990151) (lf 1974481) (lf 113262180548666))) (node (node (lf 5033287691) (lf 129204227498123) (lf 114912858284177) (lf 3359035)) (node (lf 1812127763) (lf 132503030800529) (lf 1558296054712582170) (lf 3449251)) (node (lf 120409073885339) (lf 68723570860061) (lf 6913024071) (lf 113260301500446)) (node (lf 106113677910173) (lf 14027399305) (lf 16980287669) (lf 12885737536))) (node (node (lf 95117487743115) (lf 11879686315) (lf 50033483997203) (lf 3227973)) (node (lf 29138736029715) (lf 16308920467) (lf 68725718605901) (lf 105562780467216)) (node (lf 85837127663781805736230924) (lf 106115557073053) (lf 15772442827) (lf 13825761358)) (node (lf 811043) (lf 120410416439435) (lf 3195139) (lf 123159127523406))) (node (node (lf 87420906365067) (lf 11879702695) (lf 1089990970954113170) (lf 3539287)) (node (lf 14429708439) (lf 1458342) (lf 139103322218709) (lf 12482723864)) (node (lf 1288047087694561294) (lf 12953551008) (lf 139104127393965) (lf 16912449571)) (node (lf 56628003282983) (lf 14832771277) (lf 3211543) (lf 14630559834)))) (node (node (node (node (lf 13355786375) (lf 16912449638) (lf 13355786375) (lf 13355786375)) (lf 32438747504683) (lf 62127843434573) (lf 3326247)) (node (lf 7600842271574581174406) (lf 132503030849709) (lf 118211594469526) (lf 3457387)) (node (lf 32437673615371) (lf 103366643826858) (lf 123709890896033) (lf 123155772080156)) (node (lf 53330676293663) (lf 118211393167559) (lf 7718330419) (lf 12483076154))) (node (node (lf 10403029131) (lf 8633913991695816810658) (lf 132506252353741) (lf 3522875)) (node (lf 5570256915) (lf 8855301943827497287824) (lf 121510733373595) (lf 3391869)) (node (lf 120407194820747) (lf 95509714816837451367415836) (lf 1974473) (lf 10604027934)) (node (lf 123708011454623) (lf 58829979623499) (lf 843863) (lf 138551351017536))) (node (node (lf 112710479126669) (lf 11879686285) (lf 120410953392339) (lf 3211591)) (node (lf 1237015) (lf 3825639475) (lf 68725987057741) (lf 119856431841296)) (node (lf 103914654638221) (lf 139100905906333) (lf 68727060930667) (lf 14631067738)) (node (lf 1859747) (lf 1053955576194228362) (lf 3350935) (lf 131955220676686))) (node (node (lf 96216999387271) (lf 1450033) (lf 6241820693) (lf 3473755)) (node (lf 48929945346069) (lf 11946737814) (lf 139103322218653) (lf 14630469656)) (node (lf 88521357582479) (lf 614467) (lf 1974507) (lf 11677491246)) (node (lf 11745435815) (lf 14832738445) (lf 3391773) (lf 133055537627226))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e1a416c4670931 0x1df2417c6e10516 0x1b5a418c28b0532 0x20c641886d30512) (w 0x1a62419c4230811 0x1b2430146998d92 0x191241bc645106b 0x20dc1b748398d92)) (q (w 0x20f609181729077 0x1932327c5e70c9d 0x20fe30583710bca 0x1892420c1230f39) (w 0x67c28d48438d92 0x1fe409187a0908b 0x212641a8688908f 0x1b2431b484b82ee))) (q (q (w 0x206c21786e48c6f 0x1d1421786ce909b 0x189641c8624909f 0xe32428c6c90d4d) (w 0x1832429c433086e 0x1acc351460d8bce 0x15a61c285690cae 0xdc242ac8430d4d)) (q (w 0x1ab430448578512 0xcb439248598c52 0x217606f82f890b7 0x1be242fc5bf0f41) (w 0x6bc28d4861835e 0x48c0ba4863885e 0x99a433c19f10cb 0x23403d803d057e)))) (q (q (q (w 0xf600781f3008e 0x1b82434c22704dd 0x4a435c19f0336 0x61a436c1dd05b2) (w 0x1ae4317486f837a 0x794164860f0c5f 0x21ce07b818890e3 0x127243ac01d0061)) (q (w 0x18dc3224877875e 0xcbc1b6830d10f3 0x18a4138487b833e 0x5dc304887d8bc6) (w 0xdbc41b817690ff 0x1efc1a287a89103 0xd6c1a887929107 0x1b0434548839106))) (q (q (w 0x1d6c00948858d7e 0x1e440448012910f 0x1a4434748898ef2 0x1464446c64d1117) (w 0x19a2448c36f111f 0xad41bd46698d5a 0x225622285269127 0x18ac335c6910cd5)) (q (w 0x22664248518912f 0x226e35f86c10c8d 0x4c609881350025 0x1a2444ec6c90cf5) (w 0x22862f2863c913f 0x1814451c6c10c71 0x22864508680914b 0x1af23afc75f0025))))) (q (q (q (q (w 0x1de400948a7913a 0x1d4e3a980128ef3 0x4a3b1c7630025 0x9741b1474f8e9e) (w 0x196a454c37706f6 0x22ae30b83850bbe 0x13ec27b84350719 0xe32456c5230a4e)) (q (w 0x1312457c4fb09ee 0xdba458c4f10796 0x178c314488d911a 0x21f643e864a8c53) (w 0xc3a459c4310719 0x1adc33a48b58582 0x19ce36486728ceb 0x1ac2301c8510c05))) (q (q (w 0x18b245bc5950bce 0xa6c1bc48b98bce 0x22f6278838c9177 0x1afa45fc6730d11) (w 0x179430546bf8d82 0x182e10a81f28bcb 0x7ca460c08b0309 0x194c1c2475b8eb6)) (q (w 0x7942ef86169187 0xe14172865b0bbf 0x185e044818485cb 0xd0c1ba8257063d) (w 0x7642d7860a918b 0x231e02383248c17 0x1a22464c13d030a 0x5040c448cb9086)))) (q (q (q (w 0x233e234849a919b 0xbfa468c08b0ea5 0x622469c1d903ba 0x235e09e88d58112) (w 0x622468c8d10f59 0xaa41ba48d9812a 0x1476442851c91b7 0x60a46ec87d06dd)) (q (w 0x1b2433248df8276 0x1034471c68911c3 0x239e360867c91cb 0x1034474c6690c11) (w 0x23b6157837891d7 0xbda477c8eb02ed 0xf5c26048f185d6 0xcbc196872891e7))) (q (q (w 0x1e84196872091eb 0x1c4419e879091ef 0x20fe41f817691f3 0x4a47dc74b0025) (w 0x1d5c00948d391a6 0x1c7c08a87f48eaf 0x23fe231849a91fb 0x1fc2102c1d90409)) (q (w 0x1c82480c5bf0b76 0x240e3d087410226 0x24161a082cb063d 0x1654483c5e30d55) (w 0x203426c87f49213 0xfe42be490b8e3e 0x1b26364869a921b 0x243e19b82270621)))))) (q (q (q (q (q (w 0x1a6a488c87d06e1 0x1a6e2a7859110a2 0x130c26483f307bd 0x245644d836c9227) (w 0x245e07a80ef0025 0x174a48cc1b10df9 0x14307891b8d72 0x884114891d83ca)) (q (w 0x247e11382728443 0x2486137862506dd 0x174e2ea85d30009 0x189a2eac6bf0d51) (w 0xc42354c6390d82 0xd8c1ba487990f2 0x7bc492c2b51247 0x179c31f492783da))) (q (q (w 0x14c60ef85308bcf 0x61a31fc6370d79 0x214433249298122 0x1aac2f1864a8ccb) (w 0x13b627688bc8bc7 0x1ab434f46ab8982 0x1544188863b10a3 0x1a76360869c917b)) (q (w 0x178419386390621 0x24ae2f3830c8bc3 0x19ba42ac85504dd 0x1982337c6530d72) (w 0xf1432986618d72 0x10e429043c5870a 0x1e3414386e88873 0x24be1348289125b)))) (q (q (q (w 0x172a496c8311259 0xe7c24e49318abe 0x24d623384c89267 0xe3249bc55f0b25) (w 0x1394290493989ce 0x24f619b87149277 0x23463d6809111a1 0x127a49fc3cb0719)) (q (w 0x89c3c949418746 0x2516298855a9287 0x24e24a3c4810719 0x7b415e493989ca) (w 0x1b0433342bd857e 0x10d445942bf8c72 0x18b645b862c8c73 0x60c459c0cf05f1))) (q (q (w 0x1bcc00948b781da 0x252620884988de7 0x17a62f486bd0b95 0xe14002891b0ca5) (w 0x246e2c3852e8ca7 0xe320f3c1e70025 0x1dc0c24445888a 0x253616a82fe9297)) (q (w 0x253e29383f70a45 0xc8a4a8c2d50649 0x22ac0f249538686 0xdec12e83769157) (w 0x1f9408c871a92ab 0x1b6c143878092af 0x6124acc92d0b02 0xd924adc077037a))))) (q (q (q (q (w 0x145a4aec5cf05e2 0xe2c285488d911a 0x10bc28d45098a12 0x257e34886ae8a17) (w 0x13124b0c4670935 0x130a4b1c4f1079e 0x2b24b2c465090a 0x4a4b3c3f707fe)) (q (w 0x130a4b4c0f101f2 0x51a4b5c4c907e6 0x5ca4b6c0cf062e 0xb542d4496f81ca) (w 0x25ce360860492e3 0x194a4bac8a502e9 0xc421e1c3bd0786 0x44c4b78977914a))) (q (q (w 0x130402683de92f3 0x70c226497b8986 0xe2c1c485210a46 0x25fe0a0832092fb) (w 0x17a625985e90cf5 0xc24c0c55f0a99 0x19f200fc01f0766 0x12dc41e867d92e6)) (q (w 0x10fc22249738246 0xf0408a84b6888b 0x1a7c356867e9307 0x1a7e1e085530966) (w 0x5d44c2c8490a35 0x26260898172930f 0x262e365818f0ddd 0x2cc057801b0061)))) (q (q (q (w 0x263626884b68037 0x263e25a889f0a2d 0x163a347c95f0d1d 0x66437a495f885a) (w 0x264e4c281729323 0x1c424cac4230b1d 0x6640d2872f0252 0x266611e8950932f)) (q (w 0x1e0a4cdc2110409 0x2644397499d8b7e 0x196e32d83849323 0x6224cfc1b10de9) (w 0x226c2e549a18116 0x26962df87889347 0xcdc187863f0b95 0x33c00981450ef6))) (q (q (w 0x4c4388810d0582 0x21240b941318e96 0x269e19b87109093 0x26a624c80290935) (w 0x1e0a4d5c337061d 0xc7c3bd49a5934a 0x26be1938337135b 0x108c41986650b1d)) (q (w 0x26ce15a83749363 0x26a44dac3a50931 0x1e244ce8585136f 0x26ee21185929373) (w 0xbdc17c80270409 0x26fe30582f6937b 0x14624e0c9b90b4e 0x67c25a89c3913e))))))) (q (q (q (q (q (q (w 0xcbc4d649c58246 0x15c44e049ad864e 0xe34230899c8ae3 0x15c63c489b90ae2) (w 0x26724e0c3230ef5 0xfe429049c788ce 0x33417c49c987fa 0x195e32b83849397)) (q (w 0x163c4e6c5d50b89 0x27463448518939f 0x245e3a589171321 0x1df24c8c1230625) (w 0x13f447cc1bf11f2 0x23e24e9c5210a4e 0x274c1fb85230372 0x274e10a854491f3))) (q (q (w 0xe124eac123096d 0x6fc4a746598cb2 0x102c471851893af 0x19be337838493b3) (w 0x1a02472c8e50a35 0x51426446818d22 0x19ee41c867a8d23 0x61a41cc63f0b91)) (q (w 0x26e24edc183008a 0xfc429049dd8b46 0x156c4f0c3f313bf 0x11841c689dd0ae2) (w 0x5d22b8c9b9134a 0xe3c20649dd80d2 0x25a411b89be93c7 0x169c3a5c74b05f2)))) (q (q (q (w 0x15c64dc89a50ae2 0x23ae03488eb02e9 0x14ba43ac21310e9 0x77416d452f83be) (w 0x8fe0ed823e85b7 0x902121c1db0485 0xd9c496424183b6 0x246e0ef891a925b)) (q (w 0xe72115c1d30455 0xdfc1e4439d86fa 0xf1e1bf83c68793 0xb22116c1d30459) (w 0x7440fd42c983aa 0x15ae29a856a83f7 0x11722b3c5350acd 0x7440fe445d8702))) (q (q (w 0xe6e1be839a83fb 0x2562296c1d70a59 0x754438495986ce 0x25a627c897c90e3) (w 0xf0a110c1d30441 0x176c00243c386fe 0x17762ee80048bb7 0x122ebc5d70009)) (q (w 0x17d406140058bb2 0x176630781e48187 0x7922fac61103c9 0x18540f2460f8c26) (w 0xba631982e883cb 0x17021c2c6550709 0x1b042ff45c18d6a 0x17e635b85f88bff))))) (q (q (q (q (w 0x17c2061c6b70185 0x19442f945f18d5a 0x17ee32885fa8be7 0x1972300c6510c01) (w 0x1ae430c46118d72 0x185635c86208c27 0x18c230cc6bb0d29 0x1aec2eb46218d76)) (q (w 0x17d635d85f48baf 0x121c2c6bb0709 0x1acc30740058d66 0x18c635986568c1f) (w 0x17ba2f6c6870bd9 0x1a1c2ed45ef8d0e 0x18ce34386588bb7 0x190230fc6430c3d))) (q (q (w 0x190c2ee46418c86 0x7660ec80128bbb 0x4a0f5c1eb0025 0x76c00941df83be) (w 0x7760ee801283b7 0x4a0f4c1e90025 0x1d9400946438eaa 0x195639680128ca3)) (q (w 0x4a32bc7690025 0x1dc400946598eea 0x1a1e38780128cbb 0x4a34ac76d0025) (w 0x2c0f940138da2 0x3e00781f28017 0x14b2008c01103e5 0x25e20f9c5330706)))) (q (q (q (w 0x228c187452d831a 0x1ace08c89aa8d5b 0x171a35ac5ad0719 0x81235bc30f0c7e) (w 0x2c0ee401d803a 0xcb41b646b9801e 0x12d408c87108d77 0x162a360c4cb09fa)) (q (w 0x1dea21fc43f0862 0x179c35986d185aa 0x16ac3c887850d8e 0x15c429785a90582) (w 0x172419b86d08e1f 0x132c27e87110e1e 0x14bc2d485ab0f22 0x2672368c6b50ae2))) (q (q (w 0x1b442908431136e 0x1722218c6b50f12 0x1b4626584fd134e 0xd92387c04b0481) (w 0xc84397825913ae 0x1c44086811512a2 0xc8402581488e5b 0x172419388f9135e)) (q (w 0x1cb425a889d0d7a 0xc8412c82408e5b 0x3443b2c3250eab 0x114c3c2872d001a) (w 0x13f438884cb0f22 0x1af444e86c08e5b 0x1e14396877b0da2 0x1542360c79108a6)))))) (q (q (q (q (q (w 0x178c2c943098612 0x10fc29046d186de 0x1ad42d785ab0d82 0x10c621885a70ae2) (w 0x130221fc1f505f9 0x1e244e384e713be 0x1812218c6b50862 0x120c2d445718d5a)) (q (w 0x1b0647481748d5b 0x19f425c472d881e 0x1db619d85de8ed3 0x4642e588a7096d) (w 0x194a3b8c33709b2 0x77a3bac3970722 0xdba47cc0f301da 0x260a4bcc32f0bc6))) (q (q (w 0x241c2c9497d89b2 0x14ae29585a8934f 0x5a406282ef01b9 0x902062c18302ce) (w 0x17542e34167808e 0x25d64ba831085df 0x3c008800b11f5 0x1b06360840a9357)) (q (w 0x240a549af80d2 0x1a421386c0938f 0xb04229852a93bf 0x27960ca89de8a57) (w 0x279e16b80ed05f1 0x17424f4c2c105f1 0x3e447d49eb868e 0x84417b49ed81e2)))) (q (q (q (w 0xb543aa895093df 0x119c1f884c08eab 0xde2273c4e70a42 0x17224f8c27f064e) (w 0x116c1e149f38d7e 0x27d645384b48787 0x18124fbc89b0b91 0xf042f449f993e6)) (q (w 0x19f425a45e98abe 0x1e3c2dd878893f7 0x17224ffc43113fb 0xcdc08c89f593ea) (w 0x280e334840e9403 0x28160b9883706d9 0x281e2c786650811 0x2172504c0df0939))) (q (q (w 0x18cc3524a0b8582 0x1f40c345678ace 0x32402688fa8d4b 0x126c4d484c10986) (w 0x280626c8a00941b 0xdec1bb825d0575 0x284635f85c6941f 0x1aca509c55f0b1d)) (q (w 0x285626c85a11072 0x126a50bc10d0985 0x178c2ca4a1988a6 0x136425a4a1b86e2) (w 0x34c4e54a1d822a 0x1534126856a943f 0x22360d5888c8ad7 0xe32337c66f08b9))))) (q (q (q (q (w 0x1262280c5010a06 0x140e259838f08a6 0x127424c80cd08e9 0x288e22984b49443) (w 0xfd41ef4a25821a 0x18c434284e287eb 0x1a1615c837a89c7 0xdc1e44a278382)) (q (w 0x127201bc40d0812 0x119c5064a29871e 0x24d409a850e941b 0x172444285169457) (w 0xe1c1c48a2a945b 0x28ae23389b907b6 0x1312517c1351269 0x131a518c14507b6))) (q (q (w 0xc8a519c14507b6 0x22640b94a35868e 0x28e60998322946f 0x8d41914a3b847a) (w 0x15942c74a3d8686 0x288220fc41f147f 0x2872520c389075e 0x1312521c60511ce)) (q (w 0x3406883df87be 0xbda522c97b08e6 0x23a42054a4785aa 0x27ee4fd81729493) (w 0xe32525c4e10a31 0x8aa277c4f309de 0x1b4a307c60f0c46 0x245c37a8077035e)))) (q (q (q (w 0x1e0c3978183030a 0x19844614a4d8316 0xe8424e4037806e 0x102c33285928743) (w 0x146444285ca8cc3 0x278a527c4e1066e 0x278e0c4849d00c6 0x145626d84a10a29)) (q (w 0x5da528c6630791 0xdb2080c0a70202 0xcbc1b74a53865e 0x15bc1a785d094ab) (w 0x174418c855a94af 0xc661e789630ada 0x3dc24d8a2513c5 0x12641c7883292c7))) (q (q (w 0x12c622984b1144b 0x171252cc2d305fd 0x16e252dc68b0d7e 0x22744b14a5d85e2) (w 0xd7c2e8496391c2 0x27fe1c489fe94bf 0x16e24bcc9790b29 0xf0a530c54503de)) (q (w 0xec424c43c388aa 0x1df24dcc9b908ab 0x9fc0c5899f06f6 0x241c34585950a32) (w 0x25424cfc67f11ce 0x2742531c2d50e96 0x48c3978a4d12c6 0x12d40868a630ef6)))))))) (q (q (q (q (q (q (q (w 0x108c4dc8453133e 0x1344244857f0f1a 0x1e244ce89fd0f22 0x245648a85c892c7) (w 0x119c51589ed0935 0x258c3c289a5141a 0x27f42d589fd0f0e 0x12cc25884b692c7)) (q (w 0x163c35388e1113a 0x13441e084230abe 0xbdc07c82048963 0x14fc4db85a705f2) (w 0x1014258878d0a82 0x26943c8878b13fa 0x258c3c389fd0b56 0x258e1d889b68963))) (q (q (w 0xe324cfc499080a 0x119c4cf49b987ee 0x274606e816a933f 0x2692515c2d50641) (w 0x12c43c289fd133e 0x267e2118a128963 0x284e3c2882d1339 0x148429381c30a19)) (q (w 0xaf43a5826694c7 0x169c0e2816302c2 0x126453185270a1a 0xec42c683870a42) (w 0x12bc2a185af1356 0x12c44ff8431076a 0x157c3c5899d13fa 0x1e243c889cf0aba)))) (q (q (q (w 0x109c53186d282c3 0xe1c4ff84af02c2 0x27f42588431076a 0x10c43c483b11426) (w 0xdd20b0c9fd0962 0xb544de474b8686 0x58429f878c9357 0x58625889fd0862)) (q (w 0x27f421883b50a41 0x16ac0b084cb0962 0x6d40c2416193fa 0x1cbc38884b1810a) (w 0x1c4608681230232 0x265c0428917030d 0x6bc3978a4d0da6 0x1bd4244818b0332))) (q (q (w 0x265e241838c922f 0x23ee040807b11f5 0x177a509c5410409 0x16c41c64a4d8526) (w 0x2996065832094c7 0x1312533c68f0b25 0xe7c5104a6989de 0x72c1bd4a6b8712)) (q (w 0xa3c14a85de94db 0x29c616f887094df 0x29ce3c5855f14b5 0x29d6363860d1079) (w 0x5843c0858514e5 0x2662539c7910f1a 0x3c424d4a77828a 0x29d42e24a7988d6))))) (q (q (q (q (w 0x37c07b877b0e5e 0xbe253ac49b12e2 0x1dec24b8a7b85aa 0x12d41dd87110832) (w 0x23ec53a84530966 0x4c449a471194f2 0x119c1d184150b52 0x22743888785105a)) (q (w 0x10bc36985c50d7a 0x157c48b85190836 0x1e0c2c2878b0a5e 0x29cc3c4878d0b7e) (w 0x1e1c0b087810f22 0x4c64fe85ab13fa 0x4c40b085810f01 0x1b4e235849a8263))) (q (q (w 0xa4e146829310e1 0x5e216cc2d90649 0xfcc4a347118cfa 0x27f42658a0c8ef7) (w 0x4c43c884d10f0a 0x27f42d589a50f0e 0x1e1e34785948263 0x60a3c5c86d0641)) (q (w 0x18e4293491781da 0x16f45358782928f 0x228418849a58b36 0x22042d389ac941b) (w 0x1df63be8063008e 0xeec02789731381 0x37c4f6877d0832 0x1e0c1cf89330932)))) (q (q (q (w 0x149c0c587850b7e 0x18e421885210996 0x58c418872f13fe 0x70c0e281b902b6) (w 0xe1c29385210a1a 0x27fc31c89fd0862 0x16043c687890262 0x1cbe3c881610f02)) (q (w 0x119c3bec39f0931 0x27f4218899d0f0b 0x1e0409887890e5e 0xb0417b472f82c2) (w 0x14844d288ae8f13 0x1e044ff86390f1e 0x1e36098872f02c2 0x1e363c685ab0e5d))) (q (q (w 0x1e343c8c4e90a41 0x4c44ff86390e5e 0x1a82098c1610f02 0x299c28541618cd6) (w 0x6a4516472f885e 0x1e1c28d478189c2 0x267604281868f1b 0x7624d2c1190969)) (q (w 0x12724d6c027019a 0x8e419143a38746 0x27b626585c89383 0x9441f6847d05c9) (w 0x5560aa8153041e 0x76a128c8e10819 0x223c52a42e58096 0x268c52a447d89a2)))))) (q (q (q (q (q (w 0x268e11e8324911f 0x17724fec5e3126d 0xdb24ffc11b023e 0xce42e44a678672) (w 0xa0414185d894e7 0xcbc43c8a5494eb 0x47409085da94fb 0x13f427c838c94ff)) (q (w 0xdb2540c52109fb 0x792541c3290602 0xc8a542c2810506 0xa345264a87826e) (w 0xd442e8428d8cb6 0x6cc143847c949b 0x2a2e06088709513 0x12ca546c3bb081d))) (q (q (w 0x238c2054a8f913e 0x2a4621d852491c7 0x7a549c35306ed 0x7e05580af042e) (w 0x2cc10d83b90035 0x61c012849c8037 0x2a560dd837a8167 0x2a5e19180cf063d)) (q (w 0x24c254cc11502e9 0x18fe19b890f0c7e 0x24c254dc4ed0985 0x9c228ec42f0a3a) (w 0x89c42a462d8c5a 0x21e41b74855926e 0x2a7e1758364953b 0x772550c2f50649)))) (q (q (q (w 0x12044dc4aa38196 0x237a4dcc4c9098a 0x119c2d448df81de 0x2a9e124891c954b) (w 0x27f614c89fd14a9 0x201a554c1b10dfd 0x69c1b74aab8b0a 0xff42be4aad865a)) (q (w 0x1aa6354830c955f 0x1bca558c0ef0305 0x612559c6fd01de 0xb6c17c4ab5827e) (w 0x2ade17e820503de 0x2ae60fc81f71239 0x1b5255dc4e10c7d 0xbbc2c84abd8516))) (q (q (w 0x1896312826c957f 0x24761c185331239 0x1272560c2af0e95 0x173c52e4ac38762) (w 0x13141fe855a958b 0x9942be43cf879e 0x2adc01182fc958f 0x1aa635482729593)) (q (w 0x221a565c28714a9 0x1312566c0f301da 0x2b3e34884730902 0x1e22568cacd0311) (w 0x179c136830d03ea 0x3cc55147899172 0x11ca569c2fd05ee 0x8444914ad58902))))) (q (q (q (q (w 0x8140f78ad783da 0x2b6617c82f701e6 0x2b6e29384f90c71 0xe9a2bbc5770ba1) (w 0x157c2e34add8762 0x2b86094818495bf 0x35608b80d502a5 0x1ebc08bc5bf0f6d)) (q (w 0x1ac03a86ce95c7 0x1cdc03386da95cb 0xe542064ae595ca 0x2ba6213859495cf) (w 0x238e21188e30a35 0x1b5a575c33d0e3d 0x2bb63d98733033a 0x1e5c39b81130e31))) (q (q (w 0x1d14089872495df 0x138428b4af18f4a 0x1cf41ca89b095e7 0x1ce43a287410e6e) (w 0x2bd62df881a9363 0x1eb257bc4230815 0x16fc3f34af98512 0x2bd657a87ee95f7)) (q (w 0x2bf63d680750e65 0x2bfe007800b0cb1 0x2c06150829b0015 0x2c0e150829b15fd) (w 0x2c16150829b0d71 0x1d3a121c2590485 0xc92583c00f0016 0x23c0c34b098282)))) (q (q (q (w 0x2c1e0088b069617 0x11d2586c13d0645 0x195225ec4bd0902 0x102a587c00b001e) (w 0x19961e089370cca 0x11c2587c011161d 0x10bc3ef4b118902 0x134c3944b13884a)) (q (w 0x156c2c54b1589a2 0x2c66470840a962f 0x102a58dc3c10811 0x49c5584b1d8782) (w 0x2ac609c8ab0963f 0x23c04180890025 0x2c8e015849c9643 0x2c9607a808f0311))) (q (q (w 0x12cc1c78a030cfd 0x2c9e07b88d29407 0xe32594c20305fd 0x1f4469446388c6) (w 0x622595c0f700ee 0x26c0c44b2d804a 0x2cb2598caa3165f 0x13844004b2d81ea)) (q (w 0x14ba58acb150e3a 0x253c2864b338afe 0xe24286494f8a46 0x2c544854b35870e) (w 0x2c5659a85229217 0x9f259bc55f0e85 0x6b4378407f80fe 0x1104223838c9673))))))) (q (q (q (q (q (q (w 0x22bc27685068883 0x2cee242850107ee 0x2cf62dc838913a5 0x561d68015005d) (w 0x92c00a85ed03c9 0x1142017c0a5014e 0x1952052c44f070e 0x1462040c07b0102)) (q (w 0x1694298424b8846 0x113e1a88a86875b 0x1742228c34706e9 0x16ec3a04a879676) (w 0x2cfe02681469677 0x1bc25a0c5bb0e8d 0x11142904b438362 0x2d1e59d8746968b))) (q (q (w 0x12da5a4c5bf0e71 0x241d24b4b8782 0xc425a6c4751442 0x210c31b826f006a) (w 0x89c2a74b4f844e 0x2d4e268873a96a3 0x2d5638681a50de1 0xdea5abc5810a89)) (q (w 0x34c16d4b598542 0x15125adc2ed0b4e 0x11325aec3b50b06 0x20925afc3890716) (w 0x12943e94b618782 0xbb417b4b638df6 0x2d9e5ad82f896cb 0x12625b4c0f10ca9)))) (q (q (q (w 0x1294405496392c6 0x3c0ec4b6b8e12 0xa6c1ac837496db 0xbdc06582da96df) (w 0xd4c5874b7185fa 0xabc5874b7386ae 0x4e44694b75856a 0x2dde07b8873027a)) (q (w 0xc8419182391545 0x132c261890a96f3 0x1b3c0d9873c96f7 0x108c28d486b90d6) (w 0x16de2db838c96fb 0x224619681ab1121 0x12f2562c4851589 0x21c47d44bd81a2))) (q (q (w 0x23ee07b8acc810f 0x52435c86b15d9 0x2140404015841a 0x83600886b88103) (w 0x2b4235cc0f91651 0x75c48e4acd90e6 0x19be1c0866e923b 0x27a55cc1d11571)) (q (w 0xc6204ec09d000e 0xcdc50a409f89e2 0x13c612d857a8633 0xe54212806b0819) (w 0x13425f83e0942b 0x2b4610182fc87c3 0x2bb60038009028d 0x2452594c85f0f31))))) (q (q (q (q (w 0x90c13e4b7f867a 0x22ae12a88aa8487 0x145a4e3c007138d 0xdd25c0c4e11116) (w 0x10943764b8386aa 0xf043b84b858fc6 0x2e261f883dc970f 0x1c6c3f38a4f0fe5)) (q (w 0xb6c00482049717 0x2e3e1d2849c971b 0x24c25c8c02105f9 0x245a5c9c68b0d7e) (w 0x114c2d44b95824e 0x2e660d28714972f 0x2e6e39e81c70d9d 0x2b825cec423084e))) (q (q (w 0x11342904b9f8112 0x2e861c4838b0902 0x7625d1c1b71525 0x1f5a5d2cad30406) (w 0x21ba5d3c6e1084e 0x23432a486f8106 0x6bc37840938126 0x3c00886569753)) (q (w 0x2eae150829b1602 0x1cba459c0ed1165 0xf0425c4bad8abe 0x2ec61e08552975f) (w 0x29260b883c11491 0x28745d9c8a70b91 0x2ed61dc8030943b 0x7c4482870f0641)))) (q (q (q (w 0x15d42e84bb78682 0x2eee01480fa9773 0x2ef64d58211148d 0x7625dfc2cb0419) (w 0x1d2a5e0c00f0022 0x120c2dc4bc38536 0x1bac21387e0978b 0x241413a8374978f)) (q (w 0xa841ba42758682 0xc8c02681488543 0x12145304905952e 0x2f2e23389a89793) (w 0x43e088810f0bb9 0x1384088cb930495 0x2f3e07185dc979b 0x24da5e8c1370989))) (q (q (w 0x2efa2eac9310baa 0x2f4e1928323069a 0x2f561a482cb0639 0x2f5e15682b3177d) (w 0x92a5ecc2d5063d 0x9c17c4bdb94b6 0xbe25eec2d5148e 0x9c1008bdf977e)) (q (w 0x2da635c8b6897c3 0x2e425f1c4bf1209 0xb2c2dc4b918046 0x4cc5ea4be585aa) (w 0x2f9e14586ce97ab 0xdd25f4c0f105f1 0x8545874beb862a 0x2fb617b83430682)))))) (q (q (q (q (q (w 0x2fb45f7c2d5168d 0x16e424189a897db 0xd2e1a5832097e3 0x2ace24480f51565) (w 0x2fce07680f30de5 0x2c00780110de5 0x2fde249817697eb 0x44007800b0d29)) (q (w 0x2fee4838ae897f3 0x2ff603488650c12 0x76a5ffc22f152d 0x1d5a600c0110016) (w 0x300e008800f0016 0x1fe2602c5bb0cad 0x44c38e4c078b76 0x302e0ba88651813))) (q (q (w 0xbda606c5bb0f41 0x3c0058c0f83b2 0xdd2608c20d0022 0xd6460845998b32) (w 0x1c8a609c59906aa 0x89c45e4c158226 0x1f5c1e087f4917b 0x306629d840c982f)) (q (w 0x208c60dc5bb1031 0xed4221838c983b 0x30260918c088887 0x25ca609c5411825) (w 0x160c0984c1f8782 0x16f42df881c9843 0x4400587629847 0x6943654c25801e)))) (q (q (q (w 0x48c38641a58352 0x3943cc4c278232 0x1b82614c6f70e62 0x2192615c1950332) (w 0x195a616c26f10b2 0x30be00780110016 0x2bfa618c35506ed 0x225c2054aff8022)) (q (w 0x19c3a1489784de 0x30b2619c2270dce 0xec44164c3580ce 0x30dc242838c986f) (w 0x30e623384c312d6 0x30ee12580751095 0xe5461ec075081d 0x3106144836e987f))) (q (q (w 0x1f9a621c1970e01 0x1f5a622c5bf01f2 0x1d443f4c4780ea 0xa1c033883e9893) (w 0xe541e088189897 0x1eea626c40d0816 0x2d42627c92f1062 0x136450e4c518abe)) (q (w 0x15641204a1d867a 0xab41bc42419236 0x315650684b698a7 0x315e091806702e9) (w 0x18ca61ac2271869 0xce43b64c5989b6 0x28fe2148a3e8edb 0x316e26f84db0cb5))))) (q (q (q (q (w 0x3162177c2ef0b1d 0x5c0fe4c5989be 0x1ce200bc26d04de 0x108c1e24c5d80ea) (w 0x257c26884df09b6 0x1afc4838931126e 0x157c1b786470c96 0x317e0cb86fc878b)) (q (w 0x5e2ec8613002d 0x612630c9190fcd 0xfbc2b44c638106 0xb5c4e585a88ad3) (w 0x319626885189397 0x191a633c1230e71 0x4a44a54c699422 0x31b608f85d298d7))) (q (q (w 0x149a637c1130e35 0x43446c4c718876 0x31d614c8ae898e7 0x1bf263bc1ad0df9) (w 0x1ab42384c798346 0x114c4fa4c7b8b52 0x31f61ab875a93eb 0x161c3f78adf0fd9)) (q (w 0xd4c63e4c7f8b06 0x5e6452817898fb 0x10bc6324c818622 0x2c4c4fe87ec98cb) (w 0x160c2c485870fde 0x20e641c830e9907 0x321619b811309c2 0x321e09184d1146d)))) (q (q (q (w 0x1f92644c67d1305 0x322e0868123098a 0x2692646c6390a41 0x18344ee4c8f89a6) (w 0x324e1ac875a9923 0x1b740de84490a4d 0x325614482870fde 0x31b264bc1c10db9)) (q (w 0x13442e44c6d8236 0x326e13f826e9933 0x1f4a649c3551925 0x32761dd83d515ee) (w 0x327e038806d0bb5 0x93c650c2550b21 0x32962bf87ee9947 0x329e0de84490a49))) (q (q (w 0x27ca654c85904dd 0xf0462a4cab89a2 0x32be1e089d4995b 0x1fb4211855f05dd) (w 0xcbc2c185870fde 0x1f4c3f387990fe6 0x19e425642ef8b12 0xf142a844ad870a)) (q (w 0x1b24113855f169e 0xcbc144836f0c8a 0xf142c287ec878b 0x1fa43e185810fde) (w 0x1ce40cf87990fe6 0x154617787830fce 0x19e626889f910c9 0x26f41c68b5b12d5))))))))) (q (q (q (q (q (q (q (q (w 0x2d3e4b285410a7e 0x1fb41138975021a 0x1d433c87e50afe 0xbbc3c185510fa6) (w 0x1fcc1978739033e 0x322a658c7990fce 0x5d464e824b0996 0x1fb441a88e11116)) (q (w 0xdbc42a86450c9a 0x32c43f782890846 0x1f4c03a86790fca 0x67c17787830aa2) (w 0x1f9c3f9832f0e72 0x89c18642ef8f32 0xcbc4fb836e8aa3 0x224264ec4d11917))) (q (q (w 0x1c6c2a984e1080e 0x61413681b50a72 0x43442186c90dba 0x29f4322806300d6) (w 0xcbc3f3836f1242 0x15044de4407844e 0x191431b830d0582 0x61403b88fa9123)) (q (w 0x4344ab81b50306 0x1f9426883c118aa 0x29c2658c7e70f32 0x2f6188830d017a) (w 0x138438d812d169d 0x2f431b86bd0b92 0x1b74448836d1962 0x101c14382830502)))) (q (q (q (w 0x1f4c3f587ed044e 0x160c2c0857f0f06 0x1fcc19787e70fd2 0x2464177859b0f32) (w 0x4a45d244078fce 0x2e2c0da8b95030a 0x1b74211855f0106 0x161c64187d30fda)) (q (w 0x1e643f987e70b12 0xbbe20387ef05de 0x16143e9842312f1 0x1e0c14483c50fda) (w 0x1f9c3f487c305de 0x101c3f787990fe6 0x1faa177c7e71232 0x1ebc17787f10b76))) (q (q (w 0x101e1768b3c85df 0x18dc41e8a0b061d 0x48c1b78645106a 0x2466035840a9123) (w 0x240244bc3c1112d 0x2dc2505c7eb0b56 0x282c1774b4f8b56 0x1a34483899485df)) (q (w 0x189452a4c838496 0x32ce03a88649963 0x32d621d81c30a4d 0x315c03a86dd0fa6) (w 0x27ca65bc12302ea 0x32dc38d8cb989b2 0x2a2e16f8a8a996f 0x2dc265dc4d913ed))))) (q (q (q (q (w 0x6f436e4cbd83fe 0x434031806b030a 0x32fe1978a7d1242 0x319e65f8c6714f9) (w 0x1d418888a510c9 0x319c64a87390246 0x1e0c3e987ed044e 0xcbc2c185810afe)) (q (w 0x3306483859098cf 0x157c52a8cc38c96 0x149c4b48440998b 0x331414c86dd0386) (w 0xf042af87710e36 0x16242c387d30fda 0x1fb2663cc670fde 0x32ec38d4cc5998a))) (q (q (w 0x14963f285250372 0xcbc292841b12f1 0x319c3f7828914aa 0x1ebc17787f30fca) (w 0x32dc39c89ed0f32 0x191432388350d7e 0x331c3c1828914aa 0xbbc3f28c670fde)) (q (w 0x1ebc3cc87f3065e 0x14e43648c508a4b 0x89c52a8cb10c8a 0x1fbc3f587ed0512) (w 0x16242c085850f06 0x32fc62e892098cf 0x37c17e4c5d865e 0x1794139817703ea)))) (q (q (q (w 0xc3431d863d0c52 0x1d42a089bd0582 0x89c62e8c950e72 0x160c2bf87830fda) (w 0x319c3e9832f05de 0x32563cc87af0fe6 0x177420f8a51081d 0x9c405b81f90a76)) (q (w 0xa2403a888102ea 0x11042728522883f 0x32c60de8a518a4e 0x107c39c8c750dba) (w 0x20d442188e1120e 0x3174322864b044a 0x1e0c3f5828914aa 0x1d643e185470b0e))) (q (q (w 0x319c3e984af065e 0xbbc2928cc5044b 0x1fbc3f987990f5e 0x1afc63f441f992a) (w 0x18bc1644c5d8c8e 0x26242ec830f0172 0x1bf438d8a830226 0xbbc3ac87e90386)) (q (w 0x20d43d78799065e 0x1af42e3462f8c6e 0xcbc62e85bb0c5e 0x1e6411287ed0abe) (w 0x1fac14782950fe6 0x149452882890f06 0x1ebc20f82990dba 0x8961778c950fde)))))) (q (q (q (q (q (w 0x294411281bd0e71 0x1fbc20f82990dba 0xbbc3d78525192a 0x148c22388ae844b) (w 0x89220fc1bd0a4e 0x165c29042259416 0x18be22285268a4b 0x317c39c478389f2)) (q (w 0x29460c585229417 0x149a62ecc770f5d 0x29441774c5f8882 0x13e462f4a51844a) (w 0x6b40d186dd0e36 0x62c1778a510dfa 0x31f2112c2250f5e 0x8941bb837b0566))) (q (q (w 0xdec1598c9285df 0x146a528c22506ee 0x8e451c4c5f9096 0xc9412c83649473) (w 0x21641394c678642 0x10ac32d485982ee 0x145c24888488857 0x123c4fd4491931e)) (q (w 0x1032248c4910916 0x1a2430688e117ee 0x123447748498d26 0x2126424851b091e) (w 0x1c62477c0671101 0x150c1c649fb867a 0x23be14388ee97ef 0x2c4c36d84230dd1)))) (q (q (q (w 0x31de2428be49627 0xbf244bc06b112d 0xc0c0f24c7f81f6 0x325603a81769927) (w 0x16f440e4cb781ca 0x30060078c009977 0x32fe143806b1241 0x18225dcc34f1771)) (q (w 0x15541fa49a7934e 0xa244dd43f5809e 0x1eb403586d68aab 0x1554347824a9377) (w 0x108c3c3824a8d1f 0x331e1e0898c998b 0x332637684d10dbd 0x20a25a9cb530e91))) (q (q (w 0x1462665c725067a 0x183454c4ccd8996 0x12460918490999f 0x1242544c4251511) (w 0x1c62668c6df1992 0x9c2669c7d50232 0x9ac188443f887e 0x3356326863d06de)) (q (w 0x26f266bc1df18f5 0x240a44cd9977e 0x2efc1a54cdb800e 0x50c3ab434b801e) (w 0xa1c61a4cdd828a 0x33860ee8c0e99bf 0xe92671c4d10921 0x17dc0754ce5800e))))) (q (q (q (q (w 0xdf41bf872c81d7 0x142fe81248bef 0xf0c25a40bf817e 0x157c3ef4125896e) (w 0x4434343c38fba 0x1faa2fec00f0016 0x1742480c9011976 0x4432e4cbb89ea)) (q (w 0x72673c00f0016 0x13443fd401d8426 0x16ac4804213904a 0x33ae2d88bf699d3) (w 0x2642676c1930e29 0x134c4c14991844e 0x33be0b089809307 0x3002678c8a70b89))) (q (q (w 0x2b9c3a04cf384ae 0x44c0ba4cf58e6e 0x64c667868299ef 0x4544ef49839306) (w 0x315c3734ccf8782 0x1b5267cc7a30e86 0x2a6250ac7a1142a 0x1ce267dc4d31132)) (q (w 0x1834470817519ea 0x1d1267ac6930d12 0x89c4104be797ce 0x89c4954cfd8f4a) (w 0x7c415d492b8d26 0x1d439842bb83de 0x89c3544cff8f2e 0x2af655e87a48d53)))) (q (q (q (w 0x34063ef828b0db5 0x1b32681c1931311 0x2bc414586d50226 0x31be63787989a0b) (w 0x314a67cccf90ff5 0x2dcc1bb4d078686 0x67c0cc86f89a13 0x2d0e0cf8b429a17)) (q (w 0x1bac43180671095 0x212e25285bd104e 0x44007800b0ebd 0x218e2df87408ebf) (w 0x64c3774d0d8e72 0x26125aacb550332 0x261a4c2ccb70846 0x1bdc03a84230226))) (q (q (w 0x343e37787070df6 0x34463ed85bb0fc1 0x402689c1c11625 0x1eda080c60d0be6) (w 0x6bc3664d158b76 0x25ba0d2c1a50dde 0x1f8a68bc6fb15de 0x5da68cc71909c2)) (q (w 0x16fc3fc4d1b80ce 0x13843924d1d8fca 0x343c68c89851052 0x12943f949858a2e) (w 0x39468d4d0f8e16 0x25bc03386ca9a3f 0x348e0e0837a9a43 0x1d454c4d258566))))))) (q (q (q (q (q (q (w 0x422693c7290fc6 0x6745d44d29805a 0x1b3c0cc86ca9753 0x16fc40f4d2b9752) (w 0x1c0a697c7f31a5b 0xbac56c4d31894a 0x23c45b84d3386c6 0x1f8c1e185ca9a6b)) (q (w 0x5d433e8b4a9a6f 0x5a424380dc9a73 0xd4c601416582ca 0x121e0e0837712aa) (w 0x26f469dc5af0419 0xd5c1ba4d3d84d2 0x261269fc2af0e42 0x255469f87451a26))) (q (q (w 0x16fc3ed84231a7a 0x138424489010a36 0x5dc2438ae4930b 0x121e39b8d1701ca) (w 0x18342438cb710c5 0x26164c284878d26 0xd5c1ba82ad1099 0x344e4de82cf041a)) (q (w 0xddc1ab835315fd 0x1d1c072884b0382 0x16fc2de82691a26 0x13842df85810e42) (w 0x2d443cf484b930a 0xe140f985351022 0xea41cd865f0c32 0x119424a837d071a)))) (q (q (q (w 0x130c1ea83cb08a6 0x16fc2de8405098a 0x208c0f98c50870b 0x209c4ff85850d2e) (w 0x7ce3d387cf0ee6 0x4340388581070a 0x16f4072896f02ee 0x1b242df87410b7e)) (q (w 0x1a4c344860d0ce6 0x136c265884b0a36 0x34221c2c98509be 0xe6e0c58b550332) (w 0x121c28b4385870a 0x7044aa43d5870a 0x1b94167820d08cb 0x16040f989bd1206))) (q (q (w 0x1c413485bd0b7e 0x3944b7817700ce 0x1a2436486930c1a 0x218c1ea83850a2e) (w 0x1d7a0f9cd2d0736 0x34721c2c35706a6 0xe141bb439b89a2 0x340c668871d0382)) (q (w 0x5dc03387a10922 0xe6c28b86930c1a 0x7cc2df80e50912 0x7ce2df881f0332) (w 0x1f6c37284251091 0xdd41b18a2715ca 0x7b40f785bf056a 0x2b945898c5e8737))))) (q (q (q (q (w 0x121e692892287ab 0xe6c1ea86198566 0x2eb21cdc1ed03de 0x1b9440c83d58516) (w 0x16fc25281991036 0x7b40f786190b0a 0x6641cd85c30b02 0x12942e181f301ca)) (q (w 0x7cc6748d2c83e7 0x15643aa41f38912 0x287c06482d912e2 0x2f7417c80fb001a) (w 0x9a40f9890105aa 0x32ec0e541f38912 0xddc1ba82ad04c2 0xe6e010894c85b3))) (q (q (w 0x13222acc5bd104d 0x3ec50f86198192 0x197e17b82f90402 0x16a4100846d01f5) (w 0x1c6a339c2f705f2 0xabc642837506ae 0x1a5e3ad87f30f32 0x1a5c3aac46712c5)) (q (w 0x212e4de82c1059e 0x238c20581010cd9 0x16942ad88638776 0x1b7413f825704c2) (w 0x1c6c63e81c106ea 0x255464280750846 0x1fcc3cc87d30fde 0x169616081990eb6)))) (q (q (q (w 0x106c05684550061 0x11424d80df146e 0x51c57682ad00ae 0x434265815b0396) (w 0x51e28884c90982 0x51c1ed89a903d1 0x1694233820d12aa 0x212c4de82cf05ae)) (q (w 0x51e134819903e6 0x2bba2d2c2690b15 0x238e0bb817300ea 0x7cc42581470b49) (w 0xafc205414784d2 0x89c1608425061a 0x1f4c3f686730dba 0x130c1dd84670f32))) (q (q (w 0x5640b18ae5098a 0x14bc1938363144e 0xad42bf837b06ea 0x197a15fc1ed03de) (w 0x146232fc6730aae 0x130408684cb19ea 0xa2c5ad88630992 0x1d40cc8d250dba)) (q (w 0x1c6c0f987d30846 0x1fcc32f82c1190a 0x51c15f87ef0f32 0x325c1bd465f83e6) (w 0x21545c5827f0516 0x108c32f87ed0abe 0x1e643e987ef00ea 0xafc0cc85110fe6)))))) (q (q (q (q (q (w 0x51e3aa81f3028e 0x9fc033842f10a9 0x31f40e083750dba 0x83464289550e36) (w 0x9a44de82c1059e 0x10bc14588548cbf 0x704177475580ce 0x1c6c3aa86dd05df)) (q (w 0x197c33982c1190a 0x1fbc2c287ed0a5e 0x197e2c087f30f32 0x119c339c45516ad) (w 0x20b420a84c090c7 0x72a4aac467090a 0xd8c1bb83750566 0xdda4c2c1ed03de))) (q (q (w 0x24d4260815b02ba 0x11544c2893f08ce 0x218e431846712aa 0x7cc28881470cbe) (w 0x92c65287ec828f 0x20d447386891696 0x48c2688cb30c0a 0x1f943f987990fa6)) (q (w 0x2d6c22a85448cbf 0x9841ba493f937a 0x8de11b855b04ca 0x26f24aac4d11875) (w 0x9a44b18aed96b6 0x6640f981470cbe 0x26fe0f689be9717 0x26fc5ad84551369)))) (q (q (q (w 0x85417e49b581f2 0x26124dac9b5175b 0x2e2a628c2b31a46 0x7cc0cc865f136a) (w 0x12ac337465f828e 0x12d428b80c10952 0x228c47386891322 0x321c302883507ca)) (q (w 0x13440cc883d12e6 0x319436e49738246 0x18f43f784651116 0x32144c886970e36) (w 0xbe416082cf041a 0x16143f6897301be 0x1f943f987e90f32 0x200234bc59b0332))) (q (q (w 0x19ca4dac7a90246 0x19ce13489bd16b6 0x1a5a5c5c2691379 0x7cc0a3865f0ce6) (w 0x1e644b987ec8ce7 0x1a5e3f287f30fd2 0x105c0af815900a1 0xdd41bd81e7082a)) (q (w 0x26fc5ad84990432 0x9a40f68585047e 0x1b5211fc0f101f2 0x5cc03386df0246) (w 0x8fc34b441582ee 0x51c2cd81f301be 0x19cc4c2865f0b0a 0x51e3398bad0a22))))) (q (q (q (q (w 0x8fe52382151355 0x51a32fc21505ed 0xb6a0a3c269047e 0x2e2c065867385da) (w 0x10943754697828e 0xbac2cc49738fc2 0x9a4509800905b6 0x166617c82fd080e)) (q (w 0x145c28d84231a31 0x1ea41138824930b 0x51c34b8598937f 0xbf40158ab68b33) (w 0x1a5e24d849d143e 0x2e2e0f7821516e1 0x33622ccc599028e 0x16641348c979582))) (q (q (w 0x1d42118c5e994b 0x2ede1658bb698bf 0x32ee5df8bd70e95 0x32ec17b88c516d9) (w 0x15141c485b896db 0x9a465dc9bd0596 0x32962cc8147194a 0x209c668c5bb1035)) (q (w 0x183464a8d1099b3 0x37c66c89850d26 0x13845c98516930b 0x20ac41187271727) (w 0x20645c9872099eb 0x336467a85bb103e 0xc9c1a289850b0a 0x86459e837505fa)))) (q (q (q (w 0x1664652854103de 0x2c624c2c199028e 0x1fba58cc689084a 0x1fcc5b187e512aa) (w 0x48403885dc92ab 0x196c0b98177023a 0x273c36384290c1a 0x1fbc2af84d10b8a)) (q (w 0x1f0c3f487ed0fca 0x32923acc7f30eb2 0x258c4aa47e98a82 0x177408e871c92ab) (w 0xe0c299865b021e 0x1644135854f03ae 0x5dc51f80710abe 0x1834364890702e6))) (q (q (w 0x172436386bd0d86 0x9ae2dd881e83af 0x336460e81d71056 0x1d645f881e70066) (w 0x2dec26189550b0a 0xc5c24180df05a6 0xbdc1938345158a 0x2cf41ba85b905fa)) (q (w 0x1fa40f785110432 0x261425484ab194a 0x7cc0cc81470b32 0x75e03a86a8828f) (w 0x1f520f9cc13028d 0x5cc03a8cff0246 0x16ac0a3459982ee 0x26f410883748eb3)))))))) (q (q (q (q (q (q (q (w 0x19cc4de47e985ee 0x1a5c13480f11716 0x25563ac890104d2 0x9845e9815b13d5) (w 0x26165df81cb04ae 0x72c52b815b1479 0x8644de8bd7177e 0x28f61a3837506ee)) (q (w 0xbe417e8211177d 0x28f42c54a3f88a2 0x25540f9851104d2 0x2db44c241f3828e) (w 0xd1c1bb8375137a 0x144407c80f10432 0xd1c1ba8585176e 0x29ac28089ea930b))) (q (q (w 0x2f5c16c82610396 0x24044c282f9147e 0xd1c288837506ee 0x7cc4aa875904d2) (w 0x2e0431e4147828e 0xc9c5b985510e1a 0xb041678b7506ea 0x15fc3a18269137a)) (q (w 0x51c3a487310a82 0x1c320f9c147168e 0x293c13f8be71a46 0xb663a2855f126e) (w 0x1d663a28be70b29 0x2a8c1c683d3046d 0x2c3c24d845501f2 0x16bc2d68b5b075a)))) (q (q (q (w 0x1ce43ac8c51137a 0x2d1c13487410b7e 0x1cc428882d90e86 0x1cdc3a284230e92) (w 0x8de3468907028e 0x7cc3a284230a36 0x2dca0f9c1470e6e 0x2dca16cc3771a4a)) (q (w 0x51c288837718a2 0x62c5aa8ba90d9e 0x26da0f9c14703e6 0x150429f89bd16b6) (w 0x1d1411b824a87a7 0x7cc252873907a6 0x8de0a3873704d2 0x1d1a16cc1c105b1))) (q (q (w 0x1d044b185bb08ce 0x129439c823716a6 0x1b3a0f9c14703e6 0x8de5aa8ba905b2) (w 0x16040f9c14703e6 0x2f9c39786ce8eb3 0x24ac28b49558e8a 0x1c3416084e1066e)) (q (w 0x255462882d9137a 0x1d2428882690abe 0x51c3ac87450e62 0xb642c2874285b3) (w 0x1cea16cc1f3028e 0x222c3a38c6510c6 0x10bc2ca86af0b76 0x1d143a48be70d9e))))) (q (q (q (q (w 0x129439c87410b02 0x14440f9823705b2 0x314449f46af828e 0x129439c85810d5e) (w 0x1444134823705b2 0x2d020f9c1f3028e 0x7cc0a387410b56 0xbe406482e483e7)) (q (w 0x2f745f68321063e 0x150464b423785aa 0x7cc11b8b4685b3 0x17841ba4147828e) (w 0x30d462b827f0c0a 0x6760918227033a 0x7ce15d82f106e9 0x1c1c38287550d95))) (q (q (w 0x1c2211bc6f70e16 0x306413842e58b76 0x1ac435388b911c2 0x1abe1458ae90bc3) (w 0x10bc35785850df5 0x1c0c033857f0e0e 0x2dc23aac1470d96 0x2a4c5fa4759967a)) (q (w 0x321437784650382 0x1c2c62889bd0582 0x1d54232c5110dee 0x8123aac14704d2) (w 0x2e345b848638056 0x16fc425492b937a 0x1bfc2c0870304d2 0x1bdc38286cb033a)))) (q (q (q (w 0x212e0a38755046e 0x160442585bf057d 0x8dc365819d0dfe 0x1c0c3aa87050dee) (w 0x51c1348465028e 0x1bc40a3870305ca 0x1c0a0cec5ab028e 0x67411bc7090b76)) (q (w 0x20f438e419d828e 0x8fc17242bf9312 0x6740a382690e06 0xad410689bc828f) (w 0x2e8c1bb837b06ae 0x1fb20cec269036e 0xe3211fc8190b7e 0x7a402883d10a7e))) (q (q (w 0x3cc0bf817b12ca 0x1ac35442e593ce 0x1e8437287db08cb 0x1b7423287d28d53) (w 0x1aa635485bf0f32 0x1c8437284a50f01 0x1d562df8703103e 0x255c3c0c2271959)) (q (w 0x34743aa87990fa6 0x7d417e82e51216 0x15fc288823f0d52 0xdec1348ad90582) (w 0xdd412c8263064e 0x126a172c581055e 0x83417280f715da 0x9a40ce8ad9059e)))))) (q (q (q (q (q (w 0x52c56642e5828e 0x119c10280071722 0x122407b849b05fa 0x7b449246a993ce) (w 0x67456c82cf05ca 0x33820cec14704d2 0xad449542e587ae 0x1d560db8ba306f6)) (q (w 0x2b6449382ed1255 0x6740a382690eaa 0x1b342178724833b 0x212e49887fc8eab) (w 0x283c492c21906f5 0x6740a381b7127f 0x4a4460495584d2 0x1c842df871a9183))) (q (q (w 0x1afc19b85c892af 0x1e5a4b2c4e10d16 0x34ba4c2c799142a 0x261428d895712ca) (w 0x2c4c28d868911c2 0x25540d2819d0b0a 0x3dc5d686a8930b 0x255c4b28a4a8d53)) (q (w 0x1bdc252879892cb 0x26146878965094b 0x1aa40ce8b13034a 0x9a40a389550b0a) (w 0x16fc28e86dc8d53 0x138419b823f15ea 0x293a28ec84d0eaa 0x2bd44ab89658abe)))) (q (q (q (w 0x147628e8985847e 0x1b543d183d50f49 0x8fa1eacd2f0a3a 0x172436385e70aa2) (w 0x26142898755066e 0x6941ea8d0f094a 0x250456b820487ab 0xf5407b82fd16b6)) (q (w 0xb3c160819d0b4a 0x51c134895515b2 0xbac1ba43d58d52 0x25543ac8ad90576) (w 0x51c134819d07aa 0xf5603b8ab4833b 0x3382252c0f30d49 0x6ec5ca84a518d6))) (q (q (w 0x34ca28ec147033a 0x6ec1bb837b055a 0x2cac07b81868d53 0x147413486a88eab) (w 0xc20cec19d028e 0xede05480af076e 0xf8228ec35711d9 0x86c5da43e187e6)) (q (w 0x24e04a80928d53 0x89204ac269189d 0x6d463542ef85de 0x255607b8b6891db) (w 0x15a22b3c5350acd 0x66c47745698a6a 0x26160cd8c4a91df 0x2f9a50ac18f199d))))) (q (q (q (q (w 0x2f8c1914a3d9a0a 0x4060ca81009497 0x33ea017c1d3005d 0x10942054a938326) (w 0x9a416c819c956b 0xd0c3058a46959b 0xbe40bd82d50642 0x95c4a94ad785aa)) (q (w 0x2b5c4804ad98e96 0x76a56bc147033a 0xf7a576c0f301da 0x244c23984810716) (w 0x2c3e2af86e687bf 0x9a41bd82191975 0x2d0656b8acd033a 0x9a45a08bbd06f5))) (q (q (w 0x2dda56bcad7033a 0x5f607b817d1646 0xbe417e82cb1679 0xb4c17c4b4181ee) (w 0x6745a08146968f 0x3dc53d8ad7159a 0x6760a3819d15ae 0xd561aa82bb06e9)) (q (w 0x672172c2e50989 0xacc1bd4acd99d2 0x28fc0be8ad895af 0x127a5a0c0f705fa) (w 0x34c4398b31082e 0xb6c004800d019e 0xd5407b82f91682 0x9a42d581bb1826)))) (q (q (q (w 0x105e0a38acd033a 0x11445b8b9111a5 0x2cc607b8183030e 0x105e0a38acd082e) (w 0x2622566c55f100d 0x16fc4024b4181ca 0x2d8e20b8b558fce 0x89c67e828b0dcd)) (q (w 0x2db6476876296d3 0x2dce4a2858507b9 0x1ca25bac0f31251 0x13643894b818232) (w 0x6543664b8b8f36 0x19c0c78a98971b 0x1d2437688010e52 0x262e4c586f09727))) (q (q (w 0x2e325d4c18d1311 0x30425c6c98b031a 0x2eb612e83410432 0x2b9a5dac3950ff1) (w 0x109c42a4ae7884e 0x312e08c863e97c7 0x313e39081190ff1 0x1d02628c2d303b9)) (q (w 0x1e8438187211682 0xd5c45d4c6b8fd6 0x2e865d084749177 0x321640d828b0dc9) (w 0x2822524c1151491 0x71c3764a09871e 0x329613f828b06f6 0x26da656c3571849))))))) (q (q (q (q (q (q (w 0x7bc65e4ccf88c2 0xd5c14d8374997b 0x2f8e1458be286af 0xeec67ac4670981) (w 0x18fc45e84cb1216 0x201c19b81130abe 0x18fe38f879d0e7a 0xcdc45ec113061d)) (q (w 0x1cec26c8c4a99f7 0x1d1439887430e1a 0x203431f88089897 0x341622989b68c7f) (w 0x1c4c36a80671531 0x40fe4a998f36 0x7542fa88710c36 0x14cc29a8b508003))) (q (q (w 0x93c17082090002 0x21a44c8831104e6 0x228c34e8629044e 0x609186050c12) (w 0x1b3a0eac9ef1379 0x2e344c5870d0342 0x92c44f8b4a8413 0x1c82127c11909a6)) (q (w 0x1cc2170c7411312 0x465945339532 0xd64629400180ea 0x186e07888ce8beb) (w 0x233e6858b430e65 0x2c405680550399 0x27be0d786d69317 0x2a663c981b10ded)))) (q (q (q (w 0x2fa248bc1b5122d 0x222c5be4b5185a6 0x173e2e784c4971b 0xc94297804f18f6) (w 0xd2a629c9990642 0x314a684c323069e 0x10dc20c4c5385aa 0x131424b84ed086f)) (q (w 0x343e03d83d70992 0xd2e68482330695 0xe32629c00d18a5 0x76a458c39f1162) (w 0x3426191832105a6 0x344e09e81330e19 0x1be2312c62506dd 0x33b439949ef93de))) (q (q (w 0x4ec47d88d299db 0x346609486ee9a2f 0x1c32691c0e50e05 0x33b667681ab033e) (w 0x34b63d6819f0e6d 0x1d02699c4f50985 0x21ca69ec7b7033e 0x11b42d44d3f8112)) (q (w 0xe245c74d4185ae 0x21ca5c7c49b08ea 0x34226a1c73311a2 0x287c55b49c19382) (w 0x122409f8d169a13 0x33c06885a89a2f 0x6cc0d886ca819f 0x351e1978caa9a8b))))) (q (q (q (q (w 0xc3a6a4c0f112c1 0x353631e8d4b93d2 0x21e611388791559 0xc926a7c13f1341) (w 0x2cd44e94d518472 0x16a26a9c1c505ee 0x2b3a6aac2d708d6 0x126a567c00d028a)) (q (w 0x1302231c93308c6 0xed42264d5787a2 0xf440a284c49ab3 0x35761d883a49ab7) (w 0x21f26afc5e70621 0x25ea43ec8570512 0x4f4463497b9aae 0x1e5a463cb7705aa))) (q (q (w 0x355e39b871919f6 0xe32567c3d7159d 0x12ec20c4d618f0a 0x358e1cf88ae8977) (w 0x2f8a6b2c42713f9 0x69c3654be380d6 0x1a9607a86a49acf 0x35a60d181ad0d99)) (q (w 0x1bba6b5c0ef0da5 0x6b43834d679ace 0xa642ea4d6d8dd2 0x35be19e89308bab) (w 0x35c637981ad0025 0x1ea225dc4bb0931 0x1c4c3d187a51ade 0x4e409e865c9ae7)))) (q (q (q (w 0x35de1d784989aeb 0x3722eac33d0ba9 0x4f44ad40c7818e 0x35ee24089b69af3) (w 0x6226bec23d03b5 0x33940a540918122 0x359e6b48d6699cb 0x1f8c40089bf112d)) (q (w 0x200244bc8250dda 0x35fe41287e31696 0x1fea5c0cb811001 0x35fc25a884b9096) (w 0x12726bfc6bf11ce 0x1f726c0c0250042 0x89c41a87fb1966 0x360e1b78a7d0c8a))) (q (q (w 0x1efc5c3c55f170d 0x1c543d887b90f5a 0x2e1c3a24d858f76 0x1cec39b87430e1a) (w 0x361e09184b4970f 0x362e41e8d898cfa 0x21cc24e8d810749 0x140c58d4d8d81ee)) (q (w 0x140e1e088e1113a 0x34ac3808c2b0e79 0x34ae69687d69857 0x34b6403819f0f71) (w 0x21c26c7c19f0f61 0x24c26c8c2df0172 0x1cf419789d5114e 0x20243fa8807182e)))))) (q (q (q (q (q (w 0x1a046a64d938f66 0x1cea6cbc0df1b2b 0x3dc0c14d8f9b1e 0x164c4f889309b33) (w 0x140c2af86a70d7a 0x66438545038846 0xf046138c548333 0x1be40c6873293e3)) (q (w 0x65c377418d8e2a 0x46419b8c549b37 0x1bea6cfc3c11b3b 0x2aa43d84da18362) (w 0x368e0d887049553 0xc226d2c32f1931 0x36943dd89310abe 0x1b2444e8b4b0782))) (q (q (w 0x145c34586bf0d12 0x1ec4197884a8613 0x369619383769097 0x32be3fe8caf0e89) (w 0x1c4c6b988a712f9 0x1aca6b9c7a90f46 0x2ab454180d50526 0x1a0c32786010bce)) (q (w 0x1bec36d8453134a 0x253c0c581bd136e 0x132c59a8719199e 0xcbc3ea87d90b36) (w 0x6e444a40d58fc6 0x35ec286429389fa 0x1eb2359cb3513ae 0x35614986b301aa)))) (q (q (q (w 0x89c6ce8cbf0d99 0x1b7a6d3c32f0782 0x2b2a6d4c5270892 0x1c8c37389a50cf6) (w 0x89c6cf467b9b4e 0x19ee33d87b90e2a 0x89c6d3c32f197d 0x1fec3d886df1b57)) (q (w 0x26dc229867b1b5b 0x333c4a7818b037a 0x160c09880d50996 0x23d462a467b966a) (w 0x1efc5c089bf0782 0x132c33d88251002 0xc1c2c1813101aa 0xa4c35940d58526))) (q (q (w 0x269206ac57f01aa 0x243c31e86811a0a 0x334c3ee85830262 0xa4e3f187d50e32) (w 0x32ca33dc22713e1 0x1d0c391819113f2 0xa4c610832f0cf6 0x27c606a84cb166a)) (q (w 0xcdc669c67b1841 0xa4c4f887b90e2a 0x27c626580d5166a 0x1d448788a51815) (w 0x6446108c0b9812 0x1cec3fd87b10e3a 0x35459a829313e2 0x243c38649f18996))))) (q (q (q (q (w 0x18342f38cf91966 0x26dc22984b50d06 0x333c4a7818b038e 0x2cd41498307184e) (w 0x27c42c181310996 0x63c6d449f181aa 0x1fec38e8c0b0316 0x160c09889f10e76)) (q (w 0x132c06a8b350526 0x209447a8cd2831f 0x71c1bc49f18996 0x21a45c9832704fe) (w 0x160c098867b00ea 0x22e430689f10f7e 0x1d245c08b4b0d06 0xa4c0c788251002))) (q (q (w 0x15fc59a80d50996 0x89c4ac8a7c831f 0x1cdc3ee87ad0246 0xa4e09887e30faa) (w 0x315465f81230d9d 0x19ee11383c1065e 0x1ccc432867d13a9 0x360a33dc3c10cf6)) (q (w 0x1b9c091832f050e 0x2b9433d87430f72 0xa1c616467b9b5a 0x1d243df89bf0dda) (w 0x2b94149867b1002 0x4c40c581c50386 0x132c22285830a4e 0x3542bf84f9060e)))) (q (q (q (w 0xa1c64e40d5831e 0x1d5a0c7c1b50db6 0x256447680af1b02 0x121428283f707fe) (w 0xa4e13f8d6b0a12 0x19ee1c383890a09 0x14240c782931939 0x4c43ea80d50fae)) (q (w 0x3543eb8da10b06 0x89c65f418f8f5a 0x14240ad8d8c8527 0x12ca33ec0d50cf6) (w 0x89c2a885530a56 0x1b2444e86370782 0x276c6c0809a8a57 0x9fc00d80f7030e))) (q (q (w 0xfdc1ff85831916 0x132c33e84850a0a 0x368c403409b81aa 0x31540868d8c8cfb) (w 0x132c33e83c1044e 0x4c40c780d50cf6 0x19f604d832f0b06 0x26c33e8aa90fe9)) (q (w 0x2c6428c409b81aa 0x1d5233ec42500d6 0x19f436b8959836a 0x4c46b585090996) (w 0x1ee41e087b30b06 0x1d5436b49db8f62 0x1ecc4ed818b10c2 0x63c06a8d6b0136)))))))))) (q (q (q (q (q (w 0x1c040d686e08137 0x15fc04d418f9a8a 0xf040d7867c8137 0x1d7c5fc8c250026) (w 0x300c005800f17ea 0x14746b58ba31126 0x15fc2c18131036e 0x147415c801a8a3b)) (q (w 0x121428283f707fe 0x1424265809b036e 0xa1c44b401b81aa 0x26e1838b850dda) (w 0x20346b5850912b2 0x160c09887bf01aa 0x1bb215cc57f0036 0x289c3f18b851232))) (q (q (w 0xf04259867f0cd2 0x4c44db882508a6 0x200415c85830afe 0x132c00d880d0fc6) (w 0x6e06a867b0a12 0x1a043068cd510c9 0xae60918d870d06 0xffe52985e70179)) (q (w 0xa0425986450d06 0xf04113852b0506 0x1cfc39b8743193a 0x4c422982b90e7a) (w 0x166c2658583136e 0xcbc06a801b0cf6 0xcbc36385c88a3b 0x14ac32783fe8a57)))) (q (q (q (w 0x1d449082830502 0x1f542c18131044e 0x14743fb873b0ff6 0x6c2cd84cb065e) (w 0x18346598c2087ff 0x48c28ecb4b0d06 0x1eb439987b90a57 0x6c26583ff0f62)) (q (w 0x2186467873c87ff 0x218469681230f01 0x132c19785830262 0x35400d83ff1a56) (w 0x6c46787b28f03 0x1e061ff878101aa 0xffc3c08d8f0fe9 0x361a1ffc01b01aa))) (q (q (w 0x26dc302845311ce 0x1e062c181311966 0xade15b82b10ebd 0x361a1ffc57f07fd) (w 0x4c2430c123141a 0x1cf444bc583082e 0x24661ff801b01aa 0x201a4acc19d1841)) (q (w 0x48c26587d70a3a 0x276e6c48cb28a3b 0x32b228ec8970a39 0x225c1bb88930b5e) (w 0x142448c851d0316 0x14762bf83ff01aa 0x4c41ab85410ebd 0x14743fa819d0b5e))))) (q (q (q (w 0xffe06a850907fe 0x132c3df819f0f01 0x1f8c06a880d0cf6 0xffc400801b0e92) (w 0x3544ac880c8037 0x34da00dc01b07fe 0x1b2a06ac7ad065e 0x33946c643ff832e)) (q (w 0x147607b849d166a 0x36341d2815b0165 0x92a3c0c0f7093a 0x22142e448978d16) (w 0x108433749198496 0x14644acc479083a 0x1b1444e888b0966 0xf0418485c90d7a))) (w 0x179c05c830e8613 0x1a0c302883d0612 0x32bc0918d47033e 0xc262cd88130e8a))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2312459644815663563120083462258719),(2,14647012050793696149510),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(10,1188999232510689289),(11,50180425894263872336332128754988285986),(13,623995230935699306178372288571),(14,11678310537),(15,7674741838959682371724),(23,24846642993039092099235815724867576661325478240270),(27,454634856505781752285016908601761049657410),(30,4868362675143939162794154221756555),(63,6494042137350181625991),(64,932325396946477086),(67,932325396946477102),(72,932332544376094855),(73,932341339932188702),(74,1080969473349263407),(77,41875428490876226608705872226968625199),(78,927837191354318991),(79,9335110971468977643707),(82,1080987069898670224),(89,968361891486417031),(94,6368958896100940945220405467365416),(95,1683603422718953213516427619811334),(97,127242468005662085500534803),(98,66498742218955219549765772),(99,116562393989269),(103,133605830647955),(106,63143441561285572802230976051382173755),(117,14462634676551925514246),(128,1072082975572320985181528924174),(135,123615100178952994481725446),(136,309519165923789313519502458912),(139,12885614656),(146,57491443542417847953778846112267059206),(152,1425454),(163,106113476075567),(170,212523165492200682788326650029407069528578917757329434),(176,2974031),(178,56826155070416369027793036),(179,1053937981860438159),(188,1418650926796947470),(190,7932942216645452226715),(198,864778000343236641),(199,123154966519841),(204,1134975282328117279),(206,138551417905199),(210,85771571437601),(234,11946827950),(235,264943046905883796468719206431),(236,91819019944070),(237,94018043199622),(238,98416089710726),(239,124804368777350),(242,14905419600110310195234),(243,92918531571846),(244,95117554827398),(245,99515601338502),(249,1080970025589129360),(253,1324083581899038726),(254,1324114368224616454),(258,95668787273862),(260,86871888756769),(262,98968060395688),(265,9298212975316300472413),(272,2170465435547780508135207559380998),(274,117660630597718),(277,10994736874783114616842),(278,10994736881380184383498),(283,1982488),(287,15705227370),(288,124806113878154),(289,579413066993516285054074077322),(293,12987016787981905813536),(295,279806791223248854758038175773),(296,1860030631871299598),(309,16912449651),(314,869297544567840935),(326,16617053857906804223007045228454756369),(329,264943047090355745753244368913),(336,106115489980585),(347,8892312527214696603738),(348,1866207013408481267291075471736863),(349,1080963428250927248),(350,1080969475564880016),(351,86446239585456102966550550),(356,1378164161628233746),(364,132504104689838),(365,1089973376486105234),(368,86444025976190899132301334),(370,8117553794560386285702),(372,15643109221273224757268),(375,963872585375948886),(388,12204157132455445192103860083844794733815147033029679761555515),(396,4612203982417885093917),(421,1139513521337483403),(426,9335133471322622247056),(427,106114617548957),(450,8043649714780571410522),(461,1094477524929470599),(462,12027736550504451858438),(464,118210990096519),(465,118211392749703),(470,1859763),(475,53198934889708114599313542),(481,8855491110951476633678),(482,20771479611373918284407259527203119136),(483,12175328513094859710474),(484,12175328519691929477130),(487,8670987648569556943002),(489,1085485721522225326),(490,986376289995858059),(495,599233709255209296722970951818),(496,128657693171867),(506,130305953980587),(511,648554082684100624),(515,1135040163111919783),(522,708167595791243854139286085654),(523,12952805423),(527,139103321710737),(533,1010189298781407367250458460177),(536,1094498417932353582),(539,7637861884154690543758),(540,132506252443855),(543,1360169554059583502),(544,123709286916241),(545,132505379938449),(546,132506252378321),(551,1139531114798727325),(552,139101174456496),(554,14430126281),(558,12470512451469814947858),(561,968387733029568659),(562,264943046905883796468719206417),(574,309514329630138468605683433504),(579,623980117333627604528285425809),(584,29319845736439718850330655),(594,87971601719431),(598,247614909629780805311978291224),(600,932332544577454225),(605,66801232176000829673226382),(606,133055739748507),(625,2515266406971510306941989988876316),(627,1094498419207758029),(630,139103053766856),(631,121510733349021),(632,1080994218401956011),(638,123709890822301),(640,139103053611165),(641,35726917287951714529312380844937797711),(644,1135030266232520860),(645,12987016787981636993041),(650,12987070831177098764368),(654,5111714455511975281708986356957330),(658,16175079644),(661,596719441095838764395118460959),(662,26296350451642499535708185),(663,1917155),(664,1982691),(665,5801308944722386652897029327806496),(680,11585037196439035723823),(682,111225344855148633803726895),(684,133057014005847),(691,277331515939597768003812868140),(692,307042076882487431396084695084),(693,7383693401798483610300883088785451),(696,1292566082363998234),(699,1139531665762648237),(716,5801308950768048777592174132060182),(722,131957100494895),(731,139101912760501),(736,224308023312470),(743,1139531115805515930),(745,14351864145614343323654),(746,309519165923766788923356061713),(747,14499438098204019736582),(748,14315123789751604543522),(749,14942159955973048975366),(750,15089733908562725388294),(751,15089887040847405711394),(752,111527207249060129654824974),(753,3023169),(754,3514655),(755,3547451),(756,309519165923766794971811274812),(758,3318025),(759,3318029),(760,3481873),(761,3547409),(762,1139516820207960209),(763,2914887322415409610766),(764,3449113),(765,3547417),(766,810742502202245148),(767,3416349),(768,3547421),(769,3023135),(773,16308863143),(774,3547423),(775,2150183021712667094620374800023562),(776,3187015),(777,3186983),(778,3186987),(779,788217906391629963),(780,986403780672282771),(781,14698602643),(783,3350823),(784,3219763),(786,19647258394225192691089440),(788,3481903),(790,4169324475019981799438),(791,132506252378272),(792,14647165200672710262850),(793,14942313105852063088706),(795,3383611),(796,123709286916303),(799,343045006025035666513286353274002941411375),(800,3350845),(801,80273610948675),(807,3547457),(808,80273610948709),(809,2028448957264014187361744988487686),(810,711649014735487006),(811,80273610948710),(812,1089951383434608754),(813,15052993570294320398402),(814,1080944184179867760),(815,1458345),(816,34156139261164601313984526),(818,309519165923762285324668370958),(820,3481935),(821,3514703),(823,282280555275775397087943393298),(825,133053390676114),(826,3449175),(828,309514329630048393312789061646),(829,1135030266232520905),(830,29319845682389375690997777),(832,3514715),(834,132504104468625),(835,702641815480746012),(839,279807093454708262015361998880),(840,986403780672577675),(842,1053922586415644778),(843,1089989319807320214),(844,3383655),(845,4169450608248563826730),(846,3416427),(847,32342381650910976496230442),(850,968361891486376071),(852,1122438),(853,1139531116342493384),(854,133605831123122),(855,34155954793723862406275086),(857,5111724359939094650469993732628636),(858,16309125320),(859,4612172440176452583450),(860,118209446797447),(861,11806208973589243494429),(863,3416445),(864,24181431311140196295327758),(868,3383659),(872,34156139261156903793066016),(873,133605092409491),(889,80273610948632),(903,1053937981860438171),(904,1562766114872803342),(918,23879015370781403396653070),(919,34156139337730741036646417),(933,106115422879917),(935,837749804301860922),(937,864771402066083904),(938,968361891486384273),(939,927821796849270862),(940,1135040163111977140),(941,963869287847886934),(943,981883686357368922),(945,1008886590141939808),(946,8633918497494601515146),(948,1292583126337929242),(950,123617277192009961460531234),(952,4612172457219889520669),(954,16617114724944771795730637837180223498),(956,1134987379708313724),(957,121510196502728),(958,118211594543305),(960,8154429267762627207325),(961,1085491220086784157),(962,1094495120404373705),(963,194071386259504),(964,15975150616248928559146),(965,8965964399367460831366),(966,4169401058206094327840),(968,139103322202320),(1012,106115490005166),(1046,133605361377478),(1047,8264925050529462878257),(1048,864786795631353905),(1049,12322934001327489499206),(1050,3383583),(1051,2629919),(1052,4612100382582414655514),(1053,1292568831210160160),(1054,10551947470165694996502),(1055,19647110820264355939139598),(1056,8264979067335235330075),(1057,3383599),(1058,12986944725439260139551),(1059,981886980193509403),(1060,29319661219454985995280398),(1061,7707909931336695836263705259753531),(1062,1080943082252017745),(1063,8855148803293056737310),(1064,3481963),(1065,116562259992721),(1066,309519165923712734181814820878),(1067,11806425149669892284448),(1068,14206428078128464511811598),(1069,8855139778499468304443),(1070,1458199),(1071,12482961466),(1072,27808651527886044909617183),(1073,109413085282471),(1074,10551947470165694996494),(1075,86441775180659589822799886),(1076,11142315338119512449038),(1077,1008911880251637793),(1078,1094477525801844870),(1079,1013406134097330321),(1080,34458075442046894512341010),(1081,118208171557006),(1082,13423141001),(1083,118211527385238),(1084,2170378777931900061016850704842769),(1085,309514328670813196232205615135),(1086,34154552733070276633559054),(1087,14508844000472858901004302),(1088,19647258394216945615552526),(1089,851266649557827642),(1090,3121505),(1091,963850593868234838),(1092,76168193357941247314985006),(1093,3514721),(1094,29319845722916825407553565),(1095,309517654212968340240143351840),(1096,27505460743210812423012383),(1097,132504104542368),(1098,132506252288160),(1099,15348200029416728420384),(1100,1292586425543950368),(1101,3121473),(1102,3383643),(1103,2892123),(1104,2842939),(1105,3416379),(1106,2580767),(1107,3121499),(1108,9298028310144358809756),(1109,18112759891526742782501747786997104674),(1110,139103322103968),(1111,139103322218696),(1112,76472638732920062094139546),(1113,10671579283),(1114,1414228693312036890),(1115,10738720915),(1116,3547439),(1117,869290946961080477),(1118,11584825526706189361181),(1119,2892119),(1120,932333094467510411),(1121,14315123807345938333762),(1122,106115422896301),(1123,8966085996557735387270),(1124,842270997591875723),(1125,2892079),(1126,986391133402873998),(1127,105563720261665),(1128,7084265876919165763648),(1129,82473171107974),(1130,788217356300238987),(1131,842269348257251467),(1132,932341340804694166),(1133,132504104698031),(1134,19647258394225192422604814),(1135,986406526632845459),(1136,3383631),(1137,5801279234161443803717103689916438),(1138,29319698112943135964528654),(1139,3416411),(1140,2744607),(1141,24181431293125797785845777),(1142,87421711687819),(1143,2398346971400487747601),(1144,12685058214),(1145,990912328639307915),(1146,1134992872366907451),(1147,837755299443515453),(1148,124805241299082),(1149,87421308977238),(1150,8265123215508995563547),(1151,118211795402899),(1152,1982678),(1153,837756402579324955),(1154,65893947393870761792094364),(1155,3481969),(1156,233653804859440),(1157,1135030266030686301),(1158,1135039063399211180),(1159,94905289007684416478355482),(1160,19647110820272602746191886),(1161,8634062630277010899082),(1162,4612100385331260882976),(1163,716158662750658705),(1164,37783101264017566760140832),(1165,1859759),(1166,29922832695026112912244742),(1167,11142315338119445266446),(1168,19647258394225192691040270),(1169,76169447916702588443394204),(1170,12953395360),(1171,9298244486775166017692),(1172,932333094467453063),(1173,1089973376486064296),(1174,1080959577744744497),(1175,1080943079768596527),(1176,14020088508102268911676),(1177,118211393167510),(1178,1094495120404332698),(1179,13577366650333239574576),(1180,123709890977992),(1181,123709756711120),(1182,7084252354570109820987),(1183,1080970025119252624),(1184,968389382498336903),(1185,7084387452663326171179),(1186,1090000867967975594),(1187,123709286899872),(1188,118211594559695),(1189,720663361889640587),(1190,133603213492374),(1191,9298172442926768193692),(1192,133603213525146),(1193,869297544030929050),(1194,7932901688646181142558),(1195,14362574876),(1196,2312442312143882537840047381143570),(1197,1013397337668722827),(1198,995401083450130588),(1199,1657386792527863881),(1200,133605361377430),(1201,14430126286),(1202,309519165923789306921090285597),(1203,8154384215269987958920),(1204,1080987619922919581),(1205,120410617782426),(1206,6973675491067398676618),(1207,10551929440923711389721),(1208,133605831098555),(1209,8929151952371149709393),(1210,18136064199188913963876366),(1211,1292566082363932698),(1212,37783101187441528345591840),(1213,8634067138824709456011),(1214,104576695564619044209549341),(1215,986391685037965471),(1216,13356005721448725102666),(1217,32342344752912628957028366),(1218,2398328957001978265617),(1219,29319698112917294823981070),(1220,10551803340134145040406),(1221,4543774792309250200223153719959688),(1222,12765709902292852490266),(1223,29319845736440270149648410),(1224,94904624852840169098043423),(1225,29319698112917294823981078),(1226,1657386792527863887),(1227,14161641672),(1228,1094503914617913483),(1229,97318457368710),(1230,932333094467453073),(1231,13577366650333239713871),(1232,932332544376094859),(1233,1058448728715903115),(1234,12765561280206010277917),(1235,1292595222710714416),(1236,14430126215),(1237,133603213557928),(1238,116009685147786),(1239,24181431311140196295327761),(1240,594278926599015243124956545054),(1241,132504104698025),(1242,9298140900131283918875),(1243,118211594535112),(1244,986403230916870298),(1245,7600923328665922953231),(1246,11946803368),(1247,9298212957725321977899),(1248,846779546028163206),(1249,1562802403186180128),(1250,240188176272891670370858786847),(1251,981886983818403975),(1252,15906644173),(1253,16309305491),(1254,202868284817500),(1255,563012083076792400),(1256,544757697290793402271590924428),(1257,16107765927),(1258,12765561280205473407007),(1259,123708817023135),(1260,29319845686895725909377038),(1261,227808473316528048292839555103),(1262,10551893412126692425745),(1263,34155069322960886986653713),(1264,15101173963),(1265,100953238753930244409393231),(1266,34155069322960336895287313),(1267,16308756627),(1268,1228851),(1269,1139540462862344379),(1270,208922041360444),(1271,864770299802419233),(1273,229256563753020),(1274,7785088999642494369818),(1275,176480005619772),(1276,157788307947580),(1277,7600761188634916823101),(1278,309519165923712737481087778833),(1279,123615100291544634567647238),(1280,562999986703786013),(1281,60147454136610015368790030),(1282,19647258430245742634549270),(1283,4169450593403881996358),(1284,14428987415),(1285,963857187447775265),(1287,8855306445777454497936),(1288,229256563884092),(1289,132502829457542),(1290,34156102417216046910119953),(1291,120960977616923),(1292,14429634643),(1293,4169324484366434697248),(1294,4612095891077817688093),(1295,1728659),(1296,1089990971021230278),(1297,1558361475721682970),(1298,100953238983591281860141130),(1300,14429634631),(1301,133603280773274),(1302,4612122918174683791392),(1303,8966104026352293486731),(1304,1058466873409495179),(1305,8670960626972128403595),(1306,1139516821147566234),(1307,29319845686869884500394006),(1308,846779546028187787),(1309,1058449279075721355),(1310,594267439737468380210417491995),(1311,1139516821147582614),(1312,1089990971021205705),(1313,10588994098295986184221),(1314,599233709292125307270466224332),(1315,16308986022),(1316,2170443156859309796560849583915022),(1317,66800641758581733673123996),(1318,1139540462862295197),(1319,37782916796570231252451357),(1320,9335016373882610393174),(1321,11806479192865622130720),(1322,11806479192865622065184),(1323,1139539913106481325),(1324,102815478497427),(1325,194072191795292),(1326,138554707181757),(1327,1139540462862180509),(1328,1135040163112190152),(1329,16980213960),(1330,846779544618852499),(1331,11806479192865420779552),(1332,986399382491603098),(1333,1089990971021189321),(1334,8265010636517589352592),(1335,123616834470152191827386402),(1336,34458075464564892649193490),(1337,1711436584052072501),(1338,117269494144196338226946082),(1339,1094503916765667467),(1340,16309215379),(1341,16308986006),(1342,37781330205425513064038426),(1343,122407096840658888262115334),(1344,123709018407069),(1345,11806208973589042167833),(1346,122105197422654854925770786),(1347,1139540462124204220),(1348,309514329630133965006056054801),(1349,34458075581661781965504552),(1350,1504313881274138638),(1351,1589821252104241226),(1352,1013430876330262673),(1353,3579078221848289452046),(1354,106114684543121),(1355,103366643761299),(1356,864793389546553377),(1357,1139531116342476954),(1358,19647258443765338347929626),(1359,9298023808193931870364),(1360,842266600015085719),(1361,98416425255046),(1362,1094498968963571890),(1363,16616688737389691836617105506075492358),(1364,981890278393331745),(1365,123159194714208),(1366,11806208973588706598929),(1367,1135039063399309484),(1368,968376734960574611),(1369,968361341193633816),(1370,12322861933837510909966),(1371,8929061896873693036678),(1372,2089335797133173826439968242941962),(1373,309519165923789295375412863002),(1374,8855274904080005603375),(1375,563012083076530224),(1376,132504104689837),(1377,14430052502),(1378,16242155709),(1379,1135039063399170237),(1380,8929061896873693036687),(1381,96718677547955175890878481),(1382,8634085101539662078048),(1383,8929210537655454359691),(1384,11745280135),(1385,11141374090),(1386,1089992620221554834),(1387,106114214789265),(1388,106115422855322),(1389,1013431426086076573),(1390,14362927238),(1391,1711436585461702716),(1392,720663362090942603),(1393,14362869824),(1394,927828394320977935),(1395,100949475365900790123339790),(1396,1657386790581305361),(1397,8264843975289668640829),(1398,94018915721354),(1399,7600896314770914394139),(1400,8855274911783164182555),(1401,12987070831177165439005),(1402,16107880560),(1403,12322934001327489499150),(1404,7600923311624432263215),(1405,123159664451680),(1406,7600923336362504347663),(1407,1089970077414260850),(1408,869293696008708231),(1409,73147133340642768407642226),(1410,7121253958802984001682),(1411,837768498281513018),(1412,986391134678106271),(1413,788217906391597191),(1414,846779545692659851),(1415,8633724813569472438288),(1416,995415378779332754),(1417,1080977169931051089),(1418,9298172442926029996188),(1419,72544257058007320431542442),(1421,12322906976431257542726),(1422,12322906976431257542670),(1423,968361891486474387),(1424,788217355763310608),(1425,118208708395143),(1426,968370137823658119),(1427,968361340858089606),(1428,14362820666),(1429,968361340858146959),(1430,968383331963191431),(1431,510083890325488161882828259462),(1432,14429716639),(1433,1974499),(1434,1135028616763613340),(1435,8633787863964255625246),(1436,711604477467279377),(1437,10604142622),(1438,1135040163111927975),(1439,7490215850328657715346),(1440,86441406101644783734988825),(1441,86867928686625),(1442,132506252443860),(1443,12550586515),(1444,117658348216350),(1445,12765628834750780792858),(1446,73148055835491684713087176),(1447,139100704637094),(1448,14429937811),(1449,9298140884736309698590),(1450,15034138720),(1451,13893173416),(1452,106114617516192),(1453,14161494195),(1454,14027186344),(1455,1080981022584717456),(1456,9298212923638247186507),(1457,123159665188911),(1458,1482918),(1459,14161494166),(1460,594281947880267333963476230187),(1461,1089994262777110615),(1462,67705712670180088998838368),(1463,139101174358189),(1464,133053390684326),(1465,73148720008353628869181578),(1466,113810192195719),(1467,968376734893326470),(1468,6936818041062713122950),(1469,9298167934925336166493),(1470,12987016787981637378080),(1471,4612100385330992250909),(1472,9298140883638609731611),(1473,139101174407344),(1475,4868357726708844398926162876129310),(1476,981899631557959818),(1477,8043618171438351753274),(1478,15827815375332908326944),(1479,73148055835488382084071558),(1480,1171591),(1482,87971601817747),(1483,133605830836307),(1484,7084252339176946802713),(1485,7121168378859754864656),(1486,58336611359628461123166238),(1487,788217906391654539),(1488,599235522865317664702025842832),(1490,96217938935946),(1491,8265069165717538734161),(1492,10551803339584254976022),(1493,869293696008708198),(1494,106115557187761),(1495,12765628834200420999194),(1496,13355924648408021327914),(1497,190773656780860),(1498,981834202629136455),(1499,1053948428227616942),(1500,1139543211641364653),(1501,963879732268687506),(1502,133603213582510),(1503,102816351092904),(1504,810742502202335366),(1505,106115422871725),(1506,138554707173556),(1507,8929151952371149840465),(1508,1135040163112263880),(1509,133605361377415),(1510,309519165923789306371401580573),(1511,1012654900665982928595003260938),(1512,990912328102273181),(1513,842266600082219162),(1514,842272647530389643),(1515,869297544433639569),(1516,133603280773290),(1517,37783101313559912312856608),(1518,16308985991),(1519,102815881298070),(1520,102815881289863),(1521,37783101309046414865981457),(1522,138552693711027),(1523,8855148803289835233310),(1524,14429864083),(1525,869297544433631403),(1526,869298644481982494),(1527,102816350978078),(1528,1135040161434206343),(1529,87421308977176),(1531,14228750505),(1532,1053941280395296874),(1533,1914091969341423633),(1534,279801954855743477355477458961),(1535,846779546028318867),(1536,98967590625448),(1537,927840490828922958),(1538,80273610948723),(1539,14630674522),(1540,981870484633411611),(1542,12483190842),(1543,97866333896838),(1544,12081004712),(1545,16980517057),(1546,8633778846316015902747),(1547,8265123242997524987979),(1548,12322888955985366671374),(1549,15704416362),(1550,16242262122),(1551,264946977058585753522872246294),(1552,1974318),(1553,1982551),(1554,1008905284121591904),(1555,711654509138894875),(1556,963872585442344983),(1557,123155906691105),(1558,225322920576877649162462814222),(1559,98967590600806),(1560,139101174407328),(1561,70727990267133884027461647),(1562,264946673646399610962649014289),(1563,133605361377481),(1564,133605361377434),(1565,279803768724178316658479456278),(1566,12322780866295170981919),(1567,100949106358957323512569887),(1568,11806425149670160719904),(1569,1008859097451470879),(1570,1008889338719428704),(1571,8265069139324829949967),(1572,23878056036510077672480790),(1573,4868357726708106529163214493966366),(1574,100953939423923432374001678),(1575,981870487519322139),(1576,102816350814342),(1577,9335146993666778939531),(1578,27808651491857247890653210),(1579,86441553675605619815735313),(1580,122408351372412926619615298),(1581,123315045737123898500644930),(1582,963875879145185297),(1583,279803768576604364068803043350),(1584,1008923970047057953),(1585,788217906391629969),(1586,106390084321065885076029457),(1587,76169411027718040785748122),(1588,176480005750844),(1589,86446092146665936258908192),(1590,117570471193471488694116358),(1591,7896044218846057586715),(1592,123708950970513),(1593,932341340804661275),(1594,1657386790581444625),(1595,138553297690803),(1596,963817603619627037),(1597,8966135553199758000274),(1598,7896075762190894997590),(1599,963861590326788230),(1600,18136064199188363872485390),(1601,4169450602750603288608),(1602,1080943082251624495),(1603,309514329630138465305336471574),(1604,86744375574962615928217629),(1606,123709823811791),(1607,12765583798204147130397),(1608,15975236169797300600849),(1609,1000285777286411091199117246489),(1610,10551893420373096783894),(1611,1085473625619153064),(1612,1711436584387829820),(1613,1360184397399408654),(1614,37782510941170765541015584),(1615,122406174417886809864421391),(1616,1657386789373345837),(1617,202317723312173),(1618,76170628539817712691847215),(1619,1085491220019667089),(1620,1292559484488859662),(1621,1878069770600538172),(1623,7018307999974621793804271076630587),(1624,123709756268689),(1625,86441553765684210439553055),(1626,123708950945937),(1627,86441406191725022686732313),(1628,1878069770197631005),(1629,9298249016213383790760),(1630,133053390643369),(1631,23878683284360327426474001),(1632,233653805088816),(1633,176479200444464),(1634,4169401060405050474528),(1635,104576695564622343550132250),(1636,9298140877039728304144),(1637,9298239962829606625341),(1638,1585388571379499040),(1639,1094492921246892232),(1640,16107069552),(1642,1059696320886729280101571313679),(1643,73450287285873046319087750),(1644,16242311280),(1645,981871590655615111),(1646,8080601748622762098766),(1647,264946673867810079443064709137),(1648,9799024774),(1649,37782510941182860168790047),(1651,1080962878159519856),(1652,2072790),(1653,16980213929),(1654,864778000343506977),(1655,12359881541468409315402),(1656,190773656911964),(1657,98967926169768),(1658,1094495670428688586),(1659,10551803340134145040398),(1661,11585118260681968443421),(1662,8855491099955487432747),(1663,7600896314764337471503),(1664,8855364976073895190575),(1665,10551974491763392094230),(1667,869297544030847121),(1668,8929174493463057711238),(1669,105559626096671),(1670,14362591262),(1671,626463856500058601536774873227),(1672,16242032718),(1673,842258351797813276),(1674,12885844032),(1675,986406526565703814),(1676,716157562231423000),(1677,10551749296938616537105),(1678,14631485530),(1679,86441406047601588206510097),(1680,708145227010688799494803505167),(1681,56080931741719),(1682,106114214764689),(1683,5801393130689613225708247631265823),(1684,381160117260342301880228378392609048100870),(1685,8265069192108837552161),(1687,16913186940),(1688,56081603305559),(1689,1139531116342124698),(1690,133053592060070),(1691,940910601039015841510602686524),(1692,264946977058585738679398121486),(1693,133602676670632),(1694,864777996719628321),(1695,968370137823658123),(1696,133605831172243),(1697,64986847047645234807177246),(1699,15385147560759608746043),(1700,133605361377427),(1701,1414212750393434138),(1702,1927623107913670682),(1703,986402128519151755),(1704,842270998598467723),(1705,623994323651038784846308982945),(1706,133605831139475),(1707,777488611213829415970521333810),(1708,1080978823360118928),(1709,990912328303599755),(1710,13826056326),(1711,1950091627960025114),(1712,8966104026352964985036),(1713,9335065932723656450247),(1714,309519165923708233881460408337),(1715,85771571175457),(1716,702640711069343769),(1717,133605092483219),(1718,1080943082922844193),(1719,114852565058373786924490781),(1720,5387097863744825860129),(1721,343044507442723926747875334920051576225823),(1722,8855279415932480438384),(1723,118211594559689),(1724,1013412731167056011),(1725,995413729444741320),(1726,1058448728246075526),(1727,69291121041790809157195973726378098714),(1728,14429577351),(1730,5111761502069282085085689812615227),(1731,12765561280206010277919),(1733,27808651527885493341773846),(1736,34458075464564892649193495),(1737,326709956706777189055988631770224998973499),(1738,1562831538096660506),(1739,1562782060006031383),(1740,118208238706842),(1741,702597278212546588),(1742,37782326473734976247775261),(1743,309517351981630540618521722909),(1746,12953321533),(1747,309508888504624925452580159505),(1749,309517351501898090115840081937)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546962,get4 s2546962 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546962 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ee43a1819f1231 0xebc29349199042 0x147424e84fd0372 0xc1c6b589f181ee) (w 0x289e5d98d86941b 0x2cd45c389b708a6 0xb045cb4b198996 0x179c44e830f1b0e)) (q (w 0x1cdc36386bd0246 0x2ecc65740d581aa 0x289c3a14b858bd2 0x35422a8453170a) (w 0x132c2978b1909fa 0x26da06aca0d0036 0x132c59a8c2713ea 0x289e1da852693eb))) (q (q (w 0x4c41448a550316 0x114c6c387450b0e 0x1af4327889d08aa 0x13f426585c90d8e) (w 0x149c0c58d8a9633 0x258c1da80df08a6 0x2c643998b859586 0x132c06a89f509fa)) (q (w 0x13f206aca0d0036 0xcdc3998715170a 0x132c50680d5065e 0x27d614c86e481ab) (w 0x2c6633d87810a11 0x40c37d4b8581aa 0x1a2c529883d0a2e 0xcbc6a389f70c0a)))) (q (q (q (w 0x1f5c3d687371a56 0x14dc69e4b878996 0x1b241258b1b0a9a 0x108c35e8a5b11c2) (w 0xf0418489310abe 0xc262448d931232 0x108c09882890b29 0x361c3a2873d0b0e)) (q (w 0x92a48cc4cb08a6 0x24644db4b93919e 0x1af4361889d120e 0x2e1c184867b0b92) (w 0x132c00d80d5170a 0x24c44538b4a8613 0x1b144458b928d87 0x1eec3d984cb0b92))) (q (q (w 0x3545c28b870612 0x342c12543098036 0x114c6c3889d0d12 0x1eec33d89b70996) (w 0xcbc39987b30036 0x3545c28b870612 0xc26242894e81ab 0x1b1a453ca0d1631)) (q (w 0x32ac30249199abe 0x2cde59b87449633 0x2e160e28a2709f9 0xc244db8b5b1aa5) (w 0x6c06a8307166a 0x31925c3c0d5170a 0x1f7c1e186db14b6 0x2cdc5ed4a5b8fae))))) (q (q (q (q (w 0x2e4e0c587450e7a 0x27742e28b0f0dd1 0x1a0c44e860d0d7a 0x296c5c981231b0e) (w 0x361a52dc18b0382 0x2c3e39b83c319e2 0x1d1439e85030e85 0x1af46d285c88a07)) (q (w 0x2c3c2818d87113a 0x105c3eb450394b6 0x2c3e20b873c94b7 0x276e52d818b13b6) (w 0xc9c45c8c9b06f1 0x361c43080750d06 0x4c452d89db161e 0x140c2ad821d0b0e))) (q (q (w 0xfcc4db84530b46 0x19ec242838d07fa 0x132c4538b870a12 0xbda06ac0d50036) (w 0x2cd44db8b5b13a6 0x25e2281c01b060e 0x70c36f8299084e 0x140c27e8a270316)) (q (w 0x1ec400d87fd0faa 0x161c098450381aa 0x29544258289114f 0x1a4c345864f0d7e) (w 0x2aa43d887fd0a32 0x140c3fa84230996 0x6c06a87fd0faa 0x1b1c6048c908a07)))) (q (q (q (w 0x71c2e4873b0dbe 0xc2419b818b037e 0x2e143ea84cb0e3a 0x5da184c50301aa) (w 0x1a4c034860d10ba 0x70428c873b0dbe 0x2c5a42ec18b036e 0x1d7c1bc88bb04ae)) (q (w 0x168c42e8925070a 0x142426589b716b6 0x1ff43ea87f50846 0xff400d85af01aa) (w 0x19ec242850507e6 0x35618483070a06 0x1c2c3a481971b15 0x2752184c0df01ee))) (q (q (w 0x4c21bcc19f1386 0xe9415c83858d72 0x253c24e87490316 0xc3c16083090a3a) (w 0x12044d286830bce 0x23d44db845308d6 0x132c59a87291702 0x3543df8801060e)) (q (w 0x1bb414c8bfc8573 0x2ff2184c18b0386 0x110437682990336 0x28343a483090a4e) (w 0x20043f182b909f2 0x35400d88290f7e 0x1e044e287488573 0x20344db842308a6)))))) (q (q (q (q (q (w 0x132c15c85090cf6 0x20a43df87e31002 0x1bb215cc01b01aa 0x71c306874913ba) (w 0x253c34189d70316 0x114c24089a5071a 0x2cd43948b81136e 0xc2640087e30996)) (q (w 0xebc24c846b13e1 0x140e27e81c50a4e 0x48c03487111b0d 0x37c22985030e92) (w 0xebc43b86ed0932 0x71427e85270882 0xc1c265830909f2 0xae406a88010fc6))) (q (q (w 0x1a240cc824a8573 0x1e043a48d87113a 0x19ec40689b708a6 0x200426582b90a12) (w 0x3543f1801b1052 0x3560c88d9a8037 0x1d520cccacd1011 0x2e543aa42b99aaa)) (q (w 0x21cc0ad81868613 0x108c3fe43af81ee 0x20bc5fe44f98faa 0x229a281c1c10dc2) (w 0x32bc4104711828e 0x21761e089808ebf 0x22ee3fa8cb30e79 0x1c624d2c32d1a99)))) (q (q (q (w 0x1cf24e1c7d5191e 0x33b43d9871f0322 0x1ecc621873c938b 0x3e41d049d5919e) (w 0x63c4f787b28743 0x6e2d5801a93af 0x1a7a4edc8a50625 0x216c3dd469f844e)) (q (w 0x1d246448d2690b7 0x27be3f18729104a 0x69c3798d790d95 0x256c6b441a78346) (w 0x69c37786871a26 0x68c38641a782da 0x1f46b34a0d8de2 0x2ac40d380f5030e))) (q (q (w 0x63406a8a0c80fb 0x6364fd87e281ab 0x12ca0d3c0f714f5 0x1e4c1e0833d1766) (w 0x1e5c3d187a90e26 0xcf439949fb8f36 0x27bc0b985c91a26 0x1a0c44e860d0d7a)) (q (w 0x259a4f7c10d096a 0x1144f782b70d52 0x3e40bd81c90292 0xb546338a7b01be) (w 0x160c21885af0a1a 0x26dc229846b13f6 0x6c667894f0316 0xade59a85090996))))) (q (q (q (q (w 0x1c4c3988a430a65 0x10c416c879b0f52 0xadc2c186b3038e 0x253c0c589b708a6) (w 0x142459a801b199e 0x1e4c6b98730856f 0x109c2ea45338f2e 0x1e4c3d286d50bab)) (q (w 0x1e5c3d187a90e26 0x3dc46388d28d67 0x27be44d8c40918f 0x5ec24e86b90749) (w 0x1ace0de86b318ce 0xc7c1b281ed0a89 0x14cc63381490096 0x169c2d7858b0d66))) (q (q (w 0x2dfa299c9b708d6 0x1bfc39d817301fa 0x54c2ea86df037a 0x18343008c67021a) (w 0x1ff46b7833d0d8e 0x1e6c38e87b10ff6 0x169c29987d51002 0x132c0c589b70b5e)) (q (w 0xadc2848b350036 0x26dc2d38d5281fb 0xadc2d6894f01fa 0x15fc07ec509166a) (w 0x69e0d3851c82a7 0xcf43a289f71881 0x52463342b7943a 0xadc3d4451d847a)))) (q (q (q (w 0x14743cd87130f26 0x62c00d84cb034e 0x354c59a85090862 0x169c2d1855b0b0e) (w 0x253c1fe81530b5e 0x114c235877b0a1a 0x142407e89b71af6 0xf0433e40fd966a)) (q (w 0x1e8c09886d50f3a 0x28e43c541538f2e 0xade5398a74834f 0x2d2c01a8065017d) (w 0x238444e840b0966 0xf0421285190d12 0x102c4ac8516806b 0x239c33486890966))) (q (q (w 0x1963028609106a 0x126c24e84531405 0x12c09781da817f 0x1e72212cbd91456) (w 0x14fc27e44319532 0x54c0da82b88a13 0x54e26584310a5e 0x325405fc0df017d)) (q (w 0x67c69c811d00ca 0x1e740a9873119fe 0x1e4c09883c10a12 0x12243cb87a30f3e) (w 0x3f400d859b0996 0x3c3b240658b06 0x3e4212815d069a 0x16bc16a854114f6))))))) (q (q (q (q (q (q (w 0x19607e858300ca 0x1e6c2c185411355 0x18ba032c01b00ca 0x6743ce4153838a) (w 0x325a0a9c13102a6 0x12140a983451366 0x19407e801b0b06 0x54e47686f280cb)) (q (w 0x24da15cc4231041 0x222c353824b06d6 0xdae21186a10d92 0x21b409781db063d) (w 0xae20d3ca39034e 0xae6207840d0782 0x20a20ccc1991019 0x1a3a218c7bf1882))) (q (q (w 0x1e74098855f1532 0x1e8c3d487930f4a 0x27bc49845098f2e 0x114c67884b28a1b) (w 0x147626584fd08aa 0xebc54c80351641 0x1d340a684cb02da 0x14dc42e40358f2a)) (q (w 0x1a2447086c91066 0xd4398819f0496 0x132c3c985091aaa 0x1e943cb87a30782) (w 0x2d6201ac79d0f52 0xd5c58382a102c6 0xd42d7819d0262 0xf042af851d0f3a)))) (q (q (q (w 0x1e8c3d487a50f42 0x76a01ac52f0f2e 0x57419283af8472 0x142616a86b9084a) (w 0xd42978d550b16 0xd600d80fd00ca 0x1e6c07e8d550a11 0x162c297801b006a)) (q (w 0x1962bf803580ca 0x1b54284c4270d5d 0x1e941da85270386 0x13f43d087970afe) (w 0xd42c3813119fe 0x6c53c80fd13e2 0x25444cc81da8a3b 0xe8428e842502ba))) (q (q (w 0xd407e84fd14f2 0x10962d189b682bb 0x92a28ec4850a09 0x8740cf826f1196) (w 0x1e042ad873119fe 0xa243cb84cb084a 0x1e4c3d285870262 0x19428e83fd07e6)) (q (w 0x19ec07e801b0f3a 0x156a032c15d006a 0x109453c80f91afa 0xfcc1fe867b14f6) (w 0xd40ae84850a0a 0x229a032c06501fb 0x19407e879d033a 0x6e01a801b02ba))))) (q (q (q (q (w 0xd622381bd0a4d 0x1960348299107d 0x1f207ec5f90c91 0x285439e407d8316) (w 0x1c7c40388090dc2 0x12c5ec415d8fea 0x20dc62043fd9456 0x6a282c173084b)) (q (w 0x35ec5a6401b8b56 0x209a28ec01b136e 0x24e428e45338b06 0x14842d1c53f0a3b) (w 0x3672324c7f10c5f 0x19ee1e0822709b2 0x25f2347c8e9187d 0x46462a46b391ce))) (q (q (w 0x1c8419b87a08d73 0x1d0429687208e3b 0x1fb23b2c7030f42 0x14823bdc3c1189a) (w 0x1a40bb4781958a 0x232e5bc87a68f17 0x10324acc33d0b91 0xa64440497d9412)) (q (w 0x12ac32d49b380d2 0x3bc0c349ef8952 0x219441b8a5293e3 0x165c2c0864893ef) (w 0x2982324c81d0b7e 0x118c47f8a6b09f6 0x1964290861b01e2 0x3604324807b0876)))) (q (q (q (w 0xdd4209878088c7 0x16e24fdc5450432 0xe2421a8a6b0f22 0x16240e481f313f6) (w 0x2522231c64908c6 0x2f222dcc6390906 0x12ec5354791915e 0x16e42908791073e)) (q (w 0x1822231c64908c6 0x162409844bb9212 0x12ec0bb80670b73 0x18e4241849b01be) (w 0x1ef414c818b0836 0x209c0e186eb038a 0x13ac53544bb8c92 0x118c25d85211502))) (q (q (w 0x121431c44638e8e 0x240423185230a4e 0x12ee06f878a88c7 0xddc1bd825d15fd) (w 0xbf24fdc1c715ae 0x1ac40fa860d0976 0x12ee03a8ae90c5a 0xed41a38cbd0a89)) (q (w 0x2d92316c78114ba 0x18b41ba8b0304ee 0x18b62418a1f0c92 0x9fc3758bc70975) (w 0xddc1ba818b038e 0x1f843a38649104e 0x118c4b1862d0f1e 0x1abc37544bb9202)))))) (q (q (q (q (q (w 0xbc43c089fb0836 0x18b43c780750976 0x1d1c324882712c6 0x240440e84630fc2) (w 0x1abc22086ea8977 0x1e044b1841b0906 0x240440e8649104e 0x1d1c23187e100ea)) (q (w 0xd446ad896c8c5b 0x32f417b89e11372 0x15144e9838d08ea 0xed450f8483178a) (w 0x1e041788ac512c6 0x118c324862d0262 0xfe4543462d9202 0xfe61da8a61071a))) (q (q (w 0x31045d488cb0261 0x1724363864f0c1a 0x13ac4158727067a 0x37c510870909d2) (w 0x62c1d08ac30762 0x149c2658791097a 0x258c24183f90a42 0x118c3a38649104e)) (q (w 0x18b425d87bd1202 0xe9401582fc87f3 0x127443b84830c72 0x24041fc80f70936) (w 0x1484561879088c7 0x192448080f708c6 0x25f40bb43f987f2 0xb361668be888c7)))) (q (q (q (w 0x202c20b82890f79 0x287c24d44bb87f2 0x9f411c8cbc8c5b 0x1abe07c8ad08c93) (w 0xfc1ba8ac50989 0x3dc056898b0086 0x2b0c24183b91442 0xfe44b185450762)) (q (w 0xee40ff86488773 0x2b402e81cc8773 0x1926078862c80bb 0x1e4635783b90cb2) (w 0x3c424d80d305fd 0x360403c827b0cb2 0x34e2c185890f22 0xbfe23c848b0cdd))) (q (q (w 0x164a23cc581104d 0x1a24353851907de 0xfe45b5448b8852 0xe8e07c83a28cdf) (w 0x2a23c8c9d305f9 0xe7c3c848cb839a 0x1d1c03a87e1093a 0x2786687882a92db)) (q (w 0x1ffc461842912f2 0x1f3c40a883d18da 0x19c37580710ee6 0x4343f880750fc2) (w 0x1ef40cf80df02e6 0x25e61fc880b082e 0x158440e85390a9d 0x87411e826d1046))))) (q (q (q (q (w 0x310419383228a9f 0x105c3de86b10c9e 0x208a4fdc3f91016 0x27ec2c985610b0a) (w 0xfe440584290a9e 0x29a424b84368a9f 0x1c9c3ff83d70d22 0x196c2e9810f023a)) (q (w 0x25e43d3854f1186 0x3c40b98659021a 0x210c364896d01be 0x1dcc3e78815106a) (w 0x202c20b87bd033e 0x1c4031858d07f2 0xe8c03386eb00da 0x1fc43a380750fc2))) (q (q (w 0xc0c65081e4821f 0x215c62086330602 0x205432286a70916 0x105c3de87730f9e) (w 0x242221bc3f91016 0xdc4461864b0852 0x38c08180390ba6 0x5dc0ba826f01c2)) (q (w 0x10dc41a8843021e 0x1dcc3e788150e12 0x105c3de819f0cde 0x43e1fc880b0e8e) (w 0x103221bc53f132d 0x16043f0454f80ea 0x16cc1228afe8d93 0xc0c3b685df1056)))) (q (q (q (w 0x20541b8836f0602 0x218c17e49098ee6 0x209c4b6c541093a 0x19bc3f88269021e) (w 0x1d1c03a86c892f3 0x2bfc158898a932f 0x258c2da843d00f6 0x196c1f18437071a)) (q (w 0x5dc41a86451212 0x67c3e78815132e 0x202c3a384170f7a 0x14fc384854107f2) (w 0x29c484842a887b 0x182441a85f10c8a 0x19c4c28177020e 0x1964354843d0dd6))) (q (q (w 0x25e406f80f901e2 0x1d1c20b87bd033e 0x209c38485411016 0xfe433787f1021e) (w 0x3084087c8150f9e 0x108c2c487e08857 0x16d6181876c887b 0xfe4405843d104d)) (q (w 0x122c4558592887b 0x20d41808303120e 0x5dc41f88810c12 0x40c50d448b833e) (w 0x1dcc3e788150916 0x209c1fc880b033e 0x10ac21e87470856 0x10f6384810f0262)))))))) (q (q (q (q (q (q (q (w 0x101c1768b6f15fd 0x105c09882fd05f2 0x2bfa337c3f91016 0x4c45b78451197a) (w 0x1fc61fc880b082e 0x1fc45e2858912c5 0x105c09880f11606 0x19ba3f8c3f91016)) (q (w 0x105c09882fd03fe 0x19be3f883f91016 0x2d94178827706e9 0x202c20b81310cde) (w 0x24043de858d07f2 0x1ef420b81310a66 0x10aa299c3f91016 0xe4c25483e7051a))) (q (q (w 0x2ad4206851b0a32 0x182441a86690d12 0x205406f81770e12 0xfe440587730f9e) (w 0xa363a3881d0a66 0x1962215c88b1a99 0x41c28d466f81e2 0x1942f88689014e)) (q (w 0x1f8430488350532 0x2340bb86eb12e6 0xfe4405806300f2 0x1a421e40658a66) (w 0x41e3a385330532 0xed44dc83f10895 0x43409187ff01a6 0x18343c586eb1326)))) (q (q (q (w 0x209c21188450d26 0x1d1c2c487e10b06 0x14cc1b388cf01be 0xfe4405890101ee) (w 0xfc6550827c81a7 0x43406987a70472 0x3c432c80651326 0x14cc1b388cf01f2)) (q (w 0x240407b87470e12 0x16243f0842301be 0x160c41383f91016 0x8e40a283f081a7) (w 0x1bac1da83b887e3 0xfc465e81070a8a 0x258c24b84831442 0x1f8406984ab0952))) (q (q (w 0x233c32c80650b12 0x3e407887470e12 0xfe440580df01ee 0x209c480853306ce) (w 0x19cc17c40658b06 0xd2a069c00d00ca 0x2e3c2038107828a 0xbe42c180d30b12)) (q (w 0xbf410181ff1202 0x2bda069c00d00ca 0x18b40ec43b991d2 0x19417e820301a6) (w 0x9dc17e40659202 0x10f607b890081a7 0x19ba225c06501a6 0x1966480862d81f2))))) (q (q (q (q (w 0x2112337c0b51a51 0x5aa339c4230f0e 0x434393805505e6 0xdbc0b98327029e) (w 0xa74327860d15fe 0x331437586b10996 0x122c10c80690b2a 0x108c33984a90956)) (q (w 0x9fc3b987cf102a 0x14cc3a3819f00ca 0x1c243f083f91016 0x112c06f85890cb2) (w 0x1a416e828c85e7 0xa94375897315fe 0xbcc41382ab053e 0x67c03285890fc2))) (q (q (w 0x202c299844b0e8e 0x34c032428d87f2 0x2b0c2a24065851a 0xa3607085dc81a7) (w 0x20fa09bc13717a5 0x37c07b8747119e 0x14cc1b383f91016 0xa966548176853f)) (q (w 0x6c438442ab80ce 0xbce29983f91016 0x153c20d86a90159 0xa1c375881d0a76) (w 0x18a4334826f04fe 0x1d464a88590c12 0x37c032878f0a66 0x10402380f9043a)))) (q (q (q (w 0x112e17989010c5a 0x20ac53f8d0f0ffd 0x164412a855f03ca 0xdc41b782e30606) (w 0x179432286a702e6 0x1f3c40a862b1086 0x18b402585330ee6 0x161441187091202)) (q (w 0xa9403882ab0dd6 0x1f842c088270976 0x37c179821d0896 0x2932245c0650f1e) (w 0x48c39387a70a02 0x343c3ff8a6b022a 0x208c2ae855f1056 0x19662c088270b0a))) (q (q (w 0x174400f85010399 0xdbc20d83270832 0x29ac48386450b2a 0x5cc6878609106a) (w 0x15742af86591056 0x122c13685390d36 0x209c25d82ab0dd6 0x16142c0881d1046)) (q (w 0x12c027844b0fc2 0x240431680470082 0x14cc1b383f902da 0x87406f80650f1e) (w 0x10f43a3444b85e6 0x9b2225c44b087b 0x12a4087448b8416 0x1e3c1fc880b0956)))))) (q (q (q (q (q (w 0x19bc64f410f80ca 0x1e9a32cc0710bda 0x19640f2832b0646 0xb8c1818327021a) (w 0x17ec1b8836f02e6 0x1f3c40a864f0c1a 0x1943c785330ee6 0x28c22582f301be)) (q (w 0x10f40b68709021e 0x158e2b185908bf7 0x29fc62c89e10ffd 0x4343b987cf102a) (w 0x11fc05a86528cb3 0x215c07e810a816b 0x3f41808c9281fb 0x1f3c40a8659016a))) (q (q (w 0xcc06f85330ee6 0x1d43f080710c5a 0x43c2fd86930a2e 0x1c24032878f0976) (w 0x202c21e816d1202 0x42205ac2f307f2 0x327c319802d01b2 0xc0418181e50bda)) (q (w 0x20d42fc864506e2 0x158c05a81730c0e 0x10b421485fb0d62 0x205425d810f0f1a) (w 0xfe440587730f9e 0x5b417980df0a66 0x208c03887090146 0x1e3c03a87e10b0a)))) (q (q (q (w 0x1f8423c843d00ca 0x10f4032878f00ea 0x42c1738a84805b 0x317c21b8826816b) (w 0x343c26287e107a2 0x1c9c41581351a66 0x133426e84db0ffe 0x240431680650f1e)) (q (w 0x20d434485170996 0x10f406f802d02ee 0x36617983f91016 0x79444082490549) (w 0x3f61808303150a 0x3f414f80b506d9 0x1e3c2998773102a 0x17e4480870900ca))) (q (q (w 0x5dc41a86450c0e 0x10f417980df005a 0x10b423c87e0816b 0x36405a86330842) (w 0x205428d851707d2 0x1a241fc880b0f9e 0x37c0168177106a 0x172205ac43d05e6)) (q (w 0xe342d8882b18b6 0x177c319853f07c6 0x205418080fd06d2 0x181435f87730f9e) (w 0xbcc06f802d02ee 0xfe440584a90956 0x209c29982810506 0x1c2405a810f0976))))) (q (q (q (q (w 0x1943c7843d02da 0x202c20e86c881b3 0x102c36440fd87f2 0x202c07e851907ce) (w 0x1a24304866907f2 0x37c0168177106a 0x43c25d882705e6 0x10f40b68709016a)) (q (w 0x99a07ec0650f1e 0x20ac57f857500ae 0x27bc2ef876d05ba 0x3641b6832701fa) (w 0xa0c14088270a82 0x2d4087827f0976 0xb40bb88350c8a 0x2054480862d0e12))) (q (q (w 0xfe440587730f9e 0x37c032878f0a66 0x10f40b6844b05e6 0x146c2c08972805b) (w 0xfe44058709021e 0x1a24299828702da 0x1bac0338177106a 0x37c032878f005a)) (q (w 0xba05ac43d05e6 0x2054285842f021e 0xaac0b683f91016 0x21fc10588ef05c6) (w 0x17c42998985050e 0x5dc41a86890c12 0x1e3c01686eb00ce 0x10f417980df00ca)))) (q (q (q (w 0xb405a8826805b 0x641058aa6805b 0x9c413780b70072 0x183445c817702ea) (w 0xe42ee402f85c6 0x9c413780b70032 0x20d44218c9502ea 0x174058403980ea)) (q (w 0x1944b6890080bb 0x5f417e4065805a 0x3662458016816b 0x193c1b8802f06dd) (w 0x3f645c843e805f 0x240424e83b10f21 0x268a016c02d00ca 0xd427e4065827a))) (q (q (w 0x91c2ef40358a46 0x42e21188e48213 0x2512087c33d1881 0x504262417d9496) (w 0xa7e26884b284df 0xc9216ec8e915cd 0x762173c2d30192 0xbf417c820305a6)) (q (w 0xd940b184c485e7 0xb542978c5318f6 0x16141f043699456 0xfa628f83e18832) (w 0x153a05ac0f50169 0x1a437443f9871e 0x10de0cb870a8853 0x14921eec3f307b9))))))) (q (q (q (q (q (q (w 0x12d21f9c5810a3a 0xd3c191443d821a 0x9541268310887f 0x9562748a44849b) (w 0x11ba225c197196d 0x15d452f446f969a 0x48c3b4886488f3 0x148420d840a88ff)) (q (w 0x34e430484cb0cd2 0x30ba245c3c102ea 0x16ec40544bb8b76 0x63c3d944dd900a) (w 0x16fc3ed41a5834a 0x14961a785768a3f 0x1bf2299c77b0815 0xbc4454454f8342))) (q (q (w 0x62c1778a5106ee 0xbbc1a0837685df 0x2b5c3ad45638316 0x62c1778d070ac6) (w 0xbbc63c87ae85df 0x1c6c0c580348ac7 0xbbc3d78a0b0ac6 0xd617787af18c2)) (q (w 0x2492177cb91030d 0x153c38d45638316 0xd436e856318fa 0x1b7462e818b06ee) (w 0x20d40ba4035806a 0x158e21785188a9f 0x14842bbc5b10c71 0x12de26984b68bdb)))) (q (q (q (w 0xc86190870f063d 0xb440f8857f05e2 0x9cc5b48abc85a3 0x128c32d45f184e2) (w 0x46425b45f98942 0x130459f84c2896f 0x147628e85208bf7 0x1f7c58983c1135d)) (q (w 0x1aea316c6e91042 0x2f6466c46538322 0x19be0ff8bde8cb3 0x3362339c31705f1) (w 0x96433986bb92a2 0x28ac66c466f8cde 0x12c32c46738cde 0x19be339866f05e6))) (q (q (w 0x19be337894d19b1 0x291c4d6852f12e1 0x197211dc2390476 0x19bc5ee823b05ce) (w 0x3c407c865c8ce7 0x1b242de87ee8d93 0x19ce33988270cde 0x35d43f789510ab1)) (q (w 0x8e4003866f01ee 0x291c66c45598ce6 0x8e402286ba8dd7 0x1acc30246bb8ce6) (w 0x6441a781731052 0x1ff4178872519ce 0xfc4410810d0266 0x16242c387df064a))))) (q (q (q (q (w 0x1d14339823901be 0x1bac0ff866f05ea 0x156635d85590f76 0x156412e82f119cd) (w 0x8e432c86eb03fe 0x16bc66c45598ce6 0x7fc2ac8bc319ce 0x48c3d245598dd6)) (q (w 0xa2413646598ffa 0xddc5d6837a8cdf 0x1ace4528cfa8ce7 0x5e667d811302f1) (w 0x12e235dc5bb0059 0x178c2aa46eb88a6 0x10bc4d381748aab 0x32453245e380ce))) (q (q (w 0x15562aa8c408dfb 0x21fa384c23d1619 0x66c68d470f80ce 0xa6441d89dc8e4f) (w 0x1aa45ae80ac8e8f 0x1242018bf68eb7 0x2642bc85ad014a 0x9f42c385890042)) (q (w 0x57c0db81c502c6 0x2dc46928b59160a 0x32c2c1836306c2 0x26610681ff05fa) (w 0x1312052c19b1365 0x62c52488011792 0x220c5ac87290a86 0x1bb421380a50f7e)))) (q (q (q (w 0x2a8c3a480790092 0x9a403180211112 0x20a406580df064e 0x209418b82d5060e) (w 0x9f42c487e30b0e 0xbf42c180990432 0x1b9204cc20d03fe 0x1aec68887b71366)) (q (w 0x23f45898518814b 0x1b14306888b02e2 0x2fb45bd85c90d8e 0x1e42c48b5f0a42) (w 0x131c1a2832700c6 0x67426e415f8092 0x104c29041718262 0x2760b881c7013a))) (q (q (w 0x2a8c04e815f0131 0x29845e28315062e 0x62c22883751792 0x150449282190a86) (w 0x37c16582d503da 0x28d465d409d8042 0x95c5eb8097008a 0x8343a58bc31582)) (q (w 0x8416582d5013a 0x29845af8780813b 0x8416a85431382 0x160c2c48079008a) (w 0x1cdc1e089b082bf 0x258c59b873b0e86 0x150c5e280a514d2 0x27041938099153e)))))) (q (q (q (q (q (w 0x12401080df0596 0x27403c886b008a 0x8e42c185590112 0x7b416a8587011a) (w 0x15141c48be48043 0x84052c5830133 0x840af80a48043 0x29616a89008043)) (q (w 0x7320afcc5101f2 0xc8c2e880ab02b6 0x174679826104be 0x2f5c228405d869e) (w 0xdea02ec2cb00ba 0x62c61589d517ae 0xdbc44d8c9882b7 0x1d144cf874882e3))) (q (q (w 0x9f20cec7430e6e 0x26212fcb0517d6 0x70c29143458432 0x13ec292436189fa) (w 0x34e42c08d108807 0x1b943fc819100ce 0x1aec60e87210f6e 0x132c09882670562)) (q (w 0x4340a2803f0266 0x8cc1a585d10b06 0x304c0f68575069e 0xac42a0820c8563) (w 0x2fbc0af82cb05aa 0x4cc5e942b18afe 0x10e44db89008827 0xfb42f78052898f)))) (q (q (q (w 0x222c0ab81e50a32 0x41418183010c02 0x2dfc47786c70d8a 0x138419e85c9145a) (w 0x203c38188050e42 0x1aec3db881f0ece 0x14fc06f80d5098e 0x104c16c8131048a)) (q (w 0x2fbc0198bc518ee 0xac42a0820d0466 0x57c2c182d50596 0x55e07b80a4820b) (w 0x173c0104105820a 0x51400389c10092 0x864106424582be 0x270412283f104ba))) (q (q (w 0x57c00382cb028a 0xac62418474848b 0x3ec16a824512c6 0xb4c0ab815f000e) (w 0xd1413e42458262 0x8e408282f50042 0x1004278402182be 0x4cc2e881690646)) (q (w 0x57c06a8a3b09fe 0x62c1bb8157020a 0x1546ac852887db 0x4cc27e816900b6) (w 0x2640c5854301aa 0x4140ab815f07da 0x55c0ad818b06ee 0x150c28089d080b7))))) (q (q (q (q (w 0xd2c19180410b62 0x260c39043ed8266 0x1aec60e87f90e82 0x5766888ae502ba) (w 0xfc608285a50489 0x832263c0ad02b9 0xfc452b856d17ee 0x13c616585b10ba2)) (q (w 0x131a0bec23d02f9 0x1ff2263c2190436 0x13ee3a288211a72 0x1cf44038d390fe9) (w 0x1cf227dc4fb198a 0x13ec03a8745198a 0x834354805c89f7 0x1f5c20b82bd0596))) (q (q (w 0x834133827f09f6 0xfc28383f7098e 0xc8c0868045028a 0x132c2d8805b000e) (w 0xfb427885cd02fa 0xb2c082824504d2 0xb540af815705a6 0x13b44b3815c80bb)) (q (w 0x8642a1821b071a 0x174023831b0696 0x16c427885cd02fa 0xb2c16982d507da) (w 0x414122815702be 0x576119826680bb 0x150c2be838b14c1 0x1344a2809903da)))) (q (q (q (w 0x1741f8823d0646 0x176082815f05aa 0xaf63dd8ccb06dd 0x20d448386450b22) (w 0x63455f43ed8c12 0x32543ef87e30f5a 0x28cc3ea418d87da 0x1c643f181150786)) (q (w 0x14821f6c173192a 0x191415e85950836 0xfb43048835120e 0x1efa0c6c0df031a) (w 0xfe215ec8290512 0x3ec29084990836 0x37c64a86090cd2 0xfb457c87de87db))) (q (q (w 0x6360038bc5031a 0xdd45eb8d590a41 0x2f941c58c77020a 0x24144a243ed80ba) (w 0x157459b823d1466 0x1d2419e8289157e 0x6343a287330e1a 0x2f1402d8105048a)) (q (w 0x57c0ab805d18ee 0xfb416a82d30596 0x1740828be512d2 0x162a0c6c4f100b7) (w 0x63427f85cd02fa 0x57c16a805d00b6 0x9141348157020a 0x176518858a80b7))))))))) (q (q (q (q (q (q (q (q (w 0x17415889630149 0x914134805b158a 0xb54169815f020a 0x191462087b680b7) (w 0x17664a88350d76 0x30f2052cb530e79 0x1eca0c6cc9511d2 0x864054424595d6)) (q (w 0x4cc5e980550436 0xfb60c589c510d6 0xfc65898ba71011 0xfde0a281331215) (w 0x3521fccc770a45 0xb4c18d804102ca 0xddc0ab815f0596 0x22b44e240418316))) (q (q (w 0x5960c583230266 0x1040b283f902b5 0x16c0ab815f06ee 0x1ec1f640418316) (w 0x55c0af83f910d6 0x10418a818b00b6 0x56c1a880d482b7 0x62c339804102ae)) (q (w 0x2f144a480fa8083 0x51c26e415b8f02 0x16c003815b0262 0x57c0ab809d04be) (w 0xb2c16a82d305ea 0x2741a28374813b 0x104c0e5409d820a 0xd1c1bb845119e6)))) (q (q (q (w 0x29aa0a3c4510432 0x17b407d88af09d2 0x2742288bd7028e 0x1c16582d305aa) (w 0x27602d815702be 0xec41a5803d07d1 0x14842e688af0a86 0x16c445686390f02)) (q (w 0xec41f0834a807b 0x28da0a3c3b50a86 0x137435d8741109a 0x1d0415586e482b7) (w 0x434191821d0d76 0x86c4b3809502b6 0x51c5ab838d0432 0x132c2d885890262))) (q (q (w 0x1c0a282e4828f 0x4340b4872082b7 0x20142f181cf022a 0x1d043fc86e5190a) (w 0x336410c84011316 0x2d5c1c684110d76 0x3ec3548a6b1442 0x15742c48131000e)) (q (w 0x16c40a385d102b6 0x27401e804101be 0x16c16a82cb020a 0xf6169815f02ae) (w 0x1edc3a088ef0dc9 0x1640adc6bb028f 0x150c1c683cd00a2 0x4c419380df0b62))))) (q (q (q (q (w 0xc5418b834b0b12 0x55c02d809d007a 0x56a01ec2d502be 0xc8c098815b864e) (w 0x114023807b011a 0x57c06f82d5007a 0xf60ab809d00b6 0xc8c03d82d502b5)) (q (w 0x57c06f8045008e 0x16c0ab809d0262 0x1fe2046c03d0042 0x87453f805107ae) (w 0x1b9400b81e500aa 0x1c8419c833b021a 0xdbc0b9872700e2 0x22e4306802f021e))) (q (q (w 0x157c2c886b10c9e 0x1f243b3880f0512 0x30743db881f0e82 0x26410386bb19b2) (w 0x4c4020815f01be 0x161416a8157013a 0x41401e802100b6 0x15c1db4017811a)) (q (w 0x101c17e403d800e 0xb2c16a820d0a82 0xf043604041802e 0x2361088b4e80b7) (w 0x2762d5841709b9 0x1e743708465100d 0x55e572887e820b 0x255a0adc1bd0ea9)))) (q (q (q (w 0xc9c0e285c909b2 0x16bc5d5837506f6 0x1afc24485bf1846 0x1c7426c85c882bf) (w 0x16fc244830712ae 0x48c4b786050d7e 0xc9c45a81d482cb 0x5940e2837706f6)) (q (w 0x25bc30288a302be 0x338c40281230e06 0xe441e3415f8b7e 0x171c2538549092a) (w 0x12e426a84d70cb6 0x198c00184591b0e 0x83c12385df10e2 0x19145298a551506))) (q (q (w 0x20d447386bf0cea 0x3944b786050c0e 0x1c0c19781230b7a 0x203c3e487670622) (w 0x57c3db832f0246 0x188431a41658b7e 0x83c16f83050592 0x25bc5298a5501ce)) (q (w 0x18dc2f28645107a 0x48c2de81650c7a 0x39e2df815f0f6e 0x18f42f2896f0e05) (w 0xcbc09180e7061e 0x1d042df815f0f6e 0xda40c240e78b7e 0x7fc5df415f809e)))))) (q (q (q (q (q (w 0x59617e82f91786 0x218c4f58b9107d1 0x19cc4a98cbb1336 0x1f4a0b4c74b03da) (w 0x1f6c24d81cf8b7e 0x86e17c8b5b0b12 0x18c0bf81790e6d 0x37c16082f504fa)) (q (w 0x2a9415f873682f3 0x1b1c3e9860d01ee 0x14bc0bc85c70b7e 0xc9c12c85870786) (w 0x1f8c38c818b0fb6 0xd5c1bd83750eb2 0x37c0f8829b16de 0x1aea0bcc7970436))) (q (q (w 0x7fc3ed8c030b5e 0x2d94582425f82f2 0x73a15fc2f70196 0x321c3ea84c308ce) (w 0x58c39b87d71626 0x7040db8159038a 0x62c3cb87e306c6 0x1f6c4788d350b56)) (q (w 0x97c15f837b06ea 0x56610d80df02f2 0x16fc68e80e7103d 0x5662c4815881cf) (w 0x5e617a82151379 0x2024417887f0e79 0xddc69d8d34839f 0x2a540dd82b3055a)))) (q (q (q (w 0x97469d421b85ee 0x2b5c1bb837b1a6a 0x1544555425f85ee 0x137215fc79d064e) (w 0xacc15682c99a76 0x181445182bf06ea 0x2e6c3ce871f1312 0x97c0c581c70382)) (q (w 0x37c20b80a30436 0x171a159c2f70582 0x66419b87890d8e 0x1cf40db871f101a) (w 0x1b8440382270556 0x9fc0c584170f3a 0xcdc55f42bf86ea 0xb963a28b370e1a))) (q (q (w 0xaaa182c6b31311 0xc143668723044e 0x1822172c18b05ca 0x157c03381771982) (w 0x1e943d186d50e62 0x1d22172c18b05ca 0xc564df86ed0556 0x71416080df05c9)) (q (w 0x6fc172c315037e 0x2dc42c285ab057e 0x37c1ba827f0576 0x4c40bc82b305ee) (w 0x276c0b942bf8316 0x2f9c55e8a3d16d2 0x62c16080df05ca 0x16142d581bf038a))))) (q (q (q (q (w 0x1cf407b8b5485cb 0x20bc40382270556 0xb943ce86e11012 0x62c15f8d350b0a) (w 0xacc17b80df082e 0xacc49f813102f2 0x9b20bcc13102f2 0xc3431d8629194a)) (q (w 0xace4df87a91052 0x19c3748adf0dcd 0x18dc31486bd04e6 0x2af45b4830d0c76) (w 0x30cc2f842bf97ce 0x30543a142e584da 0x189c4518551061e 0x157c55f431785ca))) (q (q (w 0xafc18b87a50f46 0xafe0e381c5037e 0x84418dc25d0419 0xc9c15982bf06f6) (w 0x126a159c2c103ea 0x30a438742bf96ce 0x1c6a19cc6d50e62 0x1c3436686ef1a3e)) (q (w 0x1d245a087f28677 0xcec18b83370e16 0xce4172862b0bca 0x62c0e381c5037e) (w 0xb961ba837704fe 0x4c417282eb0565 0xbe416082fd03ea 0xc5a159c179057e)))) (q (q (q (w 0xb963f786dd0516 0x18a42f28d2104e5 0x28f4185863b0c7a 0xb9418b8be716d2) (w 0xd6c1bb42098412 0x16ac49542e5838a 0x82419383750422 0xb040fa813106aa)) (q (w 0x5e417e82bf05f2 0x832104c2b305ca 0x71c56b85f51862 0xdec1088a0e8617) (w 0x82455e8338862f 0xc2c18b818b037e 0x7d417c81310566 0x16140bc82bf05fa))) (q (q (w 0xc3419b880c8413 0x189c35d88a30b56 0x20140fa822704da 0x20bc0db871f1556) (w 0xbe416082fd062e 0x824404879d02f2 0x2672159c131082e 0xace0bc82b30376)) (q (w 0xdec56b82eb0635 0xab410642eb86ee 0x161431f42ad8422 0xc1407287e71256) (w 0x4c41068359101a 0x1cf438f82f90582 0xab41ba82150f3a 0x7040c582b305fa))))))) (q (q (q (q (q (q (w 0x5e417c82eb0e02 0xbb409884170412 0x1372106c17905f2 0x1c0407287e712c2) (w 0x18ac2f28c570fea 0x62c033887f04e2 0x83418b86e1105e 0x1e7440482b30e7a)) (q (w 0x5e417e81f50412 0x1f8a0bcc131082e 0x7d45b885ab1aae 0x1824451862904e2) (w 0x1cdc5728cf70c0a 0x62c0e281bf0e32 0x340420b87d70f2e 0x24fc0ac813102f2))) (q (q (w 0x33da104c2c102b2 0x1cdc5778ae50ae2 0x7140df83270e32 0x1e5c1bd83750316) (w 0x83415d8208841b 0x5e420b87d70582 0x1cda104c1590262 0x62c0abc1bf02ae)) (q (w 0xbdc06f81f5062e 0x1f5c680820905f2 0x564098841702f2 0xdec17581d48413) (w 0x5e43eb8209038e 0x5660ac8131082e 0x62c3eb8d0102ad 0xb0406f830482af)))) (q (q (q (w 0x300a0bcc2f705fa 0xdda104cb6f0b66 0x33dc19d420d91e2 0xace0bb8c29055b) (w 0x56215dc58102b1 0xabc60142eb9826 0x224c1bb837b05e2 0x355c16089bc8617)) (q (w 0x2b9467b86051146 0x6fc38c89270e6e 0xc2c0c581c7038a 0x4c40ac82eb0fc6) (w 0xaec52d82bb0f2e 0x5660ac85830262 0xaee5c182cb03a9 0xd1c2c482a10411))) (q (q (w 0x2ef426e420982b2 0x5641a3841706ea 0x1fa2104c2090262 0x197a150c375068a) (w 0xa841a18c250082 0x4c420b8585176e 0x82409884170fae 0x9d45e042cb82b2)) (q (w 0x9d617b81ff0406 0x8241658bc30082 0x5c13a420982b2 0x5640b2cbc302ca) (w 0xbdc00b82fc84eb 0x12f424d87d28597 0x55c39b86fb01ca 0x95c56c85d102d2))))) (q (q (q (q (w 0xd1c51f845104c2 0x4c42888017080e 0x19cc0df81c704ea 0x56416581f50412) (w 0xc841a38b3c82d3 0x37c0ab8585176e 0x14440b488c505f2 0x19cc0e382750262)) (q (w 0x56416581f50412 0xb54462860a82af 0x55e0ac82cb02ae 0xd041ba88db03a9) (w 0x1045f085411782 0x56460982cb1582 0x7b44de415782ae 0x300a0acc2d50b06))) (q (q (w 0x160c16881590a82 0x2fcc49441598b02 0x1c36b886b035e 0xa44a641698316) (w 0x8c1cd40298056 0xb9c12c86fc8047 0x2f6437e81da8057 0xac1208970835f)) (q (w 0x29ec00682e7019a 0x1f545ee8cdc8413 0x6440b986051972 0x1eb438c87e30e6e) (w 0xd34633810d064e 0x55c0f8834f05aa 0x6442c489bc8323 0x64616a81ed01be)))) (q (q (q (w 0x50407980f719ad 0xd346338191027a 0xb540ab81f1069e 0x11c0af41918412) (w 0x76c4a882d500ca 0x50466b415f92a2 0x3dc178815f027a 0x82416a815701e6)) (q (w 0xd920afca7b0322 0x6440ab81330b56 0x4c20c8ca7b05e2 0x1bcc2c481970a0a) (w 0x1d4c32e86550eae 0x5640ab810d0322 0xc9c53d80df0412 0x7d4523419182be))) (q (q (w 0xaac36b42418c4a 0x25461582410e66 0x125c20c88530c72 0x25c435680df01f6) (w 0x8e429781310b16 0x76c023804f1332 0x55c0c88951043a 0x56453d83270412)) (q (w 0x11e5ee82d502be 0x11c1fe8bdd035d 0x57e480804794f6 0x64627485ed04a9) (w 0x2a6a120c5431379 0x62212ac38908be 0x23e0a0808f01e6 0xb2a13ac3a10719)))))) (q (q (q (q (q (w 0x119c07d42eb8402 0xa2467e430b88da 0xb462c182d0862f 0x2fca18dc127122d) (w 0xff40d743219a32 0xcde0ab8d42835f 0x367a19cc8f312f5 0x7b401e433b89b2)) (q (w 0x97e339825e807b 0x16621a1c16d11c5 0x74c307434582da 0x5f651d817c8697) (w 0x31c21aac06b0a11 0x2d4598435b837a 0x5f6384817c816b 0x19c143883b02e9))) (q (q (w 0xaae14382aa86d3 0x35421c8c4e919b5 0xee40bb439b828a 0x10345da87e4876f) (w 0x37c0bb43b98a66 0xf860ca8c34878f 0x2e72046c1ef0119 0xfb62028ba7037e)) (q (w 0x32f21fccb83169d 0xff65b78c110b56 0xdec12e82f11821 0x1d02200c92506ee) (w 0x1046390881f060a 0x8660f682191245 0xed453085450b5e 0x104e0ab840516be)))) (q (q (q (w 0x104638180e50821 0x16fc40f89f918d5 0x7140df818b064e 0x1a3c20844598912) (w 0x10145728489055a 0x2e6c1aa8740855b 0xeb42ad83bb055a 0x4c42c582410582)) (q (w 0xdd412b82610536 0x8642a28c1108b2 0x6fc0c585110b5e 0x14842658157080a) (w 0x10040e381c50826 0x132c4fc42199846 0x1d04290871d13ba 0x95e40f86e51206))) (q (q (w 0xd2c31182c30009 0xc3c0e9803b0456 0x157c1ba83270622 0x9fc14b82910a6a) (w 0x228c4838ae90b1e 0x23ac30286090732 0x109c4ee89df0bee 0x160ab835500d2)) (q (w 0x31bc6048c390d75 0x148201dc1c5021a 0xe3c3f9882d0036 0xec47580050d76) (w 0x62c0ab8405084e 0x2cd461b86ba8077 0x5e429089d30457 0xec36686ed0dba))))) (q (q (q (q (w 0x714209821904ae 0x10040c581bf038e 0x161c59b403b82ae 0x148409884cb139e) (w 0x2e6c1f6874906aa 0x104c12b85110076 0x62c0df81c7038a 0x147201dc1570802)) (q (w 0x71c20985210456 0x55c2028401038a 0x1e6416e878a82f3 0x1cc403481791852) (w 0x55c01d86d50f42 0x10040e381bf0316 0x206c0bc8af48077 0xd04608403b8076))) (q (q (w 0xa820bcc74b06ea 0x5e20b2c03b02ca 0xb2c0b28373042a 0x304201dc4010076) (w 0x11441ac83f9042a 0x59601d83751706 0x16cc6088b6f1255 0x1742046c5ab011a)) (q (w 0x98451a899b0722 0x16cc6088cf316de 0x19cc1a38211037e 0xb940b2808d0596) (w 0x274098403b8076 0x2e0c22883fd0076 0xf72046c08d013b 0x162c4a2817d097e)))) (q (q (q (w 0x28d45ec826113d6 0x9dc15d8cf31822 0x23416583470422 0x2360ab8405013a) (w 0xbd404ec49f15f5 0x2cf44de88630b4e 0x105c40281f103da 0x59601d808d0262)) (q (w 0x2344de8d3b080d 0x1e742818362842b 0x279c39e82090316 0x2cf41ba837b0ec6) (w 0x8540f782110402 0x105c404815702ca 0x59601d808d0262 0xbe429785570c31))) (q (q (w 0x1d8c16b8a1f1a82 0x2340f78201167a 0x2d6c04e42118076 0x26f443182f50132) (w 0x20140b287f50422 0xec0468131082e 0xbf46228aa28133 0x105c402809905ee)) (q (w 0x161c04cc03b0262 0x2345b28758813b 0x90c1ba41658596 0xb2c5c8809d1602) (w 0x338404c81650b5e 0x27617b82fd0196 0x1d3c343842312c9 0x1d8c3bc865d0d2a)))))))) (q (q (q (q (q (w 0x2f0c454818b1396 0x55c2d78c1106ae 0x27410181ff011a 0x32e04c803b0a5e) (w 0x101c0ec8be91201 0x274101808d0196 0x26604c85870132 0x4c204ec0f7057d)) (q (w 0x6dc094861716c6 0x32e04e80990076 0x161c11f89651a5d 0x4c45948af512ae) (w 0x101404684171626 0xec5aa809d02ae 0x1fd204ec0cb013a 0x1408681231872))) (q (q (w 0x16fc3f3808d101a 0x1cf435d803b1012 0xec370879d100a 0x13cc5364005813a) (w 0x115419c8b05071a 0x16bc2338aa50b5a 0x14bc04c800d0076 0x1cbc08086b082cb)) (q (w 0x1c0c1ba827f126e 0x25942af872106a6 0x5943ac86bb103e 0x4c42028b13013a) (w 0x1a40468005082e 0x7fc63f421182ae 0xd5c48085af1822 0x1c40f89650e42)))) (q (q (q (w 0x105c0988099001a 0x182c59e4215811a 0x3ec17c82fd05da 0x1fcc4b2871b06ae) (w 0x1c10882150b7e 0x2c4c04e8099001a 0x1420b8131080a 0x1aea108c157011a)) (q (w 0x20642df87ed02ca 0x105c098809d0422 0x105c0988587000a 0x219468e4211800a) (w 0x8561dc866d0c1a 0x18343c580df057d 0x200210cc1570cda 0x158c10983c1133e))) (q (q (w 0x182441a89070d12 0x2bdc15f80df02ee 0x84438882150432 0x142028b13013a) (w 0x8460ab8069011a 0x1ff432c87110c59 0x55c002809d080a 0x1c440b242158422)) (q (w 0x206c10a8af50d76 0x105c098809d0422 0x59436e4211800a 0x4c404e86bb0b7e) (w 0x161c3728005082e 0x85600284170262 0x124406f82bf0db9 0x85436f8cc9190e))))) (q (q (q (w 0x101458982110dda 0x846046800502ae 0x1a3448387110339 0x55c2028b530a32) (w 0x59439c419d811a 0x4c435d85bf0e22 0x8440ce8741082e 0x10140028b13013a)) (q (w 0xf043cd419d82ae 0x1c440b28af70f46 0x16fc3cc86bb0432 0x1e9400284170262) (w 0x55c36a80690f42 0x1604e819d0e62 0x2cf40e780df14f5 0x4c40f9841715ca))) (q (q (w 0x23401d8157080a 0x27600282cb03ea 0x7fc6088bd50395 0x26404e82391786) (w 0x14165803b0ce6 0xc741b98178813b 0x235c11c802103fe 0x4f433982cb011a)) (w 0x26642c540218132 0x4f401081f3167a 0x101400282cb013a 0x1604c808d02ae))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312459644815663563120083462258719),(2,131954348523552),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(10,1188999232510689289),(11,12550824087),(13,1094496220117393614),(14,11678310537),(15,7674741838959682371724),(17,133603213303943),(20,133604018970759),(21,102815948267667),(22,1982578),(23,71946493676246668789299004826024402958),(26,14362001441),(27,454634856505781752285016908601761049657410),(28,8377647825138995449960361045000223),(29,16107970753),(30,6494033124651959435403),(32,138551015923884),(35,16308985934),(45,264946674421302465400494309390),(46,4908818527213859088539534682742806),(50,1058448728715944075),(62,68010010295535138146623521),(63,6494042137350181625991),(64,932325396946477086),(67,932325396946477102),(70,16980508865),(71,986391134476689543),(72,932332544376094855),(73,932341339932188702),(74,1080969473349263407),(76,16107708554),(77,41875428490876226608705872226968625199),(79,9335110971468977643707),(82,9298167939323516395550),(89,968361891486417031),(90,968376734893432967),(94,6368958896100940945220405467365416),(95,64983157415066882464210958),(97,127242468005662085500534803),(98,66498742218955219549765772),(99,116562393989269),(101,1080970025924550813),(103,133605830647955),(105,131955825115286),(106,105563720744993),(108,50180425894265383641185104880162127906),(115,76170370379994962885828640),(117,14462634676551925514246),(126,1950141105245118478),(128,1072082975572320985181528924174),(130,38884462597017226742409589121752621094),(131,1139531114798710923),(132,123616354638624696568184866),(133,34155733468823776454246414),(135,96718677764131256539545629),(136,309519165923789313519502458912),(139,12885614656),(146,57491443542417847953778846112267059206),(152,1425454),(155,986391134141218973),(163,58034269161203918065491990),(169,5866771760855215292440),(170,212523165492200682788326650029407069528578917757329434),(171,1581134),(172,133606837542990),(173,1013428124329853073),(174,71333560175304735051579531),(175,14362828878),(176,2974031),(179,1053937981860438159),(180,554659706595213737088952827937),(184,37782510941170765608124448),(188,106115422879912),(190,73148720008355277063020683),(198,23879015370789649801011222),(199,123154966519841),(200,626470808524578760987141374156),(204,9298240005718076661856),(210,1008911880117420065),(211,8965964399368870273158),(215,1094478076094636166),(234,11946827950),(235,264943046905883796468719206431),(236,91819019944070),(237,94018043199622),(238,98416089710726),(239,124804368777350),(242,14905419600110310195234),(243,92918531571846),(244,95117554827398),(245,99515601338502),(253,1324083581899038726),(254,1324114368224616454),(258,95668787273862),(260,16308986003),(262,106115020144800),(265,9298212975316300472413),(269,869296993805262993),(272,2170465435547780508135207559380998),(274,117660630597718),(278,10994736881380184383498),(283,1982488),(285,1094477525533679767),(287,15705227370),(288,13490340014),(290,8265006121920630620221),(293,12987016787981905813536),(294,1414190210337841178),(295,279806791223248854758038175773),(296,1860030631871299598),(298,1139531116678127770),(303,106114013462673),(309,16912449651),(311,990912328102273183),(314,118211728736391),(326,1012654900665982928595003195398),(329,264943047090355745753244368913),(335,12765709902292852555850),(336,9298239983175673012398),(338,14508844018487257410486286),(341,19646778751849431402987537),(344,133055538421906),(345,47524241745527376853850762416065077262),(347,7870515798429326639639263587983394),(348,827016490425324027076103684110),(350,9298239982621621100591),(351,14429929622),(356,1008904734365778016),(357,1532070),(358,14429888659),(360,133606837543093),(364,132504104689838),(365,1089973376486105234),(368,86444025976190899132301334),(371,102815746941075),(372,15643109221273224757268),(373,12550742151),(375,87971601760391),(377,102816082477194),(383,34458075608697675058839570),(386,37781108803955435071840278),(388,968361891486474385),(389,8966104024150317392006),(394,41875428411633556984606132144085139478),(395,72544183090809514660061227),(396,4612203982417885093917),(397,87421711704209),(400,716157563036729368),(411,7932793586307306094622),(412,1053963273782313099),(413,37782879876059936313393181),(417,708163969013839053447290413078),(418,708167596529302768272017711126),(421,262473513392659557448776220682),(426,508963388043681809),(429,123708950962321),(432,123708481183889),(436,19647258389713345988214801),(437,7362824205291480153206371719323709),(444,240188176272882659873069162527),(450,118209446469678),(461,986391134678147211),(462,12027736550504451858438),(464,14430052487),(465,14430101639),(471,842269349062525062),(475,279803768244540444497489870862),(481,8855491110951476633678),(482,20771479611373918284407259527203119136),(483,1288112508703596558),(484,12175328519691929477130),(487,8670987648569556943002),(489,1085485721522225326),(490,986376289995858059),(494,995415378242396298),(495,599233709255209296722970951818),(496,264946673646399610962581856273),(500,68010231746557456021676174),(504,1080987069696835665),(505,132506252402888),(506,130305953980587),(507,9298167922280885215325),(511,648554082684100624),(512,1581216),(513,1139534414541709485),(515,1135040163111919783),(520,5111558456324505619608756539359263),(522,708167595791243854139286085654),(523,12952805423),(527,139103321710737),(530,10588940040805330313248),(532,8855085735304879136783),(533,1589853135860883482),(536,792357796324581012256233742368),(539,1134975280180633631),(540,132506252443855),(542,1558330689396105298),(543,1139513521673158810),(544,123709286916241),(545,132505379938449),(546,132506252378321),(549,86441406191734919298015257),(551,1139531114798727325),(554,14430126281),(558,12470512451469814947858),(561,827030392371196752716760342542),(567,8929206032956583952584),(572,1139543211641249949),(574,309514329630138468605683433504),(575,27506087995559712257204238),(579,623980117333627604528285425809),(581,557105359801759038414996586510),(594,87971601719431),(598,247614909629780805311978291224),(600,932332544577454225),(603,12765583798203610259485),(605,98967590600819),(606,133055739748507),(622,16242180192),(625,2515266406971510306941989988876316),(627,1094498419207758029),(630,139103053766856),(631,121510733349021),(636,8855419053355559501905),(638,123709890822301),(640,139103053611165),(644,4169428074853841379342),(645,12987016787981636993041),(646,309519165923766780676683456544),(650,12987070831177098764368),(654,1013428127618678984),(655,13825138766),(661,596719441095838764395118460959),(662,26296350451642499535708185),(663,1917155),(664,1982691),(679,1860004240370647054),(680,11585037196439035723823),(682,279807093454649707523289243680),(684,131953946124400),(691,277331515939597768003812868140),(692,307042076882487431396084695084),(693,7383693401798483610300883088785451),(699,139103322120399),(721,1085491220087234766),(722,131957100494895),(730,1012672734756945604285812719641),(731,139101912760501),(732,1695790),(736,224308023312470),(745,14351864145614343323654),(746,309519165923766788373600247825),(747,14499438098204019736582),(748,14315123789751604543522),(749,14942159955973048975366),(750,15089733908562725388294),(751,15089887040847405711394),(752,111527207249060129654824974),(754,3514655),(755,3547451),(756,309519165923766794971811274812),(759,3318029),(761,3547409),(764,123314123386405015691821122),(765,66499000698567076326113426),(766,810742502202245148),(767,3416349),(769,3023135),(774,3547423),(776,3187015),(777,3186983),(778,3186987),(781,14698602643),(783,3350823),(786,19647258394225192691089440),(788,3481903),(791,1085491219684524238),(792,14647165200672710262850),(793,14942313105852063088706),(795,3383611),(796,123709286916303),(800,3350845),(801,80273610948675),(804,1761427),(807,3547457),(808,80273610948709),(809,11806208973589243486237),(810,711649014735487006),(811,80273610948710),(812,8855419042361449373723),(813,15052993570294320398402),(814,1080944184179867760),(816,34156139261164601313984526),(818,309519165923762285324668370958),(820,3481935),(821,3514703),(823,11142342363015744405542),(825,12953542816),(828,309514329630048393312789061646),(829,37782879876059936313434141),(830,29319845682389375690997777),(832,3514715),(834,132504104468625),(835,702641815480746012),(840,986403780672577675),(842,1053922586415644778),(843,1089989319807320214),(844,3383655),(845,4169450608248563826730),(846,3416427),(847,264948790484262719457119920175),(850,968361891486376071),(853,1139531116342493384),(854,133605831123122),(855,14429839495),(858,16309125320),(859,4612172440176452583450),(860,27808651491857247890653213),(861,1982567),(863,3416445),(864,24181431311140196295327758),(865,309519165923766794971609792538),(868,1080982118203474032),(872,34156139261156903793066016),(873,133605092409491),(885,1558361475654434842),(889,80273610948632),(918,23879015370781403396653070),(931,279798327561780294207553093649),(935,837749804301860922),(937,864771402066083904),(938,968361891486384273),(939,927821796849270862),(941,53199193180153943552000134),(943,7018308004812538888719964559761467),(945,1008886590141939808),(946,56220880485825171643924522),(948,1292583126337929242),(950,123617277192009961460531234),(952,4612172457219889520669),(954,16617114724944771795730637837180223498),(956,1134987379708313724),(958,118211594543305),(961,1085491220086784157),(962,1094495120404373705),(963,194071386259504),(965,10551893412126692392977),(966,4169401058206094327840),(1046,133605361377478),(1048,864786795631353905),(1049,12322934001327489499206),(1050,3383583),(1051,2629919),(1052,4612100382582414655514),(1054,10551947470165694996502),(1056,8264979067335235330075),(1057,3383599),(1059,981886980193509403),(1060,29319661219454985995280398),(1061,7707909931336695836263705259753531),(1063,8855148803293056737310),(1064,3481963),(1065,116562259992721),(1066,309519165923712734181814820878),(1067,11806425149669892284448),(1068,14206428078128464511811598),(1069,8855301932278463569979),(1070,109412398870107956041179215),(1071,12482961466),(1072,27808651527886044909617183),(1074,10551947470165694996494),(1075,86441775180659589822799886),(1076,11142315338119512449038),(1077,1008911880251637793),(1078,1094477525801844870),(1079,1013406134097330321),(1080,34458075442046894512341010),(1081,118208171557006),(1082,13423141001),(1083,118211527385238),(1084,2170378777931900061016850704842769),(1085,309514328670813196232205615135),(1086,34154552733070276633559054),(1087,14508844000472858901004302),(1088,19647258394216945615552526),(1090,3121505),(1091,963850593868234838),(1093,3514721),(1094,29319845722916825407553565),(1095,309517654212968340240143351840),(1096,27505460743210812423012383),(1098,132506252288160),(1099,15348200029416728420384),(1100,1292586425543950368),(1102,3383643),(1103,2892123),(1104,2842939),(1105,3416379),(1106,2580767),(1107,1925166),(1111,139103322218696),(1112,76472638732920062094139546),(1113,10671579283),(1115,10738720915),(1116,3547439),(1117,5801323809674264364125649811922976),(1118,11584825526706189361181),(1119,2892119),(1120,932333094467510411),(1121,14315123807345938333762),(1123,8966085996557735444614),(1124,842270997591875723),(1125,4543735173391625697801987450568840),(1126,986391133402873998),(1128,7084265876919165763648),(1129,82473171107974),(1130,788217356300238987),(1131,842269348257251467),(1132,932341340804694166),(1134,19647258394225192422604814),(1135,986406526632845459),(1136,3383631),(1139,3416411),(1142,87421711687819),(1144,12685058214),(1146,1134992872366907451),(1147,837755299443515453),(1148,124805241299082),(1149,87421308977238),(1151,118211795402899),(1152,1982678),(1153,837756402579324955),(1155,3481969),(1157,1135030266030686301),(1158,1135039063399211180),(1159,94905289007684416478355482),(1160,19647110820272602746191886),(1161,8634062630277010899082),(1162,4612100385331260882976),(1164,1715904447336759322),(1165,1859759),(1166,29922832695026112912244742),(1167,11142315338119445266446),(1168,19647258394225192691040270),(1174,1080959577744744497),(1175,1080943079768596527),(1176,14020088508102268911676),(1177,118211393167510),(1178,1094495120404332698),(1180,123709890977992),(1181,123709756711120),(1182,7084252354570109820987),(1184,968389382498336903),(1185,7084387452663326171179),(1186,1090000867967975594),(1187,123709286899872),(1189,720663361889640587),(1191,9298172442926768193692),(1192,133603213525146),(1194,7932901688646181142558),(1195,14362574876),(1196,1711436584052072477),(1197,1013397337668722827),(1198,995401083450130588),(1199,1657386792527863881),(1200,133605361377430),(1201,14430126286),(1202,309519165923789306921090285597),(1205,120410617782426),(1208,133605831098555),(1210,18136064199188913963876366),(1211,1292566082363932698),(1214,12323393359143632035854),(1215,986391685037965471),(1216,13356005721448725102666),(1219,29319698112917294823981070),(1221,4543774792309250200223153719959688),(1222,12765709902292852490266),(1223,29319845736440270149648410),(1224,94904624852840169098043423),(1225,29319698112917294823981078),(1226,1657386792527863887),(1228,1094503914617913483),(1229,97318457368710),(1230,932333094467453073),(1232,932332544376094859),(1234,15791088502777569320986),(1236,14430126215),(1237,133603213557928),(1239,24181431311140196295327761),(1242,9298140900131283918875),(1243,118211594535112),(1244,986403230916870298),(1245,7600923328665922953231),(1247,9298212957725321977899),(1249,856720401243413320762238025787),(1251,981886983818403975),(1252,15906644173),(1254,202868284817500),(1257,16107765927),(1258,123158188507169),(1259,123158188392481),(1260,29319845686895725909377038),(1265,100953238753930244409393231),(1266,34155069322960336895287313),(1267,16308756627),(1268,1228851),(1270,208922041360444),(1271,123314123386405014953541657),(1272,968361891486392462),(1273,229256563753020),(1274,648580475593957425),(1275,309512515282083774287235506190),(1278,309519165923712737481087778833),(1279,123615100291544634567647238),(1280,562999986703786013),(1282,19647258430245742634549270),(1283,4169450593403881996358),(1288,229256563884092),(1289,132502829457542),(1291,120960977616923),(1292,14429634643),(1296,1089990971021230278),(1297,1558361475721682970),(1298,100953238983591281860141130),(1300,14429634631),(1302,4612122918174683791392),(1303,8966104026352293486731),(1304,1058466873409495179),(1307,29319845686869884500394006),(1309,1058449279075721355),(1312,1089990971021205705),(1315,16308986022),(1319,37782916796570231252451357),(1321,11806479192865622130720),(1322,11806479192865622065184),(1323,1139539913106481325),(1324,102815478497427),(1328,1135040163112190152),(1329,16980213960),(1331,11806479192865420779552),(1332,986399382491603098),(1333,1089990971021189321),(1335,123616834470152191827386402),(1336,34458075464564892649193490),(1337,1711436584052072501),(1338,117269494144196338226946082),(1339,1094503916765667467),(1340,16309215379),(1341,16308986006),(1342,37781330205425513064038426),(1345,11806208973589042167833),(1348,309514329630133965006056054801),(1349,34458075581661781965504552),(1350,1504313881274138638),(1351,1589821252104241226),(1352,1013430876330262673),(1353,3579078221848289452046),(1355,103366643761299),(1358,19647258443765338347929626),(1361,98416425255046),(1362,1094498968963571890),(1366,11806208973588706598929),(1367,1135039063399309484),(1368,968376734960574611),(1369,968361341193633816),(1371,8929061896873693036678),(1372,2089335797133173826439968242941962),(1373,309519165923789295375412863002),(1376,132504104689837),(1377,14430052502),(1379,1135039063399170237),(1380,8929061896873693036687),(1381,96718677547955175890878481),(1383,8929210537655454359691),(1384,11745280135),(1385,11141374090),(1386,1089992620221554834),(1389,1013431426086076573),(1390,14362927238),(1392,720663362090942603),(1393,14362869824),(1394,927828394320977935),(1396,1657386790581305361),(1398,94018915721354),(1399,7600896314770914394139),(1400,8855274911783164182555),(1401,12987070831177165439005),(1402,16107880560),(1403,12322934001327489499150),(1406,7600923336362504347663),(1412,986391134678106271),(1413,788217906391597191),(1416,995415378779332754),(1417,1080977169931051089),(1418,9298172442926029996188),(1420,1292601819042373692),(1421,12322906976431257542726),(1422,12322906976431257542670),(1423,968361891486474387),(1425,118208708395143),(1426,968370137823658119),(1427,968361340858089606),(1428,14362820666),(1429,968361340858146959),(1430,968383331963191431),(1431,510083890325488161882828259462),(1433,1974499),(1435,8855491084563197567006),(1436,711604477467279377),(1437,10604142622),(1438,1135040163111927975),(1441,86867928686625),(1442,132506252443860),(1443,12550586515),(1444,117658348216350),(1445,12765628834750780792858),(1448,14429937811),(1449,9298140884736309698590),(1453,14161494195),(1455,1080981022584717456),(1456,9298212923638247186507),(1458,1482918),(1459,14161494166),(1462,67705712670180088998838368),(1465,73148720008353628869181578),(1466,113810192195719),(1467,968376734893326470),(1470,12987016787981637378080),(1472,9298140883638609731611),(1476,981899631557959818),(1477,8043618171438351753274),(1478,15827815375332908326944),(1479,73148055835488382084071558),(1480,1171591),(1482,87971601817747),(1484,7084252339176946802713),(1485,7121168378859754864656),(1487,788217906391654539),(1488,599235522865317664702025842832),(1490,96217938935946),(1495,12765628834200420999194),(1496,13355924648408021327914),(1497,190773656780860),(1500,1139543211641364653),(1501,963879732268687506),(1503,102816351092904),(1508,1135040163112263880),(1509,133605361377415),(1510,309519165923789306371401580573),(1511,1012654900665982928595003260938),(1512,990912328102273181),(1516,133603280773290),(1518,16308985991),(1520,102815881289863),(1521,37783101309046414865981457),(1528,1135040161434206343),(1532,1053941280395296874),(1533,1914091969341423633),(1535,846779546028318867),(1536,98967590625448),(1538,80273610948723),(1539,14630674522),(1540,981870484633411611),(1542,12483190842),(1543,97866333896838),(1544,12081004712),(1545,16980517057),(1547,8265123242997524987979),(1548,12322888955985366671374),(1549,15704416362),(1551,264946977058585753522872246294),(1552,1974318),(1554,1008905284121591904),(1555,711654509138894875),(1557,123155906691105),(1558,225322920576877649162462814222),(1559,98967590600806),(1563,133605361377481),(1564,133605361377434),(1565,279803768724178316658479456278),(1566,12322780866295170981919),(1568,11806425149670160719904),(1571,8265069139324829949967),(1572,23878056036510077672480790),(1573,4868357726708106529163214493966366),(1575,981870487519322139),(1576,102816350814342),(1579,86441553675605619815735313),(1581,123315045737123898500644930),(1585,788217906391629969),(1586,106390084321065885076029457),(1587,76169411027718040785748122),(1588,176480005750844),(1589,86446092146665936258908192),(1590,117570471193471488694116358),(1591,7896044218846057586715),(1593,932341340804661275),(1594,1657386790581444625),(1597,8966135553199758000274),(1600,18136064199188363872485390),(1601,4169450602750603288608),(1602,1080943082251624495),(1603,309514329630138465305336471574),(1606,123709823811791),(1610,10551893420373096783894),(1614,37782510941170765541015584),(1615,122406174417886809864421391),(1617,202317723312173),(1619,1085491220019667089),(1621,1878069770600538172),(1624,123709756268689),(1625,86441553765684210439553055),(1626,123708950945937),(1628,1878069770197631005),(1630,133053390643369),(1631,23878683284360327426474001),(1633,176479200444464),(1635,104576695564622343550132250),(1636,9298140877039728304144),(1638,1585388571379499040),(1639,1094492921246892232),(1640,16107069552),(1642,1059696320886729280101571313679),(1647,264946673867810079443064709137),(1648,9799024774),(1649,37782510941182860168790047),(1652,2072790),(1653,16980213929),(1655,12359881541468409315402),(1658,1094495670428688586),(1659,10551803340134145040398),(1662,8855491099955487432747),(1663,7600896314764337471503),(1665,10551974491763392094230),(1668,8929174493463057711238),(1670,14362591262),(1672,16242032718),(1674,12885844032),(1675,986406526565703814),(1678,14631485530),(1681,56080931741719),(1687,16913186940),(1688,56081603305559),(1691,940910601039015841510602686524),(1692,264946977058585738679398121486),(1693,133602676670632),(1695,968370137823658123),(1696,133605831172243),(1700,133605361377427),(1701,1414212750393434138),(1702,1927623107913670682),(1703,986402128519151755),(1706,133605831139475),(1710,13826056326),(1712,8966104026352964985036),(1713,9335065932723656450247),(1714,309519165923708233881460408337),(1715,85771571175457),(1717,133605092483219),(1718,1080943082922844193),(1720,5387097863744825860129),(1723,118211594559689),(1727,69291121041790809157195973726378098714),(1728,14429577351),(1730,5111761502069282085085689812615227),(1731,12765561280206010277919),(1733,27808651527885493341773846),(1736,34458075464564892649193495),(1738,1562831538096660506),(1739,1562782060006031383),(1740,118208238706842),(1747,309508888504624925452580159505),(1749,309517351501898090115840081937)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546962 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5143028cb90fe9 0x162c06f8999192a 0x2e6c38f8b3d14f6 0x105c0f78327101a) (w 0x101409882050542 0x264003808d02ae 0x70401d82cb0146 0x8600286730376)) (q (w 0x840ff82a702f1 0x1d6a010c0050596 0x7fc1788c1100ae 0xdd404c8079000e) (w 0xd8a02bc005054e 0x15c478827d0462 0x1e41ba837b0382 0x1404c808d054e))) (q (q (w 0xc1438f40578042 0xb0406f81c11736 0xbdc17e825f0436 0x121a04ec79d0146) (w 0x8144cd81ef03da 0x4c420b880d013a 0xec002802100ae 0x1604c8007011a)) (q (w 0x8600382771335 0x8341b180cb1855 0xdec12e802104be 0x140c5867306ee) (w 0x1604c808d0076 0xb2c12f818b0139 0x1413482d88043 0x15e2c180048077)))) (q (q (q (w 0xee02b803b0261 0x284a046c57f0009 0x26600282f9004e 0x6ec39e81d70f39) (w 0x2641608105100e 0xc9c1bd826902ae 0xec0fa841706ea 0xb240ea408d811a)) (q (w 0x1415782b504d2 0x34ea046c417011a 0x26600282af056a 0x201402883951519) (w 0xd8c3f3825904c6 0x6dc0bd80f702fe 0x179464a873d15a6 0x154431d863d0cd2))) (q (q (w 0xdd41bd83270316 0xbdc16082cf0132 0xec3ce82fd01be 0x203401086e100d6) (w 0x105c04680051826 0x8620b84dd02ae 0x201a01dc5bb1009 0x105c01080518afe)) (q (w 0x860028c21000a 0x752046c1c70d09 0x2d9204ec0050552 0xad41578c1105ea) (w 0x2402065c09d000a 0x2640658041057e 0x1460982af013a 0x31ac1598b488133))))) (q (q (q (q (w 0x1e64637830e813b 0x16fc20887a08197 0x18144518d0d0196 0x4c42028ae5013a) (w 0x234609815700ae 0x10040df81c50316 0xb0419380050042 0x10202bc09906ea)) (q (w 0x2360028c131582 0x101429f851d00ad 0x14010808d02ae 0x284a010c0050b2e) (w 0xbdc01380050b06 0x1f6a002c02105f2 0x217a010c6e50526 0x16fc32b402781ce))) (q (q (w 0xcbc58c886680af 0x1bb423e86de811b 0x1e5a04cc6d50dae 0x27639b87d50246) (w 0x2002065c123175d 0x17946a6410596c2 0x181434e8bb082af 0x1b84589809882cb)) (q (w 0x15340b0840a8133 0x5e6623873c82c3 0x1f7a0bdc4d10fc5 0x1ea20cec74500ea) (w 0x6de47a8713067a 0x12620bdc17b0fa9 0x6d425241bb9ac6 0x131456a84c8837f)))) (q (q (q (w 0x716197888e8383 0x2e544688ae10ea5 0x4ec3a941c7880a 0x5a40e3413b827e) (w 0x6a438a886b0316 0x7a20b4c7b30dae 0x1411241a98742 0x1eec21187ac838f)) (q (w 0x73e1ed8a2e8397 0x177a0eac4230f49 0x77c2d441d785be 0x126c2618aa30192) (w 0x33d423389a907b6 0x146c2108c5a8193 0xc1a541f38a2e 0xeac0aa400390e2))) (q (q (w 0xe342b985d082ab 0x111c1b0420d8a02 0x24642e542118a4e 0xa1c59c8920842b) (w 0x20409886cf044e 0x1d2210cc0630126 0x1afc2e4821b8b56 0x896143836f0c8e)) (q (w 0x13f43a485811895 0x1d22115c939115e 0x89419781c909fe 0x20404986cf0262) (w 0x11c39880050e66 0x62c53c84cb080a 0xa2452a821a8103 0x193c02383370e62)))))) (q (q (q (q (q (w 0x1cec1dd84b30d06 0x10641f4845308d6 0x132c2028499105a 0x16043a285890262) (w 0x8aa049c5270316 0x4c4049839f008e 0x18e420285890b0a 0x1cc40db82188127)) (q (w 0x140238a790e66 0x22bc2c28743080a 0x86649c801b09fa 0x149a049c4850125) (w 0x24c10c84350102 0x6c61b89388103 0x20668680810127 0x86612e82610ba1))) (q (q (w 0x22bc1d88a2119d1 0x86427485ab09ee 0x86e4838c748433 0x1e6c08a8c270e25) (w 0x16f40e342259812 0x8c62df81c68457 0x2402121c19b0e8d 0x5c54b82b10936)) (q (w 0xd3c2e8825b063e 0x6440d48a6284af 0x100c2d88257028a 0x96c1918a9714ae) (w 0x24020c8c34f0ba2 0x2d1c27b84750376 0x57a0d4c19109d2 0x6a401582b10376)))) (q (q (q (w 0xae202819109d2 0x15bc11a817d16e5 0x644274834f0806 0xfc10c815c82fb) (w 0x9dc165415d869e 0x524437806104ce 0xc7c191801702ba 0x100c2c58bff045e)) (q (w 0x64427484ff069e 0x6442e6802b02fa 0xac29f88ae8057 0x145a015c5ab0322) (w 0xdbc1b6851902aa 0x20d42ff86450d12 0x2d2a030c32d0c0a 0xcf426c81191766))) (q (q (w 0x15320a4c0050dae 0x1be20aac3e507d6 0x57637787010356 0x1d4a0bec1a30e3d) (w 0x143440d419181e2 0x6a62c288190b02 0x161440c41ab903e 0x149c0c581a88377)) (q (w 0xcf427284cb0c72 0x13ac39084e9103e 0x1fac06f8ac28353 0x1c0c3a0844b192a) (w 0x20d410d86e5037a 0x62c08786450c96 0xed4390881f0a4e 0x6a43ed84eb09d2))))) (q (q (q (q (w 0x14fc40d410f9272 0x2b8a087c939021e 0x2dd44ea41a9800a 0x12e210cc0050316) (w 0x3cc04842578246 0x57e202815e8123 0x207a12dc1bd16e9 0x203c40287a1078a)) (q (w 0x8fc2df825f8f92 0x71a130c1c715ea 0x20dc41e4027804e 0x1624496426394a6) (w 0x4c443c87a084cf 0x8fc37288f70b12 0x160413385bf12ae 0x96c0dc8585021a))) (q (q (w 0x71c0d48b750122 0xaaa048c3a302be 0x96e2df819b1a46 0x1b9465a88f70ec9) (w 0x1624098822704b6 0x16fc686823f0f42 0x16140d48091038e 0x11a048c3a302be)) (q (w 0x2d9c4a0425b880a 0xe8c0af426781f2 0x24042d5826082bf 0x2442c2815f04ce) (w 0x57e2c481310b02 0x8640af83a30351 0x3e44a040918122 0x31ec0668a7a82bf)))) (q (q (q (w 0xc820d4c2d512e2 0x16ec39042198362 0x1d144fe873284cf 0x106c29083f084ef) (w 0xa5e1c48cce8523 0x1b2a14dcd77136d 0xf143a942a193fa 0x197432886430d2a)) (q (w 0x27f437042a78ef2 0x52436642a987e2 0x34c440241498dbe 0xab60dc8b948557) (w 0x842157c1bd18c5 0x175c2f541c38386 0x148c44a89388567 0xaee27a8bd0856b))) (q (q (w 0x130c1dd84cb13b1 0x333426042bf8992 0x1b0441a83bb0d12 0xafe15f810d02ea) (w 0x9f2161c3f50ba1 0xa344f742c9843a 0xb3e0ca878a851b 0x64600280f90321)) (q (w 0x2d1416bc4610535 0x1aec16cc4390a42 0xb762c085a30e06 0x162404780291741) (w 0x126c24e82dd0de6 0xb9607b886f11ae 0x1c0c1728a790d75 0x1aec014849c85cb))))))) (q (q (q (q (q (q (w 0x2acc09c86f30e06 0x36045a888d285db 0xbb655982ed0312 0x3662178cd810de5) (w 0xc761768305827a 0xc8607e866d13c5 0x5fc04586fb084e 0x4f437c828900c6)) (q (w 0x256c365831d16ee 0x1bd41768007027a 0x5fe16e870705ca 0xcb432286371a95) (w 0x1b2c3778299155a 0x21cc0ad810d0252 0x5fc37b86f901ee 0x56e16e8707001a))) (q (q (w 0x24b421380f70641 0x11436586fb0dea 0x18c03b808b0112 0x1be416e870702b6) (w 0x2acc0bf869682b7 0xbc2172c26902b6 0x23844f142ed9ad6 0x109c3778aad0c8a)) (q (w 0x60c36586fb0372 0xb9409882af11b2 0x1be416e870705da 0x56c559817f0dee) (w 0x1c1c14c818905cb 0x56c55986f905ba 0x60414482e485db 0x1b2c43781bd0dea)))) (q (q (q (w 0x1be416e870705da 0x126a0c0c15b1566 0x8da172c6f301a2 0x344379814b1796) (w 0x2acc0c381b90936 0x52e0c0817f02b6 0x6040a58d8105c9 0x1b2a0a5c15b1566)) (q (w 0x354378819b0386 0x25820adc6f90296 0x32cc64a86ff01be 0x14842658d8682ff) (w 0x37c21d849b08a6 0x1bfc62b883d0d96 0x56c37b814b0de2 0x5ca0c0c89d106a))) (q (q (w 0x1e1406f8939142e 0x20d40c0846712c2 0x56c11b814b0de2 0x29542d5870a8303) (w 0x1be414481810c8a 0x1c1c11b815b0dee 0xcbc2e4418185ba 0x6060c085b885cb)) (q (w 0x1c2c20d84410541 0x24c150c5ab0a42 0x5fc09885870e0a 0x20d42d681810df6) (w 0x1bdc0a586f10df2 0x8dc16e870702b6 0x1c1c2d682a082ff 0x8dc37b86f905ba))))) (q (q (q (q (w 0x90c365415b82b6 0x14843858441065e 0x1bfc09185ad0b56 0x1c1c0ad87050192) (w 0x52c37886f905ba 0x60437d82370dee 0x1c2c0db85c882b7 0x132c00d84e909d6)) (q (w 0x5fc35e818102b6 0x1c120adc6f9046e 0x19144988c41114e 0x5cc30288350d7e) (w 0x258427580df01aa 0x1bc437c82dd0e0e 0x6a0bfc4cb0296 0x56c0bf818184b6))) (q (q (w 0x6020bfc2370e16 0x1bca12dc15b09d6 0x2f2c53c82d50736 0xeec37d818d0262) (w 0x24d41c7839f01be 0x1bfc41689611272 0x1bc437780d5022a 0x96c086815b0296)) (q (w 0x1bba08ac17f046e 0x1be408a833d04b6 0x8da08ac2370e16 0x56c08a84e90302) (w 0xe845a886f2822b 0x27242bd844d1476 0x11040e483510ba2 0x14840a582dd191a)))) (q (q (q (w 0x56c01581150a46 0xb5c220417f8b62 0x60608a85210876 0x161c37a83550e05) (w 0xb7438381810d96 0x1bfa12dc15b008e 0x19841dd83c117a2 0x1b2c0e4829900d2)) (q (w 0x96c382855f0302 0x1be416e8707008e 0x1c2c0ad814b0de2 0x5fc290841b0a46) (w 0x1408ac237022a 0x1a44be878a8297 0x133426788c282b7 0x12945ca815282ff))) (q (q (w 0xd9c0ae8b430316 0xb20a9c18f0e02 0x25dc67b415d954a 0x63e2d4802c8303) (w 0x8de19882c5061d 0xb212dc5ab0059 0x54c37c42a18da6 0xb5e6c28792858b)) (q (w 0x1b3c39881ad04ed 0x9de37887330e92 0x1bc216ec3ff0d9d 0x6b616e81ad0336) (w 0xb76091832f061d 0x6ea0c9c19312c9 0x1a443d0881b1576 0xe2422f86ab103e)))))) (q (q (q (q (q (w 0x10ec49d41bb87ae 0x6ee2c081bb100a 0x1e840c98a63103d 0x4fc0a288050e82) (w 0x10644dc841b0876 0x6ec2c283a71032 0x1ec00383890716 0x4c42c0881b07ae)) (q (w 0x1c56e41938b12 0x1c840c988530832 0x64e3ed807b07ae 0xb6a0ddc4670059) (w 0x21b401642db8b36 0xbc62cd847485db 0x11ca18ec4610059 0x166c23b43218b36))) (q (q (w 0xcde2d3802c8663 0xb216ac2d50059 0x24d4016433d8b5a 0xd1e2cd85308683) (w 0xb21a5c9710059 0x16bc01643539332 0xd66273802c86af 0xb21b0c59b1441)) (q (w 0x1ab4016436393ce 0xdce416802c86cf 0xb21bac59b1481 0x26ac016437794f2) (w 0xe462cd8a6a86f7 0x29821cac59b156d 0x166c56443a18b36 0xeae2cd84bc874f)))) (q (q (q (w 0xb21d6c59b1679 0x2f7401643b99796 0xfa65ec802c87cb 0x2fc21f5ca470059) (w 0x30e401643ed8b36 0xfe64b0802c87eb 0x101a1fec59b1289 0x166c48043ff8b36)) (q (w 0x100e2cd8d108803 0xb2203c59b1979 0x3554016441194f6 0x105e6a0802c8827) (w 0x342221acd610059 0x166c5c744398b36 0x11466a4802c888f 0xb222cc59b159d))) (q (q (w 0x6c01640cf819e 0x69e0d3802c8037 0xb2230ccf50059 0x166c5e44465918e) (w 0x11ae4a8802c88cf 0x11ba1efc59b07bd 0x8ec016446d8b36 0xb46168802c8477)) (q (w 0xb2023c0470059 0x166c158415982b2 0x6be0d7802c8563 0x172104c2090059) (w 0xc2c016405d8b36 0x8e011802c8617 0x702014c0290059 0x20401641c18b36))))) (q (q (q (q (w 0x326064802c8103 0xb20e7c1cf0059 0xa5c016446f94ee 0x6a60d4802c852f) (w 0xb216cc2d90059 0x24c01644738d6a 0x24e42d87a4805b 0x1ccc3c989910f71)) (q (w 0xa843f344758f62 0x3b440285bf0b76 0x21409381a48543 0x2160c581870306) (w 0xd920d2c0f515a1 0x4ac002831f04b6 0x7a40f581dd075e 0x4ae09c813d034a))) (q (q (w 0x16240b68955088d 0x4f409581dd0282 0x244a095c1a50272 0x9ec52c41398376) (w 0x69459380ef0312 0x4ae0958d3f0256 0x696151829d001d 0x76213dc12911a9)) (q (w 0x16da0eccb2511aa 0x1c52151c5d10ae6 0xcee3dc87ad0676 0x2db20a9c1b102a5) (w 0x2b6c29144778d4a 0x20d4470815a890b 0xb64275801a82b7 0x14fc2808478890f)))) (q (q (q (w 0x12460d882c488f3 0x2c7c47686a50ea5 0x7e00f8498894f 0x1eca0bec1b102f9) (w 0x5f6162817d1732 0x12f662082891985 0x4c3b181b30ea5 0x6dc49e87be8027)) (q (w 0x12fe35e82e48367 0x101402384590661 0x33404880fa8663 0x18e40408520898f) (w 0x135e24187410b76 0x13662638b3b0639 0x1d2226eca8f0a31 0x4c41e284e584b6))) (q (q (w 0x1ccc39a873f0b12 0x1d0c2c08745000a 0x9de12d827689cf 0xbc423584e70e61) (w 0xf5c1ec804f009a 0x1426b89d50e7a 0x3341d1865509b2 0x11c13b404d898e)) (q (w 0x16ec3a1884f000a 0x135c39e87410b0a 0x106213bc4050b02 0x9dc1ecc07b10a6) (w 0x125c32a84d9009a 0x13606684c70746 0x9de20c848310a5 0x1b243bc828914a9)))))))) (q (q (q (q (q (q (q (w 0x11c3a7858104b6 0x5dc41a85bb0c8a 0x1d4c3798657032e 0x9dc031807b010e) (w 0x1406680df080a 0x157c116407b8746 0x1e7c2ec86150b22 0xc52043c1d114aa)) (q (w 0x924043825b0b0a 0xa9417180330416 0x215c620809710fe 0x18244838269125e) (w 0x18c0bb88350c8a 0x1b5c1f087b8810f 0x25e3d887930df2 0x161404b81ad010d))) (q (q (w 0xe8c00280df1062 0x160420280470262 0x25e12d8828810f 0x35b43d28881065e) (w 0x18c06f80870f76 0x16040028131012a 0xe8c1858405008e 0x21e026807b0b12)) (q (w 0x1e842c282271835 0x7d4165820b8b76 0x21aa116c87f054a 0x21c116818b128e) (w 0x16042c48131012a 0x13403d800501be 0x2d6a026c48300c6 0xed44e982f70596)))) (q (q (q (w 0x13602685810832 0x1ee41e81230ed1 0xc741c683370481 0xf341eb85890562) (w 0xe8c670804d019a 0x2eea026c4c7019a 0x136066804d092e 0x21e0d981b70f25)) (q (w 0x6ce400807b0f51 0x45c09885bf0355 0x11c2c48087038e 0x1204588832109d2) (w 0x14840c581b90996 0x1406684050a4e 0x23ea0d5c04d01ee 0x3dc06681c70662))) (q (q (w 0x120c31c41b7809a 0x25943df41ab8356 0x1ecc3dc87bb0f26 0x9843db422d8e2a) (w 0x120c23842418b7e 0x3cc06680568493 0x1252130c1b7009a 0x92213bc51b117e)) (q (w 0x96c1204249819a 0x4fc0e081850316 0x140d5824907ae 0xcc40458131036e) (w 0x1342c280cd01ee 0x3362c082610b12 0xb2a0d5c76d06d9 0x7c60f881b797c2))))) (q (q (q (q (w 0x52120c28b0b29 0x74400c80b70566 0x9c40bb8175014e 0x22e430685f30202) (w 0xa2c28582410d62 0x95a00ac28b0f0e 0xa7a00cc38106fe 0x1cd2053c38106fe)) (q (w 0xdfc00c84b918e6 0x8443e341018702 0x3540cd819f0db2 0x66e0c587ab0e6a) (w 0x1c5c113832d1539 0x51409a80d50f2a 0x143d5810d027e 0x115428e42418f96))) (q (q (w 0x115423942498376 0x1f0a12bc1bb06b2 0x1f2412b82618b7e 0x1f0c2df87c884af) (w 0x1e5468187168517 0x3dc23781cf0e6a 0x1f1c24d864301be 0xa7e30d81bb04ae)) (q (w 0x1f42159c3b90515 0x1f2c4c0830b84b6 0xa2c1c1829f062b 0x199c34e866d0c1a) (w 0xdfc12b87c71066 0xa7e159837d0f9a 0xa7c159c5850f81 0x1dfc1448240863b)))) (q (q (q (w 0x190c1eb83410b12 0x1f0418e837702be 0x1f3414581bb053e 0x16040afc0050f56) (w 0x6342c1877e8483 0x1cd40cf83f901be 0x143d5837f06fa 0x1f040af82570f8e)) (q (w 0x3dc1fc415f8482 0x57e145815f033f 0x9061c0837f09b9 0x30f40ac82e50f29) (w 0x143d5837f06fa 0x1af433f866909a2 0x57c3e280a7113a 0x1a7c208879482b3))) (q (q (w 0x15fc2c087cb0f82 0x1dfc0ac873501ee 0xa2c1c083830b06 0x1f440af87c509a2) (w 0x12fa0acc7c704b6 0xb6426584b3113a 0x143d5838106fe 0x564145815f0f8a)) (q (w 0x95e3ca825b0fa2 0x10141b3801b1689 0xb542bf80470a5e 0x57c145815904ae) (w 0x1f44677840882b3 0xdf4290825b0836 0x5643e6838306fe 0x95e0af84050036)))))) (q (q (q (q (q (w 0x54c12084d10615 0x1eac12b87c70846 0x5643e687c5000a 0x9060af87cb008e) (w 0x57c120852f0351 0x1cd40cd8c488483 0xbdc06f80f703ea 0xa2402382d505f2)) (q (w 0x1eac12085870efe 0xa2c0ac87cd000a 0x1cd40cd847e8483 0xe041bf80630116) (w 0x1e540af87c5000a 0x1cd2045c7c10482 0x12e400c810d10e6 0x154c04586a10d02))) (q (q (w 0x1f2c1bb82270c86 0xe041c1837f0566 0x57c3e282410f2a 0x22e3e080910516) (w 0x43434089a50e2d 0x3dc69f810104f6 0x9043ca80050f56 0xa2c3e0815f0f8a)) (q (w 0xe0c1bf83148203 0x21442c381590f9a 0x40439a80190cfe 0x57c3e282410f2a) (w 0xddc321808b0efe 0x22e14587c10122 0x16fc3e1801b0a41 0x10243e3841b0f92)))) (q (q (q (w 0x6433f86691066 0x57c3e2837f06fa 0x22c20282410f2a 0x2ab2080c1590f9a) (w 0x1b6434182990c9e 0x6e40de84b90e2e 0x3dc4398187021a 0x143d5838106fe)) (q (w 0x9043ca81590f9a 0x40439a815f0f8a 0x21cc3e1418784c2 0x239c25c85bf021a) (w 0x61c3e388330cce 0x1f141c0837f06fa 0x5643e6808b02be 0x4063e481010e6a))) (q (q (w 0x256c36c892d15d1 0x2e540798643173e 0x143d581b90306 0x1c5c08688e10d4e) (w 0x1cd41c084b90232 0x103c33388e70032 0x1f34045810100c6 0x1f141bf837d02b2)) (q (w 0x66120879502be 0x643e380a70615 0x18c207866711ce 0x57c3e2808b0202) (w 0x1f2200cc37f06fa 0xcb445e408b8b76 0x660458018814f 0x22e0f882eb1801))))) (q (q (q (q (w 0x406037812102e9 0x56600c80e1179d 0x214461e85371761 0x57e1e0867f0cd2) (w 0xcec4c684870f65 0x1efa0c1c7330246 0x151c113818304b6 0x61e22085208307)) (q (w 0x26345f187b30dae 0x1eec12d82970f7e 0x57c571801b0306 0x12bc20287330246) (w 0xf041138d150f6e 0x151c20285a482bf 0x6fc47687528307 0x90668a825a8337))) (q (q (w 0x1b5c26889d70cf9 0x1924243819b0f66 0x1edc20285bf038e 0x66e18d819a84af) (w 0x9043df82570675 0x151c20283070306 0x57c1e082271a2a 0x2e175800a82bf)) (q (w 0xb54099812f181d 0xfa41a4834d0016 0x1fe14e807e8017 0xf3c1918ac70ab5) (w 0x4be11e83db0afe 0xc220c1c45f0719 0x25dc0b94241836a 0x1b5c0ca873284af)))) (q (q (q (w 0x9120cac1ad0df2 0x69e193880d034e 0x2cba0d6c12304ad 0x49c00680090636) (w 0x23b43bc400981da 0x1faa093c31b037e 0xc0c08442458556 0x4263298a8306de)) (q (w 0x221a130c0190ee9 0xa2e176815d082e 0x71c0ae841303b9 0xa2e2df85bb0516) (w 0xa7657a8cd108a1 0xdbc1b6820f0179 0x29a14fc64f0bce 0x318a155cd03114a))) (q (q (w 0x33441bb41b5836a 0x15ac5d842b395ea 0x4040ac42e58782 0x6411042eb82e6) (w 0xbb600c85da8443 0x138a184c0190bb9 0x64318430b8032 0xc7600c8632862b)) (q (w 0x196a190c0191185 0x642e943318032 0xd2600c85d68677 0x27fa01bc019006d) (w 0x6455c434d8032 0xdf600c856686b3 0xf121bfc01918b5 0x6464f43818032))))))) (q (q (q (q (q (q (w 0xe8e00c8c6c8707 0xba1e2c0190ad1 0x644f7402f8032 0xe600c8038879b) (w 0x17e21e7c0190959 0x640f943e18032 0x18600c806083e7 0xa320bfc01902fd)) (q (w 0x6400a428d8032 0x662028046802b 0x874005c00b08d5 0x37c0d7885906ca) (w 0x7d412d81ef03da 0xf941f5837b0822 0x1eec0cb85590262 0x4c40cbc19d000a))) (q (q (w 0x153a204c7450ab2 0x1022207c645021a 0xacc014801908ca 0x1d12014c707093a) (w 0x3dc0988707032e 0x6601480190ab2 0x892014c307038d 0x140cd419782da)) (q (w 0x8963c185228337 0x1322014c0e70051 0xf5c09f8d4f019a 0x1b9443c881881cf) (w 0x64c2c28c8511ee 0x10143d087b70e42 0x4c409a810d000a 0x19c00a41938b12)))) (q (q (q (w 0x5636b87330f66 0x64e0e385bf0325 0x16040dd8405008e 0x10140238b66860f) (w 0x39c1eb84c9009a 0x11c21a8192809b 0x16041c48387080a 0x14343d14193809a)) (q (w 0x10263c987a50f52 0x191435e85c90861 0xb04204830f0c6e 0x14bc2c08131031e) (w 0x35408685850b12 0x39c00685fb0996 0xf5c0c986ab010e 0x10140238005060e))) (q (q (w 0xb82026c04d026a 0x64e28c86930c1a 0x1e8440f828914f9 0x4342dd8cd10416) (w 0x16240988581009a 0x354002804d1a2a 0xe52105c005027e 0x1c2648307819a)) (q (w 0x104e02683d7001a 0x104a105c5890416 0x82e1058589026a 0x1b5c00a842f0f65) (w 0x54286826a802b 0x21ac60d8cd10262 0xc8c1198040802b 0x140198015064e))))) (q (q (q (q (w 0xf641cf8466802b 0x33417c84cb002a 0x1064998938802b 0x117c07385810029) (w 0x3340208347025e 0x5141eb84c50d22 0x1624026820b08b2 0x334458849c802b)) (q (w 0x11640a2869104aa 0x10600a804d07ae 0x1df427640e78826 0xc1c260412f8756) (w 0xf5c0068007025e 0x39c0208015009a 0x1624020804d0456 0x1060dd84c2802b))) (q (q (w 0x5b401485bb0035 0x4144da872c809b 0x4be2f0859481cf 0x82e00284370f7d) (w 0x1f8a119c1ed06f5 0x216415e80750b02 0xd94005821d0c4a 0x7d410280df03de)) (q (w 0x8cc1f583e505f2 0x143df82d5064e 0x6bc17c42338262 0x8cc0d7c2d507ca) (w 0x414375818e8467 0x200447385870a5e 0x1de40b9839b0c0a 0x8ec23582e7021a)))) (q (q (q (w 0xb541f282f901be 0x319a119c0470466 0xaf4376812705a2 0x8e40988625197e) (w 0xc9c09e8325043a 0xf940d781f50ef2 0x1d24023836307d6 0x143df82d50466)) (q (w 0xf9446487788467 0x1d240c582d506c6 0x21a105c2330416 0xa2119c13d0252) (w 0x1d2440f804d05b2 0x83c1238a70809b 0x1efc21b804c8477 0x82c3a487a9000a))) (q (q (w 0x2e0443c404d8b02 0xa1c3d48729010e 0x6e411242478f7e 0x1f8a123c24704ab) (w 0x21c1ad86b90782 0x329c09384cb0e52 0x26fc02682470dda 0x15fc41285830262)) (q (w 0x200410587a9000a 0xcd412685ca809b 0x91e4a187b8824f 0x320a126c423057d) (w 0x226443242bd8abe 0x140415142d189a2 0x10b40bf42a386ba 0x19040f1833e85cf)))))) (q (q (q (q (q (w 0x134426783cd051a 0x184419041e381c6 0x1034205839d077a 0x78c28c868911c2) (w 0x40c1b8836d051e 0x404432817701c6 0x12ac254864f0c1a 0x26520f1c4231526)) (q (w 0x13442ca828f078a 0x1a4c3588b1d0a32 0x12ac25481e30cda 0xf142c941e38846) (w 0xc1e33686b11636 0xc04081883d067d 0x193c306836f06e2 0x180c0b94307860e))) (q (q (w 0x564184811d0b2a 0x19041ce830703c2 0x133c0bf83cd0c22 0x12ac25484d109a6) (w 0x78c039806f0846 0x146444f812483c3 0x35c0618606824b 0x220412985ca8187)) (q (w 0x1afc539876d03ca 0x103206bc1770c0a 0x1e4a129c2b909f2 0x3aa183c7b10246) (w 0x2c7c23b40eb8692 0xd261e88a68867f 0x359c36b81a10e29 0x3d40c580b28343)))) (q (q (q (w 0x3540e181948167 0x2754059800501eb 0x2752059c0b3000a 0x36621b1c00501ea) (w 0x68c08a439d8316 0x4fc096813b0d0e 0x237c0598005073a 0x12443a9413b8316)) (q (w 0x237c05980050ec6 0xe761b1813b0316 0xe740c583d513ad 0x4ee1b1813b000a) (w 0xcfa1cec00502f9 0x129a1dec39d0316 0xe74002818b02a6 0x85c0184153877a))) (q (q (w 0x275a018c0ab015e 0x13f2055c00502a6 0x1214291801b06ea 0x2bc0d0814a815f) (w 0x149a057c18b000a 0x4ec05781538316 0x8442fe40af8156 0x7ac0f481e70346)) (q (w 0x2cc002818b0ea6 0x23fa0d1c18b13e2 0x156c5fc40ef81de 0x1974144890d10aa) (w 0x7ac0f481e70ef2 0x1d4c0ef81db0e9e 0x18c041813101de 0x14220841f0346))))) (q (q (q (q (w 0x52c224841b0166 0x4ec0a9843b1712 0x1d52055c0af0156 0x2bc055818b001a) (w 0x140e180d4801b 0x340028195001a 0xd7c1ae800e8157 0x3be13e8130815f)) (q (w 0x3400280ab13a9 0xe7c0668498801b 0xe7c1c640ab9266 0x62c182800c819b) (w 0x35c43a9413b86c6 0x62c00683631562 0x1f20a5c0b3000a 0xd8c55887530386))) (q (q (w 0x2cc002818b001a 0xe74006c13b0296 0xcfc0d884a680fb 0x3403e82c513ae) (w 0x360c5800506c6 0x4c203ec0df1a99 0x21043fa40b3845e 0x4ec53e880c8277)) (q (w 0x54e14e865c8297 0x68e0e981d104e5 0x1eb20e8c281053d 0x9c20e9c7b11966) (w 0x1e8a0edc273062e 0x16520efc79d198e 0x137c28c41e78846 0xf340f941eb883a)))) (q (q (q (w 0x7ac18085df042f 0xc1614681f2845f 0xda20f3c6a703cd 0x1b6c3f18317865e) (w 0x130c1a48182867f 0x8bc5294183826a 0x7ce1f081f28693 0x144c1f0831d01ad)) (q (w 0x18206bc48f0942 0x2bc42fd8cf70996 0x1dbc409829d0e4a 0x5b403a82bf0846) (w 0x62c5488194853b 0x5542b0858e863b 0xd76634836c82ab 0x4ba055c0ab09f9))) (q (q (w 0x19c21afc28900ea 0x772184c45d0612 0x3220eec18f0672 0xa1b1c24b0996) (w 0x310416f828f052a 0x228c32282dd14aa 0x20f412b8605106a 0xe091832f04c6)) (q (w 0x294c52a80b90475 0x228c32282dd0622 0x48c1978605106a 0x3e41ed874e8477) (w 0xd061fc83410c36 0x57429789ed0191 0x228c35f830f0582 0x18603081748193))))))))) (q (q (q (q (q (q (q (q (w 0x44c26184eb0e29 0x1d40734369821a 0x68c01740e78fc6 0xb1c061402f9172) (w 0xcec1758a6f08b6 0x133c0bf8331051a 0x1bc039812503c2 0x30e25581e30952)) (q (w 0x212a092c1d50f2d 0x30820bfc519110a 0x167417241a380ea 0x756473869d0196) (w 0x75430282eb0e05 0x133418a83310d46 0x306c40787670a56 0x1084091858d0b76))) (q (q (w 0x68c36041d5883a 0x7540918c1b0782 0x170c2bf8c0d0806 0x19e40d1840283ab) (w 0x754606826b065e 0x21fc19d82b68347 0x181429d83990d7e 0x47405f8345031a)) (q (w 0x4c467f8d390242 0x15fc3d183c10b06 0x1e5c3d0874d0f3e 0x96c01387a909a2) (w 0x14dc0b240bf82da 0x4c44df80e71966 0x207c3f188250b06 0x361a073c25b0afe)))) (q (q (q (w 0x20f434080df1432 0x32ac098860519aa 0xcbc0918587011a 0x49c117411d89a2) (w 0x228c35f86890606 0x20d43b588110e0a 0x32cc4fb8d390c0a 0x48c2c1813100ea)) (q (w 0x4860e3811d09a2 0x114c0b2c0df0935 0x89c43081ad03ab 0x4843ee85830262) (w 0x71c08e84d1065e 0x48606f842a823b 0x2fc0738ce30239 0x8bc37f40bf8346))) (q (q (w 0x47605f8c0681cf 0xbc46e866d1831 0x1d7407341a380ea 0xd3418241e18fee) (w 0x2e408f81f901d6 0x210c1a28175123e 0x294c43d8645106a 0xa7c34981eb03c2)) (q (w 0x89c49082830502 0x12242c1813100ea 0x1f543fb875d0ff2 0x1e6c12d8801065e) (w 0x2fc08e857f0ff6 0x5b408e825b004e 0xf3c1d483a4817f 0x79a075c28d093a))))) (q (q (q (q (w 0x20d4668811d8512 0x48464341e19966 0x229a0f1c4230496 0x7e62018c0d03c2) (w 0x227441e81d50195 0x16c41b041d5906a 0x30c1e783a9074a 0x133c0ea868916fa)) (q (w 0x108c1e08379099a 0x334460d880f0ece 0x30e09184890b76 0x108c1e084d106f1) (w 0x334460d80c3103e 0x1abc2018c0d0b76 0x4c40f084028187 0x2fc0fc8c0d0186))) (q (q (w 0x118a061cc070802 0x1a2447086930c1a 0x33fc144812e83c3 0x7e63d2879702da) (w 0x9ae3d08125114e 0x20d4046811d012d 0x1f8a046ccb300ea 0x1f7c144825b193a)) (q (w 0x2362c38131011a 0x71c12d8ce31a5d 0x2fc046826a812f 0x134415e408d8186) (w 0x1e8c12d87a9023b 0x2892135c7970f4a 0x6cc30484530cd2 0x37c07541b3907a)))) (q (q (q (w 0x7543448b7d0366 0x1abc3bb88170912 0x1334267806f00e6 0x20a421183790d82) (w 0x3ae0918825020a 0x20843af8d97183d 0x13440f1812302da 0x48c12d80eb065e)) (q (w 0x440c40eb84d6 0x19a40ed82b90a76 0x32cc03a86090c52 0x613580eb0262) (w 0x294c41e8d9105b9 0xa3c327860d0bce 0x24c40e286c7052a 0x1f8c0bd832f0786))) (q (q (w 0x96c3ee87df0fb2 0x9ac04b826b0002 0x606180bf011a 0x1f543fe835f114d) (w 0x1812046c7f909f2 0x25e19781771422 0xa7c34c854b0a79 0x7ec50386b10d4e)) (q (w 0xc8430e839312be 0xa541af83a305da 0x46c08f86d1051e 0x38c4af83ce81d7) (w 0x42c47080970d4e 0x1224039839904a6 0x20d434480e6812f 0x1fdc3ae8173140a)))))) (q (q (q (q (q (w 0xa3437f40e7865e 0x5d4445806f16fa 0x39c06f81571a9a 0xa54147809701d6) (w 0x157c26f84db0da2 0x96c400832f02fe 0x13e43ea87fd0f36 0x1fec3fc875d0fee)) (q (w 0x30c0008d1d011a 0x22ec4534001817e 0x96c40680030476 0x151c2bf88090b76) (w 0x200c402879d02da 0xe00087f50fae 0x22ec113823b0359 0x203419785830262))) (q (q (w 0x200c3ce816d04b6 0x23640387f50fae 0x224416e82951515 0x1ec30282231146) (w 0xcbc41e826304ae 0x32c05d830880f7 0x2194080868100e6 0x1ec06f823b1a9a)) (q (w 0x203419786c309aa 0x1224401876104b6 0x8c460b87f50fae 0x201c01d808d1012) (w 0x1e74402813b0006 0x14fc27640018002 0x1c8448180608007 0x1860b6880f0ece)))) (q (q (q (w 0x23626584f50b76 0xc9c47b85b10419 0x3e410082fa812f 0x60c16d8c2f0cae) (w 0x60205fc2a308f2 0x25c05f87211206 0x89c2dd807502da 0x160c098857f1836)) (q (w 0x303430d808d0a7e 0x10042c1813100ea 0x25e22f89b6811b 0x2fe03084e10e41) (w 0xe9c17e801d0159 0x13bc0c1865701f2 0x9fc1c6805f0886 0x2fc65f89210dca))) (q (q (w 0x306c40f8227065e 0x25c2bf861b0b76 0x160c09880750a7e 0x17e000808d181a) (w 0x23640781f3103d 0x18202fc05f0801 0x92a030c4cb09ea 0x2b6211809783c2)) (q (w 0x20d41e686450211 0x240c67b8975130e 0x60c1f188f70e42 0x1d9c407816d14c6) (w 0xba448e40c380c2 0xc9c14a828f0b3e 0x19a4071810301fe 0xedc0b5866102c2))))) (q (q (q (q (w 0xeec02183ef15ee 0x46c48184c50616 0x12bc0b6810d0226 0xcc21185bb101e) (w 0x8dc537404388f6 0x228c0f383310616 0x1b04302883507ce 0x2df423d804302ea)) (q (w 0x2b406183a903c2 0x117c38180c700c2 0x12bc2e185b3057e 0x33442118767101e) (w 0x1abc32b85871836 0x132c04b40438b76 0xc041ae40618846 0xea41bf8a6f0e06))) (q (q (w 0x18408880978306 0xcbc2af80bf0da2 0x1d9c4078043103e 0x161c60d8cd10846) (w 0x186c2dd86af0cae 0x240c09081928087 0x132c27a824b11ee 0x7fc13e40618846)) (q (w 0x13140b5804f015e 0x31c0e6813500aa 0x3c19c803d08be 0x33442d98061034a) (w 0x16ec35786570b0e 0x132c04b403d880e 0x259408886d10e42 0xf440f832f0abe)))) (q (q (q (w 0x10c03180690dca 0x1abc32b85871836 0x430d8c0d02da 0x108c2dd8767101e) (w 0xf2201ec05f19a2 0x198c125811f07ce 0x1a4c0ba886915ee 0x20d442188e10072)) (q (w 0x1d414481e7005e 0x203c3b3803d0262 0x303425785bb19a2 0x100c200800100be) (w 0x6941d9898a807b 0x4e41c683730536 0xd5c14b834112d6 0xee40ee40438376))) (q (q (w 0x1560dd8a370996 0x17e2c3852f02ca 0x1a436a8043021a 0x6ec1bb824d00c6) (w 0x1e9409285bf038e 0x10e2c1816d0f42 0x934039834d00bd 0x1d9c40d85c10846)) (q (w 0x6ec1bb84890b06 0x143c22a84ee80bf 0x96c14b84c312d6 0x108c39240618376) (w 0x37c09a82ab00aa 0x4340dd849b0516 0x26a4297815d0582 0xddc02f80610b0e))))))) (q (q (q (q (q (q (w 0xf402185830376 0x43435b40558002 0x17e0c784c30582 0xd3413083e104ed) (w 0x1bc039811b02de 0x228c16f830e80df 0x28141f0860514de 0x3532039c99302e6)) (q (w 0x1cc06f848f171a 0x137c02f845300de 0x44436884cb09b6 0x161c29788190abe) (w 0x212412d8d2f065e 0x16fc211880f0ece 0x10c02a81c715ea 0x10e000803d0b06))) (q (q (w 0x9343d2853f136d 0x1d43d082310376 0x6341c7837280ab 0x13241fc83bb01be) (w 0xcbc4df406f8376 0x63c160830f0626 0x6ec12d857f0a5e 0x11841dd8c3c80e7)) (q (w 0x9d424f84f3071e 0x4d40a986c9012f 0x228c3348073053a 0x4340ba86050c12) (w 0x6ec14b824d00de 0x35a039c05500ea 0x89c4908a2d0506 0x203c265857f1032)))) (q (q (q (w 0x2b619785bf0ece 0x83c18781d70119 0x22044518689043e 0x181441a8c81140a) (w 0x43439681750926 0x2b426084c30776 0x108420e8767101e 0xcbc2df80751092)) (q (w 0xe5c0748494815b 0x19dc349808d069a 0xa0c14080d7053e 0x15fc40c82271242) (w 0x108420e8767101e 0xcbc2df80751092 0x87c14181d6815f 0xc441b7836d011a))) (q (q (w 0x228c3228689061e 0x2bc0ba8605106a 0x34bc19780ad08a6 0x108c20e8af504b6) (w 0x16fc424880f0ece 0x1cc0e3805500ea 0x401e80430262 0x89c2bf87dc8087)) (q (w 0x1e5c30288a30622 0x1ce0b2817280ab 0xcbc1fa810d00aa 0x160c12d81310fc6) (w 0x34da02ac1bb0f2e 0x1d5c30281cf0d7e 0x37c07c84cb02ee 0x43457783f90082))))) (q (q (q (q (w 0x246c0ae404182da 0xc3c62082c10262 0x181441a88a30c8a 0xcbc3ef804102ea) (w 0x182020c7970fc6 0x132c41c408d821a 0xf0c0c7805f0582 0x96c3f181bb0a5e)) (q (w 0x33542f28072815b 0x23405685870262 0x96c3f1832f0082 0x1e5c0dd837700aa) (w 0xf402187db0462 0x10601d803d8002 0x228c188822700a1 0x1bc08681750c0a))) (q (q (w 0xcbc0b681790fae 0x160c098825b101a 0xf43ce80010082 0x10e01e88050462) (w 0x2a8c17a80790591 0x126c370829f01f2 0x1b1c13f8299051e 0x17c26585c7038a)) (q (w 0x161c297819902ba 0xcbc0dd88091006 0x1463ce825b101a 0x5e4037840f1881) (w 0x203419780510262 0x1f5c3ce816d04b6 0x201402182311012 0x6000803d0082)))) (q (q (q (w 0x4c201ecc65103d 0x80c098404183fe 0x14611c81308087 0x4c202ac0890261) (w 0x9e409840738106 0x20e13480a080f3 0x4c2044c2690409 0x9a41bd408d9236)) (q (w 0x2b613483948143 0x4c2057cba50261 0x2ffc09840bf90de 0x31e13481668187) (w 0x4c206bc2690871 0x235c09840e79a7e 0x76134801c81d3 0x4c2075c2f30261))) (q (q (w 0xe6c09840ff8ab2 0x23e04781308203 0x4c2084cb9f0261 0x2c94098410b855e) (w 0x46e1d781308227 0x4c208fc1d90261 0x4ac0984121834a 0x4ae13d8130824b)) (q (w 0x4c203fc07f0261 0x9a40044139834e 0x4ee0da81308013 0xf4a0abc6af0261) (w 0x2c2c098416184d2 0x4c6203813082cb 0x4ba01ac00d0069 0xc64500416780d6)))))) (q (q (q (q (q (w 0x5be1c88a6282db 0x5e60c58adb0639 0x27520bdc1b90909 0x5e406a417f800a) (w 0x6061ad8d6682f3 0x12fa0c1c21101a9 0xdf42e2418d8c6e 0x64e4578520831f)) (q (w 0x298a0bcc00502f1 0x33424c41a58712 0xf2c35540cd834a 0x4ea066c0cd070e) (w 0x4144d7412d825a 0x26d43a487e30dda 0x13fc29141058e92 0x3600684008277))) (q (q (w 0x64e1c885770325 0x186c20041a58802 0x6b60028246834f 0x275c3b188ed0e3d) (w 0x1d8c07680848367 0x1a4a042c18b16ea 0x66c0be41b583a2 0x634188416982d2)) (q (w 0x1468a41c589a2 0x35e06b849a839f 0x16ec06684690cad 0x33600a80910802) (w 0x97a0e8c381103d 0x3340eacc1b0b76 0x54c2c285b9039e 0x146a0a9c0150122)))) (q (q (q (w 0x168419d898f05ce 0x20f44c880e1051a 0x193441a86371116 0xb1c4c841d78c8a) (w 0x79431383831146 0x75c42b830301b2 0x1c403683290656 0x30b438183e3153a)) (q (w 0x203c40287f9108e 0xa24113816f0ece 0x334460d84010b76 0x73c60685b90b0a) (w 0x3342036cb3b02a6 0x16142dc81cf03aa 0xa2c32b406d80da 0x1c60488015082e))) (q (q (w 0x36603685850a5e 0x7920a9c06d04b5 0x247c1368383050a 0x228423a41d586b2) (w 0x1e4c05d80b91b0e 0x11d205dc0050f62 0x362c30280c11146 0xc1c3c980bb02e6)) (q (w 0xbfa05dc0050f62 0x263428b895f077e 0x239c44586a7096a 0x754313862b1086) (w 0x85419a83330176 0x54c3df855f09a2 0x71c1bb87530066 0x1ecc18387b10b7e))))) (q (q (q (q (w 0x1eec3db87b9035a 0x143c987510f6a 0x1b406c85b90122 0x14e434d40bb8b0a) (w 0x1642060c2890cde 0x1ea42af84d1139a 0x1e743cd828904b6 0x75e2dc87a30f4a)) (q (w 0x201c4128c9d0ff5 0x133422b8d8683b3 0x10b4302833111ce 0xf34070878d02e6) (w 0x15840fb85df0e16 0xcc060866f03aa 0xa2411388170eee 0x21c410380888183))) (q (q (w 0xb0406f80b905f6 0x228c2f28313107a 0xcac06086270c56 0x205c4008a9d0652) (w 0x89c1448091136a 0x5c43fb40b98b72 0xa9c05c8381065e 0x16e41448091000a)) (q (w 0x203c0e840b986ee 0x764113814b0172 0x16e41448153004e 0x1b406c80bb03ae) (w 0xcbc0e240b98b0a 0x1ff432c825b1052 0x75c05c880919fa 0x16142dc80d90176)))) (q (q (q (w 0xe0427240b980da 0x1ccc3a2873d0e86 0x2e405dc7310e7e 0x16e42c2800500da) (w 0x1b406681a480db 0x540d38c048173 0x295440f40c18122 0x33641a86450b76)) (q (w 0x10ec24d80df0829 0x119c1d085210906 0x33420085b90722 0x303406081cf0512) (w 0x334405c806d0b72 0x161429780710173 0x2ac043821480e3 0x9c19e8c8d0996))) (q (q (w 0x6b43df83070abe 0x143c987bb0f72 0x1b405c825b0b72 0x26fa060c0710b0a) (w 0x310454e864713e6 0x2ac04381970812 0x1419e8c8d0996 0x96c01385b90512)) (q (w 0x1c42c2806d0172 0x1af44ac40278182 0x70c31b84cb0e4a 0xcf43748311191a) (w 0x1ff44148cdf065e 0x1e9467e88210cb2 0x16e403880c1004e 0x161403680b904b6)))))))) (q (q (q (q (q (q (w 0x12f2036cb3b004f 0x1d2459b8071865e 0x1ccc3a2806d04b6 0x161400280270e62) (w 0x5e40bf80278b72 0x35a013c581004e 0x9c2dc840101ee 0xcdc17c406d8122)) (q (w 0x1c2055c0f70936 0x34bc3d087b70abe 0x71c11f8af50b7e 0x1b42c2825b0156) (w 0x160401385b9000a 0x267410c84b080db 0x2e544608013010a 0x2dd40be8169029a))) (q (q (w 0x5ec0c040138316 0x1b408b803480e3 0x9c0098071000a 0x2cea009c06d000a) (w 0x73c00980050002 0xd60dd824c804f 0x96c3df82d10f62 0x72c57e8849038e)) (q (w 0x1eec39987ad0f66 0x4c45380050f26 0x222c1b1406d804e 0x295423e864d0e76) (w 0xa2412d87491a1a 0x1cdc3a2873d0846 0x9c03680010e62 0x1b60098005114e)))) (q (q (q (w 0x1eb4183805b0f61 0xbf202dc0050026 0x4d43a981910086 0x14000837700c2) (w 0x4743d840618026 0x8b42df81c700c2 0x72c3db825b0f7e 0x1eec3d687b30f72)) (q (w 0x4c03680050002 0x14bc02f4061804e 0x294686832f0376 0x2cdc19781110996) (w 0x1cf43a1825b0e92 0x1cc439987370e8a 0x4c036800500c2 0xd40e3405f804e))) (q (q (w 0x72c57e884900b6 0x1eec3d687b30f72 0x4c03680050002 0x17c05d805f004e) (w 0x9e002806d004e 0x238412089f503cd 0x28a41278b1b04ce 0x47a01ac0f70ff2)) (q (w 0x17e07b861b1a2e 0x16ec60d80350f41 0x21cc03983f10806 0xbf402f844701a2) (w 0x4c45381cf0936 0x8ac01380f702ae 0xbf402f8446806b 0x17e009815701ee))))) (q (q (q (q (w 0x9c01a82b30456 0x8ac150805e806b 0xbf201ac027006a 0x3dc32480ad1646) (w 0x114c4e1879680c3 0x2274445849b0496 0x21c62086450c9a 0x1b600980051216)) (q (w 0x8ac01380610069 0xddc09580ae806b 0x229c116407181ee 0x1c4002803504b6) (w 0x1400981cb004e 0x143db8231006a 0x114c21e80e680e3 0x21607b849b11a6))) (q (q (w 0x44c453810d03bd 0x92c344889d010a 0x1e5c3d4879b09a2 0x1f52052c3770026) (w 0x1a0444580850496 0x8cc086890b1a9a 0x1446980e70256 0x2940ab80f70026)) (q (w 0x3dc1bb83f904b6 0x1b92052c027006a 0x293c4fe8957025a 0x1e843ed855f0846) (w 0x4c2df823f1a5e 0x29412d81c700e2 0x2b64538027006a 0x1f6c19784d10221)))) (q (q (q (w 0x8fc6978d1d0f42 0x4c45380ad0b7e 0x29412d81c700e2 0x21c4f94071806a) (w 0xd5436b819b014b 0x1efc268824b0d16 0x1edc0cf87b104b6 0x4c01380050f5a)) (q (w 0x1f8a056c03500e2 0x4c3cb87d508fa 0x1a4c01e87f88173 0x2e403580fd025e) (w 0x1b412083f10132 0x2b4144819f04b6 0xd4013800501ee 0x45a01ec01300e2))) (q (q (w 0x1ae01e81c7000a 0xda036c0130a3d 0x2df428a84a3091a 0x155432685651116) (w 0x79c1978a5511c2 0x1e84407838108fa 0x108c12d85bf1a5e 0x71c035828900da)) (q (w 0xde0388035007a 0x4c3d6815f0f25 0x1c042403d800a 0x146434480af113a) (w 0x365425b406b89a2 0x9044398725021a 0xcbc03583f100e6 0x1ff412d83c11052)))))) (q (q (q (q (w 0x1f7c15980f707f2 0x1e9400287bb15ea 0x20840098035004e 0x11f2035c037114e) (w 0x1eec00983f1012a 0x1ac01b87a5000a 0x126c3408a2280d7 0x90439281191a9a)) (q (w 0x3dc3fe84d100d6 0x9c12d8829065e 0xdc3dd87a5006a 0xd407b83f9000a) (w 0xde01b8af5004e 0x1ae01b82311009 0x1dc438f82410551 0x229c4038199182e))) (q (q (w 0x20243fa825b101a 0x1ecc3ce806b033e 0xdc0138013000a 0x4346a5406b806a) (w 0xd543708b2b10e6 0xcbc52a86450c6e 0x1e7412d8649101a 0xd401380130fae)) (q (w 0x20240358289100a 0x3dc00280370f66 0x9c40285bf038e 0x186c02f4027806e) (w 0xde0e186e4806b 0xcc402980db02a1 0x15142cf81550752 0x7942ef830f0bde)))) (q (q (w 0x17fc451869d120e 0x182411183010606 0xb8412b8a050c0a 0x70c48188f70e42) (w 0x143db87410146 0x9c40787670f42 0xb3c10d860880a7 0x206401980530dca)) (q (w 0x1d043db87db0cae 0x34c06f88a70b76 0x4c4002861b022a 0x1ae013801302ae) (w 0xcbc3908243006d 0x3782da 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,67707446821770989517668383),(1,139104395960539),(2,193),(4,927828944950026287),(5,102815746990194),(6,942113),(7,98967590600843),(8,98967590600851),(9,1695930),(10,14698537099),(11,12550824087),(12,1080982120619196528),(13,995415378846400626),(14,11208302639),(15,64987511373633969307369612),(16,4178532937426087400101636972339232),(17,102813934870642),(19,131956429242400),(20,9298140915526728638496),(21,139103321940141),(22,1013431426623324274),(23,1072086299564922611997035716622),(24,62871522038245865408266374),(26,8080642280469920899118),(27,306274901749035666127337926784537113911322),(28,1022662088029581465168818470943),(29,15033327712),(30,837728360670429231),(32,11342766126),(33,11208286254),(35,12550291534),(38,9298244504369499177074),(40,102815813951534),(41,21924598757963012886028987743051503641429939503114),(42,87420772114478),(43,80273610948695),(45,539798076127001435043195510798),(46,3894507404265225618779837653311510),(47,7932937708646771351598),(48,968376185137291311),(50,1058448728715944075),(53,4868320587600233603021454845526048),(55,542282722651911475217882677279),(60,94019452526638),(61,11419252837949405595159451846625899961209319538710),(62,1927573629823041559),(63,6383339152709354840110),(64,1013431422797365278),(65,7600770205733803311151),(67,1135012671697158205),(68,92370185011247),(69,102815881322631),(70,1859630),(71,986391133402751022),(72,1695879),(73,8855301948774091194429),(74,1080969473349263407),(75,3724522571235339584268319479018938555523522591),(77,41875428490876226608705872226968625199),(78,8043708259925788049435),(79,9335110971468977643707),(80,102815612420143),(82,126039814718631634583658588),(83,11584848044704326213661),(85,14429708402),(87,87420973432878),(89,102815948431406),(90,968376734893432967),(94,6368958896100940945220405467365416),(95,1013397337400287278),(97,846779545893888046),(98,66498742218955219549765772),(99,1053936882281472047),(100,1032508189385294014537903071258),(101,104576031409769848825667615),(103,124255217016946),(105,131955825115286),(106,105563720744993),(116,842260551560159278),(117,102814404657198),(119,792727004046802990),(122,123707944321057),(126,1950141105245118478),(127,131953945608238),(128,986391134677852206),(130,41875428490876228158385522648384405536),(131,1139531114798710923),(132,720663362090917934),(133,1013397337668722734),(135,8302030249090315984943),(136,309519165923789313519502458912),(138,123709488103448),(141,842267148361449518),(144,810745249437671470),(146,118210050646062),(147,114859537981668596111482906),(151,34155954793723862473629710),(152,102265923723310),(155,986391134141218973),(156,5111721875293159824528658563309614),(157,139103321718941),(163,58034269161203918065491990),(164,539789010548616072404778049552),(171,14429511726),(172,15089589791725851959306),(173,124829523335493560442282001),(174,1017933926738837618),(175,58032387354604975325405231),(176,1085485721522225199),(178,720663361621123118),(179,34155954793723862473629713),(183,9335034404227193077875),(184,37782510941170765608124448),(190,123158188490785),(193,8301899612269287972897),(195,123709823811729),(198,1418702608272990267),(199,7707625168251290179499273893773356),(200,118207634554944),(201,9335065931074389008499),(202,105563720646689),(205,87421711687744),(206,8855364983772758269967),(207,120410952949874),(208,864776900026048537),(209,17115838884785441999624115487615746079),(212,1017933376915988594),(213,8296297847301297351307029624668192),(215,12617998450),(217,554655171905914080014148837404),(218,58654497756311884297828637389781024800),(219,12550766727),(221,120410953375858),(223,87421711687815),(224,8080637785666051260531),(225,15100780689),(227,14362820694),(231,942144),(233,5801308950768269715189291750260767),(242,14905419600110310195234),(244,95117554827398),(245,12987070831176561827872),(248,12550840455),(252,4868288392391437480103747749535775),(254,1324114368224616454),(260,12550561906),(261,138551015473266),(264,123705796829329),(265,9298212975316300472413),(267,8276094665860160089348510792810521),(272,264949393471234821048244518918),(274,132506251952285),(279,3925101312742167678799194081404364583195639833),(280,14362820711),(287,15705227370),(288,118208171581585),(290,123159664443481),(292,8302021239699152683122),(293,12987016787981905813536),(296,1860030631871299598),(298,132506251944093),(301,2072690),(311,990912328102273183),(314,118211728736391),(328,1080984870673580113),(329,264943047090355745753244368913),(331,118211795861618),(333,118211594559694),(338,14508844018487257410486286),(342,123705729720467),(344,119860928594035),(345,16107331696),(346,132506252435616),(349,1139531115805499549),(353,9335043406478376927403),(354,123158187483160),(357,1532070),(358,14429888659),(360,309514329630138465305336471566),(362,12550824050),(363,5111761502069282085085691826634816),(364,1085491220020125810),(374,1823976541990764550),(375,87971601760391),(376,981901281160478835),(387,8043645209524696244251),(395,309504657042841293923350167569),(397,87421711704209),(414,1745010),(415,41874860400153510006591727773377880090),(417,708163969013839053447290413078),(419,1859699),(420,32156604310669429878189600942421055399524454105113),(421,124258908332146),(425,1058448727105167474),(426,508963388043681809),(427,1482866),(431,34155954793723863614480415),(432,981902930495455347),(435,124259109585010),(436,557139214115542261926719643675),(437,7362824205291480153206371719323709),(442,981902930294153331),(443,14429610098),(450,118209446469678),(456,981902930159935603),(469,121510196109427),(470,1135039059573661811),(483,1288112508703596558),(490,986376289995858059),(494,995415378242396298),(495,579422134970316159343226077299),(500,103366643761266),(501,12550717554),(502,1135025315678052467),(505,132506252402888),(506,120410952908914),(507,9298167922280885215325),(508,120410952876146),(510,1062978718233084019),(511,1135039059506552947),(512,1753203),(513,13825368142),(520,12550586482),(523,124259511984242),(530,10588940040805330313248),(532,8855085735304879136783),(543,1139513521673158810),(544,123709286916241),(545,132505379938449),(546,132506252378321),(547,65894390196772981538078835),(549,86441406191734919298015257),(551,1139531114798727325),(565,102815746965618),(566,8043735295270669844595),(581,557105359801759038414996586510),(594,87971601719431),(605,98967590600819),(638,123709890822301),(640,139103053611165),(644,4169428074853841379342),(654,1013428127618678984),(662,26296350451642499535708185),(663,1917155),(680,11585037196439035723823),(682,279807093454649707523289243680),(722,131957100494895),(730,1012672734756945604285812719641),(732,1695790),(746,309519165923766788373600247825),(754,3514655),(756,309519165923766794971811274812),(774,3547423),(777,3186983),(783,3350823),(788,3481903),(791,1085491219684524238),(795,3383611),(804,1761427),(807,3547457),(811,80273610948710),(812,8855419042361449373723),(818,309519165923762285324668370958),(820,3481935),(821,3514703),(829,37782879876059936313434141),(830,29319845682389375690997777),(832,3514715),(863,3416445),(937,864771402066083904),(938,968361891486384273),(1050,3383583),(1051,2629919),(1057,3383599),(1059,981886980193509403),(1070,109412398870107956041179215),(1082,13423141001),(1083,118211527385238),(1086,34154552733070276633559054),(1087,14508844000472858901004302),(1088,19647258394216945615552526),(1093,3514721),(1094,29319845722916825407553565),(1099,15348200029416728420384),(1102,3383643),(1105,3416379),(1107,1925166),(1113,10671579283),(1115,10738720915),(1125,4543735173391625697801987450568840),(1126,986391133402873998),(1129,82473171107974),(1134,19647258394225192422604814),(1142,87421711687819),(1147,837755299443515453),(1148,124805241299082),(1149,87421308977238),(1153,837756402579324955),(1157,1135030266030686301),(1159,94905289007684416478355482),(1160,19647110820272602746191886),(1162,4612100385331260882976),(1189,720663361889640587),(1191,9298172442926768193692),(1195,14362574876),(1198,995401083450130588),(1201,14430126286),(1215,986391685037965471),(1232,932332544376094859),(1239,24181431311140196295327761),(1245,7600923328665922953231),(1251,981886983818403975),(1257,16107765927),(1258,123158188507169),(1259,123158188392481),(1265,100953238753930244409393231),(1266,34155069322960336895287313),(1268,1228851),(1278,309519165923712737481087778833),(1304,1058466873409495179),(1322,11806479192865622065184),(1323,1139539913106481325),(1331,11806479192865420779552),(1338,117269494144196338226946082),(1342,37781330205425513064038426),(1348,309514329630133965006056054801),(1367,1135039063399309484),(1381,96718677547955175890878481),(1394,927828394320977935),(1398,94018915721354),(1400,8855274911783164182555),(1401,12987070831177165439005),(1402,16107880560),(1406,7600923336362504347663),(1412,986391134678106271),(1418,9298172442926029996188),(1427,968361340858089606),(1428,14362820666),(1430,968383331963191431),(1433,1974499),(1435,8855491084563197567006),(1437,10604142622),(1449,9298140884736309698590),(1455,1080981022584717456),(1477,8043618171438351753274),(1480,1171591),(1500,1139543211641364653),(1503,102816351092904),(1510,309519165923789306371401580573),(1533,1914091969341423633),(1536,98967590625448),(1538,80273610948723),(1549,15704416362),(1552,1974318),(1554,1008905284121591904),(1559,98967590600806),(1565,279803768724178316658479456278),(1568,11806425149670160719904),(1572,23878056036510077672480790),(1575,981870487519322139),(1576,102816350814342),(1589,86446092146665936258908192),(1610,10551893420373096783894),(1617,202317723312173),(1624,123709756268689),(1628,1878069770197631005),(1631,23878683284360327426474001),(1636,9298140877039728304144),(1640,16107069552),(1648,9799024774),(1653,16980213929),(1659,10551803340134145040398),(1670,14362591262),(1678,14631485530),(1687,16913186940),(1702,1927623107913670682),(1710,13826056326),(1714,309519165923708233881460408337),(1715,85771571175457),(1727,69291121041790809157195973726378098714),(1747,309508888504624925452580159505),(1749,309517351501898090115840081937)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546962 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xf0402989e50dc9 0x45401988a71032 0x34c06f80f10cae 0x1d043ed87f9108e) (w 0x140ab806b0b76 0x14e01380130262 0x1002035c1c318d5 0xd4029ccd100a6)) (q (w 0x3b409f8656806b 0x1b605f810b01e6 0x278a01ac0350801 0x3446a684270cd6) (w 0x126c62788f70dca 0x17c07b82ad017e 0x1edc3d087db0802 0x9c00280350b76))) (q (q (w 0xd666880530026 0x8c4029c1bb12c5 0xbda02fc013006a 0x353416080fb0086) (w 0x255c47b88a3014e 0x70c30285e51206 0x1d043d087b700d6 0x96c40f406b800a)) (q (w 0x1b9421389fd00e3 0x23440c841700d6 0x1e843ed8053114e 0x4c002805f0f6e) (w 0x2bd202fc027006a 0x4c02f806b80a6 0x6c0c3405f806a 0x1a402d4073867a)))) (q (q (q (w 0x1ccc3d686d70f72 0x199202dc013000a 0x1b543d1829900d2 0x4c39887970f36) (w 0x1b6c4fe87dc80d3 0x1a0403e807a810b 0x1b9c09180cb0782 0xcbc36786df0dc6)) (q (w 0x1d0c0ad864480f7 0x1ec14c89fd14aa 0x114c02d8069010a 0x148414881050536) (w 0x4c00d807304b6 0x17c01a8027114e 0x122a034c23100b7 0x1ff43ef80730852))) (q (q (w 0x1d14410865915ea 0x4c01388a700d2 0xa2034c05f006a 0x1e8402d802984b6) (w 0xd402f80691036 0x1b46b286e480b7 0x34bc3db87a10fb6 0x71c11f825b0b7e)) (q (w 0x229c009800500a6 0xd4009802700d6 0x3cc0b2405380b6 0x1a66b2814880bf) (w 0x2c54054887501dd 0x42c0de803f0096 0x8c432b404b80aa 0xab4084805f164e))))) (q (q (q (q (w 0x2bc02d40558372 0x71c03986d480bf 0x1ea45c585bf0baa 0x1e5c3d087a30e26) (w 0x1400982d70f4a 0x12e090804a80d7 0x148424e88770749 0x2bd2036c01b01ee)) (q (w 0x34bc2df87db00d2 0x12c03681c7047e 0x1416b8357000e 0x154009825b00d6) (w 0xd402988a700b6 0x1a43ed404b804e 0x8fc69780bf0b7e 0xddc07682b3038e))) (q (q (w 0xb5c035804b00be 0x4c002805504b6 0xd4453805300b6 0x1ac42ca4035804e) (w 0x1d4144841b005e 0x1edc407810f0a42 0x16ec66884030e82 0xd40098027000a)) (q (w 0x132c0528604805f 0x6442908175026a 0x1bc14d83690f7e 0x71c0dd825b07f2) (w 0x1eb457e87b70b7e 0x4c00287930e66 0x1b5421381f88097 0x1e9439887970f42)))) (q (q (q (w 0x1482029c0350026 0x16e0dd80558536 0x51c322849304a1 0x1c42df832f14aa) (w 0x16fc3ed86e5084e 0x14c02d81c715ea 0x13ac0e1809515ca 0xd4017804b000a)) (q (w 0x71a02fc0270026 0xd7c2df841b0492 0x1e9439887970f42 0x4c01a802f0096) (w 0x20dc1a14069804e 0xfe404380df1882 0x1ae009800504b6 0x16fc196842518d5))) (q (q (w 0x1ae03581c712ae 0x96c30280c91051 0x1c9457a8af119ee 0x4c002819d0126) (w 0x1a402f802f006a 0xd4017804b00d6 0x12e034805f004e 0x12c040805b1a19)) (q (w 0xbe0138013005e 0x143c981d30e65 0xd5436b404b8026 0x16ec2df81c700e6) (w 0x143dd87ad0f6e 0xbc01a8013004e 0x258c1d8846c80b7 0xdc40f85b106c2)))))) (q (q (q (q (q (w 0x100c3d087f9108e 0x4c2dd8cd10802 0x1cc0e34037804e 0x4c3d080530b7e) (w 0x14e02d802f004e 0x1f6c07280751101 0x16fc1448703065a 0x70c0e38af512ae)) (q (w 0xd4013801300e6 0xbc02d803700a6 0x4c04e833e80bf 0x1b9418b881e80d3) (w 0x96c034812f108e 0xdc029801b0522 0x1404a802f00b6 0x4c01a805f15ca))) (q (q (w 0x20a419781a280d3 0x96c40987df1036 0x4c00d829100d2 0xbc02d803700a6) (w 0x1401a805f012a 0xbc01b80530052 0x2b94097402980b6 0xa2400d80730522)) (q (w 0x1cdc3a28d0d0b76 0xbc02d80290e82 0xa601a8013004e 0x191c68e8cb900e1) (w 0x23dc32b8c4107aa 0x2bd44ab85bf0f6e 0x22dc3aa81c70802 0x140de81c3094a)))) (q (q (q (w 0xbe0138029006a 0x1edc36b89bb0a11 0x1400987bb0f5a 0x1b542138166806f) (w 0x14e00987970f42 0x2cb429181b9138d 0xfe424e801b00da 0x16ec2df81c701ee)) (q (w 0x2fec325401b8026 0x4ec40f405b9882 0xdc0dc805b065e 0xd4002809500a6) (w 0x6c3ed802f0dca 0x14e00980270052 0x25402988f700b5 0xbc3728037000a))) (q (q (w 0x9c014801b0fb6 0x6c40d80350026 0x21a013c029004e 0x1ee2014c00504b6) (w 0xbe00287b1007a 0xd600289d5004d 0xd201bc00d004d 0x9c0c580050306)) (q (w 0x9c0028194806b 0x6c40d94035806a 0x5f40a6831b0336 0x275c0c584a5058a) (w 0x2c54018403d800a 0xfc19e825b0882 0x22dc67080771296 0xdc25282111962))))) (q (q (q (q (w 0x9c0c58035007a 0x338407982ee8063 0x13f41fd80c50252 0x2d7c15683b5089a) (w 0xd401e80310a4e 0xd601380130316 0xd46b381a10df1 0x9e01380050062)) (q (w 0x600980050001 0x25a018cc21004d 0x6ec09a87530322 0x243c2bf87b8806b) (w 0x228c33480350e2a 0x4340ba86050c12 0x2bf43d6879300de 0x96c3df8377052e))) (q (q (w 0x1401387b70b76 0xd600980310002 0x107421084a9031d 0x1afc3448517024e) (w 0x57c26882d11146 0xc1c3d88605106a 0x96c3df80350096 0x1e4c013858d0b76)) (q (w 0x1be457e87b30f5a 0x4c01880010f6e 0x43db8231000a 0x11143174001800a) (w 0xd6013801308be 0x4c01a810f00a9 0x206201ac0050f6e 0x211c24580378afe)))) (q (q (q (w 0x16ec03a80350ff2 0xd601380130806 0xd4016c02d05b1 0x40098031004e) (w 0x34ba025c401006b 0x70c12d86e51596 0x20d432287a10096 0x1edc3ed87030896)) (q (w 0xc400980010b7e 0x60028035038e 0xa42968227006d 0x12c013800112ae) (w 0xc42df87030f42 0x9a000c035038e 0xa0c1a440298afe 0x29f444586450502))) (q (q (w 0xc34086863d0c6e 0x57411382c107ea 0x1cac014852f0e86 0xc437887370e7e) (w 0x16ec12d8749065e 0x1cc400987410e7a 0xa600280010e66 0xd6197828102e1)) (q (w 0x2f201bc32f1229 0x89c01b8303006a 0x2d4c0c6857f0e86 0x1d2419780290e76) (w 0x1cc439e85bb04b6 0x1d0400287330e7e 0x9c00080310de2 0xa459d802c8053))))))) (q (q (q (q (q (q (w 0x343400080270026 0x7ac10b40018002 0x35411289d48053 0x9c00280010316) (w 0xc403084008003 0x6d444640358002 0x134433e403795e6 0x1e8c3d486d50782)) (q (w 0xa4c664404b8f36 0x36ac40340538426 0x1563eb880d0dc2 0x143db819f0461) (w 0xbc02dc001006a 0xbe013857f0062 0x15e0df88ed00ad 0x96c6978da70dc9))) (q (q (w 0x1f6c0cf841700ae 0x1384122803680bf 0x255c47b825b1a5e 0x203c402822700be) (w 0x71c11f85bf0f42 0x4c6108b33033e 0xf401380350afe 0x12a01bc02f0002)) (q (w 0xf42bf825b0482 0xd40138001006e 0x2ca400987970f3a 0x17e01a825a8097) (w 0x5c2025c04b0061 0xf43ea86db050e 0xc402f809b065e 0x9c000857f006e)))) (q (q (q (w 0x186017804b0026 0x1b9c0c689e90aa1 0x1a619780f7197e 0x89c3fd8a890dcd) (w 0xcbc030805300d2 0xbc01e857f0136 0xdc009805f0096 0x9c01880010482)) (q (w 0x9c2bf824100aa 0x17c025802f007a 0x14e00080130062 0x1f6c65f80570dc9) (w 0x34bc2df8227065e 0x15fc02981c7047e 0x12c017803d004e 0x4c018800900be))) (q (q (w 0x4c0b040098002 0x1e82017c0270062 0x255c2df87db0cf6 0x71c68e823f1a5e) (w 0x9c2bf8013005e 0xc401b800900be 0x2400d87a08013 0x8411f402f8002)) (q (w 0x21c017805b0036 0x32c40c5825b033e 0x9542bf8005056a 0x9c00080310012) (w 0x1c82010c0350026 0x1f6c3fc88190cf6 0x4c026802f0036 0x17c01a80310afe))))) (q (q (q (q (w 0x400482550042 0x2611a8001804e 0x2009c23d0001 0x50c000401b828a) (w 0x9e0a080008043 0x2017c13d0001 0xc7c00040318266 0xde1918000806b)) (q (w 0x201ec3510001 0xb54000404b864a 0x14e0598000809b 0x2028c0510001) (w 0xd3c000405585a6 0x16e1a5800080af 0x202fc3530001 0x28400040619462))) (q (q (w 0x1ae04f800080d3 0x2036ca570001 0x2efc000406f889e 0x1de1f4800080e3) (w 0x203dc3eb0001 0x1044000407d8186 0x21607480008103 0x2043c46b0001)) (q (w 0x194000408d81d6 0x24e09b800080cb 0x204ac26f0001 0x3fc0004097816a) (w 0x11e02380008133 0x204dc1010001 0xb2c000408f811e 0x5e00b8000813b)))) (q (q (q (w 0x204fc3f70001 0x82400040a192fe 0x8e01180008147 0x2015c02b0001) (w 0x6a400040a59772 0x2a65848000814f 0x2056c11b0001 0x7c400040af824a)) (q (w 0x2d662880008167 0x2045c08b0001 0x2c00040b9836e 0x2ee46680008017) (w 0x205ec2bb0001 0x10fc00040bf8272 0x30e10580008183 0x200cc0190001))) (q (q (w 0x41c00040c5835e 0x2f427a82c28003 0x10404e40bd807a 0x32616684008083) (w 0x22c05684171802 0x104453852f00a6 0x16ec1c286568197 0x12c04d80210802)) (q (w 0x2f3440f40cd8196 0x34601b80c1064e 0x1c84068801b0119 0x1c42dd84031836) (w 0x26445380cd002e 0x32c2dc80410126 0x1fe021807e811b 0x3ba046c08d0075)))))) (q (q (q (q (q (w 0x7a412e80430046 0xd5c04d83650047 0x13412d841700ee 0x1040658093011a) (w 0x275400288a70a5e 0x5aa021cc21000a 0x1e404e408d8a02 0x14c04580ac80f3)) (q (w 0x4402b807c8117 0x1b9403f84468023 0x43401a89af002e 0x108c1e080c100ae) (w 0x306c3a087f9185e 0x26445385bb0806 0x1042d980110116 0x167425940118802))) (q (q (w 0xdac344885d113a 0xf0426881110496 0x306c3fc881f0f6e 0x26400885bb0806) (w 0x229c2dc8043000a 0x46006803b1842 0xc9c4858d7f112d 0x21c03b800b021a)) (q (w 0x16c1bb84530116 0x229c297825b014e 0x26402384050086 0x17a202bc0111842) (w 0x7a405f8087013e 0xddc1c2845300a6 0x29c02d8c250186 0x14bc403835704b6)))) (q (q (q (w 0x10c02b87f5114e 0x11c0268041000a 0x27540088c210132 0x2f40374011800a) (w 0x1e457680ba8087 0x21405a405180a2 0x23c02880a9002e 0x14bc20080a680a3)) (q (w 0x14602880af114e 0x11b414d40118022 0x15e14d848306ea 0x14741c483b106c1) (w 0x324051405780ae 0x104029808b1802 0x1241ff80ee80a7 0x97406981c107be))) (q (q (w 0x15400b80710056 0x21c02080370096 0x16e1ff809c80ab 0x21c02a80570801) (w 0x229c2dc801100a6 0x16cc25d40559842 0x6c32b406f8056 0x16e402b40218042)) (q (w 0x10042dd83850042 0x1da03cc0550022 0x7244a740238046 0x8c04d80a700e6) (w 0x2c06785b906ca 0x1dc1ab825b06ce 0x229c297800500f2 0x8e029801100aa))))) (q (q (q (q (w 0x104038802b00b5 0x30840118011009a 0x328c0f2401180a2 0xf6c00983fc8047) (w 0x14611082728083 0x10401b8265155d 0x6e030801b0026 0x9d46028ceb0001)) (q (w 0x19241a3806b0b62 0x15bc1ee83fc8003 0x301405c800900da 0xc9c02e40098c92) (w 0x37c00b80350806 0x240038013088e 0x4432480050002 0x2cc1f6400199a2))) (q (q (w 0x2600d8c05000f 0x30ec01d401b8c92 0x4c025809f0806 0x111c60280df002e) (w 0x4324801b000e 0x274a000ccd10022 0x1bc003c09d0a86 0x4c00480568027)) (q (w 0x2cec20080010c92 0x3f2000c0110b4a 0x272004c60d078e 0x12c10e827303ea) (w 0x1240414013802e 0x2c426280b90037 0x8740e680030182 0x117c13980430886)))) (q (q (q (w 0x126c0fa801d0562 0x443248005013a 0x6a009c0110026 0xc05884c51722) (w 0x117c0218443039a 0x5dc06f849b0562 0x14009862b0bca 0x74200864900ea)) (q (w 0x9fc14386e5013a 0x4400081cf0b76 0x11401f88ca8007 0x1407c86570062) (w 0x8405280b88027 0x4c24d82b10756 0x1b9404e801d0006 0x19242dd827f050e))) (q (q (w 0x4400081cf0802 0xc9c10e80348007 0x37c00b8881054a 0x145c0a781748027) (w 0x18ac08187210bca 0x9c448888dd0086 0x126c0fa82b11892 0x1a4c0098703013a)) (q (w 0x192440280030012 0x73c03a84010b76 0x3a001c4030022 0x192432b85410b66) (w 0xac05c84010b76 0x6aa001c0010006 0xa41408283045e 0xdc42da836e801f)))))))) (q (q (q (q (q (w 0x1914344800e8027 0x7f41148272801f 0x5e071861f02b2 0x29d430981fd00a1) (w 0xc04533401b8506 0xa4349864f0036 0x2dc0718283002e 0x3c41a8175192a)) (q (w 0x3e007884300ea 0xa401c86450025 0x1c0c00780090d26 0x1d9c407881f100a) (w 0x15fc03a8c1b0b76 0xfca007c1cf0806 0xc00784010a7e 0x659d80010022))) (q (q (w 0x73401e80310119 0xbb40114003803e 0x81c17180e301c2 0x22443e88dd10fe) (w 0x203c04e870303ea 0x192432b80330ece 0xa2400486b10122 0xbc400140099036)) (q (w 0xe2c02c843301ba 0x140b785b30326 0x400a83910c92 0xeb40f780888007) (w 0x19c3728003013a 0x195c0e7800900c6 0x2442dd80110c92 0x42c084010002)))) (q (q (q (w 0x1002000c00d1676 0x16f447d88d3012e 0x2c9a001c02f1166 0x2607b89a10c92) (w 0x624012849d0801 0x357424e400d81e6 0x3e000840101ee 0x3c20080090001)) (q (w 0x40018001001a 0x202001c25b0003 0x11c0088c9501be 0x87400540098002) (w 0x7b40fa836504e6 0x1a403d80c503de 0x18a4005c0110002 0x11c03a80090c12))) (q (q (w 0x1a2006c0110002 0x42bf8011000e 0x2754001800c800f 0x155419380c4801b) (w 0x11c0088b370032 0x1504034400f8002 0x30c39e800f0022 0x343998d0d0002)) (q (w 0xe00389d50006 0x442d280010059 0x2a003c003000e 0x24304862904b6) (w 0x4403a800301ea 0x1c6868001008e 0x2a457680808007 0x2572003c001009a))))) (q (q (w 0x31c04a818502c6 0x28402f8259009e 0x4401380070152 0x1e000804d0006) (w 0x202004c0010155 0x194297400b8002 0x24053800b11f2 0x1c000804d0006)) (w 0xc20280468007 0x50002 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h59 h76 h91 h92 h95 h97 h108 h111 h115 h124 h125 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u122 := (R (R u124 (R (R (R Z3120 u92 92) u108 108) u123 123) 124) u128 128)
  have u116 := (R (R u124 (R (R (R Z3122 u92 92) u108 108) u123 123) 124) u128 128)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u114 := (R u116 (R u98 (R u82 Z2583 82) 98) 116)
  have u52 := (R u116 Z2647 116)
  have u58 := (R u122 Z2965 122)
  have good : Claims4 f s2546962 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4132,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u91 Z951 91),(R u98 Z1950 98),Z3458⟩,⟨Z333,Z1184,(R u98 Z2148 98),Z3739⟩,⟨Z574,Z1406,Z2374,(R Z3931 u76 76)⟩,⟨(R Z772 u111 111),(R u34 (R u1 Z1668 1) 34),(R u127 (R u119 Z2840 119) 127),Z4022⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4158,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1027,Z2016,Z3517⟩,⟨Z352,Z1213,Z2224,Z3808⟩,⟨Z633,(R (R Z1496 u95 95) u125 125),(R (R (R Z2482 u108 108) u111 111) u128 128),(R Z3955 u115 115)⟩,⟨Z788,Z1781,(R u59 Z2928 59),(R Z4059 u115 115)⟩⟩,⟨⟨(R u65 Z226 65),Z1072,Z2052,Z3604⟩,⟨(R u1 Z426 1),Z1235,(R (R Z2323 u111 111) u125 125),Z3875⟩,⟨Z660,Z1527,(R u124 (R u116 Z2691 116) 124),(R Z3975 u115 115)⟩,⟨Z817,Z1866,(R (R u59 (R Z3042 u27 27) 59) u60 60),Z4079⟩⟩,⟨⟨(R Z295 u66 66),(R u82 Z1115 82),Z2093,Z3661⟩,⟨Z513,(R u18 Z1293 18),Z2345,Z3909⟩,⟨Z712,Z1548,Z2756,Z3999⟩,⟨(R u18 Z886 18),(R Z1903 u97 97),Z3331,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4137,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z971 18),(R (R Z1979 u47 47) u55 55),Z3464⟩,⟨Z340,Z1191,Z2170,Z3758⟩,⟨Z587,Z1455,Z2378,(R Z3937 u76 76)⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1736 98),(R u127 (R u119 Z2852 119) 127),(R Z4028 u115 115)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4164,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1039,Z2025,Z3540⟩,⟨Z400,Z1217,Z2236,Z3827⟩,⟨Z646,Z1501,(R (R Z2487 u108 108) u128 128),Z3960⟩,⟨Z792,Z1799,(R (R Z2964 u123 123) u125 125),Z4064⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1081 18),Z2057,Z3616⟩,⟨(R u65 Z443 65),(R Z1259 u27 27),(R (R Z2328 u111 111) u125 125),Z3881⟩,⟨Z666,Z1532,Z2710,Z3980⟩,⟨(R Z824 u76 76),Z1877,(R (R (R Z3200 u58 58) u61 61) u64 64),(R Z4091 u115 115)⟩⟩,⟨⟨Z309,Z1129,Z2103,Z3684⟩,⟨Z530,(R Z1311 u58 58),Z2358,Z3914⟩,⟨Z721,Z1617,Z2778,(R Z4006 u115 115)⟩,⟨(R u82 Z902 82),(R u34 Z1916 34),Z3341,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4143,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z997 82),(R u119 Z1990 119),Z3489⟩,⟨Z344,Z1198,(R u59 Z2186 59),Z3763⟩,⟨Z620,(R (R Z1471 u31 31) u61 61),Z2435,Z3943⟩,⟨Z780,Z1751,(R (R (R Z2881 u52 52) u55 55) u64 64),Z4033⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),Z1052,Z2039,Z3555⟩,⟨Z404,Z1224,Z2294,Z3832⟩,⟨Z651,Z1506,(R (R (R Z2538 u97 97) u114 114) u115 115),Z3965⟩,⟨Z796,(R u116 (R u98 Z1828 98) 116),(R u124 (R u122 Z3003 122) 124),Z4069⟩⟩,⟨⟨Z244,(R u18 Z1088 18),Z2062,Z3620⟩,⟨(R u65 Z450 65),Z1268,Z2332,Z3899⟩,⟨Z692,Z1536,(R (R Z2724 u55 55) u61 61),Z3987⟩,⟨(R u18 (R u1 Z833 1) 18),Z1887,(R (R Z3227 u125 125) u128 128),Z4101⟩⟩,⟨⟨Z317,(R (R Z1154 u31 31) u55 55),(R Z2112 u97 97),Z3706⟩,⟨(R u91 Z554 91),(R u122 (R u82 Z1332 82) 122),Z2363,(R Z3919 u76 76)⟩,⟨(R Z746 u47 47),(R (R Z1631 u31 31) u64 64),Z2789,Z4010⟩,⟨(R u82 Z910 82),(R u98 Z1932 98),Z3395,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4153 u115 115),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u116 (R u82 Z1009 82) 116),(R Z2006 u111 111),Z3498⟩,⟨Z348,Z1202,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3784⟩,⟨Z628,Z1481,(R (R Z2459 u47 47) u64 64),Z3949⟩,⟨Z784,Z1765,(R u119 (R u116 Z2892 116) 119),Z4054⟩⟩,⟨⟨(R u1 Z211 1),Z1063,Z2045,Z3591⟩,⟨(R u1 Z420 1),Z1228,(R (R Z2302 u47 47) u61 61),Z3866⟩,⟨Z656,Z1513,(R u59 Z2609 59),Z3970⟩,⟨Z807,(R u116 (R u98 Z1841 98) 116),(R u122 (R Z3016 u114 114) 122),Z4074⟩⟩,⟨⟨Z277,(R u82 Z1107 82),Z2077,Z3639⟩,⟨Z463,Z1280,Z2339,Z3904⟩,⟨Z700,Z1541,(R u119 Z2739 119),Z3995⟩,⟨(R u82 (R u65 Z859 65) 82),Z1894,Z3321,Z4106⟩⟩,⟨⟨Z329,Z1167,(R u34 Z2119 34),Z3726⟩,⟨(R u91 Z558 91),(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),Z2368,(R Z3925 u76 76)⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z1656 u95 95) u128 128),(R Z2801 u114 114),Z4016⟩,⟨Z936,(R u98 Z1943 98),Z3434,(R Z4127 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4133,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u91 Z960 91),Z1955,Z3460⟩,⟨Z334,Z1187,(R u122 (R u98 Z2151 98) 122),Z3741⟩,⟨Z575,Z1411,Z2375,(R (R Z3934 u76 76) u115 115)⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 (R u1 Z1669 1) 34),(R u127 (R u119 Z2841 119) 127),Z4023⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4159,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1032,Z2019,Z3521⟩,⟨Z353,Z1214,Z2228,Z3813⟩,⟨Z634,(R (R Z1497 u95 95) u125 125),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3956⟩,⟨Z789,Z1790,(R u122 Z2946 122),Z4060⟩⟩,⟨⟨(R u65 Z227 65),Z1074,Z2053,Z3613⟩,⟨Z429,Z1241,(R (R Z2325 u111 111) u125 125),Z3877⟩,⟨Z663,Z1528,(R u124 (R u116 Z2693 116) 124),Z3976⟩,⟨Z818,Z1867,Z3177,Z4081⟩⟩,⟨⟨Z300,(R u82 Z1119 82),Z2094,Z3670⟩,⟨Z517,(R u18 Z1299 18),Z2354,Z3910⟩,⟨Z713,Z1551,Z2757,Z4000⟩,⟨(R u18 Z887 18),Z1905,Z3335,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4138,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z972 18),(R (R Z1982 u47 47) u55 55),Z3465⟩,⟨Z341,Z1192,(R u59 Z2173 59),Z3759⟩,⟨Z588,(R Z1468 u31 31),Z2379,(R Z3939 u76 76)⟩,⟨Z777,(R u98 Z1739 98),(R u119 (R Z2855 u115 115) 119),Z4029⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4166,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1046,Z2026,Z3542⟩,⟨Z401,Z1218,Z2241,Z3829⟩,⟨Z647,Z1502,Z2488,Z3961⟩,⟨Z793,(R u34 Z1810 34),(R u124 (R u122 Z2992 122) 124),Z4065⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1082 18),Z2058,Z3617⟩,⟨(R u65 Z446 65),(R u91 Z1262 91),Z2329,(R Z3895 u76 76)⟩,⟨Z669,Z1533,Z2719,Z3982⟩,⟨(R Z825 u76 76),Z1880,(R (R Z3201 u61 61) u64 64),Z4093⟩⟩,⟨⟨Z310,Z1132,Z2106,Z3686⟩,⟨(R Z536 u27 27),(R u82 Z1319 82),Z2359,Z3915⟩,⟨Z722,Z1620,Z2779,Z4007⟩,⟨(R u82 Z903 82),(R u34 Z1917 34),Z3352,(R Z4118 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4145,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z999 82),(R u119 Z1994 119),Z3491⟩,⟨Z345,Z1199,(R u59 Z2190 59),Z3764⟩,⟨Z621,(R (R Z1473 u31 31) u61 61),Z2446,Z3945⟩,⟨Z781,Z1752,(R (R Z2883 u55 55) u64 64),Z4050⟩⟩,⟨⟨Z194,Z1057,Z2041,Z3568⟩,⟨Z405,Z1225,(R (R Z2297 u47 47) u61 61),Z3854⟩,⟨Z652,Z1507,(R u34 (R u18 Z2551 18) 34),Z3966⟩,⟨Z797,(R u98 Z1829 98),(R u124 (R u122 Z3004 122) 124),Z4070⟩⟩,⟨⟨(R Z270 u2 2),(R u18 Z1089 18),Z2064,Z3632⟩,⟨(R u65 Z452 65),(R u91 Z1273 91),Z2333,Z3900⟩,⟨Z694,Z1538,(R (R Z2726 u55 55) u61 61),Z3988⟩,⟨(R u18 (R u1 Z836 1) 18),Z1888,Z3317,Z4103⟩⟩,⟨⟨Z318,(R (R Z1155 u31 31) u55 55),(R Z2114 u97 97),Z3716⟩,⟨(R u91 Z555 91),(R u122 (R u82 Z1334 82) 122),Z2364,(R Z3921 u76 76)⟩,⟨(R (R Z747 u31 31) u47 47),Z1646,Z2793,Z4011⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u98 Z1936 98),Z3399,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z4154 u115 115),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u116 (R u82 Z1012 82) 116),Z2011,Z3500⟩,⟨Z349,Z1210,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3801⟩,⟨Z630,Z1490,(R (R Z2460 u47 47) u64 64),Z3950⟩,⟨Z785,Z1769,Z2912,Z4055⟩⟩,⟨⟨(R u1 Z213 1),Z1064,Z2046,Z3594⟩,⟨(R u1 Z421 1),Z1231,Z2307,Z3868⟩,⟨Z657,Z1515,(R u59 Z2614 59),Z3971⟩,⟨Z811,Z1852,(R u63 (R u59 Z3029 59) 63),Z4075⟩⟩,⟨⟨Z282,(R u82 Z1109 82),Z2083,Z3641⟩,⟨Z472,Z1286,Z2341,Z3906⟩,⟨Z701,Z1542,(R Z2751 u125 125),Z3996⟩,⟨(R u82 (R u65 Z862 65) 82),Z1898,Z3325,(R Z4108 u115 115)⟩⟩,⟨⟨Z330,(R u119 Z1174 119),(R u34 Z2128 34),Z3733⟩,⟨(R Z560 u76 76),(R (R (R u91 Z1391 91) u92 92) u123 123),Z2369,(R Z3928 u76 76)⟩,⟨Z751,(R (R (R Z1657 u92 92) u95 95) u128 128),(R Z2802 u114 114),Z4018⟩,⟨(R Z938 u27 27),(R u98 Z1944 98),Z3439,Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4135 u115 115),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z966 u115 115),Z1958,Z3462⟩,⟨Z335,Z1189,(R u122 (R u98 Z2160 98) 122),Z3745⟩,⟨Z581,(R (R Z1418 u27 27) u60 60),Z2376,(R Z3935 u76 76)⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 (R Z1729 u2 2) 34),(R u127 (R u119 Z2846 119) 127),Z4024⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4161,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1037,Z2020,Z3536⟩,⟨Z377,Z1215,Z2230,Z3816⟩,⟨Z639,(R (R Z1499 u95 95) u125 125),(R (R Z2485 u111 111) u128 128),Z3957⟩,⟨Z790,(R (R Z1795 u97 97) u115 115),(R u122 Z2947 122),Z4061⟩⟩,⟨⟨(R u65 Z231 65),Z1076,Z2054,Z3614⟩,⟨(R u65 Z434 65),Z1242,(R (R Z2326 u111 111) u125 125),Z3878⟩,⟨Z664,Z1529,(R u116 (R (R Z2696 u114 114) u115 115) 116),Z3977⟩,⟨Z819,Z1874,(R (R (R Z3198 u58 58) u61 61) u64 64),Z4083⟩⟩,⟨⟨Z307,(R u82 Z1120 82),Z2096,Z3680⟩,⟨Z519,(R u18 Z1302 18),Z2356,(R Z3912 u115 115)⟩,⟨Z718,Z1552,Z2767,Z4003⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1906 34),Z3337,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4140,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z973 18),(R (R Z1983 u47 47) u55 55),Z3467⟩,⟨Z342,Z1196,(R u59 Z2178 59),Z3761⟩,⟨Z618,(R (R Z1469 u31 31) u61 61),Z2380,Z3940⟩,⟨Z778,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2859,Z4030⟩⟩,⟨⟨(R Z164 u2 2),Z1048,Z2028,Z3543⟩,⟨Z402,Z1222,(R Z2247 u60 60),Z3830⟩,⟨Z648,Z1503,Z2512,Z3962⟩,⟨Z794,(R u34 Z1814 34),(R u124 (R u122 Z2994 122) 124),Z4067⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1083 18),Z2060,Z3618⟩,⟨(R u65 Z447 65),(R u91 Z1264 91),Z2330,Z3896⟩,⟨Z671,Z1534,(R (R Z2721 u55 55) u61 61),Z3985⟩,⟨(R Z826 u76 76),Z1882,(R u122 Z3220 122),Z4095⟩⟩,⟨⟨Z314,(R (R Z1151 u31 31) u55 55),Z2109,Z3688⟩,⟨(R u91 Z550 91),(R u122 (R u82 Z1323 82) 122),Z2361,Z3917⟩,⟨Z724,(R (R Z1629 u31 31) u64 64),Z2787,Z4008⟩,⟨(R u82 Z906 82),(R u34 Z1918 34),Z3357,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4147,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u116 (R u82 Z1000 82) 116),(R u119 Z1996 119),Z3495⟩,⟨Z346,Z1200,(R Z2192 u47 47),Z3767⟩,⟨Z622,Z1478,(R (R Z2456 u47 47) u64 64),Z3946⟩,⟨Z782,Z1763,(R (R (R Z2884 u52 52) u55 55) u64 64),Z4051⟩⟩,⟨⟨(R u1 Z205 1),Z1058,Z2042,Z3582⟩,⟨(R u1 Z411 1),Z1226,(R (R Z2299 u47 47) u61 61),Z3857⟩,⟨Z653,Z1509,(R u34 (R u18 Z2560 18) 34),Z3967⟩,⟨Z805,(R u116 (R u98 Z1837 98) 116),(R u124 (R u122 Z3007 122) 124),Z4071⟩⟩,⟨⟨Z275,(R u18 Z1094 18),Z2070,Z3633⟩,⟨Z460,(R u91 Z1274 91),Z2335,Z3902⟩,⟨Z695,Z1539,Z2736,Z3991⟩,⟨(R u18 (R u1 Z838 1) 18),Z1892,Z3318,Z4104⟩⟩,⟨⟨Z320,Z1156,(R Z2115 u97 97),Z3719⟩,⟨Z556,(R u91 Z1381 91),Z2365,(R Z3922 u76 76)⟩,⟨(R (R Z748 u31 31) u47 47),(R (R (R Z1654 u92 92) u95 95) u128 128),Z2794,Z4012⟩,⟨Z917,(R u98 Z1937 98),Z3405,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R Z4155 u115 115),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1023,Z2013,Z3505⟩,⟨Z350,Z1211,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3803⟩,⟨Z631,(R Z1494 u95 95),(R Z2461 u64 64),Z3951⟩,⟨Z786,Z1770,(R u59 Z2926 59),Z4056⟩⟩,⟨⟨(R u65 Z221 65),Z1069,Z2047,Z3595⟩,⟨(R u1 Z423 1),Z1232,Z2309,Z3873⟩,⟨Z658,Z1516,(R (R Z2617 u52 52) u55 55),Z3972⟩,⟨Z812,Z1854,(R u63 (R u59 Z3030 59) 63),Z4076⟩⟩,⟨⟨Z287,(R u82 Z1113 82),Z2088,Z3642⟩,⟨(R (R Z509 u66 66) u76 76),Z1288,Z2342,Z3907⟩,⟨Z707,Z1545,Z2753,Z3997⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1900 u97 97),Z3327,Z4109⟩⟩,⟨⟨Z331,(R Z1176 u95 95),(R u34 Z2132 34),Z3735⟩,⟨Z568,(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),Z2370,(R Z3929 u76 76)⟩,⟨Z752,(R u34 (R u1 Z1663 1) 34),(R Z2805 u114 114),Z4019⟩,⟨(R Z941 u27 27),(R u98 Z1948 98),Z3445,Z4129⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4136,(R u65 Z24 65),(R u65 Z24 65)⟩,Z970,Z1962,Z3463⟩,⟨Z336,Z1190,(R u98 Z2161 98),Z3756⟩,⟨Z585,Z1447,Z2377,(R Z3936 u76 76)⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1735 98),(R u127 (R u119 Z2847 119) 127),Z4025⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4162,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1038,Z2021,Z3538⟩,⟨Z378,Z1216,Z2232,Z3826⟩,⟨Z645,Z1500,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3958⟩,⟨Z791,(R (R Z1796 u97 97) u115 115),(R u122 Z2948 122),Z4062⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1077 18),Z2055,Z3615⟩,⟨(R u65 Z441 65),Z1254,(R Z2327 u125 125),Z3879⟩,⟨Z665,Z1530,Z2700,Z3978⟩,⟨Z823,Z1875,(R (R (R Z3199 u58 58) u61 61) u64 64),Z4085⟩⟩,⟨⟨Z308,Z1126,Z2102,Z3682⟩,⟨Z525,(R u18 Z1305 18),Z2357,Z3913⟩,⟨Z719,Z1606,Z2776,(R Z4005 u115 115)⟩,⟨(R u82 Z901 82),(R u34 Z1910 34),Z3339,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4141 u115 115),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z981 18),(R (R Z1984 u47 47) u55 55),Z3488⟩,⟨Z343,Z1197,(R u59 Z2180 59),Z3762⟩,⟨Z619,(R (R Z1470 u31 31) u61 61),Z2381,Z3942⟩,⟨Z779,Z1746,(R (R (R Z2880 u52 52) u55 55) u64 64),Z4031⟩⟩,⟨⟨(R Z165 u2 2),Z1051,Z2031,Z3553⟩,⟨Z403,Z1223,Z2276,Z3831⟩,⟨Z650,Z1504,(R (R (R Z2537 u97 97) u114 114) u115 115),Z3963⟩,⟨Z795,(R u98 Z1826 98),(R u124 (R u122 Z2995 122) 124),Z4068⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1087 18),Z2061,Z3619⟩,⟨(R u65 Z449 65),(R u91 Z1265 91),Z2331,Z3897⟩,⟨Z681,Z1535,(R (R Z2722 u55 55) u61 61),Z3986⟩,⟨(R Z828 u76 76),Z1886,(R u122 Z3222 122),Z4097⟩⟩,⟨⟨Z315,(R (R Z1153 u31 31) u55 55),(R Z2111 u97 97),Z3697⟩,⟨Z551,(R u82 Z1331 82),Z2362,(R Z3918 u76 76)⟩,⟨Z735,(R (R Z1630 u31 31) u64 64),Z2788,Z4009⟩,⟨(R u82 Z907 82),(R u34 Z1922 34),Z3378,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4151,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1008 82),(R u119 Z2003 119),Z3496⟩,⟨Z347,Z1201,Z2211,Z3774⟩,⟨Z625,Z1479,(R (R Z2458 u47 47) u64 64),Z3947⟩,⟨Z783,Z1764,(R u119 (R u116 Z2891 116) 119),Z4053⟩⟩,⟨⟨(R u1 Z207 1),Z1059,Z2044,Z3589⟩,⟨(R u1 Z417 1),Z1227,(R (R Z2300 u47 47) u61 61),Z3861⟩,⟨Z654,Z1510,(R u59 Z2608 59),Z3969⟩,⟨Z806,(R u98 Z1838 98),(R u122 Z3010 122),(R Z4073 u115 115)⟩⟩,⟨⟨Z276,(R u82 Z1103 82),Z2071,Z3635⟩,⟨Z462,(R u91 Z1277 91),Z2337,Z3903⟩,⟨Z697,Z1540,(R u119 Z2738 119),Z3994⟩,⟨(R u18 (R u1 Z840 1) 18),Z1893,Z3319,Z4105⟩⟩,⟨⟨Z328,(R u119 Z1162 119),(R Z2116 u97 97),Z3724⟩,⟨(R u91 Z557 91),(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),Z2367,(R Z3924 u76 76)⟩,⟨(R (R Z749 u31 31) u47 47),(R (R (R Z1655 u92 92) u95 95) u128 128),Z2799,Z4015⟩,⟨Z924,(R u98 Z1942 98),Z3424,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R Z4157 u115 115),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1025,Z2014,Z3506⟩,⟨Z351,Z1212,(R (R Z2222 u111 111) u123 123),Z3806⟩,⟨Z632,(R (R Z1495 u95 95) u125 125),Z2476,Z3952⟩,⟨Z787,Z1777,(R u59 Z2927 59),Z4057⟩⟩,⟨⟨(R u65 Z225 65),Z1071,Z2051,Z3596⟩,⟨(R u1 Z424 1),Z1233,Z2311,Z3874⟩,⟨Z659,Z1525,(R u124 (R u116 Z2690 116) 124),Z3973⟩,⟨Z813,Z1860,(R u63 (R u59 Z3035 59) 63),Z4078⟩⟩,⟨⟨Z288,(R u82 Z1114 82),Z2091,Z3644⟩,⟨Z512,(R u18 Z1290 18),Z2343,Z3908⟩,⟨Z711,Z1546,Z2755,Z3998⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1901 u97 97),Z3328,Z4110⟩⟩,⟨⟨Z332,Z1182,(R u34 Z2135 34),Z3738⟩,⟨Z569,(R (R (R u91 Z1393 91) u95 95) u123 123),Z2371,(R Z3930 u76 76)⟩,⟨Z755,(R u34 (R u1 Z1666 1) 34),(R u127 (R u119 Z2834 119) 127),Z4020⟩,⟨(R u91 Z948 91),(R u98 Z1949 98),Z3452,Z4130⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
