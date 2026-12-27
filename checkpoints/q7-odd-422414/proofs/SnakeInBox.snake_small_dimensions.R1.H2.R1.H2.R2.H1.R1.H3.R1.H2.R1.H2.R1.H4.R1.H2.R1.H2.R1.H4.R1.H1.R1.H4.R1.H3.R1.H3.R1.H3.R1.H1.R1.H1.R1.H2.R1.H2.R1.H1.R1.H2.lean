import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2457753 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 105565599039546) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 100616656707719) (lf 62128917192783) (lf 1693419988130267192)) (node (node (lf 10671480971) (lf 16643981413) (lf 10671480971) (lf 10671480971)) (lf 102816619602099) (lf 53332287332377) (lf 3227941)) (node (lf 118209782145171) (lf 136902151184537) (lf 123710025212113) (lf 3244397)) (node (lf 999887088878043286) (lf 1745101) (lf 137454793015498) (lf 1335324))) (node (node (node (lf 10134610055) (lf 123158187999296) (lf 10134610055) (lf 10134610055)) (lf 11342766217) (lf 6107603027) (lf 2072701)) (node (lf 5570224147) (lf 12685090997) (lf 123709622493337) (lf 3359035)) (node (lf 84628054252200188107210760) (lf 138001260109995) (lf 827491) (lf 3506553)) (node (lf 35736342732825) (lf 5973286983) (lf 139104396091565) (lf 100066161770526))) (node (node (node (lf 1006739467) (lf 15033172046) (lf 1006739467) (lf 1006739467)) (lf 12550758539) (lf 14295916693) (lf 2056415)) (node (lf 117110136283283) (lf 828762948696850582) (lf 1558295504352788506) (lf 3293509)) (node (lf 50029725442059) (lf 68723839311901) (lf 135805324288167) (lf 102264245534736)) (node (lf 123705863905425) (lf 12175202411205714526218) (lf 16175169744) (lf 12482723875))) (node (node (node (lf 13624500363) (lf 827482) (lf 13624500363) (lf 13624500363)) (lf 15906218125) (lf 8191327264458147414166) (lf 3277077)) (node (lf 30238650327047) (lf 66524816023593) (lf 123160135106764) (lf 3490139)) (node (lf 85837127663781805736280084) (lf 1441187618913386528) (lf 136905372803303) (lf 100065759117336)) (node (lf 10773348927599370633250) (lf 15906513101) (lf 139104933028021) (lf 16643981347)))) (node (node (node (node (lf 1204363) (lf 12482986042) (lf 1204363) (lf 1204363)) (lf 15503646887) (lf 132506252353741) (lf 136905775456441)) (node (node (lf 88520417992841) (lf 131956831289446) (lf 88520417992841) (lf 88520417992841)) (lf 819754100241744018) (lf 66526426767385) (lf 3227943)) (node (lf 118209782145159) (lf 9150418326558640242840) (lf 123710025113761) (lf 3359091)) (node (lf 1318945) (lf 1630279) (lf 137454121730218) (lf 548892))) (node (node (node (lf 13355901063) (lf 136352327729216) (lf 13355901063) (lf 13355901063)) (lf 15637749897) (lf 102157552558725185994768402) (lf 1711436585126035516)) (node (lf 12013707411) (lf 16443220149) (lf 136904298930329) (lf 3522875)) (node (lf 119309428072601) (lf 1126003273486450842) (lf 1876195) (lf 3375485)) (node (lf 53330676293661) (lf 14564270279) (lf 925775) (lf 10603839518))) (node (node (node (lf 5033287691) (lf 16107044942) (lf 5033287691) (lf 5033287691)) (lf 3020251149) (lf 16443482325) (lf 3187075)) (node (lf 17044108140563) (lf 1107986125593821334) (lf 68725987057755) (lf 3342667)) (node (lf 50029859659787) (lf 139101174472891) (lf 135805189808295) (lf 117657408552976)) (node (lf 1008894837821472912) (lf 6241755211) (lf 203417436569682) (lf 1335363))) (node (node (node (lf 112711552868493) (lf 16643981402) (lf 112711552868493) (lf 112711552868493)) (lf 11409866894) (lf 9076798001593970114710) (lf 3522841)) (node (lf 84023517546404981246148614) (lf 136901614297269) (lf 15101321431) (lf 3375457)) (node (lf 1288047087694594070) (lf 106115490054304) (lf 136904835915945) (lf 10201186328)) (node (lf 1417385) (lf 15906480269) (lf 1117027413064843444) (lf 102266795671606)))) (node (node (node (node (lf 1006706695) (lf 126456320278586) (lf 1006706695) (lf 1006706695)) (lf 1384489) (lf 123709085524113) (lf 1121531563521933528)) (node (node (lf 936836693155233932) (lf 138554572243056) (lf 936836693155233932) (lf 936836693155233932)) (lf 4094107701) (lf 119311441764505) (lf 3326251)) (node (lf 7896026205551489900678) (lf 1414163272303001642) (lf 1013431976714764496) (lf 3539315)) (node (lf 53328528793629) (lf 47834057990151) (lf 13429734148748914294828) (lf 15033171996))) (node (node (node (lf 92919001325703) (lf 737347) (lf 92919001325703) (lf 92919001325703)) (lf 12550774955) (lf 14363025554) (lf 139104664395965)) (node (lf 12013756563) (lf 1396146674501828630) (lf 9150593986187843240088) (lf 3440961)) (node (lf 7969822186296669536392) (lf 35738222026805) (lf 1892455) (lf 3506557)) (node (lf 53330676293649) (lf 15638077641) (lf 7584161873) (lf 10604027934))) (node (node (node (lf 9597722763) (lf 123159664394326) (lf 9597722763) (lf 9597722763)) (lf 7315267629) (lf 1761367) (lf 3326211)) (node (lf 30238650343447) (lf 35737953558569) (lf 68725718605853) (lf 3408215)) (node (lf 102815008776339) (lf 139101174472877) (lf 1108013067185733798) (lf 126453501706256)) (node (lf 352291) (lf 5436448781) (lf 2007157) (lf 14362632278))) (node (node (node (lf 43432789811215) (lf 126458870415456) (lf 43432789811215) (lf 43432789811215)) (lf 35737416605713) (lf 48934106603545) (lf 3522845)) (node (lf 87421443301511) (lf 101717107875993) (lf 1843297) (lf 3514795)) (node (lf 88521357615247) (lf 614467) (lf 9150666052579048063176) (lf 10201374744)) (node (lf 1876141) (lf 5302214727) (lf 16712130743) (lf 117659958689846)))) (node (node (node (node (lf 9597689991) (lf 12885450816) (lf 9597689991) (lf 9597689991)) (lf 3288670217) (lf 1008921229187940496) (lf 1121530463204868280)) (node (lf 1543675923) (lf 12416622771) (lf 136903762043081) (lf 3408183)) (node (lf 48932092846103) (lf 103916399648939) (lf 1013430876934635680) (lf 3375481)) (node (lf 35736342749201) (lf 126458200129735) (lf 16980484301) (lf 16643981340))) (node (node (node (lf 110512261243017) (lf 16643981379) (lf 110512261243017) (lf 110512261243017)) (lf 12550774955) (lf 7852433429) (lf 1139548161054572732)) (node (lf 1220629) (lf 101717107957911) (lf 50033349713947) (lf 3178821)) (node (lf 32437673631771) (lf 68723570860077) (lf 135805324288227) (lf 9663905808)) (node (lf 106113677910161) (lf 15638012041) (lf 132507057856721) (lf 136350046027806))) (node (node (node (lf 11476787339) (lf 131955757547606) (lf 11476787339) (lf 11476787339)) (lf 11611234445) (lf 1540278906820018198) (lf 3514795)) (node (lf 47832447000599) (lf 66524279136281) (lf 105180088500219139439820828) (lf 3211609)) (node (lf 102265185853578) (lf 1581121) (lf 66527500754985) (lf 10200776728)) (node (lf 1400995) (lf 14832738507) (lf 8389566549) (lf 15033720928))) (node (node (node (lf 9731956875) (lf 15435874405) (lf 9731956875) (lf 9731956875)) (lf 1466419) (lf 66526426882121) (lf 3490079)) (node (lf 118207768879239) (lf 136902151184565) (lf 1585320401323032608) (lf 3309923)) (node (lf 122606352326799) (lf 11953940565911115726914) (lf 16846266595) (lf 136349643374616)) (node (lf 10847144912192706764834) (lf 12322785372643846045710) (lf 1117028512710705334) (lf 126456051843126))))) (node (node (node (node (node (lf 1138823) (lf 12482797626) (lf 1138823) (lf 1138823)) (lf 127005875314855) (lf 53331750412305) (lf 1693419988130136120)) (node (node (lf 10671480967) (lf 16644874360) (lf 10671480967) (lf 10671480967)) (lf 100617462112403) (lf 66526963769417) (lf 3260709)) (node (lf 100615985488007) (lf 136901614182553) (lf 123710025212065) (lf 3309933)) (node (lf 999887088878043278) (lf 1876173) (lf 137454793015466) (lf 12214255644))) (node (node (node (lf 11208351879) (lf 15369502784) (lf 11208351879) (lf 11208351879)) (lf 15637749927) (lf 6107619411) (lf 1711436585663037532)) (node (lf 3422773267) (lf 12416622741) (lf 136903762026649) (lf 3391803)) (node (lf 84122774184073) (lf 138001260044443) (lf 860261) (lf 3539321)) (node (lf 53328528777241) (lf 5973352521) (lf 132507057627309) (lf 102265185058846))) (node (node (node (lf 2885787659) (lf 827470) (lf 2885787659) (lf 2885787659)) (lf 1417261) (lf 14832836821) (lf 2023647)) (node (lf 117110136316053) (lf 1107986675685277862) (lf 1810525) (lf 3342661)) (node (lf 50031738724379) (lf 68723570745373) (lf 128108608413863) (lf 105562780467216)) (node (lf 123708011454617) (lf 13758980235) (lf 16175136976) (lf 12483584058))) (node (node (node (lf 15944059559947) (lf 1876058) (lf 15944059559947) (lf 15944059559947)) (lf 1062952877763674252) (lf 9076798002144061571222) (lf 3211543)) (node (lf 47830836371463) (lf 66524816023577) (lf 138553499295956) (lf 3539291)) (node (lf 85837127663781805736280076) (lf 1441187618644951072) (lf 132506789404873) (lf 102264782405656)) (node (lf 1384611) (lf 14027432077) (lf 136905641074869) (lf 16644333688)))) (node (node (node (node (lf 1335435) (lf 123157785346106) (lf 1335435) (lf 1335435)) (lf 15503515783) (lf 123709085556881) (lf 136905641238745)) (node (node (lf 114908697059465) (lf 136354877866086) (lf 114908697059465) (lf 114908697059465)) (lf 837768498751226002) (lf 103972048106303450790821912) (lf 3309863)) (node (lf 7895918115861830975622) (lf 9150449853405299277976) (lf 123709890961617) (lf 3391859)) (node (lf 18144022470681) (lf 47834058006599) (lf 1941613) (lf 639004))) (node (node (node (lf 13356032135) (lf 138551351017536) (lf 13356032135) (lf 13356032135)) (lf 1044936279962468488) (lf 118211795902611) (lf 139105067049149)) (node (lf 10403111059) (lf 16443154581) (lf 136903761928345) (lf 3350935)) (node (lf 6789122479188201341064) (lf 1126003273486385306) (lf 1908965) (lf 3391869)) (node (lf 35736342700049) (lf 15638012103) (lf 843855) (lf 117658348077086))) (node (node (node (lf 2885902347) (lf 16643981390) (lf 2885902347) (lf 2885902347)) (lf 7315234859) (lf 14832803989) (lf 3195139)) (node (lf 30238247673875) (lf 1515577) (lf 53332555816989) (lf 3359055)) (node (lf 50031738740763) (lf 139100906021045) (lf 1108013067185963206) (lf 9664413712)) (node (lf 1008911880453030032) (lf 7315497035) (lf 203417436569650) (lf 639011))) (node (node (node (lf 112161729912970) (lf 16912449626) (lf 112161729912970) (lf 112161729912970)) (lf 1392782) (lf 1777753) (lf 3375389)) (node (lf 87421443301523) (lf 106115288719529) (lf 15101321375) (lf 3408225)) (node (lf 1288047087694594062) (lf 12953551008) (lf 136905372803273) (lf 117657945423896)) (node (lf 1482921) (lf 5436465227) (lf 1135041811574325428) (lf 105565330604086)))) (node (node (node (node (lf 1543626759) (lf 131953878499386) (lf 1543626759) (lf 1543626759)) (lf 3288670247) (lf 132505178546321) (lf 1121531563521933496)) (node (node (lf 936836693155233928) (lf 138555109113976) (lf 936836693155233928) (lf 936836693155233928)) (lf 3825639445) (lf 123709622509769) (lf 3211569)) (node (lf 7896026205551422750854) (lf 1414163272303001626) (lf 1013431976714764448) (lf 3277173)) (node (lf 18144022437905) (lf 98531217785703672605851654) (lf 16980517101) (lf 1875996))) (node (node (node (lf 110511187370119) (lf 15033172035) (lf 110511187370119) (lf 110511187370119)) (lf 11611234443) (lf 7852433491) (lf 139104127525053)) (node (lf 14161240211) (lf 1396146674501730326) (lf 9150562459341049888920) (lf 3506497)) (node (lf 7969822190145161576584) (lf 35738222026797) (lf 7047274595) (lf 3539325)) (node (lf 88521357598865) (lf 14027399305) (lf 7584161841) (lf 15369224222))) (node (node (node (lf 10403029131) (lf 14362124374) (lf 10403029131) (lf 10403029131)) (lf 7315365933) (lf 1540279456911474758) (lf 3350935)) (node (lf 47830836387863) (lf 35737953558553) (lf 68725987057749) (lf 3424599)) (node (lf 102815008776331) (lf 864795044787683500) (lf 1108012517094375590) (lf 131951059927056)) (node (lf 417827) (lf 7315628109) (lf 8389599349) (lf 737315))) (node (node (node (lf 43432789794827) (lf 131956428636256) (lf 43432789794827) (lf 43432789794827)) (lf 35737416572945) (lf 53332287348809) (lf 3359007)) (node (lf 100615985504407) (lf 136901614297257) (lf 53332555800609) (lf 3539297)) (node (lf 122606352326811) (lf 680003) (lf 8855486620552901755048) (lf 15369175064)) (node (lf 1876149) (lf 43435743043599) (lf 16577781975) (lf 12214550582)))) (node (node (node (node (lf 10134560903) (lf 12885540928) (lf 10134560903) (lf 10134560903)) (lf 7046832169) (lf 1080978823225868432) (lf 2072827)) (node (lf 1812111379) (lf 12685058227) (lf 119311441666201) (lf 3424567)) (node (lf 48932092846101) (lf 138001394393267) (lf 1859683) (lf 3408249)) (node (lf 53328528793617) (lf 117661167575174) (lf 16980484269) (lf 16912449564))) (node (node (node (lf 900812294115631238) (lf 16912449603) (lf 900812294115631238) (lf 900812294115631238)) (lf 12550758539) (lf 14564368595) (lf 1139548160517701820)) (node (lf 10182981059645284720658) (lf 101717107859607) (lf 1558296054712647754) (lf 3195205)) (node (lf 50029859676187) (lf 68723570860061) (lf 128108608643271) (lf 86871082516496)) (node (lf 123705863954577) (lf 1663051) (lf 132506990739664) (lf 138549069316126))) (node (node (node (lf 13624270987) (lf 136353804124246) (lf 13624270987) (lf 13624270987)) (lf 15906218155) (lf 122610110881991) (lf 3547567)) (node (lf 30238650327059) (lf 35737953542169) (lf 105181121531399715324264476) (lf 3359067)) (node (lf 102264984453258) (lf 35738222010417) (lf 66528037642313) (lf 86871619387416)) (node (lf 1466531) (lf 15906480331) (lf 8389566517) (lf 15435874339))) (node (node (node (lf 87420906365063) (lf 15436914790) (lf 87420906365063) (lf 87420906365063)) (lf 3959857203) (lf 48934106505241) (lf 3522847)) (node (lf 118209782161559) (lf 136901614280857) (lf 1585320401054597152) (lf 3342691)) (node (lf 122606218076303) (lf 1679561) (lf 15906660523) (lf 138548666662936)) (node (lf 10847144904496058220550) (lf 1712209) (lf 2039929) (lf 131953610063926))))) (node (node (node (node (node (lf 1204359) (lf 12482887738) (lf 1204359) (lf 1204359)) (lf 127004935774343) (lf 62127843434513) (lf 1693419987324829752)) (node (node (lf 711647915559436422) (lf 16912449637) (lf 711647915559436422) (lf 711647915559436422)) (lf 102816619585683) (lf 53332287234073) (lf 3326245)) (node (lf 118208171532423) (lf 7084382990303170461848) (lf 123710025179345) (lf 3342701)) (node (lf 999887088878010510) (lf 1876181) (lf 129757540335786) (lf 12482723868))) (node (node (node (lf 13355835527) (lf 126456722931776) (lf 13355835527) (lf 13355835527)) (lf 12416524425) (lf 5839151123) (lf 1711436585663037500)) (node (lf 10134659219) (lf 16443187381) (lf 136904298930377) (lf 3440955)) (node (lf 101715631349911) (lf 846779546229620890) (lf 893029) (lf 3187075)) (node (lf 35736342732817) (lf 7047159881) (lf 9298240007367613317292) (lf 105563719991326))) (node (node (node (lf 5033271307) (lf 1876046) (lf 5033271307) (lf 5033271307)) (lf 3288703019) (lf 16443449557) (lf 16779231454)) (node (lf 116560313360530) (lf 1107986675685277846) (lf 53332555817045) (lf 3342663)) (node (lf 32437673615379) (lf 106115557187765) (lf 135805190037671) (lf 9664225296)) (node (lf 123708011454609) (lf 13691871370) (lf 132506990739664) (lf 12885426211))) (node (node (node (lf 42333143965709) (lf 15435874394) (lf 42333143965709) (lf 42333143965709)) (lf 11476983951) (lf 9076770979996205891734) (lf 3375385)) (node (lf 47832447049751) (lf 106115288719541) (lf 138553499295948) (lf 3244381)) (node (lf 1302559) (lf 106115557171361) (lf 132506789404841) (lf 105563317338136)) (node (lf 1417379) (lf 15906611405) (lf 139104664330421) (lf 16912449571)))) (node (node (node (node (lf 1335443) (lf 12483076154) (lf 1335443) (lf 1335443)) (lf 127005875298439) (lf 132505178579089) (lf 136905641238713)) (node (node (lf 114909770817679) (lf 138553901154406) (lf 114909770817679) (lf 114909770817679)) (lf 1482805) (lf 123709622509781) (lf 3244331)) (node (lf 7896026205551489900690) (lf 1531963) (lf 123709890896033) (lf 3424627)) (node (lf 18144022470673) (lf 56630687899719) (lf 68727060930637) (lf 14362001436))) (node (node (node (lf 7305658333200028598407) (lf 639043) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1400875) (lf 14363033811) (lf 139104664527069)) (node (lf 12013723795) (lf 1499191) (lf 9150593986187843240136) (lf 3375425)) (node (lf 7969714099905612644488) (lf 1126002723126591642) (lf 1941733) (lf 3416479)) (node (lf 53328528744465) (lf 13490512009) (lf 1974385) (lf 10603937822))) (node (node (node (lf 5033385995) (lf 16912449614) (lf 5033385995) (lf 5033385995)) (lf 4094042157) (lf 16443416725) (lf 3260675)) (node (lf 47830433718291) (lf 35737953558581) (lf 68725718605909) (lf 3342675)) (node (lf 50031738707987) (lf 139100906021037) (lf 1108013067185963174) (lf 123154966773776)) (node (lf 1335331) (lf 5167996941) (lf 203417436438578) (lf 1335374))) (node (node (node (lf 1171471) (lf 15033213024) (lf 1171471) (lf 1171471)) (lf 1360014) (lf 53332287348821) (lf 3391773)) (node (lf 100615582834835) (lf 106115288719513) (lf 14967038111) (lf 3440993)) (node (lf 1288047087694561294) (lf 12953518240) (lf 136905372803241) (lf 10201284632)) (node (lf 1876137) (lf 5436465223) (lf 16712130791) (lf 12214362166)))) (node (node (node (node (lf 2617434119) (lf 136351925076026) (lf 2617434119) (lf 2617434119)) (lf 3825541159) (lf 132506252353681) (lf 1121531563521802424)) (node (lf 936836693155217544) (lf 7852204085) (lf 136904298930391) (lf 3277107)) (node (lf 1253401) (lf 1414163272302936090) (lf 1013431976714698912) (lf 3342709)) (node (lf 35736342749209) (lf 127008023060679) (lf 16175177933) (lf 15435874332))) (node (node (node (lf 92919001391241) (lf 15435874371) (lf 92919001391241) (lf 92919001391241)) (lf 1417387) (lf 6241853525) (lf 1139548161054703836)) (node (lf 14161436819) (lf 1396146124410372118) (lf 9150593986187843141784) (lf 3522881)) (node (lf 7969822190145161560200) (lf 35738222026781) (lf 7047274567) (lf 3383707)) (node (lf 106113677910169) (lf 15638143177) (lf 7583965233) (lf 126454441230366))) (node (node (node (lf 13624254603) (lf 15369683030) (lf 13624254603) (lf 13624254603)) (lf 7315234829) (lf 1540279456911474710) (lf 3416479)) (node (lf 30238247673863) (lf 66524816023607) (lf 68725987057741) (lf 3490135)) (node (lf 86871821664394) (lf 1135011022429913260) (lf 1908841) (lf 136349106503696)) (node (lf 811043) (lf 7315496973) (lf 8121131093) (lf 1335386))) (node (node (node (lf 43432789794823) (lf 136354475212896) (lf 43432789794823) (lf 43432789794823)) (lf 62126769446929) (lf 66526963769431) (lf 3408159)) (node (lf 118208171548823) (lf 136901614297241) (lf 1585320401323098192) (lf 3162467)) (node (lf 88521357582479) (lf 811075) (lf 9150634525732254580904) (lf 126454038577176)) (node (lf 1026919682631073954) (lf 5302214671) (lf 16577781943) (lf 123157516910646)))) (node (node (node (node (lf 11208302727) (lf 117660629778496) (lf 11208302727) (lf 11208302727)) (lf 7046897705) (lf 1728595) (lf 16980598971)) (node (lf 5570207763) (lf 12148170901) (lf 136903762043033) (lf 3506487)) (node (lf 48932092911641) (lf 103916399583387) (lf 13060754226330580041762) (lf 3424633)) (node (lf 53330676293663) (lf 126457260597382) (lf 15906480301) (lf 10603487262))) (node (node (node (lf 900812294652502150) (lf 14362001486) (lf 900812294652502150) (lf 900812294652502150)) (lf 1532075) (lf 14832804051) (lf 1139544861982818492)) (node (lf 99516071190675) (lf 100617327796375) (lf 1558296054712647706) (lf 3227973)) (node (lf 32437539397651) (lf 68723839311925) (lf 128108608643239) (lf 10939924496)) (node (lf 123708011454623) (lf 50033081294923) (lf 16175169768) (lf 12214255651))) (node (node (node (lf 11476885643) (lf 138552827412566) (lf 11476885643) (lf 11476885643)) (lf 12684992653) (lf 122610110881943) (lf 3383707)) (node (lf 47830836371475) (lf 66524816023605) (lf 139103322218709) (lf 3391835)) (node (lf 33537319477275) (lf 1441187618913452080) (lf 66528037642281) (lf 10200834072)) (node (lf 1859747) (lf 13758980237) (lf 112434676557187076642734132) (lf 16107044899))) (node (node (node (lf 9731956871) (lf 16107044965) (lf 9731956871) (lf 9731956871)) (lf 3959873587) (lf 66526426882073) (lf 3178789)) (node (lf 100615985488019) (lf 106115288604825) (lf 12986944727638820388896) (lf 3178857)) (node (lf 122606218043535) (lf 1745097) (lf 16846266539) (lf 10603446300)) (node (lf 12282306727) (lf 53331750412365) (lf 66528305946681) (lf 136351656640566))))) (node (node (node (node (node (lf 1335431) (lf 117660227125306) (lf 1335431) (lf 1335431)) (lf 12282290311) (lf 62128917192721) (lf 136905775456473)) (node (node (lf 1187857) (lf 16913309820) (lf 1187857) (lf 1187857)) (lf 837769598330101922) (lf 66526963769369) (lf 3162407)) (node (lf 118209782210711) (lf 9150449853405433594024) (lf 123710025179297) (lf 3285391)) (node (lf 999886538786652302) (lf 125358554317000) (lf 137454792818858) (lf 12885426204))) (node (node (node (lf 11208417415) (lf 131954281152576) (lf 11208417415) (lf 11208417415)) (lf 15637881001) (lf 6107586579) (lf 1711436585662906428)) (node (lf 10403094675) (lf 12685058197) (lf 123709622395033) (lf 3506491)) (node (lf 119307817394327) (lf 1126003273486450858) (lf 958565) (lf 3219847)) (node (lf 53328528777233) (lf 14027399367) (lf 925799) (lf 10603749406))) (node (node (node (lf 2885804043) (lf 15435874382) (lf 2885804043) (lf 2885804043)) (lf 4094009387) (lf 14564368533) (lf 3162371)) (node (lf 1237015) (lf 1107986675685179542) (lf 53332555817037) (lf 3162443)) (node (lf 32437673615371) (lf 106115557187757) (lf 127008828350631) (lf 9664315408)) (node (lf 864779649745617040) (lf 5436448843) (lf 7852417075) (lf 12886237248))) (node (node (node (lf 95117487743115) (lf 16107044954) (lf 95117487743115) (lf 95117487743115)) (lf 1392806) (lf 9076798002144061472918) (lf 3490073)) (node (lf 47832446984199) (lf 101717107974297) (lf 138553297895628) (lf 3318163)) (node (lf 10551681742394114621454) (lf 12953551032) (lf 136904835915977) (lf 10201096216)) (node (lf 1482915) (lf 14832738445) (lf 1135043461982748852) (lf 16912769148)))) (node (node (node (node (lf 89070240874630) (lf 15369453626) (lf 89070240874630) (lf 89070240874630)) (lf 8486322021408760414342) (lf 132506252353737) (lf 136904835801273)) (node (node (lf 720655664502898824) (lf 136355548954736) (lf 720655664502898824) (lf 720655664502898824)) (lf 7852171315) (lf 136903762043093) (lf 3309867)) (node (lf 7896026202252887867526) (lf 33539064487963) (lf 123709622460577) (lf 3506547)) (node (lf 35736342749213) (lf 56630687948871) (lf 68727060930605) (lf 737308))) (node (node (node (lf 84122371432583) (lf 14362001475) (lf 84122371432583) (lf 84122371432583)) (lf 1342096881098178570) (lf 14228807826) (lf 139104664527037)) (node (lf 14161207443) (lf 1396146674501828646) (lf 8265118743802991411352) (lf 3408193)) (node (lf 7969822190145161576596) (lf 1548349) (lf 2007269) (lf 3441021)) (node (lf 53330676293657) (lf 14564335817) (lf 7584194609) (lf 123155906297886))) (node (node (node (lf 5033517067) (lf 14362034262) (lf 5033517067) (lf 5033517067)) (lf 3288702989) (lf 9003002018649834406036) (lf 3293443)) (node (lf 17044108140551) (lf 66524279136309) (lf 68725718605901) (lf 3359063)) (node (lf 50031738707979) (lf 139101174472885) (lf 1044962122311188646) (lf 15369109520)) (node (lf 319523) (lf 7315529805) (lf 203416228479026) (lf 14362001443))) (node (node (node (lf 17043571204107) (lf 15369764960) (lf 17043571204107) (lf 17043571204107)) (lf 11409866894) (lf 66526426882133) (lf 3490077)) (node (lf 118207768879251) (lf 136902151184567) (lf 123160269340830) (lf 3490145)) (node (lf 1288046537603203086) (lf 581699) (lf 132506789159081) (lf 123155503644696)) (node (lf 1482925) (lf 5436465167) (lf 16712130775) (lf 12214452278)))) (node (node (node (node (lf 4764917767) (lf 138550948364346) (lf 4764917767) (lf 4764917767)) (lf 3825606697) (lf 1080987069898653896) (lf 1121531562716496056)) (node (lf 1204243) (lf 4094074901) (lf 123709622509721) (lf 3359031)) (node (lf 31338296188951) (lf 1414162721943142426) (lf 1013431976446263456) (lf 3252619)) (node (lf 53328528793625) (lf 127008023044231) (lf 16175177901) (lf 16107044892))) (node (node (node (lf 110511187435657) (lf 16107044931) (lf 110511187435657) (lf 110511187435657)) (lf 102815948431499) (lf 5973385237) (lf 1139548161054703804)) (node (lf 7748434236364146507923) (lf 101717107957927) (lf 51133398278171) (lf 3547567)) (node (lf 1269787) (lf 68723839311931) (lf 6913024071) (lf 83572547584016)) (node (lf 123705863954585) (lf 14564270217) (lf 62129722695729) (lf 131951999451166))) (node (node (node (lf 10403045515) (lf 126458199326806) (lf 10403045515) (lf 10403045515)) (lf 12684992683) (lf 1540279456911376406) (lf 3449251)) (node (lf 47830433718279) (lf 66524279136297) (lf 68725987057693) (lf 3539287)) (node (lf 102265185853586) (lf 1135012671898681516) (lf 66527500755017) (lf 138548129792016)) (node (lf 1368227) (lf 14027432139) (lf 8121131061) (lf 15033172003))) (node (node (node (lf 87420906365067) (lf 138553498501216) (lf 87420906365067) (lf 87420906365067)) (lf 11216124826914660876304) (lf 53332287348761) (lf 3440927)) (node (lf 100615582834823) (lf 106115288703129) (lf 1585320401323098144) (lf 3260771)) (node (lf 122606352326807) (lf 630857) (lf 9150666052578913616040) (lf 131951596797976)) (node (lf 1368103) (lf 5302181903) (lf 16577650871) (lf 15369420854)))) (node (node (node (node (lf 13355786375) (lf 12885639232) (lf 13355786375) (lf 13355786375)) (lf 12416524455) (lf 50033618231379) (lf 2056379)) (node (lf 1812127763) (lf 16443154611) (lf 136904298930389) (lf 3522871)) (node (lf 84628054252200188107210772) (lf 138001394393259) (lf 126459139874978) (lf 3449251)) (node (lf 18143888220177) (lf 1646665) (lf 139104396091597) (lf 10940039198))) (node (node (node (lf 1138699) (lf 737358) (lf 1138699) (lf 1138699)) (lf 1400971) (lf 16443416787) (lf 2056439)) (node (lf 117108257235091) (lf 135801968320663) (lf 1558296054712582170) (lf 3260741)) (node (lf 32437539397643) (lf 68723839311917) (lf 135805324288199) (lf 100065222246416)) (node (lf 106113677861009) (lf 50033081278475) (lf 132506990739664) (lf 12215148598))) (node (node (node (lf 13624369291) (lf 15033172058) (lf 13624369291) (lf 13624369291)) (lf 15906349229) (lf 9076798002144061571270) (lf 3178773)) (node (lf 47832446984211) (lf 35737953443865) (lf 139103322218701) (lf 3440987)) (node (lf 51129505521691) (lf 1441187618913452064) (lf 108807456308923179341512744) (lf 10939990040)) (node (lf 368681) (lf 14832771277) (lf 139104933028053) (lf 16107462768))) (node (node (node (lf 10671497359) (lf 16108003440) (lf 10671497359) (lf 10671497359)) (lf 92484965266054652776169490) (lf 66526963769429) (lf 3195173)) (node (lf 118208171532435) (lf 136902151184553) (lf 123710025212121) (lf 3211625)) (node (lf 720663361889681550) (lf 1876169) (lf 16846184619) (lf 286748)) (node (lf 15503532199) (lf 53331750412361) (lf 1693419988130267224) (lf 138550679928886))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22562d385a9108d 0x19ca44bc3af070d 0x226e35688998e6a 0x121c3ba489d82d2) (w 0x21cc2438776913f 0x52c0b448a1911e 0x1ad632d86b49147 0x227e445889f10e1)) (q (w 0x19e41b186590d65 0x229e38f871c914b 0x196c39148a98d62 0xe1a455c67b0c06) (w 0x1c7c376449b8936 0x13ec38ec71d115b 0x67427d48af8c06 0x22ce44c86e89163))) (q (q (w 0x1a8245ac7350dd1 0x22de37486a18e6a 0x87c16248b9862a 0xb2c16248bb8592) (w 0x19ee32d867a917b 0xb1a45fc23d04dd 0x1e5a460c0f7040e 0x228a461c8670996)) (q (w 0xcd43cb48c581ca 0xd7c19a878e918f 0x232e11e87a29193 0x5aa466c0c70589) (w 0x23460ce88cf8296 0x11d442784cb0f19 0x234e0c484fb09f2 0x61a46ac1bb0309)))) (q (q (q (w 0xb5415748d7820e 0xeac2a1857491b3 0x237619b835c91b7 0x237e2e183e10b79) (w 0x119a470c01d0079 0xe72471c3a7075e 0x16c2c348e5874e 0x3440b648e784d6)) (q (w 0x96c31b48e9832e 0x1a8435648eb84ae 0xcdc1af831111db 0x6f40c248ef833a) (w 0x164c2dd48f189d6 0x1b9438b86bc91e7 0x153226cc4d906f2 0x127430b48f58412))) (q (q (w 0x23e62c9858091ef 0x145a47dc2f703e9 0x1c1c35f48fd894e 0x1cb437548ff8cc2) (w 0x17cc32249018e56 0x241607a81849207 0x4b2483c7d1001d 0x4d2484c49701ea)) (q (w 0x204007490b8596 0x1974394490d8f7e 0x1bbe37886ee921f 0x244e27c89118d66) (w 0x220c18084a90c31 0x145a48ac52b0a5e 0x195c34d4917881e 0x19ce48786728caf))))) (q (q (q (q (w 0x1aba34dc8b309f1 0x1b6a48cc72b0e5a 0x246e37486db8e6a 0x1a8a48ec6590d4d) (w 0x247e33a86a38e5a 0x3a48ec91d0dc1 0x1b6c39447d58faa 0x248e48983609243)) (q (w 0x3a492c7e7001d 0x1f6400747c78f8e 0x1f0e3e1800e924f 0x78433087070d05) (w 0x23fc05d46618176 0x194c361468386f2 0xe1a47fc68506f2 0xdaa494c4df09ba))) (q (q (w 0xbf447d492b86a2 0x126e248849a91f7 0x2422496c20904cd 0x240ab4909836e) (w 0x1cd434b415782b2 0x24be454860282b3 0xb12498c1590d59 0x196434e49338bee)) (q (w 0x24de33c82b3126b 0x24e6296852f0c69 0x19dc49dc71f0da5 0x1b3a49fc457127b) (w 0x250638c86cf8e6a 0xad24a1c6570ced 0x251613e8679126a 0x3a4a3c0ab0225)))) (q (q (q (w 0x3cc09549498f7e 0xb5442d494b85da 0xb224a6c81d0fe2 0x9f415a494f8412) (w 0x1fc423a87fc92a3 0x1b3c37449538fea 0x255e396872a92ab 0x185232cc6590cf1)) (q (w 0xb5443a4679893a 0x23ea4acc7f51042 0xd1c1a488870fce 0x21543e881f492b7) (w 0x257635c83788fa3 0x257e0ec81db064d 0x2586296852f0c6d 0x23ee30e895f11f6))) (q (q (w 0x1f9e44387e703e9 0x221e17b82fd11f6 0x23ee3db85a90f51 0x257e41385a91035) (w 0x194e0f086530d09 0xadc007805704dd 0x8c419583270162 0x258e04081828d0b)) (q (w 0x25960a880eb0301 0xc9a4b3c34706cd 0x3a4b4c32900ba 0x1efe3f487bf12ca) (w 0x25ae0eb81db0591 0x61a4b6c23d04cd 0x8f42c3496f8102 0x1a8c34c49718c3e)))))) (q (q (q (q (q (w 0xad44bac31312e7 0x25e613e831292ef 0x24a2365c7350d95 0x1cb436e497b881e) (w 0x12f44bfc6d112fb 0x1eec4bd87b69303 0x158444849838f66 0x108c25e4985911a)) (q (w 0x1ffc4bd87fa930f 0x158442b497b8fee 0x15942a8498990b2 0x24ac0fa498b83fe) (w 0x1f663ec886f10ee 0xbb44c6c1c306d9 0x264622580c4931f 0x24fc0b64993854e))) (q (q (w 0x264e0528992932b 0x265e09a81330a26 0x111c15380a70189 0x3cc4a589970302) (w 0xbb40e1836909d6 0x265e10485509297 0x1ea24ccc20904dd 0x21924cdc7b50b56)) (q (w 0xcd43cd499d8846 0x158447d499f866e 0x25ac00749a19336 0x29c4c8496b8bee) (w 0x206c2d588249347 0x20f42d58856934b 0x1f363e6800e934f 0x9aa14ec29d0189)))) (q (q (q (w 0x10ac23149a98476 0x15d24d6c4911357 0x26be2e085bd0762 0x1e524d8c1fd04d9) (w 0x26ce40887b50272 0x26d61a28281064d 0x26de295852f0c25 0x26e61d783b50b85)) (q (w 0x1e4443b84d110bd 0x95c12f85869377 0x14b41f085a4937b 0x27062e98602937f) (w 0x270e0f481ef0611 0x1c324e0c7191381 0x1c7e352870d8e3e 0xc1a39ac7350e11))) (q (q (w 0x189a4e2c1e903de 0x195439589c78ba6 0x1cae1af86af0cab 0x189c4e4c91906bd) (w 0x273639686989397 0x243c38449cf8e16 0x13f24e8c627121f 0xa841aa44fd8e3a)) (q (w 0x27564ab871a93a7 0xc4a4ebc6010c46 0x276e1af89d991da 0x1c9432349dd84fa) (w 0x784000867d13bf 0x17562ea860293c3 0x1ee24f1c4870c05 0x1cb438549e58ba6))))) (q (q (q (q (w 0x174c2f6885a8e17 0x172a4f3c85d10ae 0xad24f4c65d0e12 0x111c06249eb939e) (w 0x27be1db803a93db 0x27c644585f310b5 0x27c42f685ef10ad 0x27964f287ba93e3)) (q (w 0x24f9c2790581 0x1732323c6490c8e 0x25cc15a46498ba6 0x9f415849f58622) (w 0x1ab432e869713ef 0x27ee19b835f13f3 0x27f616982d50ef1 0xd9a4ffc8ed0629))) (q (q (w 0x7a40f58a0186aa 0x196e32d86a89407 0x1aa641e85ef1095 0x13f44f1c2d913c5) (w 0x14a428f44fd890e 0x1a843944a0583ba 0x17402f8588940f 0x160a504c63f00bf)) (q (w 0xec420c4a0b8b16 0x1622506c5bd0b82 0x160a507c05900b6 0xac1364a118b26) (w 0x285611e826a9427 0x285e2e8832f0c71 0x18d24b9c973055d 0xb543d24a198b26)))) (q (q (q (w 0x287613e85ce9437 0x17a250fc5f50a3d 0x24c41584a21888a 0x126c07784609263) (w 0x18ec15486349447 0x289e12b826a944b 0x253416c81b50ed5 0xbac1b34a29855a)) (q (w 0x28b62b185ba9457 0x18ea517c58b0b75 0x17443014a318892 0x1b1e39286c69467) (w 0x213251ac1bd0301 0x15543024a378ba6 0xedc04a4a398b86 0x28f61a486389477))) (q (q (w 0xe7251fc2d91051 0x11a42318a418752 0x291619d87869487 0xe1a523c443070d) (w 0x56a524c48d0926 0xe1a525c4630166 0x273436e4a4d894a 0x293e0f4830a939b)) (q (w 0x197632e87090b91 0x17aa384c43d070d 0x29463088617054a 0x174c529c47d0c05) (w 0x173252bc2cb14ab 0x89c2b949d193a2 0x9ba52cc6110c2a 0x97c1b54a5b847e))))))) (q (q (q (q (q (q (w 0x160252fc9bf14bb 0x1d7c0074a618c3e 0xdb4150836a8ebf 0x2996394862894c7) (w 0xde400089df0d71 0x277e1a484e68d73 0x299e231843d0a25 0xe1a0f1c1e3001d)) (q (w 0x14bc528440f881e 0x1dc0c14a698c22 0x145c1ef851294d7 0xdec1c084b314db) (w 0x60c05588f094df 0x23fe47f81e094e3 0x144a539c27d0fdd 0x18d253ac515075e))) (q (q (w 0x50c3c64a77888a 0xea41cd4a79909e 0x138c1c084e494f7 0x139620384fa89c7) (w 0x29f627581b712c9 0x29fe30882270c29 0x2a0623483a908c5 0x10e41ea825511fd)) (q (w 0x189c31482dd05c2 0x1ca41af816102c6 0x13da541c6ad0cd6 0x34c0b44a859166) (w 0x2a2614182c4950f 0x5aa545c72d0ce9 0xcdc0cc8313123e 0x7142058514951b)))) (q (q (q (w 0x147e2f9851e951f 0x9f425e89cd0561 0xefc35c49cd8846 0x4ec5414a91877a) (w 0x1542541c18f0682 0xc52549c3b1074e 0x4e45438a95923e 0x2a6624a8462952f)) (q (w 0x2a6e158894302d9 0xd7a54ec34106bd 0x105439f492f925e 0x2a7e0d781ab0fea) (w 0x13b43f984230fe1 0x2a8e2b085c29543 0x228c36eca8b0db9 0x184a545c14b097e))) (q (q (w 0x12841c34aa58bda 0x15542e14aa7894e 0x2aae1718a389553 0x103a526c49f1499) (w 0x8cc0fa440f8812 0x2ab610581ff001e 0x2abe14f82a9064d 0x2ac60b588b309f5)) (q (w 0x5a2559c0710806 0x11dc49f4ab58272 0x1d6255bca8701a6 0xf255cc737031a) (w 0x2aee04a80910032 0x13da55ec4c9097d 0xea55fc4bd1236 0x1aac3644ac1844a))))) (q (q (q (q (w 0x2b0e00083c10ca2 0x5fa562c1b30309 0x24d436a4ac78366 0x2b264a182b0926b) (w 0x22b427b4acb82d2 0x24f40b646d38da6 0x24fc0b448ad88aa 0x1532566c0e5127f)) (q (w 0x13ea567c2030aca 0x1b0c1bc4ad187fe 0x1a5e45a86968d87 0x6bc1af89190c51) (w 0xfec27c48b5866e 0x2b562dc861095a7 0x2b5e27a89010c45 0x43a36ac6f10da9))) (q (q (w 0x2b660c18187036e 0x118a34fc6b70d3d 0xc4a56dc45f0052 0x1ac0484add8676) (w 0x2b860e1836895bf 0x117a571c69f0569 0x5aa572cadb073a 0x13da459c4f91166)) (q (w 0x12542884ae788d6 0x2bae072816895d3 0x1152576cad50a21 0x2bc1624aef9276) (w 0x2bce1dd858895e3 0x15a42a6821f0c2d 0x2bde101854c95eb 0xe6a35ec6bd06f1)))) (q (q (q (w 0x2be62a5854d0056 0x15ca57dc5610c21 0x17443134afd8446 0x2c060a584be95ff) (w 0x29b2360c6c106f1 0x1c742ff4b03837a 0x2c1e20685c0960b 0x1b82584c49515c9)) (q (w 0x39415846e18de2 0x160403083c49617 0x22a41af40618b06 0x2c3e1dd8580961b) (w 0x145a588c32f06cd 0x16ea589c5150886 0x1c40b54b158ac2 0xb1401382c2962f))) (q (q (w 0x2c6e17786149633 0xa72110c22111c1 0x76c145429d8152 0x17a629785e88517) (w 0xa222f5c52f0bd5 0x75c107428983b6 0x236e29588da841f 0xa1a2f3c52f0bcd)) (q (w 0x14ac2b8428783b6 0x15ce29585728ae3 0x16922bbc52b0aed 0x14ac2ba45a58a5a) (w 0x23862fa89968aeb 0x287a4cbc52f1441 0x77428f4a1f83ba 0x28862f68afa8a3f)))))) (q (q (q (q (q (w 0x2ba257dc4eb1605 0x7441174ae989d2 0x157e291855e845f 0x17721e0c3710781) (w 0x74c13f45dd8a4e 0x1646292859084ff 0x7ea214c3730851 0x73c0fc41fb839e)) (q (w 0xe4e1b7839283f3 0x26b228ec1d50a39 0x20452d49ad81de 0x221e4ad888694b7) (w 0x2bd24adca2910b5 0x7645564a298bda 0x2b0e1b88ac2955b 0x1a12548c3711521))) (q (q (w 0x193c000468583ca 0x194632880008c9f 0x2325c64b0001 0x19f40f040018c9a) (w 0x19f633f81e08c9b 0xde20f0c68103c1 0x1afc1bc467f8d76 0x19b6396866c86f3)) (q (w 0x19ba333c6f10ccd 0x1adc334466f8de2 0x19c635b86708cd3 0x1a1a340c7250de9) (w 0x1c9c32546878e4a 0x19f6393867c8c97 0x1a2233fc7270cfd 0x1c5c0f046898e2e)))) (q (q (q (w 0x1ade38b86bc83c3 0x235dc7070ded 0x1c1c1bc40018e0e 0x193e373864e86f3) (w 0x1a4235ec6e70d81 0x1aac32846918d56 0x75e0eb800e8ca3 0x3a0f3c1e7001d)) (q (w 0x73400741dd83ba 0x7660ec800e839b 0x3a0edc1db001d 0x1f2400741e583ca) (w 0x1afe3cf800e8d57 0x3a360c7df001d 0x1f8c00746e78f02 0x3e39e800e8de3))) (q (q (w 0x7d2003c00703e9 0x340fa400b8016 0x14841ba851c801b 0x147611188da83eb) (w 0x2aca37ac18b152d 0x65c55b46f78336 0x11e423786bc8e0f 0x11e60a18adc88df)) (q (w 0x1c5e005800703b5 0x1702392c33506bd 0xe8c47f472787ca 0x155c2ac88fe8e5b) (w 0x156636e816a8aaf 0x1cf6301894108a9 0x12fa3c0c13b15d5 0x13440a186291242))))) (q (q (q (q (w 0xe2c35c479f8676 0x3f40ee47c98722 0x194437d47df8206 0x18a4339816a8fc7) (w 0xd8c45486048ce7 0x236e002815a9153 0x22f254bc13b150d 0x11f457748bd84f2)) (q (w 0xb2c5884ab38cee 0x2b762138a90956f 0x1152577c9210979 0x11f406984bd12fe) (w 0x36439e4af58846 0x2c0e2f686448e7b 0x189a588c6dd0979 0x2bbe19d814315de))) (q (q (w 0x189c23c85c70979 0x221e4438368963b 0x16020b3c93d02cd 0x2b2a58fc51b0b16) (w 0x96c2d24b2184fa 0x2ace0698ab29647 0x75a592c0d908a9 0x9e44664b278046)) (q (w 0x1cf616c873c919b 0x22b2548c38b1521 0x2ca623e80d30326 0x182595c70b0b91) (w 0x34c22a4b2d8b26 0x2cc62fa8644965f 0x1af62c886bd0e05 0x2cce33e86ff0abd)))) (q (q (q (w 0x6123f1c7e303e9 0x229c555407b80f6 0x6dc4824aab8cee 0x2cde1e58ac2966b) (w 0x612577c4d115dd 0x163447f4b39818e 0xcdc497458d8b1e 0xd1c1b5458f85c6)) (q (w 0x2cf62b08af89677 0x16f259fc41d08c5 0x174430a4b418b2e 0x2c725a1c6270596) (w 0x12f258ec4d10286 0x18ea5a2c13b09a2 0xaa42f44b478552 0x2d2e38686de9693))) (q (q (w 0x18ea5a6c5950b81 0x16025a4c6351692 0xfb427a4b4f87b2 0x24ec375845316a3) (w 0x114a5a9c6df12fa 0xfac1f884f512aa 0x19124aacb530976 0x108c4aa4b5389da)) (q (w 0x13b407a846296ab 0x29de2218a7696af 0x6bc1af4b599692 0x117c057842e96b7) (w 0x1c042c84b5d88ce 0x188c2aa8a2e8e03 0x187c3224a2f8bfe 0x17041d885bc96bf)))))))) (q (q (q (q (q (q (q (w 0x172458f862296c3 0x1c6438d873512ae 0x2d8e48084f6963f 0x244427b4b658c4e) (w 0xd41154b6786be 0x2da62bd854a806b 0x2dae2a983ab0a99 0xcac5b6c29b0511)) (q (w 0x1a6c0b44b6f865a 0xebc1da88f296e3 0x2dd605882c496e7 0x2a0a5bbc40f0a29) (w 0x8e42d24a8389a2 0x4d2530c58914c2 0x264e1b481331326 0x144a5bcc2390655))) (q (q (w 0x2dee2748b77091a 0x2df61be83a716b9 0xdf42f9839516b9 0x2dfe2b185c2872b) (w 0x28ba5c0c41d0b99 0x2812517c957114e 0x164c47980610ac6 0x2940624b838c36)) (q (w 0x2c8a052c133026a 0x2c8e2c0858907ca 0x189c16585d11549 0x1bac35a895706be) (w 0x2a8c1fd84f90de6 0x784346822e970b 0x2e162b08b84970f 0x18a25c4c2ef06cd)))) (q (q (q (w 0x2e3627c8b8b9202 0xb2416382990515 0x40c5c8c20d171f 0x2e5623584fa9727) (w 0x11625cbc46b0c29 0xe1a212c42501ba 0x123c1c34b998ad6 0xea457c448f8932)) (q (w 0x128c1c34b9b8a96 0xc041b644a38956 0x2e762248a508957 0x2e7e2b085ed1442) (w 0x225e22183df112d 0x2e861be856b14a1 0x18ea5d1c5950b75 0x185a5d2c59b137a))) (q (q (w 0xcdc1af4ba78602 0x2eae19b83609753 0x2eb62cd834d0c75 0x2ebe2f0834b0c71) (w 0xc9c19580b10511 0xdf41d88a508513 0x2ece2aa854a9763 0x190c2f182e90c29)) (q (w 0x2ede15485ea976b 0x185a5dcc61b1605 0x2eee2f6856905e6 0x2ef62c9856d0b79) (w 0x15ce2b981eb0bd5 0x2b725dfc40f11e5 0x186c3224add8842 0x2f0e2078ba29783))))) (q (q (q (q (w 0x17025e2c6db0975 0xcdc5c24bc787f6 0x2f2e12f86389793 0x18525e6c0d102d1) (w 0x168431b4bcf85ea 0x2c7619d8b1c97a3 0xe4a5e9c595070d 0x194456186c506ee)) (q (w 0x12f400b804d013e 0x5e22a84530976 0x9de13b867d0d25 0xf021bbc43f070d) (w 0x19f64ae83938d8e 0x17242e7828f0bb9 0x1a4e2cd8636851f 0x2c92362c5970b81))) (q (q (w 0x2b419446c788ee 0xe1c2cc8b48964b 0x108c00b4bd58c36 0x2f5e30d8a18802f) (w 0x13dc3758a2f0dd9 0x197628d865c945f 0x2f6630285b306c5 0x2f6e2e582791265)) (q (w 0x13da5eec9010c4d 0xdf42704bdf8e3a 0x221e1a4888697c3 0x5b25f1c5c70561) (w 0x29dc1c34be581ca 0x12b253bc59316e6 0x17025b9c37b0702 0x15942de4be794ba)))) (q (q (q (w 0x1b3c36d801697d3 0x12f200bc4f70dd2 0x1a5413f45598ab2 0x2fb62b3861097d7) (w 0x10ba5f7c47509f5 0x1b543874bf18876 0xe042cf8b4897e7 0x15a4181861697eb)) (q (w 0x108c22a4bf78bda 0x2fee211845297f3 0x22b25fec5d3125d 0x602456c0d30846) (w 0x25fc22c4bff81fa 0x247418a4c018976 0x2f564948bd49807 0xe1a602c5e10c29))) (q (q (w 0x225c3084c078892 0x12944944c098c6a 0x18d2605c5170a2a 0x34454d4c0d8b32) (w 0x303e59586d09537 0x30461c383e50b75 0x185a609c0d91399 0x182c2dd4c1585fe)) (q (w 0x2eda60bc59f0c6a 0x306630a83690892 0x1baa5c5cb8b09ed 0x17aa32ac4f70caa) (w 0x30763098c1b888a 0x2d9260fc5f10c89 0x612610c4d7034e 0x50c25e4c2381e6)))))) (q (q (q (q (q (w 0x309e2f88616984b 0x30a601380af03ad 0x1982615c4c9002d 0x46c21b8293013a) (w 0x58425e8217049e 0x1b6c1af836102c6 0x1bcc37486b50ce2 0x108c55f411b866a)) (q (w 0x30b62d487ee8cc3 0x1d82617c2e30ff9 0x8f41964c3181ea 0x30d602e81d89867) (w 0x30de26489131755 0x1ff44a984871861 0xcec3144c3189e2 0x30ee116826a9873))) (q (q (w 0x156e2ad855d0b19 0x1e0a2aec2410659 0x174c3fe458d8996 0x121c1718b66987b) (w 0x5140a38650987f 0xd7c14a8626828b 0xb6c1af4295867a 0xa6c19642db8662)) (q (w 0x16ac3f74c418656 0x2c4a44c438ff2 0x1722622c7f7001a 0x170c3fd4c478ba6) (w 0xebc1da8c498b52 0x13245174c4b8fde 0x132c55f4a2f8ba6 0x313e0038c44989b)))) (q (q (q (w 0x1fc2628c1910f05 0x13b455087ef12aa 0x13245178c510f42 0x17fc28d8bb2945f) (w 0x1b3c38587190b92 0x1d8406984550da2 0x16ac5a687f9154e 0x1fc43f787a10846)) (q (w 0x28bc3fa84e909d6 0x11ac3fb87fd0ba6 0x15843fc4a2f8c86 0x29343f78bc30b56) (w 0x31463fb8bb3893e 0x1fc42b08ba3091d 0x1fdc2d58b550ff2 0x1fd426487ef08d6))) (q (q (w 0x1fcc5178c511747 0x28145a78a18945f 0x17025a7c5610c16 0x28bc3ff8c518b26) (w 0x164c5a78a76945f 0x181c3224b4f91e6 0x2d543f745bb8b76 0x1fd43f886078992)) (q (w 0x16ec2ca8a4d091e 0x11ac3fb8b4f0ffe 0x2aa42ff45bb945e 0x188c517c72f114e) (w 0x2aa62e9846b0992 0x2fec25d83f10fdd 0x188c39486cf0db6 0x13443c14b4f8846))))) (q (q (q (q (w 0x29243f88b4f18a7 0x1ffc2e98aa90fea 0x1fdc2c585950b26 0x1ff4554c5c108d6) (w 0x2e8a2ddc5bb169f 0x1ffc55487fd092a 0x1ffa554c5bb0c36 0x1fd2303c61b0c0e)) (q (w 0x11ac3fb86071766 0x2d3c55487f10b76 0x19142a082668b77 0x16ee2dd87f28a83) (w 0x16ec303cc2d0ff5 0x2aa603e826c8b77 0x1bda5a7cb1d0f05 0x255c5a746f78296))) (q (q (w 0x1ba4375865b0db6 0xfec26484f50de6 0xf5c4b887e90fe6 0x1fec20487f507c2) (w 0x2d3e23585bb0b52 0x1ffc30d8b0317e9 0x1fe43fb8897169e 0x16ec2d487fb0b56)) (q (w 0x1fcc37b87a0969f 0x16f42b084ad09da 0x1fd44b887e9169e 0xf841eb84090e7e) (w 0x312c2358381081a 0x1fec2d587f90b76 0x135c3c14b4f8b52 0x1c8437784f51747)))) (q (q (q (w 0x16f42aa85d30bfe 0x2ece2d487fb07f6 0x1fe45d985b916d1 0x2da62d487fb0b56) (w 0x162c2e98ba315ad 0x2b5e1fd8b690b0e 0x6743f48ba31791 0x1fc3f583270f42)) (q (w 0x9ac17c82a10532 0x82c2cb857b188a 0x152c2a885bd03fe 0x2b5c3fe8561154a) (w 0x28643fa84190ffe 0x11ac32086430a0a 0x16ac3fc85bb112e 0xe1c22285a90ff6))) (q (q (w 0x2b5e3fb8c4b169e 0x271a5b4cb550fe1 0x17cc5b44ba3866e 0x1fe423584c90c8a) (w 0x1fec50c87ff0b56 0x2d3c1c384450b52 0x1fdc2dd88971896 0xb8c1b687ea96d3)) (q (w 0x108c58f86030596 0x1fc43b08c530ba6 0x2924553850f0ffa 0x1fcc5b487f5093e) (w 0x225c2358a190ffe 0x11142d487fb0b76 0x1fdc6258b4f070e 0x13ec3fa4ad795ae))))))) (q (q (q (q (q (q (w 0xdac37781890a1e 0xc2430182a10e42 0x1ff41fd846b0596 0x13245ee84fa963f) (w 0x624287832f0fea 0x174c58f836d06ce 0x2c7e1fd846b0ffa 0x18fc2a585790b79)) (q (w 0x2d562648b5496d3 0x2a9c24d87f50fe2 0x163a5d9c46b0fee 0x174c58f87eb153e) (w 0x16a43fd846b0ffa 0x15845b4458f8ec2 0x1fcc4c58bb30b1e 0x186c30f87ff0fd2))) (q (q (w 0x1fe42dd8ad70c7e 0x2d3c2d487fb0b56 0x82c041826c8b77 0x2a7e11f826a9317) (w 0x16ec5a783c500b6 0x2b5e11e832a8b77 0x16ec3f74b1f8c3e 0x2d3e29e826c8b77)) (q (w 0x2da637486cf17f5 0x18e25eec4c909ea 0x132427a4c458536 0x2fec211898098a7) (w 0x265606989949303 0x315624f8bc31499 0x1fe462bc56111bd 0x1fbc2d487fb0b56)))) (q (q (q (w 0xe6c0128a1298b3 0x1fdc62c848f1427 0x1fba62cc5bb1896 0x126c5094c499892) (w 0x174c30182e30ec2 0x31643fe85bb08d6 0x22c438e87f71896 0x11145eb87ff08d6)) (q (w 0x1fec3fb83870886 0x312c1fd87ef0b52 0x316e0c4836a8e3b 0x1bbc31284fb065e) (w 0x317638d872112ae 0xcbc27d89010c49 0xb2c1b683670312 0x16f42c58c5d0c06))) (q (q (w 0x11ac2e9871d0fd6 0x2f5c3ff8c590ffa 0x1fdc1c38443088a 0x1fec6258c4907f6) (w 0x153238ec7ef0b52 0x2ecc2c7890183fe 0x16f43f487f30af2 0x16ac3fc863f0c3e)) (q (w 0x11145eb87ff18b2 0x1fdc62583870886 0x2ece3f785a90ff6 0x151c322845b15f1) (w 0x1e8403f826d0a92 0x312420c8bb30e3a 0x16ac3fc85bb1896 0x1fca2a4c4f10fde))))) (q (q (q (q (w 0x29ec3f4849b0b1e 0x9b4133807d047a 0x2f5c3ff8c590b76 0x312c1c38443088a) (w 0x1fbc2d487fb0fee 0x150c62584f10832 0x1fe42a485650b76 0x1fbc2d487fb0b56)) (q (w 0x17042be86448b1f 0x2ece19b8bfc8e3b 0x9453d845b0e39 0x150c2c7826d04ce) (w 0x1fe42dd85490a7e 0x1fbc2d487fb0b56 0x16a45a687fa8a7f 0x314c2e98b048a93))) (q (q (w 0x1fcc2c0861b0ffe 0x1ff42de85550a76 0x16ec2a483d707f6 0x1fec62c853f0b2a) (w 0x1fbc2d587f90b52 0x10242a4453b88d6 0x16a43fd853b0fea 0x2924509453f8fde)) (q (w 0x16ec62587f70a7e 0x12ea29dc53b0fea 0x252229fc4f71236 0xf122a4c15302a2) (w 0x163e2c4858307b6 0xdf425a45bb8c7e 0x1fdc62744b18962 0x284e17e836c896b)))) (q (q (q (w 0x145a582c2f706d1 0x17cc4a94c498a76 0x88c1074c4b8bda 0x314e0dc836c989f) (w 0xc9a62cc1ff04cd 0x2fe262ec32b0162 0x12d262fc6e90d9e 0x5aa630c2f705fa)) (q (w 0x69c3be4c638276 0x2e765ce861098cb 0x2962633c27d0b95 0xaca2b9ca510ae6) (w 0x174416585c9139e 0x119a528c6110c2e 0x26ba614c45f1852 0xf5c20c4c6983d2))) (q (q (w 0x27fe4ff836098d7 0x119a636c29b06ad 0x4144934c6f97e2 0x31ce05681da98e3) (w 0xb1a63ac23b16dd 0x75c1374c778412 0x3fc3ea4c7983b2 0x9f41574c7b820a)) (q (w 0x31fe0d7876c98fb 0xd82640c9d306d5 0xc4a641c335034a 0x3fc0c04c8592e6) (w 0x31be6378468990f 0x220a644c27d0b99 0x28142c24c8b936e 0xdd429089e0991b)))))) (q (q (q (q (q (w 0xed41d58466991f 0x1ab40ac82ae9923 0x32563188bb69927 0x11a423180251481) (w 0x8c01285529483 0x40c07e8906992f 0xc004810e9933 0xb0c0818c729937)) (q (w 0x15842a64c9d858e 0x2f4e4dc8bd2993f 0x1622650c29b0515 0x11521edc58307b6) (w 0x4e43c54ca381ca 0x13da652c8050f52 0x165c2c14ca789ae 0x2c00387c29953))) (q (q (w 0x20c0c24cab901e 0x99a657c0f1195b 0x1c658c1d903ae 0x1bbc3874cb38016) (w 0x32de23a8abe996b 0x9ac1338057164d 0x32ae0068caa964f 0x2c9a65cc1530655)) (q (w 0x346594cbb98ba 0x32ee65d832a9967 0x2c35f4cbd8462 0x1ecc00687b3000e) (w 0x18dc22485e8997f 0x1f1a661c63b1983 0x208c003800b001a 0x331e04187c6998b)))) (q (q (q (w 0x79a18fc31f04cd 0x2bba664c0810106 0x2046634ccb8ba6 0x8cc04181d8998f) (w 0x13e2666c26704da 0x2f7c3014ccf8806 0x33465b5839a97bf 0x2bba669ca1f0b75)) (q (w 0xa841934cd58846 0x336610f826699af 0x166c30d8cc11759 0xe242a94cc1869a) (w 0x32de2118cb699b7 0x17a266ec34d0511 0x2c41644a319462 0x33862d08c6899bf))) (q (q (w 0x8d4671c59b0b05 0x289c1954ce58c36 0xa6466b4ce78462 0x179e51885e699af) (w 0x28c620184071091 0x33a626484cb0f35 0x202c0a98151124d 0x13ac0db818499d7)) (q (w 0x33be4be898699db 0x33c60f88597135d 0x119c1ce837d085d 0x121c3b64cf397e2) (w 0x32442ba4cf590d2 0x33de20785c29923 0xb2267cc0b50515 0x81c5c74cfb8532))))) (q (q (q (q (w 0x202c265878499fb 0x34062c985bc99ff 0x99c041821f041d 0x174c4f14d0384d6) (w 0x13b40a88c869a0b 0x1fc040800e990f 0x135c27e4d078106 0x41c4b54d098806)) (q (w 0x17dc10382c89a17 0x343e30f858e9a1b 0x31ba688c4c9157d 0x135c4354d13804a) (w 0x1d5a674cce90f1e 0x18fc6374d158ba6 0x144c53684e698df 0x1b4e3698bf89a2f))) (q (q (w 0x1aa37ec6870df9 0xf8e047809307c6 0xc409989ed0255 0xd141b4403181e2) (w 0x1914191826e93db 0x34665b9812e8647 0xda2687c23d1a1d 0x346e320834519ae)) (q (w 0xd1c1a28cd91965 0xdfc2958af89a3b 0x139a690c5291a3f 0x26ea691c37b06fa) (w 0x8f466c49bb99d2 0x349e17f836c9a4b 0xe1a4e0c6cf1381 0x105a694c40b0822)))) (q (q (q (w 0x34ae1f083b10b72 0x34b6010802704d9 0xb1c1618d2f98e6 0x24a42704d318c86) (w 0x32a2699c44907be 0x345028d35846a 0xed457e4d378506 0x185a69cc6130c2a)) (q (w 0x17ac222837d15fa 0xe0420c4d3b9a72 0x34fe20084f89a7b 0x2dfa6a0c34906cd) (w 0x350e1be8b7f881e 0x28662c98b471431 0x2d1e31b8d330c75 0x2d82699c5610b79))) (q (q (w 0x14f41334d458b42 0x16f412b8ca91a8f 0x103c2ef8c69168e 0x16846a289290c6a) (w 0xf7c5d24c698f66 0x3514634841918d6 0x12fc1dd89bc98d3 0x50c27c86e90db6)) (q (w 0x1ebc3d681a90996 0x1df43d28c69082a 0x2d1c1a683510f46 0x16843d983fb1a8a) (w 0x17841a5863698d3 0x35262c98d458c3a 0x35026a5c56d0b85 0x2ef465f4d4185fe))))))))) (q (q (q (q (q (q (q (q (w 0xbcc6134d499a92 0x353e2c986369a9b 0x184430c863f0542 0x190457646198bc2) (w 0x2bb649486390c7a 0xcd46a8c14313b9 0x1ebc0d787ad0efa 0x1e943ad87a115da)) (q (w 0x182417c82fb05d2 0x17843d982cb0542 0xcbc6a746098ad6 0x3094371865b0626) (w 0x1eb43be84230286 0x1eac13e8bd70986 0x18fc2f885ef0f42 0x178430c86090c2a))) (q (q (w 0x35243d18bbd197e 0x182e3058bd68c13 0x110c1c3859f0b81 0x1ecc2b5860b112e) (w 0xe1a304cd010c12 0x255c368460b8826 0x2bb62748b088c33 0x10bc5ae80050739)) (q (w 0x89c1da85769613 0x13243d6460f8c1e 0x1cf623e873c9a93 0xb0a634cc690b81) (w 0x11f43b14d5385de 0x11f43b04d55902a 0x108c6124d578ffa 0x356e03f841a9ab3)))) (q (q (q (w 0x309a6aec3b10aed 0x11f43b74d5f85de 0x11dc43a4d6188ea 0x1daa6b1cd610ef2) (w 0x1d6a6b2c851090e 0xbac1b64d67890e 0x3f466f8bfe9ad3 0x144c1d88c0699bf)) (q (w 0x301e275851714da 0x106a67cc29f19f1 0x13026b5c37d0702 0x359442d4d6d8846) (w 0x11dc41e4d6f9ac6 0xa7c1614d718ed2 0x25ae4b589069ae7 0x18926bac1010d7d))) (q (q (w 0xeac5724d77921e 0xd441b343ab88be 0x35ee02c82669af3 0xa2a6bec43f085d) (w 0x35fe16382c3015a 0x97c1338209135d 0x75a6c0c1e904ae 0xecc01d4d838102)) (q (w 0x239e11f88e69b0b 0x245a6bdcd7b04d9 0x2f4a6c3c37b154e 0x2f4e30b8613088a) (w 0x18fc6bf831b0585 0x2fe45f985ce8637 0x88c1364d898846 0x36360c58bcc9b17))))) (q (q (q (q (w 0x18fc0c382650659 0x3f414282c50c86 0x364604089a89b1f 0x115422b838f1339) (w 0x11ac30b8d6e933b 0x14ac25786109b27 0x36561bf852f070a 0xca4195823b18e5)) (q (w 0x1b2634886c89b2f 0x145a02ac05500d5 0x6c01d4d999492 0xcd40d489228037) (w 0x3ac07889489247 0x36761a9863a9b37 0x147a50fc529143d 0x112464a451f8a52))) (q (q (w 0x2bf62958afc992b 0x32625d7c61d175d 0x13b446b4c99820e 0x31861768c6091af) (w 0x312a6cfc1bf1425 0x35846b24c4b8bea 0x35960798d9a9ac3 0x2eb259ac4ed1669)) (q (w 0x3438b4bad8c36 0x2c6e2f88b1a8e2f 0x9aa670c1f119c1 0x186c50c4d9b846a) (w 0x34360848d0c9433 0x2e825bec3af16f9 0x186c5d24ba186fe 0x2a5e0c58a96974b)))) (q (q (q (w 0x31ba647c1d5191d 0x7bc6604c6f8c82 0x2bb62f78aec9983 0x2e4a53bc61b14ed) (w 0xdc433e4b93800a 0x298630f8a608cfb 0x34e2603c52b180d 0x7a46784d39936e)) (q (w 0xc60f5803099e3 0x155a2adc5230ab5 0x67c68445578a46 0x43400281109a13) (w 0x4462fa8b92821b 0xc25c9c00918e9 0xdec5c14031800a 0x30fe0d78c3e9707))) (q (q (w 0x281208dc1430235 0x6443cd4c758a8a 0x203c6554da190ee 0x368e1a089ca9957) (w 0x29c24e0c9c117f5 0x50c3304a7189d6 0xc46d4da58996 0xac2a18c4e91b7)) (q (w 0x36a637784f69b4f 0x36ae172834f06cd 0x36b642684030ead 0x36be39c84030f15) (w 0x32cc6d8c2e506cd 0x36d65268b1a9b67 0xf126dbc0fd1511 0x14b40304db987ae)))))) (q (q (q (q (q (w 0x36f62948dbb8706 0x36fe295852d0b79 0x3706426838f1119 0x370e10481fd135d) (w 0x140108ca10581 0xb0c0568ca09b8b 0x68c3c34ca1858e 0x372602e8b269b8f)) (q (w 0x2dae2a68b6b0aed 0x3251ac4eb1469 0x2dd45ff4db79b6e 0x1740bf4b7581fa) (w 0x271a6e5c08104d6 0xd3c65f4dcd9242 0x374607981809b9f 0x75a6e9c2031afd))) (q (q (w 0x36dc6eacc9d040e 0x376615486129baf 0x10163a684051081 0x31da46ac07f11a9) (w 0xcec4e34c778bea 0x160c1ed85a49bb7 0x377e0068c789bbb 0x1c005800d0de1)) (q (w 0x33442a948839106 0x217c5fc885099a3 0x378e2e9885c9bc3 0x379630f823d1975) (w 0x118a634c5a118d1 0x840424de7887e 0x37ae11a82669bd3 0x24865a289210c4d)))) (q (q (q (w 0x2126f6c3e900d5 0xd146594def80ae 0x30746af4df1868e 0x37ce07d89329abf) (w 0x330a6fac57b0b79 0x108c2e44df78c3a 0x16842f38bd09bf3 0x4ec2688af49bf7)) (q (w 0x2c00681dc9bfb 0x2daa6ffc529000e 0xa0438b4e018412 0x381600681d69c07) (w 0x10fc2f54e078016 0x382e2e988909c13 0x38363cc84d110d1 0x1fc2707c0d317f1))) (q (q (w 0x101c27c4e119aae 0x38560c4836c9c27 0x9c1008e030589 0x385e30e86368403) (w 0x291a70cc61f0b05 0x386e23184690752 0x2fe270ec32f064d 0x34346ba4e1f88fa)) (q (w 0x388666b82889aeb 0xb1a203c407115d 0x185a711c0230042 0x42a712c3b1075e) (w 0x289a713c4950952 0x38a6193832d00ae 0x24ca715c0fb0eb5 0x8241614e2d8202))))) (q (q (q (q (w 0x380a718c5f51c5f 0x17d416282c70406 0x243e48789c69c67 0x15a45528c1b0c2d) (w 0x316271ac2ff0bda 0xbf44c64e37847a 0x38ee1048cd09c73 0x37fa6bbcd770b95)) (q (w 0x1da271ec2e905e6 0x343af4e3f8b52 0x1dcc00387730016 0xbc40fe82c69c83) (w 0x8c462e4e438c86 0x3400381d89c8b 0x2c00387cc9c8f 0xb0a724c845001a))) (q (q (w 0x4e43c74e4b8506 0x393e0b588cf1c9b 0xc9a508c61b1421 0x7641334e518c3a) (w 0x37fc0ec8a109ca7 0x1a72ac34f06a2 0xd9c1a8834f1b7e 0x39546df800a9caf)) (q (w 0x395c1b38351069e 0x39546df800c9cab 0x39561b3834f06a2 0x395272bc70d0ced) (w 0x52c7264e55977a 0x14b42d08cb29c9b 0x396672a82ff05f2 0x396e30885df19ed)))) (q (q (q (w 0x32ca728c3491ca1 0xbfc17c8e5d9b7e 0x8b41334e5f9caa 0x2b6a731c1f71cc3) (w 0x186c5e847098e12 0xd4472a85bd0c1a 0x1daa56dce591cbe 0x249a5e8c0e501a2)) (q (w 0x3956005800d000e 0x39660d381a30e6d 0x1df25e6c14b1799 0x1e1272fc1430296) (w 0x34c4034e658276 0x1fc2733c7630f46 0x39a65e8876101a6 0x3952735c00b001d))) (q (q (w 0xd3c1b44e5590de 0x22ae4558d8c9cdb 0x3632737c0e50565 0x6e41b54e718272) (w 0x338e11c8ce29ce7 0x39d6169819506bd 0xc44189804b045d 0xfa61f485a49cef)) (q (w 0x39e607780f903b1 0x38ba73dc5691829 0x1b745a24e2f8c86 0x32262118c889cfb) (w 0xc4c2e684b70c4d 0x12de351870b12ae 0x8540f082cd03f1 0x1c142c885af06ba))))))) (q (q (q (q (q (q (w 0x8bc34686910d12 0x189c025824b07a6 0x196c39483130622 0x1c4439a85250d6a) (w 0x73c19b85cb1aee 0x1854603861683f3 0x18fc0db86898952 0x13dc2e88b968d1b)) (q (w 0x22c01d4b978c4e 0x29c0968c078766 0x190407581850302 0x14bc29586109aef) (w 0xc9c15b82669cff 0xd0426889209d03 0xbec1818e489243 0x3a166bd8c9c9d07))) (q (q (w 0x23f2743c07f04d5 0x7bc52748fd836e 0x3a2660184be949f 0x2c82745c16509dd) (w 0x60a746c7f11cd2 0x1642747c4eb037a 0x174c31247038e06 0x135426986c29d23)) (q (w 0x2b462418ad09d27 0x5473b81df03f5 0x5644fb827d18fa 0x540fd4e958d42) (w 0xb5c16786529d2f 0xb5e11d8e28859f 0x319a714c0c702d1 0x1fc0c14e999bc6)))) (q (q (q (w 0x3a765078a9e9d37 0x26a2725ce4b1afd 0x32d42e549a980f2 0x325e64b8cd0996b) (w 0xc4274fc4d70f19 0x15845524ea18e3e 0x3a9625486149d47 0x1c02753cb03134d)) (q (w 0x10542e141e183c2 0x7d40a286fa8e03 0x27dc1898e99002a 0x564350873511b2) (w 0xcdc31087cf105e 0x16bc35e4ea984fa 0x94421a83a507a6 0x180c30089c70c4a))) (q (q (w 0x1ab438c872911ba 0x216c4a68de31d52 0xcdc3108853105e 0x173a754c7f1103a) (w 0x51428d86cd0852 0x7dc00a80db0a9a 0x1cd415789f70626 0x132435681590d42)) (q (w 0x6745c2835f09a6 0x10a62b0827d066e 0x7e4388869f18f9 0x174457c851b0b96) (w 0x214462a8a211742 0x215441785610852 0x14c413e86210f9e 0x1a2c3478e9483f3))))) (q (q (q (q (w 0x20f2214c04b0c9e 0x1b3642c84d38b52 0x2e120fcc9a703f2 0xcdc0ce86cd1d3e) (w 0x185c26989889d2b 0x1dac74a88510952 0x3aa40fc82cb05a6 0x1fc440e89a70a62)) (q (w 0x17b475441f98f56 0x1eac0fc89a70a62 0x11ac261851883f3 0x7e60fc88069d2b) (w 0x213a74fc18f0f19 0x542144ea98296 0x31f41898311013e 0x1ab40ac86a113ee))) (q (q (w 0x2162214c27d06be 0x21442d484c9170a 0x2c0c275883d109e 0x1f3c4178429129a) (w 0x14c440e83370fe2 0x7ec37e855e9d57 0x31f410983a5002a 0x2374300860313ee)) (q (w 0x7ee357871b0d32 0x1894116851b1415 0x1c2c4ab83111d32 0x20f42d481fb0d46) (w 0x188432289f113ce 0x7ee298827d066e 0x7dc352865718f9 0x1fc116826d0622)))) (q (q (q (w 0x21440d887491d0e 0x9f419b81fb09d6 0x185c62b84a283f7 0x20f42d488591312) (w 0x253416985ed0ed6 0x14c475581fb0596 0x20743f88855134e 0x1bf60d2878c83f7)) (q (w 0x241a38dc07f0e92 0x32bc3b548dd80ba 0x7e40fd88069417 0x9ac69688dc83f7) (w 0x16ac21448dd8156 0x10a63e7882f107a 0x2e143664e99866e 0xcdc42784c9134e))) (q (q (w 0xb4c3b5868d10a2 0x207474c82cb129a 0x282c4834e998fe2 0x9bc4fb805d05a6) (w 0x25dc35281f70cae 0x31c09b80ab0626 0x62438d81850306 0x7ec320827d1d32)) (q (w 0x1fc440e833703f2 0x1b461d41f9900e 0x9b20fdc16b062a 0x87c3e84a0b80da) (w 0x3a660fb82669877 0x195c18a8e630565 0x3aae33a86770d46 0x7ee33d865b03f5)))))) (q (q (q (q (q (w 0x274a756c33b0f19 0xdac1b68eaf944e 0x3ac6734806d0386 0x195c1888e6312a1) (w 0x254633a86770d46 0x9b411681f713e9 0x23a403689f584d6 0x1fc43b58e6912a2)) (q (w 0xf3c04c868291d3 0x5a41d185d90bb6 0x13dc313862902c2 0x1ccc337865909f2) (w 0xc4c0fd86a70de6 0x4543c6813909ae 0x9f44748853105e 0x3ac40b545d98fe2))) (q (q (w 0xc4c353865902d2 0x18842ec88511d52 0x3ab440387f104fa 0x1a4411745d9900e) (w 0x17662ec87aa8bb7 0x274c15782571d31 0x1a0e1b5836d0596 0x1e322ecc5d903f1)) (q (w 0x247c0b748e98322 0x25d274cc31512a3 0x18843c686830272 0x9f41b5832f100e) (w 0x6243d588070fe2 0x101a2ecc1f90bb2 0x25da203c8511ade 0x213a4bac1f7018e)))) (q (q (q (w 0x8d43e8497789a2 0x97c6998d029d5b 0x21643e88ead0612 0x27c44f384fc9a07) (w 0x20f432285ab0806 0x46463e49e782f2 0x1a94377865709ee 0x8b40fb83110d4e)) (q (w 0x279c135826d13ea 0x1e343b584d70676 0x6e40da88510e92 0x46613e8621037a) (w 0x1a646f184b7109d 0x1884255868310b6 0xdac197880704fa 0x153c1d3839a8d07))) (q (q (w 0x89c5f485c30af6 0x2164681821f19b2 0x20c41e89a70b52 0x9b45138c3a93cf) (w 0xdb4531868313ce 0x201c08c8c3b86d6 0x4662ec81f90fe2 0x1bcc427865b08f1)) (q (w 0x20f426b840309f2 0x6e442887490f1a 0x27d2681c27d037a 0x1a0c19789e71672) (w 0x340c1b5836d14c6 0x1fc408c864104fa 0x4662ec81f9100e 0x17640fc8c3b0fe1))))) (q (q (q (q (w 0x1d2208cc1190312 0x16a442c41f980fe 0xb4c4988e748bb3 0x1a0e3f8876b1cd2) (w 0x191a4facd290a2d 0xe8c35c4b3981c2 0x10421c80990026 0x13dc27c862707a2)) (q (w 0x58c0b0816b02d2 0x19bc32c86ef0e52 0x135c18986a70d42 0xd9a04cc33b0272) (w 0x340221cc29b0532 0xecc2e146b98aca 0x8c6274c3b8772 0x169c68088589a07))) (q (q (w 0x39d60ff822310ae 0x1772756c4cb1849 0x1a1c32645dd8866 0x3ac62d389f08d0f) (w 0x13e2759c5931a65 0x16d442c4eb5898e 0x11ac25188b10b3e 0x190c752861510a2)) (q (w 0x217442a86351d4e 0x96c31d4ea78232 0x3a9c2f087d104ae 0x21741368e7504d6) (w 0x16843e84e758232 0x1b430d8e749d4f 0xd840b582cb129a 0x1bbc08c885d06be)))) (q (q (q (w 0x1a9c32c86a10d5a 0x4e43f8827d0626 0x201c40e878d066a 0xcd43c64e758f56) (w 0x1fc413e88069d6f 0x1a0e34187aa9d73 0x1a0a5c0c5d11701 0x20744038e751d6e)) (q (w 0x4e44ec46839d72 0x384020864693b3 0x4e455a816b01b6 0x19640b1824f0c9a) (w 0xb3418986a70cde 0x20bc1b0835f05a2 0x20743f887cf10a6 0x33da020c1390986))) (q (q (w 0x27640204cf78ad6 0x207475b87ab0f1a 0x3a7c4038eb90d06 0x144a020c81d0f56) (w 0x269a341cb77093e 0x23740c149d99772 0x27644a648dd830a 0x207419a87f10852)) (q (w 0x201c08c885d0f1a 0x276653c89788853 0x144c28a84a11a51 0x31f473183109ceb) (w 0x564350827d1d73 0x3af61af8ebb8d5a 0x214275fc25706a5 0x6a43a4876b1cea)))))))) (q (q (q (q (q (q (q (w 0x10a40c486fd0342 0x10a63c6881d10aa 0xcd43f8894d1d79 0x269a760c81d0352) (w 0x46442e8ec11d66 0x13ac42888070f1a 0x16a442c80410852 0x326c0ad4429907a)) (q (w 0x10440c180ab11fa 0x215449481bb11aa 0x1fc214811910ba 0x196c4bc4eb38082) (w 0x13e4761c6f31d83 0x24a44288a790352 0x21542e08b6107f6 0x20f2762c78d0986))) (q (q (w 0xd7c35986ef1a7e 0x1912763c81d129a 0x25e2758c5fb1d62 0x3b2e3568ec98d42) (w 0x3b1642c85931d89 0x1fc442881a91d8e 0x10a4261811910ba 0x2074403878d066a)) (q (w 0x1d240d289dc9d8f 0x25347638eb314f2 0x201c3c683350fe2 0x3ac476249dd903a) (w 0x10a408c885d0fe2 0x20744ee8807066a 0x46442e861b0f1a 0x3ac6765836093bb)))) (q (q (q (w 0x10dc1e8824f0e59 0x13e427b82d1059a 0xd7c1b0816102c6 0x3b24356866b0dd2) (w 0x1e3453c83350352 0x130c4ee84eb10a2 0x20bc40e80410852 0x1fc440387cf10a6)) (q (w 0xda40e1876a8083 0x2b82127c2cb05b2 0x89c68043d185ee 0x10de30d86388853) (w 0x10a442c84070ba2 0xb2c17b8e8c880f 0x1702396c34f06ce 0x7ec2c986f315a6))) (q (q (w 0x213c40381390996 0x1b34197885111d2 0x277608c885d0f1a 0x1f42569c4291d4d) (w 0x35bc4554ea78b36 0x174475382fd0ed6 0x216c3f886390c76 0x23a43c681390e5a)) (q (w 0x201c08c885d10a2 0x186c02083670596 0x1cb608c885d13ba 0xd3c1b382a5086d) (w 0x22ae0da8a12886f 0x213c35384cb1b51 0x1dac6b781a313b2 0xd443e8878d1156))))) (q (q (q (q (w 0x10dc4288807065e 0x2174020872d0f56 0xc224ecc7f10232 0x6d44ad8749080e) (w 0xdac1b38e730312 0x1cb43d5843713b2 0x10408c885d0fe2 0x4e4746440790b6)) (q (w 0xb643c6818b100e 0xd443e88e390ed6 0x101c08c885d069e 0x1eac3f8885b0082) (w 0x216c1278e8c886f 0x4e40e181890fe2 0x10421b836b0f1a 0x10de40387ab080e))) (q (q (w 0x10a45378d5b04d9 0xd443e88e39043e 0xdb41b58a750a2a 0x101c21b81bd14c6) (w 0x10de020811910ba 0x1bcc33d8e710f19 0x1fc43b58d6f09ee 0x330a396c8510986)) (q (w 0xbdc17e8ea70c36 0x23a44ee83670e5a 0x46442e88070e5b 0x23a642884370082) (w 0x18142aa85bd0d99 0x68c27b86ed114e 0x22ac3b58d6f05b2 0xd4431987d10f1a)))) (q (q (q (w 0x216c42884c3069e 0x155468086cc93b3 0x13dc37688a70c0a 0x6240da895b1ade) (w 0x23a43d589d906d6 0x46442e87f110a2 0x10dc261885b0082 0x1eac0c58e8c886f)) (q (w 0x279c46e48e98ed6 0xb6447481bd06da 0xd443e88e390ed6 0x216c02087f1069e) (w 0x10dc4038a790f1a 0x23a24adc11910ba 0xdac12781bd0386 0x10dc3c68a7912b6))) (q (q (w 0x216c02087f1100e 0x10de5f489a6849f 0x39a416c8eab1ce1 0x1f443c68e390ed6) (w 0x1fc4197834f06a2 0xa9456985d891d3 0x23a41b386390c76 0x13ac3d5883d1d52)) (q (w 0x46442e8807080e 0x93c320885b0082 0x2174020872d080f 0x176642888070232) (w 0x1f442d4843710b1 0x20f41a783510c66 0x21642e88d4e886f 0x1dac20185a909fa)))))) (q (q (q (q (q (w 0x39cc0c481b50e92 0x1eac41e843706d6 0x216c3f888510bb2 0x93c20384c30c82) (w 0x10de08c885d0082 0x1eac53c88e906d5 0x101c21b84eb0a06 0x2174403885b049e)) (q (w 0x1b32127c0410232 0x46442e824f15b6 0x1a8c4bc40418082 0x11ac51041198cea) (w 0xfec31288b10ba2 0x262469985c30b16 0x34ca127c85710b2 0x215442c898917a6))) (q (q (w 0x101e2fd89f110ae 0x17044dc83e5070d 0x13f606d8b38886f 0x189a2ecc48309e9) (w 0x293428b472d8992 0x172c2ee85ce8fe3 0x177637d871503ea 0x1eaa38ac41518a1)) (q (w 0x110c21b48b19cd2 0x23a62358510886f 0x3a924adc9290a25 0x6a43c649898602) (w 0x213c26489cb13b3 0x378c4038851066e 0x1cca4eec85b10ba 0x13240a589c703f6)))) (q (q (q (w 0x201c427819d066e 0x269a0fdc85110b6 0x1eac02080f318ee 0xb2c171876b03f6) (w 0x7ee42e885b13ba 0x277617482f30fa1 0x122e33f86d90915 0x17042e185a31731)) (q (w 0x182e206860a8b47 0x93c36cc531134d 0x1abc35989570dde 0x93e2d6833710a2) (w 0xd7c16586d9080d 0x201c42e8337049e 0x3232127c5ad03f6 0x34cc2e08b6118d6))) (q (q (w 0x101e11a85971d0e 0x36dc6648a9f1ba9 0x277474281fd0fa2 0x7ec2f88855080e) (w 0x1b3412787ab0082 0x1b4116899883f7 0xb0c6bd8d2e849f 0x207236cc20918ee)) (q (w 0xa7c69d41fb83f6 0x27640fd49e79a72 0xc520fdc851103a 0x93e0a588cf049e) (w 0x29e63d58e8b1781 0x1a8445188cd0625 0x52c1b086ad1132 0x370c4738d30919b))))) (q (q (q (q (w 0x215430d8bc10b26 0x17d44d34b398082 0x29e60208a791733 0x99a697c2a10c6d) (w 0x34ba69dc2351b86 0x34ec3e88d2f854a 0x34ee42a861b0b26 0x34ea6adcd7b1a61)) (q (w 0x2ce659c80410852 0x2d846c5807f18d5 0x16046288d01135e 0x17d431f88550b26) (w 0x29e459c8041143e 0x213a53cc85903f6 0x1bbc27c8b398996 0x1e3419a835f0d66))) (q (q (w 0xba456985c107f6 0x2b4e02088070596 0xb140638b3916e1 0x241c3c68d370272) (w 0xfec2b68d31040e 0x1b646288d0111ce 0x215430d8bc10b26 0x2b4c02085f1100e)) (q (w 0x15b46eb4b3990b2 0x164c2de88e7080e 0x1042f888550c36 0x29e45698b390f56) (w 0x7ec40e885110b2 0x101e076890683f7 0x2bda0fdc4d303f5 0x170a53cc5f5044e)))) (q (q (q (w 0x2b3a209c5630826 0x81c13645638bea 0x21444ec81fa959f 0x7f46bf41fb903a) (w 0xa6c15082c295a7 0xb2452d8c9895ef 0x12dc12782790f56 0x10410485f5100e)) (q (w 0x1ab435088990d5e 0xd7c16586d8896f 0x213a59cc5f5066e 0x216c42e8de3096e) (w 0x217419b89a71672 0x12de020881d100e 0x3332698c2270b79 0x27741cd87ab000a))) (q (q (w 0x1a845d08c27049e 0x213c62a88e11132 0x82459c85610d5a 0xcdc0fd8855134e) (w 0x17c440e880710ba 0x1e32127c041096e 0x1b6c4ab884f163a 0x2ce435686af0d42)) (q (w 0x93c42c85a710ae 0x10440e880710ba 0x164c2cc841a849f 0x186c5cc8644896f) (w 0x9b2127c041049e 0x15bc1c349dd8412 0x2ce62f88bc08adf 0x233c03689dd134d))))))) (q (q (q (q (q (q (w 0x201c42780411132 0x10436c89a69733 0x2e64356835f0596 0x7ec27587ab103a) (w 0x201a127c24f0c86 0x93e127881d1d6e 0x2e6649485011705 0x39d269bc05b0789)) (q (w 0x1c6c46e4d3b8382 0x93c74f87ab0312 0x3a7c3d5471b903a 0x93c0fd871b09d6) (w 0x2f4c2de41fb903a 0x1c6e2e9879a849f 0x1e0a46ec2d506bd 0x108c3244bd385aa))) (q (q (w 0x224c26488689b53 0x39d6201884a9baf 0x212a742c4230b99 0x81c6ad4e8b80e2) (w 0x230632188c09d1b 0x1c00581d70591 0x3a7e3218e03001a 0x13dc27c84751ce9)) (q (w 0x97c12d832a9d4f 0x3aae44d816a9d53 0x19d44ab8643172d 0x11625cbc8990dd2) (w 0xd8a759c36f06e6 0x3b161688eb784e6 0x2b260728ac915d5 0x1e0a677ccef0ce9)))) (q (q (q (w 0x16742c34ec781ca 0x3b261a0878a8b3b 0x34ca765c56d049d 0xa041ab4ecd84be) (w 0x3b462118b449d9f 0x13da769caa3104d 0x11d43aa4ed588ea 0x2fba753cea709ee)) (q (w 0x2fba76bc7991b5e 0x3b5c26b88931b5a 0x15843fd4ea79d4e 0x4ec4c34ed78ff2) (w 0x3b6e1dc803a9db3 0x28c43a384010ea5 0x2be42d5887a9463 0x14a41bf852b108a))) (q (q (w 0x3b2e3218eca9dbb 0x25a276fc5a910e5 0x15a42a849698c82 0x1324201883e9dc3) (w 0x12ba771c4f709f6 0x18543098443076a 0x3b9626486d2876b 0x1d82773c23104d5)) (q (w 0x1d92617c9fd185e 0x1d6a51fc9fd147e 0x3ba62288e6901b2 0x2c62775c4030e95) (w 0x2c7234b198c86 0x14bc2968e169c8f 0x178417d86149ddb 0x190c73f4eef8c86))))) (q (q (q (q (w 0x1e042658a849de3 0x3400581549de7 0x3bde2d085c09deb 0x3a7a77cc593111d) (w 0x190c16282f105ce 0x37fc72385829d3f 0xd345bc4efb8c82 0xfec6284b798c82)) (q (w 0x3bfe0eb82c29dfb 0x24e2780c0070016 0x19041c1838509c2 0x3c1632082889e07) (w 0x3c1e053844d0189 0x3c263ab84c90e95 0x3aa2785c44d0539 0x35243dd4ea98c82))) (q (q (w 0x1e5c1a088909a93 0x1e5c09d88669e1b 0x1c5c723832c9e1f 0x391c77a832c9e23) (w 0x380c74f4f138c82 0x25e438f8c889d3f 0x3c5619789788e3f 0x1e2a78bc56110c9)) (q (w 0x2c7278cc83f0286 0x17fa78dc6db12ae 0x31aa78ec5270a46 0x164c2c38c5116c2) (w 0x13245734f1f8c82 0x3c862b0861695cf 0x3c8e42780e50fe5 0x1b5a792c2fb1bfd)))) (q (q (q (w 0x31c5b84ae395c6 0x3aa411c858296e3 0x1c5c7894ea98c82 0x1c0068e6a9e27) (w 0x3c9e44c8be49cd7 0x19041a5834d1e21 0x3cae0a587e89e53 0x4d2796c56d0c2d)) (q (w 0x88c6bf4f2f8076 0x190c38b8f009aff 0x3bfe0ed8efe9e03 0x1e02074c66301d1) (w 0x87c2a641198232 0x12f2331c643044e 0x325a56ec4bf15ba 0x19042c74f318c86))) (q (q (w 0x6a40d887388b1f 0x3cd607686be9e67 0x3cb22ecc3ff0bb1 0x2c1a796c6430606) (w 0x112c0964b078b2a 0x37fc2c74f378886 0x1e6279cce470016 0xb544254bd397a6)) (q (w 0x11d45b34f3b8fde 0x1c00686e696cf 0x343604f3d8016 0x1e2a79fc00b000e) (w 0x108c2e74f418352 0x1ca44e34f4384fa 0xfec51c4f458d42 0x3d1e39986269473)))))) (q (q (q (q (q (w 0x338a7a4c27d1909 0x7dc66d4ce38c82 0x3d2e33d816e99b7 0xe342124f4d8e22) (w 0x1314263867d1586 0xe3621184bd0982 0x2c52212c1910f0d 0x97c2de459f8b3e)) (q (w 0x3d3e0c88784962b 0x37fa7a8c3511bf5 0x1ce27a9c351069e 0x1eea7aac1910336) (w 0xd145824da19b42 0x2c161a78b049eaf 0xdb2780c00d1e01 0x319439d4f59837e))) (q (q (w 0x16a44094c659eaa 0x3d6e2d486c09eab 0x391a7aecedf1081 0x37fc320858f1b76) (w 0x3d7e0c687909b77 0x552779c1911de5 0x18e20aac32912d2 0x65c3b24f61876a)) (q (w 0x6bc3ad4f63833a 0x1c3ea4f65833a 0x1d627b3c00d0016 0x1df20cbc1970322) (w 0x65e0cb875b0346 0x212a79fc87f1e7d 0x3d9a7b4c769090e 0x121c40a4f6790c6)))) (q (q (q (w 0x1d5424387369ed7 0x13dc27c8f690806 0x3dbe1748c049edb 0x1542728ce471ca1) (w 0x1d3c7354f718712 0x1d640d687389cd7 0x68c79e4e599cb2 0xd447394f739c82)) (q (w 0x1dec24388929eeb 0x3dae7b587629eef 0x3de63b48ca5150d 0x3dee3c584d71099) (w 0x13ec27b84c91b59 0x3dfe2d487b69efb 0x3df47b684c91eed 0x3e0e2cb85869f03))) (q (q (w 0x279a7c2cb1d0ef9 0x11dc3ba49e79c66 0x3e262d48f3e9f0f 0x68c3c54f8b9c92) (w 0x1e5a7c7c7691f1b 0x16a47c8c7770346 0x39040d187929f27 0x378c3134f739ee6)) (q (w 0x228a7cac85d10b6 0x1c5a542c4c9150a 0x2a1441f4f979916 0x7bc7a84a85900a) (w 0x2fe449e88a29ea3 0x3e6e50f8b5e9f33 0x22343ed88351855 0x287c6e94c2b90ca))))) (q (q (q (q (w 0x3b8a50fc1eb140a 0x3e04784886b19ea 0x3da45424ee39eda 0x52c4354a85909a) (w 0x17d46e94f09902e 0x1c7024dd383d6 0xd443494e058016 0x186c1a8859b0bce)) (q (w 0x33fe67f88088d27 0x265e4cb8de70bd1 0x20226f3c65b1e35 0x393c3c28f1b8276) (w 0x3b45444f8182d6 0x2ad4451878e9513 0x3cf63c98f3c9f3b 0x215c2e984751841))) (q (q (w 0x308644687950ea2 0x36ba500c1e91401 0x21627cfcdad09ae 0x1e327d0c77708ee) (w 0x32727d1c75908ee 0x1ea7d2ceff041a 0x2c541b54fa78206 0x2441d9803c962b)) (q (w 0x2c74434403d811e 0x205444987991f53 0x37b61308dec9f57 0xfa2603c019180d) (w 0xaac783426184c2 0x354e2f88d5287d3 0x3ba273dc5ed1cf5 0xdfc6a14ee9855a)))) (q (q (q (w 0x23f627588fc9a87 0x3d4247bc5ef11ed 0x7bc3494f0795b6 0xe0e1c18bc28d27) (w 0x38d25e1c0231b89 0x41c6ba4dc583d6 0x26be6df89ae9aeb 0x37ea5d8c37f1761)) (q (w 0x5446c74dfb83de 0x1af629286bc9b1f 0x7826bbc0051aed 0xdf467b41e18a4a) (w 0x2660c880988a4b 0x357a2d1c1f10b45 0x36fc1274cf785de 0x24162768904849f))) (q (q (w 0x2352538c1bd14e1 0x17d447a48d589d6 0x357e1bf8d8691eb 0x2ec236cc5f50db1) (w 0x36fc21b4bb1875e 0x361e0f68eca886f 0x38d627d8f9f09ed 0x160c193852d0e2d)) (q (w 0xdf469e49b5936a 0x40c07e81d89a7b 0x3d462fa8fa49d97 0x3e7e1b78bfb105d) (w 0x1ce27d2c1db0659 0x391a7d6c74b0996 0x1c5c7284faf84b6 0x3ec60a18c4c9ca3)))))))))) (q (q (q (q (q (q (w 0x112427083df0b81 0x17d45e04fb38c6e 0x1d040d687629f6b 0x39b61728e6c9f6f) (w 0x32440f582eb1afd 0x196c1894c918bee 0x3ee62d588409aff 0x2ad27ddc8ad10d5)) (q (w 0x2c4c2594fbd81a6 0x355440344b38a2e 0x3f061a38e729f7f 0x1e127e1c1430f35) (w 0x1ce27e2c80909a2 0x6346314fc78326 0x2ae655c875a9f93 0x3f2e3db818b0f2d))) (q (q (w 0x3f361a383451105 0x145a7e7c18b1569 0x62c7e34fd1954e 0x12845bb4fc79572) (w 0x3acc4174b778a26 0x145c51d8aba9fa7 0x2aee12f8ddc9477 0x2c00681d719a1)) (q (w 0x3f566ff8ddd800e 0x3f5e3ca814310c9 0x59a7dccfb910e1 0x8f41aa41678276) (w 0x7a40f581fd04ce 0x25b27ecc2eb06ce 0xa140ed4fdb83fa 0x38062fa8e009fbb)))) (q (q (q (w 0x26d630f823d1369 0x3f7e40384751015 0x225444485ab1091 0x3f8e2d488409fc3) (w 0x19145b5857f04cd 0x3f967f085f50412 0x45f54fd99fb2 0x2fae056810a8003)) (q (w 0x8243228af70635 0x3ef43cb4fe78bea 0x32ca7dec7770f6e 0xb944d78dbf0b2e) (w 0x3fa67ec8a2b06ce 0x99c136857f192d 0x3fa42fa8b310412 0x36fc7ed8df0992f))) (q (q (w 0x30e27f4cc971fb2 0x1e2c7bd8feb92ae 0x38d42d586eb100a 0x16ac4264fed9842) (w 0x3ee46108fed1fdf 0x2e2a7f6c58b1843 0x2e2e43a88931bae 0x162c5c581b91fd9)) (q (w 0x5b44cd4fed8312 0x1c6a7f8c7330cf6 0x3fce314862509ae 0xfb42d589950ee9) (w 0x1bbc7bc84fb07de 0x3fcc39987310cf6 0x6247dc899b134e 0x37043834ff58b16))))) (q (q (q (q (w 0x1eec3bd88170272 0x3fd443b885d0f36 0x26bc2c58b8b1fda 0x280c6b7832f0312) (w 0x3f6464b83651fd2 0x35ec5e180848e0f 0xd947f387069fdb 0x30845c54707992e)) (q (w 0x3f9c4d7858b065e 0x1b9c09c8e989717 0x31c07686bf0f86 0xb04116806d1786) (w 0xcbc133826d1af6 0x30ee61d803a9843 0x3a660368ff11f29 0x11d44498ff10c51))) (q (q (w 0x26ec0368e991f72 0xafc322857d04d6 0x81c61d8131018e 0xa9c5c5846b1842) (w 0x162c12f83550872 0x6fc0da8a03135e 0xd947f48fe70e0e 0x3f640c48c97065e)) (q (w 0xadc6f78324857f 0x8c4133826b040e 0x28ac1b38db11966 0xc966df81c5037a) (w 0x35ec18c8de90581 0x37c40fe89b104ce 0x7140de832506ca 0x165c6e143259b7e)))) (q (q (q (w 0x28ac6d88cb31bd6 0x9b2383cfd91b7e 0x16ac3a84b8b9fda 0x26cc0b54c2180e2) (w 0x266c7bc85ab1842 0x3a44399867b134e 0x37040388994992f 0x1eec3ab877b109a)) (q (w 0x1bd440a499590ba 0x216c3cc87790f72 0x1dec23e89948deb 0x8b437a8c9710ba) (w 0x18fc16246f58b16 0x2140048a0f0216 0x2e2c10386f504d6 0x26bc12f83550872))) (q (q (w 0xd947f38a03140a 0x7141928707065e 0x3f6415f81c3037a 0x3d7c3d742bf8312) (w 0x4d2192cc650e9a 0x3f9237ac5171b0a 0x1c1e15f836d05d6 0x26566b48a631cb9)) (q (w 0x26540f88d8106d5 0xafe15f87071717 0x1c1e42c8fbd1025 0x325e43b847510b9) (w 0x1e426c2cfcb0eed 0x13244324dc18316 0x2b4e0f58ad29bd3 0xc4a6f7c2eb0db1)))))) (q (q (q (q (w 0x3a6619d8e5d8272 0x102c6948a4914cd 0x22442d4884c94cf 0x376e2688dda9ebf) (w 0xe1a7cac2ed06d9 0xbac5004d439a86 0x17dc5af4a0183d6 0x10627e5c2bf1f7b)) (q (w 0x32442e188df11c6 0x17dc08381bd0372 0x238e7f7888c91bf 0x1a8c4be8fab1d22) (w 0x3fc44cd816d0cea 0x1b4499832f018e 0x9ac21c82e51b62 0x237c678857d1966))) (q (q (w 0x36fc50089af0b16 0xafc2fb8fd90c8a 0x2b4a2bec1891f96 0x29744ca48df85d6) (w 0x3f2c46f89af0afa 0xafe7ec82bf0bee 0xb942bec2351965 0x8241338def0db2)) (q (w 0xafe7ec8dbf057e 0xd243498fdb1369 0x36ca499c2bf140a 0x1cea4daca2b19c2) (w 0x3f1c55c877d033e 0x2ae6116831094bb 0x223c42c847510e5 0x59e0b38e1e9923)))) (q (q (w 0x1eb26f7cfdf1029 0x1e52748ce5f1c9a 0x2127d5c7b5156a 0x2341eb8419037a) (w 0x164c628858116c2 0x26c418d8d7b1786 0x26d450282eb03fa 0x36fc6d58cb3132a)) (q (w 0xafc4998fe119c2 0x365a15fc2bf1f6a 0xc6e162810b0156 0xf2499c079153d) (w 0x1e924dac26b04b2 0x1d0a5e1cf631eca 0x363c16041ad835a 0x160c28501fa))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(11,16949624567797705129479679322957824032),(13,900812294585450633),(24,6789163015433742393479),(26,8560118005452541993105),(30,50780788066544879878111366),(32,117660227911766),(42,112163810541709),(47,137454121345163),(48,137454793015500),(61,8191075032088662122631),(76,2535548817783202240660741470543901),(82,65289816507438526505361544),(116,118477903405421912725274630),(134,963870386419859607),(136,1040433780786192519),(140,1845914693635201922482741434359834),(141,58654213782778251633642296189116481565),(162,123615100291544634567647238),(170,75566091820550744108679314),(171,12483543195),(172,3383607),(179,2454396893424319368374084052369422),(203,86871619936289),(214,7084198295981418356761),(230,80273610948643),(235,91819019944070),(236,94018043199622),(237,98416089710726),(238,124804368777350),(240,33853944681719847509622818),(241,92918531571846),(242,95117554827398),(243,99515601338502),(250,23757373539),(252,963857741028966416),(253,117660630597718),(256,609135415000036175628993880199),(263,1035927981128999046),(272,109962371203209),(279,163830185680906),(295,1121531563320606904),(304,138554573168781),(315,277328793864097631546246447120),(319,11289668611578937106450),(323,102266796671155),(324,9224218816401273946282),(325,102266662445202),(327,112443752373287389384835154),(330,114859759342597481028821024),(334,14228545685),(351,136354341593271),(352,842274297670262931),(359,123617129618052973334986786),(363,1126002723126616203),(365,11806208973589042167833),(397,340323245022710026786766466266583658594438),(399,138001394393254),(401,9076797986197854183566),(402,123155906691105),(443,1103507267192979656),(444,14794739153262386675778),(449,1085495068646342861),(454,31608786474922676831704908449012271186048832323590),(457,1751943141101494282),(458,1040453574210543817),(469,74357535124988017478656210),(474,616568497505045712391198146712),(480,1486230763086635018),(488,1013416031648391321),(493,137454121754794),(497,6346400617020588638344),(500,16442941589),(514,1008885488952279121),(515,64684283546847403920375894),(519,1085492869623087313),(521,132506654941329),(530,864744459064320031),(532,139104395665577),(539,132505983983824),(540,12953493683),(567,122408203798455938494070850),(572,11585118278274758623261),(581,2434136767347830231678982132613144),(583,1121521666105204940),(589,1026940026482163865),(593,1121521666105114777),(597,136902150979737),(600,1117015867454570648),(601,614086269754220192650973413528),(602,819754099772031030),(603,1139541011880018064),(617,14362222678),(620,2028478672963555933725056765018140),(625,16913268957),(626,12987016787981636993041),(638,117570471175457090184601610),(654,136355079839911),(655,16577749207),(658,1121528813669064905),(669,14564114486),(671,29319845736440270149992480),(672,1126028015451226282),(676,6899902026121131114550),(683,2454431560583041301546289728946210),(684,27808651527870649867649038),(685,2535600816102142132265419658395682),(686,1126002723126460555),(687,13282160193960348811304),(689,1085494518957400233),(695,8892380107599735521449),(696,1117024664621465800),(697,5111783788617578445619955035177160),(698,1117020816129196200),(699,1117024664621220008),(702,125356406562984),(710,819708464737247286),(711,124259780608138),(712,1639371844329504812),(718,1126012620341878954),(719,9335174030110903369933),(721,1121528812595183789),(722,1135039063399170220),(733,135804854026378),(746,1693419986251063352),(748,12987052816778924777545),(749,224853081022474),(750,123324084749819052225364018),(755,9224489064268377325748),(756,136355885252788),(757,138554908508340),(771,16107618358),(772,9335174030106943537182),(773,1085492868750647441),(775,131957033476281),(780,3121495),(803,14351864145614343323654),(804,1666400589724663858),(805,14499438098204019736582),(806,14315123789751604543522),(807,14942159955973048975366),(808,15089733908562725388294),(809,15089887040847405711394),(810,37783396411922746716946464),(811,3449143),(812,3514655),(813,3547451),(814,227064385798226),(816,29319845736440270485192730),(817,1040455773703315625),(819,3514649),(820,3547417),(822,3416349),(823,3514653),(824,3547421),(825,309517654212945806846964482062),(828,9187586568370538348697),(829,3547423),(830,30226244894692669982834698),(831,14499591248083033849922),(832,3187043),(833,75264524628598619127906464),(834,75564800543960885636735110),(835,10884029392041627942946),(836,75264709082506013191692441),(838,9261387045016817623193),(840,3350827),(841,139104865493165),(843,2892087),(845,1292586425543950368),(847,3547447),(848,3383611),(849,3416379),(852,135797739798606),(853,80273610948675),(858,3547457),(859,14647165200672710262850),(860,139104396042409),(861,3285347),(862,33853944717761840547381292),(863,711649014735487006),(864,1080944184179867760),(865,15052993570294320398402),(866,16174940333),(867,12618009843415447429145),(868,2711851),(869,3383631),(870,16107880534),(871,3383639),(873,29319845736440270485192726),(874,3514711),(876,15503655095),(877,3383643),(878,2842911),(880,3514715),(883,80273610948636),(887,3514721),(888,1116972981198831736),(890,37389040611228483354066910387989774470),(891,29319808829436374502596625),(894,963817603619627025),(896,132506722246801),(897,1819515829424324652),(899,708174245916458614942780489760),(900,4990037330259762480084607338872967),(901,3416435),(902,3449203),(906,139104395993233),(907,1026919683100868776),(909,138546586230812),(910,1108018014384160939),(911,35062206468091818094813210),(914,11806208973589243494429),(915,132505983910093),(917,37783396389389903294038048),(918,14020088509750865256508),(922,3383667),(926,4464634531228745654297),(943,684627416971264024),(960,86441553801710807428620317),(975,4612172457219889520669),(991,4503145590547870250863577975439414),(993,837749804301860922),(995,864771402066083904),(996,16617114724944771795730637837180223498),(998,80273610948686),(1000,963869287847886934),(1002,80273610948698),(1004,67706967152371988312326240),(1007,1022417731398590602),(1009,30831261152755906758393862),(1011,1135006073687965820),(1016,75264044999740253590356128),(1089,1116991675178483832),(1091,76471679376105446244032636),(1098,1884273),(1099,125359158403281),(1100,3383583),(1101,2629919),(1102,1445673074652561430),(1103,9150621011629736509529),(1104,9150666047626010296409),(1105,10551947470165694996502),(1106,1292568830941724704),(1107,3449209),(1108,36573843362462369216593952),(1109,106114214781081),(1110,27506309415020548453507086),(1111,36574286124865180886564896),(1112,7896026205551489368087),(1113,29319845686869884500393998),(1114,309517654397557380915957006361),(1115,2892091),(1116,1589803657770385434),(1117,1107986125593845910),(1118,1107986123713880115),(1119,12550717582),(1120,1004403884255551623),(1121,131948912320605),(1122,86441553801713007995387935),(1123,1080925487582650427),(1124,11806321566878664163360),(1125,94018847850526),(1126,40877493286866794838342464823359701023),(1127,10551947470165694996494),(1128,86441775180659589822799886),(1129,12987471686730588627024),(1130,123705729663121),(1131,968374535870169230),(1132,11437526296992653131814),(1133,12483518599),(1134,11806461178467179749408),(1135,1107991623688970409),(1136,127558852591799),(1137,16913318012),(1138,126457864577158),(1139,16779149451),(1140,1013431976714698841),(1141,1139548161054187691),(1142,2629947),(1143,309514328670813196232205615135),(1144,1013416029701980302),(1145,139104396050640),(1146,127558852821175),(1147,1121523864993988761),(1148,1139548160853295306),(1149,16107421726),(1150,1013424278857834649),(1151,2028448957264014187371642338213922),(1152,1108013067185963177),(1153,137454457438423),(1154,968361891486441614),(1155,963850593868234838),(1156,8302003194510626160776),(1157,7969714099905478328377),(1158,6715330995444975190070),(1159,1670904189352116284),(1160,2892097),(1161,1445708812874547232),(1162,1031448022679232632),(1163,8892344075504450085024),(1164,3121473),(1165,2892123),(1166,2842939),(1167,2580767),(1168,37783211917454912755327005),(1169,29319845686888028321480733),(1170,1134987379708313724),(1171,1008886590141939808),(1172,1139536065151606984),(1173,139101174341792),(1174,15503646890),(1175,36574286084320138514333728),(1176,1445686270402904086),(1177,1187979),(1178,2810167),(1179,1292563883072208918),(1180,139105000005852),(1181,3449175),(1182,2810143),(1183,26599578080260235488083990),(1184,3088727),(1185,2547999),(1186,1292565532339650582),(1187,7896026205551691227270),(1188,819735405792378934),(1189,8301904128513366237320),(1190,9150548936445525671993),(1191,1108012514208530582),(1192,1418650926796947470),(1193,9150593984536427307062),(1194,29319845736440270485602383),(1195,3416445),(1196,9150593972441799458873),(1197,76472970819354883301900448),(1198,14315123807345938333762),(1199,16107700288),(1200,139105000005820),(1201,999887088878043275),(1202,8191196629828960985235),(1203,106115422945453),(1204,1004406083547447435),(1205,6752183951195412414550),(1206,1532070),(1207,999886538786652299),(1208,15839346875),(1209,1418664672638681126),(1210,50478224155869445255217178),(1211,963839045975851037),(1212,1414163272303042586),(1213,68010231755555856700014646),(1214,3416411),(1215,2842967),(1216,3394610785512998879258),(1217,68010231755542662560481310),(1218,9298280537558256320614),(1219,1558296054712688666),(1220,9187586568371209511065),(1221,15503450247),(1222,123708011643033),(1223,123708011634841),(1224,121508115685522),(1225,66801121396443998319747208),(1226,1085473625350701216),(1227,74962477717695242857513110),(1228,127005875323022),(1229,15436333086),(1230,12618608822715979259926),(1231,138542827675707),(1232,136904835317790),(1233,121508115734677),(1234,15436611648),(1235,15436791894),(1236,12550545547),(1237,74357129233564152592777363),(1238,9076798001594171072659),(1239,1117025214578606248),(1240,12282306702),(1241,1035930179480633371),(1242,52292240525000991210324102),(1243,136905708314808),(1244,16175014089),(1245,16913268829),(1246,137452511010989),(1247,1135039063399211180),(1248,37783396384898949862441016),(1249,1116994424628682904),(1250,1116998273120780461),(1251,1711436585998450748),(1252,1715907196183052320),(1253,37783211921949166198521888),(1254,227808473500905415388657041430),(1255,3039543),(1256,4612208486567201177650),(1257,1135011022429954220),(1258,3121529),(1259,37783396497499936804012088),(1260,963823652343128097),(1261,19647258443769736931311642),(1262,15503646862),(1263,8154415755863763951803),(1264,2028404384168011861222355525255174),(1265,13872496542762679066649),(1266,1135043456143368222),(1267,2810232857130940983791331501582975577498116246),(1268,227056936566834),(1269,1670865701679972374),(1270,869297544769216672),(1271,977373487780929670),(1272,135797739929686),(1273,828762947891413043),(1274,68917073752784911016919185),(1275,1396148323836420118),(1276,1445687919737495574),(1277,37781330205429911982964758),(1278,1116976274834137143),(1279,19647258443765338347929626),(1280,1135013221453193385),(1281,1135013221453201577),(1282,1884387),(1283,3121467),(1284,135804853903499),(1285,1359887),(1286,1085497267602423952),(1287,137454121246859),(1288,139104396001450),(1289,106114214789273),(1290,1532046),(1291,1139548159443116093),(1292,139104395952309),(1293,7084261359569871495198),(1294,1666385743700254775),(1295,1022419382344016041),(1296,1121530463808970968),(1297,564567761230167837053526679699),(1298,1139548160517701813),(1299,12684992654),(1300,1121523315976634537),(1301,106115490046121),(1302,1085497268072218825),(1303,14057504466034205032536),(1304,131951059804241),(1305,1693488158186602552),(1306,1013416029702013078),(1307,138546586230862),(1308,13873036977466138828856),(1309,557140120736011962995505766540),(1310,9335178535359059861691),(1311,1116998270905163831),(1312,74357424408490929508499599),(1313,74357424408490929508499590),(1314,864759852227338299),(1315,1026942225639637192),(1316,1026944424662982860),(1317,609133602681357523196960751754),(1318,1121521666642092236),(1319,1116998273120706712),(1320,5050929127934261315144297748938774),(1321,13872496542762007986201),(1322,13872514559909296537625),(1323,13872784778088243978265),(1324,616568497505117774933978185928),(1325,11141374091),(1326,86871620321313),(1327,9298240007366338158752),(1328,9298240001318688735419),(1329,12953493664),(1330,1855551773201891388),(1331,4990037331166493733776825523552401),(1332,9298280544712330510548),(1333,8191075032088930558091),(1334,1013431976446238880),(1335,74961702850856956909060248),(1336,1013416029701955726),(1337,100060793102387),(1338,1013431976714641568),(1339,1139543212178481356),(1340,1040455771153162409),(1341,119311374540934),(1342,1013412731167121555),(1343,1121531563521802409),(1344,9076798001593970139286),(1345,560806112327559904653583697038207839625245),(1346,5111781294600365354621768573378582),(1347,10551929440923711389721),(1348,9076626847213997465747),(1349,27808651491856696322809878),(1350,309504657042854804172140847118),(1351,8302034753246612430993),(1352,16617195862012337906097615151594356742),(1353,1108012515953549478),(1354,1292566082363932698),(1355,10551947485558790660121),(1356,75264709082526907604025494),(1357,16926990841650492131713038),(1358,11806479192865420607517),(1359,1163403),(1360,1004402783132737590),(1361,136905372786896),(1362,1121530463204991160),(1363,1026944424662892697),(1364,11141259399),(1365,86749319824808420141703193),(1366,8523422681736376803474),(1367,1126034609567867050),(1368,29319698112917294823981070),(1369,10588976081698453446681),(1370,10551803340134145040406),(1371,12952510521),(1372,1414224295265525810),(1373,76171551088752710647259306),(1374,12765709902292852490266),(1375,29319845736440270149648410),(1376,900821639964467334),(1377,23576857725373137717116934),(1378,8191070525190499868814),(1379,5866758253904959512718),(1380,26296202859679909463449626),(1381,16926990841650492131721238),(1382,26599578080272879938953242),(1383,12282085511),(1384,12987052816778052313120),(1385,1107987775264055465),(1386,75264709168105747360973009),(1387,137451571470490),(1388,4564091870883315234612690820382854),(1389,139104932995265),(1390,7017961338679986557122570189225990),(1391,62871669666249897151676554),(1392,1013416031648415897),(1393,1544764912113598486),(1394,74357424408491479600349384),(1395,12987485177736650776608),(1396,1121520017039089872),(1397,10551929453568162258970),(1398,9187514500331140169928),(1399,4612208486017445355549),(1400,9076748444953826705555),(1401,137454121467979),(1402,36573400654127492019470361),(1403,1107989424464371878),(1404,9076843046387410714824),(1405,1013428677173059743),(1406,1080992019110232231),(1407,1711502556964552764),(1408,12765561280205473407007),(1409,137455665471710),(1410,1139516820744831129),(1411,16174915729),(1412,609136020754362200886196461768),(1413,11437373169657520209951),(1414,1697892797673570336),(1415,137454793015371),(1416,1292583676697788442),(1417,1013431976244936864),(1418,1085495066498539680),(1419,10551893412126692425745),(1420,1004403884255756423),(1421,1121530462130938039),(1422,114860719424487787185266717),(1423,12617998490),(1424,17833722122367609568706582),(1425,9298285045013020385482),(1426,9224218816399394660499),(1427,11409776786),(1428,36573216146123571549315086),(1429,229255959822418),(1430,1139548160853295308),(1431,12617969311018800898073),(1432,137454457438391),(1433,2271889873848535090615370251567138),(1434,1013428124329910414),(1435,32946106614362808659296262),(1436,139104932839607),(1437,106115422855328),(1438,75264709154589450182508744),(1439,9076798002144061079635),(1440,16175136941),(1441,940909694565930950099722534969),(1442,12765709898993713274909),(1443,76473782525637020488368316),(1444,9335178537559157080276),(1445,3039579),(1446,16174940365),(1447,128108608643214),(1448,12986944727638820380743),(1449,137455464013983),(1450,4612122917624928198735),(1451,9076770979996205572249),(1452,9335178537559157080281),(1453,11806353092076122865689),(1454,9076798002144061587654),(1455,16510599355),(1456,16175169737),(1457,1715924790516842528),(1458,37783211944482009621430304),(1459,299610809352780439751368310816),(1460,1589820702147141702),(1461,74962477695182193261084838),(1462,103916064104594),(1463,9224214310052061986962),(1464,45640528773177699329105946),(1465,1117015867454570701),(1466,74357129089431368774181011),(1467,72846193360510996045889689),(1468,1139533313822007450),(1469,8892357587952868188320),(1470,1108007568553943241),(1471,8892371100401353261257),(1472,203426094538802),(1473,139104395854025),(1474,5050916748228279694518374927663136),(1475,30225064149931420949954570),(1476,136902151209143),(1477,1117025211692540064),(1478,37782916796576829731733536),(1479,9076635854412245549202),(1480,74357461139831894129655943),(1481,1126002723394896011),(1482,1585386372356243488),(1483,5821668117791996939387748397580320),(1484,9335137994166656295133),(1485,9076843046387410739414),(1486,76171514222283412347789528),(1487,76171514199764864455123160),(1488,9298280544712934490313),(1489,14020088512499308568635),(1490,139102986518701),(1491,9187586561773535764633),(1492,11806479192865622130720),(1493,11806479192865622065184),(1494,139102986395821),(1495,1139547609687875765),(1496,1135044011805515977),(1497,37783396371375504717447200),(1498,9187482970185811812533),(1499,138554908508349),(1500,139104932913374),(1501,1121523315305275561),(1502,139104932995241),(1503,9335137996365880893652),(1504,16980558046),(1505,864778000075071521),(1506,1860037229746470986),(1507,16175169617),(1508,5050916748228279694518374927654944),(1509,9335178535360200933549),(1510,86441553675610017862246425),(1511,9187586568370605449369),(1512,963853886832238615),(1513,1116992767508553756),(1514,9335169519364047798472),(1515,139104597450972),(1516,931027628072796158036596424736),(1517,111833571243067840584908898),(1518,37782510941183411804045382),(1519,36574286124867380446691360),(1520,123160135041225),(1521,11437508292489815449622),(1522,10551929453568162258958),(1523,1085481872359006368),(1524,132506990731433),(1525,7896012694752607789190),(1526,9187586568371612352713),(1527,12987052816778589241376),(1528,14564352146),(1529,3039575),(1530,9335178537559492624589),(1531,1121523315305160857),(1532,1540281106246066198),(1533,1540281106246066246),(1534,37783396371375504784556064),(1535,8191178615430451511443),(1536,27808651550416138681237526),(1537,1562782060006162458),(1538,9335174032858675609781),(1539,114910240563337),(1540,5132068675008224475499102383931601),(1541,76473745596118427655340192),(1542,1139548161054572749),(1543,188574029594706),(1544,72846340947973834312122568),(1545,227808473500905415388657041433),(1546,9187586561773535764649),(1547,626473226929692370600772370637),(1548,623997044508896167758241661088),(1549,138554908549300),(1550,76171514222283411609288884),(1551,137455665397943),(1552,1035907084434268175),(1553,8191178615430451503246),(1554,12765561280206010277917),(1555,1121523865061097655),(1556,74357129233564151586283658),(1557,623991296798032188311658414112),(1558,12214738998),(1559,1116992773347090489),(1560,74960116147105199498666038),(1561,137451504287898),(1562,94018647244934),(1563,309514329630138468605683433504),(1564,14020088505352482938909),(1565,1085459878837821574),(1566,1116992771535577142),(1567,4464548965583463874585),(1568,1126002723327918234),(1569,15436529718),(1570,9335178535359059763379),(1571,1666400589724794962),(1572,8302034746647998890038),(1573,1112516116586635318),(1574,29319808829438021958082586),(1575,1049465169229701254),(1576,16980517072),(1577,106115221414033),(1578,9187564043776204480729),(1579,136905372786893),(1580,15503540393),(1581,12953550881),(1582,1126003273486385299),(1583,1589820702147141654),(1584,869296444452053046),(1585,10551947455322220896270),(1586,86871083065377),(1587,1666395640378646583),(1588,9335178533706638016542),(1589,1008921229120831632),(1590,1135012671898673324),(1591,1130521717258764434),(1592,67707778714526292569571424),(1593,98416425255046),(1594,16577749159),(1595,127005942538390),(1596,80273879416966),(1597,968361341193633882),(1598,1396148323836420134),(1599,684600475714592801),(1600,9298028310144694452384),(1601,11806208973588706598929),(1602,18136064262251954405949466),(1603,968376734960574611),(1604,13651113082135461191735),(1605,135255299653752),(1606,129757808771242),(1607,29922832695026112912244742),(1608,9150666047630171045977),(1609,1445686270402904102),(1610,16443482301),(1611,9298167937122211668057),(1612,824246153117778006),(1613,963870386017198219),(1614,9076626847212990881930),(1615,9187586566722344992934),(1616,9076649366861603332262),(1617,12617969311018801094687),(1618,102265185222683),(1619,12987070831177165439005),(1620,1126032413161791658),(1621,837768498281513018),(1622,999887088878010503),(1623,999887088878035079),(1624,9799024774),(1625,125356406571176),(1626,194071587733554),(1627,36573585126074031523758106),(1628,9224218816400468467851),(1629,137451571470506),(1630,137451571470509),(1631,810742502202261534),(1632,139104865444013),(1633,9335178537559156818100),(1634,864790096045736000),(1635,864778549428609088),(1636,99516473819279),(1637,4612231004015582208029),(1638,95118897176722),(1639,12986944727638216015889),(1640,9076838540038198575238),(1641,1112514464568393866),(1642,4612208486017780899869),(1643,1126002723596443818),(1644,12416532649),(1645,1108012517093335079),(1646,76473782304935348033396906),(1647,74357129084918423297974419),(1648,1139547061341700269),(1649,1139534965505482925),(1650,16980394157),(1651,1126002722790916238),(1652,16912228445),(1653,8264857502583775559738),(1654,1013397337601654926),(1655,1292583676697829402),(1656,136355616964781),(1657,609136020754357695083384553606),(1658,1116976276981891161),(1659,76171514222283409998667956),(1660,134704335896755),(1661,9076631350813624942742),(1662,9076635854411171774599),(1663,123157785321530),(1664,16980517096),(1665,1049465169229701263),(1666,13872514559909967618073),(1667,87420973473808),(1668,2535600817008393658009086796701713),(1669,7932924197847889428614),(1670,118209782366343),(1671,15168135306),(1672,37782510941183411468107802),(1673,74357129229024814341152903),(1674,1134986279055695888),(1675,9298172445126060310688),(1676,5030592243528309458705257524805780),(1677,8228117154419027820704),(1678,8412584596256037740714),(1679,1108012517295931606),(1680,135255434240214),(1681,16913244361),(1682,12550873257),(1683,136902151053472),(1684,1026944424327389329),(1685,130307766091985),(1686,1237127),(1687,1139548160517415093),(1688,132506990354601),(1689,136905372827879),(1690,137455128559789),(1691,13691871375),(1692,75264709168105197135134887),(1693,8412728729588269785233),(1694,123159598211216),(1695,12987016787981905813536),(1696,1139547607875936425),(1697,8892371100401353261260),(1698,1139547610761617589),(1699,128108608643242),(1700,1134993974026280990),(1701,136905372598441),(1702,1121523865061089449),(1703,1139548161054744764),(1704,225324734408382979768907464733),(1705,1121502422369714342),(1706,9150422813659485626426),(1707,9150404799260976144438),(1708,12765561280206345822237),(1709,122607896027302),(1710,1117024664621293736),(1711,8892344075503443116185),(1712,1008923974476701785),(1713,1117015863091470423),(1714,716156463526002742),(1715,5829855740962542395422),(1716,106115154387104),(1717,131955691233424),(1718,1558295504688332826),(1719,1117015867252736089),(1720,963853889651286094),(1721,9076901567341157327014),(1722,7932924208293585436702),(1723,621511189427015803494387097747),(1724,139101174431917),(1725,1360011),(1726,16443400338),(1727,1950091627960090650),(1728,9150670553427144532141),(1729,752188558744346758),(1730,1080950782188978209),(1731,1121528813333184681),(1732,3615971714397513334806),(1733,15637749902),(1734,10551785325185745502233),(1736,12550660235),(1737,74357498204473872100819033),(1738,9187586560124805365912),(1740,68917073752784360993030304),(1741,1417358),(1742,626473226449982433696905855148),(1743,106114214731921),(1744,1135030262003892257),(1745,37783211921949165929889821),(1746,29319808829440772549115933),(1747,128106460790951),(1748,13651153631025050607666),(1749,139101174423733),(1750,1134986279256858705),(1751,79171347423260),(1752,106115490046133),(1753,8412584595706013384872),(1754,75264635309063060177035447),(1755,609135414889351201539526746259),(1756,14027415690),(1757,1004401684494221450),(1758,2048229),(1759,1974501),(1760,1008859095303970841),(1761,9150670557827808288935),(1762,1135044010798751913),(1763,864744459064320025),(1764,10403070091),(1765,87971601760395),(1766,1562817798295224380),(1767,76471679385112646035685406),(1768,8191178615430451511449),(1769,1040433780853498025),(1770,9076626847212521013386),(1771,1135043453593067613),(1772,9187586561771723751605),(1773,14020088512499241410589),(1774,609136323207223068872374845608),(1775,68915413320611902811881606),(1776,12618581870388051640342),(1777,1135024761962668118),(1778,1540283),(1779,130881606417896453616132125),(1780,1035896640617848925),(1781,1417382),(1782,15905955978),(1783,9150593984536695742522),(1784,1026926830597660840),(1785,968375087236792473),(1786,132506722263211),(1787,9335169523759611076788),(1788,1666395640378908759),(1789,9335178537559492362413),(1790,37783396384898396348194841),(1791,124806650757288),(1792,9150666051479267631272),(1793,8412557571359201657000),(1794,1026919682631073959),(1795,8412526040113757872262),(1796,138554908500148),(1797,1135039055613829232),(1798,136347831435357),(1799,12617982822367774367769),(1800,9150548930945954291766),(1801,12987016787981905428497),(1802,12953518113),(1803,1139544861982556347),(1804,129757540212906),(1805,609135416291474911569611686038),(1806,1126002723126591549),(1807,12618117932005862875158),(1808,9224218816401475289258),(1809,1107986675684991111),(1810,1121531561172869304),(1811,75263934283211826116313222),(1812,1288112508703596570),(1813,7932924197298468274200),(1814,968375087236792467),(1815,1040454121818611890),(1816,127005942538418),(1817,69823878640316744065187990),(1818,12987642814168969183264),(1819,15503679657),(1820,123708011520153),(1821,9076838540038198714502),(1822,1121521114201645228),(1823,10201473048),(1824,810742502202212376),(1825,1004403333560213654),(1826,1126003273486409875),(1827,1026919682631098536),(1828,98967590600782),(1829,9076635854963142344851),(1830,3959676955),(1831,1288061931168718862),(1832,76472970675220451356410024),(1833,91269264130182),(1834,1008905284121591904),(1835,3039519),(1836,83572548182049),(1837,626472924587557009099029487832),(1838,11584825526706189361181),(1839,86867525984283),(1840,1359915),(1841,352295),(1842,837719562362544155),(1843,7896044219949998620695),(1844,963870386016215063),(1845,810742502202146832),(1846,1139516820879220896),(1847,11437373169657520111647),(1848,10551803352778528759833),(1849,106115489849489),(1850,1116958684795772945),(1851,11585897383967863488556),(1852,968367938397724810),(1853,1121523315305357481),(1854,10588994098295986184221),(1855,136905708314840),(1856,9224218816401475297450),(1857,1121498023584800846),(1858,1666395639909113906),(1859,11409809553),(1860,27808651491857247890653210),(1861,1116958680366063631),(1862,122607896027271),(1863,1013416029702013070),(1864,10603683867),(1865,123315045737123898500644930),(1866,1013424276105830489),(1867,1324114368224616471),(1868,11585118260681968443421),(1869,999887088878043281),(1870,16779067531),(1871,564568062428483457798947152022),(1872,1670868451063119914),(1873,1121530463808970936),(1874,9187586568371209437337),(1875,106394770402072395923513376),(1876,1017936123883004058),(1877,1445673074652561422),(1878,12765583798204147130397),(1879,1135011022429954190),(1880,19647258443769187041280026),(1881,188022327369750),(1882,12986944727088527679520),(1883,11806208971938969419793),(1884,94912114091322507130232882),(1885,1445688469694644279),(1886,2398346977999235506208),(1887,864795044787683499),(1888,1950091627960131610),(1889,1589803657770491930),(1890,11806208971389213605905),(1891,819702963017842711),(1892,68724711759933),(1893,824252750724522122),(1894,1121528813870096557),(1895,76169411036729088666919084),(1896,12765709898994048819229),(1897,9187518994583374397504),(1898,12987052816778924843040),(1899,9187527987483609186358),(1900,12765561280206345592861),(1901,1049431081818857606),(1902,16510656726),(1903,131956428505167),(1904,9187586561222571794598),(1905,106394770402076797124223008),(1906,37782510941183411803652118),(1907,12550774926),(1908,711652309847171095),(1909,648571678695759951),(1910,139103590383803),(1911,9335174020214291865753),(1912,136904567415000),(1913,29319808829440772280672285),(1914,8412526040113757798555),(1915,139104395853997),(1916,1139547061072363632),(1917,8707890146113576337576),(1918,16980516945),(1919,9076626847211648532614),(1920,68916999794653686249390248),(1921,139103590678751),(1922,8228094636420958159018),(1923,1139548160853024941),(1924,1135009369000501275),(1925,16443138197),(1926,1135039055009423421),(1927,131948911779867),(1928,75566276283484032883556506),(1929,68916999808162835327156382),(1930,1414234190803034138),(1931,1121528814003601498),(1932,5234974747),(1933,837701418608730139),(1934,206716307021912),(1935,9335137991967498387600),(1936,9187586566722344911032),(1937,963870381855465495),(1938,9187500967539139477657),(1939,15237402448290388369422),(1940,76472970810329540158881946),(1941,6863008500583537827867),(1942,9187564038827596390553),(1943,4381495706021261492624337325392006),(1944,8523413698179507732623),(1945,79171347292193),(1946,55314186107630342338822174),(1947,8154420235271450837128),(1948,1026943322667974824),(1949,1116992768381034553),(1950,98967590600732),(1951,1080962878159519856),(1952,53331548971041),(1953,13651032017342168522807),(1954,1418702610219368508),(1955,1945623766286172220),(1956,2213875032013177929754),(1957,1950075682826665998),(1958,1670852505929695246),(1959,837722860897443871),(1960,8523224525001234464906),(1961,1139535513248047272),(1962,131953878229050),(1963,869297544567718041),(1964,106115221364881),(1965,1080944184179867727),(1966,16107962464),(1967,16913399932),(1968,42041906585667374903234593635350020248),(1969,864774697848676383),(1971,98967590600794),(1972,1116976276981882958),(1973,9150422813660022513722),(1974,106394622395774242019573792),(1975,9335174032858675601589),(1976,1108013067185471559),(1977,6641602578040524382241),(1978,1139516820207952017),(1979,9298275989428407902297),(1980,708157923351705319768492081183),(1981,138544975421518),(1982,106394769933672195751084064),(1983,131951999180830),(1984,1288131750157082638),(1985,1126032411551178922),(1986,940939013525552590103253573662),(1987,8486186877131357364311),(1988,1080962878159519823),(1989,131953476337832),(1990,53331548708889),(1991,83569393909793),(1992,1080947480969617441),(1993,1080947479962837025),(1994,106115154313369),(1995,74355727118865170120900728),(1996,27506309415035391927640086),(1997,124809469452471),(1998,1288061931168718870),(1999,1540348726412509251),(2000,8855401009271242760281),(2001,963853889651286044),(2002,75564763573894499638788230),(2003,8191178615430451437703),(2004,940939013525957914071663075357),(2005,86446682316344712562475030),(2006,79171347521552),(2007,1067478468093370536),(2008,29319808829438023770046493),(2009,76473782548159417678536892),(2010,139103724880055),(2011,6862873421734660751393),(2012,15436873824),(2013,623959259747258499788303441934),(2014,122060220620983),(2015,9150548933144977547322),(2016,869297544030838929),(2017,1134975281925677083),(2018,102262970753082),(2020,10551947454772330766350),(2022,9150454359204419666040),(2023,10551803339584254976022),(2024,68917073752780512433537177),(2025,188030850195478),(2026,74357461329000122922926248),(2027,126450682781723),(2030,842273747645841542),(2031,8265105217604838694970),(2032,1966310),(2033,15033311328),(2037,15385147566806989758493),(2041,114857250585419402334445628)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457753,get4 s2457753 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457753 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x331e66381b11a0d 0x612683c1af0ebd 0x331e0c480f3198e 0x25aa6c7c1b312c9) (w 0x1fc562496b81f6 0x13245b1872c958b 0xb2405a8b8e96c7 0x3d9626586d29b2f)) (q (w 0x1e927e3c07f0395 0x3ec2034425884a 0x3cd60798f34880f 0x29ac0d6c1ad0ec9) (w 0x6027e5c1891ba2 0x1afe3af86bf1e6a 0x1e1c07981a30ec9 0x3cd602b8189030a))) (q (q (w 0x11d40fd85f708c5 0x101c3af4fd988d6 0x3cc3ac44078156 0x12f4219867c9fb7) (w 0x25ac3af4433897e 0x8f4142832c92d7 0x1ad44538bd89fcb 0x22a25ecc6f30dda)) (q (w 0x2f6427d85b50b62 0x79c08a830a8b63 0x17dc4b58eff03c6 0x6743be48a988a2) (w 0x1ea2212c4250352 0x1ed24b5c81b033a 0x1afa5ecc825033a 0x27bc09546bf835e)))) (q (q (q (w 0x331c68349ef825e 0x20446b4cc78f8e 0x5440a986f09a0f 0xcac6548ece9fcf) (w 0x187c1208a11065a 0x9aa654ca05057e 0x32a47f04ecf941e 0x3fa62d5883e9953)) (q (w 0x1e41354fed90ca 0x3fc6211853e9fdf 0x187c7f2823d1f49 0x33cc5214ca99952) (w 0x3ade1708eb699e7 0x20143e5814b0719 0x1bdc3a8438d8b56 0x38c1c688111856))) (q (q (w 0x2fe4063896f1336 0x1b3c36d88a71e3a 0x11d47be86e90dda 0x5b21c6c03f03f6) (w 0x1bcc542867b1842 0x3da2542cf7d1336 0x2a1444fc89f0b56 0x341c67980c701f6)) (q (w 0x28447f7838d0bee 0x13c415f8a05047e 0xe360048ca91fc2 0x174c542c33716c5) (w 0x2492683c88d1857 0x3df63e387c31856 0x229c5fd85350bfd 0x13dc37486ed0d9e))))) (q (q (q (q (w 0x204440b85d30992 0x2a1440d453588ea 0x2a162d5884d146e 0xafc0fd853508ea) (w 0x341c4124fa59952 0x7ec29a84751f4a 0xf12683cca9057e 0x186c2c9858117ea)) (q (w 0x3e942618ff09f4b 0x186c2c985810776 0xafc0fd84751a0e 0x28147f0838d1952) (w 0x14cc1658bda9a0f 0x1cd445385ff0c06 0x174c27b86e90dda 0x14ce40888170992))) (q (q (w 0x2a144128ba31119 0x14cc27b86eb12ae 0x2a144464ba38202 0x14cc5d184c9150b) (w 0x32a45e08101057e 0xafc1c688a90bee 0x165c2df45339a0e 0x3dac47282e71956)) (q (w 0x174c19b89ca8b7f 0x206c42688e58992 0x23944464ba38596 0xafc5d185ab104a) (w 0x14742df8bc10596 0x2d46cb8e2d03fa 0x14cc2358fd908ce 0x341c2fb88a90202)))) (q (q (q (w 0x3f841c68ca9057e 0x14760fe8266871b 0x27421c6c38d1fd9 0x16ac40d45338ba6) (w 0x20442d588048b7f 0x274605a8af091cb 0x4c2578c29f1889 0x37221d4c3a9075a)) (q (w 0x2f6e1c68ba38012 0x1f52622c05d04d5 0x135c3c34ca99efa 0x108c6884d079056) (w 0x1f5449289071a23 0x12fc7f9886a9efb 0x31741dd858b065e 0x255c11e85890b06))) (q (q (w 0x13dc37486eb0db6 0x17c09b8f7d19d2 0x318a7beca050c3e 0x8f4135889900da) (w 0x1e340a887ab1506 0x20743e7882f10a6 0x11d4241884f120e 0xafc7de8f7d192e)) (q (w 0x281430f805f09e2 0x11d432a484f871a 0x3446688882a9507 0x14d46888c2b1509) (w 0x213c7f681fb026e 0x290a29ac38d057e 0x2cc05585350bee 0xafc4278bdb1952)))))) (q (q (q (q (q (w 0x2cc4544535871a 0x121c0fd84071fb2 0xafc5ed853508ea 0x1952203c84f071a) (w 0x16ac3c545358676 0xf64030484f8f2a 0x164c02f85811f4a 0x101c502838d0c36)) (q (w 0x28646ce438d9fc2 0x6c40d78736880f 0x3f2c0798a6b1153 0x6744d24a6b8312) (w 0x1afc3e34a859336 0x5945ff818114d6 0x6bc7ed46bf8312 0x15c79a81850352))) (q (q (w 0x16fc5ec4a6b8312 0x16fe15f838d0d7e 0x1afc2df819d1335 0x1d0a2dfc2bf071a) (w 0x1afe7998787034e 0x331c055818500fe 0x16fc542818914d6 0x222a1c6c38d057e)) (q (w 0xc4a2dfc84b0b56 0x1acc353835f117a 0x8c0108b8e917b 0x2a160ca876894d7) (w 0xc2a5edc0051a25 0x76c77f82c901e6 0xc2e0f381e303ae 0x1ea43c58e991009)))) (q (q (q (w 0x328665083669857 0x1892654ca791ba5 0xb2c4fb49c99392 0x34462f98bc0998f) (w 0x1cda458cee91161 0x41403d4d13834a 0x367607a8ac480f7 0x1ce26e9c47d0ed1)) (q (w 0x1d62774c1a10356 0xd043954d139a26 0x3cd60db85128e57 0x15842f183050c2d) (w 0x144a7beca211452 0x54c3604fa5837a 0x43c4784fbd82a2 0x270c4e9410f94e2))) (q (q (w 0xe1a478c36d06d6 0x283c0c149c390fe 0x4cc15180c49f97 0x3ba46894fdb825a) (w 0x1d8c0d087849a27 0x28fe51f87ea9dd3 0x30a27e1cfc310d5 0x63c39c4c299b4e)) (q (w 0x52c25e4da78332 0x3fce45186dd1fe3 0x1e3a4b5c96b1081 0x1e927fac7ad031e) (w 0x3fde3c387650316 0x207a7fcc1950eb1 0x1b745804c7f98fe 0x6ac3a64ffb919e))))) (q (q (q (q (w 0x2c5a454c8a90ede 0x1c9a7fec4030d36 0x16ac432472787be 0x52c6018ff09fff) (w 0x400617a8df29807 0x3fe252cce7f14b1 0x10044334ff9831e 0x104428b5003907e)) (q (w 0x10440e08516a00b 0x1ea40cc8746a00f 0x63c3d750099036 0x402e21288210f22) (w 0x2d8249bc93702d1 0xdec5f0500d8b26 0x1ea420087b697c3 0x40466bf86f2a01f))) (q (q (w 0x1d2a809c1eb06a5 0x6b44105015834a 0x247c18b41ad9152 0x3e0c6800ea02f) (w 0x24a2802c1c52009 0x3d0440d44938926 0x231e46388269e83 0x3fe43ad81a10ef9)) (q (w 0x3b244264ff79fee 0x1e6c0c7882a9d93 0x4066171876c9ff3 0x406e3c5818b0ed1) (w 0x367280ec13b1b19 0x82c5544d9d89da 0x408624b8516a03f 0x32ea770c1ff1dc1)))) (q (q (q (w 0x25c2811c35f065e 0x2b921f2c3e507b2 0x2c5a812c43d0886 0x16a441350278332) (w 0x10440dd8516a053 0x1df40d2873aa057 0x3d067a08840a05b 0x40be3cb81a910e5)) (q (w 0x40c643a819d0f71 0x3f1e0c08fc7030d 0x10546d3cda72059 0x2c22816c1890a2e) (w 0x212a812cae5204a 0x281c23c4a37946e 0x3d141894a079bb6 0xfd41f588b29e8b))) (q (q (w 0x5ac1f784f89167 0x1b8c36d867b0dd2 0x762459c8b3097e 0x17dc1648d0d0202) (w 0xb2c13c89daa067 0x276e1048c770592 0x305260bcc171499 0x15b417f8c1d0ada)) (q (w 0x2e9a60acadb03d6 0x22c43d050358952 0x24f422c48b19cd2 0x1e5419d8810927b) (w 0x40de011820e9cd3 0x40e620485b900c1 0x185281dc91d1849 0x32ca81ec6430a0e))))))) (q (q (q (q (q (q (w 0x9aa81fc2ff05f2 0x3992681c2671a06 0x3c42732c1691146 0x1c40b64ef59dea) (w 0x2cae59586749e23 0x33725edc02117b5 0xa947044cdd8c3a 0x240a820ca211e42)) (q (w 0xa9418250438c3a 0x233c44d8ba8a08b 0xd7c16586d8a08f 0xba46b98614a093) (w 0x4e47558c82a097 0x413621b85169d57 0x75c141c2831c59 0x26ae08089aaa09f))) (q (q (w 0x185c30a856b06ed 0x3ad61fe8eb486ef 0x35ce1748d731d45 0x414600180090215) (w 0x80c2b282f10069 0x80e2cb8d32806b 0x32408f809b02d1 0x326040826a8137)) (q (w 0x414e28989a30259 0x15760a9861f0ab9 0x5b282ac3e10b0d 0x17cc1ce50578cf6) (w 0x146282ccb5708c2 0x60282dc1c1154e 0xbb4570505d836a 0x41865fc881ea0bf)))) (q (q (q (w 0x154a15bc2b705ad 0x250452942d78bea 0x1e1a2a9ce1f0ba6 0x187c581494189a2) (w 0x30ce30f8c3294a7 0x2b5e30f8ad716da 0x418e368897d0975 0x61a832c20905ad)) (q (w 0x3fc3e343238646 0xb9c1625067820a 0x54427750698c86 0x41b649e816ea0d7) (w 0x24ec15a8cdb08b1 0x40e266dc6430cae 0x34cc2de85c1140a 0x4e456450398c82))) (q (q (w 0x128c796506f84fa 0x396e2b68e5aa0e3 0x396c27f8505182d 0x2efa60bc6430c82) (w 0xa8431c456f8ade 0x19042f086151cb7 0x2fcc22c50738c86 0x41d630487b897e7)) (q (w 0x130283bc97d1ad9 0x3c2c09746dd8dba 0x15842f68b9a9e17 0xf661ec83c4a0f3) (w 0x377a5e7c5f1179d 0x366c6efc00b000e 0x25f409b84bca0f7 0xbec723507d8652))))) (q (q (q (q (w 0x17b45f6507f8606 0x4ec36e878097db 0x1d9406c87ea8f03 0x420e002839aa103) (w 0x4216129824b0629 0x2fd251fcc2f147d 0x40ac4ad508789be 0x31409650898376)) (q (w 0x245e48b895a818b 0x10b42f78b090859 0x18b4516892892b7 0x9c43294a2d8a22) (w 0x24a42868b829613 0x2cf62f68b3ca117 0x42360a586dd119d 0x3924847c5a11a65))) (q (q (w 0x424651085e1177a 0x208440587250f21 0x3e747328808a127 0x425626587ac9f3b) (w 0x18284bc593168d 0x3dba84cc58107ae 0x42445024f6f8be2 0x16041ec8bd6a123)) (q (w 0x2ef4724509b8b26 0x284411f909b0bc2 0x424630d90911a6a 0x178484dccd70c29) (w 0x42262759088a13b 0xe6a84fc1fd1ab5 0x3f84850c551203e 0xdf43218227043e)))) (q (q (q (w 0x9b2851c4e91ad6 0x428c6b5822b0116 0x42960c7878a8457 0x212411581ff1129) (w 0x88c6ad8f3a8457 0x428c115836d1036 0x2fc09a50a78a12 0x229c302847d0ed2)) (q (w 0x1b43f78be50cee 0x9b480f8d5b0f9a 0x206c85290a71af6 0x88c114857106da) (w 0x1424851822b0aaa 0x13ac3d4883d0a0a 0x13a44258d6b06fa 0x8ae11e9022817f))) (q (q (w 0x5640a586ad100a 0x3cec0728e6f126e 0x7dc7f082090fde 0x2a4c8418b8e8ae3) (w 0x3943f7820911c2 0x152a841c83d018e 0x22fa851caf9074e 0x151c1d3839b004a)) (q (w 0x42a61a38288a14f 0x346e3208d1b1c92 0x15c640d90a50ae1 0x429c2a888e11a36) (w 0x20f441f8641047a 0x428c28484eb0f52 0x3f8432184e91aba 0x3d0c13e89ea9a37)))))) (q (q (q (q (q (w 0x154447081f70fde 0x1c2c7a187ee93d7 0x1401486d1171e 0x151c1d3839b08b2) (w 0x201484189eb0712 0x428c28d84231a36 0x20f441f86431aba 0x3f8427484eb0f52)) (q (w 0x28dc577878a93d7 0x20145ea8423109a 0x106c1f083d712e2 0x2fc0ff8d291526) (w 0x21143218fe113d6 0x2fe274883d107e 0x7dc1048e6f0fdd 0x2a4e0e2836c93d7))) (q (q (w 0x2cba68dcf3b1035 0x8f44964b2f88fa 0x32ec6f885709abb 0x3f840ff823d108a) (w 0x20f441f864112da 0x15c627484eb0f52 0x2fe47f881891d29 0x196436a86e102d2)) (q (w 0x9ba74ac4230296 0x7dc116851b1e62 0x1c3c15a83170b9e 0x9f474a869d0d4e) (w 0x39441f814b0846 0x13ac3d484e9107a 0x3cc46c5854ca107 0x1fba5b5c64316d6)))) (q (q (q (w 0x20147f080bf2106 0x336472450838ae2 0x18d45d28af70af6 0x130426183bb0c72) (w 0x15f266cc14b1fe2 0x1da44cc82f105ce 0x24ec0b78b2f00da 0x336437186df0cf6)) (q (w 0x174451b82791c5e 0x3a5438785c90b9e 0x212c42286430c82 0x82427587a90296) (w 0x13a441e84230a36 0x37ac38b457d907e 0xb243b4829905e2 0x15f406380d318ee))) (q (q (w 0x2014841820916d6 0x190c05f8fe10ae2 0x1ea4274883d108a 0x1b2411740bf89d6) (w 0x91c02783c90782 0xc5c1898ff10982 0x1c44387865b0dc2 0x38f2027c14b0b9e)) (q (w 0x9e45398e2f1bd6 0x108c3d4851b009e 0x3cc413643c1907a 0x2fc41f84eb0782) (w 0x19f21e0c4e9100a 0x11c21a83a10792 0x11647f884c1062e 0x1b84351816f1946))))) (q (q (q (q (w 0x1a7434c86590daa 0x1fbc072827d056a 0x210c1e081f70412 0x13ac3d488050296) (w 0x20fc274883d0846 0x2a1a1d0c849112a 0x2a5c3c543c1832a 0x1ea4274883d107e)) (q (w 0x40d43b4457189d6 0x15c605f86430ae2 0x12a45fc80d30ed1 0x2254424457d88d6) (w 0x146c0fb8a508cfb 0x152e321854b0aa2 0x17240fb851b0a99 0x1b4434f870b1cde))) (q (q (w 0x152c1c484590dae 0x18443f785d101ca 0x1ea432184a905ea 0x20f421182cb09d6) (w 0x17aa2a5c83f09d2 0x198c1be8e4919c6 0x1b26152864315f2 0x1b5422c89eb1ee1)) (q (w 0x1724388870f0d3e 0x190c2e886c90a36 0xf02364c83d0596 0x9e440d8c33026e) (w 0x19ec38585cf0ae2 0x2e6c36b86d10a36 0x34c36486110afa 0x190c211854b0ed2)))) (q (q (q (w 0x1ea4274883d107e 0x19f41d080bf09d6 0x108c607857c8a97 0x184c5cd85d10a36) (w 0x190c33e854b0c2e 0x1ea4274883d107e 0x29322a5c0bf09d6 0x190430a84ff181a)) (q (w 0x15a444a45718c86 0x338c2b885e11c92 0x8f42c1457d908a 0xf6a33ec3a10c82) (w 0x1b261d08641047a 0x16941e2805f1d51 0x190433e86c914c2 0x2fc1d0854b0afa))) (q (q (w 0x25b41d040bf9092 0x2fc2a58a050a7a 0x15f611e8cd6817f 0x206c1dd818f0f01) (w 0x3c141a389bd0f16 0x3f84211892d0fde 0x19042be8e490472 0x1ea4274883d107e)) (q (w 0x2fc11383a109d6 0x2abc14440bf8a96 0x190451e8349047a 0x152e1a283668743) (w 0x2bc433ece2f134d 0xb943208e6d0a06 0x281c81e885a8d93 0xa6c14f880706d2)))))))) (q (q (q (q (q (q (q (w 0x1e3417282790502 0xb94364885d0cfa 0x2814687467d89de 0x6940fc87aa8d93) (w 0x2db42ae41f9831e 0x32ec68e836c8abb 0x187c11549eb847a 0x14f45a087d0947b)) (q (w 0x294611e826718b2 0xd1437ec6fd1039 0x1f4017809294c3 0x364453e81d894e7) (w 0x7e442887ab04d6 0x20743c681a9031e 0x29ce0c48a7306d6 0x9ac275831d0305))) (q (q (w 0x63c0fc88510f56 0x37c20fcc1890352 0x7e43c6431d9426 0x2154539831d103a) (w 0x3e5402041f98312 0xc741b54a7383f6 0xc744ec881c863b 0x29cc0fc841510a2)) (q (w 0x1e320fcc18910aa 0x34941b649d98342 0x2074539c36b1be2 0x1dac0c4885513b2) (w 0xbbc6c041f983f2 0x1041b5836d132a 0x62442a81f903f6 0x27662d480be83f3)))) (q (q (q (w 0x1e320fcc1f90d99 0x7e43a48851034e 0x1f4417e80308d9b 0x10462d8a61068e) (w 0x3c40c280191296 0x63440e87ab09d6 0x1d240c4878d034a 0x1e32018c6cd03f2)) (q (w 0x1d24018876b033e 0x263c3b5403183f2 0x7e43a4878d033e 0x1574483494b8d9a) (w 0x67c3d5876b12ca 0x10462d878d031a 0x7e43a481891296 0x6343c640318062))) (q (q (w 0x1d2401884eb0f56 0x1d2437e86cd03f2 0x132427b403183f2 0x1576452816a83f3) (w 0x160a366c5650b85 0x165c118861f14a2 0x7bc2d489a710b2 0xebc06246fd907a)) (q (w 0xa846ec40c586fa 0x8c41a38cba875f 0xe6e012839a914b 0x1f461a283470fa1) (w 0x241e30890450c2d 0x37924a5cecd1979 0x40dc1334a6184be 0x129c8034b4184d6))))) (q (q (q (q (w 0x303669d892916db 0x12fa200c40109f5 0x38dc5024c0f8996 0xd2c5578e1699b3) (w 0x13745bf4ce38c3a 0x86c5994b7f9252 0x153c1d3839a8437 0x15940ff86cd04da)) (q (w 0x285450783c48737 0xe9e11e83db0b12 0x272a2a7c0410c3e 0x20744a6878d12ee) (w 0x378c65d832f0fa2 0x216c0f5803110ba 0x187c66b8aaf1d46 0x134c42c8a0514a2))) (q (q (w 0x1b36020854f047a 0x8f4366859319c5 0x1042a78a0514a2 0x37da020c4d310b2) (w 0x134e0f58593177a 0x1a522a7c2d917bd 0x54404246958d76 0x1aee1358ba3164e)) (q (w 0x1952366c2f706cd 0x1ff43fa895309ae 0x32223e8c7830ffe 0x39465189f70bfa) (w 0x1c3449d86e30d3e 0x207a4a6c4230dbe 0x11cc36148c99192 0x17b43fe497788da)))) (q (q (q (w 0x9c6394a0f8ff2 0x1fe2013c8bf1866 0x2cce2f98a518b56 0x317c27d4ca38082) (w 0x169c3fc4c5f88ee 0x50c6074ce38ff6 0x6dc51f8724981f 0x376c3ff4d1d8312)) (q (w 0x17b468e89170ffa 0x1ab439487f90ff6 0x1a8429d85ab0b52 0x50c135822d062a) (w 0x190c3fb87e9066a 0x1fcc53887eb0fde 0x1524013818694e3 0x9e004864314e2))) (q (q (w 0x2822538c64315b1 0x29c402e826f0a8a 0x9c4a48c430be6 0x28262d487fa804f) (w 0x2942203c593080d 0x9c3f7826d0416 0x335402040278f06 0x25ec2f685f3187a)) (q (w 0x16ac28985170ff2 0x1fbc321853b185a 0x1fcc3f481710f06 0x20c040894902a2) (w 0x12dc5ac497b804e 0x130c289851514ea 0x108c31f8643184a 0x25fc70f44b78fe6)))))) (q (q (q (q (q (w 0x1ffa25bc7fd096e 0x1ff425b84231996 0x190c0c080c70fe6 0x12dc61987e8896f) (w 0x1d84639807f0f06 0x60407f80411aca 0x2044a4897b0c86 0x294225bc0270106)) (q (w 0x12de3f784b70bda 0x30b43fd908b17ad 0x24bc5fe85d10ffe 0x17b43fe8e11147e) (w 0x6243f787f714a2 0x6f43f58335036e 0x25b24bdc7ef1666 0x25ec3f48d0f18ea))) (q (q (w 0x9c0408783096e 0x387c1c78a0e804f 0x144a1c7c42308b2 0x22a411544b78a76) (w 0x27ac74387eb147e 0x16ac3fc85ed047a 0x9c3f7863f0fee 0x1fa475687828457)) (q (w 0x108c01387f50456 0x1b444be86d70d6a 0x8ae3f78761071e 0x1e0c26583f10a7d) (w 0x62437486cf17f6 0x163427b438f8846 0x29421c7c189071e 0x1fbc1c7897b9896)))) (q (q (q (w 0x1fba1c7c0270fea 0x1fca4bdc02712f6 0x1ba427a438f871e 0x3ab44c086db07da) (w 0x108c09b87830996 0x258c6b2818089eb 0x1fd43f7864309ea 0xe3c3f9897b004e)) (q (w 0x31c27a81809303 0x1fcc4bd89810456 0x9c3fa87ef0c86 0x31cc6194027871e) (w 0x190c2a489630302 0x13d601387e9071e 0x614063822b0fe5 0xe3c32184f50106))) (q (q (w 0x1efc2a489628457 0x9c3f4822b195e 0x1fbc6518643071e 0x93414b89e0804f) (w 0x26c08f82190022 0x460b6812106c6 0x59a04dc59312e1 0x17bc812411f81a6)) (q (w 0x4862748ae9092a 0x59e31f8b3f0979 0x1c9210cc5f5129d 0x8247f0422b831e) (w 0xa5e11e8267049b 0xd7a008c01106bd 0xaec133438f913a 0x1526118826689eb))))) (q (q (q (q (w 0x1b023dfcc1d184d 0x2aca44ec1010212 0xcdc744494f8846 0x26067fa881e92f7) (w 0x27865fd842320c5 0x2fec22b8f230f59 0x205416a880093d7 0x20244c088c8941f)) (q (w 0x20a40c787989193 0x3bd41a283d094e3 0x219c0a588129567 0x2ba67b1882095b3) (w 0xafa599c5ed1e41 0x171c22a4b3f8be2 0x19dc453893b0c06 0x11f40688ac91b1a))) (q (q (w 0x30b6177836c983b 0x3a62625ce7d2039 0x9f47388c75923e 0x34766f88db29947) (w 0x3a022a5c2e50a95 0x19044b38231068e 0x36362d487469b03 0x115c49ac93513ed)) (q (w 0x376623e8db381b2 0x254674c813912a1 0x317a6f1ca772121 0x202c3b18e1781b2) (w 0x39422c4e6d9012 0x254028806a9ce3 0x2ac5924e7d8126 0x1e462c86c8964b)))) (q (q (q (w 0x2a6a740ca15047a 0x291a744c2d3032a 0x291e095812f076e 0x2260988089025d) (w 0x2f5274ac05b1b71 0x32e274cc4a1094e 0xb9c7b342418482 0x24f45f24cb985e2)) (q (w 0x225c21b4ea981ca 0x1efe2f887be886f 0x9ba790c70d0b95 0x3f727b1c6450642) (w 0x42627b8c2b91d1a 0x2ba24dfc641137e 0x2f0c3b787af032a 0xd8448c872c95d3))) (q (q (w 0x2f0e32889769233 0xae471182bd1ec5 0x3d8e7b88fdd0be2 0x207202ac3dd00a9) (w 0xf5c82a43dda0c2 0x3d8c11d82669ee3 0x3e8443942bd857a 0x209c78683609ec7)) (q (w 0x2fc46be86149fbb 0xf0e1e1858697e3 0x21ca6becd490f5d 0xf2202ca31080a) (w 0x1efa033c00300ce 0xb1a518c2f30ada 0x1c5c1798a3113ce 0x279e15e82810be2))))))) (q (q (q (q (q (q (w 0xc6428e8dbf1be1 0x386218cc367052e 0x37fc2968a31847a 0xa0418c82eb0e2e) (w 0x2ac7f243199b02 0x2e8c1964e198c82 0xb0c70c81d70476 0x190458c8643058a)) (q (w 0x169c43f43198632 0x14ac47a887b1b7e 0x360468e45298a52 0xc6618c852905d6) (w 0x190431b8dab0bcd 0x7f41758d5a8a53 0x36fc2d4887e85d7 0xd441a78cb30b4f))) (q (q (w 0xd3c1758cb3108a 0x32ca294c52906a2 0x190c1a8834f11be 0x1b4c43345e78a5a) (w 0x28ac6d58cb290f7 0x14a418c85e70a5a 0x28ae2d488048bcf 0x166c2f34b199026)) (q (w 0x16a442545298a52 0x13247fe884a8bcf 0x224c43487990286 0x62418c88150a52) (w 0x35bc6d24d1d8eaa 0x1ee427681b510b6 0x20543cc88691a3a 0x2d9268ec1890632)))) (q (q (q (w 0xcec2648fb10b8e 0x1ee4459884a96cb 0x62468e81b91c33 0x21a43cc81430992) (w 0xc6440a85291126 0x224c2648e189a3b 0xc6440a87990286 0x13b47ca8d6e9c33)) (q (w 0x2d948084e199c32 0x224c19d8e19194e 0xc6440a87990286 0x1ee41768c5296cb) (w 0x69c0c887790eaa 0x1e6468e8b650346 0x3e525b2c52910d2 0x3abc6294d1d8312))) (q (q (w 0x39640cb807f06d6 0x237a68ec1891a3a 0x169c72448df8c86 0x386646f85a79966) (w 0x3e5617284391be5 0x3cc1b4829b20d1 0x19f27fac2e5036a 0x3e547fa8e5f196e)) (q (w 0x36943cd467d96ca 0x21340a588b2996f 0x32dc42e84ed0f76 0x10e41624cb79eee) (w 0x190c45180c71eef 0x13dc379867b05ca 0x266c21c8e2e9ffb 0x3da2803cffd05ca))))) (q (q (q (q (w 0x121c3ad814b1166 0x401e33e8b65200e 0x13b46b085350f19 0x358633e8b65200e) (w 0x38bc0bb89951fc1 0x36a2717c643058a 0x38be1728e2f04f2 0x1b6c379865b1f09)) (q (w 0x13dc37589570dd2 0x3ff437487351c5e 0x32dc6b0847509ee 0x2d9468e8e190cfa) (w 0x14a44dd83190a52 0xf2c2ad81e08cfb 0x17fc3118343043a 0x174c32a842117be))) (q (q (w 0x1e145a2813b097e 0x1f044018e19051a 0x1bac4ab86e90db6 0x132427b86ed114e) (w 0x2d9468e867d102e 0x323a2adc3190a52 0x172404f80d7043a 0x29542ff8343157e)) (q (w 0x174c32a842317f2 0x229c37487350d9e 0xfc26484f70dda 0x375440387850ec6) (w 0x1e8c2768db71fea 0x7cc46f86430ab6 0x347470c82e5051a 0x14a433e881716ca)))) (q (q (q (w 0x3e546f7403f8632 0x386433e803f1ed6 0x239c042403f8632 0xd9c0df825f144e) (w 0xbb446084ed06da 0xc643208f6b1bde 0x161c2cb8b18843b 0x4ec25f83bb046a)) (q (w 0x13b43d187850c82 0x3b443c24343900e 0x13dc37486db0686 0xfc40b84c9043a) (w 0x156e18c85291a3a 0xbb42ffc1b506d9 0xd9c0bc8a268cfb 0x19f43b18a5706da))) (q (q (w 0x229c1a1855b0f46 0x13dc37486ed0db6 0x347440b84c9043a 0xc6401f852916ca) (w 0x99c6e1824c843b 0x7c41b5825704be 0xd0c0bc8d9a8687 0x156e1268dea8687)) (q (w 0x266c33ec2091bd5 0x13e41fd86c4900f 0x201c46788990dd2 0x366c1a1855b00da) (w 0x347401f821d19d2 0x3f8201fc3190a52 0x8d4133820919e2 0x23463589bc843b)))))) (q (q (q (q (q (w 0x97c3208b610b82 0x289c177836d049a 0x8745c4825704ce 0xfec2e0900e849b) (w 0x11740bb84ee8687 0x190c69c8b1b132a 0x1b647dc4529849a 0xbac72a82e50ab7)) (q (w 0x190c7bb4807849a 0x13247f9499585ca 0x11d46534a578846 0x22645cb86e916ca) (w 0x1e547d5885709ae 0x201c18c8811111a 0x201c01f8fe8991f 0x36ac1b3832f191e))) (q (q (w 0x6244ca80c702ee 0x2bdc4ca852905ca 0xb941b382a90c86 0x21ac67a86548a53) (w 0x33a458d8b65007e 0xaa4294845d01f6 0x201c6d58367065e 0x1b640c4899505ca)) (q (w 0x1176172836d05ca 0xbbc64582eb1e01 0x3d9a294c6430bf6 0xc64294803f11be) (w 0xfe22e8807049a 0x27d2126c18914c5 0x103c25743199cfe 0x2ccc55184451372)))) (q (q (q (w 0x204a222cdbf1d46 0x190c59f445d8b26 0x259c0fe8e028a53 0x2252403c2c7058a) (w 0x14a465088490412 0x1eaa44ac2bf05de 0x31d455a48df9aea 0x27d60de8e26932b)) (q (w 0xb1c13c80c71329 0x2cfe17785f11aa6 0x2d961728af706d1 0x31d67f885c70e59) (w 0x1a8c4be89570626 0x1324467814b0cea 0x9ac0ba82c4991f 0xc54189822d04f2))) (q (q (w 0x19424284329943 0x58c653872d00c6 0x19bc37086ef0e52 0x3c6465086a70d42) (w 0x6d43a387690f16 0x624294884318a6 0xb12031c83f0992 0x1c7421c83fb16e2)) (q (w 0x323c036826b20f6 0x132403187a90296 0xbbc4208dbf107e 0x62456d884d0a52) (w 0xafc5c4832f185a 0x93a031c895100a 0xafc17780630ada 0x2d32031c8950a52))))) (q (q (q (q (w 0xaa458d8db50a1e 0xafc6168b891b7e 0x3232219c063112a 0x95c513808500b6) (w 0x81c2198cb304be 0x1e2c50087a9167e 0x2a4c4268189037a 0x2b6c6168b890db2)) (q (w 0x22546df82bf05de 0x1da2031c063100a 0x1344425843395ea 0x21343c5903d0386) (w 0x36ac5318db10552 0x52c274883d05ca 0x13ac3d48805107e 0xbb4219448580c6))) (q (q (w 0x1424616836d1096 0x20140a584e9107a 0x213426884eb0f52 0x18c01f883f0f16) (w 0x3de47f5867485db 0x97c1b5905f0312 0x134417685c10b16 0x201427587a9109a)) (q (w 0x1e2c274883d107e 0x18ea176c063007e 0xd4467085a116fe 0x211432082ed15b6) (w 0x3922176c063007e 0xfc24282ed05d6 0x2fc01f42ed80c6 0x381a031c06305da)))) (q (q (q (w 0xb0c0fe82070a96 0x26dc4b38807057a 0xafc176c5f105de 0xaf4163443380c6) (w 0x18c2a58e48857b 0x10cc6c08062890b 0x18c175848480c7 0x2a143d440638866)) (q (w 0x12160f78cdc8867 0xaf62f882bd0585 0x3eba2a5c5ef0cf1 0x3d2c36b46798a5a) (w 0x1e940c68742900f 0xe0a44acda70f0e 0x17b477043838702 0x280630d8d4e92cf))) (q (q (w 0x1492120c61f0481 0xb9c544452586fe 0x2a2630f8fe4950b 0x40aa57ac4ed1205) (w 0x8cc0644b3f89d6 0x26ae2fb89aa8193 0x41c25b8c5f119ed 0x17b48204ca183da)) (q (w 0x33762f8904a996f 0x35ca67bcd351fc1 0x29845184d1d8be2 0x10de6df843694c3) (w 0x237a033c1e900cd 0x39fc5ce48df9932 0x2d1e4b08b46973b 0x1c1a64cc2ff1b0d))))))))) (q (q (q (q (q (q (q (q (w 0x186c59647079b0a 0x15be0f6856e965b 0x2e1a69cc61d2139 0x13a46cc4b8783a2) (w 0x354e0c78eaa9a9f 0x376210dc5230435 0xecc062452385b2 0x35862548e98818b)) (q (w 0x4162533c4e914cd 0x11444f54d7381ea 0x15ce73f857293d7 0x3df24dac1e91369) (w 0x14bc5164d758bda 0x16f429e85848a5f 0x165c135805b191a 0xe32516c23504ce))) (q (q (w 0x7b460b438d8bf6 0x47e0c5811e982f 0x425a646c4ed1ae5 0x13a48124d738c36) (w 0x276e2fa89da9b03 0x361e17e82f7000d 0x37fa6ccc561049d 0x1e826d5c34d0696)) (q (w 0x2d9c3d74a1b9436 0x36ac31c4b678f4a 0x37660a187909b6b 0x115a703c03f057d) (w 0x1e7c06386cf07e2 0x18a43d182c50e52 0x36c419783450536 0xa6e268806305ca)))) (q (q (q (w 0x165c14d82eb197d 0x31443dd85c10b16 0x1424321877d0f5a 0x1ee427487ab08fa) (w 0x381c0de81c30eb6 0x381c0de88fb057e 0x222c6fe87748537 0x269c446879510ca)) (q (w 0x32cc17286d88f3f 0xa6c0e1879f05d6 0x16ac27485291dba 0x87470382bf00c6) (w 0x223c77c85c0843b 0x381c28480630b52 0x18a172c2bf043a 0x47c42c42eb8b52))) (q (q (w 0x314443387770f2e 0x13a410e829b0386 0xb9470382bf0a12 0xfdc49f411f85d6) (w 0x13a43a4847d01a6 0x1cdc3aa8189057e 0x1d2c39c813b0386 0xa6c031811f00e2)) (q (w 0xdaa08fce07038a 0x42c16441c5944e 0x3470280070e2e 0xd247768e50843b) (w 0x36ec6de800a8537 0xbae08f8b8a85cb 0x14a63d68da90f71 0x8245b28deb1f11))))) (q (q (q (q (w 0x47c0318d691fc2 0xb9208fc2eb0c86 0xbae34982e58c82 0x2bca3a4ce4d1e35) (w 0x16a4448479f845a 0x47e08f82be927f 0x322c7cb8e050585 0x47c2f882ef0bf6)) (q (w 0x2bce616811e857f 0x47a5b2c5a90ea5 0x16ac43842ed85da 0x47c17786d89717) (w 0xebc5b84c2d9fc2 0xf142068c6a96e3 0x8d451685c10b0a 0x1efc15f856b0b2e))) (q (q (w 0x17c45028c1515b6 0x47c1778c2d0db2 0x47c177855a881b 0x31ae0f7840c8ab7) (w 0x35a64928ca70dcd 0x38b442e8ca70f19 0x5b444c86e91ad2 0xdb40c48adb11be)) (q (w 0x388c036855b185a 0xbbc2f882c5018e 0x1864314485d823e 0x3eec3bd4619933a) (w 0x21744dd86190f76 0x1e404685c10b16 0x31c23581270392 0x10e415482c51636)))) (q (q (q (w 0x2b6c2f8806306aa 0x6241b3832f0db2 0x47c17782ed06da 0x18e0368c6b185a) (w 0x1bcc33d8f9d1341 0x31c23589bb09ee 0xebc15482c51636 0x9ac4d88e470872)) (q (w 0x17ec6458c6b00c6 0x6241b38adb0be2 0xbbc61682ed06da 0x1c72031c55b023e) (w 0x2c6c08384af1a7a 0xebc15482c50ad6 0x9ac5138e470872 0xfc2f885fb1916))) (q (q (w 0x280c0da81b906ce 0x2b6c176836d00c6 0xfe616811f05de 0x5d416284390819) (w 0x17c41b68063007e 0xa2a01fc11f05de 0xdda031c2ed0872 0x42c0908aed0812)) (q (w 0x2403182c513ea 0xdb436c81bd010a 0x17ec6458a930a4a 0x388c01f898f185a) (w 0x18e08f82ef0be2 0x47c5c4825704d6 0x30b456d8b7080f3 0x23608f85f11712)))))) (q (q (q (q (q (w 0x2c6c81e850f0e39 0xafc03182a904d6 0x2bcc616808d0ada 0xbbc2f88b89007e) (w 0x21a201fc079023e 0x37043b74063a032 0x4ec4594079832e 0x42e5788716811b)) (q (w 0x28b42e08db90b0d 0x18208fc597046a 0x42642e041278b4a 0x3443f941c98b2a) (w 0x6fc01d428b8eda 0x18d215fc131025e 0x2a5472742ed9796 0x8d45a042ef9c9a))) (q (q (w 0x163a21cc2e5081b 0x212257c6411d9e 0x390a287c0050012 0x40c4414452581f6) (w 0x15ae50d87b88ab7 0x223a2d2ca0f0fd1 0x18663fd882705aa 0x55238ec1c91659)) (q (w 0x16a444741558c82 0x237e16a8ba890bb 0x263e3db82750e75 0x14746ad857b1a61) (w 0x6413641fd83fa 0xd0440b4019803a 0x170a00ec99f0f0a 0x19e42c4499d8a7a)))) (q (q (q (w 0x22e427c45898b02 0x130448e83169173 0x8624cfc42304fa 0x146c50285cf04f2) (w 0x2a144608efe9363 0x2242460c64305ce 0xc5a4fac33b1782 0xe4052497392e6)) (q (w 0x2bce2518ba6941f 0x110e22188971821 0x7ee0fd803f0081 0x1e4441081a50e99) (w 0x2c2c3db46bf8d7e 0x3a4a585c6190ff6 0xffe27b84fb07fe 0x18a414a82510c99))) (q (q (w 0x2c6e1b0835f042e 0x12c5b8c245170d 0x1ee25c4c3130622 0x41c5d3c75b05c6) (w 0x17dc16582c51be6 0x30460838e2a9797 0x30b610f88cb04cd 0x32fa635c1970f5d)) (q (w 0xd141a38a93185a 0xf4c26c4c2d861a 0x31ac6168ff689b3 0xd1c65f4c2d9bca) (w 0xd1e509836b068a 0x1054133899d1a1d 0xc3447d899b1196 0x30b41a3900b1352))))) (q (q (q (q (w 0x3fdc54e43478312 0x2e7a4cec7a50efa 0x23ec221c5610886 0x26724d4c7b31252) (w 0x26763d2875b05c6 0x9fa616c0fb18ed 0x172405181f50d2a 0x108c2948ccb097a)) (q (w 0x1eaa051c7b90f5a 0xb2c16e80a3185a 0x1cd436d82ad0a62 0xd043dc89c70e52) (w 0x1eda051c03f0f4a 0x15542d98da70e02 0x9fe300835d06be 0x1ad4453899d0146))) (q (q (w 0x27944e387330e5e 0x1df401f87a50682 0x130c4d487b90f76 0x2732051c7b31252) (w 0x24744bc45299cbe 0x281a34acc250b67 0x1434539470184fa 0x1e942aa87b30b86)) (q (w 0x1e8c4f2827f0c02 0x1df405187a10e02 0x229c39986b50f5a 0x1ee426189c70e5e) (w 0x24a43dd88fb0886 0x26343ad427f8f66 0x1e84165856b05b2 0x162c4eb498d8f72)))) (q (q (q (w 0x26762e185c10aaa 0x26724d4c4230e79 0xd043d2836b0a1a 0x27944c6827f065e) (w 0x28c47d84430f72 0x1df449487bb0986 0x3a92051c99b0f66 0x1e8a13fc5f105ea)) (q (w 0x2cb21a0c7a5066e 0x108c2ac450d940a 0x275e2d58768931b 0x14367f084df0a19) (w 0x32ca007c00f0dcd 0xdac1a7892b1426 0x34a41128e7c985b 0x24ac1a78c2d1c82))) (q (q (w 0x137c26e836b1526 0x322e1a783d0985b 0xbf45538a0f1251 0x137c26e81eb03da) (w 0x1d442d58746941f 0x34c62d58794994f 0x34c40c685ab0f69 0x1e2c0c687a89ad3)) (q (w 0x1eb2653cca71ad2 0x3cd26b4c7f320de 0x16a44334da989d6 0x24aa6ddc83f1b63) (w 0x2f40aa4dc18386 0x37ce0528135053a 0x16a44338b7f0a19 0x4b2703c863107e))))))) (q (q (q (q (q (q (w 0x1e8a70cc1330546 0x1b6c261877d1ab2 0x16a45c187969ab3 0x3b74280878b1252) (w 0x3b62711c4e90c86 0x130c7118e278db6 0x38b65c188fa9c57 0x161a717cb2502a9)) (q (w 0xf640358ded04b2 0x25426f864100a2 0x140404985030a02 0x3b7449440518a06) (w 0x35643568c82812b 0x320e3d2877d0f46 0x4d405282a71be5 0x37ce3208e2e9bdb))) (q (q (w 0x386414e89a30651 0x44a4d1c641025a 0x2c946f982b91a5a 0xae66f686411346) (w 0xae431985c11efd 0x2e448542b98f52 0x1ab4335816106be 0x1e8c6ac8143066a)) (q (w 0x1eac3be87a50572 0x140426e84c309d2 0x225470384ff0a06 0x44a05cc4eb00a2) (w 0x2f42868d2d0db2 0x137409a8133014a 0x13a427584ff0a06 0x87c11a8e048573)))) (q (q (q (w 0x2584151826d04d6 0xa8c1358ebf0c82 0x1fac39287e88c67 0x7dc15d8e6f0f06) (w 0x195c356826d0596 0x31c73286771132 0x7ec15c8633025a 0x381c27f850309d2)) (q (w 0x2e42758051112a 0x38c428640b9942a 0x840898135053a 0x14405c850f1fb6) (w 0x13ac26e850309fe 0x21402c84f509d2 0x143c7ed80210226 0x137427480510172))) (q (q (w 0x14627584ff0a06 0x356402cc6ad0e49 0x2e63be87a50f46 0x204a15cc8e10a19) (w 0xc1a15dc5a9177e 0x1e1227ac1f31de2 0x1faa319c13b1cbe 0x1b8c07286b50e4a)) (q (w 0x2632335cc251fe6 0x2386402874100e2 0x19aa02cce2b00b1 0x14a2335c4c30846) (w 0x2384335878301ca 0x130c44a80b90c66 0xb2c27481fb09d6 0x19ac01b89288cd7))))) (q (q (q (q (w 0x89470384ff09ea 0x208c49444f580a2 0x242e3c989288cd7 0x242c27580590145) (w 0x356640789289347 0x242c6ac818f1345 0x7ec27580a30cd6 0x2e6481449a389d2)) (q (w 0xee41d682b89bdb 0x381c16584f51346 0xee415d42b980a2 0x137440788051ab2) (w 0xb7458442bb80a2 0x1c946a986c31d6e 0x1e5c43e87dd111e 0x107c58083bd0b86))) (q (q (w 0x25f42d486ad06e6 0x1c433a88990ab2 0x263220fc39f162e 0x13d62758e5f0986) (w 0x31c07288bd0e7d 0x190c25f8a8b0dc2 0x1ce419a84f507ea 0x397c28084c3083e)) (q (w 0xdc1dc84eb1c0e 0x170c05f441f80a2 0x1441dc8501083e 0x320c61d898e883f) (w 0xcc30b841f0e76 0x190c01c83b9006e 0x14470384ff09d6 0xaec15c84e903f6)))) (q (q (q (w 0x2562748643012a 0x208c15ccded1035 0x63c4854095812a 0x225401b80a30cd6) (w 0x13a43218edc8577 0x3bd227ac929083f 0x39122acc1e703ca 0xcc2ac8ef5069a)) (q (w 0x25427a837f0072 0x190427580510576 0x26363568a3c901f 0x10409782cb1c56) (w 0xd2c54280bd164a 0x190c3208559101e 0x381c27f850309d2 0xdfc27582bb012a))) (q (q (w 0x14427a80330072 0xa640898a468ab3 0xd2c0aa829d1c06 0x185c660415583de) (w 0x3bd41dc84ff0c86 0x140c019800902aa 0x190427484dd09be 0x25427a837f0072)) (q (w 0xa7627580510576 0x3bd41a680330d09 0x13d41bf80390c82 0x14427582bb012a) (w 0x3bd411b829d090a 0x19042ac800902aa 0x140c26f84dd09d2 0xdfc27582bb012a)))))) (q (q (q (q (q (w 0x14427a80330072 0x13745df88fa8067 0xcc27583b906fe 0xdfc15c805109ea) (w 0x322c175403389ea 0x190c5798503141e 0x3f6a028c03309be 0xfc0068d870226)) (q (w 0x1441dc89931256 0x13fc26e84e909d6 0x140c0198a0f1916 0x18cc40440339252) (w 0x107c01940519c9a 0x277c29487a28067 0x349c3dc836b05b2 0x1d6c3d684c3197e))) (q (q (w 0x1b4204ac03f0f42 0x14a45fc87a320fa 0xa643dc847d0846 0xd3c1b482cb05f2) (w 0x1eb43ad87a1012a 0x22c402084c30c82 0x30b452e4095807e 0x19ec49d8169165e)) (q (w 0x130c25e86e30dbe 0x25401f88b10082 0x137c28180331256 0x108c27584e909ba) (w 0x44e274803f0082 0x3fca0aac50314c5 0x1de440a82378316 0x35a4404429d8f32)))) (q (q (q (w 0xdac43489df05b2 0x3d9c3b68d270316 0xfc020878f0fe6 0x44c211829c8573) (w 0x349c1b589df0c66 0x22c402084c303da 0x2540aa82b9007e 0x137c28180331256)) (q (w 0x44e27584e909ba 0x3cf46558423046d 0xae4089829b1c82 0x22c4495809502aa) (w 0x13a4275803f0082 0x140c26f84dd0986 0x33bc7ce40958066 0x130c27481fb0c66))) (q (q (w 0xcc27580951fee 0x55658881688227 0x4dc09d8b791e79 0x3c4a11bc42302aa) (w 0x44c11b88550dfa 0x2547fb84c309d2 0x3b9a11bc03309d6 0x1b8c33d816b00da)) (q (w 0x4ec067839f15ba 0x7ec789876b1252 0x1e3442987cf107a 0x3fdc26184e910aa) (w 0x8dc01984eb012a 0x16a45c18776819f 0x34c3b987691252 0xcc2808237019e))))) (q (q (q (q (w 0x33c71680a2819f 0x219a067c4eb0a02 0x218c49485a91706 0x33e28080cf107e) (w 0x13742d4856f10cd 0x55211bc83f09be 0x21643bb80d30846 0x388c05f813b0b52)) (q (w 0x137426184e90ade 0x13ac04a8ff709be 0x8de06782370066 0x33c11b856f11f5) (w 0x33e27584df09ba 0x2c2a11bca3d0ec9 0x9e433b85a90cae 0x4dc69c832702d2))) (q (q (w 0x190405f8b1f047a 0x2547fb84ff0c86 0x22c402080cf0696 0xa7627484eb0066) (w 0xae606781f31731 0xae4275829d11f5 0xa0411e8326853b 0x33c1a58641053a)) (q (w 0x2e605c87ac853b 0x1e3c3f9906f1011 0x22c416580b90226 0x13fc3218f6f180a) (w 0xcc27580951fee 0x13a414e81fb019e 0x21a460e87f2819f 0x144089878f0eda)))) (q (q (q (w 0x3fdc4588a3f0172 0x7ec01984eb012a 0xae606784e9053a 0x44c7ce889b1191) (w 0xcc27580951fee 0x1643ac42bb853a 0x34c733876d0eca 0x13ac04a8ff70576)) (q (w 0x13a414e81fb0066 0xaee37088bc80b3 0x1d6421184bd066a 0x34c733876d0eca) (w 0x1440fd8ff7018e 0x44c031881e85d7 0x13ac321805905d6 0x25401984c309d2))) (q (q (w 0x16615c80cf053a 0x1e943dc82e30171 0x33c02c8ff70eb6 0xcc04a829d03f6) (w 0x212a019c4e909d6 0x11ac1f880bf2122 0x2fe470f84c108b2 0x1b643f940598846)) (q (w 0x16ac16582d310ca 0x34c02c883f1192 0x19dc49d867512fa 0x7ec54388990d5a) (w 0x13ac7fb805109d2 0x25f4069805880c7 0x2a1c33b893b0cea 0x207c02cc4e903f6)))))))) (q (q (q (q (q (q (q (w 0x13ac7fb805100c6 0x25608f840680c7 0x18c3b485a90eee 0x287a031c0330c82) (w 0x2fdc3fd8b6b05e2 0x3f840ff8d610e3e 0x16a42c98f3f10ce 0x174427481fb1272)) (q (w 0x1904019863b0c72 0x33e2c980be8173 0x1904019863b0172 0xcc50c80be8173) (w 0x1c7c71887fa8227 0x16a42c988671fc2 0x2e457882a50226 0x18e42e884e903f6))) (q (q (w 0x2e632080330c76 0x44e3c583351035 0x44c2d48593118d 0x18ec03180510172) (w 0x2e627586410066 0x2e440285a908b9 0x166c32080330c76 0x2e601986410c76)) (q (w 0x38c06e80471585 0x3e0418a84c10792 0x1a8436d8e271f3a 0x1e2c0c787cb1132) (w 0x1c7206ec83f0846 0x12a459940e3940a 0xb2c36c8f3b053b 0x374356822b01c6)))) (q (q (q (w 0x7ec320878b017e 0x376275805109d2 0x8ae50c811f06a5 0x37ac1a942b98c82) (w 0xbae321820915ee 0x63c17581190ff5 0xae47f0879710ce 0x7ec01980dd0b52)) (q (w 0x18c275805109d2 0x204a031c0b9065e 0x18c40285a90456 0x18e05c80330c82) (w 0x18c40d82b92051 0x3b1a031c0330172 0x2e67c0816f031e 0x23ea06ec41520b5))) (q (q (w 0xcc2758641012a 0x2fa4172406380c6 0x266c78385931432 0x13ac019864111f6) (w 0xb64425409580c6 0x406c3b48adb20de 0x1e2c05f88050fde 0x18c01f84e903f6)) (q (w 0x2adc4bc4119812a 0x195c33a86a313ee 0x387c3fe422b8cee 0x24ec01f822b0fe6) (w 0xbae7e782b98cee 0x148c26083f302dd 0x1e0c21182b9129a 0xfc175878f0f32))))) (q (q (q (q (w 0x3e7438a8a5c85d7 0x7ec17587610456 0xfc458809500a2 0x38e408c84e909d6) (w 0x1e02175c06315b6 0x62c4568acd07e6 0x1e146aa87e90846 0x2b6c17587631012)) (q (w 0x14401f84e903f6 0x38e408c84eb012a 0x62c02c42eb80c6 0x1443b188090f0a) (w 0x18c71c84eb012a 0x141c73d8fe080b3 0x16a438343279a4e 0x1440fd83270572))) (q (q (w 0x13ac01f8e391162 0x16a43bb42b989d2 0xbac02c82b9064f 0x2540318e390232) (w 0x322c6e082e480b3 0xb9208cc05900c6 0x11ac6ab8ba520e6 0x24ec26084550776)) (q (w 0x108c33a867712fa 0x1d843f98783152e 0x25e450b8c888573 0x19d4175c70b0d46) (w 0x282c0b7439f8c82 0x178417243b980a2 0x18ec31c88690b36 0x25e44fb832f05b2)))) (q (q (q (w 0x190415c839f0eda 0x16402881fb0066 0x19dc32b86750d46 0x13a401f88b10772) (w 0x13ac03180950232 0xeec5d28caa873f 0x2054235878120e6 0x62c70f8bf90846)) (q (w 0x1d8c40487850fd2 0xee433b893b073e 0x16404a81fb0066 0x13ac031803f1162) (w 0x38121cfc11909d2 0x20542b88ba50bc2 0x1e0416582d90776 0x1fa40c58423126e))) (q (q (w 0x24e43b188090f0a 0x25402886410066 0xfc458805903f6 0x46427484eb00c6) (w 0xad21dcc39f03ee 0xcc13e82eb0d32 0x7ec04a80510c82 0x13ac031803f1162)) (q (w 0xe7c0fb811909d2 0x25147e742eb8772 0x254175878f0eda 0x18c01f81191162) (w 0xe7c0fb84e909d6 0x46445882b90772 0xfc04a805100b2 0x13a40fd803300c6)))))) (q (q (q (q (q (w 0xfc422c405989d6 0x19dc4be893b0982 0xfc45fd40638cea 0x46632188ba812b) (w 0xae63b682d3103d 0xbae40f81990e95 0x3f821cfcf2b0fe5 0x3c4a1dccbf71e5a)) (q (w 0x3f821f9c6411272 0x71a203c5690ada 0x154222ec4eb1d02 0x13a47f08a29214e) (w 0x2ef43218617043e 0xee4203845d0a32 0x1645d784eb07e6 0x16644e143b98066))) (q (q (w 0x9404244078b52 0x9bc74089670786 0x101c4e1823d03fe 0x190405f85a91fc2) (w 0x127c25284eb00b2 0xfcc6a083b9182e 0x16401984eb175e 0x18e42f28d428773)) (q (w 0x1ae41f944078696 0x2fc07180cf144a 0x164320803309d6 0x1ae420382e4819f) (w 0xcc49c8bf501c6 0x38e1dc80590c82 0x1e0403683f11d51 0x209c3cb8a15031e)))) (q (q (q (w 0xa5c1d084230ff6 0x38c47d885910ce 0x13a427580cf0b52 0x2252067c0590066) (w 0x1e0a06ecff701ba 0x1e5a071cc6317ca 0x33a1d0c7b7031e 0x1660198059175a)) (q (w 0x1d6a067ca490729 0x357a1dcc7b908fa 0x15fc16b43f38386 0x101e219881a85af) (w 0x10ce32082a51cb5 0x160a22ec85d1095 0x127e32085bd1a8e 0xcd409c89db0b7d))) (q (q (w 0x1e6440a803f1052 0x205409c8169018e 0x132c45944a58f32 0x13a4425887510d2) (w 0x12943fe8aeb03f6 0x12963cc88150272 0x108c5fc897f1849 0x13fe7218e9e89eb)) (q (w 0x1152281c2f913d9 0x141e367815917c6 0x1d643b781a90ec9 0x14a60d087908a47) (w 0x15663fa8ac90f5d 0x3a1c65780eb1869 0x3b6a2b7cac51d36 0x25347f845718452))))) (q (q (q (q (w 0x174c64445e58846 0x1a166e1826c8c67 0x108c383c14b0981 0x1e0621d812c8e2b) (w 0x14844308df910a5 0x11d422945278a4e 0x1f3e35a8a3c8f1b 0x21a43bc8e0f0f71)) (q (w 0x6543dc480f90b6 0xf043bb48538ef2 0x228a1e0c7b715b2 0x33f242acba91136) (w 0x3c24543485b800a 0x209a45dc77b0f76 0x2326410874309ca 0x3bea3c0c4410f01))) (q (q (w 0x81c2a441fd83fa 0x1ecc0c787928a93 0x13a481049399046 0x263e02c8c0c92ff) (w 0x268e6198c6d163d 0xd761ae85b70c49 0x1e2a2dbc0f710b5 0xb2c4e649df8b52)) (q (w 0x285e55d858293db 0x16d62d785b51719 0x417250fc9111751 0x37fc64f4a2981ea) (w 0x125428b4a8b9c0a 0x2e3c19082c8952f 0xb5c66880050052 0x21c216bc63f0afe)))) (q (q (q (w 0xc8c08843219f0e 0x419466880250052 0x3a6a012c5f50412 0x6dc6e840298376) (w 0x202c66787408377 0x2aee0c481b70366 0x20c07888db02fd 0x41446d81869587)) (q (w 0x3b34681418789da 0x28646eb4acd84ae 0xbdc6594add8986 0x8f450b8de495e3) (w 0x2a3c5264a178c3e 0x413428a4af38a26 0x2c2e0408a9e9613 0x184a159c2d90565))) (q (q (w 0x190411e8cd7155e 0x187c1444b118c86 0x34d42a286448513 0x16443488704964b) (w 0x9240218065045e 0x2aba021c1630c52 0x35ca032c23d0c3e 0x17c4162422fa01a)) (q (w 0x15946fa424985ea 0x428a348c39b18b2 0x862597caa30ac2 0x3cc63b4b798532) (w 0x81c104838c9707 0x8be1178c50971b 0x421c5ccca77122d 0x102469b8584974b))))))) (q (q (q (q (w 0x2eb62de85c10a7a 0x2e9630d8bb91749 0x30ca5dfc1c31fa1 0x201a5f1c13704f2) (w 0x201e40f83dd0296 0x20a45818e3d1e61 0xfc40e820908fa 0x38c46ae8801100e)) (q (w 0x8248198235018e 0x3b43b28ecb0f4a 0x864496823f0f8e 0x40cc16b806d007e) (w 0x9b4496823f0412 0x1f1e10c8d2d0412 0x16a441381fd1661 0x29e440d857f0af6))) (q (q (w 0x99c14c82350e2e 0x82441187c70db2 0x50c3c341fd807e 0x57c0ae89c68f8f) (w 0x57e193876882bb 0x240a403c773081e 0x2d34524481d8c3e 0xc9c3b9848d081e)) (q (w 0x275c3ba4a798ed2 0x1d940de875a93af 0x1ad433d8a9d1e22 0x10f45ae4b4d8312) (w 0x13a428885f308be 0xd9c18f876296bb 0x1d8451f87010c8a 0x229c30082cb0db2)))) (q (w 0x17042c586230e5e 0x174c2e185550a86 0x1d643b68b9f0ef2 0x1dcc28884c316ba) (w 0x275c2f9877b09d2 0x31f94f2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,5387097863744825597983),(8,239478555724302879372056982676053456799775627191435274),(11,16949624567797705129479679322957824032),(12,1122439),(13,900812294585450633),(14,138550947881021),(18,8523413697629752058015),(19,135801901146166),(20,1013431972620615825),(24,14362001441),(25,139103322235101),(26,8892371075658583056529),(30,50780788066544879878111366),(31,1581239),(32,14362787926),(33,517276387849255355810583870719605722005521),(39,29622040257317884276391967),(40,102265184837659),(42,13624508557),(44,16980386015),(47,137454121345163),(48,137454793015500),(49,86743785256629311283347478),(50,16443203765),(51,6383294109016499798155),(60,1008893188150403103),(61,8191322730618527293575),(68,65288783350142316842197135),(70,29319845736435318991872029),(74,12617982822367774761035),(76,2535548817783202240660741470543901),(77,139104395804859),(81,1013431425616298014),(82,65289816507438526505361544),(92,708157924236856289232989405198),(95,131956496654414),(98,63173790476717909743943826),(100,11611136139),(103,69823878811474422773940425),(110,596756016009297063614728093729),(113,86444911127164213262540814),(116,118477903405421912725274630),(133,76473782489603823409397928),(134,963870386419859607),(135,557137702331033461370897154182),(136,1040433780786192519),(137,105558351257659),(140,1004403334164324502),(141,58654213782778251633642296189116481565),(143,16779190445),(144,9187514500331140153544),(147,9298285045013020246188),(162,123615100291544634567647238),(170,27808651527870649867649046),(171,12483543195),(172,3383607),(174,14020088512495348850715),(175,16107372568),(179,7018335235866552177991899459313690),(195,968376185137512583),(203,86871619936289),(214,1008911879848984609),(221,8302034732902559989913),(226,106114483224718),(228,137455128559821),(230,80273610948643),(235,91819019944070),(236,94018043199622),(237,98416089710726),(238,124804368777350),(240,33853944681719847509622818),(241,92918531571846),(242,95117554827398),(243,99515601338502),(250,23757373539),(252,12987070831177367224352),(253,14362820694),(254,15503646784),(256,609135415000036175628993880199),(257,136905372786861),(263,1035927981128999046),(268,127005875388566),(269,277330306866150144393750085666),(270,4990037327840508726152518561939608),(272,109962371203209),(277,10589300325476649353238),(279,139104396017852),(283,96721149961151335404666904),(288,103366643671179),(292,1121496924475826326),(294,12953493537),(295,1121531563320606904),(304,138554573168781),(315,277328793864097631546246447120),(319,1121530462734835865),(321,968375087236817043),(323,102266796671155),(324,846779546498138282),(325,819738701105192983),(327,112443752373287389384835154),(330,114859759342597481028821024),(331,16107659447),(333,9334921798841533825192),(334,9187564043226247004313),(345,11437526291493953937430),(347,75564763641464438780125323),(348,864774697379110967),(349,7038605254280348607563309261258778),(350,1121499123901980838),(351,4381495708741934918596408827347078),(352,842274297670262931),(359,123617129618052973334986786),(363,9261305974176143990950),(365,11806208973589042167833),(370,122607627501736),(373,864770299332403231),(374,1139548161054572717),(375,2213875024315052974094),(389,614092615507828886501460099206),(396,616568496804060427642066960529),(397,340323245022710026786766466266583658594438),(398,1026926830463221913),(399,76171218979793293628604440),(400,8486511163792654278743),(401,74357129102932821740273806),(402,123155906691105),(403,131951596527640),(416,7084387480704966434846),(417,1062936379988254750),(419,842260001467932702),(430,7708107968795989421022639869624376),(443,616568497394383259598470086840),(444,14794739153262386675778),(449,132506722246861),(454,8486502173637977514081),(455,19647258430245742634549270),(457,1751943141101494282),(458,1040453574210543817),(461,1085494518957654185),(463,837769589873172507),(464,1080950779504238625),(467,16779067579),(468,7416487435122425118868),(469,74357535124988017478656210),(471,1121531562716274869),(474,616568497505045712391198146712),(476,9150296712869919252510),(480,708174244883314842724259782721),(481,1126029662973411467),(488,1013416031648391321),(492,14832722058),(493,137454121754794),(494,12618536822296612962326),(497,6346400617020588638344),(498,14832738491),(500,16442941589),(505,8892344075503443386521),(511,8276094665860160089353458796740640),(512,12987016787981637378080),(514,131956428898385),(515,864778000074915873),(518,126456052424872),(519,1085492869623087313),(521,132506654941329),(527,15369773279),(530,105563720261665),(532,139104395665577),(537,1139533316036698293),(539,16175046873),(540,1035950522056999080),(545,76171514199764864455123144),(546,9187564043225508806808),(558,16644964472),(567,122408203798455938494070850),(572,11585118278274758623261),(578,1139513522277163178),(581,2434136767347830231678982132613144),(583,1121521666105204940),(585,9335079445721964552407),(589,1026940026482163865),(591,1085497268072341674),(593,1121521666105114777),(594,86447346691911525467422751),(597,136902150979737),(599,15168430250),(600,1117015867454570648),(601,614086269754220192650973413528),(602,819754099772031030),(603,8302034753245068656694),(617,1139543209493881001),(620,2211030263823540322784191168659484),(625,16913268957),(626,12987016787981636993041),(634,27808651554922486080708630),(638,117570471175457090184601610),(639,68916999808164484594475158),(641,1121502422638174368),(643,124825907809688310046449686),(646,139103657795805),(647,86871284777103),(654,12282314921),(655,16577749207),(657,1008911879848075288),(658,1004420926685913241),(659,24832032869),(660,1008859097451470873),(663,626471715477224913887792136400),(665,4612231004565338030130),(666,309521583406471141105158324253),(669,14564114486),(671,29319845736440270149992480),(672,1126028015451226282),(676,102816619536519),(677,1121530462063755417),(679,299616551934913580619228512281),(681,37783396384898398025883670),(683,2454431560583041301546289728946210),(684,4543710409148386094868209466605594),(685,9150593972440189042721),(686,19647110820264355939172366),(687,13282160193960348811304),(689,1085494518957400233),(693,9150449851754554531870),(695,999887088878035089),(696,128102769434758),(697,623997044508981743849286828232),(698,1117020816129196200),(699,1117024664621220008),(702,137451504345269),(708,1126024165214027944),(710,819708464737247286),(711,124259780608138),(712,1639371844329504812),(718,1126012620341878954),(719,9335174030110903369933),(721,1121528812595183789),(722,9150449853955188408377),(723,12081004712),(728,36574175444400737622622240),(729,1562782060006268954),(730,37783101264017565484982304),(731,1107987775196700807),(733,135804854026378),(735,16644882552),(746,1693419986251063352),(748,12987052816778924777545),(749,224853081022474),(750,123324084749819052225364018),(754,36573400654127493898756127),(755,16643981425),(756,136355885252788),(757,138554908508340),(767,106115221414041),(771,16107618358),(772,9335174030106943537182),(773,1085492868750647441),(775,131957033476281),(780,9150666030035837517881),(793,111830250545357214578073655),(803,14351864145614343323654),(804,1666400589724663858),(805,14499438098204019736582),(806,14315123789751604543522),(807,14942159955973048975366),(808,15089733908562725388294),(809,15089887040847405711394),(810,37783396411922746716946464),(811,3449143),(812,3514655),(813,3547451),(814,227064385798226),(816,29319845736440270485192730),(817,1040455773703315625),(819,3514649),(820,3547417),(821,9335065932722649694272),(822,3416349),(823,3514653),(824,3547421),(825,309517654212945806846964482062),(828,130304208887976),(829,3547423),(830,15503646893),(831,14499591248083033849922),(832,3187043),(833,75264524628598619127906464),(834,9150670557827808288910),(835,10884029392041627942946),(836,75264709082506013191692441),(838,9261387045016817623193),(840,132506655047849),(841,139104865493165),(842,227808473316442479900456362010),(843,2892087),(845,1292586425543950368),(847,3547447),(848,3383611),(849,3416379),(852,135797739798606),(853,80273610948675),(858,3547457),(859,14647165200672710262850),(860,139104396042409),(861,842266599209697414),(862,33853944717761840547381292),(863,123158188392481),(864,1080944184179867760),(865,15052993570294320398402),(866,16174940333),(867,12618009843415447429145),(868,15436570762),(869,3383631),(870,106115490029721),(871,3383639),(873,29319845736440270485192726),(874,3514711),(876,15503655095),(877,3383643),(878,1292583126337929242),(880,3514715),(883,80273610948636),(887,3514721),(888,1116972981198831736),(890,37389040611228483354066910387989774470),(891,29319808829436374502596625),(894,117660294946902),(896,4612231004014038671389),(897,1819515829424324652),(899,12765556771658043711519),(900,4990037330259762480084607338872967),(901,3416435),(902,3449203),(906,12765556774406822780959),(907,1026919683100868776),(909,138546586230812),(910,139105000104162),(911,35062206468091818094813210),(914,11806208973589243494429),(915,16175046861),(917,37783396389389903025405981),(918,14020088509750865256508),(922,3383667),(926,4464634531228745654297),(932,102256661995547),(943,684627416971264024),(960,7859263322892843270280),(966,12618117935304398225478),(975,137454120689707),(991,9298280537012527620276),(993,837749804301860922),(995,864741160529649691),(996,16617114724944771795730637837180223498),(998,80273610948686),(999,1950161447351156768),(1000,623996741465752980959711903776),(1002,80273610948698),(1004,67706967152371988312326240),(1007,1022417731398590602),(1009,30831261152755906758393862),(1011,1135006073687965820),(1016,75264044999740253590356128),(1027,1013426478417903640),(1031,103372308125968546252390488),(1038,127008492937403),(1063,1884188),(1065,9150296712871999447073),(1066,309512515282083774287235506198),(1069,1107987775196676231),(1070,136355548954703),(1085,594245072359014471418192855062),(1089,1116991675178483832),(1091,76471679376105446244032636),(1098,105563720646689),(1099,125359158403281),(1100,3383583),(1101,2629919),(1102,8855405529915917942896),(1103,9150621011629736468569),(1104,9150666047626010296409),(1105,10551947470165694996502),(1106,137451907014829),(1107,3449209),(1108,1008889889078911009),(1109,106114214781081),(1110,27506309415020548453507086),(1111,36574286124865180886564896),(1112,963870386419859479),(1113,29319845736435318991872026),(1114,309517654397557380915957006361),(1115,2892091),(1116,240188175866964210011030683674),(1117,708177871660773686612589207584),(1118,8681480432176133911903036615426074),(1119,12550717582),(1120,1004403334365520010),(1121,131948912320605),(1122,86441553801713007995387935),(1123,1080969471201878075),(1124,871582331471090706600543387680),(1125,94018847850526),(1126,40877493286866794838342464823359701023),(1127,10551947470165694996494),(1128,86441775180659589822799886),(1129,12987471686730588627024),(1130,123705729663121),(1131,968374535870169230),(1132,11437526296992653131814),(1133,12483518599),(1134,11806461178467179749408),(1135,96718677800160054364004384),(1136,3772884740819176438776301409787930),(1137,16913318012),(1138,15436562490),(1139,16779149451),(1140,1013431976714698841),(1141,1139548161054187691),(1142,2629947),(1143,309514328670813196232205615135),(1144,76171477090079192823103640),(1145,139104396050640),(1146,127558852821175),(1147,1121523864993988761),(1148,1139548160853295306),(1149,16107421726),(1150,1013424278857834649),(1151,2028448957264014187371642338213922),(1152,1108013067185963177),(1153,137454457438423),(1154,968361891486441614),(1155,616568497062287809880083726488),(1156,8302003194510626160776),(1157,1139534415615557660),(1158,6715330995444975190070),(1159,1670904189352116284),(1160,2892097),(1161,1445708812874547232),(1162,1031448022679232632),(1163,76473450448213248302579872),(1164,309520072249192106574746091552),(1165,2892123),(1166,2842939),(1167,2580767),(1168,37783211917454912755327005),(1169,29319845686888028321480733),(1170,1134987379708313724),(1171,1008886590141939808),(1172,1139536065151606984),(1173,139101174341792),(1174,15503646890),(1175,36574286084320138514333728),(1176,1445686270402904086),(1177,1187979),(1178,1544767111539646486),(1179,16926990787607296603275286),(1180,125906967576609),(1181,3449175),(1182,1292580927314640918),(1183,138554572243023),(1184,864759854173741120),(1185,2547999),(1186,1292565532339650582),(1187,7896026205551691227270),(1188,819735405792378934),(1189,9224493565668645888173),(1190,104878779373510317423648799),(1191,10588976083897812246553),(1192,37781108803954885181751310),(1193,9150593984536427307062),(1194,29319845736440270485602383),(1195,3416445),(1196,9150593972441799458873),(1197,75264118773202451280060616),(1198,14315123807345938333762),(1199,16107700288),(1200,139105000005820),(1201,999887088878043275),(1202,8191196629828960985235),(1203,136904701427881),(1204,1004406083547447435),(1205,1008911880251097121),(1206,1532070),(1207,999886538786652299),(1208,15839346875),(1209,17833722122377505911652378),(1210,50478224155869445255217178),(1211,123314123386405015691821122),(1212,1414163272303042586),(1213,309512818472836928721450778650),(1214,3416411),(1215,1013428127618302105),(1216,105563720204321),(1217,68010231755542662560481310),(1218,9298280537558256320614),(1219,1558296054712688666),(1220,9187586568371209511065),(1221,15503450247),(1222,1855585855176376352),(1223,1139536065151049873),(1224,121508115685522),(1225,66801121396443998319747208),(1226,37781108803955435071840278),(1227,74962477717695242857513110),(1228,127005875323022),(1229,15436333086),(1230,72845455040332552609693752),(1231,27506272463000450896314394),(1232,136904835317790),(1233,1135012671764398234),(1234,15436611648),(1235,15436791894),(1236,4464634533428104454169),(1237,8191327264458348617875),(1238,9076798001594171072659),(1239,1117025214578606248),(1240,1666456668978987090),(1241,1035930179480633371),(1242,6383294109016499798150),(1243,136905708314808),(1244,16175014089),(1245,16913268829),(1246,137452511010989),(1247,9298240001319963861164),(1248,37783396384898949862441016),(1249,1080980472493310064),(1250,1116998273120780461),(1251,1711436585998450748),(1252,37783211994006760236449824),(1253,37783211921949166198521888),(1254,227808473500905415388657041430),(1255,3039543),(1256,1108001519159402643),(1257,1135011022429954220),(1258,3121529),(1259,15436283928),(1260,131956496654449),(1261,571983612040409045366091284506),(1262,15503646862),(1263,925724),(1264,3394610785512998912070),(1265,13872496542762679066649),(1266,1135043456143368222),(1267,76171514141193877023252652),(1268,227056936566834),(1269,12618392688416839622726),(1270,458065623187141105205698052118),(1271,455612715245090992391564951686),(1272,135797739929686),(1273,828762947891413043),(1274,74357793343315768850735133),(1275,1396148323836420118),(1276,1445687919737495574),(1277,37781330205429911982964758),(1278,1116976274834137143),(1279,19647258443765338347929626),(1280,139104597450940),(1281,1135013221453201577),(1282,1884387),(1283,4612231004014038630429),(1284,131953609793590),(1285,1359887),(1286,1085497267602423952),(1287,76472860120860096462061721),(1288,139104396001450),(1289,106114214789273),(1290,1532046),(1291,138554573078715),(1292,139104395952309),(1293,7084369466306188484638),(1294,1666385743700254775),(1295,13023964301730452537376),(1296,1121530463808970968),(1297,564567761230167837053526679699),(1298,1139548160517701813),(1299,12684992654),(1300,8191322748760469225625),(1301,12483174458),(1302,16174653579),(1303,14057504466034205032536),(1304,15839543483),(1305,1693488158186602552),(1306,1013416029702013078),(1307,138555109056590),(1308,13873036977466138828856),(1309,557140120736011962995505766540),(1310,1441254689458290720),(1311,1116998272919207993),(1312,74357424408490929508499599),(1313,74357424408490929508499590),(1314,864759852227338299),(1315,564567458592767445992035500180),(1316,1026944424662982860),(1317,609133602681357523196960751754),(1318,1121521666642092236),(1319,1116998273120706712),(1320,126456051654710),(1321,136904701624507),(1322,13872514559909296537625),(1323,309514329630169990502728065046),(1324,75264709168105197135397064),(1325,11141374091),(1326,86871620321313),(1327,9298240007366338158752),(1328,15168135341),(1329,12953493664),(1330,1855551773201891388),(1331,609135416402128351112214003857),(1332,9298280544712330510548),(1333,9076635854410903314567),(1334,1013431976446238880),(1335,74961702850856956909060248),(1336,1116998268757483551),(1337,125357279109280),(1338,1013431976714641568),(1339,1139543212178481356),(1340,1013429227599626264),(1341,119311374540934),(1342,1013412731167121555),(1343,1121531563521802409),(1344,9076798001593970139286),(1345,37783396411922746649837600),(1346,1107986125795041427),(1347,10551929440923711389721),(1348,102816619380883),(1349,616568497394396776992341328040),(1350,309504657042854804172140847118),(1351,8302034753246612430993),(1352,16617195862012337906097615151594356742),(1353,123708011643025),(1354,1292566082363932698),(1355,9187491980683735859360),(1356,75264709082526907604025494),(1357,16926990841650492131713038),(1358,11806479192865420607517),(1359,1163403),(1360,1004402783132737590),(1361,136905372786896),(1362,1121530463204991160),(1363,1026944424662892697),(1364,11141259399),(1365,86749319824808420141703193),(1366,8523422681736376803474),(1367,1126034609567867050),(1368,29319698112917294823981070),(1369,5071166969580030378195209380151449),(1370,10551803340134145040406),(1371,12952510521),(1372,1414224295265525810),(1373,871566008648087541979649007674),(1374,12765709902292852490266),(1375,29319845736440270149648410),(1376,900821639964467334),(1377,837757502292697223),(1378,999886538719543441),(1379,5866758253904959512718),(1380,26296202859679909463449626),(1381,16926990841650492131721238),(1382,9187564044323342696621),(1383,12282085511),(1384,12987052816778052313120),(1385,1107987775264055465),(1386,75264709168105747360973009),(1387,102816552272018),(1388,1080966172666748955),(1389,139104932995265),(1390,9150670527583990063197),(1391,62871669666249897151676554),(1392,1013416031648415897),(1393,1544764912113598486),(1394,74357424408491479600349384),(1395,12987485177736650776608),(1396,1008911880251703329),(1397,10551929453568162258970),(1398,9187514500331140169928),(1399,4612208486017445355549),(1400,8412584594056007712921),(1401,616563056637872164008528969873),(1402,137454457381023),(1403,1107989424464371878),(1404,9076843046387410714824),(1405,1013428677173059743),(1406,1080992019110232231),(1407,1711502556964552764),(1408,12765561280205473407007),(1409,137455665471710),(1410,1139516820744831129),(1411,16174915729),(1412,1085491220154286240),(1413,1302667),(1414,1697892797673570336),(1415,137454793015371),(1416,1121523865530884277),(1417,1013431976244936864),(1418,1085495066498539680),(1419,10551893412126692425745),(1420,16107651130),(1421,64475265903537215234865257122017591328),(1422,114860719424487787185266717),(1423,12617998490),(1424,17833722122367609568706582),(1425,9298285045013020385482),(1426,9224457531373464690855),(1427,11409776786),(1428,36573216146123571549315086),(1429,157787704016978),(1430,139104396001484),(1431,9187586566722344992982),(1432,137454457438391),(1433,1121528813870317752),(1434,1013428124329910414),(1435,32946106614362808659296262),(1436,139104932839607),(1437,106115422855328),(1438,9187564043226314358984),(1439,1013428676904345745),(1440,126456052400296),(1441,940909694565930950099722534969),(1442,12765709898993713274909),(1443,9335178530960275210428),(1444,9335178537559157080276),(1445,3039579),(1446,589406447310291187219198634242801198612497),(1447,128108608643214),(1448,12986944727638820380743),(1449,137455464013983),(1450,4612122917624928198735),(1451,9076770979996205572249),(1452,9335178537559157080281),(1453,11806353092076122865689),(1455,16510599355),(1456,16175169737),(1457,37783211944481459865616416),(1458,131951059656720),(1459,37222278495847171376844260680000602142),(1460,1589820702147141702),(1461,74962256293718163120111782),(1462,1013431975439179921),(1463,9224214310052061986962),(1464,3689583028863454478346),(1465,1117015867454570701),(1466,74357129089431368774181011),(1467,72846193360510996045889689),(1468,1040433231030558870),(1469,8892357587952868188320),(1470,1108007568553943241),(1471,9335137995816125079773),(1472,203426094538802),(1473,1040432681274564761),(1474,5050916748228279694518374927663136),(1475,3689583026114675408906),(1476,777456570030584208179836887080),(1477,126458870366287),(1478,999899733798363233),(1479,9076635854412245549202),(1480,74357461139831894129655943),(1481,1126002723394896011),(1482,1585386372356243488),(1483,5821668117791996939387748397580320),(1484,76473450448213248302481568),(1485,9076843046387410739414),(1486,9298280544712330551512),(1487,76171514199764864455123160),(1488,9298280544712934490313),(1489,1269899),(1490,76473450461725696653508768),(1491,9150296712868308394014),(1492,11806479192865622130720),(1493,11806479192865622065184),(1494,72846488535439419074994319),(1495,1139547609687875765),(1496,1135044011805515977),(1497,37783396371375504717447200),(1498,9187482970185811812533),(1499,138554908508349),(1500,139104932913374),(1501,1121523315305275561),(1502,139104932995241),(1503,68917073752780512433807513),(1504,16980558046),(1505,16617317561422626556905373725637033990),(1506,1860037229746470986),(1507,16175169617),(1508,5050916748228279694518374927654944),(1509,74961333740315296645193758),(1510,86441553675610017862246425),(1511,1121530462130856089),(1512,963853886832238615),(1513,1116992767508553756),(1514,9335169519364047798472),(1515,139104597450972),(1516,8486367051903113371681),(1517,1108007568553402503),(1518,37782510941183411804045382),(1519,36574286124867380446691360),(1520,15034196169),(1521,12549775387),(1522,10551929453568162258958),(1523,1085481872359006368),(1525,7896012694752607789190),(1526,1121530463137759433),(1527,12987052816778589241376),(1528,1121531561306947730),(1529,1670883296013762582),(1530,9335178537559492624589),(1531,1121523315305160857),(1532,1540281106246066198),(1533,1540281106246066246),(1534,37783396371375504784556064),(1535,8191178615430451511443),(1536,27808651550416138681237526),(1537,27808651527886044909617183),(1538,9335174032858675609781),(1539,114910240563337),(1540,5132068675008224475499102383931601),(1541,76473745596118427655340192),(1543,12765583798203610259485),(1544,968374535332282392),(1545,227808473500905415388657041433),(1546,1121531563320287401),(1548,623997044508896167758241661088),(1549,138554908549300),(1551,137455665397943),(1552,1035907084434268175),(1553,8191178615430451503246),(1554,12765561280206010277917),(1555,1121523865061097655),(1556,609136927448726911856063864970),(1557,11585393034690097168434),(1559,1116992773347090489),(1560,74960116147105199498666038),(1561,12550815898),(1563,309514329630138468605683433504),(1564,14020088505352482938909),(1565,1085459878837821574),(1566,1116992771535577142),(1567,4464548965583463874585),(1568,1126002723327918234),(1569,15436529718),(1570,10403037323),(1571,1666400589724794962),(1572,8302034746647998890038),(1573,37782289539703984942719001),(1574,29319808829438021958082586),(1575,1049465169229701254),(1576,16980517072),(1577,106115221414033),(1578,9187564043776204480729),(1579,136905372786893),(1580,15503540393),(1581,12953550881),(1582,1126003273486385299),(1583,29319808824933322819051542),(1584,869296444452053046),(1586,86871083065377),(1587,1666395640378646583),(1588,9335178533706638016542),(1589,1008893188150403102),(1590,1135012671898673324),(1591,1130521717258764434),(1592,67707778714526292569571424),(1593,98416425255046),(1594,63145347823020697107979014712485896223),(1595,127005942538390),(1596,80273879416966),(1597,968361341193633882),(1598,1396148323836420134),(1599,864774697849143329),(1600,9298028310144694452384),(1602,18136064262251954405949466),(1603,968376734960574611),(1604,13651113082135461191735),(1605,1139534413736353945),(1606,65289927305007554123473030),(1607,309514329630048393312789061646),(1608,9150666047630171045977),(1609,1445686270402904102),(1610,16443482301),(1611,9298167937122211668057),(1612,1121528813333258409),(1613,963870386017198219),(1614,9076626847212990881930),(1615,9187586566722344992934),(1616,9187564038826791084185),(1617,4611951761044053139481),(1618,102265185222683),(1619,126454441574433),(1620,1040455771220271273),(1621,837768498281513018),(1622,999887088878010503),(1624,9799024774),(1625,125356406571176),(1626,194071587733554),(1627,9298280541963484332243),(1628,833266547921461338),(1629,137451571470506),(1630,137451571470509),(1631,810742502202261534),(1633,9335178537559156818100),(1634,864790096045736000),(1635,1396217593270296598),(1636,99516473819279),(1637,4612231004015582208029),(1638,95118897176722),(1640,9076838540038198575238),(1641,1112514464568393866),(1642,4612208486017780899869),(1644,15235244201),(1645,8539466439748039542110470267093014),(1646,1121515066753458342),(1647,74357129084918423297974419),(1648,1139547061341700269),(1649,131956831862838),(1650,16980394157),(1651,1126002722790916238),(1652,16912228445),(1653,8264857502583775559738),(1654,1013397337601654926),(1656,136355616964781),(1657,74357424408490925481934982),(1658,1116976276981891161),(1659,137454390362285),(1660,134704335896755),(1661,9076631350813624942742),(1663,123157785321530),(1664,16980517096),(1665,128108541165738),(1666,13872514559909967618073),(1667,1135012665723953216),(1668,2535600817008393658009086796701713),(1669,7932924197847889428614),(1670,118209782366343),(1671,15168135306),(1672,139103724880087),(1673,83572547919905),(1674,1134986279055695888),(1675,9298172445126060310688),(1676,5030592243528309458705257524805780),(1677,1116998272918601785),(1678,9187564043223428407462),(1679,1108012517295931606),(1680,135255434240214),(1681,16913244361),(1682,12550873257),(1683,136902151053472),(1684,1026944424327389329),(1685,130307766091985),(1686,1237127),(1687,1139548160517415093),(1688,15435685916),(1689,136905372827879),(1690,137455128559789),(1693,8412728729588269785233),(1694,123159598211216),(1695,12987016787981905813536),(1698,1139547610761617589),(1699,128108608643242),(1700,1134993974026280990),(1701,136905372598441),(1702,1121523865061089449),(1703,8412728725739174199456),(1704,225324734408382979768907464733),(1709,122607896027302),(1710,15503679671),(1711,8892344075503443116185),(1712,1139536065151574169),(1713,1117015863091470423),(1714,716156463526002742),(1715,5829855740962542395422),(1717,131955691233424),(1718,1558295504688332826),(1719,1117015867252736089),(1720,963853889651286094),(1722,5050916748232006472816148891484312),(1723,621511189427015803494387097747),(1724,139101174431917),(1725,1360011),(1726,1135030262003638302),(1727,1950091627960090650),(1728,74357424422005027328680136),(1729,752188558744346758),(1730,1080950782188978209),(1731,8412584594056007590023),(1732,3615971714397513334806),(1733,15637749902),(1734,9664602128),(1735,8191196629278802469009),(1736,12550660235),(1737,74357498204473872100819033),(1738,9187586560124805365912),(1739,9076748446053338235030),(1740,1121531563320598712),(1741,1417358),(1742,118208171548817),(1743,106114214731921),(1744,1135030262003892257),(1745,37783211921949165929889821),(1746,29319808829440772549115933),(1747,86871082803233),(1748,1013430876934234265),(1749,1139535512979595432),(1750,1134986279256858705),(1751,79171347423260),(1752,16106864719),(1753,26599578080275080573018137),(1754,76473782561665268489609384),(1755,609135414889351201539526746259),(1756,14027415690),(1757,1966170),(1758,2048229),(1759,1974501),(1761,9150670557827808288935),(1762,1135044010798751913),(1763,864744459064320025),(1764,10403070091),(1765,87971601760395),(1766,1562817798295224380),(1767,76471679385112646035685406),(1768,8191178615430451511449),(1769,684613669787197518),(1770,9076626847212521013386),(1771,1135043453593067613),(1772,1008859099196514331),(1773,14020088512499241410589),(1774,609136323207223068872374845608),(1775,1026919682631073934),(1776,12618581870388051640342),(1777,9335174030110702010446),(1778,1540283),(1779,130881606417896453616132125),(1780,1035896640617848925),(1781,1417382),(1783,9150593984536695742522),(1784,1026926830597660840),(1786,132506722263211),(1787,9335169523759611076788),(1789,9335178537559492362413),(1790,37783396384898396348194841),(1791,124806650757288),(1792,9150666051479267631272),(1793,8412557571359201657000),(1794,1026919682631073959),(1796,138554908500148),(1797,1135039055613829232),(1798,136347831435357),(1800,9150548930945954291766),(1801,12987016787981905428497),(1802,12953518113),(1803,29319808824933324362612761),(1804,7969808679346279465096),(1805,609135416291474911569611686038),(1806,1126002723126591549),(1807,12618117932005862875158),(1808,9224218816401475289258),(1810,1121531561172869304),(1812,1288112508703596570),(1816,127005942538418),(1817,69823878640316744065187990),(1818,12987642814168969183264),(1819,15503679657),(1820,123708011520153),(1821,9076838540038198714502),(1822,1121521114201645228),(1823,10201473048),(1824,810742502202212376),(1825,1004403333560213654),(1826,1126003273486409875),(1827,1026919682631098536),(1828,98967590600782),(1829,9076635854963142344851),(1830,3959676955),(1833,91269264130182),(1834,1008905284121591904),(1835,3039519),(1836,83572548182049),(1838,11584825526706189361181),(1840,1359915),(1841,352295),(1844,1035930177266040893),(1845,810742502202146832),(1846,554653358258664498971074289696),(1848,12617964804669589348383),(1849,106115489849489),(1850,1116958684795772945),(1851,11585897383967863488556),(1852,968367938397724810),(1853,1121523315305357481),(1855,136905708314840),(1856,12550742161),(1857,1121498023584800846),(1858,1666395639909113906),(1859,11409809553),(1860,2398324455051618361358),(1861,1116958680366063631),(1862,122607896027271),(1863,1013416029702013070),(1864,10603683867),(1865,123315045737123898500644930),(1866,14027415695),(1867,1324114368224616471),(1869,999887088878043281),(1870,16779067531),(1872,1670868451063119914),(1873,1121530463808970936),(1874,9187586568371209437337),(1875,106394770402072395923513376),(1876,26297162157928485549760526),(1878,12765583798204147130397),(1879,1135011022429954190),(1880,19647258443769187041280026),(1881,188022327369750),(1882,12986944727088460570656),(1884,94912114091322507130232882),(1885,1445688469694644279),(1886,2398346977999235506208),(1888,1950091627960131610),(1889,1589803657770491930),(1890,11806208971389213605905),(1892,138543700123709),(1893,824252750724522122),(1894,1121528813870096557),(1896,12765709898994048819229),(1897,9187518994583374397504),(1898,12987052816778924843040),(1899,9187527987483609186358),(1902,16510656726),(1903,131956428505167),(1905,106394770402076797124223008),(1906,37782510941183411803652118),(1907,12550774926),(1908,837753097937174561),(1909,648571678695759951),(1911,9335174020214291865753),(1912,136904567415000),(1913,29319808829440772280672285),(1915,139104395853997),(1917,8707890146113576337576),(1918,16980516945),(1919,9076626847211648532614),(1920,68916999794653686249390248),(1921,139103590678751),(1922,8228094636420958159018),(1924,1135009369000501275),(1925,74054676273596627942580374),(1926,1135039055009423421),(1927,131948911779867),(1928,10551893412126692392977),(1930,1414234190803034138),(1931,1121528814003601498),(1932,5234974747),(1934,206716307021912),(1935,9335137991967498387600),(1936,231454983077938),(1937,963870381855465495),(1938,9187500967539139477657),(1939,15237402448290388369422),(1940,76472970810329540158881946),(1942,9187564038827596390553),(1943,4381495706021261492624337325392006),(1944,8523413698179507732623),(1945,79171347292193),(1947,8154420235271450837128),(1948,1026943322667974824),(1950,98967590600732),(1951,1080962878159519856),(1952,123158187851809),(1953,13651032017342168522807),(1954,37783396389387154447810586),(1955,1945623766286172220),(1956,2213875032013177929754),(1958,1670852505929695246),(1959,837722860897443871),(1960,8523224525001234464906),(1961,1139535513248047272),(1962,131953878229050),(1963,869297544567718041),(1964,106115221364881),(1965,1080944184179867727),(1966,16107962464),(1967,16913399932),(1968,42041906585667374903234593635350020248),(1969,8855446079355061403737),(1970,29319808829440770737152022),(1971,98967590600794),(1972,1116976276981882958),(1973,9150422813660022513722),(1974,106394622395774242019573792),(1975,1139547609419407541),(1976,137452980904106),(1977,6641602578040524382241),(1978,1139516820207952017),(1981,138544975421518),(1985,1126032411551178922),(1989,131953476337832),(1990,53331548708889),(1991,83569393909793),(1992,1080947480969617441),(1993,1080947479962837025),(1996,27506309415035391927640086),(1997,124809469452471),(1998,1288131750157082646),(1999,1540348726412509251),(2000,8855401009271242760281),(2001,963853889651286044),(2002,8302034753247350628511),(2003,8191178615430451437703),(2004,940939013525957914071663075357),(2006,79171347521552),(2008,29319808829438023770046493),(2009,76473782548159417678536892),(2010,139103724880055),(2011,6862873421734660751393),(2012,15436873824),(2014,8855279415932480438384),(2015,9150548933144977547322),(2016,869297544030838929),(2017,138546787082267),(2018,102262970753082),(2019,67708037117566510790017174),(2020,10551947454772330766350),(2021,75566202654122729014509707),(2022,9150454359204419666040),(2025,188030850195478),(2026,74357461329000122922926248),(2027,126450682781723),(2028,4503214924862473048370571058618457),(2030,96723363809152954792280096),(2031,8265105217604838694970),(2032,1966310),(2033,15033311328),(2035,9150427321111833264248),(2038,1884250),(2039,11409694859),(2040,12765561280206010277919),(2041,27808651527885493341773846),(2043,105563720712225),(2044,1135012667535400991),(2045,27808651491856696322809870),(2047,15435776079),(2048,1121514516997619865),(2049,131947905630289),(2050,8302034751047320739985),(2052,864777999538044961),(2053,123158188507169),(2054,16980517065),(2057,864795044787617961),(2058,648567828726947869),(2059,1292565532004139034),(2062,10551947467966604615705),(2063,15503335559),(2065,96723289783473781921480736),(2067,10551893430268634284049),(2068,131954280882240),(2070,72846082666532452210057249),(2071,1080987063387955233),(2073,7932924208294927843466),(2076,1121528814205935839),(2077,11621863147636018077725),(2079,1121521664494346412),(2081,1139537714217672891),(2083,309512515282083774287235506190),(2084,11806956639297712128032),(2087,64986552030363692074877062),(2088,963857191877664907),(2089,4564091871487704361947860422541448),(2091,1950076232918024206),(2093,68917073743773313178738833),(2094,8191223650876633850006),(2098,127008761233591),(2099,7932964730244871307328),(2101,8265145765399077544083),(2102,26297162157915291007500302),(2103,26296313544650700127199261),(2106,9335137963375833579550),(2107,1878051078231638042),(2108,9187564043226314383574),(2109,125356406538382),(2111,9187505471138766872729),(2112,7084369463005371957271),(2114,1414190210337841178),(2115,9335178537559492665549),(2116,9335079445721628532881),(2117,9335137994166656278689),(2118,27506087995559712257204238),(2119,1139547611097522349),(2121,96722330575308745335046176),(2122,711622073679855645),(2124,137454793015505),(2125,619045284351858229449672007850),(2127,122607896027305),(2128,74357498235999070566269073),(2129,9076843046387410714833),(2130,42885315829791),(2132,75564985011399973263483050)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457753 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c04397cb5f0ec5 0x17cc274803f0ec2 0x28fa5aec77b13ae 0x1d946d182cb0db2) (w 0x13440c485d316ba 0x2d763bd89d70ef2 0x1d625f4c2791c61 0x69455a4b5d96ba)) (q (w 0x1d8433d81fd1822 0x31c6ed87010e66 0x1cbe19d872e956b 0x118c55a881d0ec5) (w 0x2d745bd843d0eb2 0x275c2f984e90ef2 0x1cdc3b9840f14f2 0x2ad63bd831f082a))) (q (q (w 0x13445a6872f1e8d 0x275c3b485f30eb2 0x1dec18f84150e6e 0x31c2748a790a26) (w 0x32dc16585d11532 0x2ad45998a21173e 0x275c2f984e90ee6 0x13a4688876d14f2)) (q (w 0x2ea218fc15f13ae 0x1432397c3371686 0x13a426f8a79819e 0x13a45be841a956b) (w 0x3ae21efc3df0bde 0x2d0e13e869f0cb6 0x2d363b98a6f1731 0x1866958b4f00c1)))) (q (q (q (w 0x1860308df515f1 0x241e23589071ac5 0x25724bdc4c912f5 0x148a5aec4c5098e) (w 0x37240c14b7b86b2 0x1d7e03d875f00ee 0x3fc5bec07f0309 0x6240cb875f1733)) (q (w 0x3a2c3aa475f8ede 0xd9c11e8e20981b 0xd261a4861d007e 0x312608c2310909) (w 0x3643fd40c581e2 0x11f44344c178eee 0x115c22c84230eda 0x13947d684f688af))) (q (q (w 0x1dbc06c8de089cb 0x13dc27288c2983b 0x139636a86ef183a 0x21cc60b88c310f5) (w 0x39fc2218d8090f7 0x7c01d44438bde 0x7e23081310752 0x118a1d4c0d1063d)) (q (w 0x12a451d4c2d99f2 0x2a5a51dc3191a52 0x8ac0b44a9789d2 0x17045b08b46986b) (w 0x320e2cb903898c7 0x1a560a1833b0d29 0x2dda657c4151611 0x3d347a14b778386))))) (q (q (q (q (w 0x1182660c0e50296 0x2f42230c4650c86 0x2fe402043a98752 0x1b5a232c46b092a) (w 0x14f42e24bd19d82 0x26f44738a311b72 0x97c13385a9111e 0x31422e2c84b0656)) (q (w 0x9da04dc09b1b72 0x1344146862904a2 0x85c04d889306ae 0x255c356902306c2) (w 0x47c19786751132 0x1b46f2816b10d2 0x29c42f3888f04d6 0x21c3f088811052))) (q (q (w 0x1ee43cc823d0c3e 0x3a047e6409b826e 0x220a04dc09b1bca 0x8f462085bf0b8a) (w 0x8f42df8c590c3e 0x17142878b268b8b 0x20c7f345e7847a 0x15c04d85e6999f)) (q (w 0x113a04dc5c5199e 0x3046208aaf0166 0x179e38088288183 0x26940fe8aa30fd6) (w 0x207c20a898f1056 0x402c7fb88951272 0x206a49cc95f0f0e 0x28c69d4aafa14a)))) (q (q (q (w 0x8fc4604ccf9abe 0x33be11a84ae99af 0x229267cc16500f1 0x349c7024cfd8c82) (w 0x1152695c26d038a 0x178c7524d3788d6 0x320c1724d3985f6 0x35ac79686431a72)) (q (w 0x3bc42074c838a0a 0x1642b94d398a0a 0x190c2828d391c4a 0x6c09a4d419906) (w 0x2fdc2f582ab025e 0x190c7528e251a82 0x320c284850500b2 0x1c1058dea8037))) (q (q (w 0x6c18182fb1de2 0x8cc1e14d418a0a 0x2146cd42338c82 0x35042758cb30466) (w 0x2ec469c841b07c2 0x141477880590c86 0x6c18182fb1906 0x2ec469c85728037)) (q (w 0x1643218c830036 0x10547f0401b8a0a 0x22c6cd42338036 0x1fec1d089368787) (w 0x23ec2d48051104e 0x251c0fb8c73065a 0x8d46968deb1266 0x37fc1e1812d018e)))))) (q (q (q (q (q (w 0x190c320860d2146 0x105405f850909d6 0x14141198bf70036 0xbd418082fb0596) (w 0x24e440043e189d2 0x341e1812c8ae7 0xf842278431015e 0x6c77885090a02)) (q (w 0xbec282823317ee 0x24cc6dc40af89d2 0x37aa1e1c6410b12 0x184417283c30a7a) (w 0xbec1c380af089a 0x102c2088ef10c86 0x14141198bf70036 0x2fdc6cd82e4815f))) (q (q (w 0x113409a808b0466 0x190c75280590bd6 0x142400d80af0a0a 0x22c2f18d288117) (w 0x3bc432180af1d4a 0x209a00dc01b0a0a 0x190c7ea408b8782 0x8d42ce40af89d2)) (q (w 0x296420d83d7015e 0x29a42f582271a72 0x2ec42828ef10c82 0x40e2119c0590c86) (w 0x190408f43c195aa 0xc121e1c2331ad6 0x13a42758643043a 0xf5e6bd81e2843b)))) (q (q (q (w 0x266c44c80510171 0x269400e835f0d5a 0x1641cc802d00da 0x1a4427481fb09d6) (w 0x29740ab80b707ae 0x3824226810d050e 0x87c1128a7f1a9a 0x35ac1e1821d044e)) (q (w 0x3bc427584e90466 0x2ec4165801b0a0a 0x3494016c0590c86 0x99c15b80848173) (w 0x13ac320854904d6 0x2e4182821d0462 0x6c2828ef1005a 0x2e612b836a805b))) (q (q (w 0x1fbc4028ca30f15 0x4363d4884d0ed2 0xb469383c305c9 0x3a54695402d8a12) (w 0x3bc42848641137a 0x3a5403341578a0a 0x55c1b540679b72 0x55e2848d2705ca)) (q (w 0x1624119c67d1409 0x19040f4830500ce 0x55c016801b0a12 0x190c8508a0480cf) (w 0x89c10f812709d2 0x102c0ab8067043a 0x19045d8802d082a 0x141477880590c86))))) (q (q (q (q (w 0x312c3cb402d8036 0x22443bb88670ff6 0x10742d480678f6e 0x105405f8d29089e) (w 0xa8c778850100b2 0xa94275801b05d2 0x204a093c505005a 0x22444138867208e)) (q (w 0x9b403685a90f6e 0x26fc7b8853d047a 0x2fc20d8a5914ba 0x7bc16580590c82) (w 0xec4275801b05f2 0x190c01682a50c22 0xa941e081270a0a 0xb62828643005a))) (q (q (w 0x141430b85b92071 0x2bf2093c02d0c86 0x185c71282bd0412 0x49c3218505005a) (w 0x16453089be82af 0x26f4782421d824e 0x22fc11e82e51d2a 0x15a429e864100ca)) (q (w 0x185c0ab821d140a 0x190c282802d0c2a 0xb7c12881e082af 0xd7c312836105b6) (w 0xcdc4ab86ad099e 0x108c33a889902aa 0x2b6440980d3032a 0x1ddc43387dd0116)))) (q (q (q (w 0x16a447d8891104e 0x164274815703f6 0x18542e8801b09d6 0x2fc3218505005a) (w 0xb4284836d024e 0x1cec0ca87368037 0x6ac0cc875a805b 0x38c430c402d805a)) (q (w 0x411c13c8fe10596 0x224456c8813151a 0x2d9403881990b52 0x16400d80bf1b62) (w 0x13ac47d80bf2052 0x49e20f840e8117 0xfc4836408b8116 0x146c0388cc082af))) (q (q (w 0x219c40987530ff6 0x7ec32085a92132 0x297c05f803f09d2 0x164284808b024e) (w 0x22e275812711f6 0x1e8c2118ccb0ef9 0x1643dc87bb0f5a 0x13a40fd801b09d6)) (q (w 0x1c40ab8d6c824f 0x1e0c39c894d01ca 0x666211814b1996 0x3034072827d12a1) (w 0x6c0cc87fd0f32 0x66609384e903f6 0x6ae2118ccb0f15 0x7ec00d81991096))))))) (q (q (q (q (q (q (w 0x25443c7419989d2 0x1fcc791807104fa 0x13a40cc883f0e96 0x146c66d4199824e) (w 0x19dc211827d1982 0x3c24072807102de 0x1ffc426875710d6 0x7ec02c819911c6)) (q (w 0x23820ccc12709d2 0x1443c28fc5031a 0x13ac40b88090e82 0x49c02c84e903f6) (w 0x31c0318f9c843b 0x7f419b80dd13b6 0xfc1c083850a02 0x874093814b0332))) (q (q (w 0x35ac27481fb0846 0x1e5206ec4eb0116 0x6c06e85bf1996 0x7ec21185ab043a) (w 0x398417740dd89d2 0x219403883370412 0x3743a5881f05d6 0x66401f81270b56)) (q (w 0x6ac0fd40dd843a 0x20fc00d884b09d2 0x3cba06ec21d01ba 0x1dec2db80c305ce) (w 0x47c21182e51652 0x1d5c43580710d22 0x3744718893109a 0x190c320821d0332)))) (q (q (q (w 0x6c284850500b2 0x35ac1be84e903f6 0x1ce2045c1270116 0x1d0c68a84231242) (w 0x1d5c3a5873b14e6 0x13ac02c87550e9e 0x104045801b0a12 0x2c9c62040c389d2)) (q (w 0x141428086410182 0xd5c65d40c1847a 0x103c539811f0182 0x3b7428480590c82) (w 0x37611e84e90c86 0x1c4433d8fc90f2d 0x285c28d8e0b0b92 0x164061808b01ba))) (q (q (w 0x108c2d480c300e2 0x377a061c4e90082 0x1a44207811f0182 0x30c445888f0136) (w 0x190476e85a90b56 0x22c00d84e90c86 0x26f411c82888187 0x3d9a093c64103de)) (q (w 0x103c08f86910182 0x16a42d5886710ca 0x30c43184e90c82 0x37447d40c18116) (w 0x306060808b09d6 0x2854356806d1e4d 0x402468d881b2046 0x1424320823d14e6))))) (q (q (q (q (w 0x13a4020808b0036 0x21143f784eb0f52 0xbc484f40c18182 0x66621189208187) (w 0x26920d5c9df0f2d 0x37414b421d83fa 0x2632045c0c10116 0x105447d40dd9132)) (q (w 0x26fa15bc4eb0116 0x22c20a805919de 0x52c19b831285d7 0x1b845a2879686c3) (w 0x382c21185c90e1e 0x21644338891111e 0xadc175851b0b52 0x6c0458415017e))) (q (q (w 0x238a00dc05909d2 0x3f841978337045e 0x9f41668b888117 0x1a6c78842b7842e) (w 0x3dec5ef42eb8806 0x359c3dc4385946e 0x144c06085188733 0x37fc295854c8183)) (q (w 0x202a1d8c6430e2e 0x1a8437783111d4e 0x741af86ad0d66 0x2bd427581fb1152) (w 0xf0611686410a1e 0x30b21e1c8c71025 0x152c80080fb093a 0xf5e32082f50be2)))) (q (q (q (w 0x61a1f0c4ed08cd 0xac637441f8106 0x1427686450646 0x343a015c083020a) (w 0xae001802b0a3e 0xc8e11e8151164d 0x31044528cd91bfd 0xc8e11e861f0646)) (q (w 0x10c61918d911a1d 0xac0a881dd1a1d 0xab456b844f82a6 0x34d45088c6c8a03) (w 0x10c440e8a051fc2 0x113c1968c5d09da 0x1caa218c23d0a02 0x187c218450185aa))) (q (q (w 0x141668589488863 0x2a24013861f16a5 0x113c01584310a0a 0x2c743c3402b9b22) (w 0x1bac32d86db12ae 0x208427b86f30dd2 0x13b4231846b1282 0x113e01588010be6)) (q (w 0x113c24a85e70f0d 0xac400882b08c6 0x11e2227c4ed0be6 0x9f43c38505a076) (w 0x20ac4a0844f083a 0x419c40f802b1002 0x209c57f8ea2889f 0x20a42d482cb0e52)))))) (q (q (q (q (q (w 0x11e43808c850d42 0x207c3c389410676 0x13b44b781371036 0x1426015880104fa) (w 0x20ac3c38479103d 0x1a64351802b1002 0x9f428480c7056a 0x7dc01588011056)) (q (w 0x258a15ac44f14b6 0x2e8c74d444f9746 0x3ab443082b68a13 0x13b424e8463083a) (w 0x220415b452b8be6 0x1b6c1af82d50a56 0x1bcc37486b50cb6 0x1526556826a8a57))) (q (q (w 0x2b9216bc20905ad 0x153631f864112b6 0x162663e8ab70621 0x132c7d8811b09f1) (w 0x1f8443a88290f32 0x3b5208dc8151102 0x1676265847516d2 0x50c19a84cb1171)) (q (w 0x1a6e0e183a88bcf 0x2dca395c94f150d 0x8142a8473789be 0x12545ea4205872e) (w 0x1cfa1cbc38106f6 0x6dc51f48a9931e 0x136431248b9837a 0x9b226cc5d3138e)))) (q (q (q (w 0x24de0ff88e180fe 0x24a43c181a30fe9 0x68c3c149398fee 0x1e8429d8b3e9283) (w 0x1e0c0cf818b0e7e 0x1d8449c89410fea 0x3dd46308c529273 0x1fbc6af8a089283)) (q (w 0x69c3fa80331252 0x6243fb89410e7e 0x22a43fa40339272 0x1fdc0d481a51153) (w 0x6440c688a8928f 0xcc3d048a98fee 0x24e44a387eb1152 0x25043d040338f06))) (q (q (w 0x1e0c4a388a90fd6 0x1fd429d90889153 0x1e0c0c581a30f42 0x22a645487610fee) (w 0x1e843fa853b1b51 0x67c0c681a70ec2 0xcc454873f0f06 0x22a629d8afa8067)) (q (w 0x1cfc205853b0a31 0x62445487a1031a 0x7146ef49398f06 0x25066cf807f14c6) (w 0x3184034807f0121 0x1cfc0c887a118a6 0x1fd40d18761034e 0x1a60c487831272))))) (q (q (q (q (w 0x1cfc034860b0c0d 0xe0449c87f5034e 0x3a1a034c7830fee 0xdb47398c6104ae) (w 0x13ac25b49398312 0x1d840d187f50312 0x36a225bc7831272 0x69c3b087f5154e)) (q (w 0x1fdc25b873f033e 0x34ea25bc0690f06 0x1fd439f905b0036 0x62c0c8818d0ec2) (w 0x1fdc03484b70f42 0xcc27140698f06 0x105450444b780d2 0x22a645484b689c7))) (q (q (w 0x2c4a49cc4150c0d 0x1a401984e709c6 0x62445484b709d6 0x31146b248a98fde) (w 0x1cfc0cf876119da 0x1e0c25b8e8f1152 0x12dc2758c48928f 0x3c4486494f8312)) (q (w 0xcc68b8f3701d6 0x251c2758e39180e 0x1d843fb894f112e 0x12dc454873f033e) (w 0x1a60c4878300d2 0x225e0c689390e7d 0x1fec7ac86c515e1 0x225c6cf87ef0b52)))) (q (q (q (w 0x1d840c6873f0fee 0x1e843c184b70316 0x138c28b406980d2 0x1e8427587ef0a76) (w 0x69439f8189031e 0x1a43f581a90fea 0x112c52340698f06 0x3a1c80544b78702)) (q (w 0xd346fb44e38d7e 0x14e432246c583de 0x95c6808ce10b06 0x14e62d0861b1bf6) (w 0x1646fd825709c5 0x62449585390c82 0x14e626f838689c7 0x160e2d08acd0b79))) (q (q (w 0x20043c281a91015 0x138c15685828fef 0x138c0f8822e89c7 0xc240e18fb289c7) (w 0x7a40f7863b1af2 0xd444958adb0b42 0xe1c393863c8b07 0x2d840f881ef0bd2)) (q (w 0x41bc3cc47278b42 0x1eb244bc7b9102a 0x156456484750cc2 0x22a6156827d1d22) (w 0x202c7ef8ef30f45 0xab402087851012 0x2b2484a877c921b 0x9f474888a90ab2)))))))) (q (q (q (q (q (q (q (w 0xab40208897121a 0x18f421e87268ab3 0x4942ac899708c6 0xc240e18129036a) (w 0x18fc30e8d790596 0xd4449585830c82 0x7a40f782ad15b6 0x3ec2092c4e30b42)) (q (w 0x34d2094c42308ea 0x207a2acca050c36 0x13e440545838f8e 0x174431a84c316fe) (w 0x1acc45386ef0c02 0x1694400835f0d62 0x18d62de8555102a 0x13e431ecdd910bd))) (q (q (w 0x1acc35086ef12f2 0x50c76147278d5a 0x424c40f878709f2 0x21a23e3c72706be) (w 0x2f4c16a88978286 0x1bcc32d89790b06 0xab43e3895909f2 0xfec31a84c316fe)) (q (w 0x1b146fd832f1dee 0x49430d8559211e 0xab40f885a109c6 0x22a658686008f8f) (w 0x24e668d884b1036 0x16f412b80590a81 0x16842ac908f1bf6 0x146c79045418c36)))) (q (q (q (w 0x3a444bc8b2d0d4a 0x9f412b8d3d1d0e 0xcbc77b83fb0c6a 0x138c09286c51bf6) (w 0x2fd42d08b4903e2 0x17441568559211e 0x150430d87c705da 0x138e16a88a8824b)) (q (w 0x3cda2a0c8970f31 0x1566225812f1582 0xb4c05d83930cbd 0x114149809d0842) (w 0x309425f8725079a 0x1b84356816302c2 0xc4c35386a10cde 0x11613e8143066a))) (q (q (w 0x2761588e97055d 0x2ee17b82fd0015 0x5865ec85ab12d5 0x1e3c3c285e50f31) (w 0x1d8c27a876c8527 0x302c23582930316 0x29740c48411200a 0xfc01983a900b2)) (q (w 0x3fdc1a4803100f2 0x1e4261892902ca 0x62c3c9429382ca 0x34a46a743938ee6) (w 0x137426f83930526 0x5940c48a5d00f2 0xa4e7db880a80f3 0x14a21c9c0ff18e1))))) (q (q (q (q (w 0x371c41043cd835e 0x20921e6c523079a 0x14a640d85ab1f6a 0x25f41588be30979) (w 0x1b5c36888010d3e 0x420451f83dd09ea 0xc421185290066 0x2cfc2358a4d1492)) (q (w 0x19ac40f819f0e86 0x130c41187870eca 0xf3426f80591fee 0x24e03f80928a53) (w 0x16863b981a10f25 0xedc69481890125 0xf347fb85a12112 0x14a42d089291a26))) (q (q (w 0x24a294c3cd09ba 0x24a48448d29076e 0xede26e81890127 0x364609811d09e9) (w 0x18ac1b545a18286 0x16428685f30c8a 0xa6c65585a10062 0x7cc0f687730f26)) (q (w 0xfc01984c30312 0xede1db85291eea 0x6241db88630125 0x67c3b6409389ba) (w 0x1d021dbc74b0f1e 0xcc01883490b42 0x24a453c819f007e 0x14a4261819f0e9e)))) (q (q (q (w 0x18d61db84df00b2 0x18d448587931569 0x18c42b38aa48cbf 0xb2c16c83690f32) (w 0x11ac2e88bec8c63 0x387c5fc8e850f32 0x1a7434c86d50e16 0x9f4286863113ee)) (q (w 0xc41a480d90f0a 0x62431a890b0cbe 0xedc294803f0066 0x2d340af40938126) (w 0x1dcc18f88070fe2 0x137402c81890126 0x16843d1409389be 0x10446a780310692))) (q (q (w 0x1d6c3d68a5d0efa 0x137c04980a30f66 0xcc03c84c30312 0xdaa049c529007e) (w 0x18c60c483b7869e 0x18d627681891731 0x3dcc047822518a5 0x1dc0c180530c62)) (q (w 0x13b403d86350dce 0x14e0d18f750312 0x1a7c4fb82cb18a5 0x3643c28bf90dae) (w 0x14c01883491f46 0xfc01981a30f1e 0x14a403c809318d6 0x202c2d0885e80a7)))))) (q (q (q (q (q (w 0xcc26180310692 0x14c3c88529007e 0xe4c5be407b8126 0x13b428484ed011f) (w 0x31ac0c4805300f6 0x1d7a029c0790126 0x196c78a407b89da 0x30940a186e306d6)) (q (w 0xd243b1876d0846 0x14c3ac807b0062 0xfc01984c30312 0x14a403c809318d6) (w 0x1dbc0cf879080a7 0x14c03cce590e9a 0xbdc3ec40538126 0x6241b6862105fa))) (q (q (w 0x69c79e409380a6 0xd3c50982259cd6 0x14c0c4836906a2 0x1d021c9c6bf0126) (w 0x892284c785034e 0xe4c17e82f71256 0x14c0c486bf0126 0x17cc21180308127)) (q (w 0x14343708645184a 0x9f40a183130d4e 0x18ac7b38f3d1956 0x130c1b588ab065e) (w 0xcc645892b00b2 0x6240298093007e 0x624310892b110e 0x54c5c9439380a6)))) (q (q (q (w 0x23f406281e282a7 0x13740c481ed0a72 0x39ac0d28f3c83c7 0x414c0c04529998a) (w 0x296c0f1862b81d6 0x129c01c80a5043e 0x62429481ed0a72 0x24c26e805900a6)) (q (w 0x332454f40398726 0x3c407581e383ce 0x129c47e83b31c32 0xe426e81f30a72) (w 0xe60c480530126 0x79e0f7862b03c9 0x79a062c0050189 0x23f41d980c50192))) (q (q (w 0x7bc0f88539094e 0x16402981890072 0x24aa01cc09309ba 0x31601c88950312) (w 0x32fc7b385e51955 0x264c18082f71106 0x329c06780310692 0x164261837f0766)) (q (w 0x14c0c48a0f09be 0xe444a803f0066 0x316049850b018a 0x24a4051818d0e9d) (w 0x3145df40c99216 0xe444a80c906fe 0x14c049805909be 0x10542d489c28073))))) (q (q (q (q (w 0xc424b8517108a 0x218c14d8cab0bca 0x263c0f981f1122a 0x137c26e84c3141e) (w 0x19ac01f80330312 0x14c5b6890b031e 0x1645b680a300b2 0x373a019c03900a6)) (q (w 0x24e1b5892b1426 0x3163aa81a50f31 0x2ea2064c3e9025d 0x362c6ef40cf8596) (w 0xe045a385ea83cf 0x13ac3208b33082e 0x9220f6c6430c2a 0x2b1a0f8c0f31e16))) (q (q (w 0x292064c1b30192 0x29622681230556 0x19e462781ed0121 0x289c135826d04b2) (w 0x185c6c589b71bbe 0x4d401b80f103e2 0x185403f80c9014a 0x160201bc1b30c86)) (q (w 0x26fc048805504c2 0x2ccc29e807f0c82 0x9b43218617189e 0x3c401b81ef180a) (w 0x1fc30a81f10192 0x391a01bc6430366 0x20b400b40558172 0x21ec2d4883f0f96)))) (q (q (q (w 0x3e842d48d708123 0x3d74048c0410122 0x13b401f8531014b 0x13ac4dd81b50312) (w 0x2e617c85ed1b32 0x3262f0834f1ec1 0x19042f682f90172 0x2e60da84eb09da)) (q (w 0x184c17685691f15 0x19e41354123876a 0xd9417f8637026b 0x98a091cadb0246) (w 0x2be41f38dff046a 0x7b65f0862d09c2 0xbfc0f681350c75 0x48c2ef83650c1a))) (q (q (w 0x7b63178366826b 0x18ec1a88f531bb9 0x7b6321864103da 0x39b428d870f18cd) (w 0x11ac29d8b9b09ca 0xfc0208e7b0ad2 0x32541b341f1880a 0x174409a81f103da)) (q (w 0x190405c8adb0246 0x6d40dc81890c86 0xd242758f0302f2 0x1524136412389da) (w 0x17a421f844d016e 0x3c0c0bb817302f2 0xd2414384eb0246 0x23ac6ef4135807e))))))) (q (q (q (q (q (q (w 0x1904136826b03fe 0x13ac7818179026a 0x20fc6d28840826b 0x21ec58c85a90f16) (w 0xfc020822f02ef 0x35bc1a48f030312 0xd3c0da84ed09d6 0x3422091c123026a)) (q (w 0x202c3a087630ba6 0x205440b8785100a 0x1bbc7538c1c826b 0x1a9c2c441ed8daa) (w 0x4d413e81ed0d3a 0x1e0a0f6c03f0082 0x1fcc55087f51f62 0x8b40f687e903e3))) (q (q (w 0x13ac136826b03ee 0x6e40c484ed007e 0x5e450a8179036a 0x371483d41ed8246) (w 0x190c0f680b91b2a 0x5e40da84eb09da 0x2e483d41238246 0x11ac6b78ef11cf6)) (q (w 0x5e40da84ed0246 0x26ec05240b989d6 0x37141018a8a814b 0x23c471b83088247) (w 0x7b601f836d14c6 0xebc1b542598172 0x2942b0812304c3 0x190c6ca803f0a62)))) (q (q (q (w 0x13ac05c84ed04b2 0x3ce203cc4eb00f2 0x29605c8dc50a06 0x21d4091c5d30e79) (w 0x16844058fc1014a 0x1e4443b876f0846 0x13b4020886f10be 0x1a403c84eb1376)) (q (w 0x3b347c94259807e 0x37145318f731ce6 0x2e412c8f8f03da 0x3b3479c425980f2) (w 0x13b43218d951b8a 0x7b405c8a6309d6 0xfc298809106d6 0x13ac4dd80b909da))) (q (q (w 0x3f0405241ed84b2 0x29434a880a814b 0x1dbc211812310ea 0x217c3fa879110ee) (w 0x10403c81ed10de 0x13ac4dd84ed007e 0x3d5c67e82e480f3 0x69c27c40a59426)) (q (w 0x7b643b87571b5a 0x1fbc39f85a90085 0xcec4bc831500d2 0x196c374872903da) (w 0x50c37186db0ce2 0x2bc2021c423184a 0x19046de85ff023e 0xfc02181aa83db))))) (q (q (q (q (w 0x25040f68b191b76 0x1e450980a51b7a 0x10427586411376 0x1e601f80b909da) (w 0x57a0f6c92b05c9 0xb9212cc6b91426 0x2e44958259076e 0xbfc0f6425980f2)) (q (w 0x36cc49b829283db 0x154430381770712 0x35bc10f82270d72 0x10416581ed0612) (w 0x298c3218349007e 0x96408a84ed09d6 0x2e41b680b900f2 0x202c06c89f680f3))) (q (q (w 0x4947aa40b98fea 0x5de3f488051956 0x7b640284291ea9 0xa942d48a011025) (w 0x19f4655421f8542 0x20140f6821f02ee 0xfc45e2871882ef 0x37bc2e989c10c06)) (q (w 0x13240fd8423102a 0xbec65541ed9016 0x204c08f81ed0d22 0x1d8c0bb88170b52) (w 0x13ac3208809100a 0x2fea0bbc4ed0596 0x1b6c49d86e916a2 0xfc45ee41ed8dbe)))) (q (q (q (w 0x108c0f684bb07d6 0x9f42828798843f 0x13b410f847512a6 0x14ca12cc42309d6) (w 0x208443a827d066e 0xb9c17d82590fea 0x98e211807909d6 0x21cc08f86911ca9)) (q (w 0xec2143c6410b52 0x3cc10482190cfa 0x964143429385e2 0x3d0a12cc4eb09da) (w 0x2824143cc7d139e 0x12bc28d8deb03ee 0x19041728235023e 0x96418184ed03f6))) (q (q (w 0x7ec16582630526 0x11d44aa425989da 0x1a443f382fb1126 0x19042d48891023e) (w 0xb9c14942638846 0x13ac4dd82588537 0x13b4674826284b3 0x1f9a131c4eb10ee)) (q (w 0x16a4448811f0d22 0x96413142ab8c82 0x1c8a12cc4ed03f6 0x174c30182639686) (w 0x3ce417d886908ea 0x16a4433811f0d22 0x217c40f886b066e 0x190412c87f310c6)))))) (q (q (q (q (q (w 0x13b40fd82cb00f2 0x18ca12cc29b09d6 0x14143c542ed921e 0x3dec211827d05ff) (w 0x20fc42087ef109a 0x7ec275829b04b2 0x2f243bb425989da 0x132410f85a91ade)) (q (w 0x1dec3b787690eda 0x13ac12c85230eca 0x5dc27681fb00f2 0x10a469782e4843f) (w 0x16a43bb811f0b26 0x146c14342598c82 0x1fec6f58ce503ee 0xb2c2d482e510ce))) (q (q (w 0xbec17a84ed03f6 0x3b3454542878606 0xc0c1438dbf045e 0x5dc321825905f6) (w 0x37ac6594287843e 0xbc6178829b8412 0x198c62c857b1985 0x19044b082f1060e)) (q (w 0xa4c4e2835285e3 0x2daa149c07905e2 0x10b2178c2670af6 0x15dc57c4351887a) (w 0x5ec1358be10af6 0x13ac2768643016e 0xbc410581e301d6 0xd4411781eb09da)))) (q (q (q (w 0x10cc14c8d2f0546 0x190414981f30542 0x87c143825909da 0x3d0423a8016816f) (w 0x1f2c41f85310986 0x13ac03c8841105a 0x7ac219829283d7 0x7ae27681fb1096)) (q (w 0x1163c584cb0089 0x7ac17a87ef1e82 0x20fc420881b0ed2 0x13ac0bb821f016e) (w 0x19042be40b780f2 0x5ee0bd8a1482ef 0x23220f5cf031e51 0x56437786ad147a))) (q (q (w 0x11ac29d82af0d3a 0x14f41e2838114d2 0x1afc0fb8d0f024e 0xd5c03f8deb1296) (w 0xb2c32181eb142a 0xc1c19682790656 0x2e4c03c81771c6e 0x24b40bd864109d6)) (q (w 0x37fc68f8e46824f 0x38dc0bb81270462 0x3e0a093c4ed0c86 0x3b3412082391b72) (w 0x2da0bbc6411546 0x33a432a40b7824e 0x32f4197834d0ef6 0xc9c0bb8d6f0ef2))))) (q (q (q (q (w 0x1dbc03c85230c82 0x49e276876909d6 0x2d542358b331add 0x1dbc3bd85a90eee) (w 0x39020bdc76b0eda 0x364c0f5cc050ad2 0x7ac30b41f388d6 0x134c19341eb8c86)) (q (w 0x19047b085e11c82 0x3d4210fc7690c86 0x15ec120828918ba 0x37dc2f4837d15f2) (w 0x8e627686430c82 0xca409b8c4d0eb1 0x8e614f82388483 0x38cc35a8a3f046d))) (q (q (w 0x1b4c27b80c70de6 0x159419342378ee6 0x130c31c810b0472 0x87c6b78241046e) (w 0x108c3b9876f0c82 0x5ec093876b0eda 0x2dc03c85230ed2 0x1752085c4ed09d6)) (q (w 0x38cc4538a91147e 0x31c04f86ed0722 0x2afc27b853f0b3a 0x148c6b787791eca) (w 0x108c3b8875d0ee6 0x87e3b784cb0ed6 0x2e6c37485d10cb9 0x7ac2b484f70c26)))) (q (q (q (w 0x3904265821f03e6 0x5ec085834b0eb2 0x1db43b58423024e 0x190c291876f0ed2) (w 0x2dc03c84eb09da 0x1ba436780948217 0x25621184f70a7e 0x1a0438981f5051d)) (q (w 0x149c1c58b5d06f2 0x1b3c39a8bfb1f3e 0x10421185fb0a62 0x49e26384c50992) (w 0xfec4c285c31121 0x37fc49b840482f7 0x185c2518b9b0b3e 0x190c4db84eb09da))) (q (q (w 0x15a479f41eb87f6 0x5ec5d781eb0ac2 0x49c374840109f6 0x14c404a84c30992) (w 0x49e2768b830082 0x12142d48b551121 0x104093823102ee 0xb92093c4ed1706)) (q (w 0x1584588817b8d22 0x219a0bbc4ed02ee 0x13ac0bb8873024e 0x304479f41278b52) (w 0x197425741eb8bc2 0x132427c86e9047a 0x16a42e881eb130a 0x13ac2028db10846))))))))) (q (q (q (q (q (q (q (q (w 0xdc76f84ed0082 0x11ac30a861717ee 0x190c5c18531024e 0x3922093c4eb02ee) (w 0xa220f5c5e11822 0x2464197823d00ca 0x20c50a41f38ba2 0x13b45fb896714f6)) (q (w 0x7cc0f5884c843f 0x3dea0f5c84904ea 0xf6c1f280171b6a 0x185423584a3047a) (w 0x1f2c41f89b703d6 0x3dec00b41eb905a 0x5e41687cb107e 0x392400b85991a89))) (q (q (w 0xdc773846b0946 0x87c0f5874700fe 0x5dc09388411036 0x190c3208531136e) (w 0x13ac5c1804100f2 0x11d45aa401789da 0x20c10588be824f 0xf140bc8d1882ef)) (q (w 0x7fc70289bd19ce 0x310419680a912da 0x77483580eb18ba 0x19046de823d1a1e) (w 0x5c0bb84eb09da 0x5e3208b8302a6 0x13ac11e8e870d7d 0x2dc03c810b002e)))) (q (q (q (w 0x2c1c0308ade802f 0x1fc20989330153 0x13b432186410d7e 0x5de0c4807909d6) (w 0x12f20f1d01f03c5 0x5da0f5c42303da 0x37c3f1417783de 0x1c3422c8f4301ce)) (q (w 0x1a941df83f10daa 0x108c18b899f0d4e 0x20c61d41ed84fa 0x7b2095c17f0256) (w 0x210440587f50c7a 0x1f5c419885f03e7 0x13ac11684ed03f6 0x3ac07881d8843f))) (q (q (w 0x2f40ee4237847e 0x5fc09582651e62 0x50c0f6412b89da 0x1f5435587cd0dce) (w 0x5fe4a487c3039a 0x2d540e6ca190f35 0x30ec098846b086e 0x39c5e141dd8286)) (q (w 0xef41f8845917f6 0x1ba436786db0976 0x1e1467f81411576 0x77440688030f82) (w 0x8dc348821f0846 0x8fc0bf80bd012e 0x2dc2758b83045a 0x14c400b84ed03f6))))) (q (q (q (q (w 0x11ac599886883bb 0x1a9c37784fb11a6 0x9f420183350622 0x207c404874b0f1e) (w 0x5dc116807903ba 0x5c5c184ed043e 0x1e0a0eec531016e 0x7743f987e90286)) (q (w 0x77605b8b83002e 0x28640988be10075 0x132c7d8804308d6 0x7b43c1403b8846) (w 0x10e01d877f0f12 0x33fc25e891b1575 0x13b40fd84230086 0x2e54098404389d6))) (q (q (w 0xc5c3538c3b0dde 0x20243a5827d0806 0x87c0ee80430fe6 0x2f40bb82370d22) (w 0x2e0c116823f02fe 0x5c27681fb016e 0xec3c540438a62 0x2f4021883f100a)) (q (w 0x8fc116812b02fe 0x8dc2988691043e 0x2dc2758b8302ee 0xee276801703f6) (w 0x20fc08a85a910ce 0x5de08f817a8263 0x5ee32085a910ce 0x5fc09580a713dd)))) (q (q (q (w 0x1a4411f82371586 0x14c42d4817b10ce 0x7ec05b8b83045a 0x20fc2768115002e) (w 0x3a1c00480a88257 0x219c08f81e30826 0x190c32085a902f6 0x1fc0d9883f09da)) (q (w 0x2f44f740a989d6 0x9ac041817d1992 0x219c348817b0256 0x45405b80a90b52) (w 0x4c2095c4ed107e 0x5e40b9826b1316 0x20fc054817b0256 0x3ec43cb40a989da))) (q (q (w 0x262c021412b9026 0x179c4134043822a 0x10c40984050f2e 0x5c03c84eb0b52) (w 0x8b40c480a9022a 0x201402287ee8087 0x2e0c03c80431036 0x45400b80a9016e)) (q (w 0x20cc0f940438312 0xcd43f540458fae 0x196c18b831504fa 0x4c60a18ead0dc6) (w 0x19042d481770f2d 0x1a4465541738f16 0x20142d482351026 0x7ec21181730262)))))) (q (q (q (q (q (w 0x1140218173845a 0x13ac5c18531045a 0x7ec0548079016e 0x9ac2768115002e) (w 0x9f4571404382f2 0x5de235853b17f2 0x114098823f0dcd 0x1e4298822d0846)) (q (w 0x2e0c00b80a903f6 0x3ac0788115016e 0x1f0a0bfc4eb09da 0x3ac078817f047e) (w 0x15c2078c115002e 0x185c02181330032 0x45405b8643006e 0x2f40b980448033))) (q (q (w 0x10c0978dcb03b2 0x2dc2758b830a62 0x45400b81fb00f2 0x262c11680a909da) (w 0x29c0ec404381e2 0x1fc563812f00ba 0x2dc4c580430366 0x7b2021c0f1022a)) (q (w 0x4c41b8878b0efe 0x2afa02ec423133e 0x11402e87f719fe 0x1761168423026e) (w 0x202c3fb8cff0129 0x1fc5634095900a 0x5cc01d879682ff 0x114098878b0b52)))) (q (q (q (w 0x5fc1168423012a 0x10c235853b00ba 0x2e0c27681fb0152 0x1e408a8017016e) (w 0x262c27580f10a62 0x20c105826e8077 0xf0c2d98eac8087 0x11640987970ff6)) (q (w 0x3d7202ec03b04d5 0xe1a078c1ab1f62 0x3c44dc84ad18ae 0x34842358447012a) (w 0x3c2098c1fb0846 0x46c7ae8b1908ea 0x640998c3b080a 0x31644f786bf0262))) (q (q (w 0x17403f817902fa 0x2a4211803b0086 0x45405b801703f6 0x190c276807909d6) (w 0x3e8c26580908033 0x10421180f11eba 0x10e58c8dbb0077 0x36419a893116b5)) (q (w 0x1db415c878f04fa 0x385a02ec7f3103e 0x3ec43ac87831b5e 0x2f4202ec05d0846) (w 0x30743c8863d066a 0x6b402e88210fea 0x2ef4534405d8082 0x158455189071a7a))))) (q (q (q (q (w 0x39b2048c0411ade 0x202c3f487410806 0x10c048805d100a 0x1040d686430a62) (w 0x3d94775883e80bb 0xae43e740a99b5e 0x13ec62f86f3103e 0x3c7a054c0d90152)) (q (w 0x1fbc5aa87ff047a 0x3c60d680a90fe6 0x307416987cf0dad 0x1040d688210fea) (w 0x2a407886068237 0x2a602081ad0236 0x24423b8fe31ec5 0x10402e810b0152))) (q (q (w 0x6403c84ed0c86 0x35c4420405d89d6 0x190c690829a8123 0xa6476582c88153) (w 0x82436c892d1af6 0x330c1e040f18c86 0x15ec71b827906a6 0x3c465981190616)) (q (w 0xb2c76580831e62 0x24b46bd826d1bd6 0x348432082090db2 0x7f400c864309da) (w 0x2a2085c05d00f2 0x42c5dd820919ba 0x2a202ec05d09da 0x13ea054c4ed01e2)))) (q (q (q (w 0x1a7c05c40f18d2e 0xb4c60e86d70236 0x1dbc02087f51042 0xfec55184048173) (w 0x27dc51e88088217 0x36462f83dd0572 0x1b3c379869f0d6a 0xea08cc4fb0dd2)) (q (w 0x5c3b68763088a 0x14ec05c8119016e 0x1e40d685310082 0x174258810b08d6) (w 0x5e275801909da 0x5c36c82f30151 0x64276805d0962 0xf34021401789d6))) (q (q (w 0x1fc27584ed142a 0x1bbc27b8c1c8077 0x25440440438daa 0x13ec77e89ba80bb) (w 0x1b543778043183a 0x28fc02e8c7d0d3a 0x2561e680411ade 0x190462b80611545)) (q (w 0x186209826b0c86 0x35bc04a81f100b9 0x1fc13681f70082 0x5c01d84eb079a) (w 0x14c403c84ed0032 0x14c401d8061142a 0x13b400c807909d6 0x88201dc01700fe))))))) (q (q (q (q (q (q (w 0xf41f1806b06f6 0xf680f826d136a 0x377202ecdd710e9 0x348417982e91c7a) (w 0x1fc4ee803a80c3 0x18745988017802e 0x187400b86448077 0x5446208e0480d7)) (q (w 0x8f451881d70a5a 0x54c0ff820b0a8a 0x36ea01dc03b0c3a 0x1ab439a85cf0846) (w 0x1ac01d896c80f3 0xdac0b88b1e8077 0x1ac71b8df080d7 0xc8c50b406b9b7e))) (q (q (w 0x1ae01d8a1500d6 0x25b413286bb1345 0x1ac01d808300fe 0x41e45d0403b942a) (w 0xf2035c5ed167a 0xf603f89371266 0x20142d48d331025 0x271c31488150b16)) (q (w 0x205c7e28801003a 0x298c65540958c36 0x1b8439880951426 0x205c2118fc5097a) (w 0x25609b861b1012 0xdb417b83011105 0x1c047b340a99426 0xbdc63087e71e7a)))) (q (q (q (w 0x284c30d80a906da 0x25601d81fb012a 0x2a600e8a451055 0x21fa05bc5a91089) (w 0x2d5a05bc0b71b7e 0x11d42d840b9892e 0x42442d410b85aa 0x46605b898e8213)) (q (w 0x46e451814b0db9 0x2002098cc971125 0x205a00ec0a9003a 0x792054c86b0236) (w 0x174c098415381f2 0xe1a098c6010c0a 0x2dc4944171816e 0x5fe05b849a82e7))) (q (q (w 0x29220d6c0b71445 0x2dc20741dd816e 0x3605b800c83c7 0x1a005c0b70015) (w 0x2dc5cf4007816e 0x7ce05b848e83e3 0x2f5210fc0b714ed 0x2dc6044221816e)) (q (w 0x8e605b84a2846f 0x1c5a120c0b718a9 0x2dc6944259816e 0x9be05b8cd284cb) (w 0x36da13ac0b71c05 0x2dc6e14287816e 0x80605b82008513 0x386a147c0b71be1))))) (q (q (q (q (w 0x2dc3844293816e 0xa8e05b8d3a8537 0x391a15cc0b71df5 0x2dc78042c9816e) (w 0xc1e05b8a6685e3 0x41ea191c0b70925 0x2dc83f4327816e 0xcae05b860a8653)) (q (w 0x42221a8c0b7207d 0x2dc48b4357816e 0xde605b908a86cb 0x2aca1bbc0b706ed) (w 0x2dc6a7437b816e 0xe0605b8a7286ff 0x279a1c3c0b71bc5 0x2dc702438b816e))) (q (q (w 0xe4e05b8d608723 0x13fa1d7c0b71b0d 0x2dc18e43b1816e 0xece05b8a8a863b) (w 0x2bca1dac0b70d09 0x2dc34143b7816e 0xf7605b8b768783 0x22a057c0b7015d)) (q (w 0x2dc667408b816e 0xf9605b8ba487c7 0x8ba1f3c0b71475 0x2dc1cb422f816e) (w 0xfa605b84b6872f 0x79a05dc0b70175 0x2dc02a41e7816e 0x2de06c82b280ab)))) (q (q (q (w 0x369a159c35d0c01 0x80415e435d868e 0x8060f785f105d2 0x10061b98375188d) (w 0x159462c8df51201 0x132c046440f8c86 0x1e2420bc1911062 0x1e22216c833105a)) (q (w 0x20c40728c0109a2 0x164274883b105e 0xdcc1b8836f085a 0x200c8468830885b) (w 0x634754882f103a 0xdcc1b8836f00e2 0x1d9c62588308867 0x2c2462881c11076))) (q (q (w 0x1e242198745082a 0x20ca216c42d06e6 0x105e3c4842d082e 0x10b651e8ba91005) (w 0x10ce6cc820306a1 0x10de46e832f045d 0x10fe1b983751439 0x1c1a20bc4171059)) (q (w 0x3092222c37306e2 0x36a43c488310986 0x2c0c41c444786e6 0x1d9c223883308ea) (w 0x114c759846b01b2 0x1e9c00b837306de 0x1c3c37086d5082e 0x2bd44174447887e)))))) (q (q (q (q (q (w 0x111e20b87a7088e 0x20ec41884790f11 0x1c4432d84470c36 0x2d6221fc27d087e) (w 0x20ec2c9821f0e6e 0x114c368870b0802 0x20e41b9836f08d6 0x27844184447905e)) (q (w 0x240c417837106de 0x187c20b87a7002e 0x1136261843f1006 0x1d9c41981b707c9) (w 0xf9600b847d08ea 0x1b3c5eb87191465 0xb541f28453089a 0xdcc1b783491032))) (q (q (w 0x240c4178a531072 0x187c20b87a7002e 0x20c21f2c43f1006 0x20cc6d484c30976) (w 0x1b54370845308ea 0x1004091870f0ece 0x20bc22383e51076 0x187c52989031072)) (q (w 0xdc41b7843f1006 0x105c3d3801706e6 0x1c6451c84fa87cb 0x11d422986cf0dd2) (w 0x20b220bc37306de 0x111e41a843f8b56 0xdbc3c643e587ca 0x16a4416444d86e6)))) (q (q (q (w 0xf961f28837091f 0xdc426081430f11 0x2b9c397437186e6 0x337c0c484168927) (w 0x1f7c1658b8f1072 0x296c64e803b1c7a 0x5c10480251bd6 0x16ac41b88350bea)) (q (w 0x20bc1f287ed0b52 0x41c10c4025905a 0x20cc01283e50fda 0x31da012c43f106a) (w 0x11dc41c876705ea 0x3f4c229844d018e 0x1fb41b9836f105e 0xb2c216436f87ca))) (q (q (w 0x41c5e08c771076 0x20642fa801706de 0x111c1f287ed007e 0x1c4438786b50daa) (w 0x6a401282790b9e 0x20641b983750f12 0x20cc1f287ed007e 0x6a619a8e5c804b)) (q (w 0x159413a88030f12 0x943d3803f1032 0x111c1048deb04f2 0x1fb220bc3e50fda) (w 0x10fe22383e50db2 0xb2c2168d011075 0x16a441b8417087e 0x206401287a7033a))))) (q (q (q (q (w 0x20cc1f287ed007e 0x1c4435a865b105a 0xdcc1ba82790b9e 0x19ec505816c86e7) (w 0x4046bd86aa86eb 0xdd436b836f1a1a 0x6741b98219018e 0xfc40c80250f4e)) (q (w 0xf943f682091066 0x35743f64025888e 0x1002080c44707ca 0x20c441d84451696) (w 0x9400b80590f4e 0x1c3c370837086df 0x20ea1b8c8310802 0x200c1b783711782))) (q (q (w 0x20e422385f50202 0x1fb2080c3e50fda 0x1efa1b7c3e51672 0x37ac2b08d1d1c7a) (w 0xdbc2478837193e 0x1fb410481010be2 0x2a8c41b436f87ca 0xdbc00d882d0b52)) (q (w 0x962238101004a 0x2082080c1bf0955 0x2f321a4c8770692 0x1d943f580d1128a) (w 0x207c10e816515d2 0x5240b5436f9002 0xb9c164407380e6 0x211c813875086e3)))) (q (q (q (w 0xdd614b881286e7 0x34cc362834b0571 0xd2e2c986b9045e 0x181430185d70435) (w 0x5c62f1817087cb 0x100608280ff1249 0x2d0453182570591 0xfc2198d2706d6)) (q (w 0x379464c828e882f 0x328c472842d96be 0x266c3fc87750f2a 0x2b6c01f85ab11c6) (w 0x10b4086443f8866 0x6f401f8adb087e 0x3a4461a410d8386 0x10360f4840c885b))) (q (q (w 0x1eb221fca9502d1 0x31fc0ca885f09d6 0x1e92222c81f0eda 0xb43b287430326) (w 0x5f40bc81328327 0x352c7f041338452 0x5f60a5843e82f3 0x1c92114ca8f03b9)) (q (w 0x16ac44441a18342 0x2b4a223c849002e 0x114e2f8844d85e6 0x3ad4146833311fd) (w 0x1bbc1648ec50622 0x1c3c2b686b50cb6 0x17340d88fe10e22 0x185c01b85d10ea2)))))))) (q (q (q (q (q (w 0x2044194827d0c2a 0x163c687822d046a 0x21e43ed888b1616 0x108c32188250eea) (w 0x13b40208017140a 0x11d423585ab004a 0x104236847708e6 0xde00b8a5109da)) (q (w 0xdc0d8c0171f71 0x281467b403789d6 0x11b632080170653 0x11ce32186171d06) (w 0x2443208cf71d05 0x13ac42084751096 0x5c50284ed0082 0x322419b8ea0891f))) (q (q (w 0x163c402822d04fa 0x1fbc4268b0b1a1e 0x5c50284ed0082 0x392409981e68937) (w 0x1744236849b1dde 0x212c239848f0c2a 0x24440d884108ea 0x13ac321846b006e)) (q (w 0x3ffa01bc4ed0082 0xde01b883f002e 0x34d2099c32110ad 0x1e520f3c6410466) (w 0x21e43ed87b50132 0x8ce0128871111a 0x29a2190c1131179 0x13ea236caa31a7a)))) (q (q (q (w 0x135c29a447388ee 0x2a8c2d5877488ef 0x17c5c9448f8eee 0xaf2251c6411a1e) (w 0x88e1798d4d0446 0x7b215eca050945 0x215c2c7822d1fae 0x1fe43ed84ed1616)) (q (w 0x219450282bd1022 0x9f438e8233004a 0x19047f082bd1022 0x8ce2788a050ff2) (w 0x2852253c0250f91 0x12be5f284ad80da 0x1edc1d08f0d0ce5 0xf540f044b19122))) (q (q (w 0x1f742588163052a 0x19d44ab866d1e1a 0x1e5c4488a9d042e 0x5ac44c86ad1fba) (w 0x12c412883590f6e 0x5ac44c86ad1fba 0x1c0a10bc7b706b2 0xf2c02482550c9e)) (q (w 0x58c31480a10026 0x255c0b48b45097e 0x1abc44c86db0cda 0x28601284d10d5a) (w 0x224426884ad042d 0x3f82258c8670f2e 0x382c44744b793b6 0x3440ca89fa898b))))) (q (q (q (q (w 0xb2c1c744c785a6 0xa4a269c2c3071f 0x8647f040ef81de 0x13764fc87248527) (w 0x1e5c43981430089 0x41740c0830d036e 0x219c42c842301d6 0x230c20284f8808b)) (q (w 0x29f46c7818910e6 0x1386022881312ca 0x12ec272c3f11091 0x204c53e88731186) (w 0x1b6c211804508b2 0x219c27086e90d9e 0x25dc5fd404590b2 0x5041f883bd0ca2))) (q (q (w 0x1b6c21189870976 0x230c27c86e90d9e 0x6dc3cb8873080a 0x2b1442481810312) (w 0x25c42c804501ce 0x3ac433887d0fba 0x3f82022c0250ff6 0x230c27c89230a56)) (q (w 0x6dc3cb8873080a 0x204c0c088c70312 0x4174413802b158a 0x11602287fb01d6) (w 0xf0c0a182791afd 0xa5c1ba82930de6 0x1e5c461840509f2 0x6ec0c481b310e6)))) (q (q (q (w 0x219c82e804517fe 0x2c4149404581d6 0x144a04bc0eb008a 0x224443981b70726) (w 0x219c26184d11186 0x146c2dd41418f2e 0x1c3444885cf1782 0x108c11686df0a0a)) (q (w 0x219c3ee81ed130e 0x6ee012827d1092 0x6ec42c85f30171 0x4dc0048fe10b56) (w 0x147de88130166 0x25c3fd80450f2e 0x11820ddc8490282 0x125c4848c8d075a))) (q (q (w 0x3244180812e875b 0x219c22881eb08d6 0x7ae4248873026e 0x22440d38477111d) (w 0x2f043a9846b093a 0x3f842f98ac508c6 0x3ac0da81eb10b2 0x3ef440980b3014e)) (w 0x5040228797000a 0x75c1bb10e6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,5387097863744825597983),(8,239478555724302879372056982676053456799775627191435274),(11,15503974559),(12,127008559587481),(13,15101321425),(14,138551351525437),(15,36890458415883496521294012752573137040),(18,67),(19,135801901146166),(20,1013431972620615825),(21,14429937823),(22,711652313672458273),(24,14362001441),(25,1139534415615213601),(26,8892371075658583056529),(27,1004408282235002969),(28,139103053152289),(29,127006143774879),(30,1040419485524361361),(31,1581239),(32,14362787926),(33,8701708381787306036197144228454432),(34,72543740247403490939396208),(39,29622040257317884276391967),(40,102265184837659),(41,139103053217825),(42,869293695605997728),(44,16980386015),(46,1135043460572577885),(47,137454121345163),(48,75264709109544105308250284),(49,86743785256629311283347478),(50,16443203765),(51,76171181892619022392754258),(52,12214255649),(53,9298280541963484414166),(57,10551947481160811274251),(60,1445787428358643762),(61,67707778714526842257416216),(68,65288783350142316842197135),(69,126448199770171),(70,29319845736435318991872029),(71,554664240915659590130396643424),(72,1008923974476439630),(73,9334921783996650299422),(74,5091456803499371689399983711412377),(75,72543740355492630775357552),(76,2535548817783202240660741470543901),(77,136351992373368),(78,93702598165047054264844328),(80,436943330585774325228765961568513371095055),(81,1013431425616298014),(82,1004408832326369433),(84,623977999425605604939273592854),(87,8523409194577598709928),(91,11437526309087280939033),(92,9076811512392851906713),(93,869296444452053131),(95,131956496654414),(96,8302025743846790660240),(97,122607828803737),(98,1116971880478679073),(100,42041906585667374165319783145553698968),(103,11806749441829015871520),(110,1292635901755064352),(113,86444911127164213262540814),(116,118477903405421912725274630),(117,72543740400528627049062512),(119,609133602865824977131484160147),(120,1400672816332406816),(128,136902150922385),(132,1108003718316875911),(133,36574175444400187866800160),(134,9187586566721942069409),(135,557137702331033461370897154182),(136,1040433780786192519),(137,105558351257659),(140,139103321661585),(141,27506087995559712257204246),(143,16779190445),(144,9187514500331140153544),(145,4612231001816558919705),(146,139104395567159),(147,4612231007314721300559),(148,36573585121568230994083869),(149,594267438040102183916683280416),(152,931007081019835672894481694776),(153,8486511197880870289497),(154,623996741465626863683108290615),(160,8855437041919304007773),(162,123615100291544634567647238),(169,7932879158553416450186),(170,27808651527870649867649046),(171,215426352729881618392866275342),(172,3383607),(174,14020088512495348850715),(175,16107372568),(176,8486511185786644996129),(179,7018335235866552177991899459313690),(184,1121531011081502901),(185,139103322218696),(187,65590940738811861810855958),(188,136904634400937),(189,8523400182430540972111),(190,27505276271257128777539606),(191,119311441690777),(195,968376185137512583),(201,864778000075456545),(203,86871619936289),(204,37783211917457661534396445),(208,11806208973589243469849),(212,11584848044704326213661),(213,1966108),(214,67103316034431699526033555),(216,123160268890208),(221,72543851211597458500116592),(226,106114483224718),(228,137455128559821),(230,1085488468623065116),(235,91819019944070),(236,94018043199622),(237,98416089710726),(238,123709622509772),(240,33853944681719847509622818),(241,132506252378321),(242,95117554827398),(243,132506117922989),(246,16949502860957055237361636324153770010),(248,9298280541963484373208),(249,136903762043084),(250,23757373539),(252,12987070831177367224352),(253,14362820694),(254,15503646784),(256,1121499123834855559),(257,136905372786861),(258,9076843046386672148615),(263,1035927981128999046),(267,5111761479095780289183924237844494),(268,127005875388566),(269,277330306866150144393750085666),(270,12886401088),(271,139104395927756),(272,1139547060267811016),(273,1121515067021910185),(274,6641602578039987511329),(276,68010268698602847581249681),(277,10589300325476649353238),(279,16980517052),(281,8486506676685701390415),(283,626473226929714901794324021457),(284,136903761952921),(288,1121528813937500377),(292,1121496924475826326),(294,12953493537),(295,1121531563320606904),(300,98968060395688),(304,9187586561771992162464),(305,1697890048827392055),(306,123709286916241),(311,135801968345226),(314,842273747646120104),(315,277328793864097631546246447120),(319,1121530462734835865),(321,968375087236817043),(323,74355727132372120443805843),(324,1117025214578221223),(325,819738701105192983),(327,106115557187752),(329,131953677713558),(330,114859759342597481028821024),(331,16107659447),(333,609133602865829483479890985095),(334,9187564043226247004313),(337,1013431976714248337),(341,76170850035904068547739727),(345,63145956778113885530151118148204986424),(346,623991603198879133623030046752),(347,777456570215056156365320282161),(348,1062972119686938792),(349,7038605254280348607563309261258778),(350,126458804002998),(351,4381495708741934918596408827347078),(352,842274297670262931),(356,98967590625448),(359,123617129618052973334986786),(363,1130530514425798827),(365,11806208973589042167833),(370,122607627501736),(373,29319845682366284872990737),(374,309521583221999196218746953783),(375,2213875024315052974094),(376,8228076619823291138216),(383,37782326473739375569494066),(387,74357239909521693131063441),(389,614092615507828886501460099206),(396,616568496804060427642066960529),(397,340323245022710026786766466266583658594438),(398,106115422748825),(399,123709487775768),(400,71118687722679786487485902216709275674),(401,1139534415615697111),(402,123155906691105),(403,12080971918),(404,16779100333),(405,132505379938449),(416,7084387480704966434846),(417,1062936379988254750),(419,842260001467932702),(420,1008909129190473792),(421,1139543212379857083),(424,136902151184556),(427,1139534415279677585),(430,842259996099223582),(432,94905288935630121780789279),(434,9335137992517187469472),(439,67706930285896636121268255),(440,6826119560573819879577),(441,86446682253294318181933082),(442,131953677172794),(443,75264709154581202838585528),(444,1139543211977187489),(445,619038028841328940492120113305),(447,1013428127618662560),(448,12953542816),(449,132506722246861),(450,623996737665196728943303393312),(451,1139547611097301070),(453,9298280512273448853676),(454,8486502173637977514081),(455,55915217504139753480732694),(456,98967590600871),(457,139103322185881),(458,1040453574210543817),(459,1139534415347245261),(460,9150296712870456139806),(461,1085494518957654185),(463,837769589873172507),(464,1080950779504238625),(467,16779067579),(468,1013393482733314071),(469,74357535124988017478656210),(470,557138005189574077444217012358),(471,869296444452053127),(472,8228090130621636223126),(473,75264709154589447095156904),(474,1117025214578221198),(475,75263934305763911932313745),(476,9150296712869919252510),(480,9187564039927511089312),(481,1080969476168351805),(486,123158188458017),(488,1013416031648391321),(491,9261387039519393898649),(492,14832722058),(493,137454121754794),(494,8892344075504718454937),(495,75264487721597473333584016),(496,9076770979995400265878),(497,596755109203981646931562733598),(498,62476170250782487533876831007606669346),(499,5050929125818863005205224775360652),(500,8154420248466060157078),(505,8892344075503443386521),(511,8276094665860160089353458796740640),(512,9298127374490807648380),(514,131956428898385),(515,864778000074915873),(518,15436529837),(519,132506655121577),(521,132506654941329),(523,1121531563320287392),(527,118209983537287),(530,105563720261665),(532,139104395665577),(534,58336500233275766630244374),(536,118210050646071),(537,1121531563320598721),(539,96723400707105666021908512),(540,1035950522056999080),(543,18136064199188913963876374),(545,623997044324446744169978454216),(546,1004408280221171745),(547,131956361912432),(550,1121531559629217961),(551,122056529404043),(553,136901681406121),(555,12618689922693643943958),(558,16644964472),(562,103372345069028727178616854),(566,5111783788617615348116951513366672),(567,122408203798455938494070850),(569,12986944724889504055321),(571,37783396411920545747304477),(572,11585118278274758623261),(578,1139513522277163178),(581,2434136767347830231678982132613144),(583,9187415381000250318872),(585,4237620758467613838740568924691081802153418784),(589,623989184129606153074459131969),(591,1085497268072341674),(593,124259780747446),(594,86447346691911525467422751),(595,2028456387322359838346022978994186),(597,136902150979737),(598,1531919),(599,10552379831124628865055),(600,623994322248802450185151315994),(601,614086269754220192650973413528),(602,819754099772031030),(603,594266532747545890314275520538),(610,1135043461646295152),(611,4611978784842451247129),(617,40877472992100458152935997579595038742),(620,517249969361679782842093185660525251887132),(622,19647221536770239666298902),(625,36574286156377732552253472),(626,131948912140359),(634,27808651554922486080708630),(638,117570471175457090184601610),(640,37783396389389902958297117),(642,37782326473739374294351901),(643,124825907809688310046449686),(644,837748702038147105),(646,139103657795805),(647,86871284777103),(654,12282314921),(655,16577749207),(657,1008911879848075288),(658,1004420926685913241),(659,24832032869),(663,626471715477224913887792136400),(669,14564114486),(671,29319845736440270149992480),(672,136347495391259),(677,1121530462063755417),(678,75869282695313364050673864),(679,299616551934913580619228512281),(681,37783396384898398025883670),(683,2454431560583041301546289728946210),(684,4482947376886669760739649415938182),(685,9150593972440189042721),(686,19647110820264355939172366),(687,13282160193960348811304),(689,1085494518957400233),(693,9150449851754554531870),(695,999887088878035089),(697,864793393640243233),(698,1117020816129196200),(705,105557411717147),(710,819708464737247286),(711,124259780608138),(712,1639371844329504812),(721,1121528812595183789),(722,9150449853955188408377),(723,12081004712),(728,36574175444400737622622240),(729,1562782060006268954),(730,37783101264017565484982304),(731,1107987775196700807),(733,135804854026378),(735,16644882552),(738,136351992463480),(748,12987052816778924777545),(749,224853081022474),(750,123324084749819052225364018),(754,36573400654127493898756127),(767,106115221414041),(771,16107618358),(772,9335174030106943537182),(775,131957033476281),(780,9150666030035837517881),(793,111830250545357214578073655),(803,14351864145614343323654),(804,1666400589724663858),(805,14499438098204019736582),(806,14315123789751604543522),(807,14942159955973048975366),(808,15089733908562725388294),(809,15089887040847405711394),(810,37783396411922746716946464),(811,3449143),(812,3514655),(813,3547451),(816,29319845736440270485192730),(819,3514649),(820,3547417),(823,3514653),(828,130304208887976),(829,3547423),(831,14499591248083033849922),(835,10884029392041627942946),(836,75264709082506013191692441),(838,9261387045016817623193),(840,132506655047849),(841,139104865493165),(845,8301904116411758010391),(847,3547447),(848,3383611),(849,3416379),(852,135797739798606),(858,3547457),(859,14647165200672710262850),(860,139104396042409),(862,33853944717761840547381292),(863,123158188392481),(864,1080944184179867760),(865,15052993570294320398402),(867,12618009843415447429145),(868,15436570762),(869,3383631),(870,106115490029721),(871,3383639),(873,29319845736440270485192726),(874,3514711),(876,15503655095),(877,3383643),(880,3514715),(887,3514721),(888,1116972981198831736),(890,37389040611228483354066910387989774470),(891,29319808829436374502596625),(894,117660294946902),(896,4612231004014038671389),(901,3416435),(902,3449203),(906,12765556774406822780959),(909,138546586230812),(910,139105000104162),(911,35062206468091818094813210),(914,11806208973589243494429),(915,794825208461673786241077141536),(917,36573363742594709521121305),(918,14020088509750865256508),(919,63144820787425168969048615455581233184),(922,3383667),(932,102256661995547),(960,7859263322892843270280),(975,137454120689707),(998,80273610948686),(1000,623996741465752980959711903776),(1002,80273610948698),(1004,67706967152371988312326240),(1011,1135006073687965820),(1031,103372308125968546252390488),(1063,1884188),(1065,9150296712871999447073),(1066,309512515282083774287235506198),(1069,1107987775196676231),(1070,136355548954703),(1085,594278925418180402737557725216),(1089,1116991675178483832),(1098,105563720646689),(1100,3383583),(1101,2629919),(1102,8855405529915917942896),(1103,9150621011629736468569),(1104,9150666047626010296409),(1105,10551947470165694996502),(1106,137451907014829),(1107,3449209),(1109,106114214781081),(1110,27506309415020548453507086),(1111,36574286124865180886564896),(1112,963870386419859479),(1113,29319845736435318991872026),(1114,309517654397557380915957006361),(1115,2892091),(1116,9150598470542459920441),(1117,708177871660773686612589207584),(1118,8681480432176133911903036615426074),(1120,1004403334365520010),(1121,131948912320605),(1122,86441553801713007995387935),(1123,1080969471201878075),(1125,94018847850526),(1126,40877493286866794838342464823359701023),(1127,10551947470165694996494),(1128,86441775180659589822799886),(1130,123705729663121),(1131,968374535870169230),(1132,11437526296992653131814),(1133,12483518599),(1134,11806461178467179749408),(1135,96718677800160054364004384),(1136,11141374097),(1137,16913318012),(1138,15436562490),(1139,16779149451),(1140,1013431976714698841),(1142,2629947),(1143,309514328670813196232205615135),(1144,76171477090079192823103640),(1145,139104396050640),(1146,127558852821175),(1147,1121523864993988761),(1148,1139548160853295306),(1149,16107421726),(1153,137454457438423),(1154,968361891486441614),(1158,67707741942639181701791799),(1160,2892097),(1161,1445708812874547232),(1166,2842939),(1167,2580767),(1168,37783211917454912755327005),(1169,29319845686888028321480733),(1170,1134987379708313724),(1171,1008886590141939808),(1173,139101174341792),(1174,15503646890),(1175,36574286084320138514333728),(1177,1187979),(1178,1544767111539646486),(1179,127004935708817),(1180,614076294640027436117242904608),(1181,3449175),(1182,1292580927314640918),(1183,138554572243023),(1185,2547999),(1190,104878779373510317423648799),(1195,3416445),(1198,14315123807345938333762),(1199,16107700288),(1201,999887088878043275),(1204,1004406083547447435),(1205,1008911880251097121),(1206,1532070),(1208,15839346875),(1209,17833722122377505911652378),(1210,50478224155869445255217178),(1212,1414163272303042586),(1213,309514329630111447007919161370),(1214,3416411),(1215,1013428127618302105),(1216,105563720204321),(1217,68010231755542662560481310),(1218,9298280537558256320614),(1219,1558296054712688666),(1220,9187586568371209511065),(1221,15503450247),(1224,121508115685522),(1226,37781108803955435071840278),(1228,127005875323022),(1229,15436333086),(1230,72845455040332552609693752),(1232,136904835317790),(1233,1135012671764398234),(1234,15436611648),(1235,15436791894),(1236,4464634533428104454169),(1237,8191327264458348617875),(1238,9076798001594171072659),(1239,1117025214578606248),(1240,1666456668978987090),(1241,1035930179480633371),(1245,16913268829),(1246,137452511010989),(1248,37783396384898949862441016),(1251,1711436585998450748),(1252,37783211994006760236449824),(1253,37783211921949166198521888),(1254,227808473500905415388657041430),(1256,1108001519159402643),(1257,1135011022429954220),(1258,3121529),(1259,15436283928),(1260,131956496654449),(1261,571983612040409045366091284506),(1262,15503646862),(1263,925724),(1265,13872496542762679066649),(1266,1135043456143368222),(1268,227056936566834),(1269,12618392688416839622726),(1270,458065623187141105205698052118),(1272,135797739929686),(1273,828762947891413043),(1274,74357793343315768850735133),(1275,1396148323836420118),(1277,37781330205429911982964758),(1278,1116976274834137143),(1279,19647258443765338347929626),(1280,139104597450940),(1281,1135013221453201577),(1282,1884387),(1283,4612231004014038630429),(1285,1359887),(1286,1085497267602423952),(1288,139104396001450),(1289,106114214789273),(1290,1532046),(1291,138554573078715),(1292,139104395952309),(1293,7084369466306188484638),(1295,13023964301730452537376),(1296,1121530463808970968),(1298,1139548160517701813),(1300,8191322748760469225625),(1301,12483174458),(1302,16174653579),(1303,14057504466034205032536),(1306,1013416029702013078),(1307,138555109056590),(1310,1441254689458290720),(1311,1116998272919207993),(1312,74357424408490929508499599),(1313,74357424408490929508499590),(1317,609133602681357523196960751754),(1319,1116998273120706712),(1320,126456051654710),(1321,136904701624507),(1322,13872514559909296537625),(1323,309514329630169990502728065046),(1325,11141374091),(1326,86871620321313),(1328,15168135341),(1329,12953493664),(1330,1855551773201891388),(1332,9298280544712330510548),(1333,9076635854410903314567),(1334,1013431976446238880),(1335,74961702850856956909060248),(1336,1116998268757483551),(1338,1013431976714641568),(1344,9076798001593970139286),(1345,37783396411922746649837600),(1346,1107986125795041427),(1347,10551929440923711389721),(1353,123708011643025),(1355,1121520016703488160),(1356,75264709082526907604025494),(1357,16926990841650492131713038),(1361,136905372786896),(1364,11141259399),(1365,86749319824808420141703193),(1367,105558351028255),(1368,29319698112917294823981070),(1371,12952510521),(1372,1414224295265525810),(1374,12765709902292852490266),(1376,900821639964467334),(1378,999886538719543441),(1380,26296202859679909463449626),(1381,16926990841650492131721238),(1383,12282085511),(1384,12987052816778052313120),(1385,1107987775264055465),(1388,1080966172666748955),(1389,139104932995265),(1390,9150670527583990063197),(1392,1013416031648415897),(1396,1008911880251703329),(1397,10551929453568162258970),(1398,9187514500331140169928),(1399,4612208486017445355549),(1403,1107989424464371878),(1408,12765561280205473407007),(1409,137455665471710),(1410,1139516820744831129),(1411,16174915729),(1412,1085491220154286240),(1413,1302667),(1415,137454793015371),(1416,1121523865530884277),(1418,1085495066498539680),(1419,10551893412126692425745),(1420,16107651130),(1421,64475265903537215234865257122017591328),(1422,114860719424487787185266717),(1423,12617998490),(1424,17833722122367609568706582),(1425,9298285045013020385482),(1426,9224457531373464690855),(1429,157787704016978),(1431,9187586566722344992982),(1432,137454457438391),(1433,1121528813870317752),(1434,1013428124329910414),(1435,32946106614362808659296262),(1436,139104932839607),(1437,106115422855328),(1440,126456052400296),(1441,1950091627960139831),(1442,12765709898993713274909),(1447,128108608643214),(1450,4612122917624928198735),(1451,9076770979996205572249),(1454,117269494288334069109948482),(1455,16510599355),(1457,37783211944481459865616416),(1459,37222278495847171376844260680000602142),(1463,9224214310052061986962),(1464,3689583028863454478346),(1466,74357129089431368774181011),(1468,1040433231030558870),(1469,1008889883777048600),(1472,203426094538802),(1473,1040432681274564761),(1474,5050916748228279694518374927663136),(1475,3689583026114675408906),(1477,126458870366287),(1478,999899733798363233),(1479,9076635854412245549202),(1480,74357461139831894129655943),(1483,5821668117791996939387748397580320),(1486,9298280544712330551512),(1488,9298280544712934490313),(1489,1269899),(1491,9150296712868308394014),(1492,11806479192865622130720),(1493,11806479192865622065184),(1494,72846488535439419074994319),(1496,1135044011805515977),(1497,37783396371375504717447200),(1498,9187482970185811812533),(1499,138554908508349),(1500,139104932913374),(1504,16980558046),(1507,16175169617),(1508,5050916748228279694518374927654944),(1509,74961333740315296645193758),(1510,86441553675610017862246425),(1511,1121530462130856089),(1516,8486367051903113371681),(1517,1108007568553402503),(1519,36574286124867380446691360),(1522,10551929453568162258958),(1523,1085481872359006368),(1524,127005942538291),(1525,7896012694752607789190),(1527,12987052816778589241376),(1528,1121531561306947730),(1529,1670883296013762582),(1531,1121523315305160857),(1532,1540281106246066198),(1533,1540281106246066246),(1534,37783396371375504784556064),(1535,8191178615430451511443),(1537,27808651527886044909617183),(1538,9335174032858675609781),(1543,12765583798203610259485),(1545,227808473500905415388657041433),(1546,1121531563320287401),(1547,8855256894083166822423),(1548,623997044508896167758241661088),(1549,138554908549300),(1550,846818694612989590738297348151),(1551,137455665397943),(1552,1035907084434268175),(1553,8191178615430451503246),(1554,12765561280206010277917),(1555,1121523865061097655),(1556,609136927448726911856063864970),(1557,11585393034690097168434),(1559,1116992773347090489),(1560,74960116147105199498666038),(1561,12550815898),(1562,58332847759922129178673174),(1563,309514329630138468605683433504),(1564,14020088505352482938909),(1566,1116992771535577142),(1567,4464548965583463874585),(1568,1126002723327918234),(1569,15436529718),(1570,10403037323),(1573,37782289539703984942719001),(1576,16980517072),(1579,136905372786893),(1580,15503540393),(1581,12953550881),(1585,1139548160853377212),(1586,86871083065377),(1588,9335178533706638016542),(1589,1008893188150403102),(1593,98416425255046),(1594,63145347823020697107979014712485896223),(1595,127005942538390),(1596,80273879416966),(1597,968361341193633882),(1598,1396148323836420134),(1600,9298028310144694452384),(1603,968376734960574611),(1604,13651113082135461191735),(1605,1139534413736353945),(1607,309514329630048393312789061646),(1609,1445686270402904102),(1611,9298167937122211668057),(1612,1121528813333258409),(1613,963870386017198219),(1616,9187564038826791084185),(1618,102265185222683),(1620,1040455771220271273),(1621,837768498281513018),(1622,999887088878010503),(1623,1085491220153893009),(1624,9799024774),(1626,194071587733554),(1627,9298280541963484332243),(1628,833266547921461338),(1631,810742502202261534),(1632,29622040279825436784189454),(1634,864790096045736000),(1635,1396217593270296598),(1637,4612231004015582208029),(1638,95118897176722),(1640,9076838540038198575238),(1642,4612208486017780899869),(1643,1004403334365667481),(1646,1121515066753458342),(1647,74357129084918423297974419),(1649,131956831862838),(1650,16980394157),(1652,16912228445),(1653,8264857502583775559738),(1655,15168430253),(1656,136355616964781),(1657,74357424408490925481934982),(1658,1116976276981891161),(1660,123155503128607),(1661,9076631350813624942742),(1664,16980517096),(1665,128108541165738),(1666,13872514559909967618073),(1667,1135012665723953216),(1671,15168135306),(1672,139103724880087),(1673,83572547919905),(1675,9298172445126060310688),(1677,1116998272918601785),(1678,9187564043223428407462),(1681,16913244361),(1682,12550873257),(1683,136902151053472),(1687,1139548160517415093),(1688,15435685916),(1689,136905372827879),(1690,137455128559789),(1691,1540350375411466262),(1695,12987016787981905813536),(1699,128108608643242),(1700,1134993974026280990),(1701,136905372598441),(1702,1121523865061089449),(1704,225324734408382979768907464733),(1709,122607896027302),(1710,15503679671),(1711,8892344075503443116185),(1718,1558295504688332826),(1719,1117015867252736089),(1722,5050916748232006472816148891484312),(1723,621511189427015803494387097747),(1725,1360011),(1726,1135030262003638302),(1728,74357424422005027328680136),(1729,752188558744346758),(1730,1080950782188978209),(1732,3615971714397513334806),(1734,9664602128),(1739,9076748446053338235030),(1740,1121531563320598712),(1741,1417358),(1742,118208171548817),(1744,1135030262003892257),(1745,37783211921949165929889821),(1748,1013430876934234265),(1749,1139535512979595432),(1751,79171347423260),(1753,26599578080275080573018137),(1757,1966170),(1762,1135044010798751913),(1765,87971601760395),(1766,1562817798295224380),(1768,8191178615430451511449),(1769,684613669787197518),(1770,9076626847212521013386),(1771,1135043453593067613),(1773,14020088512499241410589),(1778,1540283),(1779,130881606417896453616132125),(1780,1035896640617848925),(1781,1417382),(1783,9150593984536695742522),(1790,37783396384898396348194841),(1791,124806650757288),(1792,9150666051479267631272),(1797,1135039055613829232),(1798,136347831435357),(1800,9150548930945954291766),(1801,12987016787981905428497),(1802,12953518113),(1804,7969808679346279465096),(1806,1126002723126591549),(1812,1288112508703596570),(1816,127005942538418),(1818,12987642814168969183264),(1819,15503679657),(1820,123708011520153),(1821,9076838540038198714502),(1823,10201473048),(1824,810742502202212376),(1825,1004403333560213654),(1826,1126003273486409875),(1828,98967590600782),(1829,9076635854963142344851),(1830,3959676955),(1833,91269264130182),(1834,1008905284121591904),(1835,3039519),(1836,83572548182049),(1841,352295),(1844,1035930177266040893),(1848,12617964804669589348383),(1850,1116958684795772945),(1851,11585897383967863488556),(1852,968367938397724810),(1857,1121498023584800846),(1860,2398324455051618361358),(1862,122607896027271),(1863,1013416029702013070),(1864,10603683867),(1865,123315045737123898500644930),(1869,999887088878043281),(1870,16779067531),(1874,9187586568371209437337),(1875,106394770402072395923513376),(1878,12765583798204147130397),(1879,1135011022429954190),(1880,19647258443769187041280026),(1882,12986944727088460570656),(1885,1445688469694644279),(1886,2398346977999235506208),(1892,138543700123709),(1894,1121528813870096557),(1896,12765709898994048819229),(1897,9187518994583374397504),(1898,12987052816778924843040),(1899,9187527987483609186358),(1905,106394770402076797124223008),(1906,37782510941183411803652118),(1908,837753097937174561),(1911,9335174020214291865753),(1913,29319808829440772280672285),(1919,9076626847211648532614),(1924,1135009369000501275),(1926,1135039055009423421),(1927,131948911779867),(1931,1121528814003601498),(1932,5234974747),(1934,206716307021912),(1937,963870381855465495),(1938,9187500967539139477657),(1945,79171347292193),(1950,98967590600732),(1953,13651032017342168522807),(1954,37783396389387154447810586),(1956,2213875032013177929754),(1959,837722860897443871),(1961,1139535513248047272),(1964,106115221364881),(1965,1080944184179867727),(1966,16107962464),(1967,16913399932),(1969,8855446079355061403737),(1970,29319808829440770737152022),(1971,98967590600794),(1972,1116976276981882958),(1973,9150422813660022513722),(1974,106394622395774242019573792),(1975,1139547609419407541),(1981,138544975421518),(1990,53331548708889),(1992,1080947480969617441),(1996,27506309415035391927640086),(1997,124809469452471),(1998,1288131750157082646),(2002,8302034753247350628511),(2003,8191178615430451437703),(2004,940939013525957914071663075357),(2008,29319808829438023770046493),(2010,139103724880055),(2012,15436873824),(2014,8855279415932480438384),(2015,9150548933144977547322),(2017,138546787082267),(2018,102262970753082),(2019,67708037117566510790017174),(2021,75566202654122729014509707),(2027,126450682781723),(2028,4503214924862473048370571058618457),(2032,1966310),(2038,1884250),(2039,11409694859),(2040,12765561280206010277919),(2041,27808651527885493341773846),(2043,105563720712225),(2044,1135012667535400991),(2045,27808651491856696322809870),(2047,15435776079),(2049,131947905630289),(2050,8302034751047320739985),(2052,864777999538044961),(2053,123158188507169),(2054,16980517065),(2057,864795044787617961),(2058,648567828726947869),(2059,1292565532004139034),(2062,10551947467966604615705),(2063,15503335559),(2070,72846082666532452210057249),(2071,1080987063387955233),(2073,7932924208294927843466),(2081,1139537714217672891),(2083,309512515282083774287235506190),(2084,11806956639297712128032),(2087,64986552030363692074877062),(2088,963857191877664907),(2091,1950076232918024206),(2098,127008761233591),(2106,9335137963375833579550),(2107,1878051078231638042),(2112,7084369463005371957271),(2114,1414190210337841178),(2115,9335178537559492665549),(2125,619045284351858229449672007850),(2127,122607896027305),(2132,75564985011399973263483050)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457753 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bbc60783eb09f1 0x7ae4bc86a70dc2 0x3ac41383c3205e 0x5040dd88731092) (w 0x204c3cb80970ff6 0x1402281371f7a 0x5c7f0404590ce 0x13ac0144045808a)) (q (w 0xa405588d48053 0x3ae1428292812f 0x1b4c095887b018e 0x21cc7b188c31f22) (w 0x21642118045012e 0x72c5ff409790ce 0x4ac43d8151007e 0x108c4398f63088e))) (q (q (w 0x1d4c0cf886710b2 0x5063cb80450eee 0x204c1e18143096d 0xfc07e882701d6) (w 0x1ddc3a9819f10ce 0x3ae04b8797008a 0x3020a8c2d309b9 0x1a7426186d51a6e)) (q (w 0x30621189f71826 0x119425e84c31f49 0x25e435386d50dc2 0xb641b4888f065e) (w 0x209c0de80c10596 0x1d4c0cf814302a2 0x30621187fb09d6 0x204c51a80ad1865)))) (q (q (q (w 0x5040758c170182 0x1ddc42c8797012e 0x1e20a8c867008a 0x30cc51e851b04f2) (w 0xb4c0cf80091a1e 0x3044098151104e 0x3ac3fd8c170f2e 0x216404b87530282)) (q (w 0x1e643380450eee 0x30615680d90181 0x204c06082930ff5 0x1e405580b11f7a) (w 0x21643cb80970282 0x1143bb8867000a 0x12e45c3831680f3 0x26c41398271077e))) (q (q (w 0x1cd416d836307f2 0x1ba435a865b0d96 0x21cc20284fb0de6 0x212401f882710fa) (w 0x224204bc75306ea 0x223c1108797140e 0x23d404b8a99091a 0x1fc0c4846b0712)) (q (w 0x11a4165860f00da 0x235c5ff8a8108c6 0x2c405a837518ee 0x17dc7f0829304f2) (w 0x3fc022877710ce 0x354204bc07909da 0x209c3cb83c305a6 0x2c64098189037a))))) (q (q (q (q (w 0x223c11087011121 0x2a042318a99091a 0x2c40c087970166 0x3fc022877710ce) (w 0x204c7f085f309da 0x25c3fd80790862 0x3064fa81ea8163 0x1e5c4618f91026e)) (q (w 0x3fc02288670302 0x3f842f9884909da 0x1fec03c84311026 0x1160588873012e) (w 0x1e5c46181430181 0x2ea2060c81310ce 0x302075c4c91226 0x2c443980450312))) (q (q (w 0x21247f085f30862 0x25c3fd807909da 0x237444d8be4808b 0x25e3858c8880f3) (w 0x2c64098ad91641 0x5066b684e508b1 0x19d44be88670846 0x3c3c0b486771276)) (q (w 0x2f020a8c0450f6e 0x1dda0ddc4e90bde 0xb6430c832f15c2 0x204c05889790596) (w 0xab42fd8fe12086 0x3c3c0b486750d46 0x216427480450f6e 0x6ec44741cb82a2)))) (q (q (q (w 0x72e0a888590396 0x9c61dd858b12e1 0x382c44785ef16bd 0x12fc40982710c46) (w 0x72c44884d1163a 0x25f4351879710ce 0x3c3c0b4867512ae 0x216427480450f6e)) (q (w 0x1c04409415182a2 0x2244080831d111e 0x63441387530232 0x5440c483a11b0a) (w 0x1143db879710ce 0x18fc28f8b228203 0xa8c28b83d9060e 0x46424b84e90012))) (q (q (w 0x21641d480c70382 0x1143db810101ca 0x22440dd822082a3 0x26b4231841d168a) (w 0x19d41ca85f312fa 0x1d4c0c68b171fc2 0x1e5c433884902a2 0x125c27480c71e1e)) (q (w 0x4041d480e510b2 0x290a080c0450f6e 0x2ea44ed82cb13a2 0x1f7400282170142) (w 0x1141d087b71e1e 0x134401f88271e1a 0x22743cb88671122 0xa5c40985f70012)))))) (q (q (q (q (q (w 0x54608087fb09d2 0x382c3bb827f111d 0x55449080d30ba2 0x13440a888590846) (w 0x3c3c3cb88671122 0xfc41383a10f6e 0x54602281010ff6 0xe8440983c3096d)) (q (w 0x4043fd803f104e 0x1143db80c71e1e 0x6ee08087fb052e 0x19dc4be893b0281) (w 0x108c0dd81690cea 0xe843db8f0f10ce 0x4043fd803f104e 0x137c28a4141808a))) (q (q (w 0x7720ddc05906fe 0x21640a881cb872e 0x2d414942178282 0x17dc004889d08c6) (w 0x4043fd814110b2 0x2610b815100b2 0x193a0a0c02508dd 0x943284151804a)) (q (w 0x88601286b6842f 0x1b0a138c02512b9 0x9433f4273804a 0xda60128646850b) (w 0x5121bfc0250c95 0x942ab4145804a 0xef601286bc872f 0x2621f5c0251d25)))) (q (q (q (w 0x9427e4099804a 0x46012801087f3 0xffa218c0250915 0x9400043ff804a) (w 0x111e0128b5c8003 0x7b2230c02509b1 0x3c3c2584025804a 0x13a454c41ed8f6e)) (q (w 0x1bf40fd44658bde 0x1460b2805088df 0x3e92245ccf918d5 0x1641b2448d89d6) (w 0xece2f683b286cb 0xbaa258c61b11f1 0xac20f419b8336 0x107e2f6843285d7))) (q (q (w 0x43a046c1910119 0xfc7ec410f807e 0xc2e01f830a8867 0x59a25bc0590a5d) (w 0x186c38e41678c82 0x1862f880608973 0x37aa03dc07b0915 0x307442844bb964a)) (q (w 0x5ee0bd883e89b3 0x10a26fc03f11e1 0x17d45c8404388a2 0x39449e8aea89c3) (w 0x13f626b89ca89cb 0x11043c08ac1025d 0x2d9c3dc412f8876 0x35ec492443b8ad6))))) (q (q (q (q (w 0x9c2076c0ed01ee 0x82468e40f786d2 0x79c17888e30883 0xbcc3f342f1a13e) (w 0xbc60f382f105d2 0x11b62b085ed08d9 0x13fe321800514d5 0x2b3a270c00509c1)) (q (w 0x8344b684ff89fe 0x83600184ff0d92 0x8340018f9b1a1d 0x22c44a82ee89ff) (w 0x8b44d2899b11ca 0xc01f8b8f04de 0x1f40368207000a 0x8427f84e10106))) (q (q (w 0x26cc2d58ca48043 0xc4c16589f280fb 0x226435186ad06be 0x27fa045c16b0cea) (w 0x9be4d288e500fa 0x86103802104d9 0x12e188804b0625 0x3d72103c3a1104d)) (q (w 0x177420e897b08ca 0x1cc1fa82170982 0x5ac009827d0b56 0x21240b480db018e) (w 0x1b8443387dd048a 0x7ec46e86a50e1a 0xd64156861915d6 0x1a84356835f059a)))) (q (q (q (w 0x3ac44bc86a70cb2 0xfe2009cad91026 0x4c326827700de 0x5a41af82d1059a) (w 0x1a8432c86ad02d6 0x21f44bc8eb10d4e 0x4e56c88130fba 0x1be00983590785)) (q (w 0xb3619c90850c51 0xb4642582d90ed1 0xc22177ca630b4d 0xdb453185c3044e) (w 0xd6603f87468673 0x1e521e1c1151cb1 0x4540c485ab007a 0x122c7c683c30346))) (q (q (w 0x1f3201ec11509e2 0x281c3a541a39eb6 0x1ce43aa875704fa 0x98c30043c39256) (w 0x69c3cc879b0ba6 0x1554284832f0786 0x24ac58a8b3b06d6 0xb2c17b8301044a)) (q (w 0x3964509803f00d2 0x319472c85ff0312 0x8946c68752844b 0x98c0d381aa84c7) (w 0x108c5f941a7844a 0x1afa112c51b1e86 0x15ba0d3c4f1034e 0x1fc63c42638032))))))) (q (q (q (q (q (q (w 0x69c0c482628787 0x98e278803d0a46 0x39411283f71981 0x6743d142258a36) (w 0x24744c344659002 0x16a426244e1862a 0x40cc3f744c5946e 0x23ea27fc27904fa)) (q (w 0x47c47d450389da 0x147e2c988fa8a17 0x12e411786b91ea5 0x148e3d288fb1336) (w 0xcbc3d184c30e4d 0x10dc1a58a190686 0x1ebc4cd851f045e 0xd0e3208c6920ea))) (q (q (w 0x266c1a186b905c9 0x148c3d0864118d2 0xa2457b8c628687 0x1ae415c86430c82) (w 0x18241a1899b0a3e 0x13a4320850318d2 0xa64819428989da 0x24b410486d9047e)) (q (w 0xd0e276899b0573 0x140e62b81f31441 0x147e3dc87010ef9 0xa946f287a30a06) (w 0xa243dd87ad0542 0x1cea291c4ed0f42 0x13e43d284031eb2 0xe6435a86ef11ba)))) (q (q (q (w 0x1cb45b187330e62 0x37941a043998f72 0xe621a0c32f06ce 0x93a1ccc7bb13ca) (w 0x1e841a083991342 0x103c65f83430a46 0x1eec4cd88fb0a16 0x1ea43d782891a92)) (q (w 0x13b432186410f5a 0xcdc1b7428989d2 0x2d8c1b38b1903ee 0x306c15480650aa2) (w 0x23dc235845b0ba2 0x366414486170c26 0xd0632184e90c42 0xcdc0a588b31035))) (q (q (w 0xd9c6f28b190687 0x14f44b6436f865e 0x2f400643998946 0x206c24e82bf046a) (w 0x8fc0ec8eb10ed2 0x9ac2da8bcd0416 0x31c42487ef04da 0x323c45188b300da)) (q (w 0x2e5c1cc8b190296 0xd042b4856706de 0xa243218d990db2 0xf1c1d18430817b) (w 0x3fc427c84f70842 0x1b843778bcd1602 0x9f418b86a70cb2 0x52c68187ef045a))))) (q (q (q (q (w 0x190474e420b9086 0x356c746904e857f 0x93c2b6820b05ca 0x343c472814b1166) (w 0x28147f0811f057e 0x190c3208451017a 0x219205ec5fb0512 0x16a42d588671b32)) (q (w 0x2f632180bd107e 0x82e62b81f31665 0x2362d4808d0f2d 0x19ec3b4901d0f15) (w 0x127429d84f70de6 0x93e6dd828908d6 0x392411a8d4719c9 0x93c60286170ad2))) (q (q (w 0xa24321808d109a 0x82c6dd86d9017a 0x238c25c8fe0849f 0x2f605e824f140a) (w 0x23bc2e38c031fd9 0x8b447283371396 0xd442c78d0f134a 0x12e4471811f057e)) (q (w 0xb2c3208a051fc2 0x80c20783b2849f 0x2f41278503054a 0x13fc74443418512) (w 0x1b43f7881b0ed2 0x8fc1368b19011a 0xc0c62c81ff1a4a 0xa2405e824f05e6)))) (q (q (q (w 0x2b2a179c3411b76 0x1da413e830381a2 0x2c640a588b30fde 0xba415082fb1bca) (w 0xbcc172436f8596 0xd046dd836f06a2 0x2c62179c289017a 0x161c1dd84851ff6)) (q (w 0x1b47af86410b36 0xbcc11a892d04d6 0x36ec14480bd049e 0x4ec2ae42f38682) (w 0xcbc3c5881b0b6a 0x9ac0368de5114a 0x250c63e4431846a 0x1fbc2188b19119e))) (q (q (w 0x7dc036808d1092 0x8d4133892d04d6 0x323a218cdbb0c82 0x9b458c806d0686) (w 0xd4417281ff1a4a 0x36ec1b782f30862 0x2f4165824f0682 0x16a446140bd8512)) (q (w 0x7fe6dd84cb0f16 0x28141d3424f817a 0xd06320840f05e7 0x3dec47185ab1bd1) (w 0x15b42078d0106df 0x82c1528502874f 0x82c50c836e8417 0x130c12783a705ca)))))) (q (q (q (q (q (w 0x24fc7bd424f817a 0x7fa1d3cdbb0992 0x190405e824f023e 0x82c2078e54817b) (w 0x3ee42d48873023e 0x13a432080bd1082 0x2c5c1169016817b 0x2c1c2ca874d093e)) (q (w 0x82e16c830283ff 0xb942618a191375 0x21cc320811f081e 0x13a44208fb90b52) (w 0xc0e3808790849f 0x2d3c1538e790111 0x34bc24f88e7141a 0x164c25c8d01045e))) (q (q (w 0x1dbc0bf830310ee 0x52c13e81ff0416 0x217c42082890c82 0x22627482b90fea) (w 0x21dc3c885011041 0x202c6f2834b051e 0xae43fa824f0112 0x2f443a840f05ca)) (q (w 0x21cc320811f1f72 0x22627488410b52 0x2aaa0bfcb7918ed 0x7fe55888d107f6) (w 0x7fc03685930769 0xb8c2d883851092 0x206c42587691ed2 0x335c16441ff807e)))) (q (q (q (w 0x82e1da826b04b6 0x24b40bf823504b1 0xc82127cfe10526 0x82c03688d10cb2) (w 0x7fc07d8525049e 0x224321883f1036 0x7fe01f8289017a 0x130c2648a1911c5)) (q (w 0xb9415c88651166 0x3ec292824f023e 0xa2404481ff0b56 0xdbc459420b8c82) (w 0x28147f088650972 0x1bdc13b425b8b56 0x21f43ee83310666 0x22c2ae8dbb1142))) (q (q (w 0x89c207820518e6 0xb24819806d0422 0xb2c527823f04da 0x24b410481fd0572) (w 0x16a4105825b0db2 0x2f4044864303fe 0x22e01f84e90512 0x24b415c840f0591)) (q (w 0x36ec2d5811f10ca 0x1904045814b194a 0x22e2768289061a 0x2a6c15883ef01e1) (w 0xa2c3b68cf505b2 0x2372078c7f310d2 0x21aa0ffc97911da 0x7fc1978337045e))))) (q (q (q (q (w 0x1e3c04c886a840b 0x81440f86cd069e 0x103c13e8f6701e2 0x36ec43487f3023e) (w 0x8cc32088610fa6 0x73417240f18b56 0x230c320811f081e 0xfe422341cd8986)) (q (w 0x1964377807315a2 0x81626487e5110a 0x1a9c46c8e63062d 0x16a40e6420b8d3a) (w 0x132c26485ab0466 0x22c72680f11166 0x3c60448289017a 0x9ac0fb822d12e5))) (q (q (w 0x19640b5806d04da 0x212c68d881b0416 0x3da0e6c7ef04fa 0xf1c02484210906) (w 0x3ab407bc4f709f2 0x1b84377816b1602 0xaba105c4cb0cb2 0xd9c13382cb03ee)) (q (w 0x25e418b832f045a 0x89e13e869d0d4e 0x36c113820b0f15 0x1fbc0e68c3501c2) (w 0x20fc42187cb1096 0xa240458e4d01e2 0x12f2045c089017a 0x1e2c26584bf01ee)))) (q (q (q (w 0x5ac0b480e101b6 0xa2432c86e10dde 0x1f2c421883f0112 0x206a078c0bd1096) (w 0x3794197828f11ba 0x22c40280bd1096 0x3f82078c0f10d66 0x3c407bce370682)) (q (w 0x1e2a078c08b100a 0x40ca105c83f0276 0x824118823b04ea 0xafc687423b925a) (w 0x1fbc11d8275940a 0xa2407b820b01e2 0x268a078c08b100a 0x22cc0468137023e))) (q (q (w 0x21aa046cde5051e 0x1fcc3c7881f0a02 0xa3c6d589bb011a 0x379450a809b0946) (w 0xa2411d80f70c82 0x3c407b8089017a 0x1d8a046c27509d2 0x26e40a8f6b0a9e)) (q (w 0x9c41f783f902d9 0x19643778eb509f2 0xd8c10d8600817b 0x3de05e86b30e42) (w 0x130c2648a19102d 0x86e02888b28417 0x47c20782e50416 0x23458c880911ca)))))))) (q (q (q (q (q (q (q (w 0x224144864101e2 0x33ec16340898116 0x52c400408b8c86 0xdfc074408d903e) (w 0x1cc46788a300ea 0x3d1449589ba80eb 0x39543ec814b04fa 0x298c405832f10ea)) (q (w 0xc74509836b0956 0x402c42f87af0312 0x13a427680890916 0xae40f38e5481d3) (w 0x149407d8fb9049e 0x13b427480890916 0x3a627480e90fea 0x2242768c5b2015))) (q (q (w 0x3d3c3d140f189d2 0x8ec7488f488477 0xb2c12b826703ee 0xc74531836d0b4e) (w 0x1a40c48a13065e 0x3c4805824f807e 0x13b404484e901d2 0x3c40cb80e881e3)) (q (w 0x3962044c08909da 0x1ee01e84f100f6 0x1d32074c31f0edd 0x3a43c8819f1266) (w 0x67c3a6808f00f6 0x3a40c480890f22 0xc8c114408f80f6 0xf7a078c08906ae)))) (q (q (q (w 0x65e2f78bb10886 0x145c015805309be 0x23c24681890112 0x8a638089de80a7) (w 0x14c24a81cb09bd 0x14e015808f0312 0xdac03f80f11d5d 0x23c01580531526)) (q (w 0x150c13340538312 0x112421e861108be 0xf9c1db90051b02 0x95c12e84950bde) (w 0x2241aa84df03d2 0x23e549836b0542 0x2cec0c58d251e79 0x1ec074808f068e))) (q (q (w 0x6241b582a100a6 0x5cc289407b9526 0x6ec205841103ba 0x29740c4808900f6) (w 0x14e029848b00a6 0x145c5368d230835 0x22424b85130066 0x2ea03dc18900a6)) (q (w 0x3bc37a800f145a 0x10f4536863f0536 0x28c28b81e30896 0x624289807b1abe) (w 0x22402984971c72 0x3a60448644811f 0xe00180bb0de9 0x2241ce81ad001d))))) (q (q (q (q (w 0xebc07c801e801f 0x15d458a8003001e 0x38e404780e90be6 0x65c6af80a314da) (w 0x78c225843d0066 0x125c289851700f6 0xe044818900a6 0x3e59d861f06f5)) (q (w 0xdac4e9893302a5 0x125c28b83071526 0x26b471c800f0112 0x22424b851704ca) (w 0x3c2f98fe0801f 0x125c0448517082a 0x2242898033001f 0x62402984970006))) (q (q (w 0x62450980528007 0xce12581e0803f 0x3cf465f81911ca9 0x271c5a1873280f7) (w 0x2cec6d0823b09ae 0xc0403d87b91256 0x1a40c482cb05fa 0x316c1978053007e)) (q (w 0x38543be80030f5e 0xc00f807a811f 0x407c4d681e4803f 0x2247dc85f31266) (w 0x99c2f98c2880f7 0x2242d58795145a 0x1ec0c8878b007e 0x17042de832b0922)))) (q (q (q (w 0x97c12b808f00a6 0x7e62d801f0006 0x7c04781910355 0x934001801f1eba) (w 0x32001c003064a 0xac495815b1156 0x224514890500ae 0x6240298003160a)) (q (w 0xbf41078e52803f 0x95c133407b807e 0x83c03d800d06d6 0x28a448280570be6) (w 0x9341b682fd0112 0x14c0c4803f0006 0x3d242848cea80f7 0x95c6ce826703ee))) (q (q (w 0x321c1658137065e 0x9341b682fd001a 0x2cc05c803f00d2 0x14c044807b1452) (w 0x6241b580030312 0x1cb44ea8602811f 0x2e4231892708d6 0x4ba051c0f50112)) (q (w 0x28c217837d158a 0x15c07a80890faa 0x316c19780a38ba6 0x1ec04789250de2) (w 0x15c1b682cb0602 0xc5148189120a 0x7e00f80530112 0xc00f80831209)))))) (q (q (q (q (q (w 0x612001c18900a6 0x41404181890112 0x1d0c0cf8786803f 0x2f6443840539a26) (w 0x23e232880a80f7 0x225205dc4972015 0x3fda074c01f0006 0x7c00180e9005e)) (q (w 0x7c0018ff6805f 0x4b44c8851281d3 0x3a407c84971c32 0xbc00281890112) (w 0xbe001900a800b 0x81a002c01f000a 0x3a64b5801f8b52 0xc1e68d9d0d7d))) (q (q (w 0xc029831e81df 0x2cc05383ac81e3 0x2cd40c0805702b6 0x62404480f101ea) (w 0x145a053c0ef000a 0xf0a078c1890112 0x3bc46a800501fe 0x311474d4005814e)) (q (w 0x140c480770112 0x3fe43dd4005814e 0x1e140c787a280ef 0x23ec2d48aae814f) (w 0xc2b980ef8742 0x1b0207cc415000a 0x3e444a41018202 0x344207cc003000a)))) (q (q (q (w 0x3e480541058112 0x3c60788003000a 0x25fa07cc8531051 0x16ac03d412d8312) (w 0x402a097c96b00f7 0x3c6001800501e2 0x3c20a9c5a912d5 0x2ee00280030176)) (q (w 0x262d480090345 0xc00280bb1fed 0xc08a8ff6800b 0x2ec096831e8177) (w 0x7c40d40bb805e 0xc01780bb082a 0x3ba00fc003112a 0x7c7fb8497205a))) (q (q (w 0xac01780890006 0xb3c3004003800a 0x7e3778472800b 0x2294147835106cd) (w 0x13dc37782268057 0x2fc00d85c2805f 0x18442f18a688177 0x16ac09940ef8c86)) (q (w 0xaa4174831a81e3 0x185404486430c82 0x190c17482010502 0x2edc4b48dd4822b) (w 0xa0408a82c10c2a 0x190c1748f6f176a 0x4b604481fb0082 0xb7c5d481a109b5))))) (q (q (q (q (w 0x88416d86530dca 0x22641e486ad04e6 0x34c08d88a31fe6 0x80c15285a68323) (w 0x4cc51086911666 0x2442d485ab1ec6 0x4ce0448d6f08d6 0x2240fd847d0949)) (q (w 0x46c1f88456832f 0x21a4425893b0846 0x65c23e80d30cee 0x2240fd83b91f7e) (w 0x134a0cbc13309d6 0x824063905118e6 0x16ac19b877513b6 0x1dec3b487650296))) (q (q (w 0xfc10681970eda 0xee47df80590c86 0x4cc275808903f6 0x46c1f884e4832f) (w 0x21a442584230296 0x231472b8632833f 0x67c23e876d0ef6 0xee40cb8e111162)) (q (w 0x13ac02c8fbf03f6 0x269a0cbc0890266 0x6b604481a19aba 0x1dd20ddcd5d0b7d) (w 0x11f43b485ab1aba 0x1e620ddc1ad0376 0x21a444984231896 0x72e044804108fa)))) (q (q (q (w 0x128c257851b1655 0x1db43bd84230ba6 0x1041dc81cb0ef2 0x1640cb81bb1c22) (w 0x65e044813309d6 0x16a4172869110b1 0x22441e846f134e 0x4b60cb846b025a)) (q (w 0x6ee4668245087d 0x1f6c19b81910296 0x824412887911ca 0x190c2d485ab130a) (w 0x34c01f805909e2 0xcdc0dd81908397 0x1f2c42688051036 0x108c0e58ca51086))) (q (q (w 0x13ac02c84f10c86 0x3ffa0ddc0d3007e 0x6ec6dd883f1666 0x16407782e919ba) (w 0x2b6455188e48377 0x18c54341cb8296 0x108c06985a90396 0x352c12182e480c7)) (q (w 0x2fc402881b0322 0x108c03188430f96 0x21920c8c01b09e2 0x36ec41f85ab1546) (w 0xfc00d81bb0322 0x3bc6a682e48323 0x16432089a10a16 0x11ac08a41bb89d6))))))) (q (q (q (q (q (q (w 0xa5a08ac13309d6 0x45417281cb83ce 0x11ac0dd81910446 0x11c423d81970266) (w 0x15844724115825a 0x41da0c8c14b15b2 0x2a1c272867507e2 0x6ee2d484230322)) (q (w 0x3b5c0dd8f171b75 0x13a0ddc5a90b56 0x9f442384e50a6e 0x20143f785610846) (w 0x6ec65280bf107e 0x5ec43241bb89d6 0x2ec07785ab00c6 0x16400d80890376))) (q (q (w 0x3bc6a583b280c7 0x268447d850b1336 0x19484d41bb8c82 0x1963218641047a) (w 0x13ac02c856100cd 0x38dc015830483bb 0x5ec21181dd0c2e 0x190c32085a9057a)) (q (w 0x6ec03180650112 0x4b408a801b09d6 0x11ac0998059032e 0x158419482e48057) (w 0xac05f80bb1a96 0x190408a806300ca 0x13ac0cb81bb025a 0x11ac099801b00b2)))) (q (q (q (w 0x1da42d4848e8057 0x4cc00d81970056 0xee40c587988057 0x7c4409406388fa) (w 0x130c0c88c1311ca 0x4562d689d880cb 0x4b64d281f1104d 0xb943c790a900c9)) (q (w 0x306403482f900aa 0x62c096803f1a4e 0x18c5ce81bb032a 0x1643218641023a) (w 0x1464044803109d6 0x11ac00d802b0312 0x1d6202ac133022a 0x3fda031c4231996))) (q (q (w 0x1de40318fbf0702 0x1da42d5877503e2 0x1543bb876d0ef6 0x6240188519022a) (w 0x6c23580890056 0xae09984eb00b2 0x15654381370b89 0x7ea031c08909dd)) (q (w 0x16fa032c0890342 0x3d943cc411d802e 0x21a408e87b901a6 0x4b6015806510ea) (w 0x1ad433d86690021 0x238c19b8c3e8267 0x23944d284b906de 0x18c00b8a051fc2))))) (q (q (q (q (w 0xbca0c8c12d007e 0x19040c88063002e 0x52409986d68323 0x34c39582e308aa) (w 0x6c43d788210846 0x6443eb886d10be 0xac032803f025a 0x1ee4779879880cb)) (q (w 0xac43487fd023a 0x47604480650082 0x4b640f808d0e55 0x8ca099c93517f1) (w 0xb641c281918b56 0x28147f08c430972 0xac08e8063002e 0x441a4411d80ca))) (q (q (w 0x202c35686650cf6 0x52c0a485070dae 0x22c416c84d90246 0x1fd4211872b1352) (w 0x217c0d887af10ea 0xac08e87d710da 0x19604480650082 0x27dc1f6801f0d39)) (q (w 0x6c4245401f9b66 0x196032811d807a 0x7ea091ca1f03f1 0x65e0448041035a) (w 0x19ec45180551029 0x203c3dc86d701a6 0x4b43d2405590d2 0x68610e8a3e825b)))) (q (q (q (w 0x1e843ff8dfd0f05 0xb8c0d041ad8fe6 0x2fe452a886a8343 0x20220eec6d70e46) (w 0x22ec19b81e58aa6 0x872096c12d06be 0x1ad433d812d147a 0x15402c81a103ba)) (q (w 0xac03284eb032e 0x1e8a096c03f0112 0xcdc35a81e7947a 0x2e9c52a8bfd0e46) (w 0x4b406987bb0f4a 0x22402a81ad007e 0x1940cb84eb00b2 0x79445d412d8056))) (q (q (w 0x27dc05b81f712da 0xb640ee867b0d3e 0x13ac02c808900aa 0x1940cb812d01b2) (w 0xce444740558056 0x6c07c803f022a 0x2de0c4806509d6 0x3e641581950f75)) (q (w 0x4192096c1a10aa5 0x1c641c487351362 0x29544e087b50343 0x4b4063811701a6) (w 0x101c21185ab01f2 0x164015803f088a 0x194044803109d6 0x4b407c4117816e)))))) (q (q (q (q (q (w 0x2dc0188059088a 0x13ac04481171162 0x26a46dd40f980ca 0x1a407c8339098a) (w 0x16400d80b7022e 0x224018818900ca 0x38c4617405580aa 0x192430182790596)) (q (w 0x1b44367870b0e32 0x1dd42118bf90ba6 0x1963b687790b56 0xb2c4e081a10c05) (w 0x16ac2e9877518ee 0x1dac3bc802b0846 0x22c402a877b0112 0x1dec3b48065018e))) (q (q (w 0xac3b6806300b2 0x1543b280890ed6 0x5b41048a0a80cb 0x16ac00b8774816f) (w 0x15403280f98ed2 0x22407c84ee80cb 0x4b602a8059022f 0x1b444be8b450eb1)) (q (w 0x1d6c458842317f2 0xfc044876b0056 0x4b43b6877b00ca 0x15602a80f900aa) (w 0x1964048ee5102d 0x3e60bf8beb1c61 0x1132096c16500c5 0x3e647f6416d8c86)))) (q (q (q (w 0xb9417480f911ca 0x154015816d041a 0x2240fd80d302ca 0x2a8c7cc837481f3) (w 0x154015808902f6 0x6c08a832903de 0x34c32080f9025a 0x4207cc08903f6)) (q (w 0x19a41698a870292 0x1f0440686b50cf6 0x3e6436b87e91002 0x420b6c0d317f2) (w 0x51c33386590d5a 0x27dc565869d02b2 0x1fcc40482d304fa 0x5b43e98861103e))) (q (q (w 0x2240fd80f901a6 0x18471840118056 0x15402c838b0112 0x343c82882c480c3) (w 0x28140bc82e505d2 0x224321838b00c2 0x72c02c801b00aa 0x1860088165025a)) (q (w 0x22b207cc3991621 0xac07c817b095a 0x22403080410022 0x4403082bd00aa) (w 0x1862b08b108023 0x1e8445882d3003d 0x18422087af0f46 0x268430480ef0482))))) (q (q (q (q (w 0x15401581ef11f6 0x5c3d480890f56 0x1a441018cbe80c3 0x154044806111f6) (w 0x4400b87a5002e 0x16ac5aa886480c3 0x41878b1a81df 0x14dc02685cf06d2)) (q (w 0x261c36380cd01ae 0x108c5fc8bfb0a7e 0x3bc3e5883f108e 0x1cd44ab82950a4e) (w 0x1bac35a86cf0db6 0x238c27b86f30dd2 0x13ac0d884b906de 0x266c4d389a51fc2))) (q (q (w 0x18450280110056 0x5c57440018112 0x90447d40118002 0x16400d81bb1342) (w 0x3b4c0ca804d89d6 0x154008801b022a 0x6544d240118002 0xf47dc84eb1336)) (q (w 0x322000c0010022 0x224321864105f2 0x194405401180aa 0x19600b806280c3) (w 0x3a4429d8043044d 0xaa44dd80610c2a 0xac3218367068a 0x4402a82f90082)))) (q (q (q (w 0x10e01f80891162 0xdbc06c86d3107d 0x6c462188e301de 0x10401580110086) (w 0x1940448001007e 0x3f8464c84388023 0x401f80550022 0x904599401180ca)) (q (w 0x2a4c3a940438ac2 0x2fc6dd88ad00e2 0xfc020802b0086 0x45402680890002) (w 0x2c2015c0550022 0x2bc10187fb114a 0x13401582cb05f2 0x16402a86411b8a))) (q (q (w 0x4427588b1022a 0xae000803f0112 0xac7f0810d082d 0x4400080550c86) (w 0x1e3a015c11d0023 0x13ac00887ad0316 0xbe4021806680c3 0x13ac02c8001007e)) (q (w 0x80c033404380aa 0x108c08a8043015e 0x10402a8dc500c2 0x1640448001007e) (w 0x3f82015c02b09d6 0x154321802b082e 0x600080110312 0x45a008c03f0819))))))))) (q (q (q (q (q (q (q (q (w 0x2a8c3bb402b8002 0x1dd400d8055022a 0x401587690b56 0x2243218b2e8003) (w 0xac1018f248057 0xae0008bf71666 0x552021c35b056d 0x32a470040558276)) (q (w 0x19e085886680c3 0x169a038c0dd095d 0x2c600088c10186 0x18545d081711c91) (w 0x3a0c1c38ca10472 0x205a061c0010c86 0x20244028def16aa 0xafc0eb40c983f6))) (q (q (w 0x390c1728a850116 0x281469a84ef01e6 0x16dc044864100ca 0xe12066c0010c86) (w 0x12e40c8884b1a36 0x33404484ef006e 0x1947dc8065140a 0x1f3411f83da819b)) (q (w 0x35e3208d350186 0x11ac06b80ef1715 0xb94143829f179e 0x3cc1788ad3058a) (w 0x34d432182f50b6e 0x13bc0fd86410002 0x35e50284b90112 0x108c2ca8b0f0a7d)))) (q (q (q (w 0x64441f80c31ef6 0x7ec50284b90c82 0x35c01b8fb90112 0x1945028d3509de) (w 0xde06680890c82 0x13bc25180f30761 0xdc066c0010112 0x19450286411a6a)) (q (w 0xafc0ec858e806f 0x390c32182e5150a 0x190c2db800101e6 0x2814677808909de) (w 0x3f8206bc00100ca 0x3e6201bc065006e 0x298406640dd81ca 0x3360328a0501ae))) (q (q (w 0x126c51b8b070185 0x64441f8d9b0972 0x58403f89a51fc2 0xdc0328a05034e) (w 0xde0328fb9019a 0x196165829d0ad5 0x21ac3ff88c5102d 0x1e0a061c7ff095e)) (q (w 0x2c2066c7f31da2 0x7c428c40b1857e 0x3b40bf40d78952 0x213415580010412) (w 0x3b601b808900b2 0x2a409b823d1881 0x24ec22c83f11ada 0x39433a867712fa))))) (q (q (q (q (w 0xaac07687ff0186 0x1640448641109a 0x2a60cb8423006e 0x173c03690570e21) (w 0xb0c11f82791332 0xb9c460851b018e 0x8240578cd10116 0x190c320811f0d22)) (q (w 0xdc10680010112 0x24b2045c1970846 0x22c05f8009047e 0x152045c037041a) (w 0x1ff43cc8e0d01ca 0x3341fb8e7080ab 0x19ec36a86e101c6 0x174c2e487110e1e))) (q (q (w 0x146c061c42300aa 0x33604580a9032e 0x3f140a080dd0f05 0x261a071c4cf09a2) (w 0x7d437c80e31b9a 0x30c028801d0a42 0x205202ac42300aa 0x152061c0e5033e)) (q (w 0xdc02c80cd0946 0x22c0548531032e 0x2a4254802a8153 0x24e2015c0370002) (w 0x15542b08a371d92 0x164015881b0176 0x1ba015c08b006e 0xac41387fb03da)))) (q (q (q (w 0x45427580590116 0x83471d402b806e 0x2c2037c0890c86 0x3f84320811f140a) (w 0x7fc3c1408b8056 0x1e0a054c3371996 0x3a942e889210e3e 0x16fc0bc82e505f6)) (q (w 0x23940a583370152 0x3f8408f808b0946 0xac50288e3134a 0x432186410846) (w 0x65c01b80590036 0x22e65c86d88057 0x47c2d588650002 0x2ee6dd8641107e))) (q (q (w 0x1c64fd80711011 0xb2c16a829d10d1 0x2ec3f98f2300e2 0x20fc43585ab10ca) (w 0x224015881f1b76 0x65c01b80590002 0x13ac02c80768057 0x37fc17386d880e3)) (q (w 0x224320811f0d22 0x22037c06f0002 0x82403780bf1af6 0x2c2037c037041a) (w 0x1bc5028fe1023e 0x13ac053406f8c82 0x6c1cc85c280ef 0x1bc034822500ee)))))) (q (q (q (q (q (w 0x1de0158037032e 0x7405385d30e3d 0x62406b8a7100a2 0x1a403880010036) (w 0x13ac0cb802b00de 0x1dc251803700b2 0xfdc0b7407780de 0x1b546208459026e)) (q (w 0x1c44387823d0cf6 0x146c11285c91002 0x1bc03480e50c82 0x29e0cb84230056) (w 0x944a6879f1ad9 0x29c2518801011a 0x1dc3e288290ba6 0x14c40378069032e))) (q (q (w 0xac0c480d700e2 0x2bc000801b00b2 0x190408f80890d22 0x960158aaf006e) (w 0x81a038c3370e3d 0xac08a84eb004a 0x331c7524025806e 0x174c35285bf0cae)) (q (w 0xcdc38f89790ba2 0x269425188e50296 0x190c0128a0511c6 0x39401b80590002) (w 0x65c015806f00d2 0xdc275802b1302 0xae46f81e6804b 0x9e43d188cb1c39)))) (q (q (q (w 0x255c32486330c4a 0xac35686af0e6a 0x1e8403285c10b16 0x6c000864100de) (w 0x23ec3dd87a51336 0x1ee40cb87ad0846 0x9402c804d13ca 0x2252015c03709d6)) (q (w 0x4460823f1fde 0x1b5423589ea80cb 0x5340a78519094e 0x130c26784cd0e1e) (w 0xcdc17686330e3e 0x1bc1ae87a280df 0xac0c4806500d2 0x1ee44f28691015e))) (q (q (w 0x1ea43dd88fb009a 0x1e743d2850b0f5a 0x65c012899b0f62 0xdc00d805909d6) (w 0xbba012c0890c82 0x70c509801b17ce 0x3354409401b8002 0x36ec26281ab1122)) (q (w 0xf441548989022a 0x22401f80410c86 0x9400d800100b2 0x97c47380088057) (w 0x714133836b0046 0x190401580af046a 0x2fc00081c31426 0x8e09680250036))))) (q (q (q (q (w 0x284c32088a506f5 0x4b401180010386 0x3342011c165004a 0xc041b34007800e) (w 0x169c33c8257135e 0xae000803f1682 0x94011801b1fc1 0x3bbc3dc4023825a)) (q (w 0x3ec43dd846b08ea 0x108c13e84cb0a0a 0x1eb43d087a30efa 0x22401f80410f5e) (w 0x17fc00080250046 0xde000802505ee 0x3a4475686e1044d 0x1e843d1877d0846))) (q (q (w 0x10400b87af0f5a 0x8c0448025007e 0x1df409487b8802f 0x30543d787ad0f46) (w 0x104321802b1156 0x8c0448025007e 0xde00b80370002 0x5e01b80171fc1)) (q (w 0x943d7824f18b5 0x17fa01bc0010046 0x9400b803705ee 0xac7f0404d8002) (w 0x940c48a13009a 0x400b80370032 0x40da80a4802f 0x60318025002e)))) (q (q (q (w 0x4275801b11f5 0x2052000c023004a 0x2e0a00bc7e9121a 0x3b54425401985ea) (w 0x1a1c04e401b9a7e 0x9678e88808047 0x1ff4449833712f1 0x31c4ed402b9052)) (q (w 0x1360b28980806f 0x16602880371f39 0x15fc14c856304b1 0x24cc36c82672066) (w 0x2e3a031c2091bd6 0x66c06389dd0a1e 0x8242fa81650e82 0x1940318b3080cb))) (q (q (w 0x2f0406488170992 0x19600085f51016 0x3ed2037cd970865 0x17445940778002) (w 0x3ec037408990ea 0x1d5c77186f7192e 0x40a5808910ee 0xd841658be880df)) (q (w 0x228c33a86a310aa 0xf948198c96814b 0xd8c18b833304f2 0x99c165822d06be) (w 0x1bc56889330db2 0x1ba405288770fca 0x226435188a70d5a 0x14c445186750cee))))))) (q (q (q (q (q (q (w 0x8240fe85f50b5a 0x1940a580770112 0x1574043827680df 0x143c3f288850422) (w 0xcc412c806d0596 0x31dc5c783370666 0x276c10c817f13ba 0x5946f5806f018e)) (q (w 0x8240fe85f50b5a 0x19603b80650296 0x1764039847f0179 0x82c44c86ef09ee) (w 0x10dc65586ad0d66 0x1f0440681250d72 0x120c23f80f680df 0x2f7c19e833f0292))) (q (q (w 0x174c26489cb1166 0x1fa42d2806f102e 0x20343e08801102a 0x1be2d685311016) (w 0x1ae40928add1105 0x1ce43a87fd1166 0x286479e81250f05 0x21e45984c30996)) (q (w 0x1fd40ff83350f21 0x21e0a586b9010e 0x1ae466284c31449 0x494459861b0b26) (w 0x1cc04387eb1042 0x1ce032806f0296 0xd8c63e82130045 0xcc410286b30d3a)))) (q (q (q (w 0xb540ff8acb0666 0x1f9444287ff04fa 0x8e0a588b30992 0x21dc3fa833703fd) (w 0x22ca011c14b0046 0x208441580878992 0x52c03980890046 0x8e298806500de)) (q (w 0x1b641338deb06e1 0x55a01ac209006a 0x3944a684c107ea 0x108c0a5803500d2) (w 0x2254574808f0ab6 0x59401180030062 0xcdc01b80a48047 0x18c04240378296))) (q (q (w 0x9b41338d7b05ae 0x191401080638412 0x19600081650bea 0x1be50c837906c9) (w 0x4948438dff043e 0x1ce30d84b90d72 0x1e14042cfc50a01 0x20543f48073102e)) (q (w 0x22603280231002 0xf1402d853d04d1 0x12d412b89bd1a02 0xd941bc8a190c76) (w 0x1ae4843821f00e6 0x16e30d85930972 0x233c70683f5097d 0xac35386590dc2))))) (q (q (q (q (w 0x1d2015c14b1126 0x376c21387330cf6 0x1ffc3c180550152 0x52c17182d50f7a) (w 0x1e0c050904680ab 0x7fc1af87bd0ffe 0x16b402a814b003a 0x1c043c340558056)) (q (w 0xac02a87eb1056 0x14c4032808900b6 0x32bc44a402b8046 0x594011802b0312) (w 0x226402c40238002 0x1db41718ba90d5a 0x37ac43583370116 0x20242fa82091782))) (q (q (w 0x1e3a015c00110d2 0x10dc35686a10352 0x118202ac7f304fa 0x255c3a4814507d6) (w 0x3840ff83a5086a 0x138c49789cb0d5e 0x174c46f89fb066e 0x1fcc16a805510d6)) (q (w 0x202443087d30056 0xae40f804d10d2 0x237c42640238046 0x206c402884b0fde) (w 0x1560008bc0809b 0x5944028ca50399 0x1fba02cc0770046 0x213419b803703fe)))) (q (q (q (w 0x206c4028ca51096 0x8c02c806582ca 0x162c517862480b3 0x1d62e983370b82) (w 0x2aba015c0590055 0x24fa011c02b0046 0x1dc0118065006e 0xae0118b191b76)) (q (w 0x52c3fd88c703fd 0xde2d4802310ba 0x212c3f7811303fd 0xac58c814b006e) (w 0xae0118dbb0046 0xac0118165040d 0xac0b28152806f 0xb2c1594059806e))) (q (q (w 0x38c435a87190e52 0xcdc13c87110e6a 0x28dc426804f0b92 0x402403081190a36) (w 0x28ac2d4884b080e 0xc401181650846 0x16401b802b0006 0x13e01581651302)) (q (w 0x46451b80711099 0x52c2d484072012 0xc01881651456 0x16402780691b76) (w 0xae0158023006e 0x2b2433a85fd012d 0x257a01bc0dd118a 0x13e2011c0230056)))))) (q (q (q (q (q (w 0x223a015c3fd09aa 0xffa00dced50036 0xac568827308fe 0x8247258efe8057) (w 0x8c472404f8bea 0x8c50284b880b3 0x1962fb810880c3 0x3f82038c001071a)) (q (w 0x132030c0610046 0x1ad40fd807114a2 0x195439982d508ea 0x16fc2e989c71396) (w 0xdbc47288e3066e 0x13603080231f72 0x1b6c4ab8c7506c1 0xcdc35686af0d42))) (q (q (w 0x1c601185be80c3 0x186c2c983d90c75 0x28641a94089847e 0x12c469a80890a1a) (w 0x8c502861b1422 0x11c5b84089809a 0x8c04488e28117 0x2722044c0231fc2)) (q (w 0xb8c4eb408f8b16 0x144420a81c6812f 0x272c23584c30a26 0x174c0b280971766) (w 0x1d204bc001066e 0xca050c00111d2 0x189c1e9826f03a2 0x2eac35789570c4a)))) (q (q (q (w 0xb7419b85d30b5a 0x210c5c3403385c2 0xc546108047048a 0x196c0b2807d02d6) (w 0x70439980a58cf6 0x11ac2c585170c4a 0xcdc2e980750b82 0x1d600082e105ba)) (q (w 0x7840e981d50b95 0x189431383d304a2 0x105405287110e66 0x16b40b2803300ea) (w 0x16404b83370ba6 0xb74011804d0112 0xdca019c07105c2 0x42140e9827b072e))) (q (q (w 0x1f41898601082a 0x226435088a70142 0x1ab435884c307a6 0x2ea44e589c9086a) (w 0x16419b80331766 0x8c0b280710ba6 0x8c7f08089009a 0xcc01189a48067)) (q (w 0x3840238b368067 0x5ac18b8abd0c46 0x196c370872902d2 0x1c4438787350cf6) (w 0xe8c1de40478992 0x8bc80989ae809b 0x2aba02cc1250b26 0xcc011818f1a62))))) (q (q (q (q (w 0xcaa019c023134a 0x186c47982370bbe 0x45dc40718b26 0x226174828280eb) (w 0x191204bc0011671 0x12645d040a18002 0x29e0008c1e814b 0x1c62b085ed00e1)) (q (w 0xb2c2e8808f1a65 0x1ffc5998a21066e 0xddc1d5408f8a76 0x2a600085ef0c2e) (w 0x3e72057c5d10a95 0xe540b985130d36 0x10f427340b18002 0x1a6c231851314da))) (q (q (w 0x3e7405dc001018e 0x2c62f684950162 0x2f627d81f92005 0x12742a58b8108c5) (w 0x3440fd87690602 0x201413e80c701ca 0x374c42540bf8002 0xac0fa8cb4819b)) (q (w 0x174c434402b8df6 0x30d206bc5cb10d6 0x38607280dd80a2 0x1fcc1cf858d1165) (w 0x2132071c03f0fde 0x3b642588490452 0x13c402889bb005d 0x13e41f7883e805f)))) (q (q (q (w 0x1b84377816b02ce 0x30d411380c70cb2 0xbc23580511376 0x3840fd89031a22) (w 0xbe00080e309e2 0x86a00bc4f1002d 0x5c68888170992 0xfc0178809100a)) (q (w 0x30a00bc00102ca 0xbe0a5827d006e 0xde05d84970751 0x6ac01b89951ebd) (w 0xbc0fd85f31a22 0xfc3038dbb04fa 0x2c6400080171eba 0x344418188768177))) (q (q (w 0x217c43a802f03f6 0x400b803f0fea 0x1ffc0e18364805f 0x108c3958ccb0ec2) (w 0x38a2061c03f0f06 0x107439984630cf6 0x34443ff8ccb1bb6 0x1e0c06181fb0be6)) (q (w 0x14ec3fe87f3073e 0x401780bb007e 0x1e3a070c0e10187 0x1cc4358037132a) (w 0x30d2071c5f304fa 0x38c0a58bc1006e 0x30c07081fb0be6 0xbe00080bb005e)))))))) (q (q (q (q (q (w 0x108c0288fc502a9 0xfc3f4880901ca 0x1c142aa80048187 0x162c12985910b7a) (w 0x12fc31186270796 0x19dc4be8957114e 0x1447e28f9d0cea 0x30c0fd85f3006e)) (q (w 0x202c03988170ba6 0x1f0440a88090fd2 0x2ec2d6802f101a 0x10b2002c017007e) (w 0x5e0b281fb01ca 0x1da40238301015d 0x52c06d80d1017e 0x5c21687cb04fa))) (q (q (w 0x3d741d388b3109a 0x2f0401f860702ca 0x5e0008dbb0296 0xfc43518c2b1099) (w 0x2314272811b0cea 0x52c0b2842301ca 0xdc115402f84fa 0x5c01781fb0162)) (q (w 0xfc3038dbb0296 0x400285ed1782 0x16002841f1632 0x2e1a00bc4d10a09) (w 0x12410a8291048e 0x27dc4bc83170e2a 0x1a7c32d897d02de 0x1b5c36885210cf6)))) (q (q (q (w 0x11ac0bb8bf91b12 0x9f4001803101ca 0x2fe2023c14b00d2 0xb2c36a89cd09e6) (w 0xc0188e15044e 0x3940a5803f00d2 0xc018803f00d2 0x1458c8f5d1b76)) (q (w 0x145453a841a8093 0x179422e40518002 0x36ec02385130986 0x1a400180310312) (w 0x40028049007e 0x130c4f68c1880e7 0x36ec0a580470a26 0x6240398bb90bda))) (q (q (w 0xc401f806901ca 0x402480050006 0x1260c68784808f 0x1e62023c0471631) (w 0x2c5476685550262 0x8b462c85a7024a 0x1a8c4bc83110272 0x27dc5a186990e46)) (q (w 0xdac53182cb065e 0x3940c4827d1c2a 0xc018803f00d2 0x202a039c047000a) (w 0x140b280730476 0x169c12f8bac80e7 0x8b462c826704d6 0x27dc34c86a30622))))) (q (q (q (w 0x298c1b6832f0596 0x3940c4827d06d6 0xc018803f00d2 0x2be0398047000a) (w 0x12458484150e81 0x6240238073015e 0x3f84002c001000a 0x140b2807c808f)) (q (w 0x13e404c8dae8093 0x1da47bd88e3037e 0x96c25c88430f96 0x31f4165836d140a) (w 0x7dc18b86a50cae 0x1b4135826d045a 0x34432c86ef02d6 0x11c13e8c35044e))) (w 0x24c049000a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,223),(1,1761313),(2,127006546542623),(3,609136323133382030689773617318),(4,1080987614889164879),(5,98967590600843),(6,98967590600851),(7,623989789810154215834960208017),(8,15436619949),(9,594267438039958051683962191903),(11,4612095891077415190557),(12,1121523313090486425),(13,106394622792065170369339424),(14,138551351525437),(15,16118674516362671603517557238237700118),(16,1499271),(17,1117019714067316767),(18,206724829847640),(19,135801901146166),(20,123705729695889),(21,67793163385847718096314208583464402976),(22,711652313672458273),(23,623977998208143005827786342431),(24,14362001441),(25,136352328269855),(26,1085494516071473297),(27,623996137039741171439149244439),(28,139103053152289),(29,127006143774879),(30,6509830169),(31,1581239),(32,14362787926),(33,94904366481329547322515505),(34,131952066846832),(35,131954348867615),(36,58337533422082880771981343),(37,1414163272303001611),(38,33853944740284237334806572),(39,8523233532751855566982),(40,8855450586256713711760),(41,864774701002792985),(42,2072822),(44,76473708761179822157676599),(45,9335169526511276138678),(46,1135043460572577885),(47,137454121345163),(48,794795287732159825144460042271),(49,9261351019518266425478),(50,118209983733895),(51,594247792442099596583349182496),(52,12214255649),(53,9298280541963484414166),(55,1139543211977146549),(56,1139547611097522321),(58,16980582631),(59,16980435127),(60,299607786041985620508739362830),(61,8486511185786644848673),(66,460551478010429251127202807837),(67,37782510941178460310331418),(68,1121514516997644435),(69,3689583028863454478351),(70,864793387331739675),(71,5111783787106088913445938946031648),(72,1008923974476439630),(73,9334921783996650299422),(74,5091456803499371689399983711412377),(75,16980582583),(76,309515236545769524621889232925),(77,5030498141343689653481935330533408),(78,93702598165047054264844328),(80,2048246),(81,22472985221878610789338553561359903413793137852472),(82,9298280544712934482121),(83,16779255991),(84,75264524637600870110429368),(91,10552578042283247788054),(92,9076811512392851906713),(94,12987588760528080273440),(96,4990067040819413588686804426874912),(98,1116971880478679073),(100,76171477229706174702297146),(102,1116976276444995662),(103,11806749441829015871520),(107,13651725657997184811058),(110,58337533250943894365134870),(116,1080987068757426209),(117,309514329630138468605683499040),(118,76171477301696141527048247),(119,8486065277192035295311),(120,8486511197880870182991),(128,8855450541172038959159),(130,16980435159),(133,36574175444400187866800160),(135,68009973429068588223938694),(136,1040433780786192519),(137,105558351257659),(140,139103321661585),(141,27506087995559712257204246),(144,9187514500331140153544),(145,309514329630174497402702463008),(146,139104395567159),(147,4612231007314721300559),(149,594267438040102183916683280416),(151,1035951072483721249),(153,27506309415035393538449430),(154,623996741465626863683108290615),(168,1823976541990764550),(172,3383607),(174,14020088512495348850715),(175,16107372568),(190,27505276271257128777539606),(191,127005875413142),(195,968376185137512583),(201,864778000075456545),(204,37783211917457661534396445),(209,131951194357894),(211,9664471073),(213,1966108),(226,106114483224718),(228,137455128559821),(237,98416089710726),(241,132506252378321),(245,16118755655904606561389294172737085466),(248,9298280541963484373208),(249,136903762043084),(253,14362820694),(254,15503646784),(255,36572404390320531703070746),(257,136905372786861),(263,1035927981128999046),(267,1841990940500246534),(268,127005875388566),(271,139104395927756),(275,1927646747346526234),(279,16980517052),(284,136903761952921),(288,1121528813937500377),(292,1121496924475826326),(300,98968060395688),(301,8485939166503105716250),(304,9187586561771992162464),(305,1040437077709955105),(313,1837523629186318408),(319,1121530462734835865),(322,1769969634775760968),(337,1013431976714248337),(346,623991603198879133623030046752),(349,7038605254280348607563309261258778),(356,98967590625448),(358,114859537981668596111482906),(360,1116976275706552375),(365,11806208973589042167833),(373,14429708423),(374,309521583221999196218746953783),(383,37782326473739375569494066),(385,67704458129425998748803127),(389,74962477438437426713411718),(396,616568496804060427642066960529),(403,12080971918),(417,3894532158230787802892022227140639),(424,136902151184556),(428,87420771614736),(432,94905288935630121780789279),(434,1139543211977146528),(439,138553900933213),(443,75264709154581202838585528),(444,1139543211977187489),(449,132506722246861),(454,8486502173637977514081),(455,55915217504139753480732694),(456,98967590600871),(457,139103322185881),(461,1085494518957654185),(467,138554572021853),(468,1013393482733314071),(471,869296444452053127),(473,9187564043223227007144),(478,4132561611054912176172),(480,9187564039927511089312),(486,123158188458017),(491,9261387039519393898649),(494,8892344075504718454937),(495,75264487721597473333584016),(496,9076770979995400265878),(497,596755109203981646931562733598),(500,8154420248466060157078),(505,8892344075503443386521),(512,9298127374490807648380),(514,131956428898385),(518,15436529837),(521,132506654941329),(527,136905372786881),(530,105563720261665),(532,139104395665577),(539,96723400707105666021908512),(541,41210611604507597074156980532410581022),(544,1121528813870047413),(551,122056529404043),(553,136901681406121),(558,16644964472),(566,76171514199764864186646672),(571,37783396411920545747304477),(572,11585118278274758623261),(578,1139513522277163178),(581,123155906756641),(582,1013430876934512799),(585,4237620758467613838740568924691081802153418784),(601,614086269754220192650973413528),(603,76473598080715931871019216),(604,16980517090),(605,1126032413497737389),(610,138555110064245),(611,4611978784842451247129),(622,19647221536770239666298902),(623,9298276011972557537432),(624,27808651550404043046469658),(634,27808651554922486080708630),(638,309520072249075010235386822685),(642,37782326473739374294351901),(643,124825907809688310046449686),(644,837748702038147105),(654,12282314921),(655,74959230550234286210342942),(669,14564114486),(672,136347495391259),(678,75869282695313364050673864),(684,4482947376886669760739649415938182),(687,13282160193960348811304),(695,999887088878035089),(705,105557411717147),(721,1121528812595183789),(722,9150449853955188408377),(723,12081004712),(728,36574175444400737622622240),(729,1562782060006268954),(730,37783101264017565484982304),(731,1107987775196700807),(733,135804854026378),(735,16644882552),(738,136351992463480),(749,224853081022474),(750,123324084749819052225364018),(771,16107618358),(793,111830250545357214578073655),(810,37783396411922746716946464),(813,3547451),(816,29319845736440270485192730),(823,3514653),(836,75264709082506013191692441),(838,9261387045016817623193),(841,139104865493165),(845,8301904116411758010391),(848,3383611),(852,135797739798606),(860,139104396042409),(863,123158188392481),(864,1080944184179867760),(877,3383643),(880,3514715),(887,3514721),(888,1116972981198831736),(896,4612231004014038671389),(909,138546586230812),(914,11806208973589243494429),(919,63144820787425168969048615455581233184),(922,3383667),(998,80273610948686),(1000,623996741465752980959711903776),(1063,1884188),(1066,309512515282083774287235506198),(1069,1107987775196676231),(1089,1116991675178483832),(1098,105563720646689),(1100,3383583),(1103,9150621011629736468569),(1104,9150666047626010296409),(1106,137451907014829),(1107,3449209),(1111,36574286124865180886564896),(1113,29319845736435318991872026),(1114,309517654397557380915957006361),(1115,2892091),(1116,9150598470542459920441),(1118,8681480432176133911903036615426074),(1122,86441553801713007995387935),(1123,1080969471201878075),(1130,123705729663121),(1132,11437526296992653131814),(1133,12483518599),(1134,11806461178467179749408),(1136,11141374097),(1137,16913318012),(1138,15436562490),(1146,127558852821175),(1147,1121523864993988761),(1149,16107421726),(1160,2892097),(1167,2580767),(1169,29319845686888028321480733),(1177,1187979),(1179,127004935708817),(1183,138554572243023),(1195,3416445),(1199,16107700288),(1201,999887088878043275),(1210,50478224155869445255217178),(1217,68010231755542662560481310),(1219,1558296054712688666),(1221,15503450247),(1229,15436333086),(1230,72845455040332552609693752),(1234,15436611648),(1237,8191327264458348617875),(1245,16913268829),(1251,1711436585998450748),(1252,37783211994006760236449824),(1253,37783211921949166198521888),(1257,1135011022429954220),(1259,15436283928),(1261,571983612040409045366091284506),(1262,15503646862),(1265,13872496542762679066649),(1266,1135043456143368222),(1268,227056936566834),(1272,135797739929686),(1275,1396148323836420118),(1277,37781330205429911982964758),(1278,1116976274834137143),(1280,139104597450940),(1281,1135013221453201577),(1282,1884387),(1283,4612231004014038630429),(1289,106114214789273),(1290,1532046),(1291,138554573078715),(1292,139104395952309),(1293,7084369466306188484638),(1300,8191322748760469225625),(1311,1116998272919207993),(1312,74357424408490929508499599),(1313,74357424408490929508499590),(1317,609133602681357523196960751754),(1321,136904701624507),(1323,309514329630169990502728065046),(1325,11141374091),(1329,12953493664),(1330,1855551773201891388),(1332,9298280544712330510548),(1335,74961702850856956909060248),(1345,37783396411922746649837600),(1355,1121520016703488160),(1364,11141259399),(1367,105558351028255),(1371,12952510521),(1372,1414224295265525810),(1389,139104932995265),(1396,1008911880251703329),(1398,9187514500331140169928),(1399,4612208486017445355549),(1409,137455665471710),(1412,1085491220154286240),(1413,1302667),(1418,1085495066498539680),(1420,16107651130),(1422,114860719424487787185266717),(1423,12617998490),(1433,1121528813870317752),(1440,126456052400296),(1441,1950091627960139831),(1451,9076770979996205572249),(1463,9224214310052061986962),(1466,74357129089431368774181011),(1469,1008889883777048600),(1474,5050916748228279694518374927663136),(1478,999899733798363233),(1479,9076635854412245549202),(1486,9298280544712330551512),(1488,9298280544712934490313),(1489,1269899),(1491,9150296712868308394014),(1492,11806479192865622130720),(1493,11806479192865622065184),(1494,72846488535439419074994319),(1497,37783396371375504717447200),(1500,139104932913374),(1504,16980558046),(1507,16175169617),(1508,5050916748228279694518374927654944),(1509,74961333740315296645193758),(1517,1108007568553402503),(1519,36574286124867380446691360),(1527,12987052816778589241376),(1528,1121531561306947730),(1531,1121523315305160857),(1546,1121531563320287401),(1547,8855256894083166822423),(1553,8191178615430451503246),(1554,12765561280206010277917),(1555,1121523865061097655),(1560,74960116147105199498666038),(1561,12550815898),(1563,309514329630138468605683433504),(1564,14020088505352482938909),(1566,1116992771535577142),(1568,1126002723327918234),(1569,15436529718),(1576,16980517072),(1579,136905372786893),(1580,15503540393),(1597,968361341193633882),(1598,1396148323836420134),(1600,9298028310144694452384),(1604,13651113082135461191735),(1605,1139534413736353945),(1607,309514329630048393312789061646),(1609,1445686270402904102),(1613,963870386017198219),(1621,837768498281513018),(1622,999887088878010503),(1623,1085491220153893009),(1624,9799024774),(1627,9298280541963484332243),(1631,810742502202261534),(1634,864790096045736000),(1637,4612231004015582208029),(1638,95118897176722),(1647,74357129084918423297974419),(1649,131956831862838),(1652,16912228445),(1656,136355616964781),(1657,74357424408490925481934982),(1666,13872514559909967618073),(1667,1135012665723953216),(1671,15168135306),(1672,139103724880087),(1673,83572547919905),(1675,9298172445126060310688),(1683,136902151053472),(1689,136905372827879),(1690,137455128559789),(1710,15503679671),(1711,8892344075503443116185),(1719,1117015867252736089),(1722,5050916748232006472816148891484312),(1723,621511189427015803494387097747),(1725,1360011),(1726,1135030262003638302),(1729,752188558744346758),(1742,118208171548817),(1745,37783211921949165929889821),(1748,1013430876934234265),(1757,1966170),(1765,87971601760395),(1768,8191178615430451511449),(1771,1135043453593067613),(1779,130881606417896453616132125),(1781,1417382),(1791,124806650757288),(1801,12987016787981905428497),(1802,12953518113),(1818,12987642814168969183264),(1820,123708011520153),(1823,10201473048),(1824,810742502202212376),(1826,1126003273486409875),(1844,1035930177266040893),(1850,1116958684795772945),(1851,11585897383967863488556),(1857,1121498023584800846),(1863,1013416029702013070),(1870,16779067531),(1875,106394770402072395923513376),(1880,19647258443769187041280026),(1885,1445688469694644279),(1886,2398346977999235506208),(1905,106394770402076797124223008),(1908,837753097937174561),(1919,9076626847211648532614),(1924,1135009369000501275),(1932,5234974747),(1945,79171347292193),(1953,13651032017342168522807),(1954,37783396389387154447810586),(1961,1139535513248047272),(1966,16107962464),(1967,16913399932),(1972,1116976276981882958),(1974,106394622395774242019573792),(1981,138544975421518),(1996,27506309415035391927640086),(2003,8191178615430451437703),(2004,940939013525957914071663075357),(2008,29319808829438023770046493),(2012,15436873824),(2017,138546787082267),(2019,67708037117566510790017174),(2021,75566202654122729014509707),(2027,126450682781723),(2032,1966310),(2038,1884250),(2040,12765561280206010277919),(2041,27808651527885493341773846),(2043,105563720712225),(2053,123158188507169),(2054,16980517065),(2058,648567828726947869),(2084,11806956639297712128032),(2112,7084369463005371957271),(2115,9335178537559492665549)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2457753 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x12401f80051885 0x195455b8bde8093 0x2b6c2fc8bc080e7 0x3ee203ec001007e) (w 0x3202024c049000a 0x1470a807d0022 0x11c02480030312 0x1f600288e48093)) (q (w 0x33c41d740498092 0x17bc68b83e90ab2 0xfcc1ee8497001e 0x31c1d480370d36) (w 0x1f2007c00102ca 0x281425c800f01ba 0x3e0028049008e 0x7ec002802f1fd9))) (q (q (w 0x1450284b9001e 0xfc621807d008e 0x32041b6400f800a 0x12e401bc011005f) (w 0x140c48a05008e 0x46574005801e 0x298c21485a6801f 0x954026404786da)) (q (w 0x13dc27c8c3907aa 0x19bc377872902c6 0x141435386a10842 0x1e547348fd708f2) (w 0x12643284c91022 0x11a026cb5703f5 0x144cd4047824a 0x2be023803680fb)))) (q (q (q (w 0x2c6008835106d9 0x3f2a057c0af1fc1 0x23ea05dc00100be 0x11d423b40bf800a) (w 0x11d47d8878a8187 0x108c02285a91096 0x20c0ad818281a3 0x296a06dc0010346)) (q (w 0x34406d80bb0a8a 0x2f0400288fb1b76 0x2ee458c81fb0c36 0x2ee7ae80011a22) (w 0x3460008bdb030d 0x37602285a901d9 0x374070c44f0345 0x17cc0688dbb1632))) (q (q (w 0x1405780bb11f6 0x2f449f40e38002 0x6c7bd805d08ea 0x36ec2628c888037) (w 0x32400d86e90e6a 0x2bc05d80e303f6 0x11e445b8e128037 0x614426878b06b2)) (q (w 0x402280ff0b52 0x2c641d3827d01c2 0x1447d80d11b76 0xbfc426405d8002) (w 0x2f621180450b52 0x258c04081c50129 0x2f406d8dcb1936 0x36ec58c83a704fa))))) (q (q (q (q (w 0x17b4581805d03f6 0x1401f88fb0036 0x3d7400080af0176 0x9f47a180d68037) (w 0x1eec28f87ac80bb 0x2ee00280958f46 0x3d42358ba31495 0x174c04d80731452)) (q (w 0x202440b88150992 0xcec7a240bd8002 0x60409b89bb0f1e 0x4434886b18f6) (w 0xdac19781ea81af 0x10040c081370f36 0xaa06dc001109a 0x1c6c3c583bf0bb6))) (q (q (w 0x12fc16680250f32 0x255c4538479062e 0x1bac376865b0db6 0x36c27b86f30dd2) (w 0x118c23589bb04fa 0x3fc0c081370166 0x413e80d71962 0x372c07a84de804b)) (q (w 0x17cc06880bd004a 0x2bc02380bb0a62 0x15bc75340258036 0x17428d839b0612) (w 0xcbc5a186f30e22 0xdb4531836b0596 0x2ec01281fb0192 0x2bc00d8047007e)))) (q (q (q (w 0x9841d940258002 0x17b46938561162a 0x21dc18188748057 0xac012880b10be) (w 0x6e057801b008e 0x401f80271781 0x6c01f8606804b 0x1401287a080bb)) (q (w 0x35dc05140af807e 0x1d840c081851426 0x7ec2438c31133a 0x49c03982cb065e) (w 0x30f4322836d06d6 0xac013898b0ffa 0x1e843f785ab0ff2 0x1fcc264853b000a))) (q (q (w 0xfc3fa8001007e 0x6c02e80af0ffe 0x141c4f1401b807e 0x1763b482d101b2) (w 0x1ddc60b82d9003d 0x1bb4453805d0b52 0x35bc22e84fb0dd2 0x2c645dc8d1103f6)) (q (w 0x10140da803f1fc2 0x400d80bf0372 0x3da42d488a0803f 0x11dc16c877a80bb) (w 0x6ac02e845d115e 0x11e44264073898a 0x16a406040a38f16 0x13e4379865b0146)))))) (q (q (q (q (q (w 0x1cc2f68ce91b76 0x7c58c827d1fc2 0x2fc0dc8405036a 0x7e7ae80010036) (w 0x1ae465f834f045d 0x1400f81251336 0x2be38087ac80e7 0x107c00280730129)) (q (w 0x1062039c01f00fa 0x186c628900d0392 0x6e400f8a05012b 0x26a05dc01b00e6) (w 0x1e1440a84d70ba6 0x11dc42740bd902e 0x2f447185bf113e 0x2ec00d8073036a))) (q (q (w 0x1d6458e876c817b 0x35e024888c8193 0x10743c5846b1f61 0x5d452085ab07c2) (w 0x3fb413e826d0092 0xe7410788e311ca 0x17bc0528c1501a2 0x1cc00f85ad007e)) (q (w 0x405e80bb0036 0x36e078809081a3 0xc4435386ef1c6a 0x280c1978b41045a) (w 0x9f4008835106ce 0x6d401f80d111ca 0x2ec00d80730372 0x9f44f44011817a)))) (q (q (q (w 0x17447b6809b0dd2 0x146c50c8a010986 0x1ae404a8dff1ea6 0x6e40da812515b6) (w 0x1cc00f80110036 0x150468280c88137 0x255c45382271f86 0x1bb4377865b0db6)) (q (w 0x3b8c37986e90dd6 0x6c0dc81b5026a 0x4420f80730136 0x42334011803e) (w 0x26e000846880e7 0x118a05dc0010a21 0x40c040bd8002 0x3460008a6e8193))) (q (q (w 0x337a070c0011485 0x45ba40e38002 0x3b60008d5e81cb 0x12ca078c0010545) (w 0x47d340f58002 0x3e6000838c81ef 0x374207dc00119e5 0x47e340ff8002)) (q (w 0x43600089aa8213 0xc6208ac00114a5 0x425d41178002 0x47e000856e823b) (w 0xf02093c0011845 0x41f141298002 0x4c60008b08825b 0x30209ac0011719))))) (q (q (q (q (w 0x465640c18002 0x2547a9822e8003 0x1c0442f40958d72 0x21dc20f880b10ea) (w 0x6e43c88fb9012a 0x6c00f80110f5e 0x3ea44494011800a 0xf7c246401f902a)) (q (w 0x2560de8495152e 0x43e74788db021d 0xd9410f84090b81 0x4e62c9807d037a) (w 0x1f401bc1bd006d 0x2c2dd407d95b6 0x322c71c8dff0592 0x33406c84f48017))) (q (q (w 0x242618e3f0f16 0x1fc04180510202 0x43c58c8dbb1616 0x1a4c0fd800b01a2) (w 0x2e0de8055020a 0x152018c0030061 0x44001803f0bf2 0x624678802e80a3)) (q (w 0xbe0288fe10022 0xbc00881890161 0x57426b8f44805f 0x2d0c3be87bb0e66) (w 0xdac3ad832f0126 0xf613e8189007a 0xf43dc83010915 0x1e8c3d78e150596)))) (q (q (q (w 0xe4201ec011000a 0x1fc4708a63038a 0x14244054051926e 0x69c0238f5c8127) (w 0x440c4802f00a2 0x21dc181885e8163 0x24c0d388750162 0xf40c4802f00a2)) (q (w 0x1440d340938022 0x24c20f8f5d0312 0x460178011007a 0x1baa003cdff000d) (w 0x13e437986e91bce 0x943ff87ef0806 0x1fd43f487f30996 0x6c0dc873f0f06))) (q (q (w 0x4400287a100d2 0xc043464011807e 0x440058fe08037 0x2e7f08075017e) (w 0x296c19d814312e9 0xbac0d181ab1b96 0x3d7c13e81bd01ba 0x5c0d540259b76)) (q (w 0x940208423005f 0x4401f8f5f1b76 0x2c6413e800b017e 0x204004878a804b) (w 0x108c08780170106 0x3d7c6dd80950082 0x440de803f00a2 0x3f842f680a10036))))))) (q (q (q (q (q (q (w 0x2c13e80250022 0x2802004c0bf1632 0xd3c10f8983096e 0x1ae465f90871432) (w 0x188409281390c36 0x242d68011000a 0x1eec057877c8017 0x143dc87a30016)) (q (w 0x4409c80368017 0x2eb200dc00b0012 0xc9c6f582350b2e 0xdac1b68a1313a6) (w 0x137c00881bd14c6 0x11c012c011037a 0x2c0de80090036 0x107c03e400b8022))) (q (q (w 0x2600880090016 0xda005c03f19c6 0x1e840de853b06ca 0xfc0048011000a) (w 0x24303400b8016 0xd94012401b807e 0x1e840de853b0036 0xfc0058011000a)) (q (w 0xac303401b8012 0x243d081bd0036 0x2c008803f000a 0x14019899a800b) (w 0x272c17680308013 0x1eec19b87ad1afa 0x4600289a48017 0x6e7f0800500b1)))) (q (q (q (w 0x3cca012cbc717dd 0x6240d78b7b023e 0x2394380878a8057 0xde47185ab1fda) (w 0x223443287010f29 0x16fc00d80371022 0xde2da8eb08037 0xf6462891f06c1)) (q (w 0x1bbc35687290925 0x1aa401fc6a70d42 0x52c01e836104b6 0x266c7f6836f11c6) (w 0x239413e80111f72 0x281425c801b0bf6 0x11e002812f1fc2 0x27ea028c1b3023d))) (q (q (w 0x2fc202cc2d301b2 0x284052854d0856 0x104354849d16ae 0x5c3c5407d8bf6) (w 0x1f6741807d0846 0xfc139804b042d 0x120406580d5079e 0x3ac45a86a90746)) (q (w 0xb4c02c812313f6 0x210c3e5807d0ed2 0xcdc13e85fb055a 0x1642d5804880b3) (w 0x26947f6836f11c6 0x12e4472827d1f72 0x10342d6801b000a 0xab40238fe1140a))))) (q (q (q (q (w 0x3ee401589a48093 0xae00280470092 0x10241bb82cb1d79 0x1254052812115da) (w 0x11e50284b90bde 0x1262118017109d 0xcdc02380411fda 0x239413e84b911c6)) (q (w 0x3f8400d82ad0022 0x12200dca050056 0x23944718fed04fa 0x6c0188a050972) (w 0x19c434401b9fc2 0x8c47d402b90be 0x3d72023c0050036 0x50c0ff404980ba))) (q (q (w 0x3ac0828f5e80b3 0x304424405d85aa 0x10146ce80490b62 0x36ec22e82d500ba) (w 0x17cc023895f1eba 0x12600d80051632 0x117423a810b0255 0x257c01584231eba)) (q (w 0x12415680050082 0x11743808f5e8057 0x41458c81ab1b76 0x6dc3b440498036) (w 0x4dc06380d90192 0x44c3c581ff09ba 0x1643cb405d85aa 0x36ec02e85a9118e)))) (q (q (q (w 0x11c58c895f08ba 0x124020802b000a 0x2794005402b855a 0x98c7ae400b8f72) (w 0xac02380050093 0xe46d440598036 0x56a01cc3930232 0x23540148c9b0156)) (q (w 0x6aa014c0031a26 0xe42628f5f15de 0x257c6dd84230052 0x1402380591632) (w 0xae0158031055a 0x104012c9110049 0x17cc02a800a8073 0x1e9415687b91436))) (q (q (w 0x164c01284368017 0x9623a8bb30f76 0x286c012800b0081 0x1ebc3d282ad0f72) (w 0x39da005c7af084a 0x1a2c347809d03be 0x236400a802582a2 0x4fc09e81590d42)) (q (w 0x1c9426e81ff0d5a 0x1ee4298877d066a 0x3d2023c27d0f3a 0x62401684150826) (w 0x4b444a402d8006 0x2c0238189005a 0x1ee450d87a30f4a 0x1400d8023055a)))))) (q (q (q (q (q (w 0x41401c400b8056 0x8e1568593086e 0x174c00e84fd0f09 0x20042d28023102e) (w 0x6c156880b102a 0xc4a016c02b000a 0x8bc002832f0b06 0x130c27b86f30cb6)) (q (w 0x33140208a1908ea 0x1409286b9020a 0xe613e801b055a 0xad441580c30081) (w 0x20a441087870072 0xac002801b055a 0x9201cc00b005a 0x137402580e701be))) (q (q (w 0x1e440ac86a1066a 0x8c35680410fae 0x14c41568437020a 0x92011c2d504fa) (w 0x12c0e78015013e 0x5643508c7d13ee 0x5646e81ff0d5a 0x14c416a8023003a)) (q (w 0x9f401580050036 0x2ea2011c039005a 0x85c2ee40259d76 0x37c35087350096) (w 0xd7c26e86ad01ce 0x261a023c33504fa 0x130c43485410b66 0x15444189f11432)))) (q (q (q (w 0xcd429881250d72 0x22dc021404b8f32 0x1d5473a892309f2 0x375c01289fd00a2) (w 0x1e6419a804b1126 0xe4011888110ea 0x2c015801b005a 0x1afc02883cc8047)) (q (w 0x2c0028023004b 0xb61bc8a188047 0x1ae410f806f1955 0x6c30d8125210e) (w 0x205a01cc0230056 0x20043c28039010a 0x207a01cc005102a 0x1d94840847d0266))) (q (q (w 0xb4720404b855a 0x1ab40ac89f701b2 0x6dc45c804b086e 0x41410f804106ca) (w 0x186c09290870d72 0x1c0440f402d855a 0x52025c7871056 0xb400e804b05aa)) (q (w 0xe413e801b0a62 0x14015800b0046 0xa3445c8046802b 0x87c441804106ca) (w 0x49484386b9020a 0x14c415686210c36 0x255c00f402d8fc2 0x1ab435786a10db6))))) (q (q (q (q (w 0x1e64016833506be 0x8c01c80151052 0x6c002802b0016 0x1044f880b8803f) (w 0x21a400b841d0846 0xb4449801f13fa 0x9f400a88290f32 0x6c29882ad0072)) (q (w 0x8c005802b000a 0x1440d28740802b 0x144008ee90f0a 0x20a200fc0150016) (w 0x6943ab402d8096 0x40543c740398f36 0x18cc5a18710808f 0x31401c804705aa))) (q (q (w 0xb400e802900a2 0x54018801f00b6 0x6c156800b0046 0x6a005c02b000a) (w 0xda00ac00b00ea 0xe9c1a180130296 0x3d747af895f11f6 0x5458c80051b76)) (q (w 0xd7c0fb8c928027 0x1fc0af82d304da 0x21f4021401f9b3a 0x30dc37985b50cb6) (w 0x7c20284f901d6 0x3d747af83a7066e 0x7e13e82b51b76 0x36ec211802f1ebd)))) (q (q (q (w 0x9f400f80410047 0xab40028b190026 0x257a009c0150036 0x67447d401f800a) (w 0x4c024801f1eba 0x2e12009c01b000a 0x6c00284c9003a 0x1440080130016)) (q (w 0x202400a88171016 0x206c04680868053 0x1e94410882b103e 0x26ec459402b800a) (w 0x21dc426886b1e12 0x1e3a016c0150f76 0x1eb442f87d30132 0x2f22017c27d10c2))) (q (q (w 0x33c47b40378992 0x1a843b780410d5a 0x1ebc1b084c7007a 0xac016802f006e) (w 0x4c2b08015055a 0xa413e800b0036 0xb62bc8d328057 0x28415a802f80d6)) (q (w 0x24cc20040378bda 0x17b465b846d017a 0xe462b81f28073 0xac2f680a1005e) (w 0x6c00580150026 0xf64dd8bc88073 0x10e6ce849d08d9 0x10c3b782d31d79)))))))) (q (q (q (q (q (q (q (w 0xe401e802f066e 0xa401580a1006e 0x5400d85ed000a 0x282014c00b0026) (w 0xc035802b805a 0x4c00a85ed0052 0xeca009c00b0036 0x8e45998bf705f6)) (q (w 0x13442d78a648053 0x28c3c58eb10d42 0xcdc13e85a91e32 0x10424a872e805b) (w 0x1a8421186ad0e52 0x1e5c2688479002e 0xab46dd8f5f005a 0x17b400f8b1904fa))) (q (q (w 0x2c00980150036 0x80c01481c6802f 0x4a405d8415000a 0xe0c2f68015173a) (w 0x5c2b080130482 0x35d2014c01b0016 0x29a40148da90056 0x5c2b08241173a)) (q (w 0x6c2f682ad000a 0x5e0058013002a 0x2c6413e80230061 0x4a2011c015002e) (w 0x8c2b08241173a 0x5400980170312 0x2e00d800b0bda 0x4e002803313c9)))) (q (q (q (w 0x1a2200ac0270141 0xcc47d401785ea 0x25c303401b800a 0x181a011c00b0036) (w 0x37ac12c40298016 0xae104821902fe 0x226401580c7016d 0xcdc22990490d5a)) (q (w 0x3d7c7f08b1911f6 0x8c00d8029003e 0x2e3c10480fa803f 0x76a011c065020e) (w 0x277410c80830102 0x8e2fb80228057 0x35ec13680830d81 0x40c42d402d808a))) (q (q (w 0x60818000805f 0x44c78c80fd13b5 0x16a40108a5b0f9a 0x82400f80051632) (w 0xb47f0802903fa 0x3f8400f80290412 0x3f8410488e0803f 0x7c034801b0053)) (q (w 0x3cc015402d8016 0x8240fe80e31a26 0x6c7f085f50312 0xb400f800b00d2) (w 0x3c422481168037 0xae7fb84a904fe 0x7c016c0051129 0x14074801e8063))))) (q (q (q (q (w 0x62400280310056 0x7c034801b0be2 0x15c77f402b8016 0xbd407f812701ca) (w 0x62407b83cd0be2 0x2c03480050d7e 0x2c01480688063 0x5a014c01f0056)) (q (w 0x14c3b240178be2 0xa400b80379a26 0x1400d802b0062 0x2c00f80690312) (w 0x6e09a8aa8802f 0xef437f81df0abd 0x27242678489050a 0x271c5d984cd0c02))) (q (q (w 0x1eec00987ad066e 0x1e8c3dc85ad00aa 0x17d429887a50f62 0x2c00280330f42) (w 0x1ac44ab88a7002e 0x6c07c40138d5e 0x1ebc0e0812c8037 0x16dc031401b8036)) (q (w 0x242fa80170142 0x2c00280330f42 0x1d6c0098724803f 0x1e8c004801f174e) (w 0x14019877d0f4a 0x5c00d88948013 0x1401987a10f72 0x64a009c0090016)))) (q (q (q (w 0x5c0028ae9001e 0xd400b401b8312 0x1e8400d8013112a 0x2400580050066) (w 0x4e0058c428013 0x52c06382bb1fe1 0x7ec52b83370846 0xf5c4718fed06de)) (q (w 0x4c2f880a7012e 0x6e00888e51f72 0x17447f6819903f5 0x29c13f88e307ae) (w 0x444278013012e 0x22a00dc0090036 0x2eac18a884305be 0xfc45982db1752))) (q (q (w 0xdbc647814b00c2 0x17c447183371fda 0x275c7dc8013012e 0x6c004801111ca) (w 0x2a4063838e803f 0x3fb420480730296 0x2e8419b8121073a 0x4c010809711c6)) (q (w 0x5c24a85ef11ca 0xa6008801f0012 0x309c2c285b90175 0x11ac16583bb0986) (w 0x2154116811b1fe6 0x3fb40be84231f32 0x34c50288e3066e 0x23944eb8013012e)))))) (q (q (q (q (q (w 0x5c004802903f6 0x266c008801f0036 0x114c6f58dfe8023 0x6e47a84410412) (w 0x5c2b0800b0fd2 0x140fe87ea803f 0x6c04740298016 0x2c00f802900ea)) (q (w 0x2400dc0170ac2 0x3c03d40118022 0x4455788950312 0x7e4cd8017000a) (w 0xae00880052015 0xac094824103e1 0x1584008818900e2 0xb400b801f0012))) (q (q (w 0xa44d240098022 0x15646d44011800a 0x3b409881e30942 0x28fa00fc0f3036e) (w 0x368c20e8423009a 0x1ffc61e84d11996 0x9c3c180150c36 0x143f4853b0fe6)) (q (w 0x7ea00ac0110016 0x368c13c84231796 0x174c2688a071996 0x3fb442784b911c6) (w 0x9e00b8a0511ca 0x174c26882cb1b45 0x1dc52d8817009e 0x44400888090f0a)))) (q (q (q (w 0x1472014c2090012 0x3413c86a11572 0xd7c0bf82190d5a 0x13c18582cb01fa) (w 0x1dc6f58a5b003a 0x82408885f5000a 0x59400880270052 0x1bc200ac009002a)) (q (w 0x8244ed8a5b01fa 0x21a419a81430042 0x1e6440a87fd0b7e 0x240058011002a) (w 0x240028024802b 0x3c00f8d12803b 0x5c0008011003a 0x5403481890012))) (q (q (w 0x6c00940018016 0xc4a005c00b00d2 0x213478c883f007e 0x206c08980971376) (w 0x17c400288051082 0x16ac04b80d68027 0x92413c80130b5a 0x1a3400c803101e6)) (q (w 0x2c17a8017014e 0x647dc80090002 0x2c05382f50d1a 0x422009c0090002) (w 0x41c01180e10166 0x20fa00ac02f000a 0x25c4dd8f190cc2 0x540fd88050122))))) (q (q (q (q (w 0x6600585f109e2 0x16ac04b80ef1119 0x540fd801901b6 0x2c2f884f10062) (w 0x3ee400980010012 0x340f185a2802b 0x8c24a8089021a 0x240058453002e)) (q (w 0x3f46c140198002 0x1b8445e826704d6 0x50c2708c25045a 0x238c7f6842309a2) (w 0x213c4728335012e 0x2c2f8802f0022 0x640fd80090002 0x3c01b4011802a))) (q (q (w 0x1400a80110312 0x3332002c013002e 0x624001800701c6 0x1400d82090882) (w 0x5c00585f108a6 0x187c000c0010012 0x1611e80008007 0x2003c61d0001)) (q (w 0x8c40004009865a 0x3e1a680008017 0x2008cd0f0001 0x2c7c00040139c8a) (w 0x5e6198000802b 0x200cc8a50001 0x2dbc000401b822a 0x7e2428000803b)))) (q (q (q (w 0x2010cd5d0001 0x17140004023942e 0x9e6208000804b 0x2014c03b0001) (w 0x17c0084001942a 0x3a74008402b8006 0x4a008c003140a 0x3e003800d001e)) (q (w 0x9c00e80190019 0x3a006c01118b2 0x74013801118b2 0x282007c0050006) (w 0x4e00182670a8a 0x1400780198046 0x9c12c400f8022 0x2a0a011c007003e))) (q (q (w 0xb641588211a0e 0x1e00380230011 0x10401680790875 0x26c80589bb0fa2) (w 0x165c2a28bad0a8e 0xcbc12c8deb1a6a 0x3403680b5015a 0x5c00a8027003a)) (q (w 0x1c00180250002 0x14008800f18b2 0x14009802a8003 0x4401080110002) (w 0x62000c0110036 0xa40058029003e 0x472002c0110002 0x400880290006))))))) (q (w 0x88021000a 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h57 h59 h61 h78 h87 h88 h95 h97 h103 h109 h117 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u119 := (R u55 Z2806 55)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457753 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4050,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z951,Z2019,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u87 Z340 87),Z4149,(R u87 Z340 87),(R u87 Z340 87)⟩,Z1262,Z2236,Z3491⟩,⟨Z554,Z1439,Z2463,Z3813⟩,⟨(R Z773 u95 95),(R u98 Z1739 98),(R (R u117 Z2747 117) u119 119),(R Z3942 u78 78)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4070,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z999 82),(R u57 Z2070 57),Z3177⟩,⟨(R u1 Z421 1),(R u82 Z1325 82),Z2262,Z3589⟩,⟨Z590,Z1491,(R u34 (R u18 Z2551 18) 34),Z3863⟩,⟨Z789,(R u34 Z1801 34),Z2794,Z3964⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4105 u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u117 Z1069 117),(R u98 Z2152 98),(R u127 Z3255 127)⟩,⟨Z495,(R Z1388 u95 95),(R (R Z2302 u47 47) u61 61),Z3639⟩,⟨Z627,Z1516,Z2629,Z3902⟩,⟨Z821,(R Z1875 u53 53),(R (R (R Z2909 u88 88) u119 119) u128 128),Z3985⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4125 u109 109),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1121 82),Z2218,Z3417⟩,⟨Z529,Z1412,(R (R Z2377 u78 78) u109 109),Z3739⟩,⟨Z694,(R (R Z1630 u31 31) u64 64),Z2678,Z3923⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1943 98),Z3004,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4055 u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u87 Z961 87),Z2051,Z3106⟩,⟨⟨Z384,Z4154,Z384,Z384⟩,(R Z1285 u121 121),Z2243,Z3501⟩,⟨Z558,Z1444,Z2470,Z3833⟩,⟨Z777,Z1746,(R (R u117 Z2752 117) u119 119),(R Z3947 u78 78)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4077,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1012 82),Z2086,(R (R Z3201 u61 61) u64 64)⟩,⟨(R u65 Z440 65),(R u82 Z1332 82),Z2268,Z3596⟩,⟨Z610,(R Z1496 u95 95),(R u98 (R u82 Z2577 82) 98),Z3873⟩,⟨Z793,(R u98 Z1827 98),(R u63 (R u55 Z2814 55) 63),(R Z3969 u103 103)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4110 u103 103),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1082 18),(R u98 Z2160 98),Z3318⟩,⟨Z513,(R Z1393 u95 95),Z2332,Z3670⟩,⟨Z633,Z1530,Z2640,Z3907⟩,⟨(R Z825 u78 78),(R u34 Z1910 34),(R (R (R u57 Z2933 57) u59 59) u61 61),Z3991⟩⟩,⟨⟨⟨Z289,(R Z4131 u109 109),Z289,Z289⟩,(R (R (R u87 Z1178 87) u88 88) u119 119),Z2222,Z3439⟩,⟨Z536,Z1424,(R u127 Z2414 127),Z3758⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1655 u95 95) u128 128),Z2682,(R Z3928 u103 103)⟩,⟨(R u82 Z906 82),(R u98 Z1950 98),(R Z3015 u121 121),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4059,(R u1 Z89 1),(R u1 Z89 1)⟩,Z970,Z2055,(R Z3118 u128 128)⟩,⟨⟨(R Z403 u88 88),Z4164,(R Z403 u88 88),(R Z403 u88 88)⟩,(R u18 Z1299 18),Z2253,Z3525⟩,⟨Z563,(R (R Z1469 u31 31) u61 61),(R Z2482 u128 128),Z3841⟩,⟨Z781,Z1764,(R Z2776 u53 53),(R Z3952 u78 78)⟩⟩,⟨⟨⟨Z175,(R Z4083 u109 109),Z175,Z175⟩,(R u87 Z1051 87),(R (R (R Z2116 u97 97) u109 109) u121 121),Z3222⟩,⟨(R u65 Z449 65),(R (R Z1364 u31 31) u59 59),Z2272,Z3616⟩,⟨Z615,Z1501,Z2594,Z3878⟩,⟨Z797,(R u98 Z1837 98),(R u55 Z2865 55),Z3973⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4115,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1089 18),Z2170,Z3327⟩,⟨Z518,Z1399,Z2339,Z3718⟩,⟨Z656,Z1541,(R Z2645 u119 119),Z3912⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1918 34),Z2965,Z3996⟩⟩,⟨⟨⟨Z309,Z4135,Z309,Z309⟩,Z1196,Z2227,Z3458⟩,⟨Z543,Z1428,Z2435,Z3763⟩,⟨Z752,(R u34 (R u1 Z1666 1) 34),Z2694,Z3932⟩,⟨(R u82 Z912 82),(R u55 Z1970 55),(R u127 Z3051 127),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4065,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z982 18),(R Z2059 u103 103),(R Z3123 u128 128)⟩,⟨(R u1 Z408 1),(R u82 Z1316 82),Z2257,Z3574⟩,⟨Z575,Z1478,(R Z2487 u128 128),Z3858⟩,⟨Z785,(R (R Z1793 u97 97) u103 103),(R u117 Z2787 117),(R Z3959 u78 78)⟩⟩,⟨⟨⟨Z187,Z4099,Z187,Z187⟩,(R u117 Z1058 117),(R u34 Z2137 34),(R Z3226 u128 128)⟩,⟨Z459,Z1370,Z2294,Z3632⟩,⟨Z621,Z1509,Z2622,(R Z3896 u78 78)⟩,⟨Z811,(R u98 Z1841 98),Z2897,Z3979⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4120,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1108 82),(R (R Z2196 u47 47) u59 59),Z3337⟩,⟨Z522,Z1404,Z2351,Z3726⟩,⟨(R (R Z668 u78 78) u109 109),Z1606,Z2656,(R Z3918 u78 78)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1936 98),(R u57 Z2971 57),Z4000⟩⟩,⟨⟨⟨(R u87 Z329 87),Z4141,(R u87 Z329 87),(R u87 Z329 87)⟩,Z1235,Z2231,Z3465⟩,⟨Z547,Z1433,(R (R Z2459 u47 47) u64 64),Z3773⟩,⟨Z759,(R u34 (R Z1729 u2 2) 34),(R u117 Z2731 117),Z3938⟩,⟨(R Z939 u23 23),(R Z1980 u47 47),(R Z3068 u121 121),Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4051,(R u65 Z24 65),(R u65 Z24 65)⟩,Z952,Z2020,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u87 Z343 87),Z4150,(R u87 Z343 87),(R u87 Z343 87)⟩,Z1264,Z2240,Z3493⟩,⟨Z555,Z1440,Z2465,Z3816⟩,⟨(R Z774 u95 95),(R u98 Z1740 98),(R (R u117 Z2748 117) u119 119),(R Z3944 u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4072,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1000 82),(R u57 Z2076 57),(R (R Z3198 u61 61) u64 64)⟩,⟨(R u1 Z423 1),(R u82 Z1328 82),Z2265,Z3591⟩,⟨Z593,Z1493,(R u34 (R u18 Z2557 18) 34),Z3864⟩,⟨Z790,(R u34 Z1810 34),Z2795,Z3965⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4106 u103 103),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1076,(R u98 Z2154 98),(R u127 Z3258 127)⟩,⟨Z501,(R Z1389 u95 95),Z2329,Z3641⟩,⟨Z628,Z1520,Z2630,Z3903⟩,⟨Z822,(R u117 Z1888 117),(R (R (R Z2910 u88 88) u119 119) u128 128),Z3986⟩⟩,⟨⟨⟨Z249,(R Z4126 u109 109),Z249,Z249⟩,(R Z1126 u88 88),Z2219,Z3424⟩,⟨Z530,Z1413,(R (R Z2378 u78 78) u109 109),Z3741⟩,⟨Z695,(R (R Z1631 u31 31) u64 64),Z2679,Z3924⟩,⟨(R u82 Z901 82),(R u98 Z1944 98),Z3007,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4056,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u87 Z962 87),Z2052,Z3111⟩,⟨⟨Z386,Z4156,Z386,Z386⟩,(R Z1286 u121 121),Z2247,Z3505⟩,⟨Z560,Z1446,Z2472,Z3835⟩,⟨Z778,Z1751,Z2753,(R (R Z3949 u78 78) u103 103)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4078,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1021 u88 88),Z2094,Z3213⟩,⟨(R u65 Z443 65),(R u82 Z1334 82),Z2269,Z3613⟩,⟨Z612,(R Z1497 u95 95),(R u98 (R u82 Z2583 82) 98),Z3874⟩,⟨Z794,(R u98 Z1828 98),(R u63 (R u55 Z2823 55) 63),Z3970⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4112 u103 103),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1083 18),(R u98 Z2161 98),Z3319⟩,⟨Z515,Z1394,Z2333,Z3680⟩,⟨Z634,Z1533,(R Z2641 u119 119),(R Z3908 u109 109)⟩,⟨(R Z829 u78 78),(R u34 Z1911 34),(R (R (R u57 Z2934 57) u59 59) u61 61),(R Z3993 u103 103)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u78 78),(R Z4132 u109 109),(R (R Z298 u66 66) u78 78),(R (R Z298 u66 66) u78 78)⟩,(R (R (R (R u87 Z1179 87) u88 88) u95 95) u119 119),Z2223,Z3451⟩,⟨Z539,Z1425,(R u127 Z2418 127),Z3759⟩,⟨(R (R Z748 u31 31) u47 47),(R (R (R Z1656 u88 88) u95 95) u128 128),Z2690,Z3929⟩,⟨(R u82 Z907 82),(R u55 Z1961 55),(R Z3016 u121 121),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4061,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z971 18),Z2056,(R Z3119 u128 128)⟩,⟨⟨(R Z404 u88 88),Z4167,(R Z404 u88 88),(R Z404 u88 88)⟩,(R u18 Z1302 18),Z2254,Z3546⟩,⟨Z564,(R (R Z1470 u31 31) u61 61),(R Z2484 u128 128),Z3847⟩,⟨Z782,Z1769,(R u117 Z2781 117),(R Z3954 u78 78)⟩⟩,⟨⟨⟨Z176,Z4085,Z176,Z176⟩,(R u87 Z1052 87),(R u34 Z2125 34),Z3223⟩,⟨(R u65 Z450 65),(R (R Z1366 u31 31) u59 59),Z2273,Z3618⟩,⟨Z616,Z1502,(R u55 Z2595 55),Z3879⟩,⟨Z808,(R u98 Z1838 98),(R u55 Z2866 55),Z3974⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4116,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1094 18),(R (R Z2191 u47 47) u59 59),Z3328⟩,⟨Z519,Z1400,Z2341,Z3719⟩,⟨Z658,(R Z1547 u78 78),(R Z2646 u119 119),Z3914⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1922 34),(R u57 Z2966 57),(R Z3997 u109 109)⟩⟩,⟨⟨⟨Z315,Z4137,Z315,Z315⟩,Z1199,Z2228,Z3460⟩,⟨Z544,Z1429,Z2448,Z3764⟩,⟨Z754,(R u34 (R u1 Z1668 1) 34),Z2696,Z3933⟩,⟨(R u82 Z914 82),Z1971,(R u127 Z3061 127),(R Z4040 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R Z4067 u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z983 18),(R Z2060 u103 103),(R u127 (R u117 Z3152 117) 127)⟩,⟨(R u1 Z411 1),(R u82 Z1319 82),Z2258,Z3575⟩,⟨Z581,Z1480,Z2488,Z3859⟩,⟨Z786,(R (R Z1794 u97 97) u103 103),(R u117 Z2788 117),(R Z3960 u78 78)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4101,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u87 Z1063 87),(R u98 Z2145 98),(R Z3227 u128 128)⟩,⟨(R Z483 u2 2),Z1375,(R (R Z2297 u47 47) u61 61),Z3633⟩,⟨Z622,Z1510,Z2623,Z3897⟩,⟨Z812,Z1852,(R (R Z2906 u119 119) u128 128),Z3980⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4122,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1109 82),Z2201,Z3339⟩,⟨Z524,Z1406,Z2355,Z3733⟩,⟨(R (R Z669 u78 78) u109 109),Z1617,Z2664,Z3919⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1937 98),(R u57 Z2972 57),Z4005⟩⟩,⟨⟨⟨Z331,Z4142,Z331,Z331⟩,(R u57 Z1242 57),Z2232,Z3467⟩,⟨Z548,Z1436,(R (R Z2460 u47 47) u64 64),Z3774⟩,⟨Z765,(R u98 Z1735 98),(R u117 Z2733 117),Z3939⟩,⟨(R Z940 u23 23),Z2011,Z3071,Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4053 u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,Z953,Z2021,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R Z348 u103 103),Z4151,(R Z348 u103 103),(R Z348 u103 103)⟩,Z1273,Z2241,Z3496⟩,⟨Z556,Z1441,Z2466,Z3817⟩,⟨(R Z775 u95 95),(R u98 Z1742 98),(R (R u117 Z2749 117) u119 119),(R Z3945 u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4073,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1010 82),(R u57 Z2080 57),(R (R Z3199 u61 61) u64 64)⟩,⟨(R u65 Z434 65),(R u82 Z1329 82),Z2266,Z3593⟩,⟨Z597,(R Z1494 u95 95),(R u34 (R u18 Z2560 18) 34),Z3866⟩,⟨Z791,(R u34 Z1813 34),Z2805,Z3966⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4107 u103 103),(R u1 Z201 1),(R u1 Z201 1)⟩,(R u18 Z1077 18),(R u98 Z2157 98),(R (R u127 (R (R Z3263 u95 95) u119 119) 127) u128 128)⟩,⟨(R (R Z510 u66 66) u78 78),(R Z1390 u95 95),Z2330,Z3651⟩,⟨Z630,Z1527,Z2635,Z3904⟩,⟨Z823,(R (R (R Z1900 u97 97) u103 103) u109 109),(R (R Z2911 u88 88) u128 128),Z3987⟩⟩,⟨⟨⟨Z262,(R Z4127 u109 109),Z262,Z262⟩,(R u87 Z1167 87),Z2220,Z3432⟩,⟨Z531,Z1421,(R (R Z2379 u78 78) u109 109),Z3745⟩,⟨Z724,Z1644,Z2680,Z3925⟩,⟨(R u82 Z902 82),(R u98 Z1948 98),Z3010,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4057,(R u65 Z31 65),(R u65 Z31 65)⟩,Z963,Z2053,Z3112⟩,⟨⟨Z388,Z4157,Z388,Z388⟩,Z1288,Z2250,Z3521⟩,⟨Z561,Z1447,Z2476,Z3837⟩,⟨Z779,Z1754,Z2767,(R Z3950 u78 78)⟩⟩,⟨⟨⟨Z139,(R Z4079 u103 103),Z139,Z139⟩,Z1023,(R (R (R Z2111 u97 97) u109 109) u121 121),Z3220⟩,⟨(R u65 Z446 65),Z1341,Z2270,Z3614⟩,⟨Z613,(R Z1499 u95 95),(R u98 (R u82 Z2586 82) 98),Z3875⟩,⟨Z795,(R u98 Z1829 98),Z2859,(R Z3971 u109 109)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4113 u103 103),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1087 18),(R u98 Z2163 98),Z3323⟩,⟨Z516,Z1395,Z2335,Z3706⟩,⟨Z637,Z1535,(R Z2642 u119 119),Z3909⟩,⟨Z830,(R u34 Z1912 34),(R (R (R u57 Z2935 57) u59 59) u61 61),(R Z3994 u103 103)⟩⟩,⟨⟨⟨Z300,Z4133,Z300,Z300⟩,(R (R (R (R u87 Z1180 87) u88 88) u95 95) u119 119),Z2224,Z3452⟩,⟨Z541,Z1426,(R u127 Z2427 127),Z3760⟩,⟨(R (R Z749 u31 31) u47 47),(R (R (R Z1657 u88 88) u95 95) u128 128),Z2691,(R Z3930 u109 109)⟩,⟨(R u82 Z909 82),(R u55 Z1964 55),(R u127 Z3049 127),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4063,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z972 18),Z2057,(R Z3120 u128 128)⟩,⟨(R Z405 u88 88),(R u18 Z1303 18),Z2255,Z3559⟩,⟨Z565,(R (R Z1471 u31 31) u61 61),(R Z2485 u128 128),Z3849⟩,⟨Z783,Z1780,(R u117 Z2782 117),(R Z3955 u78 78)⟩⟩,⟨⟨⟨Z184,Z4091,Z184,Z184⟩,(R u117 (R u87 Z1053 87) 117),(R u34 Z2128 34),(R Z3224 u128 128)⟩,⟨(R u65 Z452 65),(R (R Z1367 u31 31) u59 59),Z2274,Z3619⟩,⟨Z617,Z1503,(R u55 Z2600 55),Z3881⟩,⟨Z809,(R u98 Z1839 98),(R u55 Z2869 55),Z3975⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4117,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1095 18),(R (R Z2193 u47 47) u59 59),Z3331⟩,⟨Z520,Z1401,Z2343,Z3722⟩,⟨(R (R Z666 u78 78) u109 109),(R Z1551 u78 78),Z2647,Z3916⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1924 34),(R u57 Z2968 57),(R Z3998 u109 109)⟩⟩,⟨⟨⟨Z318,Z4139,Z318,Z318⟩,Z1202,Z2229,Z3462⟩,⟨Z545,Z1430,(R (R Z2456 u47 47) u64 64),Z3765⟩,⟨Z755,(R u34 (R u1 Z1669 1) 34),Z2697,Z3934⟩,⟨(R u82 (R Z916 u66 66) 82),(R u55 Z1974 55),(R u127 Z3062 127),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4068,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z985 18),Z2064,(R u127 Z3154 127)⟩,⟨(R u1 Z415 1),(R u82 Z1322 82),Z2259,Z3578⟩,⟨Z584,Z1481,(R Z2511 u53 53),Z3860⟩,⟨Z787,(R (R Z1795 u97 97) u103 103),(R u117 Z2789 117),Z3961⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4103 u103 103),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u117 (R u87 Z1064 87) 117),(R u98 Z2148 98),(R Z3229 u128 128)⟩,⟨Z488,Z1381,(R (R Z2299 u47 47) u61 61),Z3635⟩,⟨Z624,Z1513,Z2624,Z3899⟩,⟨Z813,Z1854,(R (R (R Z2907 u88 88) u119 119) u128 128),Z3983⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4123,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1119 82),Z2203,Z3341⟩,⟨Z525,Z1407,Z2367,Z3735⟩,⟨Z674,(R (R Z1628 u31 31) u64 64),Z2665,Z3920⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1938 98),Z2991,Z4009⟩⟩,⟨⟨⟨(R u87 Z332 87),Z4145,(R u87 Z332 87),(R u87 Z332 87)⟩,(R u57 Z1248 57),Z2233,Z3488⟩,⟨Z550,Z1437,(R Z2461 u64 64),Z3793⟩,⟨Z768,(R u98 Z1736 98),(R u117 Z2735 117),(R Z3940 u78 78)⟩,⟨(R u87 Z948 87),Z2013,Z3087,Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4054,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u87 Z960 87),Z2031,Z3105⟩,⟨⟨Z353,Z4152,Z353,Z353⟩,(R Z1283 u121 121),Z2242,Z3498⟩,⟨Z557,Z1442,Z2468,Z3823⟩,⟨(R Z776 u95 95),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R u117 Z2750 117) u119 119),(R Z3946 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4075,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1011 82),(R u57 Z2083 57),(R (R Z3200 u61 61) u64 64)⟩,⟨(R u65 Z437 65),(R u82 Z1331 82),Z2267,Z3595⟩,⟨Z598,(R Z1495 u95 95),(R u34 (R u18 Z2561 18) 34),Z3868⟩,⟨Z792,(R u98 Z1826 98),(R u63 (R u55 Z2811 55) 63),Z3967⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4108 u103 103),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1081 18),(R u98 Z2158 98),Z3317⟩,⟨Z512,(R Z1392 u95 95),Z2331,Z3661⟩,⟨Z632,Z1528,Z2636,(R Z3906 u103 103)⟩,⟨(R Z824 u78 78),(R u34 Z1906 34),(R u57 Z2922 57),Z3988⟩⟩,⟨⟨⟨Z276,(R Z4129 u109 109),Z276,Z276⟩,(R (R (R (R u87 Z1177 87) u88 88) u95 95) u119 119),Z2221,Z3437⟩,⟨Z532,Z1423,(R (R Z2380 u78 78) u109 109),Z3756⟩,⟨(R Z746 u47 47),(R (R (R Z1654 u88 88) u95 95) u128 128),Z2681,Z3926⟩,⟨(R u82 Z903 82),(R u98 Z1949 98),(R Z3013 u121 121),Z4016⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4058,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z967,Z2054,Z3117⟩,⟨⟨(R Z400 u88 88),Z4163,(R Z400 u88 88),(R Z400 u88 88)⟩,(R u18 Z1297 18),Z2252,Z3524⟩,⟨Z562,Z1453,Z2479,Z3840⟩,⟨Z780,Z1763,Z2768,(R (R Z3951 u78 78) u109 109)⟩⟩,⟨⟨⟨Z172,Z4081,Z172,Z172⟩,(R (R Z1046 u23 23) u53 53),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3221⟩,⟨(R u65 Z447 65),(R (R Z1363 u31 31) u59 59),Z2271,Z3615⟩,⟨Z614,Z1500,(R u98 (R u82 Z2587 82) 98),Z3876⟩,⟨Z796,(R u98 Z1836 98),(R u55 Z2863 55),Z3972⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4114 u109 109),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1088 18),Z2166,Z3325⟩,⟨Z517,Z1398,Z2337,Z3716⟩,⟨Z638,Z1539,(R Z2643 u119 119),Z3911⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1917 34),(R (R (R u57 Z2938 57) u59 59) u61 61),Z3995⟩⟩,⟨⟨⟨Z302,Z4134,Z302,Z302⟩,(R (R (R u87 Z1181 87) u95 95) u119 119),Z2226,Z3456⟩,⟨Z542,Z1427,(R (R Z2430 u103 103) u109 109),Z3762⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 (R u1 Z1663 1) 34),Z2692,Z3931⟩,⟨(R u82 Z910 82),(R u55 Z1968 55),(R u127 Z3050 127),(R Z4038 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4064,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z981 18),(R Z2058 u103 103),(R Z3122 u128 128)⟩,⟨Z406,(R u18 Z1305 18),Z2256,Z3572⟩,⟨Z571,(R (R Z1473 u31 31) u61 61),(R Z2486 u128 128),Z3854⟩,⟨Z784,Z1792,(R u117 Z2783 117),(R Z3957 u78 78)⟩⟩,⟨⟨⟨Z185,Z4095,Z185,Z185⟩,Z1057,(R u34 Z2132 34),(R Z3225 u128 128)⟩,⟨Z455,Z1369,Z2283,Z3620⟩,⟨Z618,Z1504,(R u55 Z2606 55),Z3895⟩,⟨Z810,(R u98 Z1840 98),Z2872,Z3977⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4118,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1107 82),(R (R Z2195 u47 47) u59 59),Z3333⟩,⟨Z521,Z1403,Z2345,Z3724⟩,⟨(R (R Z667 u78 78) u109 109),(R Z1552 u78 78),Z2655,Z3917⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1932 98),(R u57 Z2969 57),Z3999⟩⟩,⟨⟨⟨Z328,Z4140,Z328,Z328⟩,(R Z1205 u23 23),Z2230,Z3463⟩,⟨Z546,Z1432,(R (R Z2458 u47 47) u64 64),Z3771⟩,⟨Z757,(R u34 Z1719 34),Z2699,Z3936⟩,⟨Z917,(R u55 Z1977 55),(R u127 Z3063 127),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R Z4069 u109 109),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z998 82),Z2065,(R u127 (R u117 Z3165 117) 127)⟩,⟨(R u1 Z417 1),(R u82 Z1323 82),Z2261,Z3579⟩,⟨Z588,Z1482,(R (R Z2538 u97 97) u121 121),Z3861⟩,⟨Z788,Z1799,Z2793,Z3962⟩⟩,⟨⟨⟨Z194,(R (R Z4104 u103 103) u109 109),Z194,Z194⟩,(R u117 (R u87 Z1065 87) 117),(R u98 Z2151 98),(R u127 Z3253 127)⟩,⟨Z489,Z1387,(R (R Z2300 u47 47) u61 61),Z3637⟩,⟨Z626,Z1515,Z2628,Z3901⟩,⟨Z820,Z1867,(R (R Z2908 u88 88) u119 119),Z3984⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4124 u109 109),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1120 82),Z2217,Z3412⟩,⟨Z528,Z1411,Z2369,Z3737⟩,⟨Z675,(R (R Z1629 u31 31) u64 64),Z2670,Z3921⟩,⟨(R u18 Z890 18),(R u98 Z1942 98),Z3003,Z4010⟩⟩,⟨⟨⟨(R u87 Z334 87),Z4146,(R u87 Z334 87),(R u87 Z334 87)⟩,Z1256,Z2235,Z3489⟩,⟨Z551,Z1438,Z2462,Z3794⟩,⟨(R Z771 u95 95),(R u98 Z1737 98),(R u117 Z2744 117),(R Z3941 u78 78)⟩,⟨(R u87 Z950 87),Z2016,(R (R Z3092 u59 59) u64 64),Z4049⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
