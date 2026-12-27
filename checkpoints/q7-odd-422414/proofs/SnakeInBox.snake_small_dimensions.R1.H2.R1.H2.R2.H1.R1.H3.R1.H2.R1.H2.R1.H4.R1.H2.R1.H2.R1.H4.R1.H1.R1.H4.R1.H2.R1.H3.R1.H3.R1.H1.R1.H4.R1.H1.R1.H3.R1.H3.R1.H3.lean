import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 90119) (lf 136901614297257) (lf 3547567) (lf 90119)) (node (lf 14161207443) (lf 1486229663507824650) (lf 3506535) (lf 14161207443)) (node (lf 10738647182) (lf 66526426882133) (lf 12214255651) (lf 10738647182)) (node (lf 7315267629) (lf 136904835670185) (lf 123159664394326) (lf 7315267629))) (node (node (lf 11208351879) (lf 102816283967642) (lf 3522863) (lf 11208351879)) (node (lf 14429659287) (lf 183623408467982) (lf 3162491) (lf 14429659287)) (node (lf 15100813465) (lf 123709622509721) (lf 16241680498) (lf 15100813465)) (node (lf 62125695688721) (lf 1657386792259289136) (lf 16242221170) (lf 62125695688721))) (node (node (lf 13624270987) (lf 581699) (lf 3227973) (lf 13624270987)) (node (lf 119309428072601) (lf 63227757764691) (lf 9664593936) (lf 119309428072601)) (node (lf 1482915) (lf 1654938) (lf 12214362166) (lf 1482915)) (node (lf 8929061900174174208146) (lf 16712114419) (lf 8929061900174174208146) (lf 8929061900174174208146))) (node (node (lf 79174434898054) (lf 118210990497927) (lf 3473751) (lf 79174434898054)) (node (lf 12550627467) (lf 7852433429) (lf 133051108442136) (lf 12550627467)) (node (lf 100616656707719) (lf 133056209641634) (lf 136351925076026) (lf 100616656707719)) (node (lf 828762948696850582) (lf 136904768684216) (lf 828762948696850582) (lf 828762948696850582)))) (node (node (node (lf 1335431) (lf 1116994424628740264) (lf 3522833) (lf 1335431)) (node (lf 86321931657363) (lf 7315497035) (lf 3441009) (lf 86321931657363)) (node (lf 53328528777241) (lf 66526426882121) (lf 524323) (lf 53328528777241)) (node (lf 12685025453) (lf 15906660555) (lf 14362214486) (lf 12685025453))) (node (node (lf 13356032135) (lf 35738221912093) (lf 3473719) (lf 13356032135)) (node (lf 14429642899) (lf 6510223433) (lf 3383707) (lf 14429642899)) (node (lf 123705863905425) (lf 136904298930389) (lf 12482723886) (lf 123705863905425)) (node (lf 32439284441139) (lf 64329148424243) (lf 16241279078) (lf 32439284441139))) (node (node (lf 15944059559947) (lf 696397) (lf 3162443) (lf 15944059559947)) (node (lf 7969822190145161576584) (lf 14430150867) (lf 10200834072) (lf 7969822190145161576584)) (node (lf 1482925) (lf 53332555702301) (lf 12214648886) (lf 1482925)) (node (lf 12416622771) (lf 9150688575524852891828) (lf 12416622771) (lf 12416622771))) (node (node (lf 114908697059469) (lf 7047159881) (lf 3318163) (lf 114908697059469)) (node (lf 12550627467) (lf 14564368533) (lf 100066027552796) (lf 12550627467)) (node (lf 3825541129) (lf 958565) (lf 1876032) (lf 3825541129)) (node (lf 100617260679318) (lf 16376496316) (lf 100617260679318) (lf 100617260679318)))) (node (node (node (lf 89070240874630) (lf 4094124075) (lf 3227941) (lf 89070240874630)) (node (lf 47830433718279) (lf 7315496973) (lf 3539313) (lf 47830433718279)) (node (lf 35736342700049) (lf 66526963769417) (lf 14362001443) (lf 35736342700049)) (node (lf 1360113478899417126) (lf 129757540335786) (lf 15033221216) (lf 1360113478899417126))) (node (node (lf 110512261111943) (lf 12685058205) (lf 3375425) (lf 110512261111943)) (node (lf 14429905047) (lf 62128917192781) (lf 9664053264) (lf 14429905047)) (node (lf 811043) (lf 123709622395033) (lf 15033172014) (lf 811043)) (node (lf 133602945179827) (lf 134706483585203) (lf 136355683172466) (lf 133602945179827))) (node (node (lf 95118293082253) (lf 1876169) (lf 3359055) (lf 95118293082253)) (node (lf 1286299) (lf 16309215443) (lf 102264782405656) (lf 1286299)) (node (lf 1368103) (lf 1585320401323098144) (lf 12482773050) (lf 1368103)) (node (lf 12685090997) (lf 1693419988130267192) (lf 12685090997) (lf 12685090997))) (node (node (lf 1204243) (lf 14564270279) (lf 3490145) (lf 1204243)) (node (lf 103914386186381) (lf 1540279456911376406) (lf 117658213859356) (lf 103914386186381)) (node (lf 12416589993) (lf 2007269) (lf 16643981376) (lf 12416589993)) (node (lf 66524279136281) (lf 3162371) (lf 66524279136281) (lf 66524279136281)))) (node (node (node (lf 4764852231) (lf 103916399583387) (lf 3359023) (lf 4764852231)) (node (lf 10268893331) (lf 14027432077) (lf 3424633) (lf 10268893331)) (node (lf 10805813401) (lf 136903762043093) (lf 1335398) (lf 10805813401)) (node (lf 35737416622125) (lf 1941677) (lf 835685) (lf 35737416622125))) (node (node (lf 5033287691) (lf 1441187618913452080) (lf 3506497) (lf 5033287691)) (node (lf 48929945346057) (lf 114912656949392) (lf 9664225296) (lf 48929945346057)) (node (lf 1859747) (lf 9150562459341049888920) (lf 16241279022) (lf 1859747)) (node (lf 133602945163411) (lf 1099011914909499570) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 3154239499) (lf 1630279) (lf 3539279) (lf 3154239499)) (node (lf 10537361547) (lf 1744981) (lf 123155503644696) (lf 10537361547)) (node (lf 56628540203047) (lf 15101264032) (lf 12483076154) (lf 56628540203047)) (node (lf 1396146674501828646) (lf 136905641107641) (lf 1396146674501828646) (lf 1396146674501828646))) (node (node (lf 12013707411) (lf 15638077641) (lf 3342691) (lf 12013707411)) (node (lf 87971266216078) (lf 118761685827734) (lf 133051376877596) (lf 87971266216078)) (node (lf 32438747488267) (lf 1612345298024710182) (lf 835651) (lf 32438747488267)) (node (lf 66524816023593) (lf 3350935) (lf 66524816023593) (lf 66524816023593))))) (node (node (node (node (lf 9518817198302440800262) (lf 136901614297241) (lf 3326217) (lf 9518817198302440800262)) (node (lf 12013756563) (lf 1679563) (lf 3539303) (lf 12013756563)) (node (lf 10335993998) (lf 53332287348809) (lf 12215148598) (lf 10335993998)) (node (lf 7315365933) (lf 128108407095464) (lf 14362124374) (lf 7315365933))) (node (node (lf 13355835527) (lf 1548349) (lf 3326259) (lf 13355835527)) (node (lf 118207768879239) (lf 1712209) (lf 3187075) (lf 118207768879239)) (node (lf 15100813457) (lf 136903762043081) (lf 16643981347) (lf 15100813457)) (node (lf 62126769446953) (lf 1990771) (lf 16643981413) (lf 62126769446953))) (node (node (lf 11476885643) (lf 614467) (lf 3293509) (lf 11476885643)) (node (lf 6789122479188201341064) (lf 47834460741651) (lf 133050571571216) (lf 6789122479188201341064)) (node (lf 1417385) (lf 14094516378) (lf 117659958689846) (lf 1417385)) (node (lf 3825639475) (lf 16443662549) (lf 3825639475) (lf 3825639475))) (node (node (lf 82209907429036952849072140) (lf 13423403142) (lf 3490135) (lf 82209907429036952849072140)) (node (lf 1269899) (lf 14564368595) (lf 136349643374616) (lf 1269899)) (node (lf 92370185240710) (lf 827491) (lf 548928) (lf 92370185240710)) (node (lf 101167352135846) (lf 942139) (lf 101167352135846) (lf 101167352135846)))) (node (node (node (lf 1204363) (lf 1116994424494424216) (lf 3522841) (lf 1204363)) (node (lf 99516339658901) (lf 6241787981) (lf 3457393) (lf 99516339658901)) (node (lf 35736342732817) (lf 66526426882073) (lf 1335360) (lf 35736342732817)) (node (lf 11879686285) (lf 15906463915) (lf 133055269191766) (lf 11879686285))) (node (node (lf 7305658333200028598407) (lf 12685107381) (lf 3506487) (lf 7305658333200028598407)) (node (lf 118209782145171) (lf 7584096337) (lf 83572547584016) (lf 118209782145171)) (node (lf 1008894837687255184) (lf 123709622493337) (lf 524334) (lf 1008894837687255184)) (node (lf 32439284424723) (lf 7718330451) (lf 16643981414) (lf 32439284424723))) (node (node (lf 24740957921293) (lf 11953940565911115726914) (lf 3244363) (lf 24740957921293)) (node (lf 10537361555) (lf 133605092925651) (lf 10939990040) (lf 10537361555)) (node (lf 1876141) (lf 1567303803253391388) (lf 12214730806) (lf 1876141)) (node (lf 12685058227) (lf 2039929) (lf 12685058227) (lf 12685058227))) (node (node (lf 7674566190327676371080) (lf 5973286921) (lf 3375457) (lf 7674566190327676371080)) (node (lf 1286173) (lf 1761367) (lf 102265050841116) (lf 1286173)) (node (lf 7046766601) (lf 1876195) (lf 835648) (lf 7046766601)) (node (lf 1515577) (lf 1999036) (lf 1515577) (lf 1515577)))) (node (node (node (lf 1543577607) (lf 3959840811) (lf 3309861) (lf 1543577607)) (node (lf 47832447000599) (lf 14027432139) (lf 3342709) (lf 47832447000599)) (node (lf 53328528744465) (lf 53332287234073) (lf 14362632278) (lf 53328528744465)) (node (lf 1360113478899417102) (lf 1941613) (lf 15033303136) (lf 1360113478899417102))) (node (node (lf 92919001391241) (lf 12684992669) (lf 3408193) (lf 92919001391241)) (node (lf 118209782145159) (lf 62128917192721) (lf 100065222246416) (lf 118209782145159)) (node (lf 1368227) (lf 136904298930329) (lf 1876014) (lf 1368227)) (node (lf 102816485367955) (lf 134156727894226) (lf 102816485367955) (lf 102816485367955))) (node (node (lf 918828892453707914) (lf 1745101) (lf 3440975) (lf 918828892453707914)) (node (lf 102814874558611) (lf 14430134419) (lf 10201071640) (lf 102814874558611)) (node (lf 30239724216359) (lf 1585320401323032608) (lf 12482797626) (lf 30239724216359)) (node (lf 16443187381) (lf 1693419988130136120) (lf 16443187381) (lf 16443187381))) (node (node (lf 3422724115) (lf 15638012103) (lf 3514795) (lf 3422724115)) (node (lf 720662262378037388) (lf 1540278906820018198) (lf 123155772080156) (lf 720662262378037388)) (node (lf 15637881001) (lf 1612345848116297798) (lf 14362001475) (lf 15637881001)) (node (lf 35737953542169) (lf 3187075) (lf 35737953542169) (lf 35737953542169)))) (node (node (node (lf 9597689991) (lf 103366643826842) (lf 3440943) (lf 9597689991)) (node (lf 100615582834835) (lf 183623811153990) (lf 3449251) (lf 100615582834835)) (node (lf 10805813393) (lf 119311441764505) (lf 917539) (lf 10805813393)) (node (lf 35737416622121) (lf 1657386792527921232) (lf 917605) (lf 35737416622121))) (node (node (lf 9597722763) (lf 1441187618913452064) (lf 3522881) (lf 9597722763)) (node (lf 48929945329673) (lf 123159329734800) (lf 117657408552976) (lf 48929945329673)) (node (lf 10773348927599370633250) (lf 14161633435) (lf 16643981358) (lf 10773348927599370633250)) (node (lf 133603213598867) (lf 133605831098546) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 3154239495) (lf 5839069255) (lf 3342675) (lf 3154239495)) (node (lf 12550643867) (lf 6241820755) (lf 10201374744) (lf 12550643867)) (node (lf 56628003266567) (lf 15101198496) (lf 15369453626) (lf 56628003266567)) (node (lf 1396146674501828630) (lf 136905574121688) (lf 1396146674501828630) (lf 1396146674501828630))) (node (node (lf 14161191059) (lf 15638143177) (lf 3359079) (lf 14161191059)) (node (lf 87971266216078) (lf 118211594469526) (lf 136349911810076) (lf 87971266216078)) (node (lf 12550758539) (lf 1908841) (lf 917571) (lf 12550758539)) (node (lf 66524816023577) (lf 3449251) (lf 66524816023577) (lf 66524816023577))))) (node (node (node (node (lf 1138823) (lf 136901614182553) (lf 3457297) (lf 1138823)) (node (lf 14161240211) (lf 1663115) (lf 3244397) (lf 14161240211)) (node (lf 1318945) (lf 66526963769431) (lf 12482723875) (lf 1318945)) (node (lf 7315234829) (lf 1941731) (lf 15369683030) (lf 7315234829))) (node (node (lf 11208417415) (lf 35738222026781) (lf 3359031) (lf 11208417415)) (node (lf 118209782161559) (lf 6510223437) (lf 3342715) (lf 118209782161559)) (node (lf 123705863938201) (lf 119311441666201) (lf 16644333688) (lf 123705863938201)) (node (lf 62126769446929) (lf 7852679267) (lf 16644874360) (lf 62126769446929))) (node (node (lf 13624369291) (lf 680003) (lf 3342661) (lf 13624369291)) (node (lf 7969714099905612644488) (lf 63227757748243) (lf 136349106503696) (lf 7969714099905612644488)) (node (lf 1482921) (lf 14094516378) (lf 123157516910646) (lf 1482921)) (node (lf 7852171315) (lf 16712114389) (lf 7852171315) (lf 7852171315))) (node (node (lf 82209907429036952849072136) (lf 14362927238) (lf 3539287) (lf 82209907429036952849072136)) (node (lf 1532059) (lf 16443416787) (lf 10940022812) (lf 1532059)) (node (lf 3825541159) (lf 860261) (lf 14362001472) (lf 3825541159)) (node (lf 101167352135830) (lf 25368084538) (lf 101167352135830) (lf 101167352135830)))) (node (node (node (lf 1335435) (lf 1531963) (lf 3391773) (lf 1335435)) (node (lf 954862087519248530) (lf 7315529805) (lf 3482023) (lf 954862087519248530)) (node (lf 53328528777233) (lf 66526963769429) (lf 548899) (lf 53328528777233)) (node (lf 12684992653) (lf 1859787) (lf 136353804124246) (lf 12684992653))) (node (node (lf 9740205152083657170950) (lf 12685107373) (lf 3522871) (lf 9740205152083657170950)) (node (lf 12282159239) (lf 6510223377) (lf 85771570872336) (lf 12282159239)) (node (lf 319523) (lf 136903762026649) (lf 548910) (lf 319523)) (node (lf 92487031319405306755432466) (lf 7718330419) (lf 16241279088) (lf 92487031319405306755432466))) (node (node (lf 42333143965709) (lf 1679561) (lf 3293515) (lf 42333143965709)) (node (lf 10537361547) (lf 16309199059) (lf 10200924184) (lf 10537361547)) (node (lf 1876149) (lf 1843297) (lf 133053121708086) (lf 1876149)) (node (lf 12148170901) (lf 66527500640313) (lf 12148170901) (lf 12148170901))) (node (node (lf 7674638247921714299016) (lf 7047028745) (lf 3440993) (lf 7674638247921714299016)) (node (lf 85835946946058649289785356) (lf 1540279456911474758) (lf 10469507100) (lf 85835946946058649289785356)) (node (lf 12416524455) (lf 1908965) (lf 917568) (lf 12416524455)) (node (lf 35737953558553) (lf 1933500) (lf 35737953558553) (lf 35737953558553)))) (node (node (node (lf 2617319431) (lf 3959840795) (lf 3326245) (lf 2617319431)) (node (lf 47832446984211) (lf 15906480331) (lf 3252619) (lf 47832446984211)) (node (lf 53330676293657) (lf 66526963769369) (lf 15033172003) (lf 53330676293657)) (node (lf 1360113478899384334) (lf 1639370194458083372) (lf 133055940280416) (lf 1360113478899384334))) (node (node (lf 110512261243017) (lf 851282596235411612) (lf 3440961) (lf 110512261243017)) (node (lf 7896026202252887867526) (lf 123709085556881) (lf 102264245534736) (lf 7896026202252887867526)) (node (lf 1400995) (lf 136903761928345) (lf 835630) (lf 1400995)) (node (lf 102816619585683) (lf 134156727894194) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 1171471) (lf 1876181) (lf 3457359) (lf 1171471)) (node (lf 10537361555) (lf 16309182611) (lf 10201096216) (lf 10537361555)) (node (lf 56628540153895) (lf 1585320401054597152) (lf 117660227125306) (lf 56628540153895)) (node (lf 16443220149) (lf 1693419987324829752) (lf 16443220149) (lf 16443220149))) (node (node (lf 3422740499) (lf 13490512009) (lf 3539297) (lf 3422740499)) (node (lf 846764701413228692) (lf 118761685926086) (lf 10469818396) (lf 846764701413228692)) (node (lf 1400875) (lf 1612345848116297766) (lf 15033172035) (lf 1400875)) (node (lf 66524816023605) (lf 3227907) (lf 66524816023605) (lf 66524816023605)))) (node (node (node (lf 10134560903) (lf 103366643761306) (lf 3457327) (lf 10134560903)) (node (lf 10268893319) (lf 183623811153934) (lf 3506553) (lf 10268893319)) (node (lf 15100813469) (lf 123709622509769) (lf 1335408) (lf 15100813469)) (node (lf 35737416622097) (lf 1657386792527921200) (lf 1876080) (lf 35737416622097))) (node (node (lf 10403045515) (lf 1441187618913386528) (lf 3547567) (lf 10403045515)) (node (lf 84628054252200188107210772) (lf 123159329702032) (lf 123154966773776) (lf 84628054252200188107210772)) (node (lf 1384611) (lf 1720522) (lf 102266795671606) (lf 1384611)) (node (lf 6863008549520194945170) (lf 2007157) (lf 6863008549520194945170) (lf 6863008549520194945170))) (node (node (lf 9731956875) (lf 6912925767) (lf 3359063) (lf 9731956875)) (node (lf 12550627475) (lf 7852433491) (lf 10201382936) (lf 12550627475)) (node (lf 56628540137479) (lf 1859683) (lf 12483084346) (lf 56628540137479)) (node (lf 1396146674501730326) (lf 136905574121656) (lf 1396146674501730326) (lf 1396146674501730326))) (node (node (lf 10403111059) (lf 8560262142083443769480) (lf 3424615) (lf 10403111059)) (node (lf 10738679958) (lf 1777753) (lf 376867) (lf 10738679958)) (node (lf 837764100167843978) (lf 66528037642343) (lf 16241279043) (lf 837764100167843978)) (node (lf 136901614297269) (lf 3482023) (lf 136901614297269) (lf 136901614297269))))) (node (node (node (node (lf 1204359) (lf 833265998702641304) (lf 3490065) (lf 1204359)) (node (lf 14161436819) (lf 6241755211) (lf 3375473) (lf 14161436819)) (node (lf 35736342732825) (lf 53332287348761) (lf 12483584058) (lf 35736342732825)) (node (lf 12684992683) (lf 1941707) (lf 14362132566) (lf 12684992683))) (node (node (lf 13355901063) (lf 35738221977629) (lf 3424567) (lf 13355901063)) (node (lf 12282159251) (lf 7583965261) (lf 3416479) (lf 12282159251)) (node (lf 123705863938193) (lf 136903762043033) (lf 12214255662) (lf 123705863938193)) (node (lf 1466419) (lf 7852679251) (lf 917606) (lf 1466419))) (node (node (lf 13624500363) (lf 811075) (lf 3162439) (lf 13624500363)) (node (lf 7969822186296669536392) (lf 12470512450370236071954) (lf 85772107743256) (lf 7969822186296669536392)) (node (lf 1876137) (lf 53332555767837) (lf 15369420854) (lf 1876137)) (node (lf 4094107701) (lf 16712114357) (lf 4094107701) (lf 4094107701))) (node (node (lf 82209907429036952849055752) (lf 4899528713) (lf 3244381) (lf 82209907429036952849055752)) (node (lf 12550627475) (lf 16443449557) (lf 10469359644) (lf 12550627475)) (node (lf 2751782921) (lf 893029) (lf 15033172032) (lf 2751782921)) (node (lf 101167352037526) (lf 1999084) (lf 101167352037526) (lf 101167352037526)))) (node (node (node (lf 1335443) (lf 4094124083) (lf 3178789) (lf 1335443)) (node (lf 1237015) (lf 7315628109) (lf 3506545) (lf 1237015)) (node (lf 53330676293661) (lf 53332287332377) (lf 1335363) (lf 53330676293661)) (node (lf 15906349229) (lf 1663147) (lf 15033213024) (lf 15906349229))) (node (node (lf 84122371432583) (lf 12685107357) (lf 3350935) (lf 84122371432583)) (node (lf 14429642887) (lf 7583965201) (lf 10939924496) (lf 14429642887)) (node (lf 417827) (lf 136904298930377) (lf 14362001454) (lf 417827)) (node (lf 102816619602099) (lf 134706483716307) (lf 16643981424) (lf 102816619602099))) (node (node (lf 86321394720907) (lf 1745097) (lf 3342667) (lf 86321394720907)) (node (lf 12550643867) (lf 14295916691) (lf 100065759117336) (lf 12550643867)) (node (lf 1026919682631073954) (lf 1585320401323098192) (lf 136351656640566) (lf 1026919682631073954)) (node (lf 16443154611) (lf 1693419988130267224) (lf 16443154611) (lf 16443154611))) (node (node (lf 7674638256168252850312) (lf 14027399367) (lf 3473761) (lf 7674638256168252850312)) (node (lf 86322065875085) (lf 1540279456911474710) (lf 10469531676) (lf 86322065875085)) (node (lf 15637749927) (lf 1941733) (lf 16241279040) (lf 15637749927)) (node (lf 66524816023607) (lf 16376496316) (lf 66524816023607) (lf 66524816023607)))) (node (node (node (lf 1543626759) (lf 103916399648923) (lf 3326247) (lf 1543626759)) (node (lf 47832446984199) (lf 15906513101) (lf 3375481) (lf 47832446984199)) (node (lf 53330676293649) (lf 123709622509781) (lf 15033720928) (lf 53330676293649)) (node (lf 1360112928808026126) (lf 1941709) (lf 136354475212896) (lf 1360112928808026126))) (node (node (lf 2885804043) (lf 35738222010417) (lf 3473729) (lf 2885804043)) (node (lf 1253401) (lf 123709085524113) (lf 9664200720) (lf 1253401)) (node (lf 1466531) (lf 8265118743802991411352) (lf 917550) (lf 1466531)) (node (lf 133603213631667) (lf 134156727763122) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 3154255887) (lf 125358554317000) (lf 3490127) (lf 3154255887)) (node (lf 102814874558603) (lf 1089988771796639890) (lf 117657945423896) (lf 102814874558603)) (node (lf 30239724199943) (lf 15101264080) (lf 123157785346106) (lf 30239724199943)) (node (lf 1499191) (lf 136905641238713) (lf 1499191) (lf 1499191))) (node (node (lf 5570224147) (lf 14564335817) (lf 3309923) (lf 5570224147)) (node (lf 846764701413228684) (lf 118761685926038) (lf 10469900316) (lf 846764701413228684)) (node (lf 32438747504683) (lf 1612345848116068390) (lf 827459) (lf 32438747504683)) (node (lf 35737953443865) (lf 3326211) (lf 35737953443865) (lf 35737953443865)))) (node (node (node (lf 10134610055) (lf 846779546229620890) (lf 3506479) (lf 10134610055)) (node (lf 12282175639) (lf 183623811121166) (lf 3539321) (lf 12282175639)) (node (lf 10805780625) (lf 136904298930391) (lf 16241279011) (lf 10805780625)) (node (lf 62126769446959) (lf 1657386792527724592) (lf 16241279077) (lf 62126769446959))) (node (node (lf 11476787339) (lf 1441187618644951072) (lf 3178821) (lf 11476787339)) (node (lf 119307280507029) (lf 1728595) (lf 9664512016) (lf 119307280507029)) (node (lf 1417379) (lf 1720474) (lf 12214337590) (lf 1417379)) (node (lf 8929043885775664726162) (lf 13724904574675183108148) (lf 8929043885775664726162) (lf 8929043885775664726162))) (node (node (lf 9731956871) (lf 98531217821732469624815622) (lf 3424599) (lf 9731956871)) (node (lf 1269907) (lf 6241853525) (lf 10201464856) (lf 1269907)) (node (lf 88858040197222780681601030) (lf 13060808269526108487714) (lf 12483166266) (lf 88858040197222780681601030)) (node (lf 1396146124410372118) (lf 136905573990584) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 12013723795) (lf 1663051) (lf 3457383) (lf 12013723795)) (node (lf 10738679950) (lf 53332287348821) (lf 1335342) (lf 10738679950)) (node (lf 7315234859) (lf 62129454243913) (lf 16643981379) (lf 7315234859)) (node (lf 101717107875993) (lf 3514795) (lf 101717107875993) (lf 101717107875993))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16ce0d081a50a55 0x16cc258819f096d 0x16d6155829a8b67 0xe822dbc27704ad) (w 0x12a423d45b98b66 0x11f424d841a88f7 0x16441be85968b77 0x16fe18a84dc8b7b)) (q (w 0x12a421845c186fa 0x164c18a84de8b87 0x1f410d45c58b5e 0x10ee200843a8b8f) (w 0x16fe2d585bf0b21 0x10d42e4c49b0931 0x126424d84888b97 0xc9619282568913))) (q (q (w 0x11b22e6c4a90831 0xd5424cc4990936 0xf3a2e8c3d30b9f 0x12a424b45d386fa) (w 0x175e23d84968bab 0x10622ecc3fd08fd 0x175421244198b86 0x1776168833c8bb7)) (q (w 0x121a149c2930b6d 0x125424245b78952 0x4ec1ca8411090b 0xe5424284408823) (w 0x11cc20343958496 0x12160ac8190880f 0x8fa2efc5cd090d 0x89427b45e1833e)))) (q (q (q (w 0x179605182f88bc7 0xe822dcc37d0b71 0x421e6c355079a 0x40a0ddc1370376) (w 0x7bc0ec45e78162 0x17ae0e481bc8bd3 0xd641ad82e30525 0xf822f6c341067e)) (q (w 0x8bc2a84327864e 0x27c05085428bdf 0x144c00845f181fa 0x17d623984708be7) (w 0x123422a45f78872 0x115e239845688ab 0xfec21345f9883e 0x142e2858010884f))) (q (q (w 0x4228bc5170021 0xc6c19245078a0e 0x6541fe841c8637 0x12a42124325886e) (w 0x10962e583d2883b 0x7742fdc41d0861 0xffe1ff842a8bfb 0x10ae1b7837107cd)) (q (w 0x117222fc49b08bd 0x180624b85ff8952 0x180e1d084010921 0x1082302c5030021) (w 0x117c22944018802 0x150c0f7858c8c0f 0xc142a746098aca 0x11aa305c5450a86))))) (q (q (q (q (w 0x170c22e460d8bfe 0x159c0f7859688bb 0x38400845c38a8a 0x1614289814e8c1f) (w 0x184e21f824a8c23 0xfe609d83f90829 0x37420ac09901f9 0x185e1e083de8c2b)) (q (w 0xed2289c5130c1d 0x1854008460f86e2 0x40a281c53d0a06 0xb4c17b461981ca) (w 0x4cc09b81e88c37 0x187e1e083b48c3b 0x3f2310c3250479 0x37c008462381be))) (q (q (w 0x12a625484508c4b 0x11f41bb462788d6 0x89427a43fb87f6 0xdf41bb46298aba) (w 0x18b627f80108c57 0x23230ec61d0021 0x4cc0b1408d839a 0x7361fe848a82c7)) (q (w 0x18be29783050a75 0xe72318c19d047d 0x46407e45df8bbe 0x95a31ac0a10c67) (w 0x74410d46378592 0x128c1f846398392 0x4ec001840f0c77 0x18f606f850a881f)))) (q (q (q (w 0x18fe0c984190479 0xfc61f983f10005 0xf521f9c0df0a2d 0x138a2edc1dd0bb6) (w 0xcfa320c1ed03de 0x7c41e9464381ca 0x191e0ac83788c8b 0xd8609c836b06c1)) (q (w 0x17a2214c3fd0851 0x1142324c23f0bf6 0x192e1d085b78b6e 0xf9a1fec3fd086d) (w 0xff4245464d877a 0xe7c245c23f07fb 0xef411183ea8c9f 0x177e2ef81928ca3))) (q (q (w 0x194e07382d30689 0x195611d85fb03b5 0xcfa326c3930c99 0x7541f3465781ce) (w 0x10a423f465987da 0xf9c0ea83c88853 0xb9416b447f87da 0x19761c983ec8cb7)) (q (w 0x394110465f8446 0x112625184488cc3 0x198e29b819d0981 0x16cc3314665833e) (w 0x199e0f885708cc7 0xbdc334c27104c5 0xb441a2466b85f6 0x11f624d847c8cdb)))))) (q (q (q (q (q (w 0x126e012802905f5 0x95a228c5d508a1 0xd6a2eac317063a 0xcbc12b466f823a) (w 0x19ce0a1820a8ce3 0xf4a33ac3610721 0x107424346778616 0xddc21481dc8cf3)) (q (w 0xf7c0b983828853 0x180c210467b87b6 0x7940b681628843 0x4233ec1e90c07) (w 0x18ec21f44cb8996 0x103a21fc24b0006 0x4231dc1a90356 0x17407f413d827a))) (q (q (w 0x1a061ae83b48cff 0x882341c1b703d1 0x9dc1ac4685836e 0xb9c1f3468786b6) (w 0x17409180fe8d13 0x1a3615983548d17 0xbda239c473091d 0xa0c1a0468f85a2)) (q (w 0x179618d85e48d23 0xd42349c1210c29 0x5cc1ef4695860e 0x9c417b417387b6) (w 0xb442d6469785f6 0xe241d9469987c6 0xec41e4469b87ce 0x109411d43b1839e)))) (q (q (q (w 0x1a76072821a884b 0x1a7e178860d06a9 0x1a86198832b04ad 0xf52338c3290ce1) (w 0x173e1be83150b9e 0x3fa238c47308e1 0x47c07c447381a2 0x189c14d40f980ba)) (q (w 0xffc23146a386aa 0x118e087852a87ff 0x139a352c2ab0735 0xf0c1d9446388c6) (w 0x1aa615483548d4f 0x92a353c3890d4d 0x175c1ea4445888a 0x14d429b837d06e6))) (q (q (w 0x24c08a869e8d57 0x174c244839a8d5b 0x122629a853706fa 0xbda216c43d0859) (w 0x1222013c2f5004e 0xcf2244c5370556 0x98c17a46a78d4e 0xaac1cf4263804e)) (q (w 0x79401281628d5f 0xe5c12b46b183c6 0x1a9e29986a70d67 0x14cc35382cd0d65) (w 0x1ace1be83728d4f 0xf9a220c4410495 0xa0c19e46b58782 0x5be0b783828d6f))))) (q (q (q (q (w 0x92a35cc6a70d69 0x1adc12b424b8886 0x6041ca44438a66 0xf3e24c83ce8303) (w 0x11462da84510ba5 0x1aee29a86b30a6d 0xf9a35ec3c307cd 0x110e22183c30d4e)) (q (w 0x95a35fc25d0b69 0xebc1f346c18506 0xbb2361c4430d4e 0x96414f46018c02) (w 0x1b1e0f6823e8d8b 0x5f4364c18707d9 0xd0402184ff01ca 0xb3412b82830722))) (q (q (w 0x1b0c22186a70a66 0x1e603c808c859b 0xf22046c1370381 0x4dc0df41c186e2) (w 0x5f609a817c837f 0xe0a0dec1370379 0x4dc2f5438386da 0xec61b883b08793)) (q (w 0x97a1b4c369077d 0x90c140425f8482 0x6b609781ac8503 0xb1a096c12d02bd) (w 0x4c41af415f848a 0xd7e2928624858f 0xa1dfc3070d59 0xfd400143f787ee)))) (q (q (q (w 0x4ee209813a8007 0xf921fac4a507c9 0x129c20643e58942 0x10162468404881b) (w 0x102a204c43d0811 0x128c223440b887a 0xf9625183e48827 0x1102001c4950005)) (q (w 0x11a4226443d892a 0x92e234824a8883 0x105a201c42f0805 0x10bc2114417885e) (w 0xfde21783f68847 0x42099c1330021 0x4e400841418282 0x4d609a80108273))) (q (q (w 0x4209bc1370021 0x143c008413f827e 0x111e28c8010885f 0x42226c5210021) (w 0x139400844698a3a 0x12562928010891b 0x53a008c4af0021 0x340a740098012)) (q (w 0x3e007814e801b 0x53e1b18247058d 0x174a163c2e50761 0x2409b43638c02) (w 0x89411d43b1801a 0x1c040867c8943 0x8f41fe839e8947 0x129e067821a894b))))))) (q (q (q (q (q (q (w 0x33407f803b01e5 0xad4093835a8077 0x12be2e583d4824f 0x2431644e5847e) (w 0x1a0227fc00d001e 0x29c0f2450f834e 0xafc19f45198372 0x148604982ee8a3b)) (q (w 0x125c11d865107a5 0x149623285ff0876 0xd022e5c05f0201 0x1f431645eb81ca) (w 0x114300c2f7004e 0xae2312c33d067e 0x19461ac83570246 0xcfc07283e30a51))) (q (q (w 0x14cc12b865105c6 0xf9a328c2cd0a72 0xff41d04681878a 0x21c25143fd847e) (w 0x1a9e0ea81c08947 0x1ab607e80bf01e5 0xfb2361c02305f5 0x13fa353c3e70d4e)) (q (w 0x6412f44ff8a66 0x1a2634486a68033 0xbe2365c1150475 0x6414d46cd8142) (w 0xa1c14d4019853a 0x5c1fb428b8516 0x1b3e14f829b0072 0xbc403b815f08b6)))) (q (q (q (w 0x34419f415f85da 0x10f4233834a88b7 0xa0c18d86008da3 0x14cc19e833f050a) (w 0xa6c01c82808c03 0xa3c0c046d3853e 0x6061be839b0742 0xd42312c2d10c49)) (q (w 0xd022fbc23b0bee 0x1b5e07486d5850a 0x11841d285d90d75 0x190c15f82ed06c6) (w 0x14ec29a825d0a6e 0xf8c294862f0a5e 0x1b3c22743638a72 0xe9c17746cf8da6))) (q (q (w 0xa1407183408db3 0x1a6c1de84508db7 0x14d419e827f0a6e 0x18bc1b1853504ba) (w 0x174a228c53b0a5e 0x17240af82ed05ba 0x11ac23684a90bfe 0xb7612e82ab069e)) (q (w 0xa2c23b84410da5 0x1aec15582dd029e 0xe8c27e852d0a6e 0xbb423085d908aa) (w 0x14ec29a825d057e 0x14bc317845106c6 0x8bc231835485bb 0xef424783eb0bea))))) (q (q (q (q (w 0x1a9c1c984890736 0x14dc29a837d0556 0x14a432182c90a76 0xd8e16e853907c6) (w 0x874220c1cb037d 0xbe2231c22108a3 0xe5c12b846d84c2 0x1b5c31682fd0a66)) (q (w 0x11fc29c83e30a52 0xb4c164862d0146 0xd8c18a84cd0c02 0x14e41f185290dae) (w 0xd8e16e853b0a66 0xbec03e80af0c59 0xcf4022844304e2 0xd8c1688625067e))) (q (q (w 0xa1433642dd85ba 0xd0404282d686c7 0x94c14186b70887 0x11fe04181e488ef) (w 0x1a9a244c25d05d9 0xd6c328829704a6 0x123e16e85310d0e 0x94c27ec3970d4d)) (q (w 0x174e16e85310ca2 0x8fc0fd81210999 0x16cc1cf84910876 0xb74298853b0a56) (w 0x48c25882af020a 0x174c12786a70726 0x14dc24782dd0a62 0x123c34382cc891f)))) (q (q (q (w 0x78a2e9c2dd0a62 0x24409645d9836e 0xddc20b81a30126 0x11ec23c823f05e2) (w 0x125c0a7843b0bfe 0x7ec1ea86ab093e 0x14dc29a837d020e 0x139c266852b0616)) (q (w 0x14d412e811d0242 0x123c2e983a30a76 0x14ba048c2dd0a62 0x24624780910c4a) (w 0x7341e9864d073d 0x8fc21a84370b92 0x14ac2d982af03f6 0xbf408281230962))) (q (q (w 0x133429d85d30a6e 0x123c16680910662 0xbe2048c2dd0a62 0x184a096c261015e) (w 0x14da0d1c6d30892 0xc8c23642dd8556 0x6fc20bc2570162 0x21c1e2862d05ae)) (q (w 0x87411083e70396 0xd04299838f070e 0x39434886d7067e 0x154362448f8122) (w 0x14a2258c10305f2 0x123e29c83e3091e 0xc66191831904ad 0x95a0bec04302f9)))))) (q (q (q (q (q (w 0xa02196c335065a 0x110c19e4335889e 0x113e0e884fe8887 0xfb2273c0d5067d) (w 0xfaa294c399045a 0x149a299c3c70456 0x80429584cd077e 0x8641c843bf840a)) (q (w 0xa0c348839707da 0xefe1df84fe8433 0x11da266c3610431 0x6d40f444ff863e) (w 0x14de10083e08a4f 0xcf22e9c18f07d5 0xa561688319052a 0x1ae2300c1b70435))) (q (q (w 0x189624780910646 0xfac1cc81d1077d 0xf7429a825d0d6a 0x14bc35c827b05ba) (w 0x2441e085310c4a 0xa5435a42dd891e 0xefe072821c852b 0x1ad41f5818f089d)) (q (w 0xb741e0817307be 0xd5a16ec091091e 0xcbc1e083db04f2 0x24424782dd059a) (w 0x93c1e2867a8123 0xb760e88234859b 0x95a227c3070a41 0x13f412b448f8d02)))) (q (q (q (w 0x126624c835089fb 0xd521d4c3a903b5 0xc141aa452188e2 0x139e16a84e68a63) (w 0xe821e7c3cf06a9 0x14d6159868d08e2 0x1b320c7c18f0469 0x32c07d46258636)) (q (w 0x18be1be83a08c5b 0x402328c0a701f9 0x204099466d813e 0x32c302467b804a) (w 0x1a6e0fd854e8d03 0x14fa340c0cd0d01 0x882355c4e90216 0x7ec2fb46b982f6))) (q (q (w 0x66c09d45f7862a 0x3941a2413b8332 0x3c00686048333 0x36c10e419b8a8e) (w 0x66e004819a8d77 0x1b1617382e30765 0x40a366c22f0439 0xfaa36ec0df0132)) (q (w 0x47407f46df8396 0x189c14e46e1819e 0x66e2a3819a8c4f 0x13960cf837d09c9) (w 0x175e1ea85d706ed 0xa9c14d82890735 0x11ec243848108ae 0xbd433d82f8854f))))) (q (q (q (q (w 0x1fc00f81368cf7 0x108621081948dc7 0x4da2fec5fd047d 0x2a431146e580fe) (w 0x1b9e169866a8c47 0xb441d981cf0775 0x1ba40de83ba8dd3 0x30409541bd85a2)) (q (w 0x17f60f685fc8183 0x3f21f9c0e307e5 0x67c36346e98152 0x106620c81908d8f) (w 0x1bae13d827305f1 0x1bb6218841d03b1 0xbec17b80230cd1 0x1bbe111863e8cd3))) (q (q (w 0x1bc606f80810205 0x17ca379c0d10681 0x2d237ac0ad014e 0x40a05ac0050016) (w 0x2b437246f78dea 0x164237cc1e703c6 0x5440c846fb82b2 0x1bfe02a81028dfb)) (q (w 0x126024804b081d 0xd02025c39707cd 0xf9c1c383eb042e 0x95c13d83dd0792) (w 0xed41d980870096 0xf9a207c6c50782 0xdbe1e0840f06de 0xec41cc822d07d1)))) (q (q (q (w 0xf6c1e481c906da 0x21c1b783df02e6 0x7261e083b50766 0xa7a1b7c19f0bbd) (w 0xabc1d043b384ba 0xf2637d8544876b 0xaac207c62706a9 0x159436384d68bbf)) (q (w 0x1bee155829c8c4f 0x1c062d3825d0541 0x1afc1fdc3fb08a5 0xeac1b9470384ba) (w 0x9742ff847b05da 0x34004844c8757 0x2428347058b42 0x1052383c55b001a))) (q (q (w 0x3c383441581be 0x34007850a8e0f 0x40a2b4c5690012 0xf4a384c09901ba) (w 0x38428544998932 0x9742b2470b81ba 0x47c2e5470d8ad6 0x1c4623d83748e1f)) (q (w 0x145a2e9c5d307cd 0x1c4e2ab80e101ba 0x1ba238ac1210201 0x37437447178196) (w 0x1c66058861c8dd3 0x2c402e805f0c39 0x1c7601181028e37 0x1c7238fc1bf0435)))))))) (q (q (q (q (q (q (q (w 0x18e438f471d815e 0x3fc01f821c8e3f 0x1b8c10d472181c2 0x8e2371c72101fe) (w 0xadc12b47238dda 0x3641a04725856a 0x5401640d9850a 0x93415e401584d6)) (q (w 0xaac1a9426b8576 0xaf61be839c8577 0x181c14d4727833e 0x8bc35d460785da) (w 0x8f432f839e8d77 0x11d4237843b039a 0x8ac1f4472986aa 0x7441f543e9878e))) (q (q (w 0xf7e1ef83c70e57 0x133a396c5f90329 0x1252397c54f0616 0x1362398c4cb0616) (w 0x165a399c3050616 0x1cce39984e3060e 0x16342c0831509ad 0x9cc13147358e66)) (q (w 0x1fc046427385ea 0x187239bc1e703c6 0xaac2a5473981ba 0x1cf615583548e77) (w 0x1cfe04c809d0c09 0x1bd20b7c36d02dd 0x59c00a46f58162 0x59e04f873e802b)))) (q (q (q (w 0x1c3a1d8c00f0761 0x179c37b470f813a 0x95612a82cc8def 0x1c1a166c1150bed) (w 0x7c36145f78ab6 0x1c1e12e83768d87 0x236046800702c5 0x13b239fc0cb0ca1)) (q (w 0x11fc32847418212 0xae41ab447f814e 0x3f2129c24f04a6 0x7541ee4743813e) (w 0x1d1615784bc83ab 0x24006800f0271 0x6bc1d8436b86d6 0x1d1e15784c2835f))) (q (q (w 0xf42397c72f0a85 0xb44013474986fa 0x5840d781e48e97 0x7c0f34025804a) (w 0x9dc1f041af8042 0xdf41ba427784f2 0x1d3e05981e68e9b 0x176a0afc25d02bd)) (q (w 0x176e0f8830b0126 0x4d23a8c22b0435 0x6523a9c00f0012 0xf041ee45bb8b76) (w 0x10a60ac842887bb 0xa72382c00f0e09 0xcfa3aac1930bf2 0xe941ba475785a2))))) (q (q (q (q (w 0xef428743a587a2 0x11f41e885e906ea 0xed2287c5c9084e 0x7c07e448b8916) (w 0x1d6e0cf823c8eb3 0x16523aec1ab03bd 0x108c249475f87c6 0xdc41b683da8847)) (q (w 0x19942d9856c86db 0xe4410c817c86e3 0x866173833882fb 0x1b2a249c1490ce5) (w 0x1b8c07e467383f6 0x1aa23b0c0cf0dc7 0x34c2f943118622 0xe56147839481a7))) (q (q (w 0x19fa354c3e30b15 0x1a841ac4763819a 0x6941da4127824e 0x73432e839e8ecb) (w 0xf041f5465d886e 0xf44326839c8ecf 0xa5c35043d186fa 0x1da63548554852f)) (q (w 0xd641ad832b0e49 0x55c0a9863a8ed7 0x16220a9c17702f2 0x17340c88157833e) (w 0x8e20bbc1590862 0x84c2f4417982ae 0x5e42188177083a 0x5642b2858d0c12)))) (q (q (q (w 0x7ac1ee41778a86 0x10c41ba817906f6 0x64420d85cd08fa 0x150c0ac821302ae) (w 0xf8c2c581c906ba 0x1554297856502ee 0xcb41cb86b482f3 0x7ac0f6861709ae)) (q (w 0x162c0bc81570e46 0x16140ac817707c6 0x159429785430aaa 0x19e42f441778b0e) (w 0x16242c381590e4e 0x163410783ed0726 0x5dc111852f0a86 0x162a0bcc5650aaa))) (q (q (w 0x83e1f183eb0782 0x15540bb822302f2 0xd6414b868882ef 0x804308417986b6) (w 0x74c395429783fa 0x26e04d85f286eb 0x1ad22f4c3990d69 0xf741bd839d0726)) (q (w 0x10dc1f181cd0b16 0xf42f9439d847a 0x1cfc2f881010e1e 0x1bca304c09f03ae) (w 0x13c41f68611870e 0x10ec11e8223044a 0x16341be83a10922 0xaac297819f0b0e)))))) (q (q (q (q (q (w 0x1ad42c5463b8b12 0xe7414b83e30732 0x83a1cec1770aaa 0x67c31d839d0446) (w 0x16042aa852f0b12 0x182425d420f8aca 0x45408b84f109ae 0x16041078105021e)) (q (w 0xae2107c56502ee 0xd6c3438127072e 0x13c426b812507da 0x8fc111822503f6) (w 0x4960ab8585047a 0xe5c14b86710c2d 0xad43388358824f 0x4a426b429786b6))) (q (q (w 0x12ec15181fb06b6 0x7341da83a107a2 0x10d421b837d0b92 0x14bc2c681250b0e) (w 0x159410785550b12 0x4a6094876a824b 0x159409281570a5d 0xf141c38442824b)) (q (w 0x1ad42e9812682af 0x16141f1858b0782 0x83c09281770aaa 0x12ec08884d6824b) (w 0xd642c282970666 0x3442784127820a 0x4a42f884bb0216 0x49408281d70b0a)))) (q (q (q (w 0xa5e0bb8565041e 0x1cfc37a85cb0be5 0xba425d84f10076 0x135c19c8111020e) (w 0x1a1c1ac8127052e 0x1594082820f02ee 0x15c0c94125824a 0x9141794127833a)) (q (w 0x974323420f8482 0xc0c154869e852f 0xc141a8425b84b6 0xab415584c0856b) (w 0x7b404986548573 0x190434d84ce85d3 0x190433384d285e7 0xe7600687528673))) (q (q (w 0x1aba1e8c71108d5 0x67c11e8437039a 0x162e2d087048887 0x17c60cf82ab0e51) (w 0xfb4163838b0685 0x8bc06d83eb0436 0xaac32e85e0858f 0x67c3574343833e)) (q (w 0x18ee09981e28c13 0xaea320c057096d 0x1112238c60908e2 0x8ea32ac349068e) (w 0x16ec1bb4227844e 0x56439683b286ef 0x5440f581e68b77 0x34a32ec195047e))))) (q (q (q (q (w 0x14407b40d381ae 0x11341f1850680a3 0x146119805081af 0x22e045823101e9) (w 0x12b207ac1370c75 0x57a07bc10f022e 0x1c1a31dc4a90bfe 0x8c42fb466782b2)) (q (w 0x33407c42318466 0x24007846881f3 0xb0421f400d801a 0x8ce1f18550801f) (w 0xb0626f81150ad9 0x169a006c59d0019 0xaac2e2443f84ba 0x16761a6835106a6))) (q (q (w 0xcda1d8c3b10c3d 0xf7430b86c50702 0xbec014866a866f 0x1a642af45c583ce) (w 0xd541d5846a8c3f 0x6841d046798556 0x1cda34dc37d0566 0x14d2046c6b1011a)) (q (w 0x38c07f45358342 0x2b42e546b180ba 0x1c6c05881008e0b 0x1c4607187568e0f) (w 0x1312391c0df0ca1 0x15c261472780ae 0x8c611782308e53 0x171a395c11b0ec5)))) (q (q (q (w 0xb8c12945c780fe 0xe561b3839484a7 0x5f2097c12f02a5 0x1041a04153872e) (w 0x2b4053813482fb 0x130c1f184b48e5b 0x13841f184d08e6f 0x1d8e39585168ea7)) (q (w 0x15ca3b5c2af0765 0x1c9c3b5420f841e 0x6d409b476b898a 0x155418285568edb) (w 0x1adc2ea82628aab 0xf8c2c5426385a2 0xf8c2ae45f78bee 0x155a3b8c5a90edf))) (q (q (w 0xf8c2af475f8ebe 0x164a3bac5ad0ee7 0x1dde2d78589060a 0x16c43bcc3e30ac1) (w 0xc1435485548ef7 0x186a2aac75f0ef6 0x7ec272461b8156 0x142c23484cb0d53)) (q (w 0x44c25b477d888e 0x154408a84d08227 0x6dc30186828eff 0x1e0e08d86508f03) (w 0x1e160da80ab0cf9 0x11a23c3c11f0c29 0x180c29347898e56 0x29c36a850a8a4f))))))) (q (q (q (q (q (q (w 0x1b5c28546038e16 0x1e1433c85648f17 0x180c3c0856f0f16 0x134c18a856b06fa) (w 0x1c2c11786e28c07 0x180c082810909da 0x12c42b2460389a6 0x121c17e83050952)) (q (w 0x12dc159869b0a6a 0x1c2c04f8743023e 0x14d6048856b06fa 0x14d438581050e85) (w 0xe4c1f745358c06 0x40c04086568c07 0x5d4111863f00aa 0x1df40da82210436))) (q (q (w 0x24429a819f0dae 0x3a4073877c8cf3 0x1cd233cc0910cf2 0x4aa34dc34d0162) (w 0x3f402e803f0d9a 0x1a6c074834d0206 0xc5439a87850996 0x1d8201fc34d0cf2)) (q (w 0x43c08a84c7045e 0xfe29a803f020a 0x86c33cc1750ddd 0x11c1a0469b8442) (w 0x86c0da8134808f 0x17d439e46cd843a 0x88c11e86e38872 0x14d40cf86d70d9a)))) (q (q (q (w 0x26a377c0e50122 0x173437e409b814a 0x8f40ff843103c2 0x88c1168175073a) (w 0x1b3411087510b0a 0x26c30e81b50f0a 0x24429a819f0daa 0x2963778305007e)) (q (w 0x294074809b0e71 0x29601f86ef060a 0x2940828743007d 0x374067848c807f) (w 0x43c01f80e101bb 0xcfa01fc535014a 0x106411e40a58946 0x1b5c052846883c3))) (q (q (w 0x39c23440a5807e 0xfc05280e981d2 0x29629083a0807f 0x134a0ffc3e30add) (w 0x14642b741138226 0x134c2e781eb07c6 0x40c030811f0556 0x142c2a88651014e)) (q (w 0x29c0828650814f 0x1b5401f856b0a16 0x67c15580a4814f 0x128e048841986fa) (w 0x4fc0a087570bed 0xc14092861b027a 0xcfa251c4a305fa 0xf8c2d4851985aa))))) (q (q (q (q (w 0xfc251855d088e 0x132a251c0a70daa 0x41408a86510e86 0x29e36a80a70946) (w 0xbf418282f70249 0xef415583ce8947 0x128c1f1856f076e 0x142c041807d010a)) (q (w 0x15ac1be855101c6 0x27c08484d28a43 0x414066810109da 0x42631e8521007a) (w 0x29a290c2bf0679 0x37c223453581c6 0x187220cc0910832 0x132a2c2c0df0dea))) (q (q (w 0x35a04dc07d0136 0x26c251808505a2 0x10641828315024a 0xfc05381090a6a) (w 0x33404f84c68137 0x123206bc03d0202 0x45406b80d101be 0x42404d8105021e)) (q (w 0xd1204dc03f014e 0x6e416a83bb071a 0x11a42af83e30b5a 0x10940f581e4814f) (w 0xedc27b83bd044a 0x128c1f185ad01aa 0x29c041807d010a 0x157c2b686db08d2)))) (q (q (q (w 0x1e2201fc09b007e 0x45c27b84c10e7e 0x15b401f8105021e 0xb2c1db403f8136) (w 0xfdc14583348137 0x16412e82bb0d7e 0x10c421c84a90bea 0x1a6c0f0823d02b6)) (q (w 0x15fc291853b033e 0x1254038858d0b56 0x6d4111822102ea 0x15c436a84950d9a) (w 0x1dea038c03f0b5e 0x1b5424a80710a32 0xd8c3bd4071807e 0x1d5c3bd40a78dae))) (q (q (w 0x1c405384950f0a 0x38c1af4071807e 0x1252038c03f00e2 0x13ec262873f0e56) (w 0x1c4082810f022e 0x1d0a01fc03f0ae2 0x6d429340718232 0xefc02386cc814f)) (q (w 0x35e0758234808f 0x1612084c1cf0dbd 0xeea08cc2eb01c6 0x12aa042c083010a) (w 0x3720adc117022a 0x37638580e1021e 0x15420dcc10f0919 0x43425b41cf83fe)))))) (q (q (q (q (q (w 0x3a07bc0f709da 0x8d41f5400f858a 0x124c11a41ff8ba6 0xf0c04d42c58df2) (w 0x7a404f820a8137 0x4f4099813701ea 0x2ac37341378282 0x17840cf83248157)) (q (w 0x5061698656827b 0x1ada105c0af0b95 0x10ac27e85d505a2 0x44426f42cb862e) (w 0x10ec25043178982 0x1bc0c58052864b 0x384345405380d6 0x54c0c386748317))) (q (q (w 0xd7e0c38390866b 0xd8e268810709d5 0xbe219cc3390a7d 0x12f21c6c023003e) (w 0x56e0ad84d90222 0x421c8c1150a2d 0xdf43b2401180ae 0x106613085e48787)) (q (w 0x8e2236c0b308d9 0x44c2b3448d833e 0x178c2b6411382b6 0x13b6179823e8947) (w 0x149e25f81590965 0x132a29ac0cf0c69 0x7bc287453b8e56 0x169c0ac854a8a1f)))) (q (q (q (w 0x122e0d2848a8b0b 0xdc415780570841 0x164a2d4c56d096e 0xf422e5c4f7021e) (w 0xdac1d843d186ba 0x8c00d827c8763 0x9f622a829c8047 0xe7a103c1d3040d)) (q (w 0x11ac2438353051e 0xacc03245cf8562 0x179637583828bc7 0x18d6067811b01f9) (w 0x195e21d84010cb9 0x1c3c07e80cb0899 0x13e408b84c301f2 0x41408a84e1021e))) (q (q (w 0x17c02e844c81f3 0x274395844c8cbb 0x13e426180f90132 0x454087811709c2) (w 0x38435c40f98ade 0x16542d0812881c3 0xa64356469b81f2 0x1a6c261810b09f2)) (q (w 0x4141ac85a10d42 0xd6c2b780f90b2a 0x34407c8595020a 0x1a6c261810b09f2) (w 0xb8c22d42998ade 0xd641ad872508b7 0x44408384c309f2 0x16542b7829909c2))))) (q (q (q (q (w 0xa662d0810501f2 0x19ca27cc38707d9 0x13842ca85b10dc6 0x168418d85d50632) (w 0x1bfc2ef469b85fa 0xb5c040866f0b2a 0x13e4111856f0d36 0xa0c149833f0b5a)) (q (w 0x168437980d104fe 0x116e22d82fd0532 0xfb227cc6e30bc1 0xb2412b8397066a) (w 0xcd62d0833d0682 0x8f430482230c05 0x11d4237843b039a 0x3e4155819f06aa))) (q (q (w 0xda421181ac81f3 0xbf417380f8835b 0xda6091835a81f3 0x7341cf82a30e8e) (w 0x88c0fd8239086e 0xfac2d884e10726 0x1654194832b0d12 0x16b4173819f01f2)) (q (w 0x8e61f2861281f3 0x7921f2c45d0d95 0x1bc416b44238402 0x65e2fc819688bb) (w 0x177e26980930a7d 0xd6a179c2f30671 0xd6219cc1230e4a 0x4741ac45f98246)))) (q (q (q (w 0x59402684108c07 0x18c1cf81c70452 0x121c2f0823d032a 0x12a421d84010812) (w 0x17ca026c10b08b2 0x596387872b0f0e 0x1a4c387818b0be5 0x1594092810f0b02)) (q (w 0x62e2b2810709ae 0x17c2f9822f0b8d 0x494370868b0c6a 0x49406d818b09e2) (w 0x135a06dc18b09e2 0x36c2c0811502ca 0x4942b2818b09e2 0x160408b856481b7))) (q (q (w 0x4920b2c0db0976 0x41404e80fd019e 0x13c408585648317 0x62e06d84bb0316) (w 0x62c26b81110ac9 0xea0c5c0db0976 0x3f42f98359017e 0x135c27880d30c2a)) (q (w 0x4942b281110216 0x36c25d81650316 0x1042f5403b820a 0xf640e98208817f) (w 0x22604480f281a7 0xf8206dc1d103a9 0x1862079c3db040e 0xec26b85fd011e))))))))) (q (q (q (q (q (q (q (q (w 0x3fa0b2c19f00aa 0x1c2408f870f0a26 0x62c02b84ba8317 0x14bc2a1815902ca) (w 0x5962b2817700aa 0x185438787210be5 0x7b411184d7023e 0x15940cf813d0c42)) (q (w 0x150c0ac803b02ee 0xb209ec1650a5e 0x178c210816b04da 0x65420f84070566) (w 0x16e42c6402d8342 0x6c0648333055e 0x1c5407e803d0be6 0x189c25d81210d26))) (q (q (w 0x326047852f0076 0xb7c01684030889 0xd4c009826d0172 0x173c2f1868d0842) (w 0x160c06485810566 0x17d4203803b0ae6 0x17342438431083e 0x56425d81a1032a)) (q (w 0x61420840138a5e 0x14442c1839f0522 0x5640ca85cd090e 0x101c032806302d2) (w 0x5640d08195083e 0x77c0e182af0076 0x106c213801303ba 0x4f425d81a1032a)))) (q (q (q (w 0x150c0bb815902ca 0x3942f640138a5e 0x4e0098586805b 0xd4a031c087037d) (w 0x69c33040b98566 0x5640c881d902ea 0x17340cf85430b0e 0x7ac2f08431083a)) (q (w 0x5dc01d852f0026 0x100c32a40138aca 0x4e00985888193 0x14f209ec3e30a99) (w 0xb0c367416587c6 0x17fc31d82ed0492 0x9741aa846b0952 0x5ae18e82ca82d3))) (q (q (w 0x5de2b081ef0aa1 0x15bc2d881ef0bc1 0x5ec22841858a9a 0x844242417b81c2) (w 0x62e21d8401047a 0x6462d0869104ad 0x1bcc0dfc38707cd 0x64619f819105ca)) (q (w 0x70e22d833b004d 0x70c19f812d0c6d 0x1bcc141845b0b42 0x70e169833e825b) (w 0x356096844d01aa 0x117407e811b00c1 0x93c16b8081000e 0x34419f80d50322))))) (q (q (q (q (w 0xcfc17283e681ab 0x1a42096c61101a2 0x156c096825701a2 0x31a096c0d507c6) (w 0xc9c16b808100f6 0x93401a832d040a 0x156c3538381049e 0x2bc0154035849e)) (q (w 0x98418c867b071a 0x156c28382d70062 0x113a015c24f049a 0x1d7c29e81eb07ca) (w 0xc6301853707c2 0x1d7c2af877f0be1 0x24401882fd065e 0xb4c3b483810ea6))) (q (q (w 0x88c12786a70056 0xcfc01a82bf0bde 0xf8c096823101a2 0x1062015c3ed01aa) (w 0x18440154031849a 0xd60f786488057 0xd5413380c90029 0x65414f806506a6)) (q (w 0x173425484050bea 0xab421884370872 0xcac19884fc802b 0x1ee11784a680cb) (w 0x326241849f0749 0xcfc1a0865b037d 0xfb40ab83ea81ab 0x6d40db80d5042e)))) (q (q (q (w 0x2ce36b876d0166 0x35615c87450b25 0xe72096c2af053d 0xf820abc16d0c72) (w 0xbc20c8c2030666 0x2cc0f341bf8126 0x55c1b5860e8167 0x5b40db8685030e)) (q (w 0x7940f4860103a2 0x1bb42f04157836e 0x74e1e283ea838f 0x1b62059c0b303c5) (w 0xb2419f41d58bfe 0x58410080b283bf 0x86c031833e82c3 0x81e090835883c7))) (q (q (w 0x2aa065c0cb0f05 0x1c05340ab800e 0x54e1418152814f 0x192023c0e5008d) (w 0x91400740658666 0x5ee005817a801f 0xfa00ac0570029 0x94401842098796)) (q (w 0x5ae18f816a8063 0x6b200ac10d0029 0x76c0e282e100e6 0x24c0f88645017a) (w 0x1194216840b0616 0x18ca039c5ff092e 0x4841ad40bd81a2 0x6b61828498821b)))))) (q (q (q (q (q (w 0xeca0e2c0570981 0x155a10bc25d07f6 0x7ec2b042298efe 0x5dc29e423189a2) (w 0x15b40f785ae82ef 0x1bec3a242498a96 0x46c382424d853a 0x99e071863c84a3)) (q (w 0x17da09ec13d0a79 0x51e0a681470296 0xc8c1b082830669 0x5a434f414b8632) (w 0xaac08a877104ba 0x19c4196875f0ea6 0x1da42d6856f08ee 0x51c2be851f0296))) (q (q (w 0xdfc007414b85fa 0x182402d80590512 0xecc35f84890756 0x141417e87710122) (w 0xaac0a583e30ab2 0x73423585ff0952 0x52c1f1855108de 0x61c0158234801f)) (q (w 0x19d41f686590086 0x10e14183970d22 0xd3400782290e79 0xcb418c876905fa) (w 0x51c0a583e30086 0x10c338875f0abe 0x3e0a583e3028e 0xf7a015c0d90055)))) (q (q (q (w 0x74a06cc3c7001e 0x52e12b848f031e 0x3c0a3835704f2 0x53606c802b0086) (w 0xac02181470295 0x2bc09f414b81b2 0x4c13985e505a6 0x23409e81590e06)) (q (w 0x1dd433a827f050a 0xe643b8875f06f6 0x1cda046c5f70122 0x1b602a805700da) (w 0x174c1eb86c90119 0x52c1c085f70732 0x23606c800f029a 0x17dc0a5c3990d91))) (q (q (w 0x1b42dd414d81b2 0x6240c680d50b66 0x3cc1ab83ed0e1e 0x4f40468775001e) (w 0x9d413780910ee2 0xe6424782650ed2 0x51c02180d90bee 0xb4c05482f680db)) (q (w 0x1b4130813f0153 0x51c021848f001e 0xe640a68675050a 0x3ca036c0d90bee) (w 0xbd4169813f0146 0xa8c1ab40a385f2 0x9fc35f829b0ebe 0x17842b740f384ba))))) (q (q (q (q (w 0x76414b83ad0532 0x114c21d842d08fa 0x28c3b480f308b2 0x1dc4048815900da) (w 0x2343ba800f027a 0xe640a68675050a 0x1b60f580d90bee 0x73c1f682230919)) (q (w 0x186c236813e8147 0x12a43b880f30ed2 0x1b404880a30862 0x10c2478775001e) (w 0x53433a8285028e 0x7ac06c85f70732 0x1b6046800f07c2 0x193a051c3430121))) (q (q (w 0xadc1518737034a 0x28e051875f06ae 0xac14c83e306c5 0xfb41c980a281b3) (w 0x95c0f5800f0eea 0xac0a182dd03a6 0x73c06c81470086 0x2341f0806d040a)) (q (w 0xe0c06d400f801e 0x42c25e406d828a 0x23607b84f30ace 0x15b2051c27b0c2d) (w 0x19c41f040d98556 0x3de155855e81e7 0x1b9403e81390775 0x9c14282f7067e)))) (q (q (q (w 0x312013c5dd05a2 0x68a062c02f023e 0x4f614d82870486 0x8d40e483890de5) (w 0x5143b385e90402 0xcf209fc00f0d6a 0x9ec1c4825705c6 0x19c409f83dd066e)) (q (w 0x10ac0b9832d0632 0x3c35a83970782 0x36c051806c827f 0x10ac09f83b103a2) (w 0x3e00785e90ece 0x1222036c5bb0b4d 0x492051c73d0c1a 0x36e17e83050e96))) (q (q (w 0x4fe1be864b0765 0x50e02b81a10b75 0x15b42b5862f0ae1 0x51e1e08172828b) (w 0x165a0a6c19f073d 0x43c27184c50252 0x5ce2d281070216 0x61e2cb81170989)) (q (w 0xbba0c4c0950eb9 0x6362ff841d0752 0xe520c7c6a1040d 0x7441d841a184d2) (w 0x1d9c30b814706da 0x136408784d2828f 0x41c27941cf898e 0x15c40ab800e83a3))))))) (q (q (q (q (q (q (w 0xabc0a1813f0a7e 0x15ac25b856d06e2 0x142c048801f00be 0x159402a833f05aa) (w 0x99c3ab41d3800a 0x142a0ecc2d10d86 0x7640e9817d0a32 0xabc09f856a82fb)) (q (w 0x12dc2b8856d06e2 0x39402f800f0122 0x7642b2817d04ce 0x17a40a3417d80aa) (w 0x17c04e80fa828f 0x3443ac847283a7 0x16ac298859083b3 0x1aa426c42058b0e))) (q (q (w 0x2960cf80a48453 0x7ec18584af0bc1 0x33402e80fa846b 0x16dc1da42658236) (w 0x13642ed859684db 0x1054226426f8a8a 0x45427c853884e7 0x16b418a856f03f6)) (q (w 0xfe41fa427589c2 0x7cc238818304f3 0x9ee2f0875b03ee 0xd4423a843b0b5a) (w 0x45429c859f0a3e 0xa16007820d0ade 0x14e42cf851f04f5 0x10ec2d6856f022a)))) (q (q (q (w 0x8e213dc00f041a 0x11d41a985ad0562 0xa14187831304f6 0x167c2be800f041a) (w 0x16c42b784e1022a 0x94023427b84ea 0x2cc2d082230a52 0x5fc13c4047801e)) (q (w 0x54402381e10886 0x7ac0fb81f30166 0x83408a859f0a3e 0x14e42b7819f001e) (w 0x162c17e853683c3 0x17d429985290e7a 0x17841fe843906f6 0xaac29c856f033e))) (q (q (w 0x3c2b7811503c2 0xc4c11c41e18b5a 0x182439e828f061e 0x15bc08a859f0afa) (w 0x10e40e685f50a72 0x15342d686c7086e 0x9ec007820d03c2 0x45429c82750b62)) (q (w 0x16b20f0c56f09c2 0x9fc33a8393029a 0x7340c9829d02ea 0x10c421b85cd0952) (w 0x14e42b7819d0c62 0xf8427f80f283e7 0x16b40a8842106f6 0x14e42d0800f0166))))) (q (q (q (q (w 0x7b40fd854d0b62 0x165439481f303d6 0x44429c819d03c2 0x3ce2b784e10986) (w 0x3ce07987470b59 0x1ac4311820b0899 0x7ce040833e83db 0x17e20fbc0df01fa)) (q (w 0x74029872501f2 0x197422684730202 0x1ac40f6847703ee 0x14e407985a10246) (w 0x760f085950ade 0x168400e8065040d 0x97418282f080a7 0x1c3c358827280cb))) (q (q (w 0x1b42079c01d023e 0xa3c16f8269002a 0x129405c83a10d1a 0x7342fa85ad0566) (w 0x67411e84370872 0x167c2be80f30986 0x165400e80b70a72 0x562b780530532)) (q (w 0xe8416f81830341 0x124405c868d029a 0x2de159819d08ea 0x61404f87290cad) (w 0x130c0ce8299003a 0x7621d85390ade 0x3c1e380e503c5 0x7ac00e83eb008e)))) (q (q (q (w 0x16b405b843b0c62 0x14c14c85950afa 0x3cc26180150446 0x104200ac5390ade) (w 0xe2c1f6401d851a 0x14e0f881dc808f 0x79205bc30b037d 0x414040b98406)) (q (w 0x104c224825f0032 0xd240c086130346 0xd541a98311061a 0x10e425481cd0bea) (w 0x61558431086e 0x18200cc26d0259 0x195c22c40f3871a 0x2c407e84b1020a))) (q (q (w 0x82c38b84ca81f3 0x2d4132412d8e56 0x1c1439f853a8303 0x6860e48014830b) (w 0x6040ec81f30995 0x41407e815b030a 0x73c09681cf01a2 0x134c096c10502b6)) (q (w 0x60622c829e82b7 0x16442c9837d04dd 0x152a0c2c5970792 0x1b20d1c4df0126) (w 0x1b62a584c100ae 0x520a1c2af0285 0x6c400a41bf85a2 0x7261db80148363)))))) (q (q (q (q (q (w 0x7020e7c3b90029 0x6ec00a41c18746 0x7861d780148377 0x520f1c3a305ad) (w 0x6dc00a41ed85aa 0x7c635a8014836f 0x520f9c6830029 0xa5400a41f78d7a)) (q (w 0x8e61d184cc840f 0x5212fc3a308ed 0x139c00a42658d8a 0x6f60de801484db) (w 0x52137c3a30e3d 0x176400a42738e96 0x9e63ab801484eb 0x520bcc3a302f1))) (q (q (w 0x98c00a427b8ece 0xa06388801484c7 0x52142c3a30ebd 0xe8c2aa409b8136) (w 0x2160428014850f 0x1102144c5dd0029 0x143c00a428d8746 0x5ee1d1817a851f)) (q (w 0x118a0abc1570029 0xe8c02142918746 0x9e01380148087 0x52015c3a30055) (w 0x5f400a40db81b6 0x51e0a3801482fb 0x18a00ac68f0029 0x5fc24240638746)))) (q (q (q (w 0xa56251855e82ff 0x70a14bc1350521 0x82c3b141c381be 0xa7e15586a28533) (w 0x12ca158c1070a7d 0x48417942b38252 0x47406885ec856f 0xac615884e88587)) (q (w 0x43c08582b30a89 0x59a159c53f0a8e 0x3ee07d806b009e 0x17c34080890c09) (w 0x1a607f806900ba 0x1a6034870f0d01 0x30c1f5817101a5 0x3bc0788167018a))) (q (q (w 0x1ac07d804f0d02 0x3f2027c06900de 0x17402f81670d02 0x22c0cd404f809e) (w 0xbc019868100a2 0x13a2017c105009e 0x133a017c02f0566 0x1512019c02f0562)) (q (w 0x151c29f81150586 0xbe019802f099e 0x180c19582930de5 0x4442a284cf06b6) (w 0x4142a3853f022e 0x12cc355802f0966 0x5ac013402f805e 0x13e2a382c28067))))) (q (q (q (q (w 0x13ea028c32106b1 0x15c2034c57102e6 0x43c2ab406b830e 0x142a037c55109d6) (w 0x22638b872b0416 0x159a045c11503a1 0x22e0ad808b0e82 0x16442b5810f09e9)) (q (w 0x16cc387850a8187 0x5840a240c5833e 0xefc243822d0ad2 0x1d5414e81750952) (w 0x39431c834104fe 0xabc295837100aa 0xd02069c05f096e 0xa440ba875504fe))) (q (q (w 0xdc402a817d01ca 0x17c25b82af0a56 0x3bc06981e681df 0x142a069c01f0042) (w 0x9e2069c0d3017e 0x1a8a042c1bd010a 0x98413185450e76 0x151c01782fb04b2)) (q (w 0xbf4144827f037e 0x1b02077c0af04e6 0x540e4827105ce 0x181403e808305f6) (w 0xa2419f804501de 0x1222022c1bf0a8e 0x6e4285408385b6 0x3c60f5823e81df)))) (q (q (q (w 0x3ee06f80e30a0d 0x4a2088c2a30735 0x198c11e41298856 0x59e2158256828b) (w 0x17b20b8c42b0635 0x10ac2ea41738856 0x66e2158670830f 0x123a004c42b0011)) (q (w 0x10ac18c41b98856 0x7262158206837b 0x18920e8c42b0659 0x10ac01242078856) (w 0x5e62158178804b 0x98a11ec42b0739 0x10ac19c42578856 0xb6215802c84c3))) (q (q (w 0x63a131c42b082d 0x10ac161418f8856 0x14e049805284e3 0x5240fe80250165) (w 0x526007857e804b 0x7f612382410c8d 0xa8c25c83690ae9 0xa842da829b00ae)) (q (w 0xa26121824104e7 0x7f4240845704e5 0x14b412182410af2 0x1c8c21741fd8af6) (w 0x12e409187050d62 0x11ec24383a1055e 0x91c12086b306fa 0x15042b1819f0af2)))))))) (q (q (q (q (q (q (q (w 0xa22139c52d03fa 0xa4e296848108ae 0x178400781eb04e9 0x7f42a08563086e) (w 0x9d422a828884eb 0x158c13884ef020e 0x544139857f0a5a 0xdec0c884d506f2)) (q (w 0x15e4120829306e6 0x1504139857f048e 0x2e2083c57b03fa 0x83c26a857f011e) (w 0x181c22f8307060a 0x9042da82ab08a6 0x7f42a082450486 0x7f42a081b70ae6))) (q (q (w 0x52205cc1070aea 0x9041558607060a 0x15d405c82450486 0x2e62bd8573020e) (w 0x2e605c81c9028d 0x2e42bf86b30af1 0x9042da845308fa 0x41c2ba82470486)) (q (w 0x27c05e40b98af6 0x67407c410789aa 0xab435182fd0a5a 0x154082811b0972) (w 0x90c12085e701fa 0x7f42a080b10ac6 0x15423940f981a2 0x115408d82a1028f)))) (q (q (q (w 0xbb415684610972 0x91412182410c0e 0x41a0a4c0f90ae6 0x7f42a08149060e) (w 0x3e62ba80f90ae6 0x90c120829f0af5 0x15e2083c563021e 0x16d4229847d06f2)) (q (w 0x91c12182410af6 0x27c10181e702a2 0xc14183857f09aa 0x41e0fe8541020e) (w 0x16d4155804d0971 0x15ec02a871b0cca 0x3940da85e70a5a 0x90c12083e30aa6))) (q (q (w 0x2e42b1850d0aee 0x41c2b981fd0a82 0x1362ba80f909de 0x19843a8822d0479) (w 0xf8c2a980e50d3a 0x7940f4816d0172 0x41c2b980b1009a 0x7f42a080f909de)) (q (w 0x98c217404d8aea 0x15fc36b816b04aa 0x13411c80ab04e6 0xf8c2a981fd0a82) (w 0x9da055c57b0172 0x11640b3843b01e2 0xd641448255020a 0x97c2bf819b06ae))))) (q (q (q (q (w 0x2ac02680b904e6 0x14b42b1857b033e 0x28c1d383ce809b 0x142a051c2ab06fa) (w 0x2ae06582510e56 0x40a004c1610011 0x3c605780b980be 0x42f040f981ca)) (q (w 0x3c3bc828500de 0x8cc1f184eb0ab2 0x1c3c0918231009a 0x1dcc02b8233096a) (w 0xac00782eb0122 0xf8c30c86ff01f6 0xa5a083c0550202 0x1f419f410f81ca))) (q (q (w 0x1f61f1850705a6 0x194c03f838f0441 0x1c64087407f81ce 0x2bc083807d00fe) (w 0xfc203ec6db020e 0x1fe026805b00b2 0x103a073c11b0c59 0x94004410784fe)) (q (w 0x96116821c8013 0x126a087c6d70ee5 0x6dc0f9867d037e 0x35c1a5411b8162) (w 0x79c16684670926 0xaa41528223087a 0xe240d886a307de 0xb9c04d84df0582)))) (q (q (q (w 0x59c0b882d904ca 0xa42c9827f0506 0xbf412b833d04b2 0x5434b82fb0cd6) (w 0x46c007861f0b5e 0x134058856d0b36 0x26e33486188053 0x45420780f90571)) (q (w 0xc7417e84df0b26 0xa0c0b3846d0062 0x1db403e856d04fe 0x17ac0148773021e) (w 0x2c43b9809b0592 0x8430c40318052 0xa43b9803103d2 0x504099409b8162))) (q (q (w 0x43c01881e90136 0xa605880290ee6 0x7b4018c0df067d 0x35e04380308137) (w 0x37c1a0838b07cd 0x43e06f80d70442 0x21c06f838f0689 0x37c10d80df043a)) (q (w 0x16140cb8700810f 0x108c02a817504fe 0x20437886610bd6 0x43c0e082d30b12) (w 0x340488031059e 0x21c04d822d0456 0x3604d877301ae 0xa018c15900a5)))))) (q (q (q (q (q (w 0x1341fb4003809a 0x26e026824a810f 0xfc206bc04d0c25 0x13402440df809a) (w 0x43e026815e8093 0x4ba08dc04d0729 0x1340b4412f809a 0x602680008267)) (q (w 0xf4a026c0df01ad 0x78a06fc1ef0752 0x1474177414184a6 0x39a0a4c4310bfe) (w 0x10fc05b40998132 0x1c5c14c40e789be 0x1c4c33f851682bf 0x586105820d0dd2))) (q (q (w 0x17c04680af0179 0x1642028c10500a2 0x5a62b584bf022e 0x41405780510201) (w 0x4140b5835880a3 0x14402f811302d7 0x14605781050202 0x3ec09c83e30109)) (q (w 0x14419f80e30232 0x3ea071c1050c46 0x38c0df805107c6 0xfca071c10502e6) (w 0x9e414080d101de 0x3be02881050c46 0x3bc01583e300dd 0x37407e40e381c6)))) (q (q (q (w 0x22c04680a102c2 0x5ac0718051020a 0x57c08a808880a3 0x14429a815b0226) (w 0x14608280e302d6 0x11aa044c18d08d5 0x37634a81ad03aa 0xbba071c1330d3d)) (q (w 0x1724213845f01be 0x53c043847881bf 0x42fa8530810f 0x16ba000c2ab0872) (w 0x1a92077c2b50576 0x7207dc36506ce 0x8dc15e83a10306 0x13741be81f503f2))) (q (q (w 0x7ec26f84db0992 0xd5c1c98110803b 0xf541de82fd07ce 0x10dc2e481cd0e92) (w 0x4061be823b086a 0x82406d85210911 0x1cf417e80268223 0x6fc34b8256804f)) (q (w 0x12c0f081528233 0x197c1b741338d6e 0x21a09cc19f0c7e 0x3ec09e40878262) (w 0xbfc15582bb04ba 0xf4404240fb8606 0x9740714131804e 0xc41be84de81c7))))) (q (q (q (q (w 0xee028803a8063 0xd3c01d8083021d 0x12a42ff85f50e7a 0xdf41ea8497093a) (w 0x42f080908107 0x157c01584eb00de 0x8cc0f785590aae 0x10d2037c77907c6)) (q (w 0x5dc2a885e1051e 0x5642b0837d03ae 0x9c07d8012821f 0x4f618280e281f7) (w 0xdf40ac81310aca 0x15ac2b3856d01b2 0x71a098c1d70a12 0x56408784850426))) (q (q (w 0x178421885cd033e 0xaac0138204821f 0x178421c85f5021e 0x120a013c09100de) (w 0x34432384f7064a 0xbec1ae833f04b2 0x75c34c8085015e 0x21600684690abe)) (q (w 0x169c01883ff01cd 0x38c2eb80d50e1e 0x36c042801304ba 0x3428d81ef08d2) (w 0x1b6c0eb85850b4e 0x1bc09881ef004e 0x43c2c940278122 0x4c40f780270b22)))) (q (q (q (w 0x112a013c09100de 0x115c36981890006 0x120c24082a7085a 0x85c315803900b6) (w 0x1c341be81590e06 0x15ac2b3856d01b2 0x175a001c5510a12 0x7bc1be815904ba)) (q (w 0x74c2234031860a 0x30c06886db04da 0x11a201cc10502d2 0x130406886db03a6) (w 0xe4018800d0b96 0x41408b8115025a 0x9c028803b0006 0x132018c06f0122))) (q (q (w 0x16415383010612 0x199c2eb8095012e 0x67c12e842906ee 0x16442c983c90b7a) (w 0x7bc01885150b1e 0x9c028803b0006 0x1cf2001c09103ae 0x116423a849101f6)) (q (w 0x16ac2b081d70316 0x9e2b885af033e 0x34436d81d30929 0x16ec09680550132) (w 0xec0358069022a 0xaac0cf8027020a 0x15c42cb85af0b56 0xe03780910006))))))) (q (q (q (q (q (q (w 0x122a013c1290b51 0x15742af84b506fa 0x176c01384d28063 0x5641be80330026) (w 0x75c2b5856d0466 0x157c043874c804f 0x84c00b803700ea 0x121401a819503ba)) (q (w 0x11ec20e85cd02b2 0x5e0f7823f0862 0xdf42f0843b0191 0x39c00940358ee6) (w 0x4a401982fd0a4a 0x5c0cf86650bf2 0x7bc0eb8159006a 0x19340a64017804e))) (q (q (w 0xd6c17e82a3084a 0x178421b81cd06b2 0xba40978126806b 0x48c26e84bf00a6) (w 0x173420e80350242 0x9c421880130c52 0x169c3b785e10066 0x7bc00b855d0b32)) (q (w 0xc0eb8091004e 0xac0c78362802f 0xd7a01ac04307c6 0xa0c09983ed03c2) (w 0xde02583970d6e 0xcf40e58389039d 0xb8c0fb83eb03fe 0xdc0c781670432)))) (q (q (q (w 0x9c40b983590d0e 0xe60288105006f 0x5c0488027006a 0x2ec03340178006) (w 0x3b412e82af05e2 0x10140ae81550092 0x8542fe85ff081a 0x10cc21b81ab0352)) (q (w 0x24c17481a50862 0x138c26282250942 0x48409182b709f6 0xdc1388013020a) (w 0x75c2d787790066 0x148c2b885610006 0x3c00b85ab0b46 0x5e04980de8007))) (q (q (w 0x12aa013c11f0169 0xe4c0f840438eca 0x88c13d40498886 0xc0b240498092) (w 0x136398877c8097 0x164c2c887350451 0x14e04f865680a3 0x44c28b872b09e5)) (q (w 0x16e336808a80b3 0x11d424883cd0bc1 0x3dc27586570002 0xf8c015807d0ab2) (w 0x244119819f0ef2 0x6007804b0162 0x1dba015c6570301 0x4943bc82870146))))) (q (q (q (q (w 0x18436e40018002 0x600780008097 0x1c3c251867309bd 0x1dca033c56d04a2) (w 0x15c01540018002 0x164c0cf80d5097a 0x6000828480d3 0x1712037c0030089)) (q (w 0x36c0df808303d6 0x3642b8856b0a12 0x13e203ac03f0162 0x542e282fd03d6) (w 0x1bc03a80b1037e 0x1be00780910002 0x152407180490c15 0xc29f85010e76))) (q (q (w 0x1bc09280910002 0x15ac09e85708093 0x1c9a03ac50901b2 0x20e18287350e1e) (w 0x38c052837d0a45 0x2b412e802b0106 0x72015c2ab033e 0x7343ad8629017a)) (q (w 0x11d423784f90876 0xac2d58205060a 0xfc05680750556 0x1bc09280910002) (w 0x195a00ec00f0092 0x10ec0338371038a 0x152c056855f0ada 0x1fc06b402b8006)))) (q (q (q (w 0xa2c03b82db0542 0x19407782ed04fe 0x4943bb843f0222 0x119423a83110052) (w 0x169c01f802b08b2 0xc2a5859b0a36 0x742d780910002 0x7ac272401d801e)) (q (w 0x6fc00a85c505fa 0x47c1f98742802b 0x14412e80690e1e 0x164c2b38015024a) (w 0x164400080030a8a 0x600e85970122 0x4058809f00a1 0x159c00185450b2e))) (q (q (w 0x60078091003a 0xc4118812102f1 0x561f180010ac2 0x15842ae83c30969) (w 0x153c15b8100803b 0xf8c022800f006e 0x13c27482250a92 0xc2a5853f0a7a)) (q (w 0x1c1428540298002 0xae09187230d62 0x641f180330e19 0xac1b884b70c82) (w 0x15b42b5857106fa 0x4a402640198aa2 0x1c1c3828495024a 0xa409187230d62)))))) (q (q (q (q (w 0x6400a80010122 0x5600080910052 0x1c8c3588705026d 0x15c029402b8246) (w 0xc425a84910462 0xa42af8561003a 0x46200ec09106e2 0x10403040318162)) (q (w 0x34423981d90682 0x8d40214033823a 0xa8c086404186fa 0x7343b585b90082) (w 0x10621884370952 0x12b41be80570271 0x1d6c108822509f6 0x10604880010082))) (q (q (w 0x48432c82c507d9 0x1b6c01b839302a2 0xabc02b84a50c42 0xdc40208629097e) (w 0xc40928019003a 0xa400a802b0066 0x19da00ec0010122 0xdd426f81ff077a)) (q (w 0x172437c812103d6 0x10d40a886db006e 0xa540e281450c42 0x494019801d0b5e) (w 0x5401583710062 0xa404880010032 0xca41304001801e 0x1cac02d40158bf2)))) (q (q (w 0x1c14391813700ba 0xc000802f020a 0x244062813e8033 0x1c433680cd00aa) (w 0x1ac0b480d50e7e 0xec082808d0226 0x640018001005e 0x6401a82328033)) (q (w 0xe4000401d8002 0x11a200cc019003a 0x3408287050d62 0x760018001005e) (w 0x27c08580bd09ed 0x15b400e83170982 0x640018001005e 0x1801e))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,186),(4,1121499123834781831),(6,1204336),(8,5387097863744825712655),(9,14362787926),(10,16711950481),(11,1042382087327481035551121268761),(17,8560262142083443318919),(18,102815948423322),(19,7896026207200690184331),(22,15101026464),(23,12214255649),(29,704545),(31,136351723864161),(35,13624639659),(37,689131566757134470),(44,67705454366216860805111836),(49,950359589014364275),(54,55011437959209848190402607),(57,849263441162063704976221536281),(60,116560246309013),(61,12550815901),(62,14429347855),(68,874021033058849703535061688342),(69,123155772538913),(70,123155772473377),(72,46),(77,1824012830304206920),(83,102816619348115),(84,14497276051),(85,100615851221056),(89,1121499123901980838),(91,12618117929805699014681),(92,84672462856327),(95,12550529163),(96,8265118727856649896080),(101,100615851237521),(105,842253404264603712),(106,15033565265),(108,6510223424),(110,20106906153539448682002546451022028822),(111,1042382087327481035551121268758),(112,12550815883),(116,102814740168816),(120,118207835938951),(121,972895726676861066),(122,828762946549137542),(124,118210050531463),(131,7489814991473813487630),(132,1482931),(137,123155504037921),(141,490943492311810092),(147,1360122824748253201),(154,94018043199622),(157,122105197422654854925770786),(160,8301998719497831317619),(161,4169428079252425007121),(163,10738704399),(164,1445740148687560726),(165,1417387),(171,842273745968218226),(173,123155503128600),(177,11275657350),(180,123154966822945),(183,15638003879),(184,119311441690777),(189,842273196212314227),(190,9597501504),(191,91277921235013572783104045),(194,74961665777190732219211823),(195,123709622509772),(198,1022573837773095336522956595222),(204,14094516411),(208,136904365752434),(209,819738702582046743),(215,101167351849095),(219,102816619585650),(220,136905037021384),(221,842271545871089778),(222,136903762043084),(225,1761427),(226,79172353777679),(230,3481969),(232,136903761952921),(239,14430150810),(241,963886882650996851),(248,16712040562),(259,118211191816345),(275,11806208971939774726173),(286,98967590625448),(292,136351656575033),(294,12323433926726932578318),(301,436896997509955606),(307,10402971712),(309,15034097808),(311,56826413437437135541125235),(316,14429667442),(318,233651590217742),(326,851280397144834163),(328,6899902032168378056819),(355,136351992602781),(377,136351656902713),(440,9664077871),(454,118761685377159),(456,67705232969259177191153689),(479,12617998506),(500,136905036882101),(510,34155991687204313848217632),(512,3547439),(541,3547457),(543,7516905543),(547,80273610948710),(564,80273610948720),(575,101167351988371),(626,299615645461891771489036132384),(630,96723215973969593341706272),(636,34155733468816078933450784),(641,55012028439695832788713526),(651,1008886590141939808),(659,819734300173066256),(664,12987052816778589241376),(667,1121523865061089449),(718,12987624804168506245152),(724,648575525241348134),(733,31133049948863736691679246),(735,1117015863091576921),(736,5608355196092069716057),(737,1117015865104793657),(742,3383599),(744,36574286124865180886564896),(751,819738700904136727),(752,11806425149669892284448),(757,1654971),(762,3514721),(765,2629943),(780,12550586510),(782,824241204979908742),(800,79169132552207),(801,1720507),(808,100616052621459),(812,1933493),(816,12550815914),(822,100616052613262),(828,57128054056024804384047118),(840,1679514),(847,29319698144468883111936022),(855,1657386792527863856),(861,12550750365),(877,139),(878,10268860558),(882,98416425255046),(888,14161174670),(889,1654941),(890,100615448510550),(891,824243403734728790),(898,100616052547719),(902,14361878592),(903,10268844167),(910,118210855911559),(917,10537279627),(918,100616790794378),(919,9150548930945954291766),(921,1117015863091470423),(922,1117015867252736089),(929,100616052621465),(935,968375087236694151),(938,2951812344557387202574),(941,11806425149670160719904),(950,842273747645841542),(955,1117015867252408409),(963,102814606057617)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x19b423f803d01e9 0x162001c2030e86 0x3ac06580ab022a 0x1c14001815b0116) (w 0x26c09d4003820a 0x1c143958390801f 0x66082811302b6 0x200ec20d0001)) (q (w 0x6cc0004029858e 0xc611580008057 0x2019c1bb0001 0x33c000403581ca) (w 0xe610f8000806f 0x201ec21b0001 0x8840004041845e 0x1160db80008087))) (q (q (w 0x2024c01d0a05 0x9bc000404d877e 0x1461f48000809f 0x2029c6bb0001) (w 0x29c0004059817e 0x1963c3800080b7 0x2033c0e90001 0x190c000406981c2)) (q (w 0x1be2f5800080d7 0x2016c02d0001 0x664000407182f6 0x1de059800080eb) (w 0x203fc1570001 0x1ec00040838522 0x7600e807280f7 0x2039c6610001)))) (q (q (q (w 0x1db4000408581a6 0x260048000810f 0x204ac0f90001 0x9400040978c32) (w 0x10402386f28003 0x7600e80b6804b 0x14a00cc0190115 0x1cb40814025804a)) (q (w 0x11e090802c8083 0x10a04cc38f0681 0x26604c833f00c6 0x42432c838b0071) (w 0xc604c83410062 0x2014c02900a5 0xe040b740018296 0xe6100853700ee))) (q (q (w 0x159a029c1f5044d 0x80c03b403f807e 0x26609a808280ef 0x4c04a81bd0152) (w 0x16c30e4095806a 0xd404a86f50172 0x3f400f806080b7 0x1c74030409581fe)) (q (w 0x26e05082070206 0x1bdc01c81af02c5 0x26c009820300ee 0x16c04a812b03a2) (w 0xd401286910db6 0x18437281028073 0x364183869e80b7 0x159c38684d30bbe))))) (q (q (q (q (w 0x204035407785d6 0x1cc33c803c8137 0xf4031806a807b 0x15401e802b033e) (w 0x1dc0cf809b0206 0x24404c800d00ca 0x1aa015c0710072 0xe2c0dc824f03c6)) (q (w 0xac00380830682 0xd401c82eb0d22 0x1ec36e812a8057 0x25402d80610132) (w 0x8c1c0823c8073 0x74402881b90206 0xd04095838b013a 0x20c0a580250d22))) (q (q (w 0x1c404a8039000e 0x8e01a802b04d6 0xd04043838f0085 0x400440258db6) (w 0x60118035004a 0x174081802701fd 0x8e042856c8013 0x204039838f00e9)) (q (w 0x7c02c80990dca 0x7e08280fd01fe 0xc08940258002 0xd407e8025013e) (w 0x262000c001020a 0x6342e8400380e2 0xe403285df05e6 0x15c4298830508d6)))) (q (q (q (w 0x42b3853f01b2 0xbcc27c40258016 0x19402540278e66 0x5c26c400b8016) (w 0x9c21a85970a8a 0x940cf873309da 0x244005800d0002 0x5c0e18012802f)) (q (w 0x2242e840178006 0x4c39a82f30a62 0x40c04780af013a 0x14fc06c8571010a) (w 0x96003856d0ace 0xa3403c804f018d 0xf400d812b02e2 0x3f4014869103be))) (q (q (w 0x2bc078807d0206 0x1d5200dc0070122 0x27406a810300aa 0x940cf80270e1e) (w 0x23c39980de804f 0x15425e81030e1e 0x10d42e68193024e 0x170c2a285e10862)) (q (w 0xd0413f80270b2e 0x2440cf801b0026 0x20c0ba8001004a 0x6a013c017000e) (w 0x9404880f106e2 0x3a00dc001002e 0xd241a384ed00a6 0x137c12d80dd0292)))))) (q (q (q (q (q (w 0x16bc28d859b0346 0x3540e28754801f 0x13dc007870f06e2 0xd043bb827f0052) (w 0x164c124801b0026 0x2440418175004e 0x400b8025000e 0x401f400f806a)) (q (w 0x1540204017801e 0x1b6c043803d00e6 0x1b6c234401b8122 0x24400d819f001a) (w 0x30200bc017001e 0x841c6874f0052 0x8622c829c8037 0x64c11181750099))) (q (q (w 0x9621d84010eb6 0x1541a0827f0042 0x3541b880ad0206 0x2b408180230172) (w 0x41c1a04021800e 0x35402a801b0eee 0x3f405c80210b26 0x24400b80ad0206)) (q (w 0x601a800f0002 0x3e0008035003d 0x19443a180190045 0xd4007810501fe) (w 0x17c07f40018002 0x18409180fc801f 0xcfc3788081002f 0xe36d80010006)))) (q (q (q (w 0x10c39680170205 0x436d8003010e 0x3e091800e8007 0x61a00bc141067d) (w 0x40c00080f30d22 0x3c0038005002e 0x40018031015a 0x12dc0a1856c8003)) (q (w 0x2001c53f0ad6 0xe140f84001806a 0x9e2002c0010342 0x3e0008007806a) (w 0x5e00780770025 0x22c01b817d01fd 0x5e0008017020a 0x3c00980150005))) (q (q (w 0x3fa001c0170122 0x118200ac02304ce 0x190417782af04fa 0x48c13f82bf096e) (w 0xd40168341067e 0x177c18580910ada 0x5c269800f0026 0x1fa001c0030ae2)) (q (w 0x1cb403f4017806a 0x4022803500e6 0xc00cc04500d2 0x4540ad40038002) (w 0x46c0bf854e8037 0x16fc16f82690b82 0xaac27c86af07fa 0x10c42e6819f0b3a))))) (q (q (q (q (w 0x10e42fa8437039a 0x742d7401f8bc2 0x7c2a584df087e 0x6c04881850002) (w 0xbcc0018091030a 0x6e0078013000a 0x69c29380570079 0xd404881db03ba)) (q (w 0x13740a184aa803b 0x7200fc1a30126 0xdc400f84ed0bf6 0x7604882f30006) (w 0x4c00e81230059 0x6c0028001000e 0x74082802c803b 0x13942a5401b8036))) (q (q (w 0xbc04880070e5e 0x6c00085490a9e 0x64001800505e6 0xdf42d440038002) (w 0x9fc03740078ada 0x67c0128459049a 0x19c00484688033 0x16ea006c00d0e1e)) (q (w 0x111c02480550556 0x47c048800901fe 0x4c00180650e1e 0x67c01a80090a2e) (w 0x194007800d002a 0xc048811f0e1e 0x15c40ac80068013 0xf2003c53f0ad6)))) (q (q (w 0xd400080110066 0x2e04880030016 0x27404b80550031 0xc04886db0016) (w 0x244002800706e2 0x3c009806d0012 0x244004837101aa 0x3540a385ba800b)) (q (w 0x240b48371011a 0x14082803b005e 0x1600180470122 0x4002809f002d) (w 0x6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h39 h59 h61 h79 h95 h96 h97 h109 h110 h117 h123 h126 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u111 := (R u127 (R u109 (R u79 Z2424 79) 109) 127)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u120 := (R u127 (R u119 (R u117 Z2834 117) 119) 127)
  have u115 := (R u127 (R u119 (R u117 Z2843 117) 119) 127)
  have u87 := (R u127 (R u119 (R u117 Z2847 117) 119) 127)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1429,Z3339,(R u1 Z8 1)⟩,⟨(R u65 Z447 65),(R (R Z1877 u45 45) u53 53),Z3791,(R u65 Z447 65)⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),Z2226,Z3983,(R (R (R u79 Z775 79) u95 95) u111 111)⟩,⟨(R u18 Z1089 18),Z2693,Z4115,(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1499 u95 95) u125 125),Z3543,(R u65 Z126 65)⟩,⟨(R u79 Z545 79),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3865,(R u79 Z545 79)⟩,⟨(R u79 Z810 79),Z2256,Z4012,(R u79 Z810 79)⟩,⟨Z1192,(R (R Z2884 u55 55) u64 64),Z4148,Z1192⟩⟩,⟨⟨(R u65 Z233 65),(R u34 (R u1 Z1663 1) 34),Z3635,(R u65 Z233 65)⟩,⟨Z610,Z2067,(R Z3914 u120 120),Z610⟩,⟨(R u82 Z903 82),(R (R (R (R u109 Z2326 109) u110 110) u111 111) u125 125),Z4036,(R u82 Z903 82)⟩,⟨Z1286,(R u126 Z2992 126),Z1286,Z1286⟩⟩,⟨⟨(R (R Z349 u87 87) u103 103),Z1781,Z3721,(R (R Z349 u87 87) u103 103)⟩,⟨(R u79 Z658 79),(R u34 Z2137 34),Z3937,(R u79 Z658 79)⟩,⟨Z951,(R (R Z2538 u97 97) u115 115),Z4063,Z951⟩,⟨(R Z1388 u95 95),(R (R Z3122 u123 123) u128 128),(R Z1388 u95 95),(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1442 u96 96),Z3399,(R u65 Z26 65)⟩,⟨Z486,(R u34 Z1911 34),Z3828,Z486⟩,⟨Z790,Z2231,(R Z3987 u96 96),Z790⟩,⟨(R u82 Z1113 82),(R u117 Z2732 117),(R Z4120 u120 120),(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1514,Z3577,(R u65 Z130 65)⟩,⟨(R u79 Z551 79),(R u39 Z2016 39),Z3881,(R u79 Z551 79)⟩,⟨Z821,Z2261,(R Z4018 u87 87),Z821⟩,⟨Z1236,Z2922,(R Z4155 u115 115),Z1236⟩⟩,⟨⟨Z249,(R u34 Z1723 34),Z3661,Z249⟩,⟨Z616,(R u109 Z2091 109),Z3920,Z616⟩,⟨(R u82 Z910 82),Z2344,(R Z4044 u115 115),(R u82 Z910 82)⟩,⟨(R u82 Z1316 82),Z3015,(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨Z383,(R u34 Z1813 34),Z3756,Z383⟩,⟨(R u109 Z664 109),(R u98 Z2158 98),Z3944,(R u109 Z664 109)⟩,⟨(R u18 Z984 18),(R u34 (R u18 Z2561 18) 34),(R Z4072 u96 96),(R u18 Z984 18)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R u126 (R Z3225 u125 125) 126) u128 128),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u61 Z1456 61),Z3491,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z521,(R u34 Z1924 34),Z3832,Z521⟩,⟨Z794,Z2240,Z3995,Z794⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R u117 Z2751 117) u125 125),(R Z4135 u115 115),(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z177,(R u126 Z1545 126),Z3614,Z177⟩,⟨(R u79 Z557 79),Z2025,(R Z3900 u87 87),(R u79 Z557 79)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2267,(R Z4025 u87 87),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1265,Z2948,Z4165,Z1265⟩⟩,⟨⟨Z287,(R u98 Z1737 98),Z3680,Z287⟩,⟨(R u109 (R u79 Z648 79) 109),(R u109 Z2102 109),Z3924,(R u109 (R u79 Z648 79) 109)⟩,⟨Z917,(R (R Z2458 u47 47) u64 64),(R Z4050 u96 96),Z917⟩,⟨(R u82 Z1325 82),(R (R Z3093 u59 59) u64 64),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨Z406,(R u98 Z1827 98),Z3762,Z406⟩,⟨Z705,(R (R Z2195 u47 47) u59 59),Z3950,Z705⟩,⟨(R u82 Z1007 82),(R u98 (R u82 Z2587 82) 98),(R Z4077 u96 96),(R u82 Z1007 82)⟩,⟨Z1404,Z3317,Z1404,Z1404⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1481,Z3536,(R u1 Z101 1)⟩,⟨(R u79 Z539 79),(R u98 Z1944 98),Z3860,(R u79 Z539 79)⟩,⟨(R u79 Z804 79),Z2252,(R Z4006 u115 115),(R u79 Z804 79)⟩,⟨Z1184,(R u126 (R u117 Z2788 117) 126),(R Z4141 u115 115),Z1184⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1628 u31 31) u64 64),Z3618,(R u1 Z207 1)⟩,⟨Z574,(R (R Z2060 u103 103) u120 120),Z3904,Z574⟩,⟨(R u82 (R u65 Z866 65) 82),Z2273,(R Z4031 u87 87),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1277,(R Z2963 u125 125),Z1277,Z1277⟩⟩,⟨⟨(R u39 Z316 39),Z1746,Z3688,(R u39 Z316 39)⟩,⟨(R u109 Z653 109),Z2117,Z3931,(R u109 Z653 109)⟩,⟨Z935,(R (R (R Z2484 u110 110) u111 111) u128 128),Z4057,Z935⟩,⟨(R (R Z1363 u31 31) u59 59),Z3113,(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z1837 98),Z3774,(R u65 Z440 65)⟩,⟨(R (R u79 Z771 79) u95 95),(R (R Z2221 u111 111) u123 123),Z3958,(R (R u79 Z771 79) u95 95)⟩,⟨Z1037,(R (R Z2620 u55 55) u59 59),(R Z4091 u115 115),Z1037⟩,⟨Z1412,Z3328,Z1412,Z1412⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1430,Z3359,(R (R u1 Z18 1) u2 2)⟩,⟨(R u65 Z449 65),(R u117 (R u109 Z1886 109) 117),Z3792,(R u65 Z449 65)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2228,Z3984,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u18 Z1094 18),(R (R Z2696 u115 115) u120 120),Z4116,(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z127 65),Z1500,Z3561,(R u65 Z127 65)⟩,⟨Z547,Z2011,Z3866,Z547⟩,⟨(R u79 Z812 79),Z2257,Z4013,(R u79 Z812 79)⟩,⟨Z1200,Z2912,Z4149,Z1200⟩⟩,⟨⟨(R u65 Z237 65),(R u34 (R u1 Z1666 1) 34),Z3639,(R u65 Z237 65)⟩,⟨Z612,Z2068,Z3915,Z612⟩,⟨(R u82 Z906 82),(R (R (R u109 Z2327 109) u110 110) u125 125),Z4039,(R u82 Z906 82)⟩,⟨(R u18 Z1290 18),(R u126 Z2997 126),(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩,⟨⟨Z377,(R (R (R Z1795 u97 97) u103 103) u115 115),Z3722,Z377⟩,⟨(R u109 (R u79 Z659 79) 109),(R u98 Z2145 98),Z3938,(R u109 (R u79 Z659 79) 109)⟩,⟨(R (R Z966 u87 87) u115 115),(R u34 (R u18 Z2551 18) 34),(R Z4065 u96 96),(R (R Z966 u87 87) u115 115)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u63 (R u61 Z3137 61) 63),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1446 u96 96),Z3439,(R u65 Z28 65)⟩,⟨Z497,(R u34 Z1916 34),Z3829,Z497⟩,⟨Z791,Z2233,(R Z3988 u96 96),Z791⟩,⟨(R u82 Z1114 82),(R u117 Z2736 117),Z4121,(R u82 Z1114 82)⟩⟩,⟨⟨Z139,(R u126 Z1533 126),Z3578,Z139⟩,⟨Z554,(R u39 Z2019 39),Z3895,Z554⟩,⟨(R Z829 u96 96),Z2262,(R (R Z4019 u87 87) u96 96),(R Z829 u96 96)⟩,⟨Z1247,(R u61 Z2929 61),(R Z4156 u115 115),Z1247⟩⟩,⟨⟨Z261,(R u34 (R Z1729 u2 2) 34),Z3665,Z261⟩,⟨(R u79 Z645 79),Z2093,Z3921,(R u79 Z645 79)⟩,⟨(R u82 Z912 82),(R (R Z2354 u45 45) u62 62),(R Z4046 u120 120),(R u82 Z912 82)⟩,⟨(R u82 Z1319 82),Z3071,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨Z401,(R u34 Z1814 34),Z3758,Z401⟩,⟨Z671,Z2170,Z3945,Z671⟩,⟨(R u18 Z986 18),(R u98 (R u82 Z2577 82) 98),(R (R Z4073 u96 96) u115 115),(R u18 Z986 18)⟩,⟨Z1394,(R (R u126 (R (R Z3226 u110 110) u125 125) 126) u128 128),Z1394,Z1394⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u61 Z1465 61),Z3495,(R u1 Z90 1)⟩,⟨Z522,(R u98 Z1932 98),Z3849,Z522⟩,⟨Z795,Z2241,Z3996,Z795⟩,⟨(R (R Z1153 u31 31) u55 55),Z2753,(R Z4137 u120 120),(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z184,(R u126 Z1546 126),Z3615,Z184⟩,⟨Z558,Z2031,Z3901,Z558⟩,⟨(R u82 (R u65 Z859 65) 82),Z2268,(R Z4027 u87 87),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1267,(R (R Z2959 u123 123) u125 125),Z1267,Z1267⟩⟩,⟨⟨(R Z298 u66 66),(R u98 Z1739 98),Z3683,(R Z298 u66 66)⟩,⟨Z650,(R u109 Z2103 109),(R Z3925 u96 96),Z650⟩,⟨Z922,(R (R Z2459 u47 47) u64 64),Z4051,Z922⟩,⟨(R u82 Z1329 82),(R (R Z3094 u59 59) u64 64),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R u1 Z414 1),(R u98 Z1828 98),Z3763,(R u1 Z414 1)⟩,⟨(R Z719 u110 110),(R (R Z2196 u47 47) u59 59),Z3952,(R Z719 u110 110)⟩,⟨(R u82 Z1011 82),(R (R Z2615 u55 55) u59 59),Z4081,(R u82 Z1011 82)⟩,⟨Z1406,Z3318,Z1406,Z1406⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1496 u95 95) u125 125),Z3539,(R u65 Z115 65)⟩,⟨Z541,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3861,Z541⟩,⟨(R u79 Z805 79),Z2253,(R Z4009 u120 120),(R u79 Z805 79)⟩,⟨Z1187,(R (R Z2880 u55 55) u64 64),(R Z4145 u120 120),Z1187⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1629 u31 31) u64 64),Z3619,(R u65 Z221 65)⟩,⟨Z580,(R (R Z2061 u103 103) u120 120),Z3907,Z580⟩,⟨(R u18 (R Z900 u2 2) 18),(R u109 Z2320 109),(R Z4032 u87 87),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1280,(R (R Z2964 u123 123) u125 125),Z1280,Z1280⟩⟩,⟨⟨(R u39 Z319 39),(R u39 Z1751 39),Z3706,(R u39 Z319 39)⟩,⟨(R u109 Z654 109),(R u34 Z2122 34),Z3932,(R u109 Z654 109)⟩,⟨Z936,(R (R (R Z2485 u110 110) u111 111) u128 128),Z4058,Z936⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z3118 u123 123) u128 128),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z441 65),(R u98 Z1839 98),Z3784,(R u65 Z441 65)⟩,⟨(R (R u79 Z772 79) u111 111),(R (R Z2222 u111 111) u123 123),Z3959,(R (R u79 Z772 79) u111 111)⟩,⟨(R u117 Z1069 117),Z2647,(R Z4095 u120 120),(R u117 Z1069 117)⟩,⟨Z1413,Z3333,Z1413,Z1413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1440,Z3395,(R u65 Z24 65)⟩,⟨(R u65 Z450 65),(R u117 (R u109 Z1898 109) 117),Z3813,(R u65 Z450 65)⟩,⟨Z777,Z2229,Z3985,Z777⟩,⟨(R u18 Z1095 18),(R u119 (R u117 Z2727 117) 119),Z4117,(R u18 Z1095 18)⟩⟩,⟨⟨(R u65 Z128 65),Z1503,Z3572,(R u65 Z128 65)⟩,⟨Z548,(R u39 Z2013 39),Z3872,Z548⟩,⟨Z816,Z2258,Z4014,Z816⟩,⟨Z1202,(R u61 Z2917 61),Z4150,Z1202⟩⟩,⟨⟨(R u65 Z238 65),(R u34 (R u1 Z1668 1) 34),Z3641,(R u65 Z238 65)⟩,⟨Z613,Z2080,Z3916,Z613⟩,⟨(R u82 Z907 82),(R (R (R u109 Z2328 109) u111 111) u125 125),Z4041,(R u82 Z907 82)⟩,⟨(R u18 Z1297 18),(R u126 Z3003 126),(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩,⟨⟨Z378,(R (R (R Z1798 u97 97) u103 103) u115 115),Z3724,Z378⟩,⟨(R u109 (R u79 Z660 79) 109),(R u98 Z2151 98),Z3942,(R u109 (R u79 Z660 79) 109)⟩,⟨(R u18 Z972 18),(R u34 (R u18 Z2557 18) 34),(R Z4068 u96 96),(R u18 Z972 18)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R u61 (R (R Z3149 u45 45) u53 53) 61) u62 62),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1447,Z3452,(R u65 Z29 65)⟩,⟨(R Z510 u66 66),(R u34 Z1917 34),Z3830,(R Z510 u66 66)⟩,⟨Z792,Z2235,Z3989,Z792⟩,⟨(R u82 Z1119 82),(R u119 (R u117 Z2738 117) 119),Z4122,(R u82 Z1119 82)⟩⟩,⟨⟨(R Z165 u2 2),(R u126 Z1535 126),Z3579,(R Z165 u2 2)⟩,⟨(R u79 Z555 79),(R u39 Z2020 39),Z3896,(R u79 Z555 79)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2265,(R Z4020 u87 87),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1260,(R u61 Z2930 61),(R Z4162 u120 120),Z1260⟩⟩,⟨⟨Z262,(R u98 Z1735 98),Z3668,Z262⟩,⟨(R u79 Z646 79),(R u109 Z2096 109),(R Z3922 u87 87),(R u79 Z646 79)⟩,⟨(R u82 Z914 82),Z2435,Z4047,(R u82 Z914 82)⟩,⟨(R u82 Z1322 82),Z3091,(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨Z402,(R u34 Z1815 34),Z3760,Z402⟩,⟨Z692,(R (R Z2191 u47 47) u59 59),(R Z3946 u96 96),Z692⟩,⟨(R u82 Z998 82),(R u98 (R u82 Z2583 82) 98),(R (R Z4075 u96 96) u120 120),(R u82 Z998 82)⟩,⟨Z1400,(R (R u126 (R (R Z3227 u110 110) u125 125) 126) u128 128),Z1400,Z1400⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u61 Z1466 61),Z3496,(R u1 Z91 1)⟩,⟨Z528,(R u98 Z1937 98),Z3854,Z528⟩,⟨Z796,Z2242,Z3999,Z796⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2778 u53 53) u62 62),Z4138,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z187,(R Z1547 u96 96),Z3616,Z187⟩,⟨Z562,Z2052,Z3902,Z562⟩,⟨(R u82 (R u65 Z862 65) 82),Z2269,(R (R Z4028 u87 87) u115 115),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1273,(R (R Z2960 u123 123) u125 125),Z1273,Z1273⟩⟩,⟨⟨Z300,(R u98 Z1742 98),Z3684,Z300⟩,⟨(R u109 Z651 109),(R u109 Z2109 109),Z3926,(R u109 Z651 109)⟩,⟨Z926,(R (R Z2460 u47 47) u64 64),Z4054,Z926⟩,⟨(R u82 Z1332 82),(R (R Z3096 u59 59) u64 64),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R u1 Z420 1),(R u98 Z1829 98),Z3764,(R u1 Z420 1)⟩,⟨(R Z720 u110 110),(R (R Z2217 u111 111) u123 123),(R Z3955 u115 115),(R Z720 u110 110)⟩,⟨Z1023,(R (R Z2616 u55 55) u59 59),Z4085,Z1023⟩,⟨Z1407,Z3321,Z1407,Z1407⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1497 u95 95) u125 125),Z3540,(R u65 Z116 65)⟩,⟨(R u79 Z543 79),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3863,(R u79 Z543 79)⟩,⟨(R u79 Z807 79),Z2254,(R Z4010 u120 120),(R u79 Z807 79)⟩,⟨Z1190,(R (R Z2881 u55 55) u64 64),(R Z4146 u120 120),Z1190⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1630 u31 31) u64 64),Z3620,(R u65 Z231 65)⟩,⟨Z588,(R (R Z2062 u103 103) u120 120),Z3909,Z588⟩,⟨(R u82 Z901 82),(R (R (R (R u109 Z2323 109) u110 110) u111 111) u125 125),Z4034,(R u82 Z901 82)⟩,⟨Z1282,Z2965,Z1282,Z1282⟩⟩,⟨⟨(R u79 Z328 79),(R u39 Z1763 39),Z3716,(R u79 Z328 79)⟩,⟨(R u79 Z656 79),(R u34 Z2125 34),(R Z3934 u115 115),(R u79 Z656 79)⟩,⟨Z937,Z2488,(R Z4059 u115 115),Z937⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R Z3119 u123 123) u128 128),(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z443 65),Z1850,Z3787,(R u65 Z443 65)⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),Z2223,(R Z3981 u87 87),(R (R (R u79 Z773 79) u95 95) u111 111)⟩,⟨(R Z1070 u87 87),Z2652,Z4097,(R Z1070 u87 87)⟩,⟨Z1424,Z3335,Z1424,Z1424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1441 u96 96),Z3397,(R u65 Z25 65)⟩,⟨(R u65 Z452 65),(R u34 Z1910 34),Z3826,(R u65 Z452 65)⟩,⟨Z789,Z2230,Z3986,Z789⟩,⟨(R u82 Z1107 82),(R u119 (R u117 Z2729 117) 119),(R Z4118 u115 115),(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1512,Z3575,(R u65 Z129 65)⟩,⟨(R u79 Z550 79),(R u39 Z2014 39),Z3875,(R u79 Z550 79)⟩,⟨Z818,Z2259,(R Z4017 u87 87),Z818⟩,⟨Z1235,(R u61 Z2918 61),(R (R Z4154 u115 115) u120 120),Z1235⟩⟩,⟨⟨(R u65 Z239 65),(R u34 (R u1 Z1669 1) 34),Z3642,(R u65 Z239 65)⟩,⟨Z615,(R Z2089 u45 45),Z3918,Z615⟩,⟨(R u82 Z909 82),Z2342,Z4043,(R u82 Z909 82)⟩,⟨(R u18 Z1299 18),(R u126 Z3004 126),(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨Z379,(R u34 Z1803 34),Z3745,Z379⟩,⟨(R u109 Z663 109),(R u98 Z2157 98),(R Z3943 u87 87),(R u109 Z663 109)⟩,⟨(R u18 Z973 18),(R u34 (R u18 Z2560 18) 34),(R Z4070 u96 96),(R u18 Z973 18)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R u126 (R (R Z3224 u110 110) u125 125) 126) u128 128),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u61 Z1454 61),Z3488,(R u65 Z31 65)⟩,⟨Z512,(R u34 Z1922 34),Z3831,Z512⟩,⟨Z793,Z2236,Z3991,Z793⟩,⟨(R u82 Z1120 82),(R u119 (R u117 Z2742 117) 119),Z4133,(R u82 Z1120 82)⟩⟩,⟨⟨Z172,(R u126 Z1536 126),Z3613,Z172⟩,⟨(R u79 Z556 79),(R u39 Z2021 39),Z3899,(R u79 Z556 79)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2266,(R Z4023 u87 87),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1262,Z2946,(R Z4163 u120 120),Z1262⟩⟩,⟨⟨Z275,(R u98 Z1736 98),Z3670,Z275⟩,⟨(R u79 Z647 79),(R u109 Z2097 109),Z3923,(R u79 Z647 79)⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2456 u47 47) u64 64),Z4048,(R u82 (R Z916 u66 66) 82)⟩,⟨(R u82 Z1323 82),(R (R Z3092 u59 59) u64 64),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z404,(R u98 Z1826 98),Z3761,Z404⟩,⟨Z702,(R (R Z2193 u47 47) u59 59),Z3947,Z702⟩,⟨(R u82 Z1000 82),(R u98 (R u82 Z2586 82) 98),(R Z4076 u96 96),(R u82 Z1000 82)⟩,⟨Z1401,(R u126 (R (R Z3228 u110 110) u125 125) 126),Z1401,Z1401⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1479,Z3506,(R u1 Z99 1)⟩,⟨Z532,(R u98 Z1943 98),Z3858,Z532⟩,⟨Z797,Z2250,Z4000,Z797⟩,⟨(R (R Z1155 u31 31) u55 55),(R u126 (R u117 Z2787 117) 126),Z4139,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z206 1),Z1617,Z3617,(R u1 Z206 1)⟩,⟨Z565,Z2055,(R Z3903 u96 96),Z565⟩,⟨(R u82 (R u65 Z864 65) 82),Z2271,(R (R Z4030 u87 87) u120 120),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1274,(R (R Z2961 u123 123) u125 125),Z1274,Z1274⟩⟩,⟨⟨(R u39 Z310 39),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3686,(R u39 Z310 39)⟩,⟨Z652,(R Z2114 u97 97),Z3929,Z652⟩,⟨Z934,(R (R (R Z2482 u110 110) u111 111) u128 128),Z4056,Z934⟩,⟨Z1341,Z3112,Z1341,Z1341⟩⟩,⟨⟨(R u1 Z421 1),(R u98 Z1836 98),Z3773,(R u1 Z421 1)⟩,⟨(R Z721 u110 110),(R (R Z2219 u111 111) u123 123),(R Z3957 u120 120),(R Z721 u110 110)⟩,⟨Z1025,(R (R Z2619 u55 55) u59 59),Z4087,Z1025⟩,⟨Z1411,Z3327,Z1411,Z1411⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1498 u125 125),Z3542,(R u65 Z125 65)⟩,⟨(R u79 Z544 79),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3864,(R u79 Z544 79)⟩,⟨(R u79 Z808 79),Z2255,Z4011,(R u79 Z808 79)⟩,⟨Z1191,(R (R Z2883 u55 55) u64 64),Z4147,Z1191⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1631 u31 31) u64 64),Z3632,(R u65 Z232 65)⟩,⟨Z595,Z2064,(R Z3912 u115 115),Z595⟩,⟨(R u82 Z902 82),(R (R (R (R u109 Z2325 109) u110 110) u111 111) u125 125),(R Z4035 u96 96),(R u82 Z902 82)⟩,⟨Z1285,(R Z2990 u62 62),Z1285,Z1285⟩⟩,⟨⟨(R u79 Z331 79),Z1770,Z3719,(R u79 Z331 79)⟩,⟨(R u109 (R u79 Z657 79) 109),(R u34 Z2128 34),(R Z3936 u120 120),(R u109 (R u79 Z657 79) 109)⟩,⟨Z938,(R Z2513 u53 53),(R Z4061 u120 120),Z938⟩,⟨(R (R Z1367 u31 31) u59 59),(R (R Z3120 u123 123) u128 128),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z446 65),Z1852,Z3789,(R u65 Z446 65)⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),Z2224,(R Z3982 u87 87),(R (R (R u79 Z774 79) u95 95) u111 111)⟩,⟨(R u18 Z1083 18),Z2653,Z4099,(R u18 Z1083 18)⟩,⟨Z1428,Z3337,Z1428,Z1428⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
