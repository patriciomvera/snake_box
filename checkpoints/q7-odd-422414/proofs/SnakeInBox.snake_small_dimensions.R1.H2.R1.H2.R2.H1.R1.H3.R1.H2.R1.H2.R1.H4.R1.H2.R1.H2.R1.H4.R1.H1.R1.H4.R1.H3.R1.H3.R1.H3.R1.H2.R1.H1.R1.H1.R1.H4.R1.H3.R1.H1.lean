import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2521676 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 129205167038635) (lf 1080978823360086160) (lf 3490079)) (node (lf 113810124955787) (lf 4094074901) (lf 1810525) (lf 3440987)) (node (lf 118209782161559) (lf 68723570860061) (lf 59930564976683) (lf 85771570872336)) (node (lf 10671579279) (lf 58829979639883) (lf 68727597867093) (lf 131953878499386))) (node (node (lf 11208351879) (lf 15906250925) (lf 119860996235410) (lf 3457327)) (node (lf 1204243) (lf 1396146674501828630) (lf 6376087639) (lf 3178857)) (node (lf 50031738724379) (lf 1532063) (lf 62129722712141) (lf 113259898847256)) (node (lf 88521290481808) (lf 981897982156300426) (lf 16712114361) (lf 138552827412566))) (node (node (lf 5033385995) (lf 7583703081) (lf 1540282755446358038) (lf 3522875)) (node (lf 14161436819) (lf 8120639529) (lf 1612345848116297766) (lf 3408241)) (node (lf 120409073885339) (lf 1745101) (lf 132507057627309) (lf 126454307012636)) (node (lf 127005875314855) (lf 15906611405) (lf 139104060407996) (lf 131957099724906))) (node (node (lf 918828891648401546) (lf 32439284424723) (lf 136353670561944) (lf 3342667)) (node (lf 30238650327059) (lf 1414163272302936090) (lf 66528037642313) (lf 3449251)) (node (lf 8117414157133615939724) (lf 963883583378350214) (lf 1085497268139327664) (lf 102266795671606)) (node (lf 12416589993) (lf 114363102445710) (lf 3326211) (lf 12416589993)))) (node (node (node (lf 9799024774) (lf 3288703019) (lf 6107603027) (lf 3227941)) (node (lf 927828394254614662) (lf 16443154611) (lf 12839352759550854397980) (lf 3244381)) (node (lf 118209782145159) (lf 8389107741) (lf 1630361895557480490) (lf 113259361976336)) (node (lf 18144022470673) (lf 12175328513094859710474) (lf 139104933028021) (lf 1687630))) (node (node (lf 13356032135) (lf 3288686631) (lf 7852499029) (lf 3277107)) (node (lf 5570224147) (lf 12282290327) (lf 6376054815) (lf 3359083)) (node (lf 50029859659787) (lf 4094107681) (lf 68727060930605) (lf 126454038577176)) (node (lf 1482921) (lf 5436448843) (lf 68727329366109) (lf 131956025983066))) (node (node (lf 10403045515) (lf 7583703081) (lf 14430036119) (lf 3408193)) (node (lf 117108525670547) (lf 101717107974297) (lf 128108608413863) (lf 3359091)) (node (lf 120409073868947) (lf 56630687948871) (lf 1974385) (lf 138548935098396)) (node (lf 1384489) (lf 44535523139655) (lf 8658067577) (lf 138554572243056))) (node (node (lf 5301739535) (lf 11289668611578937106450) (lf 12765570287955625000986) (lf 3490127)) (node (lf 47830836371463) (lf 12685107355) (lf 13282196226605859799080) (lf 3375485)) (node (lf 18144022454295) (lf 7047028807) (lf 7852417075) (lf 1490998)) (node (lf 15637749897) (lf 62127843434513) (lf 3482023) (lf 15637749897)))) (node (node (node (lf 2617368583) (lf 7315267629) (lf 5839151123) (lf 3162407)) (node (lf 114910844559501) (lf 16443220149) (lf 139103053766861) (lf 3162467)) (node (lf 10268876937) (lf 103916399599773) (lf 129207851638955) (lf 128652524994576)) (node (lf 2214846481) (lf 113813212455051) (lf 138554908508340) (lf 136353267253326))) (node (node (lf 92919001391241) (lf 166029477363750) (lf 14295916693) (lf 3473719)) (node (lf 10403094675) (lf 3825655849) (lf 194620672491619) (lf 3506539)) (node (lf 85232590957988797898440714) (lf 1441222253529727024) (lf 139104396091627) (lf 138548666662936)) (node (lf 3691323431) (lf 7315628109) (lf 14020102025498824900668) (lf 1917034))) (node (node (lf 13624369291) (lf 131953275011240) (lf 14430150809) (lf 3547567)) (node (lf 1237015) (lf 136901614297241) (lf 127558852591782) (lf 3539315)) (node (lf 1286173) (lf 118211393167559) (lf 13577380161132188794928) (lf 117658348077086)) (node (lf 3825606697) (lf 12322848423588720590862) (lf 1056889) (lf 3825606697))) (node (node (lf 43432789794823) (lf 100067639189650) (lf 121510733439131) (lf 3359063)) (node (lf 84023517546404981246148614) (lf 1548349) (lf 136904835915977) (lf 3539325)) (node (lf 10551960966121102983190) (lf 15638012103) (lf 203417436438578) (lf 136351656640566)) (node (lf 7181017131) (lf 114912858316945) (lf 3211543) (lf 7181017131)))) (node (node (node (lf 4765048839) (lf 12684992683) (lf 118211795902611) (lf 3309867)) (node (lf 7674638247921714299016) (lf 31339772796951) (lf 139103053652125) (lf 3408231)) (node (lf 17044376608787) (lf 139100905906333) (lf 129758144315562) (lf 85772107743256)) (node (lf 88521357631641) (lf 129207314800843) (lf 13872528070710125199416) (lf 126458199326806))) (node (node (lf 1812062219) (lf 1450033) (lf 16443482325) (lf 3391803)) (node (lf 12013723795) (lf 66524279136281) (lf 57731273482279) (lf 3309933)) (node (lf 102814874558611) (lf 696393) (lf 139104127639725) (lf 113260167282716)) (node (lf 6912663591) (lf 13758980237) (lf 139104127525053) (lf 128658296356966))) (node (node (lf 112709673787531) (lf 32439284441139) (lf 16711852185) (lf 3342661)) (node (lf 17044108140551) (lf 33539064422427) (lf 62129454243913) (lf 3342709)) (node (lf 121508719730843) (lf 127008023109831) (lf 132507057660081) (lf 128653464518686)) (node (lf 11879653543) (lf 113813078204559) (lf 3195139) (lf 11879653543))) (node (node (lf 113809185431691) (lf 4094074931) (lf 990912328639266970) (lf 3490135)) (node (lf 87421443301511) (lf 8389107771) (lf 1080992019110232232) (lf 3441023)) (node (lf 10805829787) (lf 1908937) (lf 8121131093) (lf 119859250413626)) (node (lf 7181000715) (lf 132505178579089) (lf 3391773) (lf 7181000715))))) (node (node (node (node (lf 1138823) (lf 102266125508746) (lf 1080978823225868432) (lf 3522847)) (node (lf 113810124955783) (lf 7852236853) (lf 68725718605909) (lf 3473755)) (node (lf 118208171532435) (lf 4094074909) (lf 1630362445917470794) (lf 86871082516496)) (node (lf 10671546511) (lf 50033081278475) (lf 68727597867061) (lf 136351925076026))) (node (node (lf 13355835527) (lf 12684992653) (lf 1744981) (lf 3506479)) (node (lf 1812111379) (lf 1396146674501730326) (lf 6376087631) (lf 3211625)) (node (lf 32437673615379) (lf 1499295) (lf 62129722712109) (lf 117657945423896)) (node (lf 368681) (lf 1053955576194228362) (lf 16712016057) (lf 1785946))) (node (node (lf 5033517067) (lf 401425) (lf 1540282755446259734) (lf 3277117)) (node (lf 7748434236364146507923) (lf 8120639513) (lf 1612345848116068390) (lf 3457393)) (node (lf 120407194820755) (lf 14228750536) (lf 1080994218401956012) (lf 128653330300956)) (node (lf 127005875298439) (lf 15906480269) (lf 1139544861982818492) (lf 136355146301546))) (node (node (lf 918828892453707914) (lf 3959873587) (lf 1794139) (lf 3408207)) (node (lf 47830836371475) (lf 1414162721943142426) (lf 66528037642281) (lf 3539321)) (node (lf 8117414155484147122316) (lf 1035941177416278150) (lf 132506990543024) (lf 113261912113206)) (node (lf 11879653513) (lf 113813011087502) (lf 3350935) (lf 11879653513)))) (node (node (node (lf 1105927) (lf 4094009387) (lf 5704933395) (lf 3260709)) (node (lf 79724190736521) (lf 12685090997) (lf 12839492372788570325020) (lf 3293533)) (node (lf 1253401) (lf 95509714816837451367415836) (lf 130307900334283) (lf 119856431841296)) (node (lf 2214846493) (lf 12175328519691929477130) (lf 139104664330421) (lf 126457662455886))) (node (node (lf 7305658333200028598407) (lf 3288686607) (lf 1745107) (lf 3359031)) (node (lf 3422773267) (lf 828762948696850582) (lf 6375989279) (lf 3391851)) (node (lf 50031738740763) (lf 4094042145) (lf 13429734148749316948012) (lf 128653061865496)) (node (lf 1482925) (lf 6241755211) (lf 68727329366077) (lf 136354072559706))) (node (node (lf 11476787339) (lf 132503030833297) (lf 118211661586583) (lf 3440961)) (node (lf 99516339658901) (lf 136901614297269) (lf 127558852821190) (lf 3391859)) (node (lf 120409073868939) (lf 56630151012359) (lf 62129722695729) (lf 100066161770526)) (node (lf 3288670247) (lf 52232238784527) (lf 8658067569) (lf 138555109113976))) (node (node (lf 2080497675) (lf 100617462112403) (lf 12765570287955624935450) (lf 3539279)) (node (lf 47832447049751) (lf 103916399648939) (lf 136905372803303) (lf 3391869)) (node (lf 18144022454287) (lf 7047094345) (lf 6644457523) (lf 126456051843126)) (node (lf 8560118009301034123400) (lf 62127843418129) (lf 3514795) (lf 8560118009301034123400)))) (node (node (node (lf 4764852231) (lf 7315365933) (lf 6107586579) (lf 3309863)) (node (lf 114910844690577) (lf 16443154581) (lf 121510733389981) (lf 3309923)) (node (lf 10805780617) (lf 139100906021037) (lf 129758144512202) (lf 131951059927056)) (node (lf 2214830105) (lf 129207314784459) (lf 2039929) (lf 138552290541646))) (node (node (lf 110511187435657) (lf 166029477363726) (lf 1810645) (lf 3522871)) (node (lf 12013707411) (lf 3825655833) (lf 1884387) (lf 3539307)) (node (lf 87421711769747) (lf 1441222253529727008) (lf 132507057873101) (lf 86871887822876)) (node (lf 6912548903) (lf 14027432139) (lf 14020102025498824769596) (lf 1966192))) (node (node (lf 13624500363) (lf 131953275011216) (lf 16711868617) (lf 3178821)) (node (lf 17044108140563) (lf 1531963) (lf 127008761233574) (lf 3228021)) (node (lf 85837127663781805736280076) (lf 127007486189767) (lf 13577380161131920359472) (lf 119857371365406)) (node (lf 3288670217) (lf 12322848423038629232654) (lf 1056881) (lf 3288670217))) (node (node (lf 5301723143) (lf 102266662445202) (lf 121510733373595) (lf 3408215)) (node (lf 87421443301523) (lf 4094124085) (lf 136904835915945) (lf 3359103)) (node (lf 10551960966121102983182) (lf 13490512009) (lf 203416228479026) (lf 138550679928886)) (node (lf 58827831877675) (lf 132505178595529) (lf 3277079) (lf 58827831877675)))) (node (node (node (lf 11208302727) (lf 11611234445) (lf 120410819158163) (lf 3359023)) (node (lf 7674638256168252850316) (lf 31339772698647) (lf 1135028616763703500) (lf 3424615)) (node (lf 17044376608779) (lf 851282596235411612) (lf 129207784521898) (lf 86871619387416)) (node (lf 88521357631633) (lf 120410416439435) (lf 1693423836756607032) (lf 128657222615126))) (node (node (lf 2885804043) (lf 401453) (lf 1761367) (lf 3440955)) (node (lf 14161207443) (lf 3825639449) (lf 57731273252903) (lf 3342701)) (node (lf 120407060603027) (lf 178126521466952) (lf 130307900154029) (lf 117658213859356)) (node (lf 6912532487) (lf 14832771277) (lf 139104597410012) (lf 131956831289446))) (node (node (lf 95118293082253) (lf 3691421747) (lf 16711753881) (lf 3211591)) (node (lf 30238650343447) (lf 32439015923739) (lf 62129454243881) (lf 3252619)) (node (lf 6936696433977169445004) (lf 118211393151111) (lf 132506789224625) (lf 131951999451166)) (node (lf 12416524455) (lf 114363102478534) (lf 3227907) (lf 12416524455))) (node (node (lf 87420906365063) (lf 7852171315) (lf 120960977617050) (lf 3539287)) (node (lf 118208171548823) (lf 33539064504349) (lf 1117020816129196200) (lf 3473791)) (node (lf 10805829783) (lf 1646729) (lf 8121131061) (lf 1523770)) (node (lf 58827831861259) (lf 132505178546321) (lf 3359007) (lf 58827831861259))))) (node (node (node (node (lf 1204359) (lf 128654404575370) (lf 1728595) (lf 3178789)) (node (lf 711647915559436422) (lf 12685058227) (lf 68725718605901) (lf 3490139)) (node (lf 118209782145171) (lf 8389107765) (lf 1630362445917470762) (lf 100065222246416)) (node (lf 720663361889681550) (lf 58829979607051) (lf 13724936103172250435636) (lf 138550948364346))) (node (node (lf 11208417415) (lf 15906349229) (lf 6241820755) (lf 3522863)) (node (lf 1812127763) (lf 1396146124410372118) (lf 6376087583) (lf 3309929)) (node (lf 50029859659795) (lf 12483739806) (lf 68726792478765) (lf 119856968712216)) (node (lf 160532187676712) (lf 1053962173263995018) (lf 136905574121656) (lf 126458467762266))) (node (node (lf 9597722763) (lf 925745) (lf 12617996332616565440534) (lf 3350935)) (node (lf 86321931657363) (lf 66524279021593) (lf 1612345298024710182) (lf 3482023)) (node (lf 120407194820747) (lf 1630279) (lf 1135037413930401964) (lf 131951865233436)) (node (lf 100066833784966) (lf 8707854109071898132620) (lf 1056863) (lf 138554169589866))) (node (node (lf 1171471) (lf 3691405331) (lf 51133398278171) (lf 3440975)) (node (lf 47832446984211) (lf 12685107379) (lf 13282160193960348811304) (lf 3187075)) (node (lf 8117414157133615890572) (lf 1035945575462789254) (lf 132506722107568) (lf 117659958689846)) (node (lf 15637815465) (lf 1712209) (lf 3416479) (lf 15637815465)))) (node (node (node (lf 1006706695) (lf 7315234859) (lf 6107619411) (lf 3309861)) (node (lf 97316511015053) (lf 16443187381) (lf 139103053766869) (lf 3318163)) (node (lf 10330428900450345598996) (lf 103916399665309) (lf 130307900334251) (lf 1179664)) (node (lf 18144022437905) (lf 120410416455883) (lf 138555110105268) (lf 128656685744206))) (node (node (lf 84122371432583) (lf 3288653839) (lf 14832804051) (lf 3408183)) (node (lf 5570256915) (lf 1515577) (lf 1859683) (lf 3441003)) (node (lf 50031738707987) (lf 3825606689) (lf 13429788191944845393964) (lf 131951596797976)) (node (lf 12081004712) (lf 7315497035) (lf 68727329235005) (lf 138553095848026))) (node (node (lf 13624270987) (lf 132503030800529) (lf 118211594469526) (lf 3473729)) (node (lf 117108525703317) (lf 101717107875993) (lf 127558852821158) (lf 3424627)) (node (lf 6862900449933387776138) (lf 56630687883271) (lf 13577380161132188991568) (lf 102265185058846)) (node (lf 3825541159) (lf 43435743043599) (lf 1056893) (lf 3825541159))) (node (node (lf 5301723147) (lf 102816485367955) (lf 12765570287405265141786) (lf 3162451)) (node (lf 47832446984199) (lf 12550758555) (lf 132506789404873) (lf 3416479)) (node (lf 18144022421519) (lf 14027399367) (lf 203417436569682) (lf 128655075131446)) (node (lf 1400875) (lf 62127843385361) (lf 3547567) (lf 1400875)))) (node (node (node (lf 2617434119) (lf 7315234829) (lf 12470404365078758055954) (lf 3162411)) (node (lf 6493974569610265067656) (lf 1499191) (lf 139103053766813) (lf 3342691)) (node (lf 6789122479188201341064) (lf 139100906021021) (lf 129758144512170) (lf 136349106503696)) (node (lf 2214830097) (lf 120410282221707) (lf 66528306077753) (lf 119861129461846))) (node (node (lf 900812294652502150) (lf 166029477330958) (lf 2007253) (lf 3211577)) (node (lf 14161191059) (lf 8120639543) (lf 1917155) (lf 3178861)) (node (lf 87421711769739) (lf 1441222253529661472) (lf 132507057873069) (lf 100066027552796)) (node (lf 56628540153895) (lf 14832738507) (lf 14020102025498287898684) (lf 2031736))) (node (node (lf 7453250302387237781643) (lf 131953274978448) (lf 14430052505) (lf 3227973)) (node (lf 30238247673875) (lf 33539064487979) (lf 1908841) (lf 3277173)) (node (lf 121506840682651) (lf 113812943986823) (lf 132507057856721) (lf 1294366)) (node (lf 7046832169) (lf 114912858300615) (lf 3162371) (lf 7046832169))) (node (node (lf 5301854223) (lf 1482805) (lf 120410684874907) (lf 3424599)) (node (lf 100615582834835) (lf 4094124077) (lf 136905372803273) (lf 3383707)) (node (lf 10551960966121102950414) (lf 1712329) (lf 2007157) (lf 113262180548666)) (node (lf 3959775243) (lf 114912858284177) (lf 3490073) (lf 3959775243)))) (node (node (node (lf 13355786375) (lf 15906218155) (lf 120410953375891) (lf 3408175)) (node (lf 7674638256168252850312) (lf 30239992635415) (lf 995415378645057692) (lf 3457383)) (node (lf 32437673631771) (lf 1135011022429913260) (lf 1941613) (lf 100065759117336)) (node (lf 88521357598865) (lf 129206509461643) (lf 1693423836756508728) (lf 131955757547606))) (node (node (lf 5033287691) (lf 7583703085) (lf 47834326425623) (lf 3473723)) (node (lf 12013756563) (lf 8120639541) (lf 56631493189671) (lf 3285391)) (node (lf 102814874558603) (lf 1679561) (lf 139104396091597) (lf 119857237147676)) (node (lf 10847144912192706764806) (lf 15906513101) (lf 139104597409980) (lf 136354877866086))) (node (node (lf 112710479126669) (lf 3959857203) (lf 136353804878024) (lf 3342663)) (node (lf 47830836387863) (lf 1414163272303001642) (lf 66527500755017) (lf 3375481)) (node (lf 8117288054694580748428) (lf 127007486173319) (lf 132506990739664) (lf 136350046027806)) (node (lf 11342766217) (lf 936862535504150670) (lf 3260675) (lf 11342766217))) (node (node (lf 113809185431687) (lf 4094107701) (lf 120960977551514) (lf 3359067)) (node (lf 100615582834823) (lf 68723570860085) (lf 1117024664621220008) (lf 3506559)) (node (lf 10805829775) (lf 15638012041) (lf 8389566549) (lf 126456320278586)) (node (lf 10994736881380184383498) (lf 941365585509941392) (lf 3440927) (lf 10994736881380184383498))))) (node (node (node (node (lf 1204363) (lf 1417261) (lf 5839167571) (lf 3195173)) (node (lf 927820697673220230) (lf 12148170901) (lf 68725718605853) (lf 3178845)) (node (lf 118208171532423) (lf 8389107757) (lf 1630362445917274154) (lf 102264245534736)) (node (lf 1318945) (lf 12175256455500821782538) (lf 139104933028053) (lf 119860592590926))) (node (node (lf 13355901063) (lf 15906218125) (lf 7852433491) (lf 3162419)) (node (lf 3422740499) (lf 12416639143) (lf 6376054863) (lf 3342697)) (node (lf 32437673615371) (lf 4094107697) (lf 68727060930637) (lf 1245208)) (node (lf 1417385) (lf 1679437) (lf 2072701) (lf 128657491050586))) (node (node (lf 13624254603) (lf 7583703057) (lf 14430134471) (lf 3375425)) (node (lf 99516339626131) (lf 94300641405253634983526424) (lf 128108608643239) (lf 3539313)) (node (lf 120409073901723) (lf 56630151028807) (lf 1135039063399170220) (lf 136349911810076)) (node (lf 126455112851590) (lf 1695823) (lf 25636634718) (lf 136355548954736))) (node (node (lf 2080514063) (lf 3959840787) (lf 12765570287955625001034) (lf 3457359)) (node (lf 30238650327047) (lf 12685107371) (lf 13282196222757367775272) (lf 3219847)) (node (lf 1302559) (lf 1646665) (lf 1085497268139327664) (lf 119858981978166)) (node (lf 15637881001) (lf 62127843434569) (lf 3449251) (lf 15637881001)))) (node (node (node (lf 1543626759) (lf 4094042157) (lf 50033618214931) (lf 3326245)) (node (lf 97316511015049) (lf 12685058197) (lf 121510733455517) (lf 3514795)) (node (lf 10330428900450345598984) (lf 139100906021045) (lf 130307900137643) (lf 126453501706256)) (node (lf 2214846489) (lf 129206509478091) (lf 136355885252788) (lf 131955220676686))) (node (node (lf 92919001325703) (lf 2886000655) (lf 16443416787) (lf 3424567)) (node (lf 5570453523) (lf 3825655861) (lf 7181492323) (lf 3457387)) (node (lf 50031738707979) (lf 8657510449) (lf 13429788193594314162220) (lf 136349643374616)) (node (lf 1368103) (lf 7315529805) (lf 14020102025498824900700) (lf 1884262))) (node (node (lf 11476885643) (lf 97318323159184) (lf 16711868629) (lf 3522881)) (node (lf 954862087250813074) (lf 136901614297257) (lf 1044962122311188646) (lf 3473779)) (node (lf 8043618172539877081226) (lf 12027664488512367419398) (lf 13577380161132188991536) (lf 113260301500446)) (node (lf 7046766631) (lf 12322848423588720623630) (lf 8658034801) (lf 7046766631))) (node (node (lf 2080497671) (lf 102266796671155) (lf 121510733439179) (lf 3293523)) (node (lf 84023517438318590189256710) (lf 846779546229620890) (lf 132506789404841) (lf 3441021)) (node (lf 17044242358287) (lf 1646791) (lf 203417436569650) (lf 131953610063926)) (node (lf 3959791659) (lf 132505178595533) (lf 3383707) (lf 3959791659)))) (node (node (node (lf 4764917767) (lf 11879686315) (lf 120410953392339) (lf 3244331)) (node (lf 7674566190327676371080) (lf 31339772796967) (lf 139103053717661) (lf 3359079)) (node (lf 1269787) (lf 139100905971869) (lf 1062978719843958954) (lf 138548129792016)) (node (lf 2214797329) (lf 129206375243915) (lf 1693423836756607080) (lf 1753174))) (node (node (lf 1138699) (lf 166029074677774) (lf 1745045) (lf 3359035)) (node (lf 10403111059) (lf 66524279136297) (lf 1892455) (lf 3244397)) (node (lf 120407194837147) (lf 1441222253261226016) (lf 139104127639757) (lf 102265050841116)) (node (lf 3691307015) (lf 15906480331) (lf 139104664527069) (lf 2064508))) (node (node (lf 86321394720907) (lf 1466419) (lf 16711868569) (lf 3293509)) (node (lf 47830433718291) (lf 33539064487963) (lf 66528037642343) (lf 3309941)) (node (lf 121506572230797) (lf 127008023060679) (lf 132507057856689) (lf 126454441230366)) (node (lf 7046897705) (lf 114912858300559) (lf 3187075) (lf 7046897705))) (node (node (lf 87420906365067) (lf 3825639475) (lf 120960977617098) (lf 3473751)) (node (lf 118207768879251) (lf 4094124061) (lf 136905372803241) (lf 3408255)) (node (lf 10551960965571011592206) (lf 15638077641) (lf 8389599349) (lf 117660227125306)) (node (lf 7181131819) (lf 132505178595473) (lf 3244315) (lf 7181131819)))) (node (node (node (lf 10134610055) (lf 12685025453) (lf 117661972979858) (lf 3440943)) (node (lf 7674638256168252833928) (lf 1396146674501828646) (lf 1135028616360984732) (lf 3539303)) (node (lf 50029859676187) (lf 1532087) (lf 68727060930667) (lf 102264782405656)) (node (lf 88521223381137) (lf 129207314768011) (lf 16712114409) (lf 136353804124246))) (node (node (lf 2885902347) (lf 401449) (lf 1540282755446358086) (lf 3506491)) (node (lf 14161240211) (lf 3825541145) (lf 1612345848116297798) (lf 3375473)) (node (lf 120407060603019) (lf 1745097) (lf 139104396091565) (lf 1277980)) (node (lf 100616656707719) (lf 14027432077) (lf 139104597278908) (lf 138553901154406))) (node (node (lf 112711552966797) (lf 3557187603) (lf 117661972889752) (lf 3244363)) (node (lf 47832447000599) (lf 1414163272303001626) (lf 66527500754985) (lf 3424633)) (node (lf 8117414157133615939732) (lf 127008023044231) (lf 132506990739632) (lf 138549069316126)) (node (lf 15637749927) (lf 114363102478478) (lf 3293443) (lf 15637749927))) (node (node (lf 113810124972175) (lf 7852204085) (lf 120410617757850) (lf 3391835)) (node (lf 118207768879239) (lf 68723570860077) (lf 1925227) (lf 3539327)) (node (lf 10671579287) (lf 1663051) (lf 8389566517) (lf 128655343566906)) (node (lf 102815948431499) (lf 1080978823360118928) (lf 3473695) (lf 102815948431499))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd0a123c2470e19 0xdb41ef47cd86ea 0x1bd434b47cf87c6 0x17ee37a85fa8fa3) (w 0x1b8430f47d38c8e 0x1ebc26b87b48fab 0x1f6637a86468faf 0x2123edc7d30669)) (q (w 0xfc41ef47dd8096 0x193e2f6864e8fbf 0x192c36fc6e10dbd 0x1f8e19b85990fc3) (w 0xd0a3f2c12b0ef5 0x1bd430d47e788aa 0x1fae26b85968fd3 0x1fb62f786f30b8d))) (q (q (w 0x1bca3f7c6f50db9 0x1bd431b47f18dea 0x1a762f4869c8fe7 0x1fc436e47f5898a) (w 0x186a3fbc5c70fe3 0x1fe619b861b8fb2 0x11da3f7c7ef0c55 0x77c27e47fb8732)) (q (w 0x1ffe1d987cc8ffb 0x1bd435f480187c2 0xd0a402c6f31007 0xd0a403c3f107ea) (w 0x17b430148098722 0x182436d86b69017 0x6e4118480d8a5a 0x20461228336901f)))) (q (q (q (w 0x1bfa409c6fd0b8d 0x180e30185c70bda 0x205631086c50bfd 0x1d123fcc7f90461) (w 0xd141f0481785ee 0x1e5c25087a29033 0x207609581729037 0x1d52400c80107c5)) (q (w 0x8ca40fc7a3094a 0x208e3a6882183ee 0x189a412c1910e19 0xad414f46278dca) (w 0xdc426484fa904f 0x20a617c83308993 0xd0a34bc8030d2d 0xdb41b1880387de))) (q (q (w 0x20b640a81729057 0x1ffa417c5310ab9 0x1b6c32a48318856 0x1a26244833b0d12) (w 0x452419c5ef0dd1 0x1b143334835859a 0x19a634786688ccf 0x179c31746238c46)) (q (w 0x1bac37686488bcf 0x19f637a867c906f 0x18e231fc5eb0c7d 0x18fc34248398dda) (w 0x20ee2e687b68c7f 0x183c19d85e30cb1 0x20fe1ac83da907b 0x11f237cc6f90b8d))))) (q (q (q (q (w 0x1f9a420c491071a 0x17a431047e788a2 0x211632682351087 0x211e00480810f11) (w 0x1ba2424c4a70f2d 0x1bd4315484b8fd2 0x19d2426c6470c57 0x17f62fe86758dc2)) (q (w 0x1b1a338c6f50ce1 0x1bea427c5530bda 0x18862e386210d8a 0x17b43124851846a) (w 0x199242ac23510a7 0xad43cf46658cea 0x215e24883428f3f 0x1baa42cc2630549))) (q (q (w 0x17ac300485b8dda 0x1da415a87b48bd7 0x18d437386068c03 0x194c19d4635834a) (w 0x6942f1860e90bb 0x179436585708bc7 0x183e1cd847c8bcb 0x1d5242fc0bb08f5)) (q (w 0x20340d248618952 0x218e41c862c901b 0x19fa432c26305bd 0x19ce339867f8dda) (w 0x1e622ffc6670bfd 0x1ed2333c79d09d6 0x1f5431747998ba2 0xf6c02680848c5f)))) (q (q (q (w 0xe6c23b479d87c2 0x219e20687a48fab 0x21a617c82f70e91 0x171c19a87d90de5) (w 0x1d023ecc3090de7 0x130a435c77d05ee 0x1a5c2a9486d89ae 0xb1e31a82c690df)) (q (w 0x1d6231ac8610f2d 0x12bc3d84871895e 0x21d6249815c90e7 0x21de24c831902c5) (w 0x21e60ec81df0ac9 0x1bf243dc28904e5 0x180c0ba46fd8d1e 0xdd41bc85648c07))) (q (q (w 0xdd41d9840290fb 0x1b0a201c3e107c6 0x22062a9887f8bd2 0x220e02885190969) (w 0x166a442c3bd0a8d 0x1bd435448878aee 0x22261ae83e08d53 0x222e18081f705c1)) (q (w 0xcda443c6dd110d 0x211419b488d8486 0x1b32422c5c50486 0x1bd4364488f8dc2) (w 0x22462bb85b28deb 0x1e92449c1e1049d 0x211244ac7670372 0x20cc36448978372)))))) (q (q (q (q (q (w 0x1b742ce46c98b66 0x1e2425187a29067 0x226e37285d49133 0x22760d280010c0a) (w 0x1d7244fc1f103f2 0x1bb436548a18aee 0x228e37a86dc8d97 0x8da452c5630f65)) (q (w 0xad43e148a783ee 0x2286450875e9153 0x22ae119861b0669 0x22b62e2824305f2) (w 0x17562eb85d50001 0xf822ebc36d06c9 0x50c0044027804e 0xa8c3f7859c915f))) (q (q (w 0xf8c2eb83de9163 0x17bc31b88648baf 0x18722f7c3350c8e 0x18e631c86378dda) (w 0x1cba459c2630541 0x1e0a45ac2b3056a 0xfcc1a148b783ee 0x17b62f686409173)) (q (w 0x146a320c1b90989 0xf8a45dc04f00a2 0x13428d48bd8732 0xe643c448bf8096) (w 0xcda460c8491036 0x135c2ce48c3856a 0x231e2988514918b 0x1d522f4c5e90c99)))) (q (q (q (w 0xe64326c7890956 0x15d42dd48c9903e 0x17a62f486c29197 0x15d4361c2f10b7d) (w 0x218e431829e919b 0x15ca467c5310b75 0x123442b48d184c6 0x1e22469c47710af)) (q (w 0x10d42c748499092 0xccc42682a091ab 0x19b4372860491af 0x15d42df466d834a) (w 0x236e0a4847a91b3 0x18f446ec6c50d5d 0x170414885ba91bf 0x238e0fb850691c3))) (q (q (w 0x141c472c8df05c1 0x23a637686aa91cf 0x237c28248eb8c5a 0x10bc20f48df85c2) (w 0x23be1f983e091db 0x1ab2478c51d0b81 0x15b428186cd0dc2 0x23ce2f682dc8d9b)) (q (w 0x1aaa47ac4ed0ab9 0x142411986378c6e 0xf1c04188468d57 0x6e414f48f79132) (w 0x23ee28e855c91f3 0x11fa47ec4390b81 0x90c38948ff8732 0x17144624901848a))))) (q (q (q (q (w 0x11341b78362918b 0x240e28f855086c7 0xf8a34dc6e10d35 0x1241ef46e186b2) (w 0x241e2198342920b 0xf6a484c3bb06ea 0xed423d490b86a2 0x158c0f284fa921b)) (q (w 0xd6c22644fb8aba 0xd0c219847a921f 0x18be31782309223 0xdbc1a149138546) (w 0x9540d38252922b 0x956484847c84a7 0x98c18086c90ae1 0x10b421046c98b8a))) (q (q (w 0x154c34b84c2922f 0xe7c23f46978b8a 0x8cc42585b49233 0x212e2e281f70a3e) (w 0x189248dc8430465 0x226c3294625909e 0x2272329c33b0002 0x1302427c25904c2)) (q (w 0x171426b81b910de 0x226e0fb88de90df 0x170241ec83d0349 0x10d42dd48df85e2) (w 0x247e2158476923b 0x9140dc862f0549 0xf8a317c7b30ed2 0x2486040818500a2)))) (q (q (q (w 0x248e248839308f9 0x1132492c39907b5 0x213419b492786de 0x19c382484d8542) (w 0x2436486847e9253 0x24ae25480dd02e1 0x1fc62e387f10b35 0x19fc37b492d8aee)) (q (w 0x24c62e38467125f 0x24ce1bb836d09a1 0xe8a49ac2250b75 0x24de23d847700a2) (w 0x24e62e683090665 0x24ee28482db0ae5 0xd249ec51f0a05 0x15921b9c01d06e6))) (q (q (w 0x13542b2493f89d6 0xb0c19b859d0472 0x1abc36286829283 0x1a0e1c0850908ce) (w 0x1abe1a184170741 0x1e72362c3590899 0x24123cec3e10042 0x1914330490580a2)) (q (w 0x250e00083890bc2 0xe3c4a2c5370a25 0x11042fe8174928f 0x70427784cc9293) (w 0x25360ec81c69297 0x1bf62e386fd0cf1 0x1bda4a7c6f70b8d 0x1bae2e386eb0dda))))))) (q (q (q (q (q (q (w 0x196419d45af8b5e 0x1bde37485b08cb3 0x19e241bc8370b69 0x17b437f46798d1e) (w 0x254e2e382e312a3 0x1bfc319c6510c65 0xf6a328c5c70542 0xf8a4aac3df0046)) (q (w 0x255e487835b003e 0xd924acc6330549 0x1faa4adc3db12aa 0x3ac0b847f78fee) (w 0x201640285c692bb 0x13324afc4d7097d 0xcea4b0c4f30382 0xa41b046558caa))) (q (q (w 0x134a4b1c4cb099a 0x1ff4269496586ba 0x841f047fd8996 0xb8e09582e292cf) (w 0x13e24b4c38f12b5 0x4ac235496b83be 0x1134080846092db 0xcee32b833a8203)) (q (w 0x13a232bc39308ed 0x73e25f84c5039e 0x11fa342c68f0d09 0x25442e3496f8296) (w 0x25c607582a092a3 0xe820b1c06102c5 0x25ce28a851300a6 0x11a24a8c95105bd)))) (q (q (q (w 0x80a497c5c7125e 0xbae17589758432 0xcda4bbc4eb0ab9 0x23dc40f49798566) (w 0x1fae2e787ea91ef 0x1f6202fc05f10ed 0x177c00047d98b9a 0x17862f080008bbf)) (q (w 0x22ecc5d90001 0x177400045db8bb6 0x177630281a48003 0x692302c6070349) (w 0x182c0d246078c12 0x69630681a48c13 0x171a305c6ff0b8d 0x1bb42fc45c78df6))) (q (q (w 0x17d634785f48bf3 0x1842306c6e50d21 0x1b9430a46118dca 0x176637385d88c2b) (w 0x1b4a302c6e70c09 0x1b6c2ed468f8db6 0x181e36d86068bb7 0x232ac6db0ca9)) (q (w 0x1af430440018d7a 0x19be346866e8c13 0x177a345c68d0d15 0x1a3419d45df8d1a) (w 0x178632285e08677 0x20a2264c1df0991 0x12a44ae46458b9a 0x1a4602788828d1b))))) (q (q (q (q (w 0xcca00dc01b038d 0xf042b146bd85ee 0x1b6e3f686468da7 0x5ca372c38d12b5) (w 0xe922ffc3d30bfe 0x1b9e1f083db009a 0x15742b282210a89 0x16fc11285428ddb)) (q (w 0xbe42f483348df7 0x1bfe41b83348bd3 0xcda414c04b0409 0x1f842ce48778db6) (w 0x3440c247e1866e 0x147411c86fe9107 0x1bfe275855d0aca 0x257640985eb02e1))) (q (q (w 0xf824bdc6db0665 0x25f6026800306ca 0x26064ad897f874a 0x151a4c1c42f0b7d) (w 0x144c28d8985843a 0xcee19d86a4930f 0x19da4c4c53112e5 0x12bc21f850311ba)) (q (w 0x262e20683810692 0x14a629485271079 0x1bee2c386fb0b75 0x261a4c6c5870b75) (w 0x121c234498f8732 0xa442e04991823e 0x2656148858e9327 0x1132340c88f0d01)))) (q (q (q (w 0x108422649978046 0x266e26a855c9333 0x26762dd89950b81 0x24c24cfc3b50a25) (w 0x75c27249318702 0x125c24c834289cb 0x1aea4d1c5c11343 0x10cc48e49a58bc6)) (q (w 0x14aa4d3c99d123b 0x13b426549a98d6e 0x12b42b749ab86ae 0x26be25a84ca935b) (w 0x15724d8c3570995 0x157a4d9c37106da 0x13421bbc56306ee 0xedc1d149b586ae))) (q (q (w 0x165c272859a936f 0x15b4057841489cb 0xe4c28949b98ade 0xee404b49bb8a66) (w 0xec41d58502937b 0x27062f186a6937f 0x13320f5c03103d5 0x17024e1c4d306e2)) (q (w 0x266c25f49c585d2 0xdd41bc882e9337 0x27263238336938f 0x272e23e80bf083d) (w 0x159a4e6c2f90de5 0xd2421f49cf8a3a 0xb04124833093a3 0x16cc2c185810a52)))))) (q (q (q (q (q (w 0x13544e745818b6a 0x273e29e899c8b07 0x1c05f83a308f9 0xcca4e9c937083e) (w 0xd0a466c7f1119a 0x123c1a149d588b2 0xf044c249d78926 0x11f24c2c5130a36)) (q (w 0xa40e249d98ffe 0x277629e85ba93b7 0x276e26689db0995 0x277e29983f90ab9) (w 0x278620880e30889 0xd0a4f1c5330a25 0x113c1a149e589ea 0x13c10149e788a6))) (q (q (w 0x27a6289851b0a76 0x26c24f5c4f10995 0xdbc4b149b189e2 0x116c4ea49ed8996) (w 0x1f361dd87cc93ab 0xcca4e5c9cb08ed 0xbe419a49ef85f2 0x27ce12b82aa93e3)) (q (w 0x27d62c482cb0b49 0x16fa4a2c3931289 0x27e62c489f7861e 0x27ee49185371389) (w 0x27f637c888f0ad9 0x17024ffc4d50985 0x280e29c8a018632 0x144a502c217049d)))) (q (q (q (w 0x154a503c3b50966 0x12b428a45e98bd2 0x274620689d09413 0x92c2b346fd8dfa) (w 0x283628e85bc9417 0x283e1e083b708ed 0x252508c3bb0685 0x14fc2de4a1380b6)) (q (w 0x26141a089ca942b 0x10ac4e54a17931e 0xd0a50dc7fb1433 0xd642654a1d8a66) (w 0xf6c1b7895a943f 0x288e21587fa9443 0xd0a512c38d1395 0x8741014a27871e))) (q (q (w 0x15cc13d85849453 0x10bc3fd4a2b8ada 0x1bec1a14a2d8872 0x28961a08a248df7) (w 0x263642b898d0685 0x11f250bc399142d 0x96c2b74a2f93ae 0x14dc4ce457f8afe)) (q (w 0x28c602583de933b 0x288a519c39d0a36 0xe3c4f14a238866 0x28d619f849c93c7) (w 0x6d626f81b50981 0x5d22b4c5690541 0xdfc1ef4a3781d6 0x28ee1a284be9473))))) (q (q (q (q (w 0x241a51ec0210389 0xe741ef4a3f876a 0x1f7e1c787de9483 0x20fc521c3b70ab9) (w 0xf6a522c3ef09d6 0xfbc45c4a47871e 0x29261f9890a9173 0xd0a4b4c33d12d1)) (q (w 0x292e29889c7123a 0x1172526c1e10ac9 0x1bb2527c33d0682 0x18a41344a439486) (w 0x294e12b857294a3 0xe3425f84d50dd9 0x1bb61f083df068a 0x259252ac35d07c5))) (q (q (w 0xd7426849658386 0x10ac2104a578386 0x296e0ec84d094b3 0x297605f80b70d89) (w 0x1ff626583790ff9 0x27aa4e7c341139d 0xaac19249eb86a6 0x29860ec81c494bf)) (q (w 0x150a531c3bd0685 0x10342204a658682 0x29a6099818494cf 0x2522535c40d087d) (w 0x12d24a4c0dd081a 0xb82536c3db071e 0x271c373463f8c7e 0x16f2537c33d06de)))) (q (q (q (w 0x10d42d24a718782 0x29d648485ba94e7 0xb8253bc59f0b75 0xf042ae4a798bda) (w 0x29dc2ae4a7b8686 0x10ac49b4a778a7a 0x177c36b4a7d8686 0x2a0621a859094ff)) (q (w 0x2a0e1bc81e509f9 0x2a162ee861503f9 0x2002543c2c30ee1 0x2a26487835b0856) (w 0x1dc241bc83713e1 0x186c1194a8b8aee 0xaf418283328c37 0x8ec11f85dc951b))) (q (q (w 0x49409485de951f 0xbcc15d83329523 0x8ec11f81a49527 0x29860108a60952b) (w 0x14624d7c4eb135d 0xa142df4a97877a 0x2a6e01e89429533 0x11da54ec9bb1309)) (q (w 0x16fa54fc47d017e 0x19cc21f4aa1862e 0xedc1d0467388da 0x78c1b94aa38a2a) (w 0x1f82552c0970136 0x5923f0c24509ae 0x1702058c1610162 0x158a553c21f0442)))))))) (q (q (q (q (q (q (q (w 0x12940b94aa9843e 0xd4c1a14aab823e 0x115c3934aad9082 0x2472557c2b30c02) (w 0x6e41514ab18a3a 0x134a55ac6331567 0xdd45314ab7896a 0x1da255cc9250a26)) (q (w 0x2dc0044abb863e 0xc0444d4abd88f2 0xd6c03e83dc9137 0x266e34e899a957f) (w 0x12fc11c84d50ac1 0x210c34e88730466 0x13fc0fb888b0c7a 0x1f41f045618f5e))) (q (q (w 0x215c23d4ac186b6 0x41408480089587 0x1302563c635158b 0x255c55e4ac98d36) (w 0x255e40f864d0c6a 0xf8c484804908f1 0x255a55ec39b07b6 0xfcc1ed49579212)) (q (w 0xd0c1de8a329597 0x18d41ad83510012 0x28ce464864d0a26 0xef44428a490685) (w 0x146c10e8a33124a 0x107420b84b30a26 0x232440f864d0c6a 0x1fec4848924910b)))) (q (q (q (w 0x2b341a888d2959b 0x12cc5198ab8959f 0x2324567841d082e 0x28ce40f864d0c6a) (w 0x9ec567c6070cbd 0xdd41f04ad1870e 0x13540d788b095a7 0xae425a84cb09a6)) (q (w 0x114422787270f6a 0x1da40688acd0b8a 0x207c1ac8abd158e 0x22c632686350d8a) (w 0xd0c1c68957107d 0x22c425a84cb06f2 0xd643628acd157a 0x22c640f864d0c6a))) (q (q (w 0x2af4226895707b5 0x255e326881f0c6a 0x13542ce8ab50dc5 0x1b8e3da87af0b8a) (w 0x3444588ab30f5d 0x1da44f387b50572 0x1c9c2268abd158e 0x19344ab838d0fce)) (q (w 0x1eda55ac635103e 0x166c28e8577123a 0x18ac46e86dd0a06 0x1ec455a85c50c62) (w 0x279c3da82b906fe 0x113455e8ac70ed2 0x255c1c687e70e4e 0x193440f8acd10e6))))) (q (q (q (q (w 0x2ad645887af0c6a 0x231428e855d0f65 0x18ac46e86dd0a06 0x2ad43ff8ab30c62) (w 0x22c43d788730dc6 0xdfc0688acd0f62 0x1da44f387b50572 0x1c9c2268abd158e)) (q (w 0x19344ab838d0fce 0x142215cc635103e 0x1cfc0fb82f711ca 0xdfc3bd81170276) (w 0x10cc23b88db08f6 0x1ebc43987b1103e 0xae41ad80091162 0x1cfa371c64d0c6a))) (q (q (w 0x120424785b30602 0x11e4247873e918b 0x18d246dc117023a 0x137c33648e5889e) (w 0x12fc4dc81f304ba 0x1f4437a82e105be 0x1bc437483010bda 0x171424788c50e7e)) (q (w 0x108c40f846310c2 0x23943da87d50aee 0x1edc4b7877b11b6 0x21cc371839b11a6) (w 0x22c43d7881f0f62 0x193415c8351068a 0x207c51187550c6a 0x2a743fd448f8c9a)))) (q (q (q (w 0xd142b0466d871a 0x234c33687b10f6e 0x45c50788b10966 0xf7c03289d70e7e) (w 0x241400481490ef6 0x11fc1ad84770776 0xd442478343071a 0x18d440f864d0572)) (q (w 0x1ecc28f889a8ac3 0x240a4877b0ac2 0xeec4eb89050e7e 0xd6c23f8477022e) (w 0x19b443987b10f6e 0x123c1a1838d11a6 0x12cc31a82b906a2 0x22c43d7864d103e))) (q (q (w 0xae603c80088293 0x123e3f588a30ad9 0x187436588cb0ad9 0x1dea2b0c149080a) (w 0x7dc3b4866d863e 0x158411a82330372 0x2b422b0c2470f6e 0x15b40d981f903e2)) (q (w 0x8d4119893d0ae6 0x1afc42986a90dea 0x21cc2b089030d8e 0x12dc2598ab90f62) (w 0x101423183c70b8a 0xef41d383e500ca 0x11d41ed83750686 0x124004807d048e)))))) (q (q (q (q (q (w 0x207c20b8801083a 0x19340a48635088e 0x1b8e42982328ac3 0x154c28c86c703da) (w 0x134426984d5096a 0xef412385610f5e 0x241a1802100fa 0x19402483e506ea)) (q (w 0x171423a880107b6 0x207c20b841d0c9a 0x15860a48635088e 0x1bc640f88c908f9) (w 0x91c2e286250469 0xe341ed83f107ca 0x1ff426a81af13ce 0x200403284cb09a6))) (q (q (w 0x111c40f84170c9a 0x18962a481490c6a 0x158440f860f0c99 0x52420b89d88c1f) (w 0x1f562b08635103e 0x1ed43bd886f1575 0xe3435589e703ee 0x19343ea83db06fe)) (q (w 0x1ebc43987b1088e 0x207c0a484b50c4a 0x91c2b086f10c6a 0x178c16287e08fab) (w 0x123c2bc857b0cb2 0x7c439387b5031a 0xe3435587e713ce 0xfac1f683db06fe)))) (q (q (q (w 0x1c3412387d507ca 0x1714307800900fa 0x111c20e84050c9a 0x18943d788730f62) (w 0x207c0a48755096a 0x1942b086f10c6a 0x207c20b864d1002 0xb160a48635088e)) (q (w 0x25021f5c8fb0a05 0x1acc356864f0dbe 0x6344f387b50b8a 0x243ff8ac10e1a) (w 0x1f9c393841d0736 0x1ecc20b864d071a 0x207c0a48755058a 0x1ebc43983eb0c6a))) (q (q (w 0x12d41a189ab06f2 0x23241c687ff0f62 0x105c16287b306fe 0x52431a864d103e) (w 0xf6c5248802831b 0x111c16287b3031a 0x18d40a484170c9a 0x91c452418d903e)) (q (w 0x214c11a82478472 0xf040dc84c50d3e 0xd4403280790686 0xf6c1ef8009068a) (w 0x1ebc20b841d12aa 0x634237864d107e 0xb1631a881f0292 0xae21f5ca331109))))) (q (q (q (q (w 0x52420e864d00fa 0x215a1f6c635103e 0x634237864d1216 0x123e31a881f0292) (w 0x1dec0fb81911159 0x1941f6870d063e 0x21cc16287690f62 0x193441f87af07d6)) (q (w 0x207c0a4818d08de 0x1d5424787b70c6a 0x634237864d07be 0x632162c81f0292) (w 0x18d40a484170f9a 0xff20a4c2c5103e 0x215c434418d8766 0x235a162c89913ae))) (q (q (w 0x21321f5c5c50566 0x41c00443ed8566 0x11f42168a10891f 0x21ec2d2456188fe) (w 0x183e41883e08af3 0x2272312c5250b61 0x17141f646358416 0x19360a288ae87db)) (q (w 0x244234fc8990292 0x77c0e246ab921a 0xf7a378c4cb09a6 0x1f3641584fb076e) (w 0x18ac3eac263053d 0x171419b86470fc3 0x7dc11847eb8372 0x8c431c82e09007)))) (q (q (q (w 0x13542b287b28c73 0xbdc0ca8334903f 0x21865578768909b 0x8d430f85e70faa) (w 0xc843bd83230ed2 0x1c3412180651036 0x187e0a4889900fe 0xf943d988810d9d)) (q (w 0x98c52383ef0ae6 0x13541bc84b50686 0x134421584ad080a 0x1ebc1ac86f10d8a) (w 0x90c30f81af0372 0x22642e2807f0e1a 0xc843bd83230ed2 0x206c0a48103000a))) (q (q (w 0x1f343eb87b28c3f 0x114422b87e70986 0x64c32387270fa2 0x142e287eb0662) (w 0x1b3e1a282f70372 0x26c1db822700c5 0x1c341fb856307be 0x8e412282430f66)) (q (w 0x113449388610d9e 0x4cc05f87af0e7e 0x40c30f818514ba 0x1da440d8899000e) (w 0x524190877b0646 0x2b04482800880c7 0x1ecc386861f87ee 0x22367c2450486))))))) (q (q (q (q (q (q (w 0x1f461f0890506b6 0x1faa437c42b121d 0x1cfc0ca887b90c2 0xd0c4378009026a) (w 0x1da430f870d07de 0x1b3c190877b0646 0x5240c287d106ea 0x206c44c806311ee)) (q (w 0x1fac0c987268c3f 0x1a5c3eb886108ae 0x248409a83450e7e 0xf9436783210ef6) (w 0x18c47b81850fa2 0x6e425b881b1132 0x1ecc0a483230ed2 0xd643d7461f8c3e))) (q (q (w 0x2a2400489210c3e 0x23dc40d88990292 0x206c224861f80c6 0x1b3e1fb870c8d2f) (w 0x1f4612282430f66 0xcdc3d981970d9d 0x23a4360864f0aa6 0x12b426a85090d66)) (q (w 0x6e43d786f109a2 0x7dc3e88913035e 0xf941bf839d0f62 0xacc34b83e107c6) (w 0x41c07d80090e4e 0x18c47b861f01a2 0xc8c19087690ef6 0x5242e288991036)))) (q (q (q (w 0x240418a5480c7 0xe642b081450286 0x19342b0461f8292 0x18c0a4835d07aa) (w 0x3e4079800887ab 0x15841cd83d7030a 0x2ada34bc0630292 0x1ebc499861f07aa)) (q (w 0xf560d780630372 0x1da230fc3230291 0xd0a1eac61f07aa 0xd4c1e086c18836) (w 0x249428c847d08fe 0x7b40fb87b10732 0x1edc4e188568fd7 0xbc417c84ad02be))) (q (q (w 0x2d413182dd0ae6 0x1422440c063080a 0xf643d884d3095a 0x220423f837f0732) (w 0x1b2c323884d0e7e 0x18743f4883911d2 0xc843bd87eb0466 0x20c38688470486)) (q (w 0x5242e2806500fe 0x1ebc0d783c700c6 0xf5430f87690372 0x64c13183ea87b3) (w 0x2b0c4eb873f10d2 0x3cc05d872708f6 0xd4c1cd877b0012 0xf7c19080d106ba))))) (q (q (q (q (w 0x5241ec818507c2 0x1da40dc87af00c6 0x222205dc3d50c3e 0xf5405d864d0106) (w 0x18c0a481b90f5e 0x207a05dc61f0ed2 0x8c42618239048a 0xb8431e88430d3a)) (q (w 0xe641a287b103ee 0x45c05d895507c2 0x1dec09b873f05ee 0x20c44487af028e) (w 0xf560a480630c9a 0x1ec21ecc5c50bdd 0xd0c31c81f71446 0x65438683f107ea))) (q (q (w 0xbdc1ea87d107b2 0x51c09b877b0e7e 0x1da40318149022e 0x1a5a0a3c0bb0c3e) (w 0x1804159872708b6 0xf560a3861f0ed2 0x8d415180651105 0x33a1f5c7e90c56)) (q (w 0xa4c0c2800901f2 0xe6c1eb80b50862 0x11ec23e815f0b7e 0xbdc3db873f092a) (w 0x191c198864505e2 0x17143e883d507d6 0x187c3b480630292 0x2721eac1470176)))) (q (q (q (w 0x150c0418033049a 0xd0c06781ad00c2 0x10c414982270012 0x17041cc839b016a) (w 0x11f40af81610b7e 0x1cfc420849508f6 0x191417882f70f6e 0x18c0a485c50662)) (q (w 0x22030c3d5028e 0xf7c07c80f30736 0x3e60318149030a 0x27541c6849308f9) (w 0x1fc386884d0e7e 0x1804159872701f2 0x18c0a485c500c2 0xf540a3861f0ed2))) (q (q (w 0x19407c872680c3 0x1fa41f582350566 0x1da40a480610c8e 0xf540a380bb0c3e) (w 0xf8407c837280c3 0x159403f809d03d2 0x91412187b30e1a 0x5241ea80610472)) (q (w 0x524190877b028e 0x2ee49386aa80c3 0x1dc00480f9883a 0x5240c1884900f6) (w 0x101425688d0828f 0x1aba1b9c47f0a36 0x8c22684d106f2 0xdcc0268393010e)))))) (q (q (q (q (q (w 0x8cc0f681f70f62 0x191c3d787e90dea 0x211419b8897035e 0x21242e282b3032e) (w 0xc843bd83230ed2 0x90c0a4818300ca 0x1eba1eac1470e1a 0x15cc0dc84ad09a6)) (q (w 0xf5e0a486f507d6 0xb141f5c8d90f6d 0xcc4322859b05e2 0x98c1eb86470dba) (w 0x101443084570f6a 0x8c3f3844d067a 0x1da442485c50042 0x60c190877b0646))) (q (q (w 0x51c38682430292 0x18c03083d50e4e 0xf5e22a89d68307 0x21242e2884d0e7e) (w 0x90c0a483210ef6 0xdcc0fb87b08987 0x1fa437a82330bdf 0x12c23e84c30c8e)) (q (w 0x1c9c0c18087009a 0x51c386824307aa 0xc8c3b4806300ca 0x524190877b00c2) (w 0xbe429887b6828f 0xdcc0f682dd0c5e 0x12bc3d8839f0a26 0x15cc25686f10f5e)))) (q (q (q (w 0xa8431688390d96 0x1dec202844b04c6 0x40c00480d10642 0x3ec39382b3020e) (w 0x52419187691092 0x1ebc1ab86f08307 0x142416e84af058a 0x18c431688dd1072)) (q (w 0x212425a82630542 0x1ec40fb83230ed2 0xe7c0a483210ef6 0x60c23f847b06fe) (w 0x40c39380090566 0x614068810701f6 0x1da44248063028e 0x51e0a480610646))) (q (q (w 0x6e4131886305bd 0x11341af88610f5e 0x134a0c1c7691092 0x6bc0dc87af06be) (w 0xa84430829e8543 0x179c4478573095a 0x101413182df0c76 0x5fc39f82f70306)) (q (w 0x51c08b81370d3e 0xc8c19087690ef6 0x18442480630292 0x18e1e0854680c3) (w 0x51e28d8a290a25 0xfb20bfc6370a0d 0xd6426941838486 0xf7c1b6856086e7))))) (q (q (q (q (w 0xd6437843d587c6 0x112e202857287db 0x2272261ca590899 0x108230fc1bb0366) (w 0x18be487886f000a 0x18231bc37f07b9 0x21ec3bd463982f6 0x52419183210ed2)) (q (w 0x18ee1228061030e 0x8c234bc6150bb9 0x9144bc469f90a6 0x1fae1ce84b48d57) (w 0x41c37881030012 0x1b841ac81490646 0x1b1240fc63b0f5e 0x1b841f0881f1062))) (q (q (w 0x18ee31d87af06b2 0xd64370860f0d89 0x10ac22388008c1f 0x7dc11c87f8903f) (w 0x1c9c3d885630566 0xf7c22b838f076e 0x17141a1882b0f9a 0x18ec3d98061030e)) (q (w 0x6e4190877b1512 0xc8c3b4860f0f5e 0x52440f8927089a 0x1f360dc87e08c77) (w 0xbc417c85bf0f6d 0x22d43e686470666 0x10cc228844f086a 0x1840c385c50c76)))) (q (q (q (w 0xc843bd83230ed2 0x5ec0a4860f0f5e 0xf520bdc14900c2 0x200c3d8463b8736) (w 0x191c0dc89bb0fd2 0x1bfc4f887af0966 0x158c2bb87b50472 0x1edc39f83c10d92)) (q (w 0x215c16289d70686 0x226403081870b8a 0x1dec24083230ed2 0x17ba37fc1490642) (w 0x1fa437a823103da 0x1da403081791132 0x21822f7c1490646 0x1eba3e6c1490646))) (q (q (w 0x6bc0dc84ad099a 0x1bd42f787e18ae6 0x8e43e683370c8e 0x98c37f83790aca) (w 0x105c12a87b30ef6 0x171423e847f080a 0x5e41908899030e 0x5ec191876900c2)) (q (w 0x1f8414f42558292 0xcdc323862b0dea 0x1840c385c50f9a 0x1da4190877b04c6) (w 0xfaa37fc1490646 0xb742b889f105e2 0x1fa441c86cb0c8e 0xa840fb82310c3a))))))))) (q (q (q (q (q (q (q (q (w 0xe4c00484b50f62 0x1bfc1bc8343072a 0x105c20281870b8a 0xc843bd826308de) (w 0x226403081790176 0xa860a483230ed2 0xfae14f822905b9 0xccc323862b0fe6)) (q (w 0x1c9c39f82b305ee 0x90c386819d0336 0x17143bd82630542 0xc8c3b48321030e) (w 0x9540cec14900c2 0x6e4258425582f6 0x17bc425860d0ae6 0xf2c1f3885d0dea))) (q (q (w 0x17a4364857d0c8e 0x1edc19a873f074e 0x215c16289d70686 0x11f426a83790902) (w 0x1e240ce86ff04c6 0x105c12a82450ef6 0x5e43b480bb080a 0x5242e283230642)) (q (w 0x5ec44c8061030e 0x3e60a180f88177 0x5ec44c81490176 0x134a05dc1490c72) (w 0xd0a0a1c0210046 0x90c4f8417b86f2 0x5240be80ba833b 0x125423e40bb80c2)))) (q (q (q (w 0x10b420f4255826e 0xb164b782a188fa 0x206c42488c107a9 0x148c44e43cb8176) (w 0x96601c80ab04b2 0x1aac237c3230ed1 0x1840c381490b8a 0x1aa447885068ae3)) (q (w 0x1ec40fb85710c8e 0x954393837f0732 0x1cfc3db8199092a 0x1840a482f705f2) (w 0xbc405d881b1092 0xa86150847e8ae3 0xf622bec3e51471 0x1943d883cb022e))) (q (q (w 0x1fa4118823503ee 0x61c12283350c8e 0xf662e2857100c2 0xb7417082590a0d) (w 0x1fa43f986a90466 0x191c0db81b103ee 0xcd41ec837f0f62 0x5f40bc83d50796)) (q (w 0x61c0a485c50ed2 0x2ec40d884900c2 0x5241918571048a 0x964190877a84b3) (w 0xf663d982598292 0x157a2b8c1b90f5d 0x147411c879f0cce 0x141c19a8333095e))))) (q (q (q (q (w 0x1fcc46e86470a12 0x98c0c382dd0c7a 0x14fc05a81628bd3 0x16fc23d85c111da) (w 0x1e8439d819b092a 0x17a417882f905ee 0x17a61aa88ee82c7 0xe6c3cd81f702c5)) (q (w 0xf541e5837f071a 0xf6412c85c50eca 0x1dec0be83231092 0x52403081790642) (w 0x158a0b1c0bb1036 0xcd428e82390fa2 0x1fcc46e86470a0e 0x61c2e282dd0c7a))) (q (q (w 0x21241ec83d506fe 0x5f41e587b103ee 0x98c40d806102f2 0x1da405d83210ef6) (w 0x2b0a05dc1490646 0x5e619f848d1306 0x1c9c38680df0305 0xbdc39f81990336)) (q (w 0x58c3b482630176 0x52419183210ef6 0x1332030c061030e 0x12bc28240bb89d6) (w 0x58e43e8a1c8293 0xd920bec4af0f4d 0xdbc1b2418386e2 0xd96257856e84b3)))) (q (q (q (w 0x146a1e5c4f50ab9 0x1c0a1ecc515076e 0x1c222e2c06900ea 0x17162e2874f00ce) (w 0x1da22f7c0750c05 0x3ac220461d8ae2 0x1d3c08e87388c73 0x47439f463d8eea)) (q (w 0x1aa629a85148ccf 0xbe4364c8f30c15 0x11c623889168dff 0x17042de84390b1d) (w 0x15941de85448e13 0x270c1b0473b8abe 0x1e7e1a284d28f37 0x14523d0c8fd0b1d))) (q (q (w 0x1e842c647cd8a72 0x1e86298855e8b1b 0x1daa3f0c0230985 0xf042a147f3895e) (w 0x19c633888868a87 0x16fa3fcc51f0eb1 0x12722a1c5bd0a86 0x10e44d083bb10ae)) (q (w 0x16941bc896a8873 0x4fc23e449d9502 0x100240dc39f1007 0xff21ffc3ff067a) (w 0x135c2a744018682 0x6b2418c2451057 0x211e1258845849a 0x21262988993119d)))))) (q (q (q (q (q (w 0x10e62de84390b81 0x532425c4eb0abd 0xc3c2de486380a2 0x13dc526487b8b12) (w 0x220e29885bc9103 0x11aa442c5890b75 0xfec1a148878702 0x22660a0847a912f)) (q (w 0x13f244dc4910b75 0x79e2d181e706f2 0xf7a27ec1f70a09 0x1fd42e348a38732) (w 0x10d40b147f5895e 0x1cea0b1c73b0b4a 0xc8c3a6473b89ee 0x20943aa48a5863e))) (q (q (w 0x22b629b85c0904b 0x1d8a457c3b3152d 0x162c1a148b180ea 0x11c605f84708b17) (w 0x25b2460c5cd13e1 0x172c48148c5894a 0x232e1f983ca9193 0x18e2448c5c91121)) (q (w 0x128453346398952 0x235e252899091a3 0x274240ec4a51039 0x12a44f048db8946) (w 0x23be1ba8a6e91cb 0x28da478c5c91519 0x173c41844a98952 0x1bf625186fc9063)))) (q (q (q (w 0x1fda39dc1a70e75 0x172449647f78b9e 0x1a0e251868291e7 0x19ca372c33d0dc9) (w 0x12944a446738942 0x23ee2508a6a91ef 0x1aaa0cec5cd0339 0x128c49846ab8ba6)) (q (w 0x240e2e689cc91fb 0x262a37fc5cd0dfd 0x12444fd490b894e 0x244e00f89969223) (w 0x245e00180050299 0x1302338c67111f5 0xe641ea4921895e 0x24c61d983a0925b))) (q (q (w 0xf7c1a2837f0ce5 0x1efc26b87ca8ce7 0x144c02982029267 0x270427349418a2a) (w 0xa4614885a49293 0xfa638683e90f11 0x255e28a83d90a8d 0x25ae3dc84d70f85)) (q (w 0x175a3cdc79b09a5 0x1e5a1cec003073a 0x14224b6c7a311a2 0xdf401a496f8702) (w 0x14fc2c68a1486fb 0x190e304864292f3 0x11f24c1c4d70b31 0xdbc483498b8282))))) (q (q (q (q (w 0x29942c74991889a 0x11fa2c7c5430e12 0x1bac448499386fe 0xd243a746eb8b92) (w 0x26e654085a4932f 0x273616582cf0359 0x2746409866907a5 0x16fa42ac1b910a9)) (q (w 0x6e43b14935926a 0x47439e49d98f16 0x7dc0bf88208e7b 0x278627589da82ff) (w 0x1e8a473c1f711cd 0x1cf24f8c7890702 0x23ac14f473d8256 0x98c25781b909fa))) (q (q (w 0xeb4213833a91d7 0x15bc1b481d509d2 0x130426285090ae6 0x12bc0fb88eb0462) (w 0x18c446e869d1086 0x98c14f862d0d96 0x36c391433b8372 0x7dc3b6462d81d6)) (q (w 0x3743bb46318ec2 0x1d92391c71f0e9a 0x18b6316871d01ba 0x1d960dc80db0e51) (w 0x1dde11988151039 0x188e1198623079d 0x1dda475c37f0a0d 0x1a7c305477780ce)))) (q (q (q (w 0x1dc40dc87bc8d3f 0x283e1fb856493f7 0xa8a2ffc4ab0bfd 0xec31a4a1181d6) (w 0x1f3250ec2350462 0x91419a47cd8402 0x98613082a49453 0x1e62519c3c30a8d)) (q (w 0x1e2251bc83b0b12 0x17424d4a4d80ea 0x25b252ac15f02b6 0x6e43dc4a658cf2) (w 0x299e11a88210eda 0x26c04b81e304a1 0x21de15a887684a3 0x11aa535c34907a1))) (q (q (w 0x88404d463f8c7e 0x17342da4a6f844e 0x1dde0fb8776951b 0x7f2295c6b90a55) (w 0x2a5e11882350076 0x8c411980110379 0x153c2ca85b0953b 0x17743088a9c8b2b)) (q (w 0x222603e88888c23 0x141251cc0651471 0xe6454f4a9d91ba 0x2ace0a1879a955f) (w 0xf7a55ac39912a9 0x175255bc0790736 0x13ac2d24ab9824e 0x26a630389a89577))))))) (q (q (q (q (q (q (w 0x1332563c50f07bd 0x29e43054acd89aa 0x14cc1c9851894f3 0x2b5607385d495a3) (w 0x161256bc4ef0f41 0x1a542584585884e 0x2b6e2ba88ce95b3 0x13a256ec26312a1)) (q (w 0x2b7e26084c506d2 0x158c43e83c10685 0xadc0d8829e95c3 0x8dc0b782a4856f) (w 0x2ae60918ab895c7 0x38456a4ae58bba 0x1b260fb86c895ab 0x15ca573c5871171))) (q (q (w 0x12c42c2c56f0b0a 0x17742f1860d0db2 0x12c42bd856e95d3 0x177a575c693034a) (w 0x8c2576c06f00d6 0xdac2734aef83de 0x83c10985510a9e 0x2bc6298856289cf)) (q (w 0x2b82579c62d0ea1 0x20541194ae18866 0x22fc02783d4902b 0x88428c4af58a36) (w 0x15044f24af7842e 0x225a2a0c5630aca 0x15062a0889787f2 0x240a4f2c1f705b9)))) (q (q (q (w 0x9144814af980c2 0xa3414585bc95f7 0x2bfe257857295fb 0x2c0624082f10b85) (w 0x23d2581c1af0555 0x18437948f587f6 0x26964d2852e960b 0x10e2583c3ad0a5d)) (q (w 0xdbc2684b0986ea 0x99c36c85849617 0x150e2c48542961b 0x1422587c8f51345) (w 0x2c46257894f11d2 0x178c589c6a715bd 0x2c5e03a881c962b 0x238a58ccaed1529))) (q (q (w 0x23bc4bf48e38702 0x2c6e51c850692ff 0x8ca0b1c1630abd 0xad439a4b1d80d2) (w 0x2c8612188c2963f 0x4c2591c4ef141d 0xf72098c5db0bee 0x190c18545f7868a)) (q (w 0x14ee29d85188617 0x212a321c2af0bb9 0x2a42592c225043e 0x9342b24b2780de) (w 0x1d2a594c3f709ee 0x2a1c38e48b19162 0x37c38d471d916a 0x5d2543c43b0c5a))))) (q (q (q (q (w 0x9143794b2b80ea 0x289e51385128de7 0x250a402c8050aa5 0x6e44284b2d8756) (w 0x2cbe0ec89da90a3 0x2cc60dc83490fe9 0x2cce38a82b50e09 0x143e029850f136d)) (q (w 0xff24dbc24d15ad 0x175435a4b358776 0x2ce6095895c966f 0x29e42f5822b1039) (w 0x4ac17c88131206 0x1d2c15a897a9207 0x3ac3b3497b8eba 0x16c0b047958f2a))) (q (q (w 0xc002814e9677 0x2cfe02e815c967b 0x45259dc3191675 0x90c3bb4b418196) (w 0x32c18b815e9687 0x22de45b87c2968b 0x3c25a3c35f09a1 0x91443b40f18be2)) (q (w 0x93459145f18ba2 0x240e2e689029647 0x1e7a379c5d30de5 0x147c3c7479f895a) (w 0x24240ae4b498f1a 0x2c7e58f87469697 0x2d363b182b50f21 0x15ca5a7c4950b81)))) (q (q (q (w 0x26a5a8c263081a 0x6a5a9c23900ca 0x88c0ae401b83ba 0x4bc2ef41dd863a) (w 0x1941ee4223825a 0xb8e0fb82e296ab 0x1034468816908d1 0x4a41c2846c96af)) (q (w 0x79410b81ac96b3 0x2d760dc892096b7 0x2d7e3c081f70f81 0x2d863c2881d0ebd) (w 0x23da0c4c1890e7d 0x2d243c948f780ce 0x2d8e1cc81469693 0x2d962f7863d12b9))) (q (q (w 0xe725b3c5311281 0x2d843d64b69917e 0x1e1409587ac96c3 0x2db609f847896d7) (w 0x1f125b7c3590ff9 0x20ca5b8c78503ee 0xdbc23048338fda 0x135c4194461889a)) (q (w 0x2dd601481c696e7 0x8ca402c4d71009 0x26144e5482d905a 0xdf25bbc3410726) (w 0x89c51941e983d2 0x28ce14a8a8686fb 0x2d62535c4a714d5 0x174c40844a5894a)))))) (q (q (q (q (q (w 0x20ae2e7882a9023 0x139a4bcc1ab12f1 0x12ac2f741a38346 0x129e2538b308957) (w 0x2d5a273c4a313a1 0x228c37644a18942 0x16062e985808bdf 0x2c82251c4a3110d)) (q (w 0x172433846ed8ba2 0x19c62e888768b93 0x2dda2a0c24b0a81 0xcfc20048779376) (w 0x221e10e81ac8803 0x1d0a4e8c2170409 0x147c3d84a878242 0x1c9c47b870c9643))) (q (q (w 0x265e4cb875691ef 0x1e92598c22512ad 0x29425abc7410242 0x6243aa4a518002) (w 0x19741a741898e1a 0x208e411875896b3 0x8c2506ca0d1055 0x1e41ce4b77848a)) (q (w 0x2de609f8a2e873b 0x2dee1a888410685 0x452520c0791481 0x6b25bec0c5033e) (w 0x2cec0af8b7f862e 0x31401880331342 0x2e060cf815a9677 0x25a5c1c49508f5)))) (q (q (q (w 0x1b6c4464b858066 0x22360298a308db7 0xd8a518c40d15fd 0x8644bc4aff94b2) (w 0x23325c3cb67118e 0x2d9a466c7ed0c8e 0x2a625c4c8c70432 0x8e44604a998512)) (q (w 0x2e3645c83da9717 0x2e3e02880490bad 0xf82520c3f71481 0xfdc55b4b9187ee) (w 0xe642b08924956f 0x51c1ae84b29727 0x2e560018399117a 0x158c28c8af70405))) (q (q (w 0x1f8600287e0972f 0xb125ccc04d07c1 0x272a162c0070296 0x274a5cdc341076e) (w 0x1b8c3684b9d8856 0xb161cd82c48da3 0x209a371ca3315e5 0x96c4134af38372)) (q (w 0x2e860408184973f 0x2bce3b78af30f75 0x1d825d1c0030749 0x222e3b687351116) (w 0x1cea5d2c4eb13d9 0x278427584cd03b2 0x2e9e19087808e77 0x144a5d4c35d1179))))) (q (q (q (q (w 0x23f43ac4bab877a 0x11a25d6c7530e9e 0x1c62234c0610256 0x65c3864719831e) (w 0x2e2c2b141978e4e 0x6e431082369717 0xeec369462180c2 0x2ebe1da8af70da7)) (q (w 0x1c623fcc7f90eb5 0x2c843d947198316 0x48417b863e9643 0x1ec439f89f103ee) (w 0x62c3aa463f80c2 0x14c41bb4bb18e7e 0x28d619e8a349767 0x1cca5dac2450661))) (q (q (w 0x1c6638c871b0326 0x1c125dbc0750c41 0x1d5a5dcc70f0372 0x1dba3b2c1b90eca) (w 0x1d6a5ddc7bb0372 0x2ede3dd876f176e 0x13ea497c061125d 0x157227dc5310872)) (q (w 0x1840b84bbd89ee 0x5d6030817482e3 0x5ca21fc061087d 0x1840bb417380c2) (w 0x11ae030846a82ef 0x110a233c06108cd 0x184222444380c2 0x11060308440888b)))) (q (q (q (w 0xf3a236c06108d9 0x1841e843cf80c2 0xf4e03083d287a3 0x1f62301c0610c05) (w 0x18447947d980c2 0x1946030865091e7 0x1fc23f6c0610fd9 0x18430547f180c2)) (q (w 0x1be603086f88c17 0x204a4a7c061129d 0x1842e3481380c2 0x254e03089528b8f) (w 0x1bfa4aec06112b9 0x1843fa46ff80c2 0x27f603089fc8feb 0x188a3fbc0610fed))) (q (q (w 0x1842d7462380c2 0x1bae03086ea8b5f 0x19c24a8c06112a1 0x184364467180c2) (w 0x2bee0308afa8d93 0x1a7a588c0611621 0x1844bd469f80c2 0x2146030885092f7)) (q (w 0x240a53cc06114f1 0x1842f8490380c2 0x1bce03086f28be3 0x20b256ec06115b9) (w 0x1845b9482d80c2 0x20ce030883296e7 0x1b6a5b2c06116c9 0x18440246db80c2)))))))) (q (q (q (q (q (q (q (w 0x2ce60308b38900b 0x2332595c0611655 0x14fc540406180c2 0x204a466c84b1576) (w 0x19e42214bbf8d0a 0x18b4371874a9783 0x1b8e2fe84448c5b 0x2f0e41f83f113cd)) (q (w 0x5723f0c01f0fc1 0x7dc3114bc580ae 0x1f4c0b946238702 0xf82426c11d109a) (w 0x4740b94bc780f2 0x205640a81749793 0x194e21280ad0ca5 0x18d25e5c1cd0461))) (q (q (w 0x29401f8015039a 0x5d40b982350466 0x18d613e880b10a6 0x2aa25e6c41d0d89) (w 0xb340f54bcf8a7e 0x24fa0f5c1c109de 0x212a5e8c9770442 0x75c4a44bd38a6a)) (q (w 0x18465e586109293 0xcd2303c2bf0c0d 0x18d632783370c6a 0x34c08680a302e1) (w 0xabc17983308147 0x7bc0fa85df034a 0x8d411981b1036e 0x27a5eac64f10a6)))) (q (q (q (w 0x55c04b4bd79212 0x246048816482af 0x5dc5ecc80b0c15 0x193c374858097b7) (w 0x173417c860b0fda 0x2f7642d894e8b03 0x1740ae8111013d 0x15c09a815c97bf)) (q (w 0x2f8e29b851897c3 0x2f8a5f2c1f712a5 0x29cc1a14be3871e 0x13cc26689eb03b6) (w 0xdd41b7892494e7 0x15cc340846c97cf 0x29ac33288da8d03 0x2fa61bf846c8ccb))) (q (q (w 0x2632497c40d125d 0x11b25f5c3fb07f2 0xa2c2df4bed881a 0x2fc625787c297df) (w 0x14ba5f9c4b513d9 0xed41d04b37966e 0x1ec43bb875497eb 0x1eca3bbc8250e1a)) (q (w 0xcec3b44bf78ba6 0x285219dc7af0f62 0x167c27b824f179e 0x22e429e85630aba) (w 0x2fdc227883b13ce 0x16f418981ac942b 0x1e625fcc83b10f6 0x13dc5fc4a15942a))))) (q (q (q (q (w 0xd0c4bb896897f7 0x26024b4c8cb1172 0x24fc2b2853d09ea 0x6b24c0caf10ac6) (w 0x2ff641d8bcf0516 0x1ec40fb81490f5d 0x2f3c0d641498ef6 0x2ffe41d85c111c2)) (q (w 0x1e02600c0650c6d 0x18b40ba4c0384c6 0xc7c40588250eaa 0x140c3bd86b30642) (w 0x27ac3d784af02fe 0x21f411c8a15096a 0x1941bc855d0a3a 0xdfc19f8bf71002))) (q (q (w 0xdbc1ba89250f62 0x2ff2602c79908b6 0x23ba440c7991102 0xdbc5fb8b8d180a) (w 0x1dea602c83b067e 0x14741bf82e911ce 0x45c2df82f1123a 0x20ec42b842b1586)) (q (w 0xe341a187b1086a 0x234a174c399180a 0x301450a88571432 0x2aea174c2e91076) (w 0x14f41a184351126 0x256c4c0897717a2 0x2854602879905d2 0x1f543b449819076)))) (q (q (q (w 0x20ec4fc82cb0ef6 0x2c942e14a19855a 0x18cc50c81ad0a7e 0x133447d81af0cf6) (w 0x26bc1a284b514e6 0x28543cb84eb1576 0x292c48482e90f46 0x22e421a883b07de)) (q (w 0x20ec29f891c935f 0x29ce00b8a7e9433 0x23ec515812d025e 0x19d444782e111a2) (w 0x7dc35986ad0bda 0x20ec2d3877b0292 0x1ec42578797081a 0x17f422041498f5e))) (q (q (w 0x29fe47081ac8bfb 0x20ec2d284f70aaa 0x209447b8754980f 0xbc43cb81490642) (w 0x6b40f0855f0a3a 0x168c2df85930516 0xba43d18a19180e 0xfbc4ea8a4b1212)) (q (w 0x26bc45c84350846 0x1e6441d8a151302 0x292c5fb414997ee 0x168e0a4883b071e) (w 0x23de4be8a770749 0x23ec51580d714e5 0x103433a888f11a2 0x1ab4558850281af)))))) (q (q (q (q (q (w 0x1c9c01b84af01ae 0xfbc2118459074a 0xdfc41d85a70ffe 0x1e5c5fb87990ba2) (w 0x1ebc17487a3142a 0x23dc2d187b10292 0x1e645fb8a3f0b46 0xba46028a151076)) (q (w 0x22042df40d78292 0x14f41a184351576 0x2fdc4d78977147e 0x524602883b0f32) (w 0x279454340d781ae 0x45c47341498f4e 0x18b2174c51d08f6 0xde440089f500fe))) (q (q (w 0x10fc220845f068a 0x25fa1d2c4050856 0x1ab433a83a505d2 0x1e5c510837f0a06) (w 0x14f428e89d513ce 0x12bc17889f90ef6 0x2aec3d785310f62 0x6b451b85bf1102)) (q (w 0x2ca441d8bff0a7e 0xba63cc80d717ee 0xe9606b83f717ed 0x5fc3bd826d05dd) (w 0x19403e88290012 0x20045e3837f08e6 0x1ec41b788ef171a 0x14f429885b90686)))) (q (q (q (w 0x6b411c883b0a3a 0x1e6459484330a82 0x35c1d282e915c2 0x1fc52f417f97ee) (w 0xf6c1ef844916ea 0x16f451f82851442 0x232c4bb8afd10f6 0x15040d68a3702fe)) (q (w 0x1e645fb8b290866 0xe9417480d71076 0x9645d18a2081af 0x1e220bfc6e713ce) (w 0x266c33b426d81ae 0xd2448588db0a3a 0x7dc4b742e9895e 0x9b425f869911d2))) (q (q (w 0x99c34043a5895e 0x7cc59b44238826 0x2c04251447383f6 0x17b434285a385c2) (w 0x11cc4b786b30d62 0x16e61c085a70846 0x1a0c44784290ad9 0x21744b784090d5a)) (q (w 0x4bc09685d508e6 0xe941a3834b0b72 0x2fdc2a4883b0b4e 0x1b321a5c4af04da) (w 0x223c2328a2b0852 0x168a1d2c5030d5a 0x108a0fdc12f03f6 0xe94233412d825a))))) (q (q (q (q (w 0x1b6432c840908da 0xd1c0fd812d0bc2 0x1a1426084bf0032 0x1ab435885ed0d36) (w 0x167c1a585030d66 0xe9c29e855d09aa 0x12bc174879713ce 0x164c5fb883b0b4e)) (q (w 0x1e8c13683810f32 0x6b44fa833a825b 0x169429f82ad03c2 0x15242c9855d0aca) (w 0x7ee41d879917ee 0xba642b8a7714f9 0x114c4e985b703f5 0xcf419f83790796))) (q (q (w 0x20ec3d8812d05d2 0x1ebc5fb879901ae 0x14c45038a76825b 0x1e6441d812d1496) (w 0x167c5fc412d97ee 0x20ec298882f177a 0x2fea0fdcbf70f32 0x2fdc3cc855d0b3e)) (q (w 0x9b448587a28677 0x1c6459543478f2e 0x16fc33d84951016 0x1d543168bfd0886) (w 0xc7c2d2832103c2 0x20ec1368bf70f32 0x16dc4e9434b8f2e 0xcfc43e83790696)))) (q (q (q (w 0x1e5c1a4834705d2 0x147429e89d513ce 0x1dec0fd87b10676 0x35c41d87af025a) (w 0x4b61368bf70f32 0x20bc29e89e717e5 0x20ec09684eb12ee 0x4b65fb879901ae)) (q (w 0x7ee13680690e19 0x1dda172c2e50871 0x10e419182eb0a32 0x1e8c06b818d1076) (w 0x1c05e80c11586 0xb943bd827304de 0x24242ac88850472 0xdd43cc8bf71076))) (q (q (w 0x14643d842e5825a 0x34440a81ed03ee 0x20940d681d90556 0xc8c10f85a10eaa) (w 0x221411c84390b76 0x2fdc41d89090ab2 0x35c0968375031a 0xb96336879905ca)) (q (w 0xf3c3d788550cd5 0x1ec425a8381099a 0x11f417387a30a32 0x87c0d689c503b2) (w 0x8e41f2826d0872 0x20ec4848559110a 0x6343cc8bf70ab6 0x1da406b812d06ea))))))) (q (q (q (q (q (q (w 0x1b442b742e985ca 0x2d9c28c84ad03da 0x9543d186230f62 0x87c2ba831b064a) (w 0x1dec13184390b76 0x634172876905d2 0xdd41f2826d01ae 0x2fdc2ac88850472)) (q (w 0x4b4484883b0f32 0x20ec2ac8885108e 0x4b44848bf70f32 0x1ebc33287a285cb) (w 0x1e6441d884b17d6 0xba61f2826d17ee 0xd1c175cba50f5d 0x198c4748503095a))) (q (q (w 0x35c3d18381079e 0x292c3d883e504da 0xba428e883b07f2 0x1e6444b844f0f2e) (w 0x24dc0968bf705ca 0x225c1fc842b1496 0x24245fb80d71076 0x167c2af42e9825a)) (q (w 0xba41fe83bd0b76 0x1e6406b883b05ca 0x4b41ba890917ee 0x147448582ea85cb) (w 0x1ec4227879704da 0xfe452589370f46 0x225c21580d71212 0x20ec3cc8bf7025a)))) (q (q (q (w 0x20ec0968897123a 0xfe452584b517ee 0x2fdc41d82e503f6 0x103422240d7825a) (w 0x21e0438184825b 0x15920fdc11f0e8d 0x45c2ff426d89ea 0xb9623b8ac306fe)) (q (w 0x2722174c53f1401 0x19c0b942eb8fda 0x1df442887608677 0xed44aa434794ce) (w 0xe9642b85be8697 0x102619987ed0c8d 0x1af439f442381ae 0x10e2232c0d70ef6))) (q (q (w 0xecc4b944678a62 0x8642e0455b8a26 0x168e29f88c7175e 0xdb64b1836d0995) (w 0x24aa2dbc87f0b8d 0x19e422245b9831e 0x17962f2894e8bff 0x1112311c07502ed)) (q (w 0x18b62368177079a 0x20d232cc3f70ac5 0x204a017c02f01fa 0x19962f5866381ae) (w 0x13bc2b2466b82e2 0x19ee062815c8cef 0x171a148c28b0521 0x1fb437b468191ba))))) (q (q (q (q (w 0x186a341c51f0b96 0x186e122881100ea 0x9c234cc2650549 0x91417546ad8182) (w 0x6ac2a146b18ba6 0x1ace14b8ade8a87 0x157411c84d50fc5 0x14c458446cd8ac6)) (q (w 0x12cc27786d1905e 0x29841f046e7896a 0x1fc1f044cf899e 0xe061c0846c8def) (w 0x22722dacbdd0b69 0xb8401d800f03e6 0x204c2f5895d02e6 0x2c1238cc94f1072))) (q (q (w 0x65417b877781ae 0xd245e088128f33 0x83c140889c8fc7 0x28c08681d3001a) (w 0x360ba810f066e 0x28fa051c2f90b69 0x4361ef83e106de 0x43e23b886308f5)) (q (w 0x253a006c00d0665 0x1a0428441d381ae 0x110c3ca87528503 0xad43c1436f91f6) (w 0x16d606b82ea8887 0x1a063d4812b0f01 0x182a3cac3b11351 0x98c4a9482992b2)))) (q (q (q (w 0x20ee2998968906b 0x21562e082190a29 0x2b5416f82f30bb9 0x2ae4321485d82de) (w 0x213c42e895d0ca2 0x190e06b860b0bda 0x23aa42ec2110f29 0x28b446748638a3e)) (q (w 0x21fe1f988b910ae 0x26f2440c39915e9 0x2dc42f48858766 0x217e2598146816f) (w 0x1f9a46dc3990f9d 0xdec48348e7867a 0x8e456b48eb822a 0x241e09c815a91ef))) (q (q (w 0x2420aac15502ad 0x161c48a40918126 0x1d41e940938b4a 0x21ec29b89d482af) (w 0x24564848ae09217 0x94a48ecac90df1 0x1d52129c2210796 0x1eba0c7c727031e)) (q (w 0x12ac3c4487390e6 0x91446449538eaa 0x1d7c3fc854e9193 0xd2409649598eb6) (w 0x26410d8204825b 0x258e122875a8437 0x1f221b2c3650e85 0x9143c74969848a)))))) (q (q (q (q (q (w 0x25f61cb851892e7 0x2ec4412813d1789 0x1d43ab497f830e 0x266e1f487b29303) (w 0x26a60c380951049 0x1fae1b987eb0dc1 0x252240ecbd91039 0x21f422f436b86d6)) (q (w 0x180a21acabb086a 0x9dc0e881a515da 0xcbe11d80dd065e 0xf8243ec003171d) (w 0x259a1d9c3e30766 0x10fa4a4c1c716ea 0x1244512443f880a 0xcfc2c383a492cf))) (q (q (w 0xcfc20b8ac2874b 0x26f603e85e8935f 0x2ec24e2c24516bd 0x80435449c99706) (w 0x280624889ce8d53 0x28a24f7c5cd13dd 0x9340f545d38ba6 0x281e0cd8be083d7)) (q (w 0x21da50ac3c11735 0x62c4264877928a 0x20162e78804909b 0x2f7a4a2c53d0b81) (w 0x10ec1b74a19833e 0x18fe31f87a286df 0x182366c5d10d99 0x35c19a40618ba2)))) (q (q (q (w 0x173e2e78b72866b 0x28a2e8c1ab1199 0x1f6c0b940a38b9a 0x1d2a2e6c0670486) (w 0x298c1ef47db856a 0xbfc31248cd8f9e 0x1896090873e85ff 0x24763d788731239)) (q (w 0x1586024804d0ac1 0x156c2b18b5b0ab9 0x57a2adc3d90a66 0x4ac3ba41dd83ba) (w 0xe022aec74f0f0e 0x1240a743818256 0x61c0b08bb09443 0x28ae3ed875c9453))) (q (q (w 0x1f1a221c4430ec1 0x1d72516c76f056a 0x26224c1c7571306 0x186c3d94a378ab6) (w 0x5ca30dc7550f12 0xad44f74a5f8bd6 0xf3e1f483ce94c7 0x1d521f4c0f716f9)) (q (w 0x1d43c74a4d949a 0x3dc0614a678eb6 0x1cdc184878494e7 0x1740b0473790d2) (w 0x20de17c883690d3 0x29de28988870a35 0x209253ec39b16f1 0x3ac3ab4a878646))))) (q (q (q (q (w 0x25d428c4ab18ed6 0x10cc4848a7a92eb 0x1cfc0ca870c94f7 0x22e45cc8a48832b) (w 0x25141a14ac986a2 0x15dc34149459342 0x1a261d886888d07 0x74a483c0c5120d)) (q (w 0x13ac53d4ad790b6 0x2bd624086ea95c3 0x1f0a57ec21f12f1 0x128a461c76d1186) (w 0xbdc39c44a3977e 0x2c260fb8a789603 0x572595c2b30e49 0x2cde13980bd0166))) (q (q (w 0x2d6e3ad818b0e89 0x2fba5b9c2450aa1 0x66c38a428d851a 0x2bbc2ee4b758e8e) (w 0x2bbe15782b1151e 0x2de60fa806d0c41 0x1302130c0e504c1 0x21520e6c1d7039a)) (q (w 0xef449f48558a72 0xd0441d4b8f9096 0xd0c45c826c9077 0x1d54426877a84db) (w 0x26ec2ad4b998e7e 0x1c9c0c9873e8ab7 0x1dfc257877c8327 0x1fce3f9876c9737)))) (q (q (q (w 0x292a5d1c1f7101d 0x2f9c1a14baf9402 0x35c3054bbd9446 0x2f0635384e8977f) (w 0x7f25e3c66907a5 0x267c4c44bd98c32 0x7644f049898a62 0x2d720ecc0bb1096)) (q (w 0x119c417499f89ae 0x33c147816097bb 0x2ce2067c00700ae 0x135451d4bdf81ba) (w 0x1034095846c9477 0x16de2db855297c3 0xeb41098acf070d 0x90c0338634959f))) (q (q (w 0x86e4e8821a97d7 0xc263df83090e81 0x260a4e8c23905d5 0x299440949839142) (w 0x2fbe48082ea94cb 0xa1454c8a7113a9 0x29c600282730512 0x2fce3bd8af90f6d)) (q (w 0x2fca5fbcbeb0c15 0xee42b18a290472 0x13e41f78955076e 0x2cf419e84b512ca) (w 0x22bc4aa4b3d863e 0x80c2d28b3d071e 0x6a40d58289050a 0xc8c0028273144a)))))))))) (q (q (q (q (w 0x3f41558a710006 0x29c64ea831f05a2 0x29c44ea83bb0695 0x841d989d48697) (w 0x1eda014c34b0052 0xd2e3bd87b315f6 0x2a3c3ad8ab90b71 0x1cb43c08a930646)) (q (w 0xbac2f5864f048a 0x2c06b86630c16 0x1a042dc872c94e3 0x2ae449545b98eb6) (w 0x2cf41918754967b 0xafc37982f50bba 0x35c39387b31526 0x2b944954bf38016))) (q (q (w 0x2fcc538492b9526 0x17ac01487970cda 0x35c305864f0cc6 0x24ac3ad4a71863e) (w 0x295a495c72d0f02 0x2cf45474a9389d6 0x27bc179875f0e62 0x180c035800c95cb)) (q (w 0x193c38f87230e9a 0x24542e1400d8c16 0x34572853f0b42 0x8fc11d892b035a) (w 0xbac40882f10472 0xab416582cf0812 0x17d401487970016 0x182c32786630bd6)))) (q (q (q (w 0x2ef2006c31f01ae 0x2e4c48b89d7144a 0xc7c1ae88bd0106 0x259425a8a5709e2) (w 0x80c0d58b368597 0x68445783bf0556 0x105c1a181e708ae 0x245c4eb87fb0596)) (q (w 0x249403e8083003e 0x12d445e8b93063e 0x25941ae81c30006 0x68652b8a9309e2) (w 0x79e0018ac50c5d 0x16da165c323031d 0x27ca167c7b3048a 0x164c0b8858501a2))) (q (q (w 0x1cf44d18b6a86bb 0x181c38d435d86ba 0x14b435b868f06ba 0x153c17a851d075e) (w 0x1afc365866d1182 0xbc413e85eb0c9e 0x1fb44a782eb001a 0x91437986630c16)) (q (w 0x12d427f84ad09e2 0xa40c782cf12ca 0x79c18f81c30646 0x2a4c52b84d50342) (w 0x2cf81ae 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(6,616558824733254072623346802720),(13,15436406921),(19,936862532081139847),(20,9187442432839349641351),(23,6752269527285920596103),(47,9334975834338937225364),(48,1139531660124422176),(49,1135039063399309484),(67,510079659085119510680716787846),(72,66498631664601462463430801),(73,9335174025161289031864),(81,68726725247035),(88,8117414157133615882380),(91,120960977133715),(93,1121528813870399654),(103,4462655047742850250367179798225035),(107,129),(120,118477903405421912725274630),(124,986406526565662867),(128,74961333870937287085834423),(134,121509995208846),(135,66499000698567076326113426),(150,12618036867212570648598),(152,27202970889757340920266758),(161,127008760782983),(163,1058470170803519626),(164,6369256037377223101650926905475099),(170,66800826086393288456257672),(171,1504245711217672223),(177,76171514199765411257778348),(184,1288047087694594070),(185,1288047087694594062),(186,1288047087694561294),(187,1288046537603203086),(188,1139531116543705242),(189,15638102220),(190,1053962166485147738),(191,75264266383184937218597068),(193,1049465171377447046),(196,86871888756769),(198,941365585442832528),(199,10604445729),(201,10470228001),(202,10470162465),(203,10201727009),(206,1441220604194979857),(208,9187519000631695564935),(209,911232676960712175905661231149),(210,222104838832168),(218,13208413748962376736809),(230,1612345298024603689),(231,891425031574052344718489616454),(233,416),(236,9187564045975429071030),(238,623988277582909994478114914452),(243,981902930159788167),(244,128103306305670),(245,8892371075658583056529),(253,9150287688078612226075),(269,70729835063185730297741448),(273,1824007880823758854),(291,129756331900977),(296,72543223797119520225738892),(297,9187415407942648045712),(298,1139531115805270173),(300,126458200121478),(304,11437373171306787553299),(310,9187564032779678744752),(320,576519582752784426),(326,139102986379445),(328,136904768463029),(336,986405979695562898),(347,1396182408629731369),(348,932325396946477190),(354,986405980031377547),(355,36269877760486248263516184),(357,12282167329),(359,9187518994033014792305),(369,11585037213481465954335),(370,42041298039091981039655947453574930446),(372,1139543211641249949),(373,70372502667296),(383,114852675792886373519155245),(388,1135033560404377661),(389,37478951172067865624117276),(407,215418795910374265792569221138),(410,175925887369248),(413,1288047087694594065),(419,747786514375157185347024453646),(421,138554572750880),(433,8486470663288824971398),(434,111834272093205015187308572),(437,36271648864106050285371436),(438,8560329705974331482318),(439,12618554831202262114374),(441,1040455773166624934),(443,132506990485680),(446,138554573168781),(448,104576031409769848825667615),(462,8671005660219421368459),(466,1139547609620979900),(473,113813212414094),(485,1121528814205796553),(487,100952906644960378473758734),(488,1504246261309030414),(489,1504245711217672206),(490,986402131404865678),(491,995415928601813145),(492,129207784546474),(500,64986551913254707258335368),(501,777520038636113978410867769393),(502,8523413693780991590534),(511,131955422773392),(512,117112015798416),(513,1080977723311128718),(516,70372771168288),(529,4026990624),(538,75264524642103368145567896),(540,1139540462124204220),(543,188030649032774),(544,188022327492630),(545,1116994974383554617),(546,1540278906820018198),(549,203423811911730),(560,9150553451042148909206),(562,1441254145809383456),(563,9335137998013873062076),(564,12765561280206010277919),(565,1558296054712582170),(566,1558295504352788506),(567,1302582),(568,14832787611),(569,2515296122368783587787465577086982),(583,968361341193699466),(590,76171514195260712118812839),(592,104584701383993040281280543),(593,4722848418613416288282),(594,12765628834200420605963),(595,4722848424660461805623),(596,10551929453568162258958),(597,576504185160458262),(609,981902929555538066),(612,136355079839911),(615,574474002033364376239985836209),(626,931039717589282765553613455432),(627,4722776353871411855374),(637,76473708761182573486997692),(638,1630362445917470779),(647,130305953980587),(660,37783101318056363772248104),(661,14905473674646081077292),(669,1058458625931321514),(672,1121528812594897041),(673,9335174029561348718773),(685,8892389113699075989684),(686,8043708259925788049435),(688,986403230782185611),(692,11437508292489815449622),(696,15435489319),(700,9187523486087837540498),(702,113808983597131),(703,1666400588180938805),(704,4612231016110881308731),(705,1085481871217631337),(706,112443752373287389384572978),(709,1139545409590984885),(710,1117027413601517748),(711,76473708756678421285077164),(714,63145794043468081231188187460934246448),(721,9335137998015013953709),(727,576529479565672540),(730,3758489632),(731,576522881690370096),(732,708174246064032567532456902743),(738,113260302041103),(739,3473536),(740,4612231004015917842488),(742,4722636716441554075665),(743,66528037625912),(744,9187564043223495475373),(745,175929444237344),(746,213856219643910),(747,8486466158039661658246),(748,216055242899462),(749,218254266155014),(750,213308745809960),(751,222652312666118),(752,224851335921670),(753,224853617901608),(754,70376529477682),(755,3449143),(756,1085481323139809415),(757,3514655),(758,3547451),(759,7261726632732959085979889155498082),(760,66528037232672),(763,936862535503691847),(764,3416349),(765,3383583),(766,157785757728790),(767,1932092074401251350),(768,16644489273),(769,576478346570022926),(770,216057524879400),(772,220455571390504),(773,3539072),(774,3187043),(775,1040449725315334286),(776,747746613439941906456316837930),(778,3186987),(781,8855364983769000132640),(782,15436529703),(783,3800263490556664102922),(784,576517380843585550),(785,1288072926217846806),(786,85768014356507),(787,3186995),(789,3383607),(790,57496048109911269118111202800784588822),(791,981902930159517831),(792,1053944579600334891),(793,3547447),(794,15975456854975201927182),(795,936862535235256395),(796,1540278906819895327),(797,986402128183541899),(798,7600896314770914394139),(799,8634058124475004321851),(800,1612345298024710199),(801,1196798353319429846262175928238086),(802,1441220604195176496),(806,120407194820742),(807,3547457),(808,576491542320398358),(809,28110587807869520008265734),(810,218258695880776),(811,1058466873409683661),(812,1085497266461343889),(817,428),(818,287),(819,85765866643483),(820,3514703),(821,17594266632214),(822,1499194),(823,3318099),(824,66524144861216),(825,515045625596326953934933082138),(826,3449175),(827,1085494517749383337),(828,3514711),(829,66496823744058005826723980),(830,3383643),(831,3416411),(832,8855419042361449373723),(833,563016481458970684),(834,3514715),(836,4021809092317688692764),(837,3318109),(838,10551929453568162258970),(840,129757607059595),(843,164380478373928),(844,1396146123604934675),(845,3449191),(846,3481959),(847,70371965747238),(852,1085496717980688557),(853,1441214006856777753),(854,116010692018355),(855,64987548258139110620332170),(856,7583760416),(857,59822521210098784730594229708680224808),(862,11806492700365767835677),(864,986404330562715795),(865,139104597278781),(866,1040449725517127830),(868,576519580202524722),(869,3416435),(870,72846488431799449416040480),(871,132505178595344),(872,1139543212648366268),(873,132505983885488),(877,70372502536209),(879,3449209),(880,1040449725315760270),(881,1292580927314640918),(882,8486488679886492393677),(883,1139543212111134889),(885,68727597662268),(886,1441218404903288849),(888,1040455772025569414),(889,7583793184),(890,3383667),(891,936862535235395729),(892,3440768),(893,76473745650166570851860680),(894,576517383259873359),(895,68723436568618),(900,1139547061005811892),(908,21269818298956882983922769333749760018),(910,136351656902713),(923,138550948626493),(925,76171514199766513923932342),(946,8486213926214093299735),(955,4026925088),(970,33853944816850376856010792),(972,32438814482449),(973,8523413693231168536710),(974,7674777888648898789520),(975,127004733890631),(976,1139543212648366256),(998,1139539913509134509),(999,113813011112078),(1000,14027448369),(1001,2629919),(1002,1396148323836420134),(1003,136354877808745),(1004,68722698223645),(1005,819742001720664094),(1006,770202407363797126),(1007,1058459725644046478),(1008,119861197004935),(1009,576517382991372310),(1010,102260688543771),(1011,14430077081),(1012,3383599),(1013,8523364149784292212875),(1014,3383424),(1015,3088695),(1016,70376865300536),(1017,1053968768856514614),(1018,576519583088295974),(1019,66528239034471),(1020,8855491084563197567006),(1022,1117024664487215302),(1023,14228791499),(1024,116562125701262),(1025,990912328102027403),(1026,544997684231667760),(1027,116562259992721),(1028,954876934080757899),(1029,3547423),(1030,37480722275684918531293224),(1031,1360143716006101034),(1032,175929444204576),(1033,3506304),(1034,1771076599854733115406),(1035,1080949679992578107),(1036,114363101986887),(1037,1058466873409249419),(1038,4722776342873476685838),(1039,118211661652110),(1040,1360145915297792014),(1041,91282533294887394091450382),(1042,10604380193),(1043,1396182408629731366),(1044,576490992228941846),(1045,13577348635934797389872),(1046,1771076599854733148174),(1047,1139543212648366288),(1048,1657391190910009447),(1049,70376865202232),(1050,576493191587774490),(1051,38690238400125902229209120),(1052,3416379),(1053,9187564045424532250829),(1054,3099395317540793450536),(1055,1040449725382910154),(1056,1139531116141191322),(1057,3481903),(1058,1085466478122467473),(1059,132503232192657),(1060,1139543212648267957),(1061,1121528814205984944),(1062,38687803159658657807998990),(1063,17833685210871661313736710),(1064,576517380843634702),(1065,3547439),(1066,1139539913509404845),(1067,139103053766856),(1068,1396148323769171990),(1069,3416445),(1070,33853944816850376856051752),(1071,1058472369826775178),(1072,14429896761),(1073,13356357008817132494890),(1074,1414163272303042586),(1075,1035947767908458579),(1076,66498484090639526938230929),(1077,1035930179346415677),(1078,13208413754460270542886),(1079,968391031765778567),(1080,1053929181136314398),(1081,15705358435),(1082,66196252509633430609363084),(1083,1058470171944599757),(1084,132505111175335),(1085,1139547610761617589),(1086,1035945575932190859),(1087,9335137998014544224463),(1088,1058470171944542347),(1089,1139544862318485692),(1090,7564079388915934544008),(1091,130304208887976),(1092,1040445877024596103),(1093,777497073694674804765800972314),(1094,114363102224523),(1095,3449203),(1096,1711436585998450748),(1097,101716705247376),(1098,1035947773277192231),(1099,132505379938449),(1100,990912328639144093),(1101,1139544861982810317),(1102,1918659564040838266886),(1103,3947837442596651810822),(1104,1135043456143368222),(1105,1058466322915647630),(1106,12281397278),(1107,1360145915297710094),(1108,1117021357562339383),(1109,4722636725238385344526),(1110,1139539913106628796),(1111,129206643695786),(1112,927841589400092687),(1113,1396148323836420118),(1114,136349642858551),(1115,1117021362931564587),(1116,132505379938511),(1117,129207784136843),(1119,129207784038539),(1120,1441220604195110944),(1121,792356587177355434948380983328),(1122,12765561280205473407007),(1123,1139543212648317098),(1124,1657393389933256784),(1125,1121528814205788361),(1126,1067469673812541582),(1127,1139544862318485724),(1128,188022595969046),(1129,1139531116342493384),(1130,16645005492),(1131,12765709898993713274909),(1132,139102986403957),(1133,1058466322848489614),(1134,3481963),(1135,139104060407869),(1136,139104060407989),(1137,13355929156955451023419),(1138,1540278906014392339),(1139,14430052505),(1140,3416427),(1141,66800678634040638034854036),(1142,134704537428114),(1143,1139543211507310793),(1144,1441220608355901472),(1145,8389599288),(1146,1085497268072161425),(1147,9335137998015349202993),(1148,1396172513092231218),(1149,188022595969094),(1150,4722848418613416312911),(1151,1058466323049865370),(1152,16107307057),(1153,562999985160060959),(1154,114363102093451),(1155,56826413324833400894414988),(1156,1810641),(1157,9335174026809415475353),(1158,120410617782426),(1159,968389382498336903),(1160,1139539913039519931),(1161,118211594018951),(1162,16175046832),(1164,1058466323049431179),(1165,233649442471950),(1166,1053968765232676902),(1167,120960977641674),(1168,1612347497450889254),(1169,1139539913039519898),(1170,1058466322915647686),(1171,118211594494102),(1172,819734300642762767),(1174,1058466322848104590),(1175,576511335945920538),(1176,981899631557959818),(1177,9298276032309361516649),(1178,139104597278893),(1179,8634067138824709456076),(1180,1441220603993653277),(1181,916185040805901156987932467227),(1182,13356005721448725102666),(1183,1121528813870252208),(1184,1062978719843827884),(1185,32039412254177976394006534),(1186,9335137985368885264541),(1187,1139539913509298381),(1188,1035942277397414055),(1189,1085494518957400233),(1190,126455716831366),(1191,3408000),(1192,576493741612089370),(1193,927828393247113238),(1194,114363102478471),(1195,9298240006267967209642),(1196,7464550728467797512414501032820766),(1197,8486466158589753508040),(1198,576478346570055702),(1199,13208413754460270772294),(1200,1121523315976364201),(1201,131951998935070),(1202,1040455772629557383),(1203,1139531116610969805),(1204,138554572242993),(1205,9150639029324163661929),(1206,188031119835158),(1207,13355924648408021327914),(1208,11437373169657520209951),(1209,131955220398129),(1210,8707921659766699933834),(1211,1121528814205984976),(1212,1139547061341356205),(1213,74960116142588953004081182),(1214,1062978718434410635),(1215,8117409652433872838689),(1216,1035914782559559695),(1217,7626810007714714941082748320153630),(1218,9298240006267967611082),(1219,9298240006267967471818),(1220,76473450479738995382894798),(1221,990912328102273181),(1222,9335174027361318961352),(1223,76171182131347190535807180),(1224,995413729243398294),(1225,120410617364555),(1226,136355885252797),(1227,8486430102296889712670),(1228,8043748806618770489490),(1229,131955220938833),(1230,9335169523212002951373),(1231,13208413754460539248695),(1232,139103053611165),(1234,37480832969660159670714408),(1235,139104865845468),(1236,6493965560761608634401),(1237,1085494518957662409),(1238,203424885801010),(1239,1139531116678127770),(1240,1121523315976626377),(1241,132506990485703),(1242,1044962121573015718),(1243,9335137998015349203089),(1244,1135044010865787060),(1245,1085496717980950733),(1246,1085481323139833991),(1247,1630361895557636173),(1248,198465338834984),(1249,127008761258150),(1250,1080992565912018987),(1251,139104396075209),(1252,9335038905074752634913),(1253,990912328907784394),(1254,136901614297260),(1255,1139547061341618381),(1256,97315369451552),(1257,70730278001254219290099916),(1258,16711778457),(1259,121510733349021),(1260,1035941176207327271),(1261,1044962122311057576),(1262,1139544862318362829),(1263,1085496718383489169),(1264,9187564043226314096808),(1265,1085496717980852429),(1266,1414189110893436978),(1267,16711868620),(1268,8670987640872774353051),(1269,1121523315976560841),(1270,1044962122311319758),(1271,1441220604195176480),(1272,119860592730187),(1274,1139547610493149365),(1275,1139544860908806325),(1276,1139547609687875765),(1277,1117019163639873575),(1278,70376529608786),(1279,1612416766616059942),(1280,1139547061341610189),(1281,1139539913106366621),(1282,97318256050320),(1283,8117283551094550700171),(1284,129758144053347),(1285,8892393620597372199057),(1286,911200342474988358849300062256),(1287,1085495067438088337),(1288,11437373169657520111647),(1289,53199119357155448965939336),(1290,130306826485965),(1291,76171182131347190535864527),(1292,544756488992145071750031548561),(1293,8670960626972397002954),(1294,747734221765796387574675292166),(1295,1044962122311327951),(1296,8043618172539877081231),(1297,129207314849999),(1299,8707921672962383143112),(1300,8117414156033902870561),(1301,1116992773749678110),(1302,1117024661197946937),(1303,986399382491603098),(1304,13651072556336153288754),(1305,711652309847171095),(1306,121510666248348),(1307,76473450479738995181469876),(1308,114363101437967),(1309,1612416773058781282),(1310,100066833784975),(1311,14832722120),(1312,1085496716705276043),(1313,9298244509318241714379),(1314,9187564043225576104141),(1315,1058460275534569670),(1316,1085485721589465289),(1317,139104396075212),(1318,13825720335),(1319,16644751565),(1320,17531416866987303042629638),(1321,203421664428114),(1322,5111707026057354508643886771110033),(1324,14631461010),(1325,1044962120431968425),(1326,1040449725315375251),(1327,1932061834408574990),(1328,100067437764751),(1329,11806479223651947700256),(1330,119861129773078),(1331,1080977170870697999),(1332,5903674262249538740366),(1333,12322888959833724805134),(1334,1022431478515605702),(1335,8744693534779314937998),(1336,75264487672050178703024160),(1337,64987511238522682488291475),(1338,139104597410001),(1339,1058470170803470504),(1340,576493741612023834),(1341,132506722214088),(1342,986402131270672523),(1343,1139540462862172328),(1344,16913440948),(1345,136355549880497),(1346,32038674276311596202786826),(1347,12282101793),(1348,968387729405624455),(1349,1116992771535577142),(1350,1711436585126035516),(1351,26038665265),(1352,1824007878944710662),(1353,9187564043225039036551),(1354,27112407089),(1355,91284894117785883143143462),(1356,139102986346675),(1357,32039412254177976394047494),(1358,1914089222441812010),(1359,120960977551507),(1360,1139544860908757149),(1361,71032730812578762820239498),(1362,62871485144761566481203340),(1363,139102986313901),(1364,1085497266528559277),(1365,10551947455322220896270),(1366,76473081472792229632860314),(1367,1058466873409659027),(1368,8486322015906839584791),(1369,8523413693231168536719),(1370,1058466322915647623),(1371,1085487920612253835),(1372,1751932692720738310),(1373,1121530463808970936),(1374,986403781008212107),(1375,7933036814230610911367),(1376,968388282986668167),(1377,1139531116342476954),(1379,8744815151213861757070),(1380,8892299034010014261387),(1381,1085481323207401670),(1382,127008760971369),(1383,269898132273184108093777444874),(1384,1085496717511073962),(1385,113812943978638),(1386,1751930493697449994),(1387,381),(1388,224307486441571),(1389,1139543212648267893),(1390,576493741612130330),(1391,891425031574052344718489354278),(1392,1121528813870358728),(1393,767614100285683726121861111835),(1395,9335174032310597722319),(1396,7504798598752546588746912274677800),(1397,1000367381845491118793814278184),(1398,222653185146895),(1399,14316033520725496619046),(1400,1139543212648169648),(1401,93700606493217119598936114),(1402,121504424468540),(1403,129206173704365),(1404,68723436552224),(1405,68727060520992),(1406,1139547061341266093),(1407,69521278376644494559953030),(1408,927827290380279867),(1409,828762948696719399),(1410,70372771102752),(1411,13429788193594314154028),(1412,576519580202524698),(1413,127558852616358),(1414,1010270902270517673631628558355),(1415,76473450484245341574242449),(1416,576519583088328746),(1417,1010267275345448851108805279782),(1418,7261399777570449922909246547361830),(1419,10551947481162623221791),(1420,234214120738668559),(1421,109415461452963107158966287),(1422,1360130521396756497),(1423,1116992773615460380),(1424,131957099831405),(1425,1085494517682217105),(1426,1121528813870096557),(1427,1824007878944710671),(1428,1121528812259319953),(1429,981868287690743863),(1430,32039965665507386935296006),(1431,8560329705972183736487),(1432,76171182140359338062487722),(1433,1116992772810154000),(1434,995410430440046736),(1436,4722776342873476685846),(1437,626446022704158281875865084041),(1439,66498483964537087903039633),(1440,55617266144289887205113992),(1441,3948013091777675517969),(1442,76472675473257231524511897),(1443,1044962121572728967),(1444,9298240005716868702286),(1445,7711459685072970612876),(1446,1117005969499996217),(1447,1139540462795194525),(1448,13651032017342168522807),(1449,7674566190327541407759),(1450,936862535504150543),(1451,8486484144393913065499),(1452,15052930516600733884422),(1453,1080950782457413665),(1454,1612347497450889271),(1455,1080992565912535083),(1456,708177872841491411418101317646),(1457,8670987648569691291786),(1458,510087517066062512720043040790),(1459,9335137998015013798060),(1460,8671005666816961405067),(1461,9298140900131283918875),(1462,8117553796212875042955),(1463,9150666051479267893455),(1464,1135035761441079339),(1465,1657395039200706640),(1466,9150310227519171952656),(1467,166033839439910),(1468,4722830397065933545483),(1469,76472638732920062094139546),(1470,55616380669045303061651592),(1471,1139514621117661341),(1472,56825306493165181198278796),(1473,1139531116342124698),(1474,62871558931738411075223692),(1475,9335169526511544582330),(1476,9335137998015013822650),(1477,96722957962777731638190112),(1478,1085484072322023622),(1479,1121528813870227632),(1480,1085481322938507406),(1482,8670956116773820285063),(1483,72846488553444473883279498),(1484,56220880485839462677487630),(1485,1053968769124950074),(1486,70730278001254219222991052),(1487,1396182408629755942),(1488,7637672709877644050571),(1489,11142315362309506523184),(1490,9187564043226314358990),(1491,131952066560058),(1492,8671010166567827783815),(1493,1058470171273437386),(1494,579421832443497163427190292510),(1495,1139547061341741275),(1496,10604478497),(1497,1139543212648112304),(1498,1441222257086529592),(1499,594280738806936855076787576874),(1500,1035927979517337616),(1501,1080990366620844071),(1502,129207314800844),(1503,432),(1504,15053083657681976754216),(1505,9187518998432672465041),(1506,66496823744058005491163275),(1507,1932087675817869326),(1508,10551803340134145040398),(1509,1360118426768850985),(1510,8523382168583599734931),(1511,1139543210836074669),(1512,1121528813870252205),(1513,9187564045425672847533),(1514,130870942605509095613153294),(1515,8154253602084701175944),(1516,14905446625006609326090),(1517,576477796478664718),(1518,9335137998015416565948),(1519,38688983926935154050981913),(1520,12765556774406822780959),(1521,1139539912234213546),(1522,576519580135342106),(1523,129207314800841),(1524,1558357077607989274),(1525,1950129009543340049),(1526,1558295504688332826),(1527,1080943083996512288),(1528,1117021358502240355),(1530,995415378242396298),(1531,70370891915281),(1536,936862535234707471),(1537,1080966172666945587)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521676,get4 s2521676 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521676 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16e420680dd0bf9 0xb3c3d4875b0e5a 0xc7c3cb83230052 0x37654981a103ce) (w 0x7c44985790555 0x17a44de82530f3a 0xd0c136835509ea 0x374372831f000a)) (q (w 0xc5c27b81ac8343 0x10ac006810f0b4a 0xe9442b8587179e 0xa4165831f000a) (w 0x1f12087c1a1067e 0x6863df8b711622 0x19b200fc01f004d 0x6ac32785451716))) (q (q (w 0x35c0d082730c16 0xa4165831f000a 0x25541cc837f0dca 0x7c155810f01ba) (w 0x43c52184f71292 0x3406e89550732 0x9e19180290596 0x1eb43af8bdf0e61)) (q (w 0x1d5c48187a4821f 0xa4165800c8343 0x292c0bf400d8646 0x5fe477845f0682) (w 0x95c2ee8ab912a1 0x16c4155875504fe 0x158c27b851d1292 0x8e411f823b0aca)))) (q (q (q (w 0x1fb458284090dd2 0x5fc3bd810f05f2 0x9c191800d003e 0xc7c3cb80290596) (w 0x3606e80d70016 0x279c00fc38d14b1 0x34084890f12aa 0xfbc4f3400d800a)) (q (w 0x1b6c3864027801a 0xb2c00683f701ae 0x169206ec0270052 0x268457385c30aaa) (w 0x2be439f82f10f6e 0x1c343e88799160a 0xab41f983f70ef6 0xc7c01482cb01ba))) (q (q (w 0x3606b800d004e 0x2afa013c64f0339 0x243c0028807003e 0x7e4f3810910de) (w 0x7c1ad800d0805 0x20c5fb875481bb 0x35c00f870d01ba 0xa2006c00d14e2)) (q (w 0x3600682cb08ae 0x1f9c4038885157d 0x21bc0c3802d00fa 0xb245a0401f81fa) (w 0x33421980908053 0x16c10f8097100e 0xd5422e40dd9426 0x6fc017802b019a))))) (q (q (q (q (w 0x2ec401480dd035a 0x1f4016801f0646 0x3f40068187150e 0x24d418d401f8596) (w 0x223402a402b8b7e 0x1e4482839100b2 0x15629a8518805f 0x61202ccb310a29)) (q (w 0x2a2203ec13500ee 0xdcc1f68a3d004a 0x3761d98342804b 0x372084c19b00f9) (w 0x128c3c440dd86b2 0x22045b1410f8f62 0x180c46e8b1a82ff 0x12544c541e78b8e))) (q (q (w 0x8fc15f82ea84a7 0x2574054846c84db 0xb264098685024a 0x1702165c3af1019) (w 0x2ecc23342cf8a1e 0x103c071862c85d7 0x18624080608637 0x2b2a175c2eb15e1)) (q (w 0x79452d435586a6 0xd6e095817683cb 0x101423e837f1275 0x15ca1aecb83092a) (w 0x175432a825f0816 0x14bc4d286b50d6e 0x4c10881d50a96 0x8dc34f8369007a)))) (q (q (q (w 0x1a7430588531242 0xeb44a786cb0b8e 0x1ff212fc4af0502 0x1c7420443af895a) (w 0x100e2bb872e87e7 0x2832204c33f1591 0xfca205c2f1064e 0xc044a843f381ae)) (q (w 0xcac34f440f8b96 0x10dc067445d94f2 0x2a92067c135140e 0x12b45a8445f80ba) (w 0xfae13183ea8947 0x25b227bc32b065a 0x18da287c72701be 0x12bc4b74535868a))) (q (q (w 0x133e26785648a8b 0xdde2b183770871 0x2ba22a5cb2f0999 0x97416f4555911e) (w 0x1d41ad42fb85f6 0x15e62788b0a86b7 0x2c122d0ca5f1025 0x35c3c0881716b6)) (q (w 0x154c19688328b73 0x1fb435f84e107ce 0x14a42ca43e781ae 0x35c19882bd0582) (w 0x35c03a85a089c3 0x37e06f87268a53 0x16da2cac0d71769 0x25ac3e045a181ae)))))) (q (q (q (q (q (w 0x10342bb89fc8b6f 0x149c2d745cb81ae 0x11b2242c0d7090a 0xc6a094c1290706) (w 0x275c5b6431b824a 0x8bc41443838736 0x149e06b883504c6 0xcc219bc0d7066d)) (q (w 0x35c2cd433181ae 0x167606b859c8b37 0x16622cbc0d70b2d 0x35c2a8459981ae) (w 0x153606b854c8aa3 0x16c22a7c0d70a9d 0x35c2d945af81ae 0xcce06b83328b63))) (q (q (w 0x180a2a9c0d70aa5 0x35c32845b381ae 0x17d606b87ec8bd3 0x13922fec0d70fe1) (w 0x35c37c44e581ae 0x171e06b85c68c07 0x1bf2303c0d711f9 0x35c455460b81ae)) (q (w 0x194606b87f48c5b 0x254232ac0d713f9 0x35c273466d81ae 0x1a3e06b86c889cf) (w 0x2c420d1c0d70345 0x35c34f46b581ae 0x1ade06b897a8d3f 0x12aa364c0d710a1)))) (q (q (q (w 0x35c53c44ab81ae 0x129e06b84a68dcb 0x20ca37cc0d715b9 0x35c5b246fd81ae) (w 0x1b6e06b86da8e3f 0x1882391c0d71671 0x35c5d6462181ae 0x1e7606b8bb68e7b)) (q (w 0x24ba31ac0d70c69 0x35c5ea47d181ae 0xd1e06b83468fdb 0x20d23f8c0d71099) (w 0x35c38c47f581ae 0x1af606b86bc8e33 0xa023f1c0d70fc5 0x35c5ed428181ae))) (q (q (w 0x1ff606b89528ff7 0x2472406c0d712b1 0x35c2f2481381ae 0x173606b85cc8bcb) (w 0x20da17fc0d705fd 0x35c5f2482981ae 0x207606b881c9067 0x230a41ac0d71731)) (q (w 0x35c5bc483781ae 0x214606b89d0909b 0x2fda136c0d704d9 0x35c584486f81ae) (w 0x43e06b810e911b 0x260a449c0d717dd 0x35c5f548ab81ae 0x230e06b8b72917b))))) (q (q (q (q (w 0x79a47ec0d714c9 0x35c16441e781ae 0x97e06b825e8593 0x1e0206bc0d708b9) (w 0x67c43a445d902e 0x21d62fa8646902f 0x108a487c5770b31 0x45c3fa49178566)) (q (w 0x1c7638e85b4923b 0x17042df853d0b15 0x171c2578a9c8b17 0x24be17c85ae9257) (w 0x24ee3bf86510ef9 0x1d5c3ac887109f9 0x279414185e49293 0xa0e5df85ed04ba))) (q (q (w 0x2c6058814f02c1 0x153a0a7c4d71241 0x1d821b5c55106d6 0x253e3bf877d16ba) (w 0x17a24a8c6d50b09 0x2556159895384c6 0x272a4acc2631065 0x2e7449b491f923e)) (q (w 0xd041c989ca92bb 0xe4c24889ca92d7 0x1a242d7496d8682 0x1952344c5771122) (w 0x19d4301497b895a 0x44404b498391a2 0x26f643a83309347 0x20a24e8c21f0639)))) (q (q (q (w 0x16d2414c2390a3a 0xe4c4c549f3855a 0x281e45b82dc93fb 0x1a611c80690d91) (w 0x159c39382b310a1 0x13d4248890913aa 0x282a248c53f10ae 0x6542484a0b87f6)) (q (w 0x14fc42b84f51416 0xa5c2b74491892a 0x12442cf8934941b 0x12442e0821f0abe) (w 0xfac19844918a7e 0x18cc32788b7056a 0x2efc13185ed05ba 0x12444bc831305e2))) (q (q (w 0x12444bc83130ef6 0x1792198c491175e 0xc644bc449184c6 0xde457e85669427) (w 0x24242198a4f0686 0x6ac46a89350a7e 0x6ac1898708926b 0x28f603286c8944b)) (q (w 0x2aa41fc87e70325 0x25e418c853f032a 0x1a3c0a443f9926a 0x12cc13186f91712) (w 0xcc45df85ed0ef6 0xc4c18c8b2505e2 0x120431f414987f2 0x2ec4190877b0b82))))))) (q (q (q (q (q (q (w 0x65412582eb0cb2 0x52629f83310292 0xba231fc4f51415 0x18fe29f863f1342) (w 0x65c174849913a9 0x5261fc81490c7e 0x143a1fcc1a713c1 0x27543cb86030cea)) (q (w 0xcc4174849913ce 0x1acc2c2450f9426 0x18242f186d50d4e 0xdda31fc2af0562) (w 0x18fc428842305e2 0x14fc10385a70a92 0x180c447869b0292 0x1b5611f8b148d67))) (q (q (w 0x29ea2d1c5a31495 0x1e3449ac59f1196 0x1a43884a0b8a7e 0x282c29f83770a82) (w 0xc4c2e085bd0b0e 0x14fc35984af1736 0x1a625985a30b26 0x289422182f10845)) (q (w 0xdda359c53f12f2 0x2146189853f10a2 0x219c505c4570f2d 0x1e2a303c7a50c0e) (w 0xacc3948607126a 0x17042de848110a2 0x1a43be87b90626 0x14fc14a86b30b46)))) (q (q (q (w 0x1a625983310292 0x1d04189c2f70df1 0x5f431f460796ae 0xad409081ed118e) (w 0xbdc35e886505ba 0x52410385a70a92 0x17b432782630966 0x180c447869b177e)) (q (w 0xcc428780690c0e 0x5f625787428243 0x16f42ba85a306c9 0x5f431f43658a7e) (w 0x86421188c7056a 0x181c090836505e2 0x98c301869b111e 0x169c2a484b300d2))) (q (q (w 0xcc42878149040e 0x15d44d683f880d3 0x48629f85bd12f2 0x2efc327860108c9) (w 0xb4c1318121164a 0x1a42878149052a 0x1702090c603111e 0x2c9425a8bdd146a)) (q (w 0x52629f83f909d6 0x1dea0bec6250f45 0x1a40a48a250242 0x143c198853f052a) (w 0x62c08f852880d3 0x19e434284a0823f 0xd0c22a87970cc6 0x125c240818f0f46))))) (q (q (q (q (w 0x4865d88499092a 0x1d4c477840d0e79 0x63c22a8797138e 0x12641a184950902) (w 0x4860908bb1092e 0x2caa0a4c5270ff5 0x2efa10cc8b31306 0x37c10c83318c66)) (q (w 0x12543bd846f0f2e 0xc840c740df831e 0xdec04b40df81be 0x1f406885e88433) (w 0xd96081848e80fb 0x123e1b28421124d 0x17b43f6832b07d5 0x6140328bbf0c66))) (q (q (w 0xd9424780a10266 0x61c159826300fa 0xd0c190877b08de 0x37c0c78727032e) (w 0x64c24b84950932 0x6c4120823480fb 0x37e0b68ad50bba 0x1952120c1b70549)) (q (w 0x25721b2c4070852 0x4bc3fa44079356 0x9be142826e825f 0xa92214c88f0c05) (w 0xbd4574448f8662 0x12863cf8572892f 0x1da438682b30db5 0xcca287c1970e4e)))) (q (q (q (w 0x16b42f245a3856a 0x98c20686f90fa2 0x181e28f892a8b5b 0x26f2312c20d03f9) (w 0xae441246b385e2 0x10244048b8c8573 0x1e440383dc8813 0x15461f285508e7b)) (q (w 0x5723cfc6b10f01 0x198a028c04700a2 0x67c5e245ff8bfe 0x214611c87769013) (w 0x1460c380511761 0xe440238b850685 0x11e40380790e7a 0xe463ad8a2b0d61))) (q (q (w 0x112622484511001 0xa8a39ec853177d 0x124c21048018662 0x278c2ad44218682) (w 0x156e30089708927 0x16d2432c44704b1 0x7dc14049358536 0x284e52289e6935b)) (q (w 0x289611c82f105d5 0x28d615a83370b46 0xd641cc8a231719 0x292c52289a69447) (w 0x1a742e34a458a62 0x29661058a8494af 0x11ea246c48d0df5 0x275c1cf83930d5e)))))) (q (q (q (q (q (w 0x20fa357c453145e 0x225c2b14a5b9212 0x5cc3e9833694bf 0xe645d58ab48fa7) (w 0x105c1a1498f931e 0x11f454f814c94cb 0x26064c089d8829b 0x29c61a1841711a5)) (q (w 0x264253cc3f71581 0x2642216c49b085a 0x4145e6449b94ca 0x91411f89a4820b) (w 0x1bf43da42118422 0x298c3c049918c02 0x2a163e4876f0f8e 0x191c2e98a2d0845))) (q (q (w 0x2d343584a938bea 0x1d431a4a9d8f1e 0x17c43da4aa5977e 0x175255fc7691553) (w 0x2b52036c07300da 0x1d6a039c529007e 0xb543c080730642 0x9e4547806d046e)) (q (w 0xa8c14f8671014e 0x1dbc5dd87c7145a 0x180c2f38a9d157e 0x1ce54985c71086) (w 0x117255fc2d5174d 0x1842354ac18642 0x61454281370f52 0xe4560819b0642)))) (q (q (q (w 0x188400785d5007a 0x224c3dd807f157e 0x17d432381d30cfe 0x28b415180d1014e) (w 0x2bcc13c8a8f1776 0x19c454986030bce 0x5ca030c7c70ede 0x2b545768237007e)) (q (w 0x2a3c54a80610722 0x2bcc15180a704f2 0x19c42f388430bd6 0x180c2e386631526) (w 0x28b43e3876f1776 0x1f9c4038a6c80c3 0x2dbc39683590856 0x34406d87970d8a))) (q (q (w 0x17ac3b785b30952 0x9e42ee48938cc6 0x1ac151829f15aa 0x240411f8893045a) (w 0x2a4c33885e70476 0x28b43e3876f0c06 0x344307406180c2 0x29a2536c7971127)) (q (w 0x2c9c0b84a698336 0x13742cb4a8582ea 0x26264c4884889bb 0x28da161c2c308c9) (w 0xde44da49899312 0x8542ef852a936b 0x2a400783ad007a 0x235c2358153151a))))) (q (q (q (q (w 0x19f42fc885b02e2 0x121c32386490bf6 0x8561158bc882a7 0x198c2dc86e50bd6) (w 0x11743a287810eb6 0x1745c0445d96b6 0x121e07585b288d7 0x1a7a295c73d1041)) (q (w 0x171c42188a71632 0x17e625787c08b73 0x275c23d896b0d81 0x19427b87ec8c93) (w 0xa9227bc187030a 0x16d2360c5df01da 0x3ac4c1473d8566 0x1dbc5dd880091af))) (q (q (w 0x28de0b38bb09003 0x1c7a1e7c3c7079d 0x4fc150471f82ce 0x2afe16c8232951b) (w 0x214c0b98ac1866a 0x198c5df85eb0c9e 0x6460c888a4958b 0x1c1c0c8886f1149)) (q (w 0x9c5df4191956e 0xe0a013cab7150e 0x270c3cb8345087e 0x6bc03287eb09a6) (w 0x1e6434f88210e92 0x19e442980270486 0x1ec40fb8663177e 0x17fa013c191096a)))) (q (q (q (w 0x543cb8383080a 0xdcc4e187010032 0x2a540d7811d0bbe 0x20441088a70e06) (w 0x214c55b803700ca 0x99c08b83d5177e 0xbe4347888d04ba 0x2adc01387170e22)) (q (w 0x660c8839b096a 0xd64204842b1579 0x9c1628018804f 0x10ec43e82a08033) (w 0x208a0c8c39b000e 0x1b4a204c7030486 0x11f439b849b10a2 0x20940ba80d114fa))) (q (q (w 0x2efc2f588530812 0x19402480810cc6 0x6443cb8a49156e 0x1c9a204c39b0032) (w 0x279c22887b50586 0xe0c0ca8bbf0c9e 0xf7c45c83ef082e 0x6443cb8a49156e)) (q (w 0xc7c204839b0032 0x1c342e687548033 0x4fc39b81890323 0x9c16282a1022e) (w 0x6444083230966 0x661cd8007156e 0x514013c6f30eb5 0x173437987128587)))))))) (q (q (q (q (q (q (q (w 0x1172161c2c3022e 0x51408b80190de6 0xb160a28bb10e6e 0x9a1c1c3231761) (w 0x1fc438940278e6e 0x9c37987810e8a 0x19403c80811202 0x6639b83830032)) (q (w 0x18ea013c11d0dc9 0xf6a00cc2c50032 0x29f41a8807986ea 0xe6c00382a10736) (w 0x6618f8019027e 0x26bc42b8b7b00f1 0xe6c00382a108fa 0xd4456940798032))) (q (q (w 0xbc4161408190ae 0x233445c88070872 0x105c5d889050f9e 0xc8c1cd808108ee) (w 0x1e4024813f0032 0x215a161c39b123e 0x1e402482c30f9e 0x1a3200cc0190736)) (q (w 0x1f0a03cc0eb0dc6 0x1f143b6877f14c6 0xf6c1ba85608587 0x296c432863b0736) (w 0x11fc1cd800308fa 0xe6c00382a10736 0xd462598880858b 0x1c445dc86510e1d)))) (q (q (q (w 0x198c2f587550676 0x2adc1f18189068a 0x4fc08b80190736 0xd4416281450092) (w 0x198429083868707 0x1d842f084fd0502 0x1fcc3b6876f0c62 0x74c47480eb01c6)) (q (w 0xbc404085c0870f 0x13f417087730a3a 0x1db4318888b0ec2 0x12409f81170fe6) (w 0x74c4748bbf0bda 0xd4400c82c50296 0x13645ac86508103 0x1df44a781b90bc2))) (q (q (w 0x1d0a204c9590f02 0x384204877f0626 0x3c1c387970102 0x19ac2f5869b02e6) (w 0x118c1e386630c06 0xe0c09f8117006e 0x64162814b06a2 0x1d644ac874c8103)) (q (w 0x21f416243878e96 0x6e434c84088873 0x1fec3be877f00de 0x1a6c5df86330292) (w 0xbec06f41498c06 0xd1c3bf8743047a 0x384073816d0812 0x1a6c21c843b0292))))) (q (q (q (q (w 0x2efc30188530bda 0xe1c040876916b6 0xdc1e383510706 0x52c09f81170032) (w 0x1dea040c2c5028a 0x62206fc7fb0a4e 0xb140a2813f156e 0x52c08b80de8293)) (q (w 0x1b843cb876901d6 0xb14024839b0102 0x112c46940df8032 0x223c440875f095a) (w 0x98c3018759081e 0x37c399874d12b2 0x45c3b4814916b6 0x1f3c0a2814b027e))) (q (q (w 0x6416280490736 0xb140a2875481bf 0x1d8436186e48293 0x101447680790c62) (w 0x45c00388d310ae 0x37c1f183450f9e 0x20437087970292 0x52c00c80490736)) (q (w 0xc043724189858a 0x18c439a87610ee6 0x8f4075866a847b 0x52c09f81170312) (w 0x1b843cb814901be 0xb14024839b0102 0x19940b940198032 0x644578bbc8103)))) (q (q (q (w 0xb14027804907be 0x2abc00440198736 0x95c06140df8032 0x52e1218b1c8293) (w 0x166a0c4ca571241 0x291a11ec2b50ad2 0x12e42a742c59212 0xbee2fa869f0d7e)) (q (w 0x16d418382c10bb9 0x17d432388f10eee 0xb7401f82de8603 0xe0e55a80de86a3) (w 0xe1e02d831902c9 0x17b4459832905b9 0x98c3018bbf0bce 0x97e12f892a8737))) (q (q (w 0xf8e1a48bc70cc5 0x1c6a204cc030edd 0x12e42b7440f88ae 0x10fe5c789e68873) (w 0x112e27585d102c5 0x117618b89a10b15 0xcca23bc24d0ced 0x126e13482bb04f2)) (q (w 0x12aa078c5d901e1 0xcc43ea452181b6 0x7bc0fa889c8663 0x7bc0fa884e8a4f) (w 0x2efc2f682df0dca 0x123e30e848e85bf 0x6b22b0c5d90cb5 0xcc21c3c0c5070e)))))) (q (q (q (q (q (w 0x112430743318372 0x15a61ca8a2e8893 0x14ae3d8852b0ef5 0xf3c47985631459) (w 0x19a43db80cb13a2 0x198c4d3815d02c2 0xdfc1db83b90ffe 0x1ed421087e1145e)) (q (w 0x244c2288789032a 0x60419088e70fce 0x1ec04184570646 0x20e0c3800500ca) (w 0x273c2df89010d65 0x23cc2ba87b71342 0x1f9c3da82b50bfa 0x239c191876908ae))) (q (q (w 0x17cc0774181832a 0x23e415180a70002 0xb7a077c1b90876 0x3bc22183290562) (w 0x214c364880f0076 0x3be3b48bbf0c66 0x25604e83bf0129 0x8e400580ef0f5d)) (q (w 0x115c3f38187012a 0xc84191810b02ce 0x6040168185022e 0x2e0c381070106) (w 0x179417888d90e6d 0x4dc3bd82630df2 0x113420284c308e2 0xc8408b800b06be)))) (q (q (q (w 0x20c19181850ed2 0x2e0838005030e 0x61c0c281370325 0x3be03d81968107) (w 0xd7c261800b0106 0x3ba041c005020e 0x25643d840ef8016 0xc8419187690ef6)) (q (w 0x41c0778185022e 0x2c0cb410b830e 0x24c422f83a08303 0x6040c981370986) (w 0xc84544810b028e 0x61c25980ef030a 0x2c08380050006 0xf5c5d8400b8106))) (q (q (w 0x1eba041c00b031e 0x11d41e2851d1056 0x8c010891309a2 0xd1c01481ac81df) (w 0x12cc3d98147049a 0x3fc00184d101de 0x17d435f80230042 0x244c23a83c50442)) (q (w 0x115c3da8bbf10a6 0x25c03282390282 0x1f9c02e809f0106 0x63c01681871762) (w 0x2a0a077c00b104a 0x11d41e280ef0aae 0x27c22b80831226 0x2ec43f3805d012e))))) (q (q (q (q (w 0x20940c7802d030e 0x1a0c3db40ef8016 0x27f418a87b30f62 0x42e178800b1762) (w 0x42c4e889230a55 0x32c10f81ad049a 0x8e4077881702c2 0x17404b809f00ca)) (q (w 0x61c22b87e70f6a 0x20940168bb10106 0x25c3f0800b031e 0x1f9c02e8187005a) (w 0x63c00588251762 0x2c41240838016 0x27c016818e813f 0x8e4402409f8016))) (q (q (w 0x8c1af80950f5e 0x1ed404f83e5030e 0x225c3d987e708ae 0x20c412818f08a2) (w 0x3fc22640238016 0x168204ac00b031e 0x27e26b85cf065a 0x1ecc22b87b507ca)) (q (w 0x20940c78451112e 0x1952077c00b0106 0x3bc3d78577075e 0x25420285bb0f6e) (w 0x115c3da89090046 0x114444b87e7077a 0x2c0418825031e 0x63c2288457132a)))) (q (q (q (w 0xd7c4cc40238016 0x144c5809f0f5e 0x115c3da80ff07ca 0x114444b87b30ffe) (w 0x2ec40418909104a 0x110a077c00b031e 0x70c20287690922 0x13541af84d1012a)) (q (w 0x15dc04f85970f5e 0x17d43db86dd11e6 0x32c07788d50b86 0xef43d9802302ca) (w 0x1f9c3da8897077e 0x2094484845708a2 0x20c1f2818f1762 0x11e2005c1870016))) (q (q (w 0x22011c41d0276 0x2ec400580231006 0x8c1eb818e8047 0x27243db40239762) (w 0x20e5d8841d0276 0x2404ac3950fcd 0x8c0c7800b0106 0x58406589d08107)) (q (w 0x63a04fc0571012 0xa140ee4095812a 0x107453983d702be 0x61c04a8009018a) (w 0x169c5d8818f0016 0x3be09d8008812b 0x8c0418095027e 0x3e2011c00b1762))))))) (q (q (q (q (q (q (w 0x2c00440838206 0x28ba04ac0230106 0x3ec0c2804d08aa 0x3444aa40f9830e) (w 0x1da439381970212 0x25407c877b0646 0x1dc00440958046 0x64c0ca80fb030a)) (q (w 0x61c041800b012a 0x2c011864d0046 0x1cfc0be83128047 0x1dec01183230ed2) (w 0x3e640383de812b 0xd207fc26f02bd 0xd604b809b03c6 0x13da085c1330cf5))) (q (q (w 0x5f65df86330bda 0x5f20c0c9270685 0x42400480a10266 0x1dec19187690016) (w 0x2554393417d812a 0x1dec0be80d101f6 0x2e820bec3230ed2 0xb143f34195826a)) (q (w 0x1ebc1f68359096a 0x65c00582950d92 0x4cc0c2806508de 0x2c38682430012) (w 0x61c0cb80fb032a 0x61c099808683bb 0x3ec00580090016 0xad44794087832e)))) (q (q (q (w 0x266c4bb87b503c7 0x1edc21683d10782 0x198c59a89a10cd2 0x2bfc261834506ae) (w 0xc8c0c2876900ca 0x1e240438007026a 0x3ec005818703ba 0x240429541dd832e)) (q (w 0x89418e85370a7a 0x5740b0828f00ca 0x65c07d8185008a 0x21c09a802303ba) (w 0x88604a818702fa 0x13540cb84571321 0xa3c19189d10abe 0xf141ff815d02c2))) (q (q (w 0x614022804d0442 0x65c07d8187026a 0x8c04a81dd010e 0x115c46a426f82fa) (w 0xf141ff826f13ba 0x584147804d0442 0x3ec0c2804502ba 0x4d401181dd032e)) (q (w 0x2540c3817d010e 0x1160be81970fce 0x1ebc1238a3d07bd 0xee41e183bf107e) (w 0x1da43f380090216 0x77402281950646 0x2540be819701f6 0x116011800b030e))))) (q (q (q (q (w 0x254a043c2f90dd5 0x2dfa04ac6f90652 0x120c270410b8632 0x193c35f86e9065a) (w 0x2efc2fa88f30dd6 0x1edc17c87b307ce 0x225c1de87b5134e 0x242422887e708ae)) (q (w 0x1e8c3bd8825031e 0x4d602287890046 0x63c41283f10fcd 0x269209ac135008a) (w 0x6cc17a82f912be 0x2234257892b04f2 0x1ec40fb82e30ca2 0x180c34d81d31072))) (q (q (w 0xe3c42f41618256 0x4043aa834502c2 0xe9c01187a30ef6 0xd0c09a8825005e) (w 0x1ebc3da845508a2 0x12b41ec4101808a 0xd1431084c503da 0x1a6c3ef8a4700ca)) (q (w 0x229a0b0c1b90c06 0x5843d88ba316a6 0x214c08087690372 0x1ebc3bd8187177e) (w 0x1154228834300ba 0x1145d88135104a 0x1a1423488a08203 0x198c32a84811342)))) (q (q (q (w 0x31405f84af02ba 0x11c52380090f62 0x174080840510ca 0x1dec3d187af0686) (w 0x61c22884551762 0x4d441280230016 0x11e022818f008a 0x24ba080c045031d)) (q (w 0x7dc2a241618aee 0x74c474817d8f62 0x159c1258940832b 0x165c3fb84d50f66) (w 0x15dc41284b3026a 0x1ba40b081950a3a 0x17d436e87b70f6a 0x1e8c02387890f5e))) (q (q (w 0x656022877b0046 0x1e243d1817d0ef5 0x11543f389a1133a 0x74c474819508a2) (w 0x1140118bb10f5e 0x63a023c101008e 0x11e022804708ae 0x1edc22b80870f69)) (q (w 0x40624089a10ef6 0x2243db853d04a1 0x8940e9885b02c2 0x5f600581870a3a) (w 0xf141bf8a4d09cd 0x11343c4834502fa 0x29743bd87a30f6a 0x5740b28457017e)))))) (q (q (q (q (q (w 0x11541a1810100ba 0x4d40228023030e 0x11c22880f7000e 0x2ec40228825018a) (w 0x28844d140bf808a 0x2ec40c38a2902ca 0x120404340f7904a 0x4d407b89a10f6e)) (q (w 0x1ed4011877b08aa 0x2fc004805708ae 0x1144128bb10016 0x268444887b681ef) (w 0x1ec2080cbb10902 0x27c28e853711c6 0x216c08083c51432 0x1dec0c381d311d2))) (q (q (w 0x27e4128bb100ae 0xae40268a210f12 0xd0c01187a3026a 0x115c3da845108aa) (w 0x11400580bf0012 0x582026c0f705e2 0xf12080c51d15ae 0x20945d8805700a2)) (q (w 0x28fc0ac809e80a3 0x42c3db810100a2 0x25c3c480310222 0x3dc178804d01ba) (w 0x241a187b500ae 0x2ec4412877b0f46 0x2fc228845508ae 0x114011800b030e)))) (q (q (q (w 0x1140c78047026a 0x32c186815a8047 0x11e13882ee808b 0x4f40ff804d863e) (w 0x16c18889070012 0x8c00581870356 0x1464128bb1031e 0x61c01180450099)) (q (w 0x16e18f8022809b 0x1ed402d886111e5 0xc543db818f08ae 0x1c0268bb10046) (w 0x8c0c78bb1027a 0xeec1738a28809b 0x2d2c06683750686 0xc4026804b012e))) (q (q (w 0x61c09e8045035a 0x20945d8818f0046 0x7845eb404b80a2 0x5740d6803107d2) (w 0x2409c80c5008a 0x8c00581870096 0x1444128bb1031e 0x2c02e87e68017)) (q (w 0xc840c78bb1104a 0x2184198400b8046 0x8e19187690646 0x4dc022c35f0985) (w 0x1ec0cd8107030a 0x12c4ac87b88097 0x1ec0cd8185022e 0x2a8c0a3404d820e))))) (q (q (q (q (w 0x1143fa84b303da 0x45c09b8023009a 0x1ec544819b030a 0x1361908009020e) (w 0xc8c026804b0ed5 0x112011c0090046 0x22141d04045820e 0xd1400e893b028e)) (q (w 0x1df40dc84c30966 0x4dc0118761008a 0x1ec0838a89030a 0xc84191819b0012) (w 0xe845fa8b3e8047 0x1741e0815c808b 0x297c2b283790686 0x9143d9404b912e))) (q (q (w 0xd1c11c804b009b 0x2efc4298045028e 0xd8c2598419016a 0x66c04180050646) (w 0x29a403f80650266 0x26d44d040458206 0xbc40d7815f14aa 0x214c12286f3046a)) (q (w 0x20c00587b3177e 0x29a403281330336 0x14605a84190206 0xa2c57083e907e5) (w 0x5740ad81ad05e2 0x234126824b136a 0x144025808f14c2 0xc8c0058419016a)))) (q (q (q (w 0x40c53481330336 0x1461908023008a 0x211c02dc28502b5 0x12e0c0804b00ba) (w 0x225c49f85411089 0x31406380c908c2 0x12c21980fe80f7 0xc8c0cd807b0186)) (q (w 0x12e08181330642 0x12c3d988610d61 0xc8c005804500a2 0xd2011c0230642) (w 0x242406740358432 0xc0cd80350336 0x42407d805700ee 0x2f402f40238046))) (q (q (w 0x24059826b035a 0x2b0401c861e806b 0x214c2fa86470d3e 0x18d45df4045977e) (w 0x207c226404b848a 0x7bc14b82dc80a3 0x1fb403685dd15de 0xcb415882af0652)) (q (w 0x1014220405f90a6 0x22ca03dc47b00ef 0x197c1c5408381d6 0x494335408d8bb6) (w 0x440098650812f 0xfc02082808027 0x2d60e88bca813f 0x1eaa05fc2f9122d))))))))) (q (q (q (q (q (q (q (q (w 0xbd430840c391a2 0x32624a873e818f 0x179c33a823d0881 0x177c30940cd8dbe) (w 0x3de3f287a2819f 0x30e33a80cd0185 0x13542ce87ef0fa9 0x406075885881ff)) (q (w 0x1e94081cab11305 0x1e5c46b8768820f 0x1d7c17c86b68217 0x4ce4788a8e8223) (w 0x4d611b89c50469 0x93a09bc2f91119 0x220c587858d0352 0x566298897905d6))) (q (q (w 0xc6419a88f70359 0x5860ac82f1062e 0x1eda0bec2e914fd 0x6563b4818194c6) (w 0x1eda0eec0f70a51 0x12c42e5865515b6 0x12043d885e10d2a 0x11a41c0812901d2)) (q (w 0x1ed4206831b06b6 0x77400587970ef6 0x17ac0e9867f096e 0x7763d186630cf2) (w 0x2fb20f0c0651125 0x1e5c3e880e3165a 0x194035806f0c1e 0x1c8c40e868501a2)))) (q (q (q (w 0x1dec0ffc12b0cc6 0x8660ee878909fe 0x69454a82c10b69 0x99c12e82f515da) (w 0x20742f682e3111a 0x15743c8878d177e 0x8860ee81670eea 0x2fb41bf86cf07bd)) (q (w 0x194033860f0f2e 0x1c8c40e867f01a2 0x1dec11ec12b03a6 0x1d8a10cc2190442) (w 0x296a110c791146a 0x91e52289c7147e 0x1e0c22188f30f09 0x1c8c0f0881c84df))) (q (q (w 0x9c633983e083c3 0x11443f388b9148d 0x19445342858e62 0xa2e26983e1035e) (w 0x165a10cc2190f45 0x132c37784d50dbe 0x15dc28e850b0b5e 0x287c0d780fe851f)) (q (w 0x14c40be40ff86e6 0x11b451c882082fb 0x223434288530656 0x5f43d88663177e) (w 0x2c8c3bd812101ee 0x7743c48a3707ee 0x1e8c2068167104a 0xae610c800b0f2e))))) (q (q (q (q (w 0x283c264828f07b5 0x57405e82ab0ac6 0x23c0458a4f11d6 0x31407a83f7022a) (w 0xf6c33e8be8811f 0x17242cd83450dba 0x24138808f055a 0xfdc44481871482)) (q (w 0x63c0058797081a 0x23e3da87b70aee 0xbe4047888d0f61 0xae43bd812b0f6e) (w 0x28dc0b388250f46 0x23e10c81dd0f12 0x7763db81370f61 0x3ac3bd80f70129))) (q (q (w 0x2c3cb808f0ed2 0xe24164408f8432 0x4ac29487888433 0xa3e3bd82718f46) (w 0x12a15ccad50bb9 0xb1629484ab02de 0xbd4188c1f70c21 0x174c12281ff057a)) (q (w 0x2efc32788531022 0x1ecc14a83c7096e 0x1dec147808f0f6a 0x7843bd41ff8f46) (w 0x1e8c0ff828f0216 0x78604787b28217 0x188c11a80d11605 0xcb43368257149a)))) (q (q (q (w 0x214c0b382ad0652 0x15ca0ffcbbf1016 0x3a416a85e115b2 0x91431185950466) (w 0x12dc0b381ff149a 0x202c429864f0f2e 0x252189c00b177e 0x4a4189876901d6)) (q (w 0x1a14365831b0702 0x198c0e9880b0cf2 0x1e8c07b840d177e 0x2c3cb87890ef6) (w 0x250a04ac1e10216 0x38c41082330086 0x9144c1816d01d2 0x214c342846d0756))) (q (q (w 0x10345df86630fa2 0x1dec1e3800b0f2e 0x23c3d180f70f66 0x1122021c0950216) (w 0x32c404408f80ca 0x2b14121870c812b 0x42e0b3877b0b8a 0x5cc094c22b0dc9)) (q (w 0xbc423d8777022e 0xd0c46785c1085e 0x280429888f510ae 0x2be20f0cbbf1016) (w 0x1bc3c98ab90266 0x1e542d7413380ea 0xbe42bb88f10dd6 0x2b0411f823b0f6e)))))) (q (q (q (q (q (w 0x2efc429864f0266 0x2be2189c5f50dd2 0x5cc3c982f90252 0x1ed40f083130a52) (w 0x42c5df880b0ef6 0x42e2a484ff0086 0x1862094c1670649 0xc4c29441e18bbe)) (q (w 0xc5e16287b28627 0x1e2218cc5f10ed1 0x42e085831b862e 0xe64298887f172d) (w 0x2bd40a6431d8032 0x5363bd82f902ce 0xe0c08b83f70321 0xbe40a689d7145e))) (q (q (w 0xd5418e87b70ef6 0x641cc81670f6a 0x1cfa0a6c10b0086 0xbdc1ea8b9501de) (w 0x1ecc02586f300ca 0x641cc814d0ef6 0xe0a077c0430216 0x332085c87f10ae)) (q (w 0x6bc5bb40cd81d6 0x1edc17c8890829b 0x1ea0c8c4810242 0x19e42f58623022e) (w 0x7fc479407b8cc6 0x5f43db807b02d2 0x7ac2fa86e90322 0x1dec0c787970086)))) (q (q (q (w 0x2c4128bb10f6a 0x5f607781670f12 0x12541b385810f6d 0x7ae5d8848113ae) (w 0x184c0de84e30df9 0x38c07481ff0bbe 0x8d40fa807b02d2 0x7ac52682450466)) (q (w 0x5f43d98bbf10a6 0x1e5c02184b7052a 0x1e2400587b50ef6 0x254a03dc0ef02ce) (w 0x5f63b4860101d6 0x2c3bd879700f6 0xfd41ed407b81de 0x275c50d41ff86a6))) (q (q (w 0x10c03d839903fe 0x3bc4128bb10016 0x199c294407b82ce 0xc763bd878901df) (w 0x1dec3d88a4d114d 0x270c0d78bbf10a6 0x275c03d84b502ce 0x1eda18ec043063a)) (q (w 0x1ed45d88495010e 0x59c240831d0ef6 0xdc44e40878086 0x70c004823f0476) (w 0x38c07482ab0eee 0xa3454c82f101a2 0xac2df871f04ea 0x105c20d842f0f2e))))) (q (q (q (q (w 0x26ac1a1402b8086 0x280449b802b13a6 0xae03d84b50086 0x1ec439f811d1119) (w 0x1ec3bd802b0e6e 0x11740d6402b810e 0x12d450082e9080e 0x5406781bc851b)) (q (w 0x49c09188210396 0x14a403a84ab114e 0x214c14a84b70626 0x542d940cf977e) (w 0x4cc55c85b9002b 0x1bfc3728a8f04ce 0x7dc17c8af911e2 0x191c067878d0f26))) (q (q (w 0xa342a487b50bea 0xac3bd84b51296 0xae021807b010e 0x26ac5008a65126d) (w 0xbe434740cf896a 0x1e0c3b887cb04c6 0x1ec2fa86470586 0x65413741338056)) (q (w 0x10c06781338266 0xac2fa8647010e 0x28044ae40cf80f6 0x17d432380cf0266) (w 0x21c03d80430056 0x21e526804a8057 0x1672015c02b0635 0x229c19681af159a)))) (q (q (q (w 0x1b7425a80750a56 0x33e5df88530bea 0x2c3bd817d0f2d 0x1ec406787888267) (w 0x1ec015877b0f6a 0x147446f888c8057 0xdfc5618507022e 0x215c1a18a9f0836)) (q (w 0x33e1fb828b06a6 0x259c45b88bd0e2a 0x2efc42987c30f06 0x12d44b28009020a) (w 0xcbc163417d8032 0x744347823b04ba 0x1f2c17c8af913de 0x74c32388e902fa))) (q (q (w 0x28408287970bea 0x12d414a89650012 0x1f0c3c180430032 0x13bc012417d80f6) (w 0x7cc16e4195943e 0x44158864305ea 0x1a342548971024e 0x17b40ca87970202)) (q (w 0x2efc13185eb0bce 0x5f43b886630c06 0x1ec25a87830f86 0x64082800882fb) (w 0x33c386410592ca 0x214c4b381f7117a 0x644b28009020a 0x122419c84e4819f))))))) (q (q (q (q (q (q (w 0x1c6434586a3023a 0xb041d881a50c0a 0x23c437582ff0b5e 0x1edc17c857713de) (w 0x1ec400480a1019e 0x118c25b89650ef6 0x15240218019096a 0x1ba436e8bbf0c9e)) (q (w 0x5f40e988e90bea 0x3fa067c07b0056 0x1da207fc769056a 0x12d407f8797019a) (w 0x5f4067877b0c06 0x1ec2067c02b00f6 0x9f43bd82f50622 0x1ecc35882450de6))) (q (q (w 0x2efc42984b7052a 0x20a082c07b019e 0x4143bd87690c02 0x2dbc3cb86030bce) (w 0xac03d84b5019e 0x2ab427684ce8107 0x2e0c20d88b90686 0x106c0a440cf8276)) (q (w 0xbc402e83430d1e 0xa2c0af815d06a6 0x2efc37488530322 0x61c25a80f50bea) (w 0x63c06287b10ef6 0xfdc44480090276 0x4cc5d88019104a 0x59c3da802b0086)))) (q (q (q (w 0x2232082c08300f6 0x57c41082f102d6 0x24062813b048a 0x4cc0f58853003e) (w 0x1ec408287b3177e 0x63c3bd87b51762 0x1ec0b38083030e 0xae021802b0032)) (q (w 0x2232021ca01019d 0xb143e3408385e2 0x2ae454740cf8f22 0x1e8a082c1731582) (w 0x2c04446410f821e 0x2c5c3c641498a52 0x5f633185eb0f4e 0xb24281807108e5))) (q (q (w 0x43c4df881d12de 0x1e8c07b89f10f12 0x15242d3817d10e6 0x74c47484b31312) (w 0x9a038c77b0056 0x12cc5c3402785ee 0x5220bec02b021f 0x3bc0b3878d0c7a)) (q (w 0x412077c17d0ef6 0x293414188a70376 0x24dc20287b10f5e 0x191c0b380ef092a) (w 0x214c33185eb0bea 0x28040be877b177e 0x28d2038c02b00e2 0x292a077c78310ea))))) (q (q (q (q (w 0xac259814993c6 0x2924538417d80e2 0x140c1648472832b 0x1c8c40e800f0502) (w 0x6f628188c50762 0xf7c1fb8b430e19 0x19447481bd06fe 0x198c40e81d30d0a)) (q (w 0x152443987a30f62 0x5f403885a70056 0xdfc4d641bd8ef6 0xd7439f4195832a) (w 0x14ba0f5c117023a 0xa0417a83ad0d72 0x7dc44684fd15da 0x169c0ca879701c6))) (q (q (w 0x74c47487b10a92 0x198c2f581730cd6 0x74c44788e903d6 0x280443987b10c06) (w 0x1c40be877b037a 0xeac54d40718056 0x3c3e88be101c6 0x163414482aa82fb)) (q (w 0xbc420582ad0a3a 0x1bcc3588831035e 0x1afc028834510da 0x194301869b0bea) (w 0x3440be87970632 0x1ebc3d9881d0e46 0xf1c3d180f70f6a 0xac331868504e2)))) (q (q (q (w 0x1463bd84ff00e2 0x33e259817f019d 0xc6a043c167010d 0x12541c1419580e2) (w 0x153401383e50e7e 0x144c28d851d03da 0x135c35f81950732 0x1dec3d787b30bea)) (q (w 0x1c401584b3019e 0x99c30f405180a2 0xb8c035852305e6 0x20740a788310de6) (w 0x1dec3da87af0f66 0x17d435f87a30f62 0x2efc2f686030d36 0x33e015807100a2))) (q (q (w 0x1daa0cac3110f71 0x2b3a0dec7bb0be2 0x6cc14082f300d6 0x1afc41881f70de6) (w 0x5cc04383c70bea 0x1ebc3d981eb029e 0x21cc3d8877b0f6a 0x223c47480cf08c6)) (q (w 0x180c0e985eb0d36 0xac03880510cc6 0x16bc160885c80a3 0x27bc57c88f10b62) (w 0x1ed43db857705f2 0x17d432386e90ef6 0xd2c2a484ff00a2 0xa54137407180a2)))))) (q (q (q (q (q (w 0x7cc2928504810f 0x7ce30f85b8819f 0x7444df84251079 0x1bac47884dd05fe) (w 0x1b7437488e90846 0xbe457c86550c8e 0x1edc2bb85f503a6 0x1ec43bd87b50f5e)) (q (w 0xac028807110e6 0x1414583828080a3 0x1aec36c858505aa 0x223c17982f50bc6) (w 0x72c0c440718c06 0x108c2da807103aa 0xf42ef4071895e 0x19ac0b98281001e))) (q (q (w 0x161413382d705aa 0xbd42f181a50db2 0x223c33185eb05e6 0x85401341cb8c06) (w 0x154c10982ca804f 0xaf416083271056 0x17ac013421589ae 0x97438c40278cc6)) (q (w 0x9c6335866d014e 0xb5c37584250d11 0xf82141c12b023a 0x2e0c39f42899172) (w 0xb061838776851b 0x2bb42ea8a950601 0x17d432388f100d6 0xb2e54a8334858f)))) (q (q (q (w 0xf4c1d480410119 0xe740a3408d94d6 0x5da16bc8250016 0x1a1c2ea801301d2) (w 0x172c1b282670916 0x1ec44398a31094a 0xeac305878905ae 0x1a144478bed06fe)) (q (w 0x198c30187d10bd6 0xac3d784b30316 0x10340b387b50ef6 0x3dc028800b0f2e) (w 0x1dc4e441778f46 0x198c33c800b0f2e 0x1de0b4811702ce 0xb5e00587e30f2d))) (q (q (w 0x19542b784dd0505 0x15dc0c8838310e6 0x223c2fa86e90dba 0x1e2441283f70c06) (w 0x5a403b87b705ae 0x6463da81670f5e 0x12cc3418a170f61 0x6443d987b70016)) (q (w 0x1edc17c82d70f12 0x1ed43d7816900ee 0x5a62f5862280ef 0x5b41f1837f123d) (w 0x1dec03b866302d2 0x1e240bb818b0192 0x2c3cb802b0f5e 0xb341c3416980a2))))) (q (q (q (q (w 0x2cec07a8b45022a 0x7c004813b018a 0x20945d8818f030e 0x3240b481330032) (w 0x5dc0b3818b0f6e 0x145c3d8411580a2 0x5b41f1837f0a02 0x15dc2d7851d0fc6)) (q (w 0x1ba400587970966 0x1b940f687af0bea 0x2abc0ee416985f2 0x1bac00f84810012) (w 0x6417c85a70266 0x1dc08a81690f12 0x144015877b0f6a 0x14cc4f3401f82ee))) (q (q (w 0xdd45ee402b92ee 0x1e8411c877705e2 0x161c44b4051905e 0x1de298882f14ea) (w 0x11dc0d689f513c1 0xdb208ac4eb17a2 0x13ac08a8897089e 0x4ce4d08aa6822b)) (q (w 0xcda0b4c0eb11f9 0x187a0b6c2b10492 0x2b820bbc1270246 0xe4c4f3419188a6) (w 0x9260c8847d03bb 0xb92141c1c3168d 0x26c41a28857088e 0x2e92166c4b50996)))) (q (q (q (w 0x1462758051096a 0x112a16bc239087d 0x27bc171c239055a 0x14dc44d42e59182) (w 0x11f2174c9e70b3e 0x77454f42ff930a 0x4fe09f856883bb 0x231c5b3821705d5)) (q (w 0xe944a242179712 0x5da180c2f110d6 0x15920bbc8a704ba 0x275c27a83cb1052) (w 0x206c00443118902 0x20d424a81dd0627 0x1dc14182390e1a 0x293416684eb0f42))) (q (q (w 0x7c275878902ce 0x15644e68162859b 0x22ec348802b00aa 0x774004804f073e) (w 0x64427582490506 0x7dc16b862c8057 0xbe4526802b0f62 0xa3c0b382cd0f6e)) (q (w 0xc4a015c77b003e 0xa3439f80c9083a 0x14b2027c117023a 0xdac4f386bb074e) (w 0x7bc15d82bf0bc6 0xa0c027882d0fa6 0x1b1c2d384b70b26 0xba427f82450c6a)))))))) (q (q (q (q (q (q (w 0x48c06c889c809f 0xaec15f82f5024e 0x186c316882d102a 0x1c9c02787b103ee) (w 0x59c22b8a4d048a 0x1abc3d8404f8f66 0x2f2441081170e7e 0x1fa4526824502e6)) (q (w 0xbe42e986470bf6 0xac3d9804f0f6e 0x1dec147801f02ce 0x14417287b68057) (w 0xac18b85f50c8e 0xae3c4877b003e 0x14a43d8887303d5 0x223c259877b042e))) (q (q (w 0x5dc4f2404f8c06 0x21cc13880cf149a 0x7441a189bb0f62 0xbe457c89ef089e) (w 0x59c02787b708a6 0x17d432384b30f12 0x2efc2f688530ef6 0x1e2414783170f5e)) (q (w 0x7c01581d311d2 0x23412e89e480a3 0x1ff429480e9020a 0x13c3db82f9149a) (w 0x17d4323846302ce 0x214c33485eb0ef6 0x19e44728bbf0bda 0x1e243cb83490cc6)))) (q (q (q (w 0x23a402883170f5e 0x1e24147802b03a6 0x1dc25a81148057 0xac094404f89d6) (w 0x15637f87be80a3 0x1dec3db8b2109f9 0x32622780dc811b 0x33e511883b1779)) (q (w 0x275422d8a7b12d5 0x23fc293891c81b3 0x6c4202841104fe 0x4042b9856f036e) (w 0x180c2f485e7111e 0x275a06ec0eb04c6 0x15d42f240e997ce 0x4760b58abe822b))) (q (q (w 0x15cc2b784270829 0x12ac4ec82a48253 0x97417e868e82c7 0x3842b0834e82ef) (w 0x97a0c8c0eb01ce 0x96c44f41d18c0e 0xa9403781dd84ca 0x92630185e70b66)) (q (w 0x96c0e8834d113d 0xa9449d84db04ca 0x1d843be81b9129e 0x180c34d85e70efe) (w 0x8242ef8bd883a3 0x5bc31086c9007e 0x2492138c0e101ce 0x21fc08585311366))))) (q (q (q (q (w 0x5141cf82a08217 0x114c0644145800e 0x9fe25885728193 0x15cc20289930501) (w 0x1662141c603111e 0x98c2bb87d50872 0xa3e0058796851b 0x7604e801d0305)) (q (w 0x1d6a04ec52705b9 0x28ac3ab875d0b9e 0x43e0878295003e 0x43c0c1c8f30ebd) (w 0x7c3ae82951456 0x1df42e78780821f 0x15c441342bb856a 0xaec1318bbf0c66))) (q (q (w 0xaee2598b870f6a 0xa3215fc26100bd 0x192c31586f50dbe 0x1ebc3db8a630c8e) (w 0xa3615d82b50ef6 0xb6c0c280650c41 0xb5416f42cd822e 0x34407682cd01ae)) (q (w 0x18cc26f88270546 0x1efc0dc8bbf0dfa 0xad414781870f0a 0x43c14682bb03c6) (w 0x251c4f340d78f6a 0x1bc50e410f8966 0x9840768a1c851b 0xb5415dc1b9054a)))) (q (q (q (w 0xb6e14a8324859b 0x1b24407803b14b1 0xaec57442df8efa 0x9f416f826305ea) (w 0x914379816d0d62 0x18cc42985f50c8e 0xaee301888f177e 0x251c4f387970f66)) (q (w 0x169c2c984ff0966 0xa5443042df81ae 0xba415d879685d3 0xba62d385930d62) (w 0x98417ec0ed0ba9 0xacc39684570f2e 0x1f541528aef109a 0x1e045dd878f0812))) (q (q (w 0x214c14a82e90f76 0x13fc16f8bbf0c66 0x29c0f042df81ae 0xec007820b03fa) (w 0x203c3ea829f0546 0x2ba2174c1b90d92 0xbd43ea82f30362 0x1654174877d04c6)) (q (w 0x24c1f04313848a 0x230c2a783e509aa 0x1940f685150a3a 0x251c12286c9101e) (w 0xb740f78ae8862f 0xc5c3be82630633 0xab419482b1055e 0x191c2d384ff0626)))))) (q (q (q (q (w 0x18cc42985f50d7e 0x180c4478bbf0bda 0x35c2c984b305be 0xba42ca43178f66) (w 0xbf42ee431b848a 0x98c13081ef054a 0xc6c15882af0ef6 0x6e4364880f0076)) (q (w 0xc6217ec24509fe 0xc4c19482b1055e 0x13fc17e877d04c6 0xa3c2d380d70b26) (w 0xafe15f87d485fb 0xbf43c08bbb0f1e 0x214c2fa8647052a 0x223c5df85ed0c66))) (q (q (w 0xc5c16f828f0c06 0xa9400785d485bf 0x17740dc86c904c2 0xd4416e81ef15d2) (w 0xc4c19482b1055e 0xbf6131828f048a 0xe644c7898501bd 0x1d6c57d875e8627)) (q (w 0xaec5058730862f 0x191c2c98afb0d56 0xb7c1a543198bea 0x16b40958754863b) (w 0xcbe3db828f0f46 0xdf405184811451 0x45c28a80590a3a 0xbe437f86f903da)))) (q (q (w 0xb7c3bd82630f6e 0x1f22051c31d0966 0x214c2fa864705fa 0x223c5df85ed0c66) (w 0x39427b43318c06 0x17b4319828f01a2 0x1a54208827e866f 0x178c2ee85d504ff)) (q (w 0xabc0dc81b70673 0xcdc2f482a50562 0x1be41a881ef022e 0x98c19882f90dfe) (w 0x17b444780a30ef6 0xa3c5df86030c66 0x35c2c984ff063a 0xa385be)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(5,1761313),(6,136903090692231),(9,58830784421895),(10,175657979733983239),(12,14698537099),(13,15436406921),(14,4726370954754116574936580775616654),(15,16644522015),(17,118208171581585),(18,8523413693780991590568),(19,265739318197477405),(20,55315034689386229911437448),(21,927843790100889631),(23,936862535705043083),(26,626459624078972236524669714566),(33,42041866001036592835398797982682030227),(34,2089234281818564469141735863443474),(35,56826413423925238221193362),(37,62124554706958),(38,1966129),(39,9335174030110903353489),(40,113262180171807),(42,9298194897142962077738),(44,9298240006267967348906),(45,54710497992602620552970380),(47,1072150977612830373816752676882),(48,74962256185607575356833823),(49,1135039063399309484),(52,139104395567159),(54,213860313350159),(56,7342539321923554608830255066447904),(57,9150666050928169631776),(59,9335174030111172001937),(60,26297162157928485549760538),(61,1117021915707818015),(62,139103053217825),(64,17594266632206),(65,103911029956634),(67,1135043458021933111),(70,109417084915129655837417570),(71,1040449725315358735),(72,66498631664601462463430801),(73,9335174025161289031864),(74,66497598507309101627875467),(75,409845160357314579),(78,777444480735463047443096158214),(79,58830448975883),(81,1080993118621745207),(88,4462669911486872350414054800588938),(90,166030081343529),(91,120960977133715),(93,1121528813870399654),(95,562982392705581081),(97,15533275522623636693014),(99,6125540258509114407266811015200810),(100,1121523315238363278),(102,1896081969415381023),(103,9187564045425673199823),(107,1117021915640709175),(108,75264524660127664608821401),(110,581898014790146077261855907871),(111,1058466873409659014),(116,1058467423165472925),(119,626472622171607617806698733600),(120,25993897478173524536410118),(123,119859249930267),(124,954876934013198478),(127,69823804979453883109548091),(128,11437373171306787553311),(129,8486322015906839617623),(130,6491118875392635957800618090938374),(131,8486484158691322675287),(132,716158662482206859),(133,1139543212648259791),(134,121509995208846),(135,9335174026812301435087),(136,76171477040524195503800350),(138,16442343474),(142,91276150149420263764385819),(143,50033080918045),(144,1139543211708235809),(148,111838108754749273594544146),(150,12618036867212570648598),(151,409860005375066123),(152,27202970889757340920266758),(153,1139520668767199389),(154,11142914413086481104910),(155,68726657867802),(159,986401031759044747),(161,127008760782983),(162,1058466323317907595),(163,1058470170803519626),(164,1139543212648317135),(165,166031557738513),(166,166037463900202),(167,13208413754460539248678),(169,436943330585811472800078855681969345478671),(170,66800826086393288456257672),(171,1504245711217672223),(172,76473708761182573554008221),(176,792358098851404558508993257504),(177,6288116491816483679071803713773590),(180,981902372349861919),(182,1441214006856851488),(184,1288047087694594070),(185,1288047087694594062),(186,1288047087694561294),(187,68726657867829),(188,1139531116543705242),(189,15638102220),(190,57491260978446982744628226902831849487),(191,1058470171944542394),(192,11807051180804623753248),(193,1134993975636590622),(196,58830852251686),(198,941365585442832528),(199,10604445729),(200,23576710133417695275835402),(201,10470228001),(202,50183103494211076549645555246727299116),(203,10201727009),(206,1441220604194979857),(208,69521278119894782356971552),(209,111234457600773039487164461),(210,222104838832168),(218,13208413748962376736809),(222,8855473083358559125536),(229,2515315928804617135117227992023071),(230,1612345298024603689),(231,891425031574052344718489616454),(232,579425458483194322510716289046),(233,416),(236,9187564045975429071030),(238,3947850957793781940230),(240,164378196393990),(241,8389599287),(242,127006882013353),(243,515045622238861879591110434838),(244,128103306305670),(245,7505387898412198918648130183618587),(249,2170472861072396022579906656485386),(253,9150287688078612226075),(255,1040445326933696657),(264,558506282278354993),(266,911161350079068966706804662329),(267,1139543212648317114),(268,6693457639999320171120349900070922),(269,70729835063185730297741448),(272,6490997545790706143291930548224032),(273,1824007880823758854),(286,72846303959838616193335327),(288,1396146124410241031),(291,9335137998015349579983),(292,264935792723691235196549718038),(296,72543223797119520225738892),(297,1139531115805499549),(298,1139531115805270173),(300,126458200121478),(303,4575274472069711347750),(304,11437373171306787553299),(310,2751725593),(311,1135043458022948922),(312,32040334510305874335195159),(319,123324084668744362321395731),(320,58830449360938),(321,8080367517457847828522),(322,623994626251401542333050617880),(324,1085484072321990798),(325,747785607533317614725862613051),(326,6125438744705404007011740865937423),(327,704545),(328,136904768463029),(336,986405979695562898),(347,1396182408629731369),(348,16624648679265192862998538),(349,4665414760015626494566362826334240),(351,8783060878420805621801192805154849),(352,68722698330144),(353,792357796619918102712984354848),(354,62127708831775),(355,37783396119155231135227910),(356,409868250168680467),(357,1819630175345082400),(358,422000315428108184450040054416680165924904),(359,9335043406478376927403),(363,1121528813870309425),(365,12483543095),(369,9298280541963483029553),(370,792357796656843140792981086240),(372,767614102167490322867054633008),(373,1139543212648005808),(381,4169450606049607680042),(382,276896103710351863370182180962819162836304015143657505),(383,76171182131347190535766170),(384,5132066196709703857089150549016637),(388,1135033560404377661),(389,37478951172067865624117276),(392,5050916745209433633302956179152928),(393,9298240006267967594703),(395,9298239963925561212958),(396,5111783783779882391813240555757600),(397,792375328036005895255970218039),(407,9298140884733759250465),(409,175925887434784),(410,175925887369248),(411,130872086731485829698691095),(412,61478944993036410268346797049675595782),(413,1288047087694594065),(421,138554572750880),(424,1414163272303001611),(429,10551947481162623213590),(437,7464223873909382567510261274902572),(439,12618554831202262114374),(441,1040455773166624934),(443,1139543212715114672),(446,138554573168781),(456,9150666024536668110878),(461,265742617403465750),(462,8671005660219421368459),(466,1139547609620979900),(473,113813212414094),(492,129207784546474),(497,463918595677175822),(501,94912114091322507130232881),(502,8523413693780991590534),(508,9187564043226314096813),(512,117112015798416),(513,1116976278861160472),(519,1121514515318685720),(529,4026990624),(532,371),(538,75264524642103368145567896),(544,188022327492630),(546,1540278906820018198),(548,1040449725315358862),(562,1441254145809383456),(563,9335137998013873062076),(565,61964384938171274156474513),(578,563013732679770189),(579,391843406298734606),(582,626472924366164547869290889416),(583,1035927973544738838),(585,1085496717980836020),(587,61479310120980861655055242699146149928),(589,792374110107909430037184716818),(590,76171514195260712118812839),(592,13651631037323959394354),(593,13651612981694099316791),(595,481941790816591927),(596,10551929453568162258958),(597,43432857034774),(622,1693419988130259017),(635,71950834716045003085969875607660797970),(637,76473708761182573486997692),(638,1630362445917470779),(647,12215058576),(656,355814609279770649),(660,43432857034778),(661,128655343091726),(666,936862531476611143),(669,1058458625931321514),(673,9335174029561348718773),(674,13355924651156800397354),(677,1044962122311057585),(679,1657386792527921200),(680,1657439569421631536),(682,8539201488538781780368222090264616),(685,93700901424897285605965855),(696,15435489319),(700,136904701452454),(702,113808983597131),(703,1666400588180938805),(705,1085481871217631337),(706,112443752373287389384572978),(711,76473708756678421285077164),(714,175929444237368),(716,1693419988130267192),(720,62129386946608),(721,1441218405239021600),(727,1711436585663037500),(729,17594266599438),(730,3758489632),(731,9150666053128802877545),(732,32340942624702301068320786),(738,113260302041103),(739,424),(745,175929444237344),(746,213856219643910),(747,8486466158039661658246),(749,218254266155014),(750,213308745809960),(751,222652312666118),(752,224851335921670),(753,224853617901608),(754,7785300018),(755,3449143),(756,30790016974870),(757,3514655),(758,3547451),(759,7261726632732959085979889155498082),(760,66528037232672),(762,413),(763,936862535503691847),(764,1080992560946405475),(765,3383583),(767,47834259308566),(768,16644489273),(769,420),(771,563012083009773610),(772,220455571390504),(773,56630956449871),(774,3187043),(775,1040449725315334286),(778,3186987),(782,15436529703),(783,3800263490556664102922),(784,56628540162062),(785,1288072926217846806),(786,10994750418568285085706),(787,3186995),(791,981902930159517831),(793,3547447),(794,1950085029078229006),(795,936862535235256395),(796,1540278906819895327),(799,61484056214735868069710193856604463148),(800,1612345298024710199),(802,1441220604195176496),(804,71032472540144030755012755),(807,3547457),(808,58830784872486),(809,28110587807869520008265734),(810,7785431122),(811,1058466873409683661),(812,1085497266461343889),(817,428),(820,3514703),(821,17594266632214),(822,32989308665882),(823,3318099),(824,66524144861216),(828,3514711),(831,3416411),(832,8855419042361449373723),(834,3514715),(838,10551929453568162258970),(839,58827899101234),(840,129757607059595),(843,164380478373928),(844,1396146123604934675),(845,3449191),(846,3481959),(847,3221569574),(852,1085496717980688557),(853,1441214006856777753),(854,116010692018355),(856,7583760416),(858,58830784905258),(859,9150404802557564420126),(862,1441184320109936669),(864,1002825126782159350724638687242),(866,1040449725517127830),(868,56628540211214),(869,3416435),(870,72846488431799449416040480),(871,132505178595344),(872,1139543212648366268),(874,7261399777570449922909246882938918),(877,3758358545),(882,32989308600346),(883,1139543212111134889),(885,68727597662268),(886,1441218404903288849),(888,1040455772025569414),(889,7583793184),(890,3383667),(891,936862535235395729),(892,32989308706842),(893,76473745650166570851860680),(895,68723436568618),(900,1139547061005811892),(910,1116992773346951200),(913,409860003831472150),(923,138550948626493),(925,76171514199766513923932342),(926,30239791251481),(946,8486213926214093299735),(955,4026925088),(973,8523413693231168536710),(974,72544035498893657992978474),(975,1080966169043075104),(976,1139543212648366256),(998,1139539913509134509),(1000,50583642497050),(1002,1396148323836420134),(1003,136354877808745),(1004,68722698223645),(1005,819742001720664094),(1006,770202407363797126),(1007,1058459725644046478),(1008,119861197004935),(1011,14430077081),(1014,15975146110450277695502),(1017,1053968768856514614),(1018,32439284351002),(1020,8855491084563197567006),(1021,17044175241230),(1023,14228791499),(1024,8855473083357954768918),(1026,544997684231667760),(1027,116562259992721),(1029,3547423),(1030,911200040096166688525549699102),(1031,1360143716006101034),(1032,175929444204576),(1033,128658296340518),(1036,114363101986887),(1038,409860003831472142),(1040,1360145915297792014),(1042,10604380193),(1043,1396182408629731366),(1047,1139543212648366288),(1049,58827831918618),(1051,96723216208173269390852128),(1052,3416379),(1053,9187564045424532250829),(1056,1139531116141191322),(1057,3481903),(1060,1139543212648267957),(1061,1121528814205984944),(1065,3547439),(1066,1139539913509404845),(1067,139103053766856),(1072,14429896761),(1073,13356357008817132494890),(1075,1035947767908458579),(1076,66498484090639526938230929),(1077,1035930179346415677),(1079,2147737617),(1080,1053929181136314398),(1081,15705358435),(1083,1058470171944599757),(1084,132505111175335),(1085,1139547610761617589),(1089,1139544862318485692),(1091,130304208887976),(1092,1040445877024596103),(1094,58827899101210),(1095,3449203),(1098,1035947773277192231),(1100,990912328639144093),(1102,1918659564040838266886),(1103,3947837442596651810822),(1104,1135043456143368222),(1105,1058466322915647630),(1108,1117021357562339383),(1109,931007081019862663705383075870),(1110,1139539913106628796),(1111,129206643695786),(1112,927841589400092687),(1113,1396148323836420118),(1114,136349642858551),(1115,1117021362931564587),(1116,132505379938511),(1117,129207784136843),(1118,238046415151121),(1119,129207784038539),(1120,1441220604195110944),(1123,1139543212648317098),(1124,1657393389933256784),(1125,1121528814205788361),(1126,1067469673812541582),(1128,188022595969046),(1131,50033617985567),(1133,1058466322848489614),(1134,3481963),(1136,139104060407989),(1138,1540278906014392339),(1140,3416427),(1143,1139543211507310793),(1144,1441220608355901472),(1145,8389599288),(1146,1085497268072161425),(1149,188022595969094),(1151,1058466323049865370),(1153,562999985160060959),(1156,1810641),(1157,9335174026809415475353),(1158,120410617782426),(1159,1693422187489067064),(1160,1139539913039519931),(1162,16175046832),(1163,32989040082969),(1164,1058466323049431179),(1165,233649442471950),(1167,120960977649866),(1172,819734300642762767),(1173,59380809392170),(1174,1058466322848104590),(1177,9298276032309361516649),(1178,247724370401951767),(1180,1441220603993653277),(1182,13356005721448725102666),(1184,1062978719843827884),(1187,1139539913509298381),(1188,109416420787265219343114270),(1190,126455716831366),(1191,108207494967665988297621562),(1192,120906233110589793607516210),(1195,9298240006267967209642),(1196,58827831959578),(1197,8486466158589753508040),(1199,13208413754460270772294),(1200,1121523315976364201),(1201,131951998935070),(1203,1139531116610969805),(1204,138554572242993),(1206,1139539913039593677),(1208,11437373169657520209951),(1209,131955220398129),(1210,8707921659766699933834),(1211,1121528814205984976),(1213,15234662482),(1214,1062978718434410635),(1215,8117409652433872838689),(1216,69520835506141546326319119),(1217,6107619350),(1219,9298240006267967471818),(1222,9335174027361318961352),(1227,8486430102296889712670),(1231,13208413754460539248695),(1232,139103053611165),(1236,6493965560761608634401),(1237,1085494518957662409),(1243,9335137998015349203089),(1244,1135044010865787060),(1245,1085496717980950733),(1246,4026990640),(1248,198465338834984),(1252,9335038905074752634913),(1253,990912328907784394),(1258,16711778457),(1259,121510733349021),(1260,1035941176207327271),(1261,1044962122311057576),(1263,1085496718383489169),(1264,9187564043226314096808),(1265,1085496717980852429),(1267,16711868620),(1268,8670987640872774353051),(1269,1121523315976560841),(1270,1044962122311319758),(1271,1441220604195176480),(1273,12415533088),(1274,1139547610493149365),(1275,1139544860908806325),(1276,1139547609687875765),(1277,1117019163639873575),(1279,1612416766616059942),(1280,1139547061341610189),(1281,1139539913106366621),(1282,97318256050320),(1283,777501306705948881646967545906),(1284,129758144053347),(1285,16711360598),(1286,13651113085981738590247),(1287,1085495067438088337),(1288,11437373169657520111647),(1289,1121528813870309583),(1290,130306826485965),(1294,747734221765796387574675292166),(1295,1044962122311327951),(1297,8892389116448727556303),(1298,1139543212646965297),(1299,8707921672962383143112),(1301,1116992773749678110),(1302,1117024661197946937),(1303,986399382491603098),(1304,13651072556336153288754),(1305,711652309847171095),(1306,96723400707168341942788128),(1307,10469253151),(1309,1612416773058781282),(1311,14832722120),(1313,9298244509318241714379),(1315,1058460275534569670),(1317,139104396075212),(1318,13825720335),(1320,17531416866987303042629638),(1321,203421664428114),(1328,100067437764751),(1331,1080977170870697999),(1333,12322888959833724805134),(1334,1040445322906222615),(1335,8744693534779314937998),(1338,139104597410001),(1339,1058470170803470504),(1340,1085485721588998279),(1341,132506722214088),(1344,16913440948),(1346,14943150779228091572246),(1349,1116992771535577142),(1350,8080637785666252587147),(1351,26038665265),(1352,1824007878944710662),(1353,1117024661197520928),(1354,27112407089),(1355,91284894117785883143143462),(1356,139102986346675),(1358,9150666037732418633760),(1360,1139544860908757149),(1362,43433930784799),(1364,136347025596448),(1365,10551947455322220896270),(1367,1058466873409659027),(1368,8486322015906839584791),(1369,8523413693231168536719),(1372,1751932692720738310),(1373,1121530463808970936),(1378,265738768441663502),(1379,8744815151213861757070),(1384,1085496717511073962),(1386,1751930493697449994),(1391,891425031574052344718489354278),(1392,1121528813870358728),(1393,767614100285683726121861111835),(1395,9335174032310597722319),(1396,7504798598752546588746912274677800),(1397,1000367381845491118793814278184),(1398,222653185146895),(1399,14316033520725496619046),(1403,129206173704365),(1404,68723436552224),(1405,68727060520992),(1414,1010270902270517673631628558355),(1417,1010267275345448851108805279782),(1418,7261399777570449922909246547361830),(1420,234214120738668559),(1423,1116992773615460380),(1426,1121528813870096557),(1428,1121528812259319953),(1433,1116992772810154000),(1444,9298240005716868702286),(1446,1117005969499996217),(1447,1139540462795194525),(1448,13651032017342168522807),(1450,936862535504150543),(1454,1612347497450889271),(1455,1080992565912535083),(1456,708177872841491411418101317646),(1460,8671005666816961405067),(1461,9298140900131283918875),(1463,9150666051479267893455),(1464,1135035761441079339),(1466,9150310227519171952656),(1467,166033839439910),(1470,55616380669045303061651592),(1473,1139531116342124698),(1479,1121528813870227632),(1480,1085481322938507406),(1485,1053968769124950074),(1487,1396182408629755942),(1489,11142315362309506523184),(1490,9187564043226314358990),(1492,8671010166567827783815),(1495,1139547061341741275),(1496,10604478497),(1501,1080990366620844071),(1503,432),(1504,15053083657681976754216),(1505,9187518998432672465041),(1512,1121528813870252205),(1513,9187564045425672847533),(1520,12765556774406822780959),(1521,1139539912234213546),(1526,1558295504688332826),(1528,1117021358502240355),(1530,995415378242396298),(1536,936862535234707471)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521676 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x175216fc117066d 0xa9413080ed06a2 0x240c3d4431d95de 0x7d4097433195f6) (w 0x1e5c13080ed0baa 0x2bbc159873108ae 0x1eb40dc87d5054a 0x2efc31988530f7e)) (q (w 0x21843cb412f84c6 0xa9405285d501da 0x1be41a882290bba 0x1bfc11d823f055e) (w 0x4bc57c89ef05f2 0x5243bd826302fe 0x191c05182950966 0x2efc2f686330bea))) (q (q (w 0xac4166434781ae 0x1ddc2da880f04fa 0xb365df863310a6 0x1dea1aac50b07bd) (w 0xb7c247432f865e 0x4bc17c86f9177e 0x5fc197877b04c6 0x35c1a384b30292)) (q (w 0x2bba097c2950146 0xf8c3ea826100da 0xb7e3c987bf0372 0x8a454a82610d81) (w 0x1bfc57c82af03ea 0x191c13182df13de 0x2efc31988530bea 0x5140a3837f0ef6)))) (q (q (q (w 0x35c4dd89e70f2e 0x28c2598217025e 0x3b43cb414585b6 0x1be454a84570446) (w 0x2be41528727055e 0x98c05f89ef05f2 0x1dec3db87a30c3a 0x17d43238295028a)) (q (w 0x85c06b8bbf0c66 0xafa051c0a30966 0xa3c3bd87890c3a 0x17b431982950146) (w 0x2aba051c12f177e 0xe43fa40bf81d2 0x1fb40d2822f0bbe 0xbd417987d5056e))) (q (q (w 0x26f431980ed01ca 0x98c5df85e9051e 0x1d6c3a686b1048a 0x35e14a875d0fb6) (w 0x3a63c185f10f01 0x1552097c5f10f65 0x180c15882af05ea 0x1ac457d81458de6)) (q (w 0x12dc27f812f0f8e 0x3a607482630146 0x1fd4195822f0fd9 0x1f5427b81170cda) (w 0x18cc2f680d101ca 0x98c1478bbf0bd2 0x35c15fc77b03eb 0xad407480a300f6))))) (q (q (q (q (w 0x17b41f5864485b7 0xb7e17c864f0c66 0x12c42ef84110ae5 0x1774152860d036e) (w 0x45c0f78337034a 0x223c33682dd06a2 0xac415786330bda 0x7d45df86030652)) (q (w 0xa3c16d878304c6 0x12dc27f80d701d2 0x9ba06bc0a300f6 0x602074c29501de) (w 0x3a42fa8647146a 0x902074c0d70f6a 0xadc57540ef81da 0x7bc07785df0f6a))) (q (q (w 0x220c17882dd06a2 0x15cc2b784110aea 0x180c31985ed111e 0xa3c25b84ff177e) (w 0x1dec10b84ad04c6 0x35e05180d701d2 0x60615a81f50ea9 0x85e1a881ef0671)) (q (w 0xbe437f82b1055e 0x6043ae87cb03ea 0x18cc2f6888f01de 0xa3c27f8bbf0c06) (w 0x12dc3bd80d704c6 0x1ee07480a300f6 0x2efc0fa82df0ebd 0x3a60b4879681af)))) (q (q (q (w 0x27b20b4c9d50e35 0x9142a7418189e6 0x132c0ed80928483 0x1ac2137c4f3099a) (w 0x1dec3d98263028a 0x169c2c984b709fe 0x143a0a2c07b0146 0x25d4001836108ae)) (q (w 0xdd40f287ff0da2 0x29d4127858715ce 0x14c43d0882f00ee 0xa540a284eb00d2) (w 0x63a001c0a300f6 0x25b44ea407793aa 0x1f455041458016 0xade2c489d50326))) (q (q (w 0x263216dc9d50e4d 0x6b429c89db09e2 0x2c43b826f056e 0x23840298bf48673) (w 0x14dc1ec89470a26 0x251c1374053856e 0xed44ea41818302 0x29dc0d6885500fa)) (q (w 0xa5419c80530302 0xc00580a300f6 0x5160a2818e80a7 0x5140fa82b305b5) (w 0xc005807b12da 0x10a425141458ef6 0x14c0a281818f46 0xe001828f0ef6)))))) (q (q (q (q (q (w 0x2502029c9e70f2d 0x2e920a2c0030a8e 0x1ec0a280cf13ce 0x27a417f41458146) (w 0xc0a289bb0726 0x45c202847e828b 0x223c13187f50ae6 0x12b40f685110c06)) (q (w 0xabc158809c84df 0x2efc2f681f50652 0x3bc2b9841104c6 0xc943bd82630696) (w 0x2efc3018633111e 0x5144f38797095a 0x27614a807b0006 0x24439b81930eed))) (q (q (w 0x6b414889d5086e 0x8e41268ae10686 0x25dc425837507fa 0xc04e80cf09d6) (w 0xa82048c0a300f6 0x127c0e28155000a 0xdec43c824f14c2 0x242448a84330af2)) (q (w 0x244285891f14f6 0xa5404e84eb13ce 0x514051800300f6 0x1464137877a8123) (w 0x2760488393028a 0x27450a800b0695 0x79204ec0910006 0x281432b89cb088e)))) (q (q (q (w 0x2b445c789df15c2 0xd041c9809d09d6 0x28c03d8091067a 0x5b415784968123) (w 0x1f2404ec6b10de6 0xc1a5414584c6 0x64e001832e82ab 0xabc158821705b9)) (q (w 0x223c07780d70652 0x2efc30186330bda 0x59c3bd8263051e 0x13fc0aa81678326) (w 0x64e00180a3096e 0xc3db41c58122 0x1d5448187a283cb 0x17d432382e4842f))) (q (q (w 0x28c0f2877b049b 0x7960e2800300f6 0x1fc2a5835512ed 0x63c0cb8a0f07ee) (w 0x2c275883b13aa 0x2e940c0877a832f 0x794005828f032e 0x28c14a8091038a)) (q (w 0x16ac506409180f6 0x223c30a836b152e 0x180c2ee86bf10a6 0xabc15885f5177e) (w 0x1e1435882450de6 0x28c25b84ff0f02 0x606001807b0b26 0x191c4478afb0289))))) (q (q (q (q (w 0x6042fa86030f66 0x13fc0c9817f095a 0x28c03d8593096e 0x51604882070006) (w 0x191c37a8b510f45 0x12b43bd87b71182 0x284c1fc82390f2e 0xa540a280cf17a6)) (q (w 0x24400180a300f6 0x16444f98aba828b 0x2f4c11c824b0802 0x1ec0a2815517a2) (w 0x2440d580030146 0xabc28e836a828b 0x9bc06b86bf0a32 0x1ecc12285f501ba))) (q (q (w 0x33c53b84ad0ef6 0x164c05184b70732 0x69c0d5800300f6 0x5141478091040e) (w 0x17c2f1827e81bb 0x223c2ca82af0562 0x2efc30186470bda 0x1ecc3c482f90bea)) (q (w 0x13fc3bd82630f6e 0x2441038003096e 0x3740518145051e 0x92c0c68af680bf) (w 0x17c5e88bd306ea 0x244051807b01ba 0x12dc27f816680bf 0x17c0a280030146)))) (q (q (q (w 0x17e19f848c8007 0x281a03dc5f90f75 0x17b42fa86470b46 0x2461318003177e) (w 0x227c304826512a1 0x2ddc10580130147 0x136c2e982af026a 0x1e043cf81b909ae)) (q (w 0x1df45cd894f0efe 0x214c2fa8647052a 0x180c447869b177e 0xaec50540dd8006) (w 0x164c00187c10e56 0x1f042f886ab0f86 0x51600185f50c8e 0x6e45d183270fa9))) (q (q (w 0x22520aac2630d1e 0x6dc28e8223169e 0x5b45bb836b034a 0x6f443582450d62) (w 0xbcc17a81550f76 0x7dc4ac868f05e2 0xa5406e8263028a 0x214c2fa86bf0c8e)) (q (w 0x3762d38bbf0c66 0x227c2b9827b0ca9 0x3b40728b77087a 0x7440dc864109b6) (w 0x2e6c4a7877f0f02 0x2efc42982950efa 0xc301888f0d36 0xbf415a831a828b))))))) (q (q (q (q (q (q (w 0x17d432387c10f72 0x2efc2f6863310a6 0x169c0018603111e 0x59e06e828f028a) (w 0xe6c08b83371561 0x59c0fb895902aa 0xa5406e828f028a 0x3765df863310a6)) (q (w 0xf9403283dd0ee9 0x4d41a2837f079a 0x6e4320893d1192 0x2e6c3bf87810f0a) (w 0x214c2fa86bf0efa 0x23a4301869b177e 0x4d606e800303a6 0xa543e083190585))) (q (q (w 0x37400185f50c8e 0x55402a4145826a 0xa3a02ac26303ee 0xb7c17c81b9063a) (w 0x1543e287b9028a 0x17b406e813504c6 0xc5df88530c66 0x259c42b86fa81bb)) (q (w 0x147c183836a826b 0x215c42086fa828b 0x1f04122883682cf 0x2aa409787c68303) (w 0x191c04e87c0825f 0x180c44782630bea 0x2b408a85bc813b 0x6dc01c851d0baa)))) (q (q (q (w 0x2ddc41085dd06d6 0x191c122816d1022 0x2efc42985f50d7e 0xbcc178895903ee) (w 0x456131868f05ea 0xe940c6c41f1705 0x27408a87b28327 0x169c25b812f0b26)) (q (w 0xd2c3bd800301ba 0x10c4062841e813b 0x37624a8b8302be 0xbd407281b11139) (w 0xe41cd8b7705e6 0x14ac0fb89590d1e 0x98c07788530f62 0xa3c0018bbf0c66))) (q (q (w 0xcdc3ad4039848a 0xe6c08b832b023a 0x1f045af89590d1e 0x214c3bd82630072) (w 0xe604e8003177e 0xabc18386bf06d5 0x91435886f30bea 0x7437b409d8be2)) (q (w 0x1d5200eca0f07ee 0x6e45cf4115803e 0x1f5208ec77d0616 0x169c14a811d0c3a) (w 0x2efc31982b50846 0x544338823f0476 0x10c0bc818c823b 0x10e14a80ff0f46))))) (q (q (q (q (w 0x1e8c50083a304a9 0x88c2ea80370086 0x6943fa8117014a 0x1f540db8229151e) (w 0x4743bd82f31166 0x8ec5df8633022a 0x108c1788671047e 0xc25a82b50072)) (q (w 0x17d432382b508ca 0x7603f801c806f 0x1f0c3c181550f79 0xdc5df863310a6) (w 0x23c5a640438006 0x1b6c0a5871d1042 0x214c01187150486 0x1fc559408f977e))) (q (q (w 0x6bc068807f830a 0x1f54459871516ea 0x3fe5df86330db6 0x3740d282230f55) (w 0x3fc45a82b10332 0x45c047879701de 0x256417882f505e6 0xa5425a809104c6)) (q (w 0x22dc3e18783022a 0xc01b8bbf0c66 0x242021c1510086 0x1e0c021874705ee) (w 0xafc08a4037806e 0x1a3a021c2b5006e 0x7d4131808f8652 0x1ec4021878301df)))) (q (q (q (w 0xde08a8003006e 0x13a2021c25b0615 0x8fc02140ff9382 0x108c2da829f041e) (w 0x203a021cbbf0c66 0x1b5208ec1f10476 0x108c2da80430606 0xe42a48b9b0c7e)) (q (w 0x1a6c0dc85930b4e 0x214c08e8603111e 0x1dfc3be8037177e 0x279c21a412f8006) (w 0x152c29e81db13aa 0x13ac26681d913c2 0x4bc0a8c4b50297 0xdc01c8003052a))) (q (q (w 0x7419e83a2825f 0x66c084830104aa 0x88c3aa87a50046 0x8b454a87f5020a) (w 0x1d0417982390452 0x6e40db80d10e1e 0x1b6c35e84230b6a 0x17d432387d51166)) (q (w 0x2efc319880b10a6 0xc01b812f0072 0x416505872a803b 0x214c0dc81550202) (w 0x2272080cbbf0c66 0x49c57182f5036e 0x7dc419868f0246 0x18cc42981010f72)))))) (q (q (q (q (q (w 0xd42080c263177e 0x98416685d5064e 0x2bbc22b879701da 0x6e40aa82a50e56) (w 0x2efc2f6863310a6 0x1e92076c2b304c6 0x88c07d80f30326 0x6640328011030a)) (q (w 0x21ac0d288210d3e 0x45c17882f5064e 0x1ca40fb88330d1e 0x4043aa80ed0f72) (w 0x7415782b30562 0x2efc429800304c6 0xa540a88037025e 0x4601b80390006))) (q (q (w 0x1d5200ec11d0c7d 0x2efc3198971057e 0x1dec1318011051e 0x1ec43bd8263011e) (w 0x21c008c0110006 0x16d418286d4806f 0x1a6c2fa86470666 0xac458a40878c06)) (q (w 0x18cc02a877a811f 0x1ec40088bbf10a6 0x27fc52140558006 0x22e414483df068a) (w 0xa5400f811081db 0x3ce00f874d0022 0x344011819b00fd 0x209c4598717035e)))) (q (q (q (w 0x45c3e582b50dda 0x256413182f90e6e 0x18cc02a84b50122 0x17d432382c3177e) (w 0x3cc14a80030022 0x35c01b40238ef6 0x8c008801f056a 0x1e0c077875c806f)) (q (w 0xc00f87b1006e 0x12d439d401f8046 0xa5402a80110072 0x1da4001c003003e) (w 0x7e1a0805e8023 0x2a4c35886bf0429 0xc8c00840238bea 0x14d201cc115006f))) (q (q (w 0xbcc063405587ca 0x2efc37986b110a6 0xd14145405f848a 0x17a03fc4b511f6) (w 0xc3d887b303ee 0xbd416c80448123 0x1bcc5f680a105e6 0x1d5c3a98009048a)) (q (w 0x2f843d140458eb6 0x51c33f837f008a 0x279c3cb8b6903a6 0xe4192800d128e) (w 0x1163bd84b302fe 0x31e0be87df00a5 0x194033866b0e2e 0x17ac5b08b6b0f5a))))) (q (q (q (q (w 0x74c33183310cfe 0x5fc27f8039078e 0x1dec02287550966 0x236c0ff8084808b) (w 0x641cc80df10ae 0x2f8c5e187dc81af 0x37e4f380c9071e 0xdfc38d8be10e49)) (q (w 0x2ba428c89d504da 0x7b416a851d17c6 0x1b2c35f805f06d6 0x17d417982f50cfe) (w 0x1bcc358824503a6 0x12dc27f85930006 0x37c3cb80d70b4e 0x1ecc01c8325001a))) (q (q (w 0x1161a580450ef6 0x9644038a470685 0x3d45be84590066 0x2c006839d0012) (w 0x63c16888251762 0x6405f800880bf 0xe41928bb1001a 0xbc5018202817f)) (q (w 0x275424c8be307e2 0x25ec28b40ef8072 0x2f8428e85a906fe 0x9740f681ef06d6) (w 0x1f444de867f0d7e 0x74c2fa866d0dca 0x164c07b87b3048a 0x1e8c17c840d096e)))) (q (q (q (w 0x1edc3bd828f017e 0x209401c805f01de 0x114192818f1762 0x1b5c2c240458eaa) (w 0x1bc0358aed14a2 0x12c365827d017f 0x2405081d30de6 0x164c0018b9b0f3e)) (q (w 0xe400687b3008a 0x24a077c019064a 0xf841c6834306e2 0x7ca079c80701f2) (w 0x1c4400481f70142 0x19c035819501e6 0xbcc17a82ad00ca 0x1bcc3588ac510a6))) (q (q (w 0x1ecc1228003177e 0x7c1928019001a 0x169c0778039008a 0x14745a7873281df) (w 0xbc43a6894905ee 0x74c37980ef11d2 0x227a077c7b3008a 0x73430380a100de)) (q (w 0x2e6c3c280090096 0x180c34d877f0efa 0x3ce35886f304fa 0x1ac5b8861f0d3d) (w 0xbd457d81950142 0x9f40798009158a 0x2efc37986b110a6 0x1d32079c2450006)))))))) (q (q (q (q (q (q (q (w 0x11407780f3062e 0xc9401c800d0f66 0x29c2b940ef8032 0x9f405f80970826) (w 0x74c379804b0d96 0x1d345cd879f0ef2 0xe42c980030f02 0x136c40940f3808a)) (q (w 0x1ac576861f034a 0x38c069810481f7 0x99c09188330cd6 0x3ec0ca40d38072) (w 0x1ac4562827d05ea 0x214c00182450de6 0x72c17040fb977e 0x1ec3408071016a))) (q (q (w 0x3ec3dd8b5f0f82 0x20e4474885301a6 0xe42c981d3177e 0x169c07780f3008a) (w 0x178c586861e81a7 0xbd40d986cb070a 0x1a7c0e9828104fa 0x9140fb85b50eee)) (q (w 0x1d5c43887530eb2 0x169c07980d30eb6 0x3bc02280390b26 0x9f40a240d38696) (w 0x12dc048877a81df 0x72a048c04501a6 0x214c0fb84af016a 0x1942eb40b5977e)))) (q (q (q (w 0x1ad41bf82450a56 0xc94005800d0f5e 0x1143bd87b103ee 0x34e04880390f66) (w 0xbc09580830161 0x26841f8805d0f46 0x34c4f589d5026a 0x28dc00581870072)) (q (w 0x1ec43bd8825031e 0xbe0488045096a 0x23a43d884af0119 0x3e2041c04503a6) (w 0x11645be815d0116 0x2407a80c50276 0x61c006801913ae 0x22e0c782d1104a))) (q (q (w 0x1dec3d1812b026d 0xbc3db80450f62 0x22c43187b2811b 0x20c3d789eb011a) (w 0x74c474802f0f6e 0xc9451b8039096a 0x1dec02287b103ee 0x1fc3d1402f8122)) (q (w 0x20342d0813507ca 0x34c4f584cd09aa 0x1afc33c8853035e 0x17d43318bbf0d3e) (w 0xa3c0058039096a 0x7dc3ad82450122 0xbc3a680450eb2 0x1c5c03280c6805f))))) (q (q (q (q (w 0x74c437881d0cfe 0xf1c5b587ad0e46 0xbc0a4817f09fe 0x1dec10b80390966) (w 0x1b92022c4b302fe 0x21cc03881eb016a 0x1b2c3d881f70f5e 0x15242c981d311d2)) (q (w 0xe401785a7008a 0x1143d8407f8ef6 0x1c405a888c8107 0x20c3d780f700e3) (w 0x15242c981d311d2 0x1dec01c802f0b4e 0x30423d407f80fe 0xc4409d80b70556))) (q (q (w 0xfdc5948743038e 0x27bc3888027055a 0x1f14004886f15f2 0x640178325001a) (w 0x9e01c85f50c8e 0xfbc04289e70bad 0x1c3a041c00d07ee 0xdfc35a87bf033a)) (q (w 0x20e0fb83f70106 0x2b12042c51d0cb1 0x147403285630472 0x1a6c257892b0bde) (w 0x2ae2045c1f70c06 0x2a3c4468aed002a 0x2be417c8a950b72 0x28404587bf02ee)))) (q (q (q (w 0x9c0fb80830012 0x342fa86470ef6 0x11401c802f064a 0x1efa006c01900fe) (w 0xe42c98b6b00e2 0x8e4042870a802b 0x2be4481819d1256 0x1ec40fb80150342)) (q (w 0x17d447486470ef6 0x34017854903a6 0x24a006c07f008a 0x12d405d84cb054e) (w 0x284c275810b12ce 0x9e41d8a4a802b 0x2f445928ae70b85 0x12d44b081ad0a7e))) (q (q (w 0x544778a7b004e 0x5650984eb13ea 0x8e41ef80650c69 0x1c1c1fb8a0f1486) (w 0x283a022cbbf10de 0x21bc34f87170472 0x2ec0d7824d16e2 0xe42758045096a)) (q (w 0xbc0068015019e 0x1eb2022c039064a 0x1143bd823d042e 0xbc0068325002a) (w 0x290c1ef400d8072 0x360068754802b 0x14741bf88cb12b5 0x1ec40fb892b0d6a)))))) (q (q (q (q (q (w 0xfdc00587af00be 0xa440b24045904a 0x27540d6829300ba 0x2f4422d8abb14f6) (w 0xfdc594804509d6 0x2ec4412877b05a2 0xe40178325031e 0x44191800d030e)) (q (w 0xc028874a801b 0xac3aa4011801a 0xdc008c011001a 0x6c4a689a88057) (w 0x1e8c2028918805f 0x19e41a4812d0bfe 0x16a022c28f0cc6 0x3441558273050e))) (q (q (w 0x22ec45f802f008a 0x2ec40068789030e 0x1da40c782d10f5e 0xbe00484b30006) (w 0x1ad43d1837f1519 0xbc3d881f70a8a 0x1e24005800900ae 0x23743bd8bb1001a)) (q (w 0x26a2017c7af0b8e 0x6fc24e81ad0266 0x2754155805d0042 0xb4014827308b6) (w 0x2ec40c3802f01fa 0xac3b4818f05a2 0x26e2010c0390006 0xaac27c803504d6)))) (q (q (q (w 0x116c00d80310686 0x1c07a845916fa 0xb445d88021000a 0xc0158769031e) (w 0x2094015401b8072 0xaac2568a528043 0x12404a402f8f36 0x14dc0318251035a)) (q (w 0x7b44be88af0a76 0xbc0d781c116ee 0xe5c09f87a3081a 0x2c0c384590686) (w 0x223c2e3884305a2 0x116c006828f0c06 0x1ecc00d80030ed2 0x2ec402b818f0072))) (q (q (w 0x28ba01ac0210056 0x1d541ad87a3073e 0x13542a7851d0d22 0xaa43cd84d1048a) (w 0x2ec4004803501a2 0x17ac3bd85f50d7e 0x116c1b087890cc6 0x1ecc00d80030ed2)) (q (w 0x340c780210072 0x1e8a01ac02b0016 0xbc05e840d0c92 0x2ec4005800d0556) (w 0x1da407a828f05a2 0x22b2017c18f0006 0x14ec10f8a81147e 0x94404d85a50356))))) (q (q (q (q (w 0x7b41ec88af098e 0x17401781af16ee 0x1c04484590686 0xb445d88187006a) (w 0x180c44785c71086 0xc3b4845b001a 0x8401c87b30036 0x9ca003c02b031e)) (q (w 0x3f401682ab0052 0x1da40c380050386 0x53426940298006 0x1c3d884b503ee) (w 0x210c22d802906c2 0x8400d800b0b8e 0x1ecc006877b1762 0xac3b4818f05a2))) (q (q (w 0x1e01b80390006 0x6e05e80b302b5 0x13f411c8583097d 0x1c3d8852b095e) (w 0x26ec4ea40218ef6 0x1e8a014c007022a 0xf9401080290c16 0x63c3d7834914d6)) (q (w 0x23a433186690966 0xa3c2e3869d03a6 0x34008878900ea 0x1740b240218eaa) (w 0x2b844ea82910196 0x2ec4168845b1372 0x443b48187031e 0x3402784eb0006)))) (q (q (q (w 0x209408a80070042 0xaf410840038022 0xe01b8002800f 0x181c3e5400d85a6) (w 0x22a448740118f7a 0x1db43e187c50b6e 0x1f1a010c5f50dba 0x181c3af40118022)) (q (w 0xae18780028053 0xa016c30d0005 0x504001402f8402 0xde09e8002806b) (w 0xa01cc1390005 0xc54001404585de 0x14600681fc8093 0xa02bc00d04d1))) (q (q (w 0xc84001405b863e 0x17e176800280bb 0xa031c2e70005 0x27e400140719222) (w 0x20e43d800280ff 0x2a5a042c8990005 0x341854089801a 0x23600681308117)) (q (w 0xa048c97f0005 0x1aa400140938f9a 0x26e4858002812b 0x1892058c00d14a1) (w 0x94c00140b3801a 0x2de4fb8002816b 0x126a001c0470005 0x341384047801a))))))) (q (q (q (q (q (q (w 0x10e00680428177 0xb3a006c00d017d 0x2d602480b5092a 0x29c05487f30ae5) (w 0x2a2c2b640a781c2 0x1ef205ec7f30ee6 0x181c3b940bf97e2 0x19c43a540c18ed6)) (q (w 0x64435081ce818b 0xe400440c795aa 0x28ec1f04037806e 0x1d6201cc4af002a) (w 0x1d72014c7570052 0x3043b740cf818a 0xa43ad40c18eda 0x1d7c49c87328053))) (q (q (w 0x19aa069c75d0fb6 0x198c2f58173001e 0x19e41b78796801f 0x156c3b440f38cc6) (w 0x1f144998b5c81eb 0x17a207bc7730f7e 0x180c2f3829f0eca 0xad4011876a81f3)) (q (w 0x210c5bb86b113f6 0x169c0f680238b8e 0x18403940fb89fe 0x3ee1c880fb01fb) (w 0x7b4122880f0f5d 0x4063b485c71086 0x1d6c5dd8a2d1421 0xa3c3b48101020b)))) (q (q (q (w 0x3ee30185e701f6 0x18c384821d0b1d 0x203c4c040fb81f6 0x4061228b770466) (w 0x1da4080879d0f1d 0x12cc18985c71086 0x2bb424282188213 0x69403585770cc2)) (q (w 0x8cc4fd88950bc6 0x9145bb8307060a 0x171c4218a930046 0xe4403983c700c2) (w 0x203c08188948223 0x171c421824516ee 0x1da40828769051e 0x180c2f38111051e))) (q (q (w 0xbc0d681c90212 0x182017c1ed09fe 0xa406080730be2 0x1eba008c0210022) (w 0x843d980f70c0e 0x7b401785c70d3a 0x2ec0b9402981f6 0x1cc0118060805f)) (q (w 0xe4427f85a70047 0xbe01785b28177 0x12c13e822f0519 0x72403086b1048a) (w 0xc04981ad0142 0x2ec549807305e2 0x12cc2e383911086 0x75c12040bb8052))))) (q (q (q (q (w 0x81c28e81a501f7 0x177c2c787090207 0xc037806b0142 0x1ac4178827d0096) (w 0x3f42fa86bf1526 0x2ee01480bb0722 0x1da43d786010635 0x180c32388430bce)) (q (w 0x2ec2084c5f50b8e 0x272435680450092 0xa3c07580c28223 0x1d5c4cf875c8187) (w 0x179c08281090186 0x4442e386030d3a 0xa405d828f0ed2 0x145408189568177))) (q (q (w 0x147c07d889e8187 0x30c010801101ee 0xc03780a115da 0x914178827d0c6a) (w 0x1afc34e8a930d62 0x17d42e38bbf0722 0x3f405d80290966 0x16402240c38722)) (q (w 0xc00d804481f7 0x6e28a805906fa 0xbc402cc2570089 0x62c00d873e81fb) (w 0x22aa00dc1870966 0x1f5c12041039456 0x3dc2fa86bf0a3e 0x414081801b0042)))) (q (q (q (w 0x179c061828f0ed2 0x171c30186dd0d3a 0x6e01480bb0bea 0x24b44f381070f2d) (w 0x12cc4078101128e 0x28450e4029848a 0x7b411780bb8006 0x6c0b680290187)) (q (w 0x1ac413e82f10c8e 0x18d403780650de6 0x9142e38843177e 0x239400640298bea) (w 0x1afc12082fb0976 0x210c5bb82450bea 0x38c54240f78b8e 0x3dc10981a50c3e))) (q (q (w 0x9f42e3884316ee 0x18d403586f30d62 0x7240618245177e 0x279c3b381ad0f2e) (w 0x1d8c4a3892d0126 0x19403780290ed6 0x164c2598aa50c6a 0x17ac5df85a70036)) (q (w 0x74c36586630cf2 0x9f417885c71086 0xa612286f30d62 0x82c071c6970111) (w 0x6e4407816d01ef 0x13fc01487570e96 0x9f42e388430c8e 0x17d412286f30d62)))))) (q (q (q (q (q (w 0x201c019821a8053 0x41c00f801902ce 0x1ca438784570f2e 0x21bc0f6880f0202) (w 0x210c5df863500ca 0x191c35582450b8e 0x6e40d1401f8bea 0x177c50e86a5034a)) (q (w 0x5b400f80030142 0xbc4323801b0b26 0xa437986b104fa 0x2efc31a806b00de) (w 0x1afc12285c71086 0x2ac141401f8bea 0xc335876703da 0x3405080a7012e))) (q (q (w 0x18d400f87f30eda 0x2efc2d3801b0b26 0x9f417881d30d96 0xa412286f30d62) (w 0x7b400980ba801b 0x6e440786c902da 0x343ab874b0eb2 0x914178827d0052)) (q (w 0x191c42186f30d62 0x6b2006c5f50b8e 0x1a5c059401f8126 0x28743bb4029841a) (w 0x25c1578a950067 0x7240758a11150a 0x1ea44f381ad0f2e 0x1bc4a3892d0126)))) (q (q (q (w 0x179c017806514ce 0x171c30185eb1086 0x1d6c00d84b30cc6 0x345dd87bb0ede) (w 0xc0c44f409389fe 0x108c11f80a701ce 0x18fc02185b51002 0x210c34e825f023a)) (q (w 0x74c2e386510d96 0x2eec049807b0f82 0x343ad876f0f76 0x3600d85930b4e) (w 0x10e3d28a910349 0x1efc189866b060e 0x1a7c4078101126a 0xabc323816d0de6))) (q (q (w 0x914025806f0d62 0x24e2e388430bea 0xabc025806f0186 0x1bcc358816d05e2) (w 0x17d432384b3048a 0x25e3b485c71086 0xec059c61500a1 0x8d418383050bba)) (q (w 0x914379816d16ee 0x1d5c3a5875f0372 0x171c3238843012e 0x1efa04bc4ff0bea) (w 0xa05dc7b901de 0x203c50e81ed0142 0xabc03780bb0372 0x1ac40b6863505e2))))) (q (q (q (q (w 0x191c5df82450de6 0x171c42185f50d7e 0x19402a88b08187 0x232449e822f0ca2) (w 0x1fcc060876d0096 0x23a4061876b0ee6 0x1562fa86bf03a6 0x8d41bf8b550e9d)) (q (w 0x24f41a283e50792 0x21c432888c9048a 0x1d2c3ac875f0372 0x1afc42180550eae) (w 0x74c2fa85c711d2 0xa7a02ac593012e 0x22204bc25b055e 0x185c54a8777060e))) (q (q (w 0xdfc16485db15da 0xc4c3ef87a9130e 0x194533806f00d6 0x1c4c3e484ff005e) (w 0x171c421875b10de 0x47404780868187 0x30c043c07b0f82 0x210c34e85e7012e)) (q (w 0x198c2e386030bd6 0x1dbc3dd87c91776 0x164c259800d00aa 0x2e45be400d8036) (w 0x7c02280030062 0x2ddc18d81ed055a 0x191c3d984b309fe 0x179c2e388430bea)))) (q (q (q (w 0x1240c788250c06 0x1da43d781b91762 0xd3426d81dc8037 0x19440c48a3104be) (w 0x6e43d1801b0f62 0x63c3d7804901ba 0x2c0c385a71762 0x1b2c3d98769051e)) (q (w 0x7b407d401b83a6 0x18741528b7704ae 0x1da414784b301d6 0x180c2f385c71086) (w 0x1ec200fc7b30eaa 0xac4132806f113e 0x25c5bb82a5046a 0x3ac122861d1422))) (q (q (w 0x171c4218769051e 0x3002018c6030bce 0x8d41a2899707ca 0x19444648245127a) (w 0x1d643af88710372 0x6c00f80310eae 0x171c47486bf1086 0x1da414781d30bea)) (q (w 0x1c22006c00d0f66 0x6e463853100c6 0x2bb202ac00d0966 0x1f0c54a882704ca) (w 0x2e612f8650811f 0x210c310880f011e 0x180c2f380970b8e 0x39c11f889e811f))))))))) (q (q (q (q (q (q (q (w 0x16cc364802f014e 0x25c44786630bd6 0x18fa077c6030bce 0x1ddc338820b017e) (w 0x23c077822b0b6a 0x223c2e3869d0a92 0x2bb411b408f8c06 0x99454a80e7113e)) (q (w 0x209c33881c90546 0x1ef43dc81ad056a 0x1a42b88097011e 0x179c2e388430b4e) (w 0x1c19940fb8c06 0xeb438482f10eee 0x169c49582810a3a 0x18d2003c5f50c8e))) (q (q (w 0x15ba080c22f0452 0x3c42bd8629008e 0x5c1a4889f0002 0x283c2d98763014e) (w 0x17d432382390456 0x22f43828603111e 0x1354262876d03f2 0x2efc08084c109be)) (q (w 0x1dac2e3869d0fe6 0x1d8c0328b908003 0xd140008aa50c6a 0x1c140038101098a) (w 0x1fcc3b8876d117a 0x1a745df80fb0ed6 0x7b402c40018b8e 0x6e4003829f05e2)))) (q (q (q (w 0x1d643ed86b710e2 0x43ab874b0eba 0x3402a86030bce 0x1e2498a4a8003) (w 0x1c440d68b290f19 0x1d403380b9008f 0x7202ac1b90c42 0x8ac02385b5095e)) (q (w 0x154077807500ce 0x210c2c985490372 0x180c44785c70d3a 0x11e5058728803b) (w 0x1e2c255852101d6 0x6b445e870f1652 0x2efc2d38069003a 0x1c3aa801d8ed2))) (q (q (w 0x600684b30002 0xa8c0358ad5151d 0xad4338802f012e 0x179c33185eb0f96) (w 0xba003c1b90c06 0xb1a017c6630bd6 0xad4151806f01c2 0x179c0dc84ff005e)) (q (w 0x2b5415140558c06 0x2d3404b8671151e 0x1ac03a86030bce 0x402a800680b3) (w 0x2a54160405589fe 0xdfc1648aed113a 0x24b41fb87ab07be 0x1e4438a80970392))))) (q (q (q (q (w 0x1ac0338055035a 0xbc032806f00ea 0x13fc00081b9000e 0x179c00684b3012a) (w 0x78c3df40558c06 0x402a80f18f7a 0x283c036874e80ab 0x3ee02281ed0c42)) (q (w 0x209c26a825704ca 0x1b742f385dd0b32 0x8ec38182f1060a 0x7242fa86030472) (w 0x6e406286db0846 0x1d743af87db035a 0x402a87571142 0x156259800d012a))) (q (q (w 0x1d9c0ab88ff1699 0x12f454880410b32 0x1dc40dd861f0972 0x8dc01f8050818b) (w 0x17942b78405018a 0x2a3c30a862700ae 0x18d4052823b152a 0x2efc27f85b302e6)) (q (w 0x1b7433186690bd6 0x223c2e388430bea 0xdfc16440578c06 0x24b41fb876707be) (w 0x19403788b1058e 0x191c38288f100ae 0x1dc454585f510de 0x1543b5874b0ee6)))) (q (q (q (w 0x92202ac001001a 0x97c0fc81f10572 0x1f142578651036a 0x6e45cf85c70d3a) (w 0x69202bc6030bce 0x7c425785df036a 0xbc05380e703f2 0x171c34e85b30c42)) (q (w 0x179c0dc8b9f111e 0x178458940a58c06 0x29c07381d503f2 0x223c2d986c90c42) (w 0x1a740dc84c10c06 0x29c16340c58b8e 0x2940378603111e 0x41e1fb88188207))) (q (q (w 0x15c15a81030545 0x15e0dc86030bce 0x19403a8b910f21 0x19040628715068a) (w 0x15c05f87c310de 0x15e2e3869d0a92 0xf444e40bf81e2 0x24ac14080130a4a)) (q (w 0x2fc3aa403d8c42 0x16bc1d88652817f 0x2bc05882790dd6 0x6ec00b8650815f) (w 0x16cc0b9809f015e 0x15bc37486630bd6 0x1b7426e8603111e 0x2fc3b440af8bea)))))) (q (q (q (q (q (w 0x156000800d00aa 0xa94058c0eb00a5 0x40e30185e70372 0xda41a781d71421) (w 0x6e432084c115be 0x4562ff80528223 0x48e03286cf07c1 0x17541588a8f0065)) (q (w 0xbc421806b00de 0x40c12d826509fe 0x179c2e380b10546 0x11a019c1b90c06) (w 0x17ac2d984a901b6 0x2ca438740478cc6 0x49e03a80670f16 0x25401981ad008e))) (q (q (w 0x12cc00680550926 0x12bc06240338eaa 0x41c08a40c5805e 0x444257856b0e22) (w 0x2bb42f086a50cba 0xd04058810304ca 0x1a742c9854901da 0x6e430185e70b8e)) (q (w 0x1ac03a806f00ca 0x227c01e40ed80ce 0xa940558277039a 0xda4063866b0546) (w 0x1e4c2578b5d0ca2 0x1d403580ed0f1a 0x15240dc80c500de 0x179c2e3869d0b26)))) (q (q (q (w 0x31e023803d8c06 0x264002811303d1 0x221c1138a6f0006 0x92c00a8563044a) (w 0x1e2c38781ad07ee 0x19403a8067024e 0x3fa002c03d018e 0x1b2431081d503e2)) (q (w 0xcc0028754802b 0x600680550002 0xda40ea85e11781 0x19440c48235002e) (w 0x24a41fb8038800b 0x1da2019c0651162 0xcb436440018002 0xf841a280f280ab))) (q (q (w 0x1d43c483f7125a 0x2c412805500ca 0x3ac30185e70546 0x43b481b9051e) (w 0x2b7a04cc7af001a 0x22a425782b5039a 0x1a40d640c78a92 0x1e2406380ed1652)) (q (w 0x1d457686a5104a 0xa8c152826500aa 0xa3c3b480eb0372 0x180c2f385c70d3a) (w 0x400680990f5e 0x6c3ed818280ab 0x1da00dc4b30eba 0x6e259801b0926))))) (q (q (q (q (w 0x39444f88f304bd 0x2e7c0da87db0546 0x180c2f385c70d3a 0x2660dc8651069a) (w 0x1941f083f71049 0xd1404c8097002a 0x129c32883690e9e 0x6c3ac887116ba)) (q (w 0x171c301869d0bce 0x1da402a87570372 0x342a48001051e 0x13fc11580228003) (w 0xf643f3400d8b4e 0x3434f81ed0e3a 0x13fc01781b90966 0x2a4c1228a1c801b))) (q (q (w 0x1a340b682a50156 0x343cb810501d6 0x9d401781b900de 0x191c33185eb0002) (w 0x179c2e388430bea 0x1ef2006c4ff0c06 0x3600687bb0be2 0xab4219817b0b49)) (q (w 0x6e44f387971422 0x162403f86030bce 0x1aac04d87288037 0x20c29b801b0f76) (w 0x17d43238001001a 0x6e0d58956801b 0x30a011c4b30125 0x1eec33185eb0372)))) (q (q (q (w 0x3400d81ed0046 0x3600082750966 0x2dda00dc0b30bb9 0x1bcc40882b101ee) (w 0x1d6c0dc8023848a 0x413a800d0eae 0x171c42185f50c8e 0x642006c76909fe)) (q (w 0x19440fc805586d2 0x2ddc1e3824916ba 0x18440882b10302 0x191c015854300e6) (w 0x171c34e88430bea 0x64412440738372 0xda40fc84db058a 0x19442e3869d16ba))) (q (q (w 0x18402c409b8372 0x4404d87c7014a 0x6a008c1b90042 0x3bc105809b00d6) (w 0x1bcc40882b116ee 0x171c42185f50c8e 0x21c3e4401b8372 0x1cc00885930036)) (q (w 0x1a7442182750372 0x150c3de40118b8e 0x204415a82f10176 0x443dd82450de6) (w 0x462fa86bf0c8e 0x99415280a90ae5 0x2ddc3648013113e 0x6e45ae84db048a))))))) (q (q (q (q (q (q (w 0x1d5c3ad875910e2 0x1a7442182750022 0x180c44785e70b8e 0xf9431b82808023) (w 0x257c402822f068a 0x1942e3869d029e 0xdfc2fb86508043 0x232449e810107ca)) (q (w 0x1dc42a187730182 0xbc403288b10042 0x1db4379804b048a 0x1dac3a5876f0fe6) (w 0x1afc46e800d0022 0x42fa85c7177e 0x460dc869e801b 0x10a010c91b0b8d))) (q (q (w 0xc1c3c58171125a 0x6dc0d8893500ca 0x843bb8aa50bd6 0x413a86630d3e) (w 0x4a2021c7bf0eae 0x5cc070829d1522 0x6dc11685b30952 0x223c33185eb0cde)) (q (w 0x2b5434c40738c06 0x1cc11b806b15da 0x171c30188430bce 0x2a54547860d0962) (w 0x13fc00082750086 0x8ac2d940438eae 0x275439480db0e7a 0x12cc02181ed07b2)))) (q (q (q (w 0x14c404140438eae 0x10e00680010086 0x1ce01f81e100a1 0x3c2041c6710f79) (w 0xfec36640878086 0x220c27d8a050aea 0xac463853105d6 0x10c3de82b5010e)) (q (w 0x3400081a90966 0x11417883348087 0x7b41ec810304ae 0x17d432384b30022) (w 0x40c132889c810f 0x413a84b313c6 0x8ec11f806b00de 0x10c04384ff005e))) (q (q (w 0x9940b1409b801a 0x2a545478aed15aa 0x413a80870136 0xbc03586030bce) (w 0x38a043c4ff0086 0x1ddc158809b860e 0x171c42181b90b6a 0x1a62052c4ff000e)) (q (w 0x8ec44e80a981c2 0x1ac04380a5047e 0x413a802f00de 0x180c2f381b909fe) (w 0xf640b440878086 0x442da81ed0566 0x245c07e80f8814b 0xf644ea871b0566))))) (q (q (q (q (w 0xfdc56340b38966 0x103c3cb40bb8cb2 0x99415280e501aa 0x19405d874f00da) (w 0x1c0c05981ed0c42 0x29411c8243151e 0x3400082750966 0x10c30185e70372)) (q (w 0x135407d406d810e 0x2a3c12b82650e06 0x1bb401685990472 0x34c45080cf104e) (w 0x21c036875d1456 0x6e4006800104ea 0x179c2fa86dd0c8e 0x42016c0430c06))) (q (q (w 0x231c17581ed0472 0x12cc021802d0056 0x222016c00d0002 0xb43b440438c32) (w 0x7e40d882b8805b 0x8411a85b303e2 0x14a036c5c71086 0x32c576846b11ca)) (q (w 0xbc41838729034a 0x1ddc15982b10e82 0xf841a285b50fb2 0x19c3c5870f07ee) (w 0x9d4036806500ea 0x14e3df86630cf2 0x21e11680a915d9 0x2fc0298a95008e)))) (q (q (q (w 0x179c006800104ea 0xb43dc87570c06 0x226086807e80a7 0x1e2c38783f70106) (w 0x1b4032807500ce 0x22c2d1406d84ea 0x11c56a87bd0236 0x8ec04385b302e6)) (q (w 0x1b454a8a8f047e 0x1d5c3dc80530b4e 0x17ac006800104ea 0x179c2fa86470cc6) (w 0xcd2023c02d0c06 0x44425780510416 0x178430b865d0d4e 0x2a403780750bb6))) (q (q (w 0xec2c981b90a92 0x44364803b8eaa 0x171c34e85f50c8e 0x2fc02386030bce) (w 0x312029c00d005a 0x152413a80a91632 0x1b60dc86030bce 0x21c411f823b1629)) (q (w 0x2fc2c9805300da 0x342a4800104ea 0x6e401685c70d3a 0x23c5154053808e) (w 0x11412b829f0076 0x191c00886c903da 0x179c2e3869d0bea 0xac2d381b90c06)))))) (q (q (q (q (q (w 0x8e448a807e8077 0x1b4047875480db 0x6e402985a70076 0xb40068001008e) (w 0x7c4053861e8077 0x8411a85b303f2 0x180c44785c71086 0x171c34e8032808f)) (q (w 0x187a019c76d0e96 0x9d42c980050476 0x2a2c05740058a92 0x27c0028771017a) (w 0x16cc0b98047014e 0x17ac13a87730066 0x223c2e388430cc6 0x1fcc3a5876b0c06))) (q (q (w 0x40432840058eda 0xf841bf83450a12 0x22c449483f707be 0x2efc13a804700ca) (w 0x1d2c3b585c711ba 0x1312019c76d0fe6 0x27c2ef861f002e 0x17ac2d98173014e)) (q (w 0x223c2e3869d0cc6 0x97c26240478c06 0x2a54023822d0456 0x142d380330476) (w 0x1dac3a587f30eda 0xb42e3869d0076 0x160008275001a 0xdfc4968bed0f45)))) (q (q (q (w 0x1d4342851b0f12 0x198c0f6806502d6 0x12cc3d780110d92 0xba44de400d851e) (w 0x179c1ec80771456 0x171c30181ed1086 0x12cc00687570022 0x3600284ff0ed2)) (q (w 0x1e241fb80390f61 0x1ebc364806500ea 0xb62e3869d104a 0xd143ae83b300ed) (w 0x194404c80650e9e 0x21c40dc86c9094e 0xa3c01687570eb2 0x360028769001a))) (q (q (w 0x179c016c32d1421 0xa3c3d781b90c06 0x343aa80050ed2 0xa4c0488204801b) (w 0x212454c80b7008a 0x6ac006802b0242 0x12006c0050002 0x42200fc00d003e)) (q (w 0x1ecc1ec807d13aa 0x3425980451532 0x7c000802b09fe 0x134008401f800a) (w 0x343b4801f03da 0xc400240118f5e 0x15f43a7401f8022 0x1d7c253893d1192))))) (q (q (q (q (w 0x1ecc00f875910e2 0x171c46e85f50d7e 0x1b24032828f001a 0x143b480110f5e) (w 0x1da4016828e803f 0x7c4b186030bce 0x143b487af0372 0x2a42ef401f801a)) (q (w 0x136c0d2834d0eba 0x47432881f9029e 0x4140848b7716ba 0xac3d785430372) (w 0x210c34e85e7003e 0x3400885c70c06 0x9d4002828f0ed2 0x45c04040018002))) (q (q (w 0x1e2006c001000b 0x54c165401190ce 0x2843a0830915da 0x1e5c53c8009006e) (w 0xf843d283450022 0x19c38783f71146 0x13fc13a800d00ca 0x1efc25988bb0a92)) (q (w 0x408b85290f16 0x49c0f187bc801b 0x1efc00681ad000a 0x1600084b3012a) (w 0x2b5454786010b69 0x6e44f180b1012e 0x179c27f802f00d6 0x1e42006c66b0c06)))) (q (q (q (w 0x1e4c39082c708ae 0x36c0708797001a 0xbc335800f01d6 0x408b8529000a) (w 0x1da43aa84b309fe 0x5b41828028800b 0x1eec379809d0126 0x17d432384ff0f7e)) (q (w 0xe3c4668a26801b 0x4622989e7089e 0x2bb418382450085 0x440038a9300c2) (w 0x3842e3884309fe 0x1e5c0b980650cd6 0x45c33185eb0d1a 0x5b450e40078372))) (q (q (w 0x7e2e98011848a 0x6e40038a67012e 0x5cc070806b001a 0x45c259866b001e) (w 0x191c33185eb0002 0x179c2e388430bea 0x26a003c0050c06 0x25c2e9824502da)) (w 0x1d5c3af875b0372 0x17d432384ff000e 0x180c2f385c71086 0x2c769000a))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,126456052301978),(1,6936795525814429106322),(2,9298217485518098382880),(5,1761313),(7,17594266632199),(8,53175245398889824747241435884761006086),(9,58830784421895),(10,2434166483349640330912404716552206),(12,14698537099),(13,4746653354682856374657397884715039),(14,5132066196709851480571440118628383),(15,6491118823106446685518615210508294),(16,3221569550),(17,792372903211465852897049493536),(18,8523413693780991590568),(19,9335174030111171854543),(21,16980091061),(26,14698127515),(30,41875732783973988844728219239614513183),(34,103366039781530),(36,16980091037),(37,62124554706958),(38,1966129),(39,9335174030110903353489),(40,1342130966025822218),(42,31737180776745326719721482),(43,41875712501564385193057795292363227167),(44,5030547668012388994062514292776975),(45,183),(46,159),(47,1400987),(48,74962256185607575356833823),(49,1548459),(52,139104395567159),(56,139103993290957),(57,3910907925651341328390),(61,1080992568865325155),(66,120960977617053),(68,9335174011967350677646),(69,4575067278447493840924),(70,3320540048901900681222),(71,337600155725597331029601040787023566471199),(75,170427993727014),(78,4612194984565754224672),(81,503638508511077693349143906878845461266438),(84,1396146123605008403),(90,1139531116073803933),(92,558505184578584614),(100,1121523315238363278),(102,1896081969415381023),(107,76473229100791863128080518),(108,75264524660127664608821401),(110,626463856463079548295373340825),(111,626472924181683594133886976134),(116,119861129175071),(122,11438098318468906893343),(133,1139543212648259791),(135,9335174026812301435087),(143,50033080918045),(145,1085481322937450511),(154,626472924366164547869358022856),(161,127008760782983),(165,9335174030110903517366),(172,76473708761182573554008221),(176,792358098851404558508993257504),(182,1441214006856851488),(185,1288047087694594062),(186,1288047087694561294),(192,96723216235223459558146080),(199,10604445729),(200,23576710133417695275835402),(209,111234457600773039487164461),(210,222104838832168),(233,416),(241,8389599287),(243,515045622238861879591110434838),(253,9150287688078612226075),(255,1040445326933696657),(272,6490997545790706143291930548224032),(291,9335137998015349579983),(322,623994626251401542333050617880),(327,704545),(355,37783396119155231135227910),(363,1121528813870309425),(369,9298280541963483029553),(409,175925887434784),(413,1288047087694594065),(441,1040455773166624934),(443,1139543212715114672),(502,8523413693780991590534),(513,1116976278861160472),(529,4026990624),(544,188022327492630),(546,1540278906820018198),(548,1040449725315358862),(563,9335137998013873062076),(579,391843406298734606),(592,13651631037323959394354),(596,10551929453568162258958),(597,43432857034774),(660,43432857034778),(673,9335174029561348718773),(680,1657439569421631536),(682,8539201488538781780368222090264616),(703,1666400588180938805),(721,1441218405239021600),(729,17594266599438),(730,3758489632),(738,113260302041103),(739,424),(745,175929444237344),(746,213856219643910),(751,222652312666118),(755,3449143),(756,30790016974870),(757,3514655),(760,66528037232672),(762,413),(765,3383583),(769,420),(775,1040449725315334286),(785,1288072926217846806),(791,981902930159517831),(793,3547447),(796,1540278906819895327),(800,1612345298024710199),(807,3547457),(808,58830784872486),(810,7785431122),(817,428),(821,17594266632214),(824,66524144861216),(828,3514711),(838,10551929453568162258970),(845,3449191),(846,3481959),(856,7583760416),(866,1040449725517127830),(870,72846488431799449416040480),(877,3758358545),(883,1139543212111134889),(888,1040455772025569414),(889,7583793184),(910,1116992773346951200),(925,76171514199766513923932342),(955,4026925088),(1004,68722698223645),(1008,119861197004935),(1011,14430077081),(1020,8855491084563197567006),(1021,17044175241230),(1029,3547423),(1032,175929444204576),(1042,10604380193),(1043,1396182408629731366),(1051,96723216208173269390852128),(1057,3481903),(1061,1121528814205984944),(1065,3547439),(1076,66498484090639526938230929),(1080,1053929181136314398),(1089,1139544862318485692),(1092,1040445877024596103),(1095,3449203),(1102,1918659564040838266886),(1103,3947837442596651810822),(1108,1117021357562339383),(1111,129206643695786),(1114,136349642858551),(1116,132505379938511),(1123,1139543212648317098),(1128,188022595969046),(1131,50033617985567),(1138,1540278906014392339),(1140,3416427),(1145,8389599288),(1146,1085497268072161425),(1158,120410617782426),(1163,32989040082969),(1174,1058466322848104590),(1178,247724370401951767),(1180,1441220603993653277),(1204,138554572242993),(1209,131955220398129),(1211,1121528814205984976),(1217,6107619350),(1237,1085494518957662409),(1243,9335137998015349203089),(1245,1085496717980950733),(1258,16711778457),(1259,121510733349021),(1260,1035941176207327271),(1263,1085496718383489169),(1267,16711868620),(1269,1121523315976560841),(1284,129758144053347),(1289,1121528813870309583),(1294,747734221765796387574675292166),(1295,1044962122311327951),(1297,8892389116448727556303),(1298,1139543212646965297),(1303,986399382491603098),(1305,711652309847171095),(1306,96723400707168341942788128),(1315,1058460275534569670),(1318,13825720335),(1331,1080977170870697999),(1334,1040445322906222615),(1338,139104597410001),(1346,14943150779228091572246),(1351,26038665265),(1352,1824007878944710662),(1353,1117024661197520928),(1354,27112407089),(1358,9150666037732418633760),(1362,43433930784799),(1365,10551947455322220896270),(1384,1085496717511073962),(1397,1000367381845491118793814278184),(1398,222653185146895),(1423,1116992773615460380),(1433,1116992772810154000),(1444,9298240005716868702286),(1446,1117005969499996217),(1454,1612347497450889271),(1463,9150666051479267893455),(1467,166033839439910),(1490,9187564043226314358990),(1492,8671010166567827783815),(1495,1139547061341741275),(1496,10604478497),(1503,432)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2521676 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x1e259805f118d 0x5b4157829b1439 0x20442e98245001b 0x25c00840298f76) (w 0x6e408780611526 0x17d4323800f0052 0x180c2f385c71086 0x19ac075879701c2)) (q (w 0x408b8005000e 0x174c1058050801f 0x299c576861916ee 0x5cc035800f13b2) (w 0x17ac323884301c2 0x198c2fa85c70cd6 0x408b8529000e 0x1da43aa800509fe))) (q (q (w 0x194426c8190800b 0x154260400796ba 0x171c34e807b0c82 0x154328400f8372) (w 0xa63c6801196ba 0x143d7803d00ad 0x3c04b801a805b 0x1ac3d781b9005a)) (q (w 0x45c294866b02e6 0x179c33185eb0002 0x6e3aa80050c06 0xfdc04780890039) (w 0x440dc85a70e22 0x460dc85c70d3a 0x1a00ec1b90051 0x25c01140078372)))) (q (q (q (w 0x74008800f000e 0x19403587af0372 0x19ac19d852902e6 0x214c2fa8647022e) (w 0x1a6c5df86331016 0x75c05140078c06 0x4c11586710b6a 0x180c34d8b5d111e)) (q (w 0x6e404b80b903e2 0x177a007cbbf0c66 0x209c1518265002e 0x91454a8015056a) (w 0x214c04b800f046a 0x2e40fc8bbf0c66 0x180c34d8b5d06d2 0x1d6443881b90ca2))) (q (q (w 0x6c2d380070eae 0x163b480050002 0x25cc408800d0de5 0x3843cb860f0f1e) (w 0x194335868d01a2 0x17d4323807500de 0x1e5df88531016 0x214c2fa8647003d)) (q (w 0x3245b7400d977e 0xa8c13b800c801f 0x18cc03780a9054a 0x15440f3400d977e) (w 0x17a2008c5f50d7e 0x1ac44e825b055e 0x4e0d8816f00de 0x148c00980ad0881))))) (q (q (q (q (w 0x34116822f0022 0x360b786630cf2 0x4d4008c9830f51 0x1e5c006806113d6) (w 0x5bc03284b5001e 0x692006c005000e 0x1ce200ac6a50346 0x4643c38003016a)) (q (w 0x545768a850142 0x5b415782f10a86 0x2a7440885f10de6 0x1afc32380750f1e) (w 0x45c5df880b0bea 0x2a4400a400382de 0x27ac09a82af0f4e 0x20442f886f302da))) (q (q (w 0x3c00687c10302 0x1425b80070006 0x191c0378065096a 0x8c2001c5f50d7e) (w 0x25c158889f152a 0x84c0f3400d8546 0x1ddc38a801307ee 0x34116822f0ce2)) (q (w 0x214c033806f15da 0x12d40a58bbf0c66 0x3743d5401382de 0x2ccc024819f06e6) (w 0x2c7c0d782b5116a 0x49408c80a90bd2 0x45c0b780130156 0x52c5df863300ce)))) (q (q (q (w 0x1a345364013896a 0x5e5df880b0cd6 0x19c2009c0650026 0x1d43c88059045a) (w 0x7611682a28037 0x4c0b788371152 0xc0a5801b002e 0x17d45df86470c66)) (q (w 0xe03284b5000a 0x3e007814307d9 0x7e42ef80971529 0x3843198237046a) (w 0x2efc42985b301ce 0xa6c40887b28027 0x16cc2fa86470026 0x4c02587c08027))) (q (q (w 0x7e49a82348027 0x10444e82750359 0xbc41bb851d0a0e 0x8a4266833309de) (w 0x8e403481af0536 0x227a011c23f0476 0x8fc0118237012e 0x191c25a8013003e)) (q (w 0x74c47486330bea 0x5cc42980e701c2 0x1ec42d98bbf1016 0x1da43aa80050006) (w 0x4e5d480d68007 0x12ac2fd86470441 0x2894211402382ea 0x1240ac4029954a)))))) (q (q (q (q (q (w 0x191c2fd8aab0e72 0x1552016c2210f0e 0x8fc15a82af0532 0x2a9401486030476) (w 0x12dc01684ff0b4e 0x1d540028023175e 0x15d436640238006 0xa6298888308ce)) (q (w 0xa401589b70359 0x17143c88b4d11ea 0x1d54002802300ea 0x8e001853100d2) (w 0xdd41a18063115d 0x29d412785870dce 0x52c4258977009e 0xc03485310046))) (q (q (w 0x13400f4023800a 0x1d545df85b310a6 0x121c3cb40298046 0x1d5400d80288057) (w 0x91422b872c805b 0x16cc42980db003e 0x1c43c3402f977e 0x543908a8513aa)) (q (w 0x5bc15882b3055e 0x1ac437986bf1016 0x12dc2fa8bbf000e 0xa453380750b26) (w 0x140018023005a 0x1c43f040238eaa 0xa606489e701be 0x5457684110c71)))) (q (q (q (w 0xac415786790d7e 0x1ac437986630bea 0x5446b87a8802b 0x9c01580650026) (w 0x12dc2c980290f2e 0x8c3aa80050006 0x2efc429801e8027 0x9e03082450b66)) (q (w 0x112403088b50d61 0xc123802700ca 0x4c0118755000a 0xa63aa802b004f) (w 0x18400ac5f10029 0x1d5400284b70052 0x9c3cb80130046 0x1c74319801c8053))) (q (q (w 0x7ea00ec8b5177e 0x193c51a87ab02c2 0xa40858bbf0cd6 0x4c013879701d6) (w 0x1400187550046 0x12c42bf40038ed2 0x4e5488693152a 0x8e243802f0f2d)) (q (w 0x25a412281e30f8d 0x8c013ca9d154a 0x28242b740298006 0x8411a829703da) (w 0x1ac4379851d0b56 0x2efc429809d048a 0x1d7c3ad8603111e 0x1400184b70052))))) (q (q (q (q (w 0x214c16b801e8053 0xb60158bbf0b66 0x8d411b820900e5 0x8dc14e8572805f) (w 0x243425681ed080a 0x2efc42989bb15a2 0x1cba018c603111e 0x1f9c39888b511e6)) (q (w 0x96c57540318062 0x47c54885a30116 0x1eaa019c7ad0f96 0x1e4a009c1e30026) (w 0x8fc01880130066 0x5cc00f81170476 0x17ac3278853111e 0x2efc30180db01ce))) (q (q (w 0x13fc25b85b30cc6 0xc002802d0056 0xb5c2da40138052 0x1422b871b0566) (w 0xd42868044805b 0x8e439982571096 0x16d449c85e905e2 0x2efc32782b3122e)) (q (w 0xce4ef89d48063 0xde27586db0e06 0x13ac01880d90e35 0xc446887528063) (w 0xc63a886630cf2 0x28cc00f82e3006d 0xb43a88ba50062 0x1d7c5df88530052)))) (q (q (q (w 0xa600980050006 0xa4016c1e30eb9 0x293400180130ebe 0x2a3c15789388027) (w 0x1e4c5a4809c8053 0x12dc011807514ce 0x9c0098003000a 0x275c43440238006)) (q (w 0x24e41788747033e 0x9e5df864f0846 0xabc14d889f046d 0x1eac01387e68063) (w 0x108c1828a951522 0x1f0c39787150062 0x45c07380db01c2 0x90c33185eb02e6))) (q (q (w 0x214c2d9801f047e 0x1cec3db81e3177e 0x17ac25487971356 0x1cec00d84b50cc6) (w 0x12d400180050046 0x1fe404e401b8026 0x4c00284b70eb6 0x7e00d80030ebe)) (q (w 0x1400f873b0059 0xc3af8013096a 0xa7401740138036 0x1b1425684050ae6) (w 0x39c0b98797001e 0x223c06880e101d6 0x180c2d985eb10a6 0x6e27f8663177e))))))) (q (q (q (q (q (w 0x6c25a800f0055 0x324224801c8037 0x7603280050026 0x743cb80150021) (w 0x1c08b816f125a 0x4c00d8065096e 0x543d94007800a 0x1c25a800f0f2e)) (q (w 0x1400984b70036 0x19543f38402800f 0xfb445c84ad148e 0x18bc14284050856) (w 0x288c1ac8a130d8a 0x34406d80eb0f2e 0xc00980070b66 0xa43ec400f800a))) (q (q (w 0x10343d6808d0baa 0xd143cb88e5088a 0x5bc091892d003a 0x5c33c864f022e) (w 0x4c0038663177e 0x1ac03280050006 0x3e007806700de 0x1c5400483f71111)) (q (w 0x287c0ef80248013 0x8b43ec401186e6 0x2842ef808d001a 0x2600c84630012) (w 0x2407a8265058d 0x5c42986330f62 0x1bc0358065177e 0x1e5c07585b300ce)))) (q (q (q (w 0x1cec3db84b50022 0xc00380e9096a 0x4c00784b50022 0x16c3b48755000a) (w 0x104425088e48007 0x6bc0db808d04ca 0x188c0108235007e 0x17ac0758789149a)) (q (w 0x2efc42986630cf2 0x161478603111e 0xa3c07589830f45 0x118c0028768800f) (w 0xc0c587b3048a 0x140038002800b 0xcc25a40058ed2 0x1ed2003c4eb174a))) (q (q (w 0x2c0c78007019a 0x180c1478769104a 0x1fea002c0050006 0xa3c3b480eb149a) (w 0x1400081170006 0x7fc517400580b6 0x10ac0424007806a 0x265d889d70686)) (q (w 0x222402d84b50de1 0xe34004835307ea 0x209400280070732 0x2002c0031762) (w 0x2ec401a800500b6 0x18e43b440018006 0x198c33c87a3081a 0x16c0008003051e))))) (q (w 0x5d0eaa 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h32 h48 h55 h57 h59 h61 h95 h96 h97 h108 h112
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have good : Claims4 f s2521676 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1058,(R Z2062 u112 112),Z3465⟩,⟨Z341,(R u18 Z1305 18),Z2329,Z3737⟩,⟨Z548,Z1510,Z2710,Z3896⟩,⟨(R u95 Z764 95),Z1866,Z2977,Z4061⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1115 82),(R (R Z2115 u97 97) u121 121),Z3540⟩,⟨Z406,(R (R Z1364 u31 31) u59 59),(R u63 Z2394 63),Z3793⟩,⟨Z628,(R u127 (R u95 Z1595 95) 127),Z2756,Z3928⟩,⟨(R (R Z828 u96 96) u112 112),(R Z1900 u97 97),(R u108 Z3113 108),Z4123⟩⟩,⟨⟨(R u1 Z212 1),(R u23 Z1189 23),(R (R Z2193 u44 44) u59 59),Z3596⟩,⟨(R u65 Z452 65),(R u32 Z1412 32),(R (R Z2616 u55 55) u59 59),Z3827⟩,⟨Z654,(R u98 Z1739 98),Z2795,Z3955⟩,⟨Z952,(R u98 Z1948 98),(R (R Z3227 u125 125) u128 128),Z4158⟩⟩,⟨⟨(R Z296 u66 66),Z1247,(R (R u108 Z2275 108) u112 112),Z3670⟩,⟨Z524,(R (R Z1471 u31 31) u61 61),Z2664,Z3861⟩,⟨Z721,(R Z1794 u97 97),(R Z2908 u119 119),Z4034⟩,⟨(R u82 Z1007 82),(R (R Z2009 u111 111) u119 119),Z3327,(R u82 Z1007 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u18 Z1077 18),(R u57 Z2070 57),Z3491⟩,⟨(R Z352 u87 87),(R u82 Z1323 82),(R Z2351 u48 48),Z3745⟩,⟨Z558,(R u32 Z1516 32),(R (R Z2726 u55 55) u61 61),Z3906⟩,⟨Z779,(R Z1875 u33 33),Z3004,(R (R Z4105 u48 48) u112 112)⟩⟩,⟨⟨(R u65 Z130 65),(R u23 Z1130 23),(R u34 Z2134 34),Z3559⟩,⟨(R u1 Z421 1),(R u95 Z1384 95),(R u63 Z2401 63),Z3801⟩,⟨Z633,(R u32 Z1618 32),Z2768,Z3934⟩,⟨(R u82 Z907 82),(R u34 Z1906 34),Z3194,Z4129⟩⟩,⟨⟨(R u65 Z231 65),(R u32 Z1200 32),(R u108 Z2205 108),Z3615⟩,⟨Z492,Z1423,Z2630,Z3833⟩,⟨Z663,Z1763,Z2859,Z3960⟩,⟨Z970,Z1959,(R u63 Z3265 63),Z4164⟩⟩,⟨⟨(R u23 Z310 23),(R Z1256 u17 17),(R Z2299 u61 61),Z3686⟩,⟨Z530,(R u95 Z1476 95),(R Z2673 u50 50),Z3873⟩,⟨Z725,(R u34 Z1802 34),(R u57 Z2922 57),(R (R Z4041 u48 48) u112 112)⟩,⟨(R u82 Z1012 82),Z2021,Z3335,(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1089 18),(R u57 Z2080 57),Z3498⟩,⟨Z395,(R u82 Z1332 82),Z2363,Z3765⟩,⟨(R u108 Z606 108),Z1534,Z2745,Z3913⟩,⟨(R u32 Z785 32),Z1882,(R (R Z3016 u114 114) u121 121),Z4112⟩⟩,⟨⟨Z184,(R (R (R u23 Z1151 23) u31 31) u55 55),(R u98 Z2152 98),Z3577⟩,⟨(R u65 Z437 65),(R u32 Z1399 32),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3808⟩,⟨Z643,(R u32 (R Z1628 u31 31) 32),Z2781,Z3939⟩,⟨(R u23 Z922 23),(R u34 Z1922 34),(R Z3199 u61 61),(R (R Z4136 u48 48) u112 112)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1230 u87 87) u96 96),(R u108 Z2253 108),Z3620⟩,⟨Z512,Z1430,(R (R Z2645 u119 119) u123 123),Z3841⟩,⟨Z671,Z1777,(R Z2883 u55 55),Z3970⟩,⟨(R u18 Z981 18),(R Z1983 u55 55),(R u63 (R u32 Z3271 32) 63),(R u18 Z981 18)⟩⟩,⟨⟨Z318,(R (R Z1285 u81 81) u121 121),Z2309,Z3716⟩,⟨Z536,Z1500,Z2681,Z3879⟩,⟨(R Z747 u31 31),(R u98 Z1828 98),(R (R (R u57 Z2935 57) u59 59) u61 61),Z4048⟩,⟨(R u23 Z1027 23),Z2041,Z3424,(R u23 Z1027 23)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z1107 82),Z2094,Z3524⟩,⟨Z402,Z1344,Z2375,Z3786⟩,⟨Z619,Z1546,(R (R Z2750 u119 119) u125 125),Z3918⟩,⟨Z804,Z1892,(R Z3093 u59 59),Z4118⟩⟩,⟨⟨(R u1 Z205 1),Z1182,(R u98 Z2160 98),Z3591⟩,⟨(R u65 Z446 65),Z1404,Z2598,Z3816⟩,⟨Z650,(R u34 Z1720 34),Z2788,Z3949⟩,⟨(R u23 Z935 23),(R u98 Z1938 98),Z3223,Z4153⟩⟩,⟨⟨Z277,Z1236,(R u108 Z2265 108),Z3641⟩,⟨Z517,Z1455,Z2653,Z3849⟩,⟨Z707,Z1789,Z2901,Z3976⟩,⟨(R u82 Z997 82),Z1997,Z3319,(R u82 Z997 82)⟩⟩,⟨⟨Z330,(R u18 Z1293 18),(R Z2324 u111 111),Z3722⟩,⟨Z543,(R u32 Z1504 32),(R Z2696 u114 114),Z3883⟩,⟨(R u95 Z753 95),(R u108 (R u98 Z1839 98) 108),(R u57 Z2968 57),Z4055⟩,⟨(R u23 Z1039 23),Z2053,Z3452,(R u23 Z1039 23)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1070 u81 81) u87 87),(R Z2063 u112 112),Z3467⟩,⟨Z344,(R u18 Z1306 18),Z2335,Z3738⟩,⟨Z551,(R u32 Z1512 32),(R (R Z2721 u55 55) u61 61),Z3897⟩,⟨(R u95 Z767 95),Z1867,Z2978,Z4063⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1119 82),Z2117,Z3542⟩,⟨(R u1 Z411 1),(R (R Z1366 u31 31) u59 59),(R u63 Z2396 63),Z3794⟩,⟨Z630,(R u127 (R u95 Z1598 95) 127),Z2757,Z3929⟩,⟨(R u18 Z890 18),(R Z1901 u97 97),(R u108 Z3117 108),(R (R Z4124 u48 48) u112 112)⟩⟩,⟨⟨(R u1 Z213 1),(R u32 (R u23 Z1190 23) 32),(R (R Z2195 u44 44) u59 59),Z3602⟩,⟨Z455,(R u32 Z1413 32),(R (R Z2619 u55 55) u59 59),Z3829⟩,⟨Z657,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2802 u114 114),Z3956⟩,⟨Z963,(R u98 Z1950 98),(R Z3229 u128 128),Z4160⟩⟩,⟨⟨(R Z298 u66 66),(R u57 Z1248 57),Z2276,Z3682⟩,⟨Z525,(R (R Z1473 u31 31) u61 61),Z2665,Z3864⟩,⟨Z722,(R Z1795 u97 97),(R (R Z2909 u119 119) u128 128),Z4038⟩,⟨(R u82 Z1008 82),(R (R Z2010 u111 111) u119 119),Z3328,(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1081 18),(R u57 Z2074 57),Z3493⟩,⟨Z380,(R u82 Z1325 82),(R Z2355 u48 48),Z3747⟩,⟨Z565,Z1525,Z2732,Z3908⟩,⟨(R u32 Z780 32),(R Z1877 u33 33),Z3010,Z4108⟩⟩,⟨⟨Z139,(R u23 Z1132 23),(R u108 (R u98 Z2145 98) 108),Z3572⟩,⟨(R u1 Z423 1),(R Z1391 u123 123),(R u63 Z2402 63),Z3803⟩,⟨Z634,(R u32 Z1620 32),(R Z2776 u50 50),Z3935⟩,⟨(R u82 Z910 82),(R u34 Z1910 34),Z3195,Z4131⟩⟩,⟨⟨(R u65 Z232 65),Z1224,Z2211,Z3616⟩,⟨Z497,Z1424,(R (R Z2641 u119 119) u123 123),Z3835⟩,⟨Z664,Z1765,Z2872,Z3964⟩,⟨(R u18 Z971 18),Z1967,(R u63 Z3266 63),Z4167⟩⟩,⟨⟨(R u23 Z314 23),Z1264,(R Z2300 u61 61),Z3688⟩,⟨Z531,Z1478,Z2678,Z3874⟩,⟨Z726,(R u34 Z1811 34),(R u57 Z2932 57),Z4044⟩,⟨Z1021,Z2027,Z3337,Z1021⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1094 18),(R u57 Z2083 57),Z3505⟩,⟨Z399,(R u82 Z1334 82),Z2364,Z3773⟩,⟨(R u108 Z609 108),Z1535,(R (R Z2747 u119 119) u125 125),Z3914⟩,⟨(R u32 Z789 32),Z1886,Z3071,Z4113⟩⟩,⟨⟨Z185,(R (R (R u23 Z1153 23) u31 31) u55 55),(R u108 (R u98 Z2154 98) 108),Z3579⟩,⟨(R u65 Z440 65),(R u32 Z1400 32),(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3809⟩,⟨Z645,(R u32 (R Z1629 u31 31) 32),Z2782,Z3940⟩,⟨(R u23 Z924 23),(R u98 Z1932 98),(R Z3200 u61 61),(R (R Z4137 u48 48) u112 112)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1232 u87 87) u96 96),(R u108 Z2257 108),Z3632⟩,⟨Z513,Z1447,(R (R Z2646 u119 119) u123 123),Z3845⟩,⟨Z695,Z1778,(R Z2884 u55 55),Z3971⟩,⟨(R u18 Z982 18),(R Z1984 u55 55),(R u63 (R u32 Z3273 32) 63),(R u18 Z982 18)⟩⟩,⟨⟨(R u23 Z319 23),(R (R Z1286 u81 81) u121 121),Z2311,Z3718⟩,⟨Z539,(R u32 Z1501 32),Z2682,Z3880⟩,⟨(R Z748 u31 31),(R u98 Z1829 98),(R (R (R u57 Z2938 57) u59 59) u61 61),Z4049⟩,⟨Z1032,Z2043,Z3427,Z1032⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1108 82),Z2097,Z3536⟩,⟨Z403,Z1349,(R Z2376 u112 112),Z3787⟩,⟨Z620,(R Z1547 u96 96),(R (R Z2752 u119 119) u125 125),Z3919⟩,⟨Z805,Z1893,(R (R Z3094 u44 44) u59 59),Z4119⟩⟩,⟨⟨(R u1 Z206 1),(R u32 (R u23 Z1184 23) 32),Z2170,Z3593⟩,⟨(R u65 Z447 65),(R u32 Z1406 32),Z2604,Z3817⟩,⟨Z651,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2789,Z3950⟩,⟨(R u23 Z936 23),(R u98 Z1942 98),(R (R Z3224 u125 125) u128 128),Z4154⟩⟩,⟨⟨Z287,(R u57 Z1239 57),(R u108 Z2269 108),Z3644⟩,⟨Z518,Z1464,Z2654,Z3854⟩,⟨Z718,Z1790,Z2904,Z3977⟩,⟨(R u82 Z998 82),(R (R Z2005 u111 111) u119 119),Z3321,(R u82 Z998 82)⟩⟩,⟨⟨Z331,(R u18 Z1297 18),(R (R Z2325 u111 111) u125 125),Z3724⟩,⟨Z545,Z1506,(R Z2697 u114 114),Z3884⟩,⟨(R u95 Z756 95),(R u108 (R u98 Z1840 98) 108),(R u57 Z2969 57),(R (R Z4056 u48 48) u112 112)⟩,⟨Z1043,Z2056,Z3460,Z1043⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1072 u81 81) u87 87),Z2064,Z3488⟩,⟨(R Z347 u87 87),(R u82 Z1319 82),Z2337,Z3739⟩,⟨Z554,(R u32 Z1513 32),(R (R Z2722 u55 55) u61 61),Z3901⟩,⟨(R Z772 u111 111),Z1872,(R Z2991 u50 50),Z4064⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1120 82),(R u34 Z2122 34),Z3543⟩,⟨(R u1 Z417 1),(R (R Z1367 u31 31) u59 59),(R u63 Z2398 63),Z3799⟩,⟨Z631,(R (R u95 (R Z1600 u87 87) 95) u96 96),Z2762,Z3930⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1903 u97 97),(R (R Z3119 u123 123) u128 128),Z4127⟩⟩,⟨⟨(R u65 Z221 65),(R u32 (R u23 Z1191 23) 32),(R Z2196 u59 59),Z3613⟩,⟨Z486,Z1414,(R (R Z2620 u55 55) u59 59),Z3830⟩,⟨Z659,Z1746,(R Z2804 u114 114),Z3957⟩,⟨(R (R Z964 u81 81) u87 87),Z1955,(R u63 Z3235 63),Z4161⟩⟩,⟨⟨Z300,(R u57 Z1251 57),Z2283,Z3683⟩,⟨Z528,(R u95 Z1474 95),(R Z2670 u50 50),Z3866⟩,⟨Z723,(R Z1796 u97 97),(R (R Z2910 u119 119) u128 128),Z4039⟩,⟨(R u82 Z1009 82),Z2011,Z3331,(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u18 Z1083 18),(R u57 Z2076 57),Z3495⟩,⟨Z382,(R u82 Z1329 82),Z2361,Z3756⟩,⟨(R Z588 u44 44),Z1532,Z2733,(R (R Z3909 u48 48) u112 112)⟩,⟨Z782,Z1880,(R (R Z3013 u114 114) u121 121),Z4109⟩⟩,⟨⟨Z172,(R u23 Z1135 23),(R u98 Z2148 98),Z3574⟩,⟨(R u1 Z424 1),Z1394,Z2488,Z3805⟩,⟨Z637,(R u32 Z1623 32),(R Z2778 u50 50),Z3936⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1911 34),Z3196,Z4132⟩⟩,⟨⟨(R u65 Z233 65),Z1227,(R (R Z2222 u111 111) u123 123),Z3617⟩,⟨Z498,Z1428,(R (R Z2642 u119 119) u123 123),Z3837⟩,⟨Z665,Z1766,(R Z2880 u55 55),Z3965⟩,⟨(R u18 Z972 18),Z1971,(R u63 (R u32 Z3268 32) 63),(R u18 Z972 18)⟩⟩,⟨⟨(R u23 Z316 23),Z1267,(R Z2302 u61 61),Z3697⟩,⟨Z532,(R u95 Z1487 95),Z2679,Z3875⟩,⟨Z729,(R u98 Z1826 98),(R (R (R u57 Z2933 57) u59 59) u61 61),Z4045⟩,⟨Z1023,Z2030,Z3339,Z1023⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1095 18),(R Z2086 u33 33),Z3517⟩,⟨Z400,Z1341,Z2365,Z3774⟩,⟨Z612,Z1536,(R (R Z2748 u119 119) u125 125),Z3916⟩,⟨(R u32 Z791 32),Z1887,Z3086,Z4114⟩⟩,⟨⟨(R Z191 u66 66),(R (R (R u23 Z1154 23) u31 31) u55 55),(R u108 (R u98 Z2157 98) 108),Z3582⟩,⟨(R u65 Z441 65),(R u32 Z1401 32),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z3810⟩,⟨Z646,(R u32 (R Z1630 u31 31) 32),Z2783,Z3944⟩,⟨Z926,(R u98 Z1936 98),(R Z3201 u61 61),(R (R Z4139 u48 48) u112 112)⟩⟩,⟨⟨Z244,(R (R Z1233 u87 87) u96 96),(R u108 Z2258 108),Z3635⟩,⟨Z515,Z1452,Z2647,Z3847⟩,⟨Z701,Z1779,Z2897,(R (R Z3972 u48 48) u112 112)⟩,⟨(R u18 Z983 18),Z1985,Z3317,(R u18 Z983 18)⟩⟩,⟨⟨(R u23 Z320 23),Z1288,Z2320,Z3719⟩,⟨Z541,(R u32 Z1502 32),Z2690,Z3881⟩,⟨(R Z749 u31 31),(R u108 (R u98 Z1836 98) 108),Z2965,Z4053⟩,⟨(R u23 Z1037 23),Z2044,Z3437,(R u23 Z1037 23)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1109 82),Z2103,Z3538⟩,⟨Z404,Z1355,(R Z2377 u112 112),Z3789⟩,⟨Z621,(R Z1548 u96 96),Z2753,Z3923⟩,⟨Z808,Z1894,(R (R Z3096 u44 44) u59 59),Z4120⟩⟩,⟨⟨(R u1 Z207 1),(R u23 Z1186 23),Z2185,Z3594⟩,⟨(R u65 Z449 65),(R u32 Z1407 32),Z2610,Z3823⟩,⟨Z652,(R u98 Z1735 98),Z2793,Z3951⟩,⟨(R Z941 u17 17),(R u98 Z1943 98),(R (R Z3225 u125 125) u128 128),Z4156⟩⟩,⟨⟨Z288,(R u57 Z1242 57),(R (R u108 Z2270 108) u112 112),Z3651⟩,⟨Z519,(R (R Z1469 u31 31) u61 61),Z2655,Z3858⟩,⟨Z719,Z1791,(R (R Z2906 u119 119) u128 128),Z3979⟩,⟨(R u82 Z999 82),(R Z2006 u111 111),Z3323,(R u82 Z999 82)⟩⟩,⟨⟨Z333,(R u18 Z1299 18),(R (R Z2326 u111 111) u125 125),Z3733⟩,⟨Z546,Z1507,(R Z2699 u114 114),Z3885⟩,⟨(R u95 Z758 95),(R u98 Z1841 98),(R u57 Z2971 57),Z4059⟩,⟨(R Z1048 u17 17),(R Z2059 u112 112),Z3463,(R Z1048 u17 17)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1076,(R u57 Z2067 57),Z3489⟩,⟨(R Z349 u87 87),(R u82 Z1322 82),Z2339,Z3742⟩,⟨Z556,(R u32 Z1515 32),(R (R Z2724 u55 55) u61 61),Z3902⟩,⟨Z777,(R Z1874 u33 33),Z3003,Z4104⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1121 82),(R u34 Z2125 34),Z3553⟩,⟨(R u1 Z420 1),(R u95 Z1372 95),(R u63 Z2399 63),Z3800⟩,⟨Z632,(R u32 Z1617 32),Z2767,(R (R Z3931 u48 48) u112 112)⟩,⟨(R u82 Z906 82),Z1905,Z3177,Z4128⟩⟩,⟨⟨(R u65 Z227 65),(R u23 Z1192 23),(R u108 Z2198 108),Z3614⟩,⟨Z491,Z1418,Z2624,Z3832⟩,⟨Z660,Z1752,(R Z2805 u114 114),Z3959⟩,⟨(R (R Z966 u81 81) u87 87),Z1958,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4163⟩⟩,⟨⟨(R u23 Z308 23),(R u57 Z1254 57),(R Z2297 u61 61),Z3684⟩,⟨Z529,(R u95 Z1475 95),(R Z2671 u50 50),Z3868⟩,⟨Z724,Z1799,(R Z2911 u128 128),Z4040⟩,⟨(R u82 Z1011 82),Z2017,Z3333,(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1087 18),Z2077,Z3496⟩,⟨Z385,(R u82 Z1331 82),Z2362,Z3763⟩,⟨(R Z590 u44 44),Z1533,Z2736,Z3912⟩,⟨(R u32 Z783 32),Z1881,(R (R Z3015 u114 114) u121 121),Z4110⟩⟩,⟨⟨Z175,(R u23 Z1141 23),(R u98 Z2151 98),Z3575⟩,⟨(R u1 Z426 1),(R u32 Z1395 32),(R u57 Z2499 57),Z3806⟩,⟨Z638,(R u32 Z1624 32),(R Z2779 u50 50),Z3938⟩,⟨Z917,(R u34 Z1917 34),(R Z3198 u61 61),(R (R Z4135 u48 48) u112 112)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1229 u87 87) u96 96),(R u108 Z2252 108),Z3619⟩,⟨(R Z509 u66 66),Z1429,(R Z2643 u119 119),Z3839⟩,⟨Z670,(R Z1768 u33 33),(R Z2881 u55 55),Z3969⟩,⟨(R u18 Z974 18),(R Z1982 u55 55),(R u63 Z3269 63),(R u18 Z974 18)⟩⟩,⟨⟨(R u23 Z317 23),(R (R Z1283 u81 81) u121 121),Z2307,Z3704⟩,⟨Z534,(R Z1498 u125 125),Z2680,Z3876⟩,⟨Z735,(R u108 (R u98 Z1827 98) 108),(R (R (R u57 Z2934 57) u59 59) u61 61),Z4046⟩,⟨(R u23 Z1025 23),Z2040,Z3341,(R u23 Z1025 23)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1103 82),Z2091,Z3521⟩,⟨Z401,Z1343,Z2374,Z3784⟩,⟨Z618,Z1545,(R Z2749 u119 119),Z3917⟩,⟨(R u32 Z794 32),Z1888,(R (R Z3092 u44 44) u59 59),(R (R Z4115 u48 48) u112 112)⟩⟩,⟨⟨Z194,(R (R (R u23 Z1155 23) u31 31) u55 55),(R u108 (R u98 Z2158 98) 108),Z3589⟩,⟨(R u65 Z443 65),Z1403,Z2594,Z3813⟩,⟨Z648,(R u32 (R Z1631 u31 31) 32),Z2787,Z3945⟩,⟨(R u23 Z934 23),(R u98 Z1937 98),Z3220,(R (R Z4140 u48 48) u112 112)⟩⟩,⟨⟨Z275,Z1235,(R u108 Z2259 108),Z3639⟩,⟨Z516,Z1453,Z2652,Z3848⟩,⟨Z706,Z1780,Z2898,Z3975⟩,⟨(R u18 Z985 18),Z1988,Z3318,(R u18 Z985 18)⟩⟩,⟨⟨Z328,(R u18 Z1290 18),(R (R Z2323 u111 111) u125 125),Z3721⟩,⟨Z542,(R u32 Z1503 32),Z2691,Z3882⟩,⟨(R Z750 u31 31),(R u98 Z1837 98),(R u57 Z2966 57),Z4054⟩,⟨(R u23 Z1038 23),Z2047,Z3445,(R u23 Z1038 23)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1113 82),(R (R Z2114 u97 97) u121 121),Z3539⟩,⟨Z405,(R (R Z1363 u31 31) u59 59),(R Z2381 u112 112),Z3792⟩,⟨Z622,(R u127 (R u95 Z1592 95) 127),Z2755,Z3924⟩,⟨Z814,Z1898,(R u108 Z3111 108),Z4122⟩⟩,⟨⟨(R u1 Z211 1),(R u32 (R u23 Z1187 23) 32),(R (R Z2191 u44 44) u59 59),Z3595⟩,⟨(R u65 Z450 65),(R u32 Z1411 32),(R (R Z2615 u55 55) u59 59),Z3826⟩,⟨Z653,(R u98 Z1736 98),Z2794,(R (R Z3952 u48 48) u112 112)⟩,⟨Z951,(R u98 Z1944 98),(R (R Z3226 u125 125) u128 128),Z4157⟩⟩,⟨⟨Z293,(R u57 Z1245 57),(R (R u108 Z2271 108) u112 112),Z3665⟩,⟨Z522,(R (R Z1470 u31 31) u61 61),Z2656,Z3860⟩,⟨Z720,Z1792,(R (R Z2907 u119 119) u128 128),Z3980⟩,⟨(R u82 Z1000 82),(R (R Z2008 u111 111) u119 119),Z3325,(R u82 Z1000 82)⟩⟩,⟨⟨Z335,(R u18 Z1303 18),(R (R Z2328 u111 111) u125 125),Z3735⟩,⟨Z547,Z1509,Z2700,Z3886⟩,⟨(R u95 Z762 95),Z1852,(R u57 Z2972 57),Z4060⟩,⟨Z1057,(R Z2061 u112 112),Z3464,Z1057⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
