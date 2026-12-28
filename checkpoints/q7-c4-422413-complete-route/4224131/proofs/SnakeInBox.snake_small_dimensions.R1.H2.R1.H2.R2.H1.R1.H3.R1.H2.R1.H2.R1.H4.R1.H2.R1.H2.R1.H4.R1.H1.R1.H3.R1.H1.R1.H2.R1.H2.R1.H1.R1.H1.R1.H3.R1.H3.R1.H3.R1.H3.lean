import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2400370 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1459221260487196738) (lf 68727597867061) (lf 16241942642)) (node (lf 12282159251) (lf 13893189774) (lf 3359031) (lf 12282159251)) (node (lf 7046766631) (lf 16711885015) (lf 3482023) (lf 7046766631)) (node (lf 16443154611) (lf 62129454243881) (lf 14362001443) (lf 16443154611))) (node (node (lf 11208417415) (lf 127007486189767) (lf 136905574121688) (lf 14362124374)) (node (lf 14698111115) (lf 133605361361107) (lf 3522881) (lf 14698111115)) (node (lf 96218878664843) (lf 121510733373595) (lf 3416479) (lf 96218878664843)) (node (lf 100617260679318) (lf 9150666052578913616040) (lf 11677466670) (lf 100617260679318))) (node (node (lf 7453250302387237781643) (lf 1663051) (lf 8658067521) (lf 15436914790)) (node (lf 1859747) (lf 14832836821) (lf 3408215) (lf 1859747)) (node (lf 166029410254886) (lf 1810649) (lf 13825064984) (lf 166029410254886)) (node (lf 4094058539) (lf 68727060930637) (lf 119858981978166) (lf 4094058539))) (node (node (lf 14161207443) (lf 1679437) (lf 3383707) (lf 136355146301546)) (node (lf 30239724199943) (lf 119311441748167) (lf 3424615) (lf 30239724199943)) (node (lf 1466419) (lf 1941733) (lf 14630469660) (lf 1466419)) (node (lf 68723839311901) (lf 64329148424243) (lf 16107044928) (lf 68723839311901)))) (node (node (node (lf 1597575) (lf 1679561) (lf 136905641320629) (lf 1597564)) (node (lf 14429642887) (lf 925773) (lf 3506487) (lf 14429642887)) (node (lf 15637749927) (lf 1117012018962530504) (lf 3539315) (lf 15637749927)) (node (lf 1499191) (lf 13282196222757368004648) (lf 1876131) (lf 1499191))) (node (node (lf 204807) (lf 118211393151111) (lf 1990891) (lf 131955757547606)) (node (lf 1279072875734867988) (lf 133605092909203) (lf 3293509) (lf 1279072875734867988)) (node (lf 1053936882281627786) (lf 14698504347) (lf 3383707) (lf 1053936882281627786)) (node (lf 35737953558553) (lf 1630362445917470762) (lf 119858445107246) (lf 35737953558553))) (node (node (lf 11745222795) (lf 120410416455883) (lf 3162371) (lf 16242221170)) (node (lf 1482915) (lf 14832803989) (lf 3539287) (lf 1482915)) (node (lf 97318524510351) (lf 106993846205060452603936802) (lf 15704342552) (lf 97318524510351)) (node (lf 172627352502298) (lf 132507057627309) (lf 133053121708086) (lf 172627352502298))) (node (node (lf 7748434236364146507923) (lf 14832738507) (lf 3178789) (lf 16107143280)) (node (lf 100617059377319) (lf 118761685926086) (lf 3211625) (lf 100617059377319)) (node (lf 7717969971) (lf 1612345848116297798) (lf 16107044892) (lf 7717969971)) (node (lf 1441222253865304120) (lf 1666395090623021106) (lf 13825065027) (lf 1441222253865304120)))) (node (node (node (lf 1335443) (lf 1876173) (lf 2039929) (lf 15369617486)) (node (lf 48929945346069) (lf 63228026216531) (lf 3473723) (lf 48929945346069)) (node (lf 1400875) (lf 12765570287955625000986) (lf 3408249) (lf 1400875)) (node (lf 1396146674501730326) (lf 132506789404841) (lf 16107044899) (lf 1396146674501730326))) (node (node (lf 10403029131) (lf 7896134315035445444742) (lf 14020102025498824900700) (lf 14630559834)) (node (lf 10335993998) (lf 6241820755) (lf 3440975) (lf 10335993998)) (node (lf 7315365933) (lf 68725718556701) (lf 3506559) (lf 7315365933)) (node (lf 66524279119897) (lf 15906726091) (lf 131953073193006) (lf 66524279119897))) (node (node (lf 13892706439) (lf 120410282221707) (lf 3293443) (lf 1876092)) (node (lf 1482925) (lf 52232775720983) (lf 3473755) (lf 1482925)) (node (lf 96768768655502) (lf 8929278099347788546210) (lf 1015832) (lf 96768768655502)) (node (lf 4362575917) (lf 1657395039200706664) (lf 1597504) (lf 4362575917))) (node (node (lf 14228299922) (lf 1062970472097464460) (lf 3326245) (lf 14228299922)) (node (lf 100617059360903) (lf 118211594469526) (lf 3441003) (lf 100617059360903)) (node (lf 133602945179827) (lf 128108608643271) (lf 11677319203) (lf 133602945179827)) (node (lf 1441222253865304120) (lf 16309313747) (lf 14630469699) (lf 1441222253865304120)))) (node (node (node (lf 2617434119) (lf 56630687948871) (lf 13872528070709319761976) (lf 133054732320846)) (node (lf 50029725442067) (lf 102158438002440724053245970) (lf 3375425) (lf 50029725442067)) (node (lf 3154468875) (lf 121510733439179) (lf 3187075) (lf 3154468875)) (node (lf 100617327796375) (lf 136905372803241) (lf 16644333688) (lf 100617327796375))) (node (node (lf 13624270987) (lf 14564270279) (lf 1056863) (lf 131956025983066)) (node (lf 811043) (lf 102762974726248130400632852) (lf 3211601) (lf 811043)) (node (lf 11879686285) (lf 121510666338508) (lf 11677319192) (lf 11879686285)) (node (lf 101717040857256) (lf 68727060930667) (lf 12214337590) (lf 101717040857256))) (node (node (lf 1204243) (lf 8634058124478226456770) (lf 3449251) (lf 136354877866086)) (node (lf 1368103) (lf 12617996333166656897046) (lf 3514795) (lf 1368103)) (node (lf 97318457409704) (lf 893029) (lf 524316) (lf 97318457409704)) (node (lf 4094009373) (lf 16175169712) (lf 827456) (lf 4094009373))) (node (node (lf 47830433718291) (lf 1504253957890457670) (lf 3440943) (lf 47830433718291)) (node (lf 6715398561535624495238) (lf 66526426865689) (lf 3285391) (lf 6715398561535624495238)) (node (lf 1089970077883973778) (lf 127558852591782) (lf 1335360) (lf 1089970077883973778)) (node (lf 1630403) (lf 2007157) (lf 15704342595) (lf 1630403))))) (node (node (node (node (lf 1138823) (lf 1646787) (lf 112434528969722038816768052) (lf 16643981379)) (node (lf 14429642899) (lf 13893157006) (lf 3408183) (lf 14429642899)) (node (lf 860201) (lf 136903762043081) (lf 3359091) (lf 860201)) (node (lf 12416622741) (lf 66527500754985) (lf 14362632278) (lf 12416622741))) (node (node (lf 13355901063) (lf 127008023060679) (lf 136905574121656) (lf 15369683030)) (node (lf 119857170497674) (lf 133604958691475) (lf 3547567) (lf 119857170497674)) (node (lf 129204361732267) (lf 14698569931) (lf 3441021) (lf 129204361732267)) (node (lf 1515577) (lf 1925227) (lf 13087653934) (lf 1515577))) (node (node (lf 11543879818) (lf 58829979639883) (lf 8658034801) (lf 15704342629)) (node (lf 10773348927599370633250) (lf 16443449557) (lf 3424599) (lf 10773348927599370633250)) (node (lf 20267261994) (lf 1802456) (lf 14362001432) (lf 20267261994)) (node (lf 4093992987) (lf 68727060930605) (lf 15369420854) (lf 4093992987))) (node (node (lf 12013756563) (lf 6241755211) (lf 3424537) (lf 15704490090)) (node (lf 56628540203047) (lf 119311441748119) (lf 3457383) (lf 56628540203047)) (node (lf 3691421747) (lf 2007269) (lf 1875996) (lf 3691421747)) (node (lf 1548468) (lf 1666395641519816786) (lf 16241279040) (lf 1548468)))) (node (node (node (lf 1204363) (lf 1745097) (lf 136905641074869) (lf 117661569302606)) (node (lf 14429905047) (lf 184725470298188) (lf 3522871) (lf 14429905047)) (node (lf 12416589993) (lf 1794139) (lf 3277173) (lf 12416589993)) (node (lf 31339772796967) (lf 13282196226605860028456) (lf 15436374118) (lf 31339772796967))) (node (node (lf 335897) (lf 127007486173319) (lf 1990875) (lf 133055269191766)) (node (lf 1269911) (lf 8043744303020015894674) (lf 3342661) (lf 1269911)) (node (lf 1053937981793255562) (lf 990912328639266970) (lf 3408255) (lf 1053937981793255562)) (node (lf 66524816023607) (lf 1630362445917274154) (lf 15369355310) (lf 66524816023607))) (node (node (lf 13892706443) (lf 129206509478091) (lf 3187075) (lf 16643981413)) (node (lf 1417385) (lf 1761367) (lf 3359067) (lf 1417385)) (node (lf 97318524477583) (lf 133606435250403) (lf 16107044888) (lf 97318524477583)) (node (lf 172627352436762) (lf 1080994218402152652) (lf 136351656640566) (lf 172627352436762))) (node (node (lf 15944596496403) (lf 15906480331) (lf 3195173) (lf 136355683172466)) (node (lf 127005338443943) (lf 972895731106496662) (lf 3342697) (lf 127005338443943)) (node (lf 7717937171) (lf 1612345848116297766) (lf 16241279004) (lf 7717937171)) (node (lf 1441222253865304120) (lf 16443662563) (lf 13826023502) (lf 1441222253865304120)))) (node (node (node (lf 1597587) (lf 1876181) (lf 13872528070710125199448) (lf 126457662455886)) (node (lf 10330573028832560988180) (lf 50033618214931) (lf 3506491) (lf 10330573028832560988180)) (node (lf 3154485291) (lf 12765570287955624935450) (lf 3424633) (lf 3154485291)) (node (lf 1396146124410372118) (lf 136904835915977) (lf 16107462768) (lf 1396146124410372118))) (node (node (lf 11476770955) (lf 8486430125394151096454) (lf 14020102025498824900668) (lf 15369715802)) (node (lf 319523) (lf 7852433491) (lf 3457359) (lf 319523)) (node (lf 1351139265865949226) (lf 68725718491165) (lf 3539327) (lf 1351139265865949226)) (node (lf 66524816023577) (lf 15772246187) (lf 133052584837166) (lf 66524816023577))) (node (node (lf 113811198697607) (lf 129207314800843) (lf 3326211) (lf 128658296356966)) (node (lf 1876141) (lf 52232641470535) (lf 3490139) (lf 1876141)) (node (lf 96218677297294) (lf 1876069) (lf 1335324) (lf 96218677297294)) (node (lf 4362575901) (lf 132507057856689) (lf 13825065024) (lf 4362575901))) (node (node (lf 14228553877) (lf 1695823) (lf 3391789) (lf 14228553877)) (node (lf 127005875364007) (lf 1777753) (lf 3457387) (lf 127005875364007)) (node (lf 133602810945683) (lf 128108608413863) (lf 11678277678) (lf 133602810945683)) (node (lf 581699) (lf 16309313715) (lf 14631329882) (lf 581699)))) (node (node (node (lf 10134610055) (lf 56630687883271) (lf 136905641238745) (lf 136353267253326)) (node (lf 1946378251) (lf 120410953392339) (lf 3408193) (lf 1946378251)) (node (lf 7181033515) (lf 14832853203) (lf 3219847) (lf 7181033515)) (node (lf 101167352135846) (lf 136904835670185) (lf 1015843) (lf 101167352135846))) (node (node (lf 11476885643) (lf 15638012103) (lf 25636634718) (lf 133055537627226)) (node (lf 1368227) (lf 14564368595) (lf 3162451) (lf 1368227)) (node (lf 15906250925) (lf 6376087639) (lf 12214255640) (lf 15906250925)) (node (lf 136351858475188) (lf 62129722712109) (lf 13087719478) (lf 136351858475188))) (node (node (lf 1812127763) (lf 8043708269824413548682) (lf 3482023) (lf 15436054630)) (node (lf 30239724216359) (lf 12617969311018801217558) (lf 3342691) (lf 30239724216359)) (node (lf 131953275027628) (lf 958565) (lf 1597468) (lf 131953275027628)) (node (lf 8389107741) (lf 16175136944) (lf 1876032) (lf 8389107741))) (node (node (lf 30238247673863) (lf 113813078204559) (lf 3457327) (lf 30238247673863)) (node (lf 8486285992611741450374) (lf 14564384981) (lf 3375473) (lf 8486285992611741450374)) (node (lf 1482805) (lf 127008761233574) (lf 1597603) (lf 1482805)) (node (lf 1663171) (lf 68727597867123) (lf 15705071722) (lf 1663171))))) (node (node (node (node (lf 1204359) (lf 1679555) (lf 112434676557187076642734132) (lf 16644595832)) (node (lf 118209782145171) (lf 113813011087502) (lf 3424567) (lf 118209782145171)) (node (lf 11879653543) (lf 16711885013) (lf 3391859) (lf 11879653543)) (node (lf 16443187381) (lf 66528037642281) (lf 14630469667) (lf 16443187381))) (node (node (lf 13356032135) (lf 118210990497927) (lf 136905573990584) (lf 126458199326806)) (node (lf 10478164998020038606868) (lf 133605361377491) (lf 3178821) (lf 10478164998020038606868)) (node (lf 129204361715851) (lf 120410684874907) (lf 3539325) (lf 129204361715851)) (node (lf 35737953558581) (lf 59930564976683) (lf 113261375242286) (lf 35737953558581))) (node (node (lf 13691363466) (lf 58829174300683) (lf 8658034753) (lf 15705350250)) (node (lf 1384611) (lf 14564368533) (lf 3473751) (lf 1384611)) (node (lf 20267261990) (lf 1859683) (lf 14630469656) (lf 20267261990)) (node (lf 3422904347) (lf 110016824881924623227781164) (lf 128655075131446) (lf 3422904347))) (node (node (lf 14161240211) (lf 893005) (lf 3391773) (lf 133057014022256)) (node (lf 56628003266567) (lf 119311441649815) (lf 3506535) (lf 56628003266567)) (node (lf 7717953587) (lf 1892455) (lf 15435874332) (lf 7717953587)) (node (lf 1548460) (lf 1666395641519816754) (lf 16643981376) (lf 1548460)))) (node (node (node (lf 1335435) (lf 1876169) (lf 1103514964915290292) (lf 119860592590926)) (node (lf 118209782145159) (lf 1728595) (lf 3359035) (lf 118209782145159)) (node (lf 15637815465) (lf 52233044189267) (lf 3342709) (lf 15637815465)) (node (lf 1396146674501828646) (lf 136905372803303) (lf 15704342563) (lf 1396146674501828646))) (node (node (lf 1138699) (lf 127008023044231) (lf 1925339) (lf 136353804124246)) (node (lf 1269903) (lf 8929188018558074372242) (lf 3211591) (lf 1269903)) (node (lf 1417261) (lf 1810525) (lf 3441023) (lf 1417261)) (node (lf 66524279136281) (lf 1630361895557480490) (lf 126455514972206) (lf 66524279136281))) (node (node (lf 113811198697611) (lf 113813212455051) (lf 3227907) (lf 16644874360)) (node (lf 1482921) (lf 52232775721043) (lf 3391835) (lf 1482921)) (node (lf 96768768688294) (lf 8634112179769926238370) (lf 16241279000) (lf 96768768688294)) (node (lf 172626681348122) (lf 1067481769849749676) (lf 12214829110) (lf 172626681348122))) (node (node (lf 29139004497941) (lf 15906611405) (lf 3260709) (lf 16241361010)) (node (lf 100616656707719) (lf 118761685926038) (lf 3359083) (lf 100616656707719)) (node (lf 92487031301390908245950482) (lf 1612345848116068390) (lf 16643981340) (lf 92487031301390908245950482)) (node (lf 175930450911292) (lf 16443662547) (lf 14362001475) (lf 175930450911292)))) (node (node (node (lf 873787397950750854) (lf 1026937276964864194) (lf 13872528070710125199416) (lf 128656685744206)) (node (lf 1269787) (lf 63227757748243) (lf 3522875) (lf 1269787)) (node (lf 58827026571307) (lf 12765561280206010400794) (lf 3449251) (lf 58827026571307)) (node (lf 101717107957911) (lf 136904835915945) (lf 16241680498) (lf 101717107957911))) (node (node (lf 10403045515) (lf 8486466154191170060422) (lf 14020102025498824769596) (lf 126458467762266)) (node (lf 352291) (lf 7852499029) (lf 3490127) (lf 352291)) (node (lf 11879686315) (lf 14832853205) (lf 229400) (lf 11879686315)) (node (lf 136901614297269) (lf 1062978719843958954) (lf 136351119769646) (lf 136901614297269))) (node (node (lf 13892968591) (lf 120410416439435) (lf 3350935) (lf 131956831289446)) (node (lf 1876149) (lf 52232641470487) (lf 3539291) (lf 1876149)) (node (lf 132503030849709) (lf 827491) (lf 11677319196) (lf 132503030849709)) (node (lf 8389140541) (lf 16175169768) (lf 14362001472) (lf 8389140541))) (node (node (lf 1237015) (lf 6375989323) (lf 3359023) (lf 1237015)) (node (lf 127005338427527) (lf 48934106603545) (lf 3539307) (lf 127005338427527)) (node (lf 133602945163411) (lf 127558852821190) (lf 12215148598) (lf 133602945163411)) (node (lf 680003) (lf 16309182643) (lf 1876163) (lf 680003)))) (node (node (node (lf 11208351879) (lf 12027664488512300269574) (lf 136905641107641) (lf 13825441870)) (node (lf 6107144219) (lf 133605092925651) (lf 3440961) (lf 6107144219)) (node (lf 58827026554891) (lf 121510733439131) (lf 3375485) (lf 58827026554891)) (node (lf 101167352135830) (lf 8855486620552901755048) (lf 1335420) (lf 101167352135830))) (node (node (lf 13624369291) (lf 15638143177) (lf 8658067577) (lf 136354072559706)) (node (lf 1400995) (lf 14832804051) (lf 3391829) (lf 1400995)) (node (lf 8707709976289488486540) (lf 6376087631) (lf 524312) (lf 8707709976289488486540)) (node (lf 136351858475176) (lf 68726792478797) (lf 113261912113206) (lf 136351858475176))) (node (node (lf 5570453523) (lf 8634058123378647646346) (lf 3514795) (lf 131957099724906)) (node (lf 56628003282983) (lf 12617996333166656798742) (lf 3359079) (lf 56628003282983)) (node (lf 131953275027624) (lf 1876195) (lf 13825064988) (lf 131953275027624)) (node (lf 35738221977629) (lf 132506990739632) (lf 15435874368) (lf 35738221977629))) (node (node (lf 47830433718279) (lf 13893189830) (lf 3522863) (lf 47830433718279)) (node (lf 8486322021408760414342) (lf 136903762043093) (lf 3441009) (lf 8486322021408760414342)) (node (lf 7852171315) (lf 1908841) (lf 13825064995) (lf 7852171315)) (node (lf 1728707) (lf 68727329415221) (lf 16107044931) (lf 1728707))))) (node (node (node (node (lf 1335431) (lf 1745091) (lf 136905641320661) (lf 1015875)) (node (lf 12282159239) (lf 925775) (lf 3473719) (lf 12282159239)) (node (lf 12416524455) (lf 16711885001) (lf 3424627) (lf 12416524455)) (node (lf 9002857885867424759956) (lf 13282160193960349040680) (lf 14631067738) (lf 9002857885867424759956))) (node (node (lf 891803995751956615) (lf 127008023109831) (lf 136904768684216) (lf 128657222615126)) (node (lf 1279072875734867994) (lf 120410953375891) (lf 3195205) (lf 1279072875734867994)) (node (lf 783720904639398026) (lf 14698569883) (lf 3359103) (lf 783720904639398026)) (node (lf 35737953558569) (lf 1630362445917470794) (lf 117659421818926) (lf 35737953558569))) (node (node (lf 13691617421) (lf 99739700883462732043010058) (lf 8657969217) (lf 16108003440)) (node (lf 1417379) (lf 16443482325) (lf 3490135) (lf 1417379)) (node (lf 166029410254886) (lf 63229100089443) (lf 1875992) (lf 166029410254886)) (node (lf 172627352502314) (lf 132507057873101) (lf 131953610063926) (lf 172627352502314))) (node (node (lf 14161436819) (lf 7315628109) (lf 3522845) (lf 136355548954736)) (node (lf 56628540137479) (lf 118211661586583) (lf 3539303) (lf 56628540137479)) (node (lf 3691405331) (lf 57731273482279) (lf 15704342556) (lf 3691405331)) (node (lf 175926223011896) (lf 1666395641519685682) (lf 1015872) (lf 175926223011896)))) (node (node (node (lf 1597579) (lf 1745101) (lf 1117027413064843444) (lf 13825253454)) (node (lf 963870385950048390) (lf 63227757764691) (lf 3391803) (lf 963870385950048390)) (node (lf 15637881001) (lf 12765570287955625001034) (lf 3375481) (lf 15637881001)) (node (lf 1396146674501828630) (lf 132506789404873) (lf 15704809578) (lf 1396146674501828630))) (node (node (lf 2885902347) (lf 8486466157489772093634) (lf 16242262234) (lf 14362312790)) (node (lf 1237135) (lf 8929206032956583854226) (lf 3244363) (lf 1237135)) (node (lf 7315234859) (lf 68725718605853) (lf 3473791) (lf 7315234859)) (node (lf 35737953542169) (lf 130307900334251) (lf 128654538260526) (lf 35737953542169))) (node (node (lf 11745222791) (lf 129207314784459) (lf 3252619) (lf 1015909)) (node (lf 1876137) (lf 52232775721031) (lf 3440987) (lf 1876137)) (node (lf 96768768688270) (lf 8929260084949279064226) (lf 16643981336) (lf 96768768688270)) (node (lf 4362575925) (lf 1974385) (lf 548928) (lf 4362575925))) (node (node (lf 46731190542357) (lf 14832738445) (lf 3309861) (lf 16644014200)) (node (lf 127005875314855) (lf 118761685827734) (lf 3391851) (lf 127005875314855)) (node (lf 100617462112403) (lf 1612345298024710182) (lf 1015836) (lf 100617462112403)) (node (lf 175930450911288) (lf 16443662515) (lf 14362894422) (lf 175930450911288)))) (node (node (node (lf 1105927) (lf 1630279) (lf 13872528070710125068344) (lf 131955220676686)) (node (lf 1946378259) (lf 102157552558725185994768402) (lf 3350935) (lf 1946378259)) (node (lf 7181017131) (lf 12765570287405265141786) (lf 3539321) (lf 7181017131)) (node (lf 101717107859607) (lf 136905372803273) (lf 16643981347) (lf 101717107859607))) (node (node (lf 11476787339) (lf 8486466157489704943750) (lf 14020102025498287898684) (lf 128657491050586)) (node (lf 417827) (lf 7852433429) (lf 3539279) (lf 417827)) (node (lf 15906218155) (lf 14832853197) (lf 1335320) (lf 15906218155)) (node (lf 136901614297257) (lf 1941613) (lf 11677958190) (lf 136901614297257))) (node (node (lf 927837190347636870) (lf 129206509461643) (lf 3416479) (lf 133056342933606)) (node (lf 1026919682631073954) (lf 12617996333166656897094) (lf 3318163) (lf 1026919682631073954)) (node (lf 132503030849705) (lf 860261) (lf 12214255644) (lf 132503030849705)) (node (lf 4094074909) (lf 132506990739632) (lf 14630469696) (lf 4094074909))) (node (node (lf 30238247673875) (lf 52232104534087) (lf 3408175) (lf 30238247673875)) (node (lf 127005875298439) (lf 66526426882073) (lf 3342701) (lf 127005875298439)) (node (lf 819754100241744018) (lf 127558852821158) (lf 524323) (lf 819754100241744018)) (node (lf 811075) (lf 1099011914909499570) (lf 15436636262) (lf 811075)))) (node (node (node (lf 13355835527) (lf 118211393167559) (lf 136904835801273) (lf 119861129461846)) (node (lf 14698111123) (lf 118211795902611) (lf 3473729) (lf 14698111123)) (node (lf 7181000715) (lf 14832853195) (lf 3391869) (lf 7181000715)) (node (lf 101167352037526) (lf 9150634525732254580904) (lf 100067235512366) (lf 101167352037526))) (node (node (lf 13624500363) (lf 127557845983430) (lf 8658067569) (lf 14630748250)) (node (lf 1466531) (lf 16443416787) (lf 3359063) (lf 1466531)) (node (lf 1433647) (lf 6376054863) (lf 1597464) (lf 1433647)) (node (lf 136351858458792) (lf 68726792478765) (lf 117659958689846) (lf 136351858458792))) (node (node (lf 12013723795) (lf 8634058124478159274122) (lf 3547567) (lf 133056611369066)) (node (lf 56628540153895) (lf 12617996332616565440534) (lf 3408231) (lf 56628540153895)) (node (lf 131953275011240) (lf 1908965) (lf 14362001436) (lf 131953275011240)) (node (lf 35738221912093) (lf 1990771) (lf 15704342592) (lf 35738221912093))) (node (node (lf 47832447000599) (lf 113813011087502) (lf 3326259) (lf 47832447000599)) (node (lf 8486322024707295297670) (lf 14564384969) (lf 3457393) (lf 8486322024707295297670)) (node (lf 12416622771) (lf 66528037642343) (lf 13825761358) (lf 12416622771)) (node (lf 1859779) (lf 68727597867093) (lf 16107724912) (lf 1859779))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xda2338c2a505d1 0xdaa339c1f303ee 0x1372059c0b30172 0x19d624c84dd8a52) (w 0xa0233bc51508f1 0x14a424c4679806e 0x128622f84a08cf7 0x127433ec5150a25)) (q (w 0x144c28a84fc8cff 0x1a0600d828289fb 0x104a341c52908e9 0x149c21d468586fe) (w 0x14a4287468788c2 0x116428984168d13 0x1a2e29485268a27 0x138a346c5290919))) (q (q (w 0x1a461b7868f88b6 0x11d2345c68b0a1d 0x1a2424046938cf6 0x1a56113827c8d13) (w 0x5234bc1090741 0x87c1148215049a 0xd601a82808d33 0x13ea34dc0e30281)) (q (w 0x7414144fb8d06 0x14c6298843a8d3b 0x51234fc1d30ad1 0x46c0a146a181c6) (w 0x1a9604580b08d47 0x103a353c1d503d1 0x13f41e846a9830a 0x10f41dc837f0832)))) (q (q (q (w 0x1aae0bf817689fb 0xdda356c68d0931 0x17741c686af81e6 0x17942f085a10b72) (w 0x17bc2c180148d63 0x1ad602480148d67 0x1ade2cf85bb0aea 0x167430486b50b6d)) (q (w 0x1ae6230851c8d6b 0x12d2259c5010965 0x116424244b589b2 0x147c290849a8d77) (w 0x132a35fc1ed0d7b 0x117424944cb8a52 0x1b0e290848e8d83 0x52360c6c109a5))) (q (q (w 0x14722c3c5f30b0e 0xcec31746c58996 0x182400a46c78c7e 0x15e400a46c98b3a) (w 0x115425546cb8ba2 0x10ea366c4710402 0x154306452d8a5a 0xcfc30f46cf8b52)) (q (w 0x116c23d46d1867a 0x1b5624f81450da7 0x170236bc6830a39 0x18ca36cc5bf0676) (w 0x5236dc6230676 0x28400a45898b12 0x14a424046dd813e 0x1b8633f84168dbf))))) (q (q (q (q (w 0x644371c6df0931 0x117622e84888dcb 0x12fa244c5150985 0x15d400a44bf8a52) (w 0x140429745758b76 0x11f223dc43b08f6 0x3cc0d0447d88be 0x1b9e290851e8b77)) (q (w 0x852374c10901ad 0x160c06b46eb866a 0x167406b45838c46 0x1154238459d8ca2) (w 0x102437444558186 0x2ec212842706c6 0x1ba615382ec88e3 0x682376c04b0d95))) (q (q (w 0x2c2377c0bb017e 0x1bb42e946f18092 0x7e40fe82f08ddb 0x7c637281f08de7) (w 0x7b237ac0550161 0x27c00a46f78daa 0x133629084cc8df3 0x1bf618886fb8982)) (q (w 0x1bfe220843d0bc9 0x1c0632d838d0cd1 0x1312381c2270505 0x1c1e1b687058d1e) (w 0x8d2242c6770909 0x1454258467783f2 0x1c2612682808963 0xfc385c0f302a5)))) (q (q (q (w 0x1341418281046a 0x7540e9856e8e1b 0x7b433d85268e1f 0x19ee0f085278876) (w 0x16da388c1d30ac9 0xdea389c55503c2 0x5238ac1f903fe 0x522b9c5730b46)) (q (w 0x52377c6f30dde 0xf522bfc5eb0afe 0xa7c17647178792 0x1c6e05d80fa8e33) (w 0x1c761af83630845 0x105a27fc45b09fd 0x14a4276471f87f6 0xa0a390c50f09db))) (q (q (w 0x46c0e547238456 0x3340dd472583b6 0x1b540f741bb837a 0x38c393c439037b) (w 0x13ee27d83d08e53 0x7ba283c5150a0d 0x14a4281472b8872 0x562396c4990a53)) (q (w 0x7ec13e472f8216 0x1af40f5473183f2 0x140a39ac4350e67 0x76c1f284350d72) (w 0x106235cc43902d2 0x20c00a47378a1e 0xd841e647398112 0x1cf601182828e77)))))) (q (q (q (q (q (w 0x72239fc6e70a21 0x1d0e0f587418d5a 0x1d160a384850319 0x1d123a3c485028d) (w 0xdba3a2c1690236 0x1122169c3e905a6 0x423487498a32 0x45408e874b8186)) (q (w 0x1d362908504823b 0x120c20b82d1031d 0x141423084570a1e 0x105a168c4390a06) (w 0xb54166818f0d12 0xb4621c82d107ce 0x137a3a7c3b707a9 0x7b23a8c5050a42))) (q (q (w 0x7543a9c1430d26 0x112400047558872 0x95414044498896 0x21c04080148eaf) (w 0x1d6e28985228eb3 0xa0a3aec3f90865 0x6b4168475f804a 0xfec1f342d187f6)) (q (w 0x64434484188ec3 0x118424c872a8d13 0x1ab40f644818902 0x1d9609a81288ec7) (w 0x123c3b3c52108ed 0x1dae0ea81ec8ed3 0x153a3b6c6bf0869 0x72a3b7c1a90356)))) (q (q (q (w 0x7540f586ad8d5a 0x46c2da47718872 0x117e22f84948ee7 0x10d224ac3b7086d) (w 0x1d4058477583b6 0x1de602a82808eef 0xd3e060835d069d 0x121a3bdc68d0a39)) (q (w 0x4440e5477d88b6 0x1dfe2308153091a 0x10623c0c1ab03dd 0x74c3a1478386fe) (w 0x1e160b487438872 0x1b8e0f586e3031d 0x13ca3c3c0e30e89 0x4140a745018a02))) (q (q (w 0x138a3c5c0fd0f13 0x5a40e444e38efa 0x1e3629084ee8efb 0x11dc34d478f8906) (w 0x117c0e3479188ae 0x1d9e3b384ee8f27 0x146625285190975 0xb4a3cac201052e)) (q (w 0x115c22c850509c2 0xb4e0a3847708f2 0x50a282c37d06d1 0x18723cbc45708ee) (w 0x181437c479987f6 0x1542b946f98c7a 0x1542d0479b80a2 0x1e7e17b84188f3b))))) (q (q (q (q (w 0x10da3c1c4390f05 0x10b42eb47a18772 0x1e962ea833b0f47 0x175419f827d0ba5) (w 0xcac15d83428f4f 0x15e43d380250dba 0x175419d85d70ba2 0xee41ea85e08f53)) (q (w 0x12bc12383ab076e 0x1f4000844d089e 0x130c0e582db0136 0x9841b9848f09de) (w 0x85433b845708b2 0x8e40ed847708f2 0x14f42ac814705e6 0x2c43ce811b0686))) (q (q (w 0x1ea4156805900c2 0x15dc2ed832b051a 0xcfc2e980d90b9e 0x1b7410b87a50bbe) (w 0x17442bc87a7004a 0xcec2eb85e70856 0x5840ce42478baa 0x1c6c08d82d3020e)) (q (w 0x1e74057834701fe 0x88414085dd00aa 0x91c19a8337042a 0x176c2e8842b0bc6) (w 0xcfc2e980d90af2 0x177c2ea833b0bae 0x91e3d380250f4a 0x1792169c1ad0bc9)))) (q (q (q (w 0x854182853d05a2 0x176c2e882210686 0x174c19d85d70492 0x8405842d1867e) (w 0x4241ba444d80a2 0xc7c07f80f905a2 0x17442ed857906a2 0xca422685e70f4a)) (q (w 0x5a419f85d3048e 0x175c21585e30b72 0xa0a227c5d50676 0x53c08280fd05a2) (w 0x115c24781c70222 0x64c2ac848303b6 0x113c02a80b100ea 0xc7c06c85b902d2))) (q (q (w 0x179c2bc842b0bc6 0xcec2eb8329089a 0x175419f85d3048e 0x60c1628072889f) (w 0x71c0b0819d00d2 0x76c23b8457091e 0x46c1a18559028e 0x113c04080b10f3a)) (q (w 0xc7c2f3844d002a 0x91c12a83230652 0x174c2eb87a50bbe 0x17442ea833f0676) (w 0x10ba039c0d90af2 0xbc4124824b0552 0xbec17f8085042a 0x9ec01c8343002a))))))) (q (q (q (q (q (q (w 0x87c17d82148307 0x10ba123c2f105da 0xca4125834d07ee 0xc0417d86a9042a) (w 0xbc41768227043e 0x2c401e801500ca 0x176c2e88183033a 0x60e039808b0af2)) (q (w 0x113617682390465 0x15c15380f305e2 0x1b740588039002a 0x174c19e85d70116) (w 0x113e03985790ba2 0x19c058827b05e1 0xf405844af80c6 0x60c25786cb0dda))) (q (q (w 0x1cc22782730116 0xf403280148307 0xbfc10f82ee8987 0xaec15e83428f4b) (w 0x1e9412382150f53 0x1eac13481828f57 0x113c04585db0ba2 0x9434e418380e6)) (q (w 0xc94058444f8306 0x1eb619e85d70d3b 0xbc43d6844f0ba5 0x60c00e8021004a) (w 0x7413f818380e6 0x9dc1b7444f804a 0x116427784e1075a 0x51c23b847908ae)))) (q (q (q (w 0x178213bc3470236 0xc9c05847ad850e 0x174c19e85d70f5f 0x8401282f1089e) (w 0xd0a227c073003a 0x1ec603982ed0636 0xbcc180871f0bc9 0x5840ce81a30f62)) (q (w 0x123c2f381db038e 0x11dc23084570a1e 0x168408d814708ea 0x177c2ac80d90872) (w 0x10ac2f1808b085a 0x11d6039833d0bae 0xcac38fc34105d9 0x1b2c02484748f63))) (q (q (w 0x1b7405887b1054e 0x174419e85d70116 0x113c0c180730af2 0x1ec628a84e088eb) (w 0xdfc1db84fb0289 0xf6c02185e104e2 0x1c6c06581050212 0x12c02a83410b42)) (q (w 0x60c06c84390162 0x17442ed8247089e 0x174c17882270bba 0xbb418085e508ea) (w 0x67227dc0730116 0x18c3d9c71b020e 0x22c2e986ed00aa 0xbc411384fb0502))))) (q (q (q (q (w 0x11d42e9844f0306 0xa0227dc0730116 0x19437685d30306 0x1ed623a844f09f6) (w 0x3ea3dbc2270509 0x19c0ce81070d2a 0x1ed405886ed00aa 0x1cc2bc808b09f6)) (q (w 0x11d42e9844f0306 0x60e170834281f7 0xd0a227c3370429 0x76c2ac4475866a) (w 0x8401282f089f7 0x1ee616082148f6b 0x3ec2bc877901fd 0x9fa3ddc0730d2a))) (q (q (w 0x1eee3dd801d004a 0x177424383470d21 0x1d410b82230326 0x36417f82ed05d2) (w 0x1bac07d85b900e6 0x10b419b85df02d2 0x1b74215832b0bc6 0x174c19e85d70f6a)) (q (w 0x15e42ed85d10f76 0x121e07d85b900e6 0x1b2c3a280490b41 0x14f42f2801d035a) (w 0x36417183010162 0xd0c07d85b900e6 0x177c18d8327054e 0x121c15285e3085a)))) (q (q (q (w 0x14407f448780e6 0x174c14086950ef2 0x15e424385d7067a 0x1bb2243c0fb00e6) (w 0x91a375c5d300a2 0x2c426181290496 0x17440a7803f0e72 0x121c03985790bb6)) (q (w 0x3fc07e80cb020a 0x3ec0398579044e 0x1b7405844c3804a 0x1bb62e88579004a) (w 0x17923a2c78b01fd 0x1e2e1fc83fb0842 0x1d1411184750429 0x1ce4172803f04a2))) (q (q (w 0x174c19e85d70dda 0x15e42ed85d10986 0x9424380fb00e6 0xa9c13d844c8987) (w 0x11360128039002a 0x85413583d50f59 0x88c1b982ed05f6 0x175c39c82a7089a)) (q (w 0xe42e98015067a 0x174401284c304f6 0x121c03985790bb6 0xa9c04182f0889b) (w 0xdd2261c44d00e6 0xa7c10a824b06a2 0x3e417881090552 0xcf42e980550e72)))))) (q (q (q (q (q (w 0x3ec2ed84c30bae 0x121c01c8015089a 0x1bb603985d10af2 0xc2c12d87390f49) (w 0x121c03985790ba2 0xbfc17447458412 0x1bb43a285d7054e 0xe400a844d00e6)) (q (w 0x1bb62e88579090e 0x174c19e84c30bad 0x5437680ff00aa 0x3ec2bc85d10072) (w 0x27c05840fb890e 0x1bb614185d28987 0x1ce426185d7067a 0x5407d844d00e6))) (q (q (w 0xd0a3a2c5d10af2 0x113417483198632 0xcf42eb807305fe 0x3ec22686ed090e) (w 0x1eee22682828ddb 0xbec17440fb81f6 0x175c12882150536 0x1cc2ed85d1067a)) (q (w 0x121c3a286ed089a 0x113407d85d2889b 0x3ec00e87ba81f7 0x1cc34e87b4889b) (w 0x3ec010801d090e 0x11342e9833d0bae 0x3ee0a985a080e7 0xf541ec810d073d)))) (q (q (q (w 0xedc1dc85e1089b 0x124422d84f30756 0x121e2ed81db0396 0x175234ec32904b9) (w 0x28c19d806505e2 0xca412f46ed8bae 0x174c19e85d684bf 0x852127c24b049e)) (q (w 0xbb43a2c2fb05fe 0x96c19f83250baa 0xf42ed85d10ba6 0xcec3d585d484b7) (w 0x93c12d82530bae 0x3ea127c5db0ba2 0x16e212dc1110236 0xc960d181ad033e))) (q (q (w 0x93c01e85d104bd 0xc0412d848684bf 0x1942ea82ed044e 0x175c05186ed0676) (w 0x1cc104825f0492 0x177c01e80950482 0x1a742f38559049e 0x2c4127803d0ba2)) (q (w 0x97e3a38190849f 0x1772243c3070429 0xd442dc837b0f0e 0xc9415481a10bc6) (w 0x14f42f282f1095e 0x92c1a185df0602 0x15e42ed85d104d2 0xcec2ea827b00e6))))) (q (q (q (q (w 0x1542d082730dd6 0xcec2ea87ab049e 0x12be2ed85d10bae 0x68234ec797091d) (w 0x1a6c0e385b902c2 0x115c22d84770922 0xd1c1d684ef09e6 0x179c1bd81db0bba)) (q (w 0x174421585e306a2 0x90403985790bb6 0x94c2ef824f04f6 0x93c25785590f3a) (w 0x94c2ef879d0236 0x6fa257c24f095e 0xc8c17846ed8196 0xcfc2ea833d0bae))) (q (q (w 0x16e2191c4af0ba6 0x1e5e0b081690342 0x12ec14b83e787ce 0xcc410084a50896) (w 0x115c281851f086a 0x105c287851108c2 0x178c2f383fb03b6 0x17942158559064a)) (q (w 0x1d1418082610a7a 0x16415382ed05e6 0x10e4191801f002a 0x173c2bc85db0ba2) (w 0x93c01c80730bb2 0xcfc2ea833d0bae 0xf8a127c4af0ba6 0x143c1a384610a06)))) (q (q (q (w 0xfec1bd84170bba 0x10b42f385df06a2 0x176c2e88439064a 0xa342f180730af2) (w 0xc042f2853d05e6 0x1e9c17882a505de 0x93c13e4297849e 0xa5c2eb833d0ba6)) (q (w 0xc8e15e8214852f 0x108421381850819 0xa0400f86dc8897 0xa5c12785790ba2) (w 0x1e5c0e444af8bae 0x105c2878461091a 0x178c2f383fb03b6 0x10ac29e85e5064a))) (q (q (w 0x10e417682f30602 0x156404a818300e6 0xcfc2ea82970bae 0x113a0c1c4af0ba6) (w 0x8940c1848d866a 0x174c19f85d50dba 0x15e42ed85d1095e 0xf9a0c1c5d7052e)) (q (w 0x10d428e84610a06 0xf9e039843903b6 0x8e4230c31b05d9 0xcd419b8215052e) (w 0x1d6a257c5db0ba2 0x179421a832505ee 0x10ac2f1844b0f16 0xcb403984390a7a)))))))) (q (q (q (q (q (q (q (w 0x175414b823b0472 0xcdc10a81db095e 0x15642ed85d1066a 0x1302257c5d70bce) (w 0x71c16d848f0a42 0x16e408d816900fe 0x14f40d0879d03b6 0x2c403385d30ab2)) (q (w 0xb842ea82ad067e 0x179c2ef82f30576 0x10b414683430bc6 0x60c257832b0856) (w 0x93c03985d10bae 0x1dd20c1c297042e 0x105c28884570a3e 0x12be2f285590872))) (q (q (w 0x5d424787910b71 0x76c08d83f70396 0x10a42ef834d013a 0x12bc1fc83fb0bc6) (w 0x15e42ed85d1065e 0x1a542ee87790b42 0xcec2ea833d0ba6 0x1bac2f385e50ab2)) (q (w 0x1794192824f067a 0xc0414080730a7a 0xa5c1a182f305c2 0xcec2ea833d0ba6) (w 0xf9a247c24f0306 0x13841b6837d0f16 0x178c0a2847908b2 0xbb42ac828d0552)))) (q (q (q (w 0x1de42d082170682 0xcb412786950bba 0x175424786eb0bce 0x60c19e85d30676) (w 0x19c38f4297852e 0xa5c07185b90342 0x1de42d080730dd6 0xcf42e986950bba)) (q (w 0x93c0c1833b0baa 0xcf42e98281091e 0x105a0c1c24f0306 0x56a127c3fb05ee) (w 0x177a0adc15d0196 0x1ae20aec5dd068e 0x1e2c21685df068e 0x15642f3832d0bc6))) (q (q (w 0x8ec11185dd0856 0x22c2dc831b05d2 0xcd419b82150e8a 0xa5e0c185db0ba2) (w 0x1ce21f3c7450685 0x60c22cc5790ba2 0xcac12883e688f3 0x11e414b85db0ba2)) (q (w 0x3ea1f3c4790142 0x64c0e380e30222 0xb8c14b834281f7 0x1d1a14bc3e70306) (w 0x1d40d681910236 0x6421f3c0e30306 0x68c23cc36d09c6 0x1794210842506fa))))) (q (q (q (q (w 0xb1c2d080e307ce 0x95c34c81530bbe 0x1d40398281007e 0x1bac29e808b0b72) (w 0x60c2bc87390106 0x174c11385dd042e 0xd0c2e885db067a 0x10821f3c2970bae)) (q (w 0xa0a247c37d07f2 0xcf437585d307ce 0x60c14b85d70106 0x1d14126827e87cf) (w 0x174c2ed83e705ca 0x1bac2bc85d10e72 0xa5c2eb8083067a 0x43c1ce42978306))) (q (q (w 0x109a1f3c421084a 0x4840af810b021a 0x54a257c15102a6 0x14041d544bb824a) (w 0x1cc168837a89c7 0x94c2ed8351063e 0x10ac2f181690bce 0x174c12a87590b72)) (q (w 0x175419d85d7067e 0xa5c2e885790306 0x120c24880fa85a3 0x13bc279845708b6) (w 0x3ee0c1807500e6 0xd1c07d825b0759 0x15640ed82d10bba 0x178c2f38169015e)))) (q (q (q (w 0x177c12080730856 0x9543ac85b904a6 0xcec2eb833f0ba6 0x17442bc81830baa) (w 0x2bc1404073852e 0xcfc2e9807301f7 0x1ce0c182970baa 0x10da0c1c1f904f9)) (q (w 0x46c1dc81430dae 0x154142425b8872 0x161c19d86b2852f 0x115e3d981a085a3) (w 0x116e29f85370029 0x13be308833d0c65 0x1292242c4850321 0x129610080010e92))) (q (q (w 0x24c037806b0052 0x58c0b3874a89e7 0x186c19e863c8a07 0x31606280148a23) (w 0x14de2c3833d0afd 0x15e62e0833d0b79 0x1a662a0833d0a89 0x1b44306833b0c15)) (q (w 0x188c19f86108d73 0x15fc19f86b28c23 0x1b7614484f28daf 0x72a366c6cd0185) (w 0xcfc2f5469d8d3a 0xcfc313471f8bde 0xcfc2d347398c2a 0xcfc30b47498b4a)))))) (q (q (q (q (q (w 0x2742af47598c52 0x1d1c0c9475b8c3e 0x189419d86348e8f 0x1d1e07187468f17) (w 0x1e462d3833b0b51 0x1e5e2a1833b0a89 0x10e41dc832f086d 0x18a419d86388f3b)) (q (w 0xd361ae834c8f4f 0x7b23d9c2390461 0x94c13e47bb8e82 0x108408784248f7b) (w 0x1f060b7819c8f7f 0xfec21d868b082d 0xc3c266852a8d17 0xc0417647c38876))) (q (q (w 0x11040f081ea8f8b 0x111437081ea8f8f 0xf3613683cc8dc3 0xf6a3e4c3b9074d) (w 0x6cc0f747cb871a 0x121e18284868f9b 0xf6c1ea813b0799 0x1f4611382f08f9f)) (q (w 0xd23c4c78902a5 0x11742634035807a 0xe441bb445d831e 0x12ac10047d381de) (w 0x1f56082871a8957 0x14aa3ebc52b0875 0x10ec28fc51f0a42 0x1f6602580b08a57)))) (q (q (q (w 0x10da263c4d9098d 0xd0a28fc43b0a3e 0x1f7616187db858e 0x7343efc45f0a65) (w 0x12843e341cd8876 0x122e251848a8fc3 0x1f8e21d818f0a66 0xbb23e6c7cd0b41)) (q (w 0x9f23f2c2e90046 0x7223f3c281003e 0xbcc1a147e983b6 0x1f9411982e88fd7) (w 0x9f43f382348fdb 0x1fbe18083e6846b 0x1c6a3f8c3010685 0x1fce0cd819d0042))) (q (q (w 0x67a3fac26d0685 0x1840ce47f78216 0x3be07783768ff3 0x941184395872a) (w 0xdea3fdc37506ee 0x108234bc3750d2e 0x1f1c2d047fd871a 0x200612582348fff)) (q (w 0x4241ce4803842a 0x12a62548200900b 0xe2a403c1ed0b41 0x20261b4836f0202) (w 0x802405c3010fd9 0x136426945198a32 0x13663ef843a89a7 0x168c3a482fb0fd9))))) (q (q (q (q (w 0x136626c81c88fbf 0xba2258c4b109c1 0xe341ea44e1844e 0x203e06c836a901b) (w 0xd3a408c1b30dc1 0x3041a6434f83fe 0x5e605f8178869b 0x3fa07cc0bb01f1)) (q (w 0x7f415540ff8176 0x10361b1840c8557 0x8da1a8c0c106a1 0x7e4117423783f2) (w 0x8c60fc8230845f 0x49a157c1fd055d 0x2f40944127817a 0xab60fe82ac8253))) (q (q (w 0x8ca07ec0bb01f9 0x2fc0bb423383f2 0x1aa61b186a882ef 0x4aa207c363081d) (w 0x7ec12e412b817a 0x9660fd825884bb 0xe821cec35f0739 0xd841e543a186be)) (q (w 0xe7e1af839e8797 0x1e6a355c0bf0d55 0x2f43b2479b8096 0x1ece0fc87b28ecb) (w 0xe1a342c4430d09 0xd5c1c4438786ae 0xe2e1ab838a8713 0x100a202c35b0809)))) (q (q (q (w 0x2dc0b6440386b6 0xf161ac83c482db 0x87214cc1f50531 0x2e41a4421d83e6) (w 0xd2602484ba8173 0xc9225dc5990df1 0x3c38643258366 0x91e37982468df3)) (q (w 0x19ea05ac0b50239 0x1bcc3d5411d8882 0x12be02484ae8cf7 0x2228c4510001) (w 0x11a4061400188a6 0x11a623580c288a7 0x30a235c46d0185 0x11cc09940c388de))) (q (q (w 0x80625382008267 0x10ea15cc4bd0571 0x14bc21d446d8a66 0x119629084648877) (w 0xae2099c5210265 0x145423142b98a42 0x119e251846688c7 0x802234c51b08d1)) (q (w 0x13e423542018a36 0x114626b845088d7 0x11fa237c4d70951 0x125c0004473892e) (w 0x2ee05d80148003 0x52064c0c90029 0x2f400a40c18182 0x2fe05f8014817b))))))) (q (q (q (q (q (q (w 0x52063c0c70029 0x165400a447f8b16 0x128e2c98014892f 0x52253c5530029) (w 0x163c00a44a98b32 0x1e00380d6802b 0x35a006c00d01ad 0x15ec06b40118022)) (q (w 0xd540fb80b881af 0x12f62fa85888173 0xd4226bc1ff0699 0x7fc060435186ba) (w 0x35e2fa80d68183 0x125a23fc5f708fd 0x17fc25144978c02 0x129e2ad84a68947))) (q (q (w 0x52254c6050951 0x110435340158bf6 0x145600186f889f3 0xd0a28dc70506d1) (w 0xe7c1ed452184d2 0x14be39d813b0196 0x2743f44533889a 0x1f5c36185550aa7)) (q (w 0x5842d487910ab7 0x22c2cf457b8b6e 0x16c41db844c8b13 0x1f5c28e879d086e) (w 0x76c0e486c30d1a 0x16ac1968555013a 0x58421485af0686 0x10940ca86aa8b17)))) (q (q (q (w 0xbec176805f0b16 0x16a42d582150af6 0x168c1a685b707ee 0x11042d041958852) (w 0x1f742db81950af7 0x6562d185ab042a 0x6522c5c4ff07a1 0x168c2d582150f52)) (q (w 0x1c05f41958856 0x2743a1458f801a 0x16842aa81b30b27 0x5842db85390ab6) (w 0x16a42d1834d07ee 0x2742aa455b8852 0x15540d987c68b2b 0x11b425085390b42))) (q (q (w 0xb8429045998b6a 0xaa43cd82830502 0x166419e87910b4a 0x6542da855b0b6e) (w 0x1d8c2d045218b52 0x16dc2aa855303b6 0x168c1a683f702c2 0x1f5a1a6c4290b52)) (q (w 0x90c3e1455b899a 0xc541d284368b33 0x1a3426586e70396 0x16840f684990936) (w 0x15542db81db013a 0x10a42d78343065a 0x115c2cf45f5851a 0x14c426382d900fe))))) (q (q (q (q (w 0x14e4002806100ce 0xc042d387910556 0xd3414685f505e6 0x16a40ca820f0a42) (w 0x148613683d8869b 0xd342bdc57b0b6d 0x17d623380a6869b 0x76c04e84350a4a)) (q (w 0xd0c2db832d0aaa 0x1f3429c45f787f2 0x16c434285170942 0x1a122fdc2f30b5a) (w 0xe0c36645ff8e7e 0x17ec0ac83da8c03 0x103c06680d1073e 0x65410785b50bee))) (q (q (w 0x103e1a683f90b52 0x1e442d280fb05d9 0x10d428e8687067a 0xcb4134855503b6) (w 0xfe40ca83430b52 0x1dd207dc34d0b6e 0x1a1c28e8555065e 0x16dc07d83010f22)) (q (w 0xd341fc85a9081e 0x14030845681f7 0xd341f680fa832b 0xd36343849881f7) (w 0x3ee215857b01f5 0xc5a207c2490469 0xe412e45f78df6 0x1be6141827d0bf7)))) (q (q (q (w 0x1cea382c4e10b49 0x1c361ea83db0276 0xa86150829d0f21 0x2742adc55b0625) (w 0x90c19685550e77 0x1d8e20387fc8e7f 0x16d434384990f99 0xd0c3d4c4870a72)) (q (w 0x10a42d785a50e7e 0x10ac2d485a30b56 0x16c41dc851e8e7f 0x13623d5c5af03b6) (w 0x1c341b883f702c2 0xcb412087ab04fa 0x16dc0ed82bd058e 0x201a3d5c555013a))) (q (q (w 0xc4c26a87c38942 0x15540ed809d0f56 0x1ea41a185b7065a 0x85407d84290e7e) (w 0x10ac2d485a30b56 0xcf417d87048e7f 0x16a439f82a10f22 0x16ac10a80fb0856)) (q (w 0x1afc21b42a18b46 0xcb4389851e8e7f 0x1ea603082aa8a3f 0x7ba3d5c13b0e5d) (w 0x1a542d2434d869a 0x10623e6c2410486 0xdf43eec1ef0cfe 0x15ca403c3d50fd3)))))) (q (q (q (q (q (w 0x204e0068011000e 0x28a40ac0d906f1 0xe940e54817800a 0x76c3eb851f0d86) (w 0x156c2aa809d0aaa 0x16842aa809d065a 0x147e2db84290b5e 0x10a42d787cd0611)) (q (w 0xd0c150820f01f6 0xcbc2aa42a18a3e 0x126426585950626 0x16840ea81b303d6) (w 0x16dc2da82a10a72 0x147e1c687ce8543 0xee421b87c30a49 0xedc39f455b83b6))) (q (q (w 0x16c22cac38d07aa 0x75419785950ab6 0x16dc2d785a10aaa 0xa8607d84290542) (w 0xa86150842b0b51 0x20c2adc2a905e1 0x169411382830f36 0x16562d48791067a)) (q (w 0x16522d2c22d05e1 0x15ec07d82a10856 0xa86373843481f7 0xc422bdc4a103d5) (w 0xcf438245958d8a 0x10d2362c5a90f22 0x16560ed809d0b2a 0xfec0ed82a10fad)))) (q (q (q (w 0x165614885948543 0x3ec2d982a10b69 0x6b420a42a1865a 0x22c1bf85390b3e) (w 0x1b143ef82470b5a 0x148c33e82a10f22 0xb0419685b10eea 0xfec19a8555057a)) (q (w 0x16dc07d85b30b6a 0xa862d185ab042a 0x1c341e680cb073d 0x16542d343cd889a) (w 0xcd42d48555065a 0x3ec2d985b507f6 0x168c2d582150b6e 0x154c0b48588882b))) (q (q (w 0x76c21a852508be 0xcb420a82ed07f6 0x16a42aa82bd0582 0x3ec2d985b5066a) (w 0x168c2d582150b6e 0x1e6c1d88280882b 0x91c041844d079a 0x10543c886c50fbe)) (q (w 0xcd415e82c10542 0x91e2d185ab042a 0xc4426a84a10ffd 0xa0a150c1a3013a) (w 0xe400183cd8cee 0xc42291c25d082b 0x162621a855307c2 0x1b9c2a983e10869))))) (q (q (q (q (w 0x7ac24c849b0d1a 0x68c15081db0b42 0x16a42aa85b7065a 0x109407d85b3066a) (w 0x85416082c7048e 0x10ba123c5a30b56 0x1e6c2b9828104ae 0x1f7c17687e50106)) (q (w 0xaf412387910d8a 0x85407d82c1066a 0x91e1a185a30b56 0xcbc150c1e10ed9) (w 0x427543e187f6 0x14042624387870e 0x8641a382d7074e 0x1f222b9c2910486))) (q (q (w 0xfec1a386850e42 0xf0c1e086cc8b2b 0x6cc0ea86e08783 0x14e42db83fb0b42) (w 0x16cc2da824705e6 0x78440843c381f6 0x1a1618283428b53 0x1622362c7ab07a9)) (q (w 0x91a2c4c32f013a 0x16ac10a83c3060a 0x1afc3ce42478b46 0x19c0ca43c383c2) (w 0xbc22d1c2af032b 0x16ac40946bf803e 0xa6628c82988e0b 0xbbc1748061055d)))) (q (q (q (w 0x169604685a48a33 0xe9a390c21705dd 0x13aa131c26704c6 0x8ec1bb426788aa) (w 0x8b4177473f86f6 0x89611282148edb 0x149a3bac0630339 0x4742d0479b83aa)) (q (w 0x86416b47ab8aaa 0x82410583388f87 0x11b425086a68f9b 0x8241c7870c8d4f) (w 0x1cee121873a871f 0x3e23efc23b0895 0x1ffe1bb8375004a 0x6840cf817f02f1))) (q (q (w 0x204e04380f71023 0x85240cc3970429 0x1db217ec30305fa 0x8e43fd476d811a) (w 0xb1c22547fb86ea 0x20761c687fd1037 0x207e10583970895 0x16da410c3c707a9)) (q (w 0x6d421247ab8f56 0x20960db84269047 0x91a413c13502b1 0x1fc2414c20b041e) (w 0x334206482b84d2 0xa443e1482d873a 0x208e20488228f87 0x9f2417c24304f1))))))))) (q (q (q (q (q (q (q (q (w 0x76c2c448318496 0x20ce1fc84228b13 0x8d241ac22706e9 0x109241bc27d0472) (w 0x1a04177440b8816 0xe3438d46818452 0x87c28c48398732 0xfec21a483b8416)) (q (w 0x12b610084ac907b 0xde241fc2690f71 0x8ec13e484186fa 0x211612b82809087) (w 0x211e154808505d9 0x1a54424c26b07a9 0xe5c386484b871a 0xaa4176484d842a))) (q (q (w 0x20061048800909f 0x89c34a85fb0505 0x14be135852e8bf7 0x1132424c8490e19) (w 0x8ec386452f8a5e 0x82421584290df2 0x214e297823490a3 0xcaa191c2690645)) (q (w 0x2c242ac2f104f6 0xeb242bc32b04f6 0x9043f34859823e 0x217615d82ae90b7) (w 0x89c177806109c1 0xdd411e869690bf 0x218e14882d890c3 0x1b82432c29105ad)))) (q (q (q (w 0x1bec16f486787f6 0xc7c13e4869861e 0x21b6156832a90d7 0xc42437c22110d5) (w 0x117c0e54871813a 0x21d61c6837490e7 0x2ea43bc2c30819 0xbba43cc02100c2)) (q (w 0xa1c2de487b8452 0x21fe0d985ca90fb 0x10da440c1d303d9 0x1a4c0a1488383b6) (w 0x754356876a910b 0x99613283c4910f 0xaaa1e2c155029d 0x3f40a948898576))) (q (q (w 0xa4437e488b8f12 0xb0422746fd90ca 0x5443b28152889f 0x2236094814c90cb) (w 0xdda410c821090d 0x754433488f81d6 0xa0a449c1b31123 0xaec3d4489580aa)) (q (w 0xa442fb87c28f53 0xc5c37d82d68bef 0x19d633a836a8df7 0x3f23eec37f0fb9) (w 0x3ac0a648978212 0x2266136844c81d7 0x1e8244dc09d0e49 0x1c960ed87250ef6))))) (q (q (q (q (w 0x108244ec0d90289 0xd4195481b9036 0x112c41683e6913f 0x1d463a883e28897) (w 0x20b6174887905dd 0xdec1be80d90d11 0x5a40c7468986ea 0x162e21c858a90f3)) (q (w 0x51a450c1a90e51 0x1f8428448a388fa 0x5840d183e900e6 0x1d52284c1a1033e) (w 0x20c26147558236 0x10e40d486e28987 0x12040c746e383a6 0x1b940f7418f8352))) (q (q (w 0x1b9642e82ee8903 0x4a23f0c05f017d 0x219444580fd0196 0x2c2452c88b0076) (w 0x6a424048a7806a 0x74c0d481f08903 0x8e411941f18872 0xa9c454c2f105da)) (q (w 0x9d613a87c89157 0x54a3e4c0f3033d 0xa5a456c0bd0176 0x222a14bc1f903f6) (w 0xa0c1408227007e 0x2240418586915f 0xdec08480f89163 0x14439140f986ea)))) (q (q (q (w 0x7c603f81f08e47 0x50c3b4c769038d 0x50c3b383aa9167 0x150c041845a8ecf) (w 0x22de113837a916b 0x33408381790339 0x1d2a45cc8110e36 0xf8a45dc0e501ba)) (q (w 0x12b410e48bd868e 0x5a40c641f383e6 0x87636a8880831b 0xd741af88350c81) (w 0x5063498140895b 0x7de0fb83550e95 0xd7c1b083d50c8d 0x8f411d82ee8d27))) (q (q (w 0x23060888770917f 0x2042459c11b1165 0x51a461c8b9003a 0xbcc39047698ed2) (w 0x7400f837a8e43 0x126434186a2918b 0x19743aa8668918f 0x1c3c0f645b18b62)) (q (w 0x1aca465c4991193 0x23a466c0870102 0x2c2467c0030016 0x21c3f048d1919a) (w 0xa0a469c19f0336 0xdda46ac70d0476 0x1fc24048d7871a 0x236603987970872)))))) (q (q (q (q (q (w 0xd2c31b80b50ea5 0x10041be863b06ee 0xbdc20b841910ce 0x19f419d85f10c62) (w 0x236e21c81ef093a 0x24c3d382b70781 0x109421182f3071a 0x161431883f902fa)) (q (w 0x12e414548dd8be2 0xccc19883c10402 0x17c42c286310da2 0x10e446e84350676) (w 0xf443d3428b8676 0x108c25cc37d071a 0x58c145843307f2 0xcec0f088db0c7a))) (q (q (w 0x126c373807f031e 0x127c27f849d08c6 0xa2e21c81a903de 0x18ea25cc4390971) (w 0x1c8c2c348db82d2 0x1e5c31f828b00b2 0x36c3c5856100e6 0x236406c80e301c2)) (q (w 0x1ca145c33b0d72 0x36421c8561043a 0x17cc14585c111a6 0x44168421d8676) (w 0xb42145c6db000e 0x18fa46cc0870102 0x236a46ec63b07f6 0x1a8c31b48db8852)))) (q (q (q (w 0x23860b486e291bf 0x158403f88db0dc5 0x1b8e3cb80730676 0x237a46dc26904b9) (w 0x7bc24c86830dc6 0x1cc10e81a30872 0x231c0f748e38676 0x1cc10e81a30872)) (q (w 0x4f4137804491cb 0x22ec3c5881d02b6 0xff408883b7028a 0x71c0178435086e) (w 0x1d0c02c863f03c6 0x10a431d881103a6 0x6840b088e50c6e 0x6dc145812d113a))) (q (q (w 0x238c2e088d9036a 0x18c436d8343065a 0x158409f85f10b0a 0x1b9c24c868d0d06) (w 0x10e419d81ef0936 0x166039821d0346 0x142408c82d509e5 0x18fc05786e30b82)) (q (w 0xf7c1a8824b0502 0x15842f885850c62 0xbcc24e84630f2e 0x17cc36d848704c2) (w 0x3641bb83450286 0x7bc24c8683028a 0x1cc19d81a30872 0x87402c841f0d72))))) (q (q (q (q (w 0x142608d86368517 0xddc145863b0696 0x3640a18059083e 0x7bc24c8683028a) (w 0xcec10e81a30872 0x2004284428b80e6 0x1a0c35c81430516 0x68c21c81ef0932)) (q (w 0x1642438073043a 0x16619d85f30db6 0x1b1a145c6c507b5 0xb440ba863b07f6) (w 0x18f41bc81a10456 0x22740dd86b911b2 0xa2c3d387dd0f16 0xbdc20c841706fa))) (q (q (w 0x1a0c33e80590c7a 0x1e5c0f78499093a 0x10e410e81a300e6 0x229a02cc13f0676) (w 0x18f417b86dd00ea 0xb42f885850c62 0x1e5c2b080590096 0x68c0f7849d08c6)) (q (w 0x1ae4039833b0872 0x42758388843b 0x18c436e807900fa 0xb419d85f10b0a) (w 0xb4608184110346 0xe2427482890401 0x104416882f50206 0x17c43188365043a)))) (q (q (q (w 0x118c3cb856100b2 0x10e40d181ef093a 0x4ca100c0730676 0x77e0ef81150776) (w 0xc1c126867704fd 0x12c00186db090e 0x774054421d8d72 0x126c232845500da)) (q (w 0x1b72054c43903de 0x1bc17a82b905aa 0xfe419680a90956 0xa2410e84210686) (w 0x17cc2f885850c62 0x12742318797005a 0x12c422863703be 0x7bc24d86b900b2))) (q (q (w 0xcec2b080730872 0x1e2c1bf83810c7a 0x1e9c19d81a30402 0x1b1a037c13f0516) (w 0x95c31b80a98772 0x1ae402581dd8502 0x1bc0ee83d083bf 0x12c09f828b0f4e)) (q (w 0x127c27f86b900b2 0xcec21c81a303de 0x2a41e8406f80e6 0xa0c11d84148153) (w 0x16402583650502 0x1e7a0eec06f0d72 0x77c3d342018872 0x18f40efc38d0972))))))) (q (q (q (q (q (q (w 0xdf40ee878b0402 0x127c33e84ff00de 0x10e40d181ef093a 0x1cc19d879700b2) (w 0x2a621c80a880df 0x2a43d383970799 0x18f40ef88450c6e 0x127c33e84ff0402)) (q (w 0xc21c81ef093a 0x1e5c35c80590096 0x2a61be80730676 0xce20eec23b0ced) (w 0x1094163827f049a 0x1ae4025821d0686 0x77e2f9800303ba 0x85424387db0849))) (q (q (w 0x77c1c98281049a 0x1b6c05481b30c7a 0x1ae402c804b0be6 0x1bc039833b0f2e) (w 0x109c38484868153 0x12c19d85f30db6 0x2a403786b900b2 0x1ac014838680df)) (q (w 0x1ddc01580930dba 0x16143188365006a 0x12c016833b0be2 0x4540fb41df85ee) (w 0xa43a783ab074e 0x1ddc049806d00d6 0x1e9c14080350482 0x21141bf83830c6e)))) (q (q (q (w 0xb42c281df0f16 0x158435c80590096 0x126427682f70152 0x127433e820108c6) (w 0x18f40d9843903de 0x1e5c039833b00de 0x16611c86768053 0xd0c3d3880d0611)) (q (w 0x9a413583b90cee 0x9741d58209041e 0x54c08883b30c6e 0x1b7c276819101b2) (w 0xa0412087c70932 0x236436c81a900ea 0x1ae43c882830046 0x1e5c36880290d9e))) (q (q (w 0x1b1c19d856100e6 0x3643bf849880db 0x10e40e981f103d6 0x1e5c03985610352) (w 0x1b3c03680b1012a 0xa43c886d10676 0x1cc21c888080df 0xd0a049c33b0ac2)) (q (w 0x82c11c80a98672 0x3cc33b8209022b 0x1a340e5811102a6 0x74c00280930932) (w 0x25403785c10146 0x1cc2b0806d0162 0x1b3c35c87910506 0x1b6368833b0052))))) (q (q (q (q (w 0x2c446781150a29 0xa0c036803d049a 0x1e4436886cf0502 0xa619d86b90052) (w 0xbdc0f7867f0f05 0x292036c4390366 0xf92035c09900d6 0xe5c1ea406f868e)) (q (w 0x26606881268127 0x11b208ac4470cd1 0x7c60ea81df8f26 0x19240068007092d) (w 0x1c05e814c83ef 0x1c05d80d7001a 0x87600880d7001a 0x9fe18e82bd055d))) (q (q (w 0x78419787330f41 0xae600886ca8517 0xae2168c2870ba5 0xae62ed8007001a) (w 0x175a16ac04f0d95 0x13c06442f58486 0x12416a434b8092 0x8c639f823085ab)) (q (w 0xe1e2ee82190ba9 0xeae08581070299 0x2192155c2bd0555 0x199a1ddc1530246) (w 0x2c21e6c61b050e 0xc040df44ab809e 0x142607980568973 0x14563f788bf0841)))) (q (q (q (w 0x1bba255c0890955 0x1e6430c45f38116 0x1b1614385408cff 0x15a2363c2870a95) (w 0x1832367c55d050e 0x840a846d1850e 0x10a41a740218036 0x8f440246d9876a)) (q (w 0x109a36dc423084a 0x1034161820b100a 0xdc09446db8db6 0x41c06583ab02a2) (w 0xdfc1e840cb8216 0x1b8e1cc83da8dbb 0xc4a384c15707b5 0x12c41b447338486))) (q (q (w 0x1d0e3a883688963 0xabc28c80050465 0x1d4644281e88e9f 0x7923bbc11b0751) (w 0x1be20f1c1e301a2 0x79611a867704d2 0x1a461a386910875 0x20b23bfc29110d1)) (q (w 0x3c4013478b804a 0xd0a3c8c04f010e 0x28405d47939036 0x6040cd4799813e) (w 0x1e9e37786b28f3f 0x1f6e19b82510655 0x1fbe174823b0fd9 0x5e2402c0370299)))))) (q (q (q (q (q (w 0x17e0cf819b00be 0x542434c04d115d 0x4240a84805900a 0x7741414109821a) (w 0x221610488d49103 0x2276104825d0501 0xa21a8c1ff06a1 0xb8c3d440298596)) (q (w 0x196032827e8f53 0x20fa13fc08b1199 0x7f4191483f83f6 0x1dae220876a8647) (w 0x20f22c7c0110b1d 0x10fc3d0483d887a 0x218e19d88628f43 0x207a3e1c33d0f85))) (q (q (w 0x1a94468481f841a 0x22ee22186dc915f 0x204a14cc1f50531 0xc4344813800a) (w 0x1c9621f872490d3 0x103a345c43d0d15 0x10f41f0440f8412 0xf0e21f83c287c3)) (q (w 0xf0239ac4410e69 0xcf42fb435986b2 0x17de19d86fa8783 0xa2a300c3570c01) (w 0x1114403428b888e 0x163e06b858e8df7 0x221a403c3031075 0xcf42cc48878882)))) (q (q (q (w 0x1bf619d86fc8b33 0x7c23cdc4410f35 0xcec3bf41f18882 0x15ce19f85728677) (w 0x9723bfc4470fb9 0x1afa190c03d0642 0x3c440846bf8036 0x23360f087348fbb)) (q (w 0x205a467c0ad029d 0x94c14048178006 0x941b9889691a3 0x201409b8128912f) (w 0x2043e04137829a 0x5e4002871a8f83 0x86432d48d580be 0x8cc17748d98c3a))) (q (q (w 0x239609b83d891c7 0x1e82473c01b033d 0x5d40d048e98dce 0x19da475c2d50102) (w 0xe8244ec895113a 0x184a1d0c3770e7e 0xa1c30d473f850e 0x23be3e0801091db)) (q (w 0x23c632d837f0cdd 0x108a133c2670711 0x3c405d4389871a 0x21c45648f391a6) (w 0x6040ce48f58102 0x76c41e41818846 0x195c1bf866a91ef 0x23ee00888ac91f3))))) (q (q (q (q (w 0x1c00680110951 0x8c41bd48fd8c9a 0x1dd604087748463 0x24359827f0de5) (w 0x18ac1fd862e91ff 0x240e3bc82309203 0x532482c2530fcd 0xc7c1a149078246)) (q (w 0x7ce17c81f29213 0x193432483fb0ca1 0xf2c022813c85f3 0x4f61438618808b) (w 0x3021e5c2870c39 0xd74003800d0022 0x243607983a09217 0x34487c0110175))) (q (q (w 0x244e15f840c9223 0x245633483fb0cc9 0x4f61e583fb0279 0x172a368c32f0da1) (w 0x112a48bc5c907f6 0x210c1ce4919858e 0x20de0c18836873b 0x67a421c1490501)) (q (w 0x8e43dc491b8046 0x1ee617682f10de6 0xf62473c01d11cd 0x67248ec4870792) (w 0x14ac41e491f810a 0x22c3e4452b887a 0x219401f89029243 0x3cc11880550e16)))) (q (q (q (w 0x1a72481c3511026 0x96c2a486d90222 0x11342a581db013a 0x1de429c86950a8e) (w 0x1d1441f826d0a6a 0x151434c879705fe 0x1044196853f0a8e 0x1d1442f845a907f)) (q (w 0x1a5414182690096 0x1c8c29f8547044e 0xcdc43782149247 0x151c4918797066a) (w 0xee42a449238a7e 0xedc1ea86d90a96 0x44424d86e7086e 0x14f40f0875303da))) (q (q (w 0x1de413e85390476 0x248c21c832d063e 0x151c19a82150a6a 0x24962a883370a7e) (w 0x7b424c868d1135 0x249e29e81e10872 0xc8412e86a510d1 0x14e402a877904d2)) (q (w 0x1e5c29a83a3124e 0x1ee2190c9250a8a 0x9a41918257116a 0x12541da49278a8e) (w 0x1d4c24d81110dce 0x249c3bc85390ed6 0x15243408429069e 0x1f3429e81e10642)))))))) (q (q (q (q (q (q (q (w 0x10e419683010a6a 0x24943cb80291246 0x14f41f085348643 0x116c17682a90a9a) (w 0xa4140804b116a 0x20fc3cb86810a8a 0x125649283210a9e 0x95c49388b50f49)) (q (w 0x1e5c0148681092a 0x2494190854f107e 0x152c1e1853c8f2f 0x14d43e684950a5e) (w 0x1e5c2a489230a8e 0xc8649285450642 0xbfc14180af05dd 0xc842a843c3843e))) (q (q (w 0x7843b787348643 0x7b435e883c892b 0x14f440d81e10a9e 0x14d421c832d0476) (w 0xcdc3a28335042a 0x15342a8853f0a8e 0xcfc2a18699054a 0x14f235ec3210a82)) (q (w 0x153c1fd8495892a 0x1e5c40f86c68f2f 0x1af4177808b0a76 0x85429a82a50a9a) (w 0xcdc3a28551066a 0x150c29f85470d32 0xcb41908541067e 0x68c466853c8d7b)))) (q (q (q (w 0x1b1e210842707f2 0x12541fd842b0a99 0x22c29d86c70a9e 0x1af417482ed0476) (w 0x14d410a87450aa2 0xcfc19a83370a86 0x151c19085410d32 0x7a2190c32d0a7e)) (q (w 0x1c00a44958daa 0x1af63228011001a 0x1a8a363c47d0d45 0x124624886d38da6) (w 0x1ffa36ac11b0ecd 0x46c3b44767871a 0xd7c1b083d48ed3 0x11e6071847886c3))) (q (q (w 0x1e2e00180090f15 0xc00e8129029d 0x1c23f479781fa 0x1ffe320800d0022) (w 0x2d20fbc01103ed 0x11b2072c0e501ba 0x196241fc0e31146 0x1432451c5cb01c6)) (q (w 0x5f40b6840308e6 0x1bc1fe80c282db 0xdec228862501be 0x6402d802f022e) (w 0x21e43c281c701b2 0x18ac2af8169031a 0xcfc2f686210b02 0x1b7c34685290d0e))))) (q (q (q (q (w 0x6622081eb0932 0x1d240278231046d 0x1d404a811b0162 0x21e40e481c701b2) (w 0x1b7c3468687031a 0x9cc0f580190932 0x660b4844103aa 0x64017c1a90a85)) (q (w 0xd7c21040198c56 0x38c329447386c6 0x22d60a286a30b8a 0x233627c811503d1) (w 0x199a353c4410d4d 0x1722491c447088a 0xd322e4c5c50852 0x201446949258356))) (q (q (w 0x1bb606886ec924f 0x1e52494c42d0c3d 0x53a158c30d0562 0x21cc236430d809a) (w 0x21ce1db880c8f2b 0x72403a80950de9 0x5a436f868d10f2 0x24b602a88d09257)) (q (w 0x24be02a86b90d0d 0x2441db86fb0805 0x18a421a8437056e 0x1e7419780a50a1a) (w 0x150c03d855f0002 0x59c0a980d90322 0x724088811f02c6 0x17b4343875b0ee2)))) (q (q (q (w 0x1a3436f861f0b02 0x126c37384650932 0x58e0ea844103d6 0xc4e21b83a50625) (w 0x7ac24c892f02c5 0xbc0ea84410b7e 0x10ac1ef85d50b7e 0x620b1c4290c4e)) (q (w 0x1ae4216862706a2 0x1264495860b0d4e 0x18ac0ea844103d6 0x58c2df85d5005e) (w 0x58e143860a8033 0xf6a159c2b30809 0x7642294403872e 0x6600c862e83b3))) (q (q (w 0x1752202c3b70eb9 0xdaa353c62f0f36 0x110424a438b8716 0x85224ac0e303aa) (w 0x231c27c475d84da 0x18bc01784949257 0x7542208750892b 0x2e41fe83e48ea3)) (q (w 0x422884db0186 0x21e407080db00b6 0x18ac3be8169031a 0x1d4408c81130852) (w 0x126436f868d0a52 0x160431085ed09f2 0xbc1d181d50b7e 0x631785bf092a)))))) (q (q (q (q (q (w 0x4313802f1255 0x642d385bf0baa 0xe3c10a40018c5e 0x38406d85028033) (w 0x77a017c1130232 0x10b43ad405b8236 0x46c24881ca8173 0x11ee23d86a083bf)) (q (w 0xace1f282b307d1 0x160a248c11b0d35 0x7b224ac1b5036e 0xf2440c44db918e) (w 0xf722c0c3d907b6 0x71a202c423080a 0x843f045838236 0x3cc3e4819b100a))) (q (q (w 0x70413283a88043 0x996402888c8383 0x682077c10f01dd 0xf842af43f387e6) (w 0x18ac31685d51252 0x214a34dc62f0852 0x188c21586b910a2 0x98c15846a18bde)) (q (w 0x22f4037883d00ba 0x126c27685290dce 0x24043b583470932 0x18842f686a10c56) (w 0x18b42ea862f03aa 0x1a6c31386250d4e 0x127c27f86dc80bb 0x11042a181b303d6)))) (q (q (q (w 0x18a41dc85d503aa 0x189434d862700ba 0x157a02ec62d0c5e 0x18ac30f883d065e) (w 0x2302037c429085a 0x150c3ad870b0366 0x42ea86b900aa 0xdf43f584128563)) (q (w 0xd4441e86af065a 0xac4215862b1202 0x1274373867d00de 0x1a9c02e876b0936) (w 0x75422080010b4e 0x17631685d50c5e 0x17540ea84410ea5 0xac608d888680df))) (q (q (w 0x1a6c313811b00dd 0x29a02ec62f00ba 0x11942af80b9065e 0x10b430f876b0936) (w 0x1be2ea862f03aa 0x203a05cc48f0865 0xf64202813706fa 0x10d415b816c880b)) (q (w 0x1b9c0e4806b014a 0x126424d868d08ca 0xf7c2af876b065e 0x187c217875b0a86) (w 0x18bc0ea84410312 0x17403784110baa 0x1d5c45741c98002 0xcb421a42b780aa))))) (q (q (q (q (w 0x123e212834307f2 0xc14294c2ad0fb5 0x123c2f78623090e 0x55c24a88ef11e6) (w 0x123e2f7862302aa 0x9d624c84ed04e9 0x125448e84750b01 0x123c20285ef0c46)) (q (w 0xadc30582750c52 0x1b9c24c84dd0c5e 0x189c31283470936 0x9d6000842b0c56) (w 0x28413f87dd0d65 0x9d215bc001013e 0x175431781d50882 0x240a13ac42b056e))) (q (q (w 0x1daa15bc0010856 0x18bc0e482b704ea 0x1a9c037805d0baa 0x1dac463862680bb) (w 0x1bc02e85a70c5e 0x3a402f405d8baa 0x72610b837880df 0x14ea13ac05302a5)) (q (w 0x14f215bc76f10fe 0x722169c76f05a6 0x19240fb41c981b2 0x10161cc83d483ef) (w 0x174a23ac0bb0335 0x16642fc448f8f5a 0x157224ac1f50be2 0x67a2d3c60d013a)))) (q (q (q (w 0x5140f780d90346 0x17b61c68426833f 0x17be0ff81f906e9 0x198223ac0bf08e9) (w 0x1114492460b8ee6 0x188622385268c3f 0x159a312c16909b1 0x141421346278486)) (q (w 0x18541dc86168a0b 0x1c00884a68c53 0x44251469b801a 0x1b32350c00d000e) (w 0x18c631885850be2 0x20ca353c4090711 0xa3c25246dd8346 0x19843c3866a8ea3))) (q (q (w 0x15b444d863c8eb7 0x18523b7c6610cde 0x46c32e47738d46 0x1f6e1a387768f0f) (w 0x302350c6470d41 0x198a3f5c085011a 0xee43ed480f8236 0x20ce1af83749033)) (q (w 0x115a41ec22705dd 0x243a429c58f000e 0x21e600680d7000e 0xdfc39bc6870e6d) (w 0xf6413586f890ff 0x1eca446c2270d2a 0x17a44dc02305ca 0x1fca36dc71d0db6))))))) (q (q (q (q (q (q (w 0x158c34d47f391aa 0x22f63d086388d37 0x1c0a453c04b114d 0x21fc25148c18096) (w 0x23fa43fc47f0952 0x81420748c7801e 0x20061028800881f 0x7ba0c0c1b50301)) (q (w 0xd5c1334447888e 0xbe05b802e84cf 0x160205bc0b70a05 0x4c463435781a6) (w 0x160619e87328a07 0x2f2399c4450f01 0x2fa05ec0870102 0x7c37248c78096))) (q (q (w 0x1a8c33046bf8d7e 0x136404e85668dcb 0x1b142a544d980b6 0x1b1604e856e8a97) (w 0x1c9246ac6a30cc5 0x136431b48ff813a 0x1c54010405b80b6 0x134422402181e6)) (q (w 0x17c08287f289b3 0x18a43ab80148e2b 0x1fce45d82870772 0x98c15a83fd0d99) (w 0x98e0ed88830866 0x1ba366c8430db1 0xcbc47b406f819a 0xcd419b80189087)))) (q (q (q (w 0x1cfc32a4019885a 0x22ee08881c68e7f 0x247a47bc0e91009 0x214374490f82ea) (w 0x1dfe0d9877e8dd3 0xd662c685f906b1 0x16360d080671021 0x7b248ec2971159)) (q (w 0x9fc37741418282 0x124352427f813e 0x24a604086f4924b 0xabc10582bb11c5) (w 0x19e601f867891c7 0x17742f186910bbd 0x238e47188a89257 0x152247bc15711ed))) (q (q (w 0x9ac226492f8d46 0x1be413e82090422 0x24c605788f48df3 0x22e23fcc0670ff1) (w 0xe1c2e94933832a 0xb2c050827e926b 0x17743ed85e284ff 0xa543a847db8bbe)) (q (w 0x204400d88648ea3 0x14001842b085a 0xca4142493781e2 0x1160f180449273) (w 0x1440880251271 0x1eea49cc08700a2 0x10ac49c47bb8872 0x30e01580c29273))))) (q (q (q (q (w 0x5ac08c811308a2 0x74c3dd814102ca 0x17a42ae857d0c32 0x36419f85410c1e) (w 0x10e4408807300ba 0x21c04a8017000a 0x24dc21589390e92 0x1b9c05c858a802f)) (q (w 0xee40f6849b093e 0x204205cc43903c2 0xc743f84113800a 0x5c046830105da) (w 0x466014805c802f 0x204200bc017102d 0x21c058801d0856 0x160a0b2c017000a))) (q (q (w 0x12640d0868d02c2 0x10e40a081ed01b2 0x924243416b8236 0x1ae402888ae863b) (w 0x59401480170006 0xbbc00f88ae88a3 0xa4228808d0602 0x5e001801702ca)) (q (w 0x15740b2c1d302d5 0x1d24039805d067e 0x10b4408873901e2 0x114604380050856) (w 0x194c2a4806d0cb9 0x1b429a458b8cc2 0x1c440e9856d0ad2 0x1d7c08948af82d6)))) (q (q (q (w 0x21c22880510856 0x19bc03685508227 0xb34167874288a3 0x3c40298864859b) (w 0x1d0e00287dc859f 0x1f763da83270d49 0x23400288111186 0x1c9e0d987269273)) (q (w 0x197e32f87550cd9 0x224433182770c39 0x1c4c43342778cbe 0x24e232fc5b30b6e) (w 0x224608989370856 0x8b4152835106f5 0x44c44880f70b4a 0x224638787ba8227))) (q (q (w 0x126434181450cbd 0x44a49bc43903de 0x7cc20c4113885a 0x127426e867d06d2) (w 0xdfc39582890932 0x4620f9c1b30872 0xa7411242898226 0x243a287e505de)) (q (w 0x205e40b86a4844b 0x24e6144811300a2 0x24ee1448113102d 0x18e431b84fd0c7d) (w 0x187427e8616927b 0x24f649e833d0c2a 0x24fe31a833d0c25 0xbcc00e83251279)))))) (q (q (q (q (w 0x205c00f82ef0d32 0x5c2888289011a 0x205e49c8113127e 0x1afe49d80050d7d) (w 0x185e31c833d0c2d 0x44c35f8429102d 0x1be231cc289011a 0x1ddc31b48178452)) (q (w 0x51420c833d06ce 0x1a0c276867d0ee6 0x10e40f78499093a 0x1cbc08783dd076e) (w 0x144410480fb10a6 0x5c40d18073127e 0xbbc17988e70dda 0x24ec00e81a1003e))) (q (q (w 0x5c0468225102e 0x13c31c82890226 0x9743f340179276 0x76001821109de) (w 0x89633f833d11b9 0x1afa1b3c72d0ec1 0x234089801d002e 0x44c35f84290512)) (q (w 0xdea00bc289011a 0x8b417d82af07e2 0x5c07b85a50eda 0x5e00281130512) (w 0x247200ec0a10fb1 0x22c08c40f780aa 0xbec35441138856 0xa2648783f70602)))) (q (q (w 0xbee0ba82a9108e 0x59633081650ad9 0x1e9c02580350d49 0x5c21484d705f6) (w 0x10ac08c81130052 0x18e6250872a8b4b 0x145233fc7830a2e 0x57c06886ed0972)) (q (w 0x1bc4065803b029e 0xfb422b819d0092 0xaa43d3842907ea 0x44c2d284ef1152) (w 0x5c21580290232 0x227 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14362787926),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,1053922586415644778),(11,12282028127),(12,8892371100401084883138),(14,120410416005259),(16,1040432681274704047),(20,14630510679),(23,30225580708309479234822183),(26,13892804747),(34,72544183171935339170578570),(44,1035947225669755014),(45,70730203804384377461686319),(46,1753174),(47,1089972277175812262),(50,133055739748507),(53,85837127803408787347546131),(54,36574175471426185154011161),(55,1089972277175771305),(57,778304),(73,136905372827849),(76,99517480657034),(84,119861264679116),(89,196819561537571),(90,2170465435547780508135207559380998),(91,247607957162471252242194317318),(92,616559426170573550890726727709),(93,873790146729820294),(94,873798944500670602),(95,873796743799586950),(96,124804368777350),(97,14905419600110310146073),(98,873791246241448070),(99,873793445264703622),(100,873797843311214726),(101,128655277023401),(107,107214464712872),(114,2170472873464402218495466168180754),(117,1040428282691272873),(119,1040455771153162409),(123,932341339932147846),(124,8523413684433464967302),(125,133604085973038),(126,1035927981128999046),(127,1035927981531652230),(132,128104850071694),(137,1094506666282901599),(138,131950053392449),(140,14631485535),(142,68725785501725),(147,95669055742090),(148,128654404575370),(149,128654538793098),(153,1878060422268297258),(155,1067481766359851174),(158,1089984367642452081),(160,4722659249833927589926),(173,16107577518),(174,1053968764360220736),(177,117661569523798),(178,614088988398180009055560933423),(181,55313890752528788901822511),(182,36272091640008663909163026),(187,100067639189650),(188,133052988022930),(192,1121523862846480534),(193,13893189827),(198,1396179110161997862),(199,3505174138220519301142),(202,1035943925054292115),(207,96725208226832058317021231),(221,16644513974),(222,576496490189807654),(224,7383693401798483610300882081964076),(228,127558851551271),(230,576512432705716250),(236,117269494126181939113377821),(238,1049465171377447046),(239,58827899002906),(241,189),(242,4746653366473757432138642799214726),(248,563001634830303274),(249,164715443024510485059145055278121846251526),(251,1089970077414260850),(256,113643491624267574021652505),(270,8412526042313250930856),(274,8929206029652008542303),(279,1035945575865450695),(280,8523413693231168536710),(281,1035941177416278150),(282,8486466158039662133442),(283,1035945575865442438),(291,918844286824349742),(295,930969599781064652067789275161),(300,1053962173398221003),(301,37783101309055213173702703),(302,1053962173263995018),(303,2066283060076317294614),(305,284382826461062936443496834307393108779646538391765021),(306,1053939081573400742),(307,36271648864090106494255138),(314,932341341542989959),(315,329432215276821132396925358513335340228646),(319,986406528176316550),(324,601707171408358357520178626707),(325,37783101309053012338475037),(331,13893132463),(332,34458075595187426402336786),(336,4722929496600915484701),(341,995415378779332754),(342,1089988771796639890),(343,1089990970819895442),(344,563008781655859226),(345,921139219441970303187357696050),(347,136351656190009),(348,98967590600768),(358,287236849568908836341021352023),(359,8634008572235994972295),(360,13825351744),(361,16643465271),(362,96217066496064),(378,981843547941068864),(380,136355684065397),(381,1094498968694874259),(382,9187505488733838868674),(390,932341891634380939),(393,517286689427102108695301729244003095109658),(396,120411020484811),(398,75264044972715906979946690),(400,14831837208),(401,1026942225236975816),(402,747680009636225049),(413,34760011924705551143452694),(420,129204361674891),(421,873797845257437327),(422,70375052943416),(423,16242229475),(424,16242262243),(427,9187564032778806100141),(428,579393721486876037111995596840),(432,1974501),(435,11843372711803125121074),(451,1035945567341568064),(452,1121530463808970936),(453,891425031574052344718489354278),(455,132506856513737),(458,1121523315976364201),(462,8855486620551492485288),(463,1117020816129196200),(464,9150666051479267508390),(469,101716571013289),(477,788225053686874250),(480,284757342233196325944452268058),(481,14430101705),(482,1085463729074946190),(485,13825441905),(486,136355549659256),(496,4612231017210325770269),(499,75264635363109006095352008),(505,1094499516303065238),(513,136905372541104),(514,136905372827817),(517,1121515068766748853),(518,134706416484532),(519,1035948325181448397),(522,8486466158039729242251),(541,28455207006),(547,175929444278328),(548,14351864145614343323654),(549,616567288431679170618536394952),(550,9150670557827942875336),(551,8412710713540291920066),(552,74957976117600677918335041),(553,14315123789751604543522),(554,15089887040847405711394),(555,8486326530506415587462),(556,118207634554944),(557,80273610948632),(558,1544765462205054998),(559,3547451),(560,995415928669397142),(561,3449113),(562,3416349),(563,3547421),(564,14499591230488700059682),(565,14794739135668052885538),(566,28992077918),(567,1824012830304206914),(568,9187573042176412975271),(569,16711983320),(570,7158165463545855164550),(572,31435871654542306642878486),(573,576517383460937775),(574,3547439),(575,1035908187906162790),(576,4722659247084544401430),(578,1364621477110136854),(579,1121521666105114818),(580,3449175),(581,3547447),(582,1026942225773822146),(583,16107814976),(584,1360145918250639407),(586,8634058081589755764803),(587,1089951383434608754),(592,3547457),(593,1080944184179867760),(594,247613398103490317664657686534),(595,80273610948636),(596,1116972981198831736),(597,118209245298823),(598,125908511481958),(599,9187559531376926834827),(600,1508763056686776390),(601,3481935),(602,3514703),(604,977399329055998120),(605,9150283194377475915866),(606,125903880405126),(607,3383639),(609,120410952851598),(611,3514711),(613,3383643),(614,3416411),(617,3514715),(619,15705358563),(620,129206509232267),(621,576519580538077231),(622,3383655),(624,1040450275608510671),(625,1914089222441615402),(630,3383659),(631,125908712800351),(633,381132868086438622484051445136945460723722),(636,175930249584696),(637,8389132349),(638,37783396483988588098945080),(639,3481969),(640,3481963),(641,13087727702),(642,108208048306936699987705926),(643,3449203),(644,69823066965553753801965702),(648,1117012568180719711),(649,15532735037343984713784),(652,8929206035155875692742),(653,1544791853705740358),(655,9187564044875917459677),(656,132505983885488),(657,579425459663930110101102878920),(659,70375052943420),(660,599229175598909293377459732619),(661,4612231017210527318076),(662,28186771550),(663,74962293200719308780036296),(664,28723642462),(665,74962293200719308780044488),(667,8043708237934213775455),(677,16107814936),(681,1414199008578387997),(685,1094492920239800467),(697,284758853980834210783664201807),(698,819735405792378934),(700,981897980679020598),(701,1950129011758170168),(703,927821796849270862),(704,12765628834750780792858),(705,1414189110893363247),(707,981864992377716826),(708,7708172398800220013494627191185437),(709,614090803668837606791305683009),(710,1089987120582672534),(711,1026919683100868776),(713,3505291237308791930909),(714,309521584070648513799190675530),(716,4722848418613416312911),(718,98967590600828),(721,73148498570860252624249006),(723,119860592492571),(724,37783396497488939069972505),(728,8855491093358418059329),(733,1040432131183337622),(740,100063209406518),(758,1121528813870317752),(759,15571148995),(761,968374534997622918),(762,1950109220213071898),(763,27506309415048039130251290),(765,8634116677871190270156),(767,14056963983500848717912),(768,2454431560583041301546289728946210),(773,1117021362126258219),(776,125908444364895),(779,1080983771161690207),(783,66526762246199),(784,62128715735100),(786,4722884448507866308634),(787,1053892345885974556),(788,8855491110951476633678),(792,65889777961274711371776040),(796,238050643288120),(815,73146432098606653779673134),(824,1094495120471548102),(825,196819561537603),(826,1445712661903589414),(827,1035945575462789254),(828,13892935819),(829,1026938926433665174),(830,3449209),(831,36574175471426185221120056),(832,118761685901447),(833,3383599),(834,16711909589),(835,27717009502),(836,4685796227187843842207020426387478),(837,4612231017210527285304),(838,3383611),(839,3481959),(840,38689869460746878073749542),(841,1876080),(842,127008023109834),(843,74962256293719262832951494),(844,119860592631832),(845,98967590600732),(846,32988503293978),(847,131948912058429),(848,1080962878159519856),(849,20267753519),(850,118209782169742),(851,9187573055923462537397),(853,101717040849042),(854,176475643133978),(855,1044962122311065775),(856,68308736531263476317208622),(857,963850593868234838),(858,657604169671082030),(859,6715272446999947296814),(860,119861130412127),(861,3449143),(862,1053941280395296874),(864,2842939),(865,3416379),(866,8322244635),(867,29059014703),(868,80273610948732),(869,80273610948672),(870,71335294362919492103053487),(871,16107814940),(872,8043708226387663626269),(873,28522143791),(874,59380809154607),(875,7896134285344537362527),(876,1062978720112394410),(877,75264561576132708304085172),(878,136904767873081),(879,3383607),(880,4464634531777360658488),(881,136905372336297),(882,1360223442612191279),(883,3416445),(884,986407080079843475),(885,80273946034240),(886,16644513965),(887,7932924192900087103622),(888,96217603424395),(889,14430003350),(890,113811198787734),(891,576496490458243110),(892,74962293200719308108980422),(893,8892393559566422908984),(894,34760011924706101771681818),(895,16644055165),(896,1121524408642306150),(897,127008023109774),(898,810743601982406702),(899,1544791853705510950),(900,132506721837225),(901,1040432130981970062),(902,132506856521932),(903,532541),(904,126450682830909),(905,95661874192430),(906,73148498417721920294625454),(907,132506722082989),(908,972895731307430035),(909,1035923583082487942),(910,16711983288),(911,117661570195551),(912,118207567044679),(913,15503843463),(914,37783101309053560886108186),(915,4464539943539594018841),(916,3800457156886654279727),(917,175928236318776),(919,101716705263788),(920,1695939),(921,175929981149239),(922,4612208486566060326968),(923,4722911475605470642232),(924,1053959974374162527),(925,38689574254288856049901597),(926,113809588076679),(927,131956832059494),(928,176475643199514),(929,1089971726882881671),(930,1026940026482163906),(931,3800277004654618165270),(932,963883581632667694),(933,2028404384168011861222355525255174),(934,3416435),(935,4908912642396202648349303235002568),(936,2332724718724998253253191903821830),(937,576496490458243114),(938,563008783669272623),(939,120410415939723),(940,1080981572138434655),(941,614091408131252016494997332015),(942,8744783633163631526082),(943,113810661818503),(945,9187573055923462799573),(946,128654740119690),(947,75264524642109965081100456),(948,481918148833304614),(949,21475860545),(951,11585672299654677463087),(952,4612113896129874444314),(954,101167351947411),(955,1630362445917470767),(956,13893189807),(957,3121467),(958,1414193508939915290),(959,4464621029226359300121),(960,1441222257623441463),(961,113643491664804369251631160),(962,34760122488059359383494682),(963,1080992560945946667),(964,96218677321870),(965,118761685573767),(966,3416427),(967,2974007),(968,108863933505671),(969,1121529363693338840),(970,576512433376804890),(971,579425458335593382413841268903),(972,986394982230483078),(973,8389378113),(974,940872212958198064136441004061),(975,1103483076057931942),(976,14020088508102268911676),(977,15771320384),(978,118211393167510),(979,6752183951195412414550),(980,119861331779735),(981,11677712430),(982,16106774592),(983,120410684440718),(984,3449191),(985,977398780709625990),(986,118211594215559),(987,1040449725315760270),(988,8412710711340798935190),(989,427877702755041306),(990,129207314800838),(991,136905573990569),(992,101167352160403),(993,103367400792108542938767439),(994,136903627784342),(995,1441220604597829661),(996,1040432681274695830),(997,136905372786864),(998,14832845001),(999,1085496168627863773),(1000,1040449725517127830),(1001,1085494518957400233),(1002,1035925232752582790),(1003,27918336094),(1005,109416715953224379624063023),(1006,8080642278821190549639),(1007,75264561522081818073440455),(1008,873796744135131270),(1009,4722789852024635015190),(1010,118761685926023),(1011,13893189767),(1012,8596759265627314069560),(1013,1022435325195247754),(1014,69521204589670402503540930),(1015,70428415467721786926940354),(1016,16711909591),(1017,500935525694121074817004306917409889853543),(1018,15906570445),(1019,824256049930616982),(1020,116010826260627),(1021,70126220951343373106135234),(1022,1121530463808970968),(1023,1035926881885814886),(1024,1058472370632253645),(1025,581901340111435754874072531138),(1026,96768768655499),(1027,9187568539678377894089),(1028,891425031574052344718624047174),(1029,75264118741673954950840514),(1030,136905372827879),(1031,128651182333995),(1032,1089971726278901906),(1033,133056410607751),(1034,127558852591655),(1036,109412398879118454434881583),(1037,9187568547375831818456),(1038,75264561580636860640370904),(1039,1121529364297220297),(1040,75264524660127665212825794),(1041,1121529912375042229),(1042,1121523865061089449),(1043,97318457401512),(1044,117109666349102),(1045,136903627743435),(1046,7969961822627082592394),(1047,12322906978081263181894),(1048,129206509478086),(1049,127008962789574),(1050,1044962122311327951),(1051,1035947225669820618),(1052,9187564044322335940742),(1053,8929206035155875651785),(1054,1040450275608486038),(1055,4722830405312002252842),(1056,127006881923177),(1057,14020088512500852285469),(1058,129206508961931),(1059,1094493471136735379),(1060,132506856521931),(1061,9187564043225576104141),(1062,75264524655621865488351426),(1063,1094493471136465043),(1064,133606837706953),(1066,544759813907237043329574289551),(1067,66499000698578623949652118),(1068,1630361895557480459),(1069,13892640843),(1070,1089990971155439762),(1071,1040450275608486035),(1072,74962256293719262833090758),(1073,12618090910408166268950),(1074,1053938531213361290),(1075,37783396492985339442855992),(1076,968387731553378443),(1077,121510733406406),(1078,599229478014840648822615654546),(1079,1040453024655990985),(1080,12765570287955625000989),(1081,136905372786797),(1082,1121528813870399686),(1083,134706416525492),(1084,1026919682631073959),(1085,972895730904776839),(1086,113261912399926),(1087,41210936217133817416515543696430268472),(1088,8597218683924583137414),(1089,14020102025498287898653),(1090,1085496166949920910),(1091,68723839156250),(1092,981904030141407378),(1093,8486322025257252274310),(1094,72846414748459278966317232),(1095,1044962122311000233),(1096,52231164805146),(1097,4612231017210124443673),(1098,13893157039),(1099,128106460790951),(1100,74962293182703810289180872),(1101,119310837670039),(1102,4746653365566915461932287771361414),(1103,8117553796213210955915),(1104,3800457156886587105305),(1105,9150620988537844391975),(1106,70730646769481062965952646),(1107,13892763787),(1108,8486470663288824971398),(1109,69521315270132641979064454),(1110,7158124910807975280774),(1111,41210936217145000422947221452974727215),(1112,981902926401323098),(1113,58827899027503),(1114,1360215745762869295),(1115,1040455773166624934),(1116,73148498413213370851410054),(1117,172634801668146),(1118,940906973449409311594649436220),(1119,128107534688406),(1120,127008023109771),(1121,73148498413213370851410063),(1122,127008760782983),(1123,7637825843259553996934),(1124,21475885121),(1125,27649900609),(1126,1441283826516459576),(1127,96768768688283),(1128,129207314800782),(1129,873799495061913738),(1130,166041960284207),(1131,1121528813870399654),(1132,1035941172315086919),(1133,1053963823470960778),(1135,1360215744956809263),(1136,34760122488058807882817558),(1137,599232500292500697545736077446),(1138,1085496164869333158),(1139,101167351849095),(1140,15385147569556775731260),(1141,8965941874773059559488),(1142,136353267253361),(1143,8412544060559849750675),(1144,1117019159747502185),(1145,7158165463547801387146),(1146,7158160955548516860042),(1147,1085468127255666827),(1148,9150675058121249792105),(1149,4624869764775942602002249773301894),(1150,1116991675178483832),(1151,37783101309053563839045661),(1152,1089988765688963158),(1153,8929278100996183482543),(1154,129207314800775),(1155,1058442681200779430),(1156,14698610891),(1157,124806650757288),(1158,74962256293718160435437736),(1160,68915929865476964466614406),(1161,134706416476340),(1162,1090003059340124272),(1163,9150675031733708955702),(1164,5050926655077383331691285249196232),(1165,896317493198766215),(1167,968375087236792467),(1168,1040449723772100783),(1169,136355549028417),(1170,968374536943911051),(1171,7158165463547868733606),(1172,932345739924947091),(1173,599233709660650295198338252838),(1174,129207314800815),(1175,166041959653400),(1176,873798944769106058),(1177,73148498539319109830754438),(1178,1035945575864393792),(1179,599215571751817245605461688358),(1183,1035947774887903327)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400370,get4 s2400370 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400370 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20da28ac2ff1075 0x169617985950482 0x1aa60fe81f905d1 0x150235fc31b0fdd) (w 0xcfc2a0472d80da 0x1db619f861a8ec3 0x5423f85a5092d 0x169636484a30952)) (q (w 0x32406281bf08e9 0x16962d2834288eb 0x16d42db85950b65 0xd0c45782f30b5a) (w 0xcac2d882410b16 0x24a40ca807300ba 0x44c2168081013e 0x16b602587568b2b))) (q (q (w 0x10b400b85950b4a 0xb342ff45958226 0xee4218837f068e 0x5423f849707f6) (w 0x1b2425186b30952 0x1c3c26d42cd8872 0x10e417b81b30cbe 0xc842c588af0b6a)) (q (w 0xb34040807300ba 0xc7c140804b00aa 0x5c2168595065a 0xd0442a42cd8226) (w 0x1e9c0ca86e90863 0x9fc00e86f50162 0x5c16682cb0116 0x184c396861a859b)))) (q (q (q (w 0x1d640398163067e 0x249445c4163859a 0x140c45482a708ea 0x58c165808b04fe) (w 0x58e0898017059a 0x121c34d80b900e5 0x1cc406380c9018a 0x542078017097a)) (q (w 0x10b400b86c90946 0x206205cc5ad02c6 0x1ffc38286bd09da 0x11424c859d03ee) (w 0x68c0db840f03de 0x5bc03986db0b62 0x24a422b812b02b6 0x2e40058081013e))) (q (q (w 0x10b408980170872 0x1ba43d3404582c6 0xb2c0458301003a 0x760b18017008a) (w 0xf4408b838104c5 0x13b437384ff0752 0x1dac24c849b093e 0x18742ae83470c52)) (q (w 0x17a42be86130c32 0x17439c833f0c1e 0x1d640398439085a 0x8ca022c01d0226) (w 0x11cc177829b0fbe 0x11404583011152 0x44c00b8163003a 0x16d2022c119003b))))) (q (q (q (q (w 0xf842a640b982ca 0x3162a885350a8a 0x274448412b8efe 0x219a0adc63d0ada) (w 0x58e32d86570e22 0x4ac24e89150a25 0x3140d9816303de 0x58417682f302b6)) (q (w 0x10e44948457032a 0x1cc00e8113002e 0x4a2062c0450116 0x57c0a782810766) (w 0x68402a80e90dda 0x314031877508ae 0x11404580170dde 0xf9c15f844a818b))) (q (q (w 0x314180847305da 0x11400e85150116 0x1de445c40c58226 0x2c02586a5007a) (w 0x5c022808b018a 0x1c843c1403d8226 0x126426e837f06da 0x112a022c49d0cfa)) (q (w 0x3161808793117e 0x31428880450e55 0x6840d180d900e6 0x238c14f80670ff2) (w 0x24fc30b808b1152 0x7401e84ef0d72 0x212200ec0170226 0x14ca01ec52f06be)))) (q (q (q (w 0x9b4022c70d06be 0x31637c821f089a 0x94c01e823d1091 0xd0c2438113906e) (w 0x77413e81fb063e 0x103c216870d06be 0x4ae08c801d002e 0x1bd4499843105d9)) (q (w 0x5c13f842b0d4a 0x10ba0adc12b0116 0x115c02580bf05f6 0x9ac26b87790502) (w 0xc043a2844d078e 0x1e941b0815b002e 0x4ac16585030116 0x654463415b803a))) (q (q (w 0xc8c3bc828108ae 0xd840ad834305da 0xb2c04585030f4a 0x4ae00e80170256) (w 0x16a20adc1e10dc1 0x186c2a0855d07f6 0x17419f86190c3a 0x7de179816580e6)) (q (w 0x1f0447781550e29 0xe6420f86d707b2 0x5c424825104d6 0x10ac21681f70c22) (w 0x94e00e812b0d72 0x163420f814b07b5 0x2c419580570ff2 0x5c36b8081013e)))))) (q (q (q (q (q (w 0xcfc2f5821504a6 0xc1c308830500ba 0x4ac35c842b03ee 0x284294414b803a) (w 0x17ac10a814b0016 0xc1c308805d067e 0x1ae421581f7060a 0x1db20a5c3410256)) (q (w 0x5960b2805d05ee 0x1b5a0fbc397047d 0x59211fc00f0026 0xc8410a81f70856) (w 0x52c1a18337066a 0x184411b86b9003a 0x52e00b812b047e 0x59602e81650ec1))) (q (q (w 0x1f3a0fbc0851155 0x8de216831b0fde 0x1a943d380491185 0xb2c13f81f7054a) (w 0x52c00b808b1152 0xcf430e423f8256 0xcbc44142538c7e 0x221a131c60d0aba)) (q (w 0xcf431b8631022e 0x10641c183ff04c6 0x1274373867d082e 0x340bd81ef0936) (w 0x115c37888f7012a 0x10bc15483f50a6e 0x5c04588a90872 0x6cc13082f3127e)))) (q (q (q (w 0xedc03985110d32 0x1d1422683c9078e 0x140c3f884ef04a6 0x741a182ff0596) (w 0xa6e095823f0296 0xa7e30685930ab9 0xa9617787cd0465 0xc0417f88990e89)) (q (w 0x8fc277829b054a 0x7400b808b0a06 0x760a582cb0256 0x227a095c2bb0611) (w 0x27c42b414b84aa 0x4ac0a584750102 0x218211fc1f90442 0xa6e11f82559066))) (q (q (w 0x99a15fc1fb0639 0x10cc1e883fd0206 0x15c42db87130772 0x13fc0a285af0b66) (w 0x127c09686830dce 0x7bc00884990936 0x16340d181b501b2 0x16c419582ad0ff2)) (q (w 0x1de414080af015a 0x1cc1b28439057e 0xa6c1ca83050822 0x10ac1a880170686) (w 0x16aa081c01d085a 0xddc0cb870f02d6 0xd7c38e86450d5e 0xd44039829b0206))))) (q (q (q (q (w 0x5c215842d0686 0x1c3c3b44103803a 0x19843938548832f 0x11d40348161032e) (w 0x52c19480af01b2 0xdec10382c51052 0xc24095827d0506 0xd0c00b8439047e)) (q (w 0xe3c21583511206 0x40c039801d085a 0xf6c09d81588257 0x1f4c095880d071a) (w 0x10ac216890306a2 0x96a081c01d0206 0x1944322856303b6 0x88410a82470c8e))) (q (q (w 0xc7c3bc827d03f2 0xcb400e8439085a 0x62095c335066e 0x4ac1b0831f0306) (w 0x2112081c01d0206 0x40c08c412b8096 0x46c0e981408207 0x364079855d0e92)) (q (w 0x17439c8231067e 0x1cc215842d06a2 0x5c35c801d0872 0x10ac0b241038206) (w 0x30445b41418d72 0x52e113885f105a 0xd4406087eb0ab5 0x56437687f88183)))) (q (q (q (w 0x223405d808105e2 0x1a5c45b87d301e6 0x1d1412488310182 0xe40a5830105fe) (w 0x1a54113828303f6 0x741b28017095a 0xc6c17440c18206 0x32c48641838446)) (q (w 0xcac01c80571242 0x10b41a8825505c2 0x9fc35283430856 0x5c00e80c10206) (w 0xe41a084608073 0x206a01cc1030116 0x85411183930ce2 0x1fc43548337066a))) (q (q (w 0x7401c830108e6 0x89420b40398206 0x32e21c849d0cfa 0x65e143862904c5) (w 0x1b9c065842904a6 0x1cc0d9872b0936 0x10e41a182f30d32 0x40c3f885110c2e)) (q (w 0x682065c0c10072 0x10e40cb42218a12 0x19c11041978c2e 0xaf415786a50016) (w 0x5c1a082ed00ca 0x30401c808b003a 0x1492032c0cb0206 0x6740cb81a30c72))))))) (q (q (q (q (q (q (w 0x1cc176825307ea 0x32c081808b0682 0x30401c80650852 0x157419e85608073) (w 0x3cc1f986ae80cb 0xdf431b816b01f6 0x19f41318419067a 0x126c24e82250dce)) (q (w 0x1940f087c70dc2 0x1bec1db83c704a6 0x10e428886990366 0xbcc3f8808b0182) (w 0x1cc1a1874505fe 0xd8408182cb0a06 0x1bda033c039003a 0x32e21c85b70e1e))) (q (q (w 0x14e40b081e10ed1 0x6cc0ce85350a92 0x32c04589370346 0x12440880d90172) (w 0xbcc3f8808b0016 0x10b421580730686 0x5c033827f0d4a 0x5fc25c40b98206)) (q (w 0x15c07989210342 0xd4435287d30172 0x19c215827f085a 0x22c06080170686) (w 0x5e01c801d0206 0x144411281b30e69 0xc84039881d03c2 0x94c196834100ca)))) (q (q (q (w 0xd8400b80190182 0x40c16585030072 0xdcc0d04019803a 0x19e17682ef07ea) (w 0x6421487cf0682 0xd84081808b002e 0x13e200bc039003a 0x660d5816906ce)) (q (w 0x760fd82490e89 0xe60fd824b0e89 0xe9a05cc3c70e89 0x3641a281910f1e) (w 0x17ec126814a8183 0x95c0a540cb8d2a 0x1afa081c6810d2a 0x181410a414b8726))) (q (q (w 0x5ae18082ff0c9a 0x16d40f088a30ded 0x5c21c866f0ada 0xe6c18f839c832f) (w 0x1a5413485fa8443 0x24641f340c5818a 0xed433c81268447 0x854068826904da)) (q (w 0x116a093c2c7081a 0x125c364823f9126 0xcac04f80a10976 0x31a123c30b00e6) (w 0x15c1c881590986 0x9ac128884907b2 0x5c07c82e1048e 0x3e63a2835105e6))))) (q (q (q (q (w 0x172c29d81b30df5 0x1ebc1784251802e 0x3e411688c50112 0x1d542e240f986a2) (w 0x1cc00b85cd0d6e 0x96e0b1865884af 0x1cc3ad80e304ed 0x99e32f85b484c7)) (q (w 0x96e169825b04c6 0x17342e287550b3d 0x96c131c073002e 0x3e603982f301f2) (w 0xc9c45687b510c9 0x96e05884c30142 0xbcc04482e3048d 0x12a411f849684ef))) (q (q (w 0x12412382a70d6a 0xbcc13b825b009e 0x114a027c13f00e6 0x71c22481170056) (w 0x5a403d80770136 0x76c470878502f6 0x23f42a786610d1a 0x180c325866f0ada)) (q (w 0x1bec24c866b0b2e 0xe440aa82d303de 0x9ac42483d904a2 0x10e407c804f007a) (w 0x13e3a2807305e6 0x245c0f083250dc1 0x17342e585570a76 0x58a03bc073002e)))) (q (q (q (w 0x196207cc0730e52 0x99c03980f90e52 0x1bcc055832a81f3 0x13a0fec1fd03f6) (w 0x171a027c1fd06c2 0x1a7c37041fd90fa 0x105a11fc073122a 0x1cac24e867d027a)) (q (w 0xf340398439047e 0xbcc00b81fd05a6 0x1cc33f823e827b 0x167c0e981de847f) (w 0x4f2128c5570b8a 0x56a027c42b009e 0x14da09ec253044a 0x96e004800f0026))) (q (q (w 0x2da018c0310085 0x45c279807b0056 0xae3dd81cb023e 0x26c279807b0949) (w 0x161431b802b012e 0xedc21b832f0be2 0x98400b85790df6 0x78437083ff06b6)) (q (w 0x126c37384990d1a 0x94c3e3849d08c6 0xae21c806500e6 0x2de21c86d1086d) (w 0x100405b83b906b1 0xe1412981e107fe 0x1b9c33e8419082e 0x185c395849b093a)))))) (q (q (q (q (q (w 0xb4c12d87450056 0x13bc28880650d32 0x10e4039804f0af2 0x1bea015c2f3002e) (w 0x13e17983610172 0xaa05bc23f02c5 0x10a409e40b9885a 0x15e434c81ad05e6)) (q (w 0x1940398511002e 0x2da015c0b90056 0x13e03982f3009e 0x194417c815b0ac5) (w 0x47e19e86368173 0x4f630b86290772 0x56e21c84950bd1 0x1852015c3410055))) (q (q (w 0x5c15b411f823e 0xac1a1416380e6 0x78417c8734847f 0x19442b1842b04cf) (w 0xcb419b8335042a 0x1aa40b18073047e 0xe9418a402b8056 0x1ac2d387710532)) (q (w 0x1cd41ad860d0c2a 0x10dc23284990996 0x10e43e3849b0dce 0x30a035c06503c2) (w 0xcf42c28637077e 0xd6c0ad846f00d6 0x126c37384370e6a 0x1940f084390f8e)))) (q (q (q (w 0xffc1fd83210596 0x47c1de87350802 0x1f1c24d86e7086e 0x144400b85790356) (w 0x78411f832d0872 0xac129807300ca 0x30e112873480d7 0x784061842900d5)) (q (w 0x94c11f832d00ca 0xac2bc85110356 0x1ae2015c01700e6 0x1872035c02b0856) (w 0xac0b240c3867e 0x5c45a402b80d6 0x155c14585c680d7 0x1264341806a82b7))) (q (q (w 0x1de407d81ef00d7 0xac21c82690d2a 0x17220b1c017056e 0x5840c785c102b6) (w 0x31417683f700ea 0x135c10982bd058e 0xadc0b185fb0672 0xac00b83410642)) (q (w 0x154445415b87be 0x72c088880f0b6e 0x1a04065870f013a 0x15bc31f8609002e) (w 0xd0439584990d1a 0x56c00b85cd0356 0x1f1a0adc0730056 0x12840b1c017056e))))) (q (q (q (q (w 0x5960f087a10a4a 0x314333856d00e6 0x56c326866f0cc2 0x1cca062c32d0056) (w 0x1de407d826300d6 0xbcc37d826b0d2a 0x1d1400b8073056e 0xac39880c50686)) (q (w 0x2bc1f887d080d7 0x56e113870304aa 0x18041df81170265 0x16442fe865d0caa) (w 0x1e74329413383c2 0x106409987830c6a 0xffc20086e70cfa 0x58c370849b093a))) (q (q (w 0x4ce039843903c2 0x15a42b384fd0ac9 0xadc179815b0266 0x1d14130801700e6) (w 0xd0c015806b0e62 0x22842db406b818a 0x9ac34a87790cb6 0x1d1403982f30df6)) (q (w 0x154400b85cd0e62 0x56c47841338686 0x1cac24e867d0832 0x10e403581330cd2) (w 0x1cc15b82f30056 0x1ae00b80c50686 0x19442b1828b0d25 0x16d2062c6330c8a)))) (q (q (q (w 0x113411388950ede 0x1a343738437076e 0xa2c24c849b0cce 0x15b419781e102c6) (w 0x1ac31e866f0cc2 0xadc0158439018a 0x1ae217801700e6 0x8a417288a50de9)) (q (w 0x31600b8055112a 0x7cc073807b0901 0xd4c21c854700e6 0x213a03dc0170b86) (w 0x1ca42da41338106 0x2384253415b8cb2 0x1d404184970aea 0x4ac00b868105da))) (q (q (w 0x58e1a1832100e6 0x1543bc83b31115 0x642db41f3802e 0xbb40a1828d0b66) (w 0xa041da80af0222 0x1cc1a182690fea 0x40c34081f3069e 0x210c2ab40198e62)) (q (w 0x642e685c10b92 0x1b9c0b182bd0672 0x7bc24c849b0d06 0xd0c1d180170872) (w 0x5c03982b700e6 0x66015806b0852 0x40c34081f3032d 0x64039802b0e62)))))))) (q (q (q (q (q (q (q (w 0x10a4027401980d6 0xac01c86950e62 0x172a027c017056e 0x5c15b804f02b6) (w 0xac01c87790d2a 0x1cac039403980e6 0x19043c185170942 0x151c3508835035a)) (q (w 0xd7c32685c306c2 0x3541ae80cf01a6 0x5c00c82f30072 0x99a00cc02b00d6) (w 0x158c2e1865105a6 0x1cc196848d0856 0xac39880170686 0xb8412340398032))) (q (q (w 0x10ac179827d0fce 0xac398801d089e 0x191a00ec0390032 0xd1c03d815907b6) (w 0xb2c1398645018a 0x20d432080d3019e 0x1924216835d06be 0xe400e864d0856)) (q (w 0x46400cc0190056 0xe6398802a803b 0x193417b842b0171 0x7401c848d0c46) (w 0xd0c03982b70642 0x7201cc019002e 0x1fa4424404f8856 0x7421682f30872)))) (q (q (q (w 0x5c03982b70072 0x64448b85cc80d7 0x10641be837701b2 0x1d436f867d082e) (w 0x1cac0588499093a 0xca4035869704f6 0x5c03982b70872 0x1c8c123842d06a2)) (q (w 0x13c00c83090576 0x740158731091a 0x2da035c03905e6 0x64179806b0226) (w 0x5c03982b70072 0x7600e802b009e 0x15b4015c07f11c1 0x18b42e5866b0a9e))) (q (q (w 0x5c039804f003a 0x84c184401d8032 0x6600e80390032 0x7630c833d0c75) (w 0x1ae417f87cd0685 0x400c83c30032 0x60a01cc029002e 0x245421a404f85fe)) (q (w 0xf2a035c6690d3e 0x1b9c27f806b0fe6 0x10e40f7849b093e 0x1ee470866480d7) (w 0x5c15b806b11d9 0x20c057873f00f6 0x1ee43f286cf00ea 0x10ac18d823703fa))))) (q (q (q (q (w 0x1cc10682090406 0x13c190832d002e 0x6401c82ff0686 0x18ba027c039085a) (w 0x13c0a0406b8186 0x157c19f855c809f 0x1d64474849a80f7 0x2e62158038816f)) (q (w 0x30e315833f0c31 0xa0c057831905d5 0x87c17f803904fa 0x1592062c019009e) (w 0x78434f855f00da 0x1144334406d80e6 0x62089c62f0cb6 0x50601c804f10de))) (q (q (w 0x8343e7823b10d5 0x56e01c804f0032 0x245433e88f90401 0x1cd424e83fb1202) (w 0xadc21c806d03d6 0x1cc089801700e6 0x19840b2866680db 0x56c036866f0ada)) (q (w 0xcb41908141085a 0x2e403980c50072 0x316497853880db 0x8e41a8823d06e9) (w 0x3fc07c80768227 0xa0c02880af0226 0xbcc11c87bd112a 0x6405c806d0686)))) (q (q (q (w 0x1cc15b804f0072 0x10a409e4019802e 0xe635c83010ffa 0x59c06f80e70e95) (w 0x1d4016818f0902 0x5ec1ad82a5115a 0x126426e86730166 0xd2c49f842106fa)) (q (w 0x13bc1f383d90e5e 0x1b9c21b83b70f9a 0x34421c81eb0936 0x10943df81b904b6) (w 0x1fc4196873507f2 0x7842bc86990352 0xc04129807300ca 0xb600b80190d72))) (q (q (w 0xb4001878b10c9 0x10a41a5811f077e 0x4cc12d83d90e5e 0x1efc0dc80d1076e) (w 0x13bc18083e7084a 0x1b9c21b80390f9a 0xfe421c81eb0936 0x1a640d4832d0e6a)) (q (w 0x1940f080170af2 0x94c35c87f100e6 0xcfc2de402d8032 0x150a01cc0170b7e) (w 0xb2027c541067e 0x1aac1fb402d8856 0x1b6203829d084a 0x12c12b88a108fd)))))) (q (q (q (q (q (w 0x20ac3bc828101f6 0x1cc00b806d0672 0x135c09983210f9a 0xb434087310196) (w 0x421483410032 0x2016c029002e 0x5c014802d0fe2 0x6e438e402d8032)) (q (w 0xb2025c0d5019e 0x85c28c402d8856 0x202c1a38369057a 0x47c09e881d127e) (w 0xdf4129801d04b6 0x1de27786b91036 0x185c191881d0db1 0x1d4088828705da))) (q (q (w 0x5a447081c7053e 0x1a3427786b9003a 0x1b9c21b8077076e 0xcb40f084390936) (w 0x94c3e3849909ba 0x5c2bc81a900ca 0x1cc19083410f9a 0x1aa40a5848c803b)) (q (w 0xd0400e804b1036 0x2dc0f54065802e 0x12340f081a9103e 0x1ec03580390e72) (w 0x1cc21c80650e3e 0x741908341065a 0x7421680170096 0x1fea00ec02d0032)))) (q (q (q (w 0xac0004065871a 0x13c0618039002e 0x6400e87f100f6 0x97200ec02d00e6) (w 0x5c3bc88691056 0x1cbc1ec402b8032 0x10dc0dc83b701a2 0x126c1fc86e7084a)) (q (w 0x10e40f087c70e6a 0xcb40398019002e 0x19d40f740398682 0x1554027c34701c6) (w 0x10e42b3856b0aca 0x196c02785b680d7 0x1ac01c866d0cc6 0x20741be80730872))) (q (q (w 0x5c025881b0732 0x13e1a0802d0032 0x13c2e680390aad 0x5c025881b0732) (w 0xe61a0802d0032 0x17342ab83f90541 0xe40d181a9084a 0xcb403984390056)) (q (w 0x5c00c801d0642 0x2641da402b8682 0xce421287f50372 0x7cc19182bd024e) (w 0xd3c015812b02c6 0x206c340881d0732 0x12c00e8731100e 0xd040168019002e))))) (q (q (q (q (w 0x88c08180ca8057 0x1cc434088070056 0x12c1a0801d005a 0xa400080170032) (w 0x1cc44264029802e 0x12341c982208057 0xd04016881b0e62 0x5c025842d0056)) (q (w 0x740148337066a 0x1fc408c40298032 0x1b8a015c0190052 0x1d9c1c68377020a) (w 0xb6c03f80c4805b 0xa344658683097e 0x85c05682630656 0x1de413e82810002))) (q (q (w 0x5c21c804b057e 0xbcc3f8801d00e6 0xac00c80290686 0x5c2168118802f) (w 0x5e00c80290fe2 0xc043b1829d1015 0xaf416383f68033 0x19bc3058886803b)) (q (w 0x1f3c44b81530c3e 0xd32014c0170312 0xb4c014802b9246 0x54c1284029802e) (w 0x10a43e78067112e 0x3640de403985de 0x6740d087ab0346 0xe449181fd0e16)))) (q (q (q (w 0xfd417784290052 0xbb415e83390422 0x10f42cc4029802e 0x177c2e985e70bca) (w 0x10a419680290bae 0x237a014c2ed051a 0x126434184cb0622 0x1a7c0f34039802e)) (q (w 0x178201cc039088e 0x15642ef85e70e4a 0x225c25787ab0072 0x109421081a300ce) (w 0xec11980290ffa 0xaa41f680a30006 0x1f3417682ef051a 0x10a419680ad0156))) (q (q (w 0x79a014c017012a 0x187c2e2404b8e1e 0x1ae0ef8660809f 0x6442fc8643005d) (w 0x1e5402d86bb0236 0x1712017c0170a5a 0x77c331405b83be 0x1ac02d802f087a)) (q (w 0x16e16985b8805f 0x1ae221843d0cd1 0x198c30e85810c7d 0x27415887aa80e7) (w 0x22b436580150d92 0x20c04488b1094e 0x166203bc017015e 0x1b2c00a86c90882))))))) (q (q (q (q (q (q (w 0xaa400f857f0b0e 0xbb417780b1051a 0xa4196842900ee 0x12c08886ac802b) (w 0x1c3c13782690082 0x5843a0804a80ef 0xaf41748371003a 0x4241cf80770672)) (q (w 0x10a41b087cf0f9a 0xbc3d5401d8e1e 0x5c214870f003a 0xbe362863e803b) (w 0x61c02081611175 0x1c4137826900ef 0x1da038c00b0672 0x83c1648259008e))) (q (q (w 0x4240aa800d00e2 0x1c61348258808f 0x56409c81350081 0xedc1ec810d008e) (w 0x126c34686e7086e 0x1cd40f583f90932 0xcb4387802f0dfe 0x741b087cf00e2)) (q (w 0x6ec0f18429056e 0x179c21e873a803b 0x175c2ac85df0ba6 0xaa023c0170bca) (w 0x11c15b801d002e 0xcb403a808b015e 0x13c3b7401d8852 0x1264341868d0d46)))) (q (q (q (w 0xadc00b870f03ce 0x21c42ac402b808e 0x133424c81ef0bae 0x51403584770d06) (w 0x1f3c0d180d9079a 0xac033819d0342 0x8cc07d83390422 0x1bc414682bd07ea)) (q (w 0xcb400e82ed05de 0x5c3e680030852 0x72c3cd802e803b 0x1c3c0f384990d1a) (w 0x1040d18111002e 0xce41f6826f084a 0x1c428f80190fda 0x7423987cd0852))) (q (q (w 0x57a00cc029002a 0x1040a787890272 0x1cc22081ea8057 0x124c34684d30932) (w 0x22f431b40418396 0xc3c04e8626808f 0x126c26586e7008e 0x110414681eb0932)) (q (w 0xdcc2d3802f05d2 0x3f420484210082 0x48423881070372 0xc257802b0222) (w 0x159a015c0170e1e 0x1c3c020811b014e 0x159c3d085688083 0x1040178047013a))))) (q (q (q (q (w 0x233424d84650dce 0xae387802b01f6 0x7f401581a90a95 0x10a4038832d0032) (w 0xa400a801d0f9a 0x16042fa84d48033 0x174c2f3809d03b6 0x642eb85590bbe)) (q (w 0x1e1a00cc429065a 0xbc2208753050e 0xae01c870f0b4e 0x177c2f388ff0bc1) (w 0x68c01585d70ab2 0xfb411984250ffa 0xbb417780fb051a 0xcb400c80af0092))) (q (q (w 0x743e680030852 0x108200cc029002a 0xbbc1f6823300ce 0x7400c808b05da) (w 0x1f3400a80030052 0x6600b8530802b 0x5200ec0170f35 0x6b434440158682)) (q (w 0xa4022887e8053 0x14fc0458575035a 0xbcc03a8301087a 0x182435486f302d6) (w 0x81c0078013040a 0x7fc004820303f2 0x5600b8429002a 0x2092014c017107d)))) (q (q (q (w 0x11042f0402b8732 0x1f8c2dc4039887e 0x149a020c01700b6 0x11142f34045802e) (w 0x177a023c6ff0cde 0x13e00b85d3105e 0x19e31f84410bad 0x179a035c22d004d)) (q (w 0x187a01cc039022a 0xb043f64071802e 0x1ea40ce4077857a 0x1fb403b874e80f7) (w 0x1dec2a94077802a 0x5c16b40899086 0x28e00b83108133 0xb72053c017061d))) (q (q (w 0x5c16f40b3802e 0x2e600b82d8816f 0x9e2061c017062d 0x5c08e40c5802e) (w 0x37e00b868a8197 0x11b207cc0170d0d 0x5c29640fd802e 0x40e00b87d681ff)) (q (w 0x732083c0170875 0x5c2c44109802e 0x45600b87aa8227 0x21c208cc01703e1) (w 0x5c348411d802e 0x49e00b852a823f 0x11ea09ac0170625 0x5c310413d802e)))))) (q (q (q (q (q (w 0x52e00b86248283 0xd320adc0170e6d 0x5c4954163802e 0x8d41358522802f) (w 0x11042f1416587b2 0x123403b41678cda 0x5140d780e480ef 0x128423e81e70286)) (q (w 0x17dc0628293096e 0x2ca072c2190486 0x1fc2728143898e 0x14f42dc85dd06d2) (w 0x11042ea4145926a 0x146c04c416b8c5e 0xafa0c1c8d90cb6 0x61e180883706c2))) (q (q (w 0xf6413881390061 0x173422085b88063 0x65e22e80b8831f 0x67629e84410aa1) (w 0x5ac0c7819700fe 0x196c22085dc832f 0x6ee3838098835f 0x19203dc07b07ed)) (q (w 0x176a0dec87503f2 0x17420e6c6510882 0x138a0f0c6090882 0x17dc0cb84c5038a) (w 0x6d41fb828d0132 0x42c1db82b902fe 0x107c1ed83d50276 0xc040b582f30346)))) (q (q (q (w 0x71625980c4832f 0x78e03f80b3098a 0x3ec02786c7096d 0x5c42c7835702aa) (w 0xe640f185b900f6 0x24d412181970846 0x5ac18382f30ba6 0x7340f080670602)) (q (w 0x135c22085df0a7a 0xa0c012891a809f 0x1ec0ba80bf11ce 0x3ec23e8490817f) (w 0x9405982750992 0x5620cbc2170cee 0x14029817701a2 0x3ec08d874680a7))) (q (q (w 0x1b2c0b9801102aa 0x14e2dc816100a6 0x22d40b9c0550229 0xa3405c84c908fa) (w 0x65c141805307ee 0x107c05f85b900fe 0x105442487650732 0x6bc027883702ca)) (q (w 0x5ac18382f309ae 0x14f40e681e10602 0x562027c4410bbe 0x72405940538ef2) (w 0x13c424584890322 0x90c1a283a709ea 0x1fc02985d3037a 0xf2415c81b50b72))))) (q (q (q (q (w 0x21240d1810b076e 0xe341c4880d07b6 0x110429e85df009e 0xc040b5842905e6) (w 0x784243842b00ce 0x3041bc404f839a 0xbc2fb40b9837a 0x135c46c83f7051a)) (q (w 0x6d40c7807f0172 0xedc1e4859d02fe 0x68c20f810b07aa 0x1874121816b05e6) (w 0x10ac03384290cc6 0x30612181e28173 0x3ec387802f01c9 0x1ec0b8859d02aa))) (q (q (w 0x135c46c80c10b9a 0x108c1c483990e02 0xc1c17983cf0172 0x10ac033830102d6) (w 0x181c0e681e1090e 0x154421486630c9e 0x1ea05cc61d0bce 0x1e5c47240c182e2)) (q (w 0x1fc0d48479022a 0x135c46c80c1031e 0xe3420f87010b3a 0xf6c371835706fa) (w 0x3062f381e1079e 0x203443283c90e5d 0x7c01280030712 0x30405c87b3045e)))) (q (q (q (w 0x121c215830102d6 0x78402785510852 0x14a00fc307039a 0xf6c424810b0792) (w 0x14e1c68389101a 0x22d205cc89502b1 0x55407d80e3090a 0x1fc0d481970172)) (q (w 0xe6420f80bf031e 0x59420a88490eca 0x14c26b81af106e 0x198c2a885e7003e) (w 0x7340f08487009e 0xbcc215842902d6 0x97a00fc3070602 0x63c071807f0352))) (q (q (w 0x66c2f3811b035e 0x55c08280fb06ee 0xf6c1ea83c90b3a 0x198c3178551090e) (w 0x13e18383010c12 0xedc2e982430da9 0x21241ea80fb106e 0x19c2ef82b902ae)) (q (w 0x1c5c243405387b6 0x41448840b983c2 0x21d41bb87310456 0x2e41ed8053037a) (w 0xfbc1f5804f0882 0xc1c180842b0852 0x107420d840906c6 0x1b1c27a401f803e))))))))) (q (q (q (q (q (q (q (q (w 0x86425880c4809f 0x187422085d280a7 0x1a1400f83428173 0x101c3ae401f82ce) (w 0x160a05fc42107aa 0x179c2ef855903b6 0x8d400188da8183 0x71426840e383ca)) (q (w 0x24d4121858101cb 0x2e42ef8559013a 0x90c072807281f7 0x8642208663005e) (w 0x6bc07180b901f6 0xcb40b384290a3e 0x19c0e681e1003e 0x10a43e7407382d6))) (q (q (w 0x7c0b38073072e 0x4ac3644073839a 0x27434e40e38266 0x59c214880f0e1e) (w 0xba2072c44100ce 0x1b207dc27d0646 0x38c045806d89ae 0x19ec19c86810266)) (q (w 0x1f3405f838d1056 0x1cc0b380150602 0x110400f81e1039a 0x15bc07281150ef2) (w 0x1cc0b380150882 0x4cc37540e3803e 0x1b2072c2730502 0xce4099808b0852)))) (q (q (q (w 0x38c072882b0cf6 0x543e680bf071a 0x7c0b380730602 0x167200ac1cd03c2) (w 0x42c09d82b90882 0x109c20484030126 0x123418383970842 0x59c0f081cd002a)) (q (w 0x12341a14015803e 0x1b0408e401f830e 0x1ce1ef842e80db 0x2fe1a185210671) (w 0x1ff42f681851225 0x3960c281b881c7 0xc8c15e87790b45 0x247a085c08b05da))) (q (q (w 0x21438c413382de 0x5de046887a82cf 0x65e0da879f0711 0x4ee406813b0f95) (w 0x65600281951151 0x66e250847d033d 0x40a0cfc0490789 0x46c08441bd8dce)) (q (w 0x7261fd85e68213 0xdea0f1c32f0ab1 0xd443fd41e781e6 0xba0f5c38d1042) (w 0x7be02381cd057e 0x37403c817d0169 0x218c1f183e9022a 0x141c44a836b075a))))) (q (q (q (q (w 0x86c34785010912 0x17dc26884cf042e 0xa441a381ef0186 0x2124033837d0e02) (w 0x90412582bf0cc6 0x5ac17983cf002a 0x784243819d0602 0x193c30381cd008e)) (q (w 0x33443b40798072 0x1f2c39781590846 0x8d43bc838d0276 0xc0400a83df00f2) (w 0xe402381e1060e 0x236401786fc80f3 0x113c1368067101a 0xc1c1798015065a))) (q (q (w 0x784243830102d6 0x1e401c81cd008e 0x19c14881ba816b 0xab40a9832b01b2) (w 0x56400580490066 0xdf41cc81390086 0xf5401883d904e2 0xc14179801507be)) (q (w 0x784243830102d6 0xc601c81cd008e 0x1ddc08888cf0229 0x117c3c680950396) (w 0xa3427384df0656 0xdf41e9818306d2 0x15cc03381d3068e 0x78424383c70cc6)))) (q (q (q (w 0xedc01c8015039a 0xc040b588d90062 0xbcc05a865b008e 0x15bc2f380790172) (w 0x173447981148067 0x12c3be87770346 0x137c250845f0f1a 0x10e2b781d309ce)) (q (w 0x10c1b780d9004d 0x2b4055809f0d92 0x179c0f080950142 0x198c2b98067068e) (w 0xe400a830102d6 0x1e405c82f3008e 0x12c36e83e2804f 0x132426084a10e9a))) (q (q (w 0x9c195828d0132 0x15cc1a380670066 0xc41db83c70cc6 0x5432d88d9045e) (w 0xc040b5830705e6 0x2d403c80b90bce 0x73402381e1090e 0x7340f081eb0072)) (q (w 0xc0401c801507be 0x14a013c079008e 0xd1c019c3d506fa 0x90405c80150cc6) (w 0x9c135880d0cb6 0xe40e681e1090e 0x1e4023830102d6 0x19c01783c08087)))))) (q (q (q (q (q (w 0x203432d8043085a 0x2e4013824104d6 0x5ac179801500f2 0x11c0f084870602) (w 0x78a013c039039a 0x4742ac40438882 0x1f0c26084cd0086 0xa442ee88030172)) (q (w 0x10b44108067071a 0xc1418382f3002a 0x11c0f0830102d6 0x9c2208039039a) (w 0xddc082815880a7 0x1de41c6813b0f96 0x90c2e9883700f3 0x234a055c3010482))) (q (q (w 0x934028841f1072 0x225413e82831092 0x2d40328934816b 0x218c10b807f0b72) (w 0x78424382f30132 0x9c220819d039a 0xa441ef805306a2 0xe400a830102d6)) (q (w 0x2ac05340b5808e 0x10c05a84c1099a 0xd4401384410bbe 0x5ac14883df00a6) (w 0x11c01c80150602 0x90413580328087 0xf7c02787da8067 0xe400a80530bbe)))) (q (q (q (w 0x13e0138441008e 0x1d403f81810b71 0x13a408084688157 0x45c1b4836f1012) (w 0x131434785010752 0xae40bd80ab0166 0x10441e783db02ae 0x13c2d085770bb2)) (q (w 0xcc01883b70792 0x177400a85df068e 0x5ac0ce80530172 0x123401c82f3090e) (w 0x7340f0804300ce 0x11c1808935060e 0x21b2055c0270882 0x249c3c888ef0f32))) (q (q (w 0x107c1cc83d3028a 0x13c2d080ab06fa 0xcc01883b70792 0x177449a822f068e) (w 0xc14179801507be 0x14c2ef830102d6 0x19c24680270882 0x78424383070086)) (q (w 0x2e401c81cd008e 0xd4418081e100ca 0xe400a83df00a6 0x1e40c34027808e) (w 0x10c03380270492 0x784243805306a2 0xe400a83df039a 0x7343c94027808e))))) (q (q (q (q (w 0xe400a83df004e 0x20440c74031808e 0x94011819d00fe 0x85c0ee833b000a) (w 0x12341208067065a 0xd0c40e81e1046a 0x9c00a83df039a 0x11c0b58031072e)) (q (w 0x154c2ac40238072 0x5840d1804b0bce 0x5640638069084a 0x15405680af00a2) (w 0xa0c023802703c2 0x105419183990046 0x9a410a82c9058e 0x29c26a845f0942))) (q (q (w 0xf7c40e82350482 0x19c00a8291065a 0x5ac0188397091a 0xd0c0e681e1008e) (w 0xf62011c0270072 0x9a412e80230762 0xe5c2468235082a 0x7841a1881d0062)) (q (w 0xe400a83df039a 0x672011c027008e 0x122405280b70122 0x1bf426a84cf08ce) (w 0x27408e81db0063 0x5414885e70ab2 0x472019c0470072 0x1c3c2b7802f0062)))) (q (q (q (w 0x19c14880330882 0xcb40238039002a 0x73440e81af0432 0xd0c01180b907be) (w 0xe400a816b004e 0x207c2464023808e 0x7341a181e10046 0xe4013801507be)) (q (w 0x1c47d4023808e 0x48c1e24007801a 0x21a408a402f800e 0x63c0dc84790192) (w 0x6bc246810b0106 0x1a0440d839906fa 0x207403b80fb042e 0xf7c40f81cd03c2))) (q (q (w 0xbb403a8039002a 0xb1c21281a3057a 0x9c02380230686 0x34402a872e8063) (w 0x1540ac40338372 0x10e212840d01a2 0xa04021810b0065 0xc405f82151056)) (q (w 0x78440e8077091a 0x7341a1881b0732 0x541ef8023103e 0x5601c8047004e) (w 0x24c10a880d1001 0x9e26985808047 0x16e2018c38d0bdd 0x72a019c53d00fe))))))) (q (q (q (q (q (q (w 0x16a01cc131025e 0x18c0584043856e 0x2c002805708ae 0xa4405140478102) (w 0x13e02a88648097 0x14e1f2850701fd 0x3f202bc1bd0865 0x138c083405b8af6)) (q (w 0x1084072842680cb 0x1a6280810680cf 0x15e1dc843f00ad 0x19203bc18b0715) (w 0x5402240658486 0x62041c1d300f3 0x1c2a048c2190286 0x57c40240a3918a))) (q (q (w 0x29e1798504814b 0x41a034c0690759 0xf1c01140ab8da6 0x2b60aa858e8047) (w 0x62029c34700a5 0x2de0a180b5802a 0x2e62f0869f03d9 0x1a9a05fc7310bd5)) (q (w 0x1ec41140dd836a 0x1ee0da81710812 0x23d2072c07f0165 0x3ee02a829709b2) (w 0x992085c4291021 0xa12074c21d01d2 0xbc208ec1f903f6 0x4be11382a9010a)))) (q (q (q (w 0x177c2ee80530bc5 0xe643844053802a 0x14602880b08263 0x67a058c00503ed) (w 0x10f412741398242 0x5161b087ce8287 0x10540afc7310469 0x5c635487ee82d7)) (q (w 0x2272003c0d7000d 0x7d43a840d780aa 0x2e600a80b882f7 0x5a020c0150081) (w 0x2140ca4017802a 0x223c08680ea810b 0x43608287f681d7 0x21920bec19b01f9))) (q (q (w 0x1c4337418181ea 0x2b60ab80ac8307 0x1b2a04cc2190131 0x21920c5c0a1013e) (w 0x15446880550ebe 0x13e216804e831f 0x5a40c9848b01f9 0x1d400a842b0bc6)) (q (w 0x3642dc818b0dea 0x62c3658929009e 0x1012027c5ad031e 0x135c144418b878e) (w 0x211c0ba82a9025e 0x2260b48088825f 0x177c2e287810cc1 0x6560e28106831f))))) (q (q (q (q (w 0x66e2ae81d30ba5 0x8a0cec3df103d 0xe1c0ca4023841e 0x1a8c2ef4195802a) (w 0x177c00a80aa833f 0x2ac16781148157 0x21c02841af8d96 0x216c0614051812a)) (q (w 0x14400a801909a6 0x175c21485e30522 0x175436581af120a 0x6e00d873c8033) (w 0x5da028c01502f9 0x128446440c38602 0xc002801901fa 0x3f200cc0c3002a))) (q (q (w 0xc16740c3802a 0xddc08783a081fb 0x21e448588d682ef 0x6be02a870282fb) (w 0x19e1ba889b00cd 0x70c00a80450bc9 0x12643b5866c808b 0x6e62f1801501f2)) (q (w 0x6420ddc1a900b5 0xbdc07241ad835a 0x6ee00a81ba81cb 0x16ec04082d50e15) (w 0x4942e880bc837b 0x1eb205ec5bb037a 0xeac2e983af07ae 0x1bd4077810d021e)))) (q (q (q (w 0x11d40bf8063037e 0x204c1a487e111a6 0x2f407985d10822 0xa1c02a85d280c7) (w 0x534056c0ad0bc2 0x6dc15c81230776 0x176c005816f00be 0x18c2f280bd01e6)) (q (w 0x65c05288f28017 0x5e406680d1036a 0x174403185e50016 0x10a42d080bd01e6) (w 0x3cc1ec81768017 0x1684010800b06a2 0x31437482f480bf 0x177c07985d30462))) (q (q (w 0x16840f382170016 0x107c08384b300aa 0x2314357801500be 0x1684010800b06a2) (w 0x231409b8129018e 0x3cc2e88149006e 0x862d0800b06a2 0xfc14086a50461)) (q (w 0x8443280030076 0x1684005835101e6 0x84024870a8043 0x20406440378b42) (w 0xe840aa82b9006e 0x3ac079814d0ba2 0x8400583510146 0x13416840378b42)))))) (q (q (q (q (q (w 0x104435880810d96 0x28c1b28189006e 0x84385800b06a2 0x5fc05640378b42) (w 0x53401b87c90b76 0x3cc2ed80210e16 0x3cc47580218b42 0xfc3bc40378b42)) (q (w 0x10ac17a8068809b 0x174c3528231068a 0x54001803b009a 0x1c2c00581110bbe) (w 0x168401080f3006e 0x1684079803710ca 0xbdc05b40038016 0x8604e85588017))) (q (q (w 0x6e201bc4290371 0x76c093403b8856 0x1561fd8056809b 0x17e29e801d0aa1) (w 0x179c2ef80550bc1 0x18e04485e480ab 0x241a034c01503d1 0x10240dc408982aa)) (q (w 0x2961fb81b88147 0x6e2056c3df06a1 0x5420940b787d6 0x31e15181b8817b) (w 0x6e2064c3df0559 0x5421940cd8552 0x3ae20381b881a3 0xd3a077c1750371)))) (q (q (q (w 0x5407c410d87be 0x3fe00a80fe81f3 0x41a081c0150205 0x540894107802a) (w 0x44e1ef8812821f 0x22e2091c8510371 0xf7c408412587be 0x4a61ef88c2824f)) (q (w 0x4d208fc015023d 0x5409e4135802a 0x4f600a814a826f 0x1ba0a4c01502b5) (w 0x540b1406f87be 0x5e1ef80168297 0x238a0a6c3df0b19 0x54014415b87be))) (q (q (w 0x38e1ef80e28053 0x192048c0150121 0x3740dc4065802a 0x14e1ef805281bb) (w 0x6e20b1c3df10b9 0x5402d407b80f6 0x42600a810880b7 0x63a097c12f0371)) (q (w 0xf7c3a14015802a 0xcbc01380b482df 0x5d62f98574804f 0xcbc0ed81350395) (w 0x1b0c04ec559013a 0x2d4081851d09a6 0x5de2eb813581f2 0x2b4020838d00cd))))) (q (q (q (q (w 0x13c01d807502d2 0x174c14385e102ae 0x177c2f38177009e 0x17841dc80648083) (w 0x10c01d87cb0bae 0x1aec0c9819102d2 0x3643db85d301fe 0x53c0a88111007e)) (q (w 0x177c2f380750082 0x9c2ac40418092 0x25405085d30bae 0x179c02086f11182) (w 0xb540c040418bbe 0xd0419540498d96 0xbb410b80c50482 0x175c04f82a705e2))) (q (q (w 0x2d425a8049026a 0x10422c81af0ba6 0x1562020c5e70bbe 0xbb401b830100c6) (w 0x1b42a940498bce 0xa3406681690ab2 0x175c2f381e30092 0x1aa024c459085a)) (q (w 0x12436582d501ea 0x76c09e404988b2 0x18e37880950ab2 0x179c2ac85530f45) (w 0x64c24186c300cb 0x179c0b4806300ea 0xdc024834901b2 0x43c2ac40418082)))) (q (q (q (w 0x1bcc37880ba8093 0xadc0a540638956 0x37426b807a80cf 0x16e40b4805280d7) (w 0x1ee0b4810880db 0x16e2041c0830aad 0x2562e685570196 0x71a033c0670b71)) (q (w 0x4841864045808a 0x13ac03b82b28143 0x69c23584550a16 0x842eb4077834a) (w 0x2ee0d9814a8043 0x17b43fe818502f9 0x1a2062c15702aa 0x1542f240698356))) (q (q (w 0x1c3c27d85e680ab 0x12e197804a8197 0x3363d086e70205 0xae403c81d50ca1) (w 0x33e06980d5019e 0x5ba069c1a300b5 0x184047408d811a 0xb9c0578282811f)) (q (w 0x35400d808e81ab 0x23e064803a8037 0x1841a182bd0556 0x23a064c01b0116) (w 0x18406488890576 0x179200dc01b0116 0xa2005c53d0016 0x135c05240298236)))))))) (q (q (q (q (q (q (w 0x33c10a4061806e 0x296067867a811f 0x147a064c0cf090d 0x33c00840d5819e) (w 0x36067800c8023 0xafa06ec0cf05f9 0x33c01740f5819e 0x1e0678006805f)) (q (w 0x7a074c0cf01d1 0x33c011401f819e 0x31606780c48047 0x22cc22481d703b1) (w 0x1ec0b4809b012e 0x6b203dc0db01c2 0x6c41e407f80fe 0x33e42580dd09c2))) (q (q (w 0x4ba06dc76b0c0d 0x36c2e740e1806e 0xcaa06dc0c30942 0x36c2244109829a) (w 0x48606d86008223 0x10203dc0db00f5 0x32c03c40418312 0x4be079819681b7)) (q (w 0x21c07880050215 0x3c61228858800b 0x114a085c11b0bbd 0x7436441118222) (w 0x53600986cb026b 0x53e177816305e1 0x179a0a8c8650229 0x58e2ac85e5009a)))) (q (q (q (w 0x452075c0eb00c1 0x4c408a415582aa 0x5de00e866e8263 0x71a0bcc19b00f1) (w 0x74331417d822e 0x60600e88d482ff 0x19a20c2c0c308fa 0x5bc08a418f803a)) (q (w 0x45c1df83a882df 0x14340e082b2822f 0x73c0e8845509ee 0x4520cbc0ff0a0e) (w 0xf414040fd81fa 0x6d4099403d910a 0x66e181819c8267 0x1082037c1b700dd))) (q (q (w 0x46432d417182e2 0x36442081488233 0xc601880ce8293 0x33e29a810f0a89) (w 0x5620abc1570229 0x54c08a4159827e 0x3ce079811482a7 0x1cba0d2c13f0e35)) (q (w 0x4fc09241ab827e 0x6b644a8114824b 0x4a20d7c8ad0229 0xa5c08a4129827e) (w 0x6e637a8114836f 0x4520dec8f50229 0x1abc08a40d781ae 0x7063668114837f))))) (q (q (q (q (w 0x4520e1c9310229 0x4fc3ea41c591ee 0xb609f802c838f 0x4520e5c13f104d) (w 0x4fc042402f805e 0x1e0038114810b 0x452023c13f008d 0x3a408a41398272)) (q (w 0x3ee07d811481d3 0x452027c04f0229 0x18c08a40898112 0x316062811480c7) (w 0x452050c0a10229 0x3dc08a40418082 0x4be097811481ef 0x452002c0050229))) (q (q (w 0x1bc08a413f925a 0x236046811480df 0x26004800f0299 0x522007c0cf0aa1) (w 0x5dc2f240cf842e 0xd6c1aa83e4822b 0x10b402485d68293 0x6ec02f40498bce)) (q (w 0x6a42a8405f8196 0x17c032414d8296 0x196061845f02d2 0xf1c12581c107b1) (w 0x117c269804882ef 0x30c05a81a98a3a 0x19401b41bb81f2 0x7063b5866e80cb)))) (q (q (q (w 0x1c607c849900e2 0x20e6c09f0371 0xc040b841cf8602 0x1a4022813c82e3) (w 0x30c22f80f90932 0x39c088404582d2 0x47c1b482950202 0x45c07883e907fa)) (q (w 0x177c0ae806d126a 0x15dc2ee85e70ba6 0x40c3c687b10312 0x3fc28381690292) (w 0x46c248811880d3 0x13c16840e782d2 0x17c03285e100e6 0x60403280ab01e3))) (q (q (w 0x3c403280c308fa 0x27604e85d681e3 0x179c2ef80f10076 0x30c22f80f90a3a) (w 0x3c603280b509a6 0x1fc17b80cf01c9 0x104000853d0086 0x13e027809c8083)) (q (w 0x50203fc05f01e1 0x1ec2ac40cf8196 0x122c2ec8577031a 0x5f403b407b8186) (w 0x30c22f8347032e 0x524081878d0f62 0x69c07f850702d2 0x177c01485dc80ef)))))) (q (q (q (w 0x17940e480528053 0x166c03b865a80a7 0x194a03bc14b003a 0xa601480e7026e) (w 0xfe40b880690001 0xa34027818900da 0x179c0b483e900a6 0x3e428e85df02ba)) (q (w 0x2d426980c308be 0x13e03280ff0a0e 0x112029c41100ed 0xf3c0bf80530196) (w 0x116027807f00ca 0x194061847d0051 0x5541ab4029808a 0x274014803a808b))) (q (q (w 0x1474061845f0bbe 0x2d426985e701f2 0x740a6802980ca 0x1042f240298052) (w 0x131c061848b0052 0x60c020c189016a 0x1ea00ec041003a 0x82020c1890086)) (q (w 0x10406581df0076 0x19407c8499002a 0x56038801d0312 0x68c2f68033039d) (w 0x235c06c818d0326 0x760c480ad02d2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14362787926),(1,127005874454574),(2,129204898291758),(3,810742502202130478),(4,195),(5,1116940541041836054),(6,98967590600843),(7,14021083914128285655064),(8,98967590600851),(10,2031671),(11,8634112117636982112294),(12,136903090692231),(13,14161666199),(14,767598088881591393945702105143),(15,75264524637602518840967362),(16,14630256667),(17,75264524660117768198791362),(19,4612167953620597448730),(20,1884215),(21,1121528812863414441),(22,9187564043226314096687),(23,72846451475293346297135150),(24,1121528813870309583),(25,100061397123095),(26,13892804747),(27,1925234),(28,172630640795674),(29,1794162),(30,9150670556728431075470),(34,9187564032778806075438),(35,1035941176275001391),(36,14021083914129426505792),(37,104576695600647841765367834),(38,563016481593065501),(40,100615380803631),(42,9150666053121085014076),(43,563013732679901244),(44,1035947225669755014),(45,4362567736),(46,1753174),(47,532535),(48,1099004767009914994),(49,7932852137505340932142),(50,1925175),(51,16644489270),(53,75264524655616365983866994),(55,1121496923871535150),(57,15705260147),(60,532540),(63,1966135),(65,12214345782),(66,8486470661088258187311),(68,1085496714423746606),(70,968374534259236910),(71,116561924391106),(72,463919145969901590),(73,136905372827849),(74,1490998),(76,12618036865563303231567),(80,932341891499909166),(81,136905640812658),(82,118211393192086),(83,108208048162776981355307078),(84,119861264679116),(85,15703998511),(86,15705333875),(88,8486488680436113793171),(89,1540279456911376406),(90,428),(91,16443531378),(92,21476802672),(93,8120705049),(94,1693419988130267224),(95,1597518),(96,1414258930150162479),(97,432),(98,9187564043225642967086),(99,117112149532786),(100,136903761952962),(101,61),(102,563012083009683516),(103,925761),(104,1711436585663037500),(105,12415672380),(106,1121528814071767261),(107,579425459663930110096673128494),(109,65),(110,1121515618656944322),(111,563016481593032760),(112,968387731620257906),(113,9187564043225643245683),(116,8633900484195738026030),(117,9187514493733734596722),(119,100617327632498),(121,127005875298350),(122,1121516718302814411),(123,932325396476641326),(124,413),(125,1058459724167700526),(126,1053956124540198958),(129,416),(131,424),(132,544759813427500077683198574707),(133,128647155802155),(134,15436898419),(135,114860719424487788796141597),(137,127005875036275),(138,2031736),(142,13893132430),(144,299613227610234533879222730786),(145,132505044328562),(146,69519986811792372689428527),(147,824250001341431923),(148,69519986811792373293408303),(149,15772278923),(151,9187564043223428407342),(152,136905372278830),(153,1121514516997644435),(154,80273610948673),(156,132502762119214),(157,136905372786861),(159,129207314800686),(161,113643639274792352479641625),(162,132506856521949),(167,8043748798918967836787),(168,1053933581800390702),(169,93469629595694),(170,132503030833198),(171,132503030800430),(172,97318323159087),(173,569518312461471699435135221875),(174,1053968764360220736),(175,1035945575932575944),(177,136347160117312),(178,4888640139939716502281388394299568),(179,972895731307700371),(181,1035945575932559499),(182,36272091640008663909163026),(183,824241204241522734),(185,13892706350),(186,968354193495605302),(187,8892389115898166353966),(188,13825065025),(189,284756435391235138334423597062),(194,15704006703),(195,9187564042676088807631),(197,1121528814138663081),(199,16107044929),(202,1035945567341592640),(205,1121528812796452979),(206,1121528812863561843),(207,166041959792687),(210,1035920284480225327),(212,15976812638587780489280),(213,101716705247279),(214,13893156910),(215,7157994304219489812526),(219,13893132334),(220,113809789468718),(221,15771525184),(222,7158160942353773314094),(223,1044962122311065646),(224,175938504425537),(225,873798943158386734),(226,1085468126852767790),(227,1035925232282550319),(229,97318256050223),(230,986402127915147310),(239,58827899002906),(242,4746653366473757432138642799214726),(280,8523413693231168536710),(319,986406528176316550),(348,98967590600768),(402,747680009636225049),(452,1121530463808970936),(517,1121515068766748853),(559,3547451),(574,3547439),(581,3547447),(583,16107814976),(592,3547457),(611,3514711),(617,3514715),(641,13087727702),(726,14698537099),(827,1035945575462789254),(828,13892935819),(839,3481959),(856,68308736531263476317208622),(876,1062978720112394410),(882,1360223442612191279),(955,1630362445917470767),(966,3416427),(972,986394982230483078),(994,136903627784342),(997,136905372786864),(1006,8080642278821190549639),(1016,16711909591),(1034,127558852591655),(1057,14020088512500852285469),(1060,132506856521931),(1081,136905372786797),(1088,8597218683924583137414),(1107,13892763787),(1113,58827899027503),(1129,873799495061913738),(1131,1121528813870399654),(1156,14698610891),(1157,124806650757288),(1175,166041959653400),(1178,1035945575864393792)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400370 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x68c10b88150321 0x28c01983890166 0x1fc415c82f30002 0xf6c0ab80c501aa) (w 0xe340c4801d0276 0x30c2458029002a 0x19403f80b5098e 0xd1443987768003)) (q (w 0x40c3c68001005a 0x19403f81890bbe 0x602f80150052 0x19e40a84015812a) (w 0x6f40e681ae803b 0xa60db81730b5a 0x54a016c0a101d1 0x6a200ec173003a))) (q (q (w 0x30c05a80f900f2 0x2422019c0370196 0xcc039828101ea 0x32c03c80548083) (w 0x10601981730082 0x38404588a701ed 0x177c02b85e68087 0x30c25080790172)) (q (w 0x6c0cc806107f2 0xd401f81b902a6 0x32c021828101ae 0x3f402081730052) (w 0x7200dc033002a 0x5400ec0f30066 0x102c047401b8036 0x23a019c19b01ba)))) (q (q (q (w 0xd60cd80dd02ce 0x108c21382c3011d 0xa041d888810126 0x47401781b50066) (w 0x2a2017c1770032 0x29402c86770416 0x1414081ad0496 0x5cc00a80fb027e)) (q (w 0x160b9801b007a 0x1bc014802f00e5 0x6c0b980050032 0x5540164005802a) (w 0x3600d81c5001a 0x42014c0c701d5 0x3bc01480450262 0xdc01d806b0026))) (q (q (w 0x6c01b803c8027 0x1ac006402982e6 0x4c01b803b01ee 0x6c00280290032) (w 0x1600a801d002a 0xda006c00100cd 0x147405a84d30092 0x67c061845f01f2)) (q (w 0x4e00280c308fa 0x32c02d81b3001d 0x117c28e80b509a6 0x30c07c8037085a) (w 0x3e424c81c10026 0x2ec497400f8026 0x4c061847d0dca 0x5d2007c005001e))))) (q (q (q (q (w 0x4e070808b114e 0x11f40c2819f0009 0x7a00dc0050186 0x20a00ec187033a) (w 0x204028401f8002 0xf640e586d88053 0xd412583c70316 0xc40458503024a)) (q (w 0xdc00c80050596 0x64009402d801e 0x179c269810e8027 0x156428e80b508be) (w 0xbe2eb80f90186 0x7c00c812b0269 0x7c014800f0376 0x6e00d80050376))) (q (q (w 0x25c0b6401f806e 0x3340ef88b3056a 0x179c2ac80cb00ae 0x1400085e10bbe) (w 0x63a014c00f0822 0x7c0148031819e 0x34c469401f8036 0x8c064802b034a)) (q (w 0x14095802d0196 0x2fc00e802f0032 0x7c007801504e6 0x9cc05f801d00e6) (w 0x234a00ec01f001e 0x21241a181c7083e 0x57c0b581e502ca 0xdc01d81230026)))) (q (q (q (w 0x2fc00e80150032 0x141398001003e 0x2dc46b4013801e 0x6ac0ac8389020a) (w 0x7c09d87cb0036 0x1600780050026 0x22c058827f00c5 0x22c09380f302b6)) (q (w 0x2c4007c005011a 0x142474013800a 0x6e043816e8033 0x53c0ad8025024d) (w 0x76002808b010a 0x242a00cc0310031 0xc2dc401f8112 0x7c05640038002))) (q (q (w 0x6fc09780f300de 0x7e00c838d002a 0x4840bd809b0071 0x2f406883330362) (w 0x32c1fd804d01be 0x26403e828f0bce 0x177402e82f70122 0x17642bb80030026)) (q (w 0x143c29e80050ba6 0x2d426380c308be 0x179407c851d0ab2 0x4a43ee81268007) (w 0x562009c08b024a 0x4841ee80ed025a 0x6c4192812506fa 0xbdc0a18075017a)))))) (q (q (q (q (w 0x4c02e89350016 0x15dc00c85dd008e 0x1407c850f0a7a 0x682005c5e507f6) (w 0x58406c82310116 0x2b408580c1028e 0xedc0058113085a 0xfec199833101a2)) (q (w 0xc2f381630196 0x147423e845f0ab2 0x142f280f90186 0x179a001c0db001a) (w 0x36c2eb85591086 0x45400180f90a3a 0x2e02280108007 0x6c3cc809f024d))) (q (q (w 0x59c005400d802a 0x6400783010266 0x2e001801500de 0x3e00281790ba5) (w 0x3641be81450211 0x574120801706d2 0x43588195126a 0x43400c83cf000a)) (q (w 0x3403c81070d1e 0x10b4007800b0822 0x3600180150196 0x24d40ae80a70121) (w 0xf3c00280010d62 0x17408680190822 0x6d403c81070d1e 0x70c0578139000e)))) (q (q (q (w 0x10b4065800d00ea 0xc00a806f0032 0x179a000c00f0016 0x15642eb80210096) (w 0x1e02e80cb00f2 0x2c006c0b509a6 0x6001801f0002 0x421680db0155)) (q (w 0x2c00e80068017 0x5400080b509a6 0x1f1418080e28003 0x2c00c800d0116) (w 0x60018001002a 0x9c2f340038076 0x175c2ac80210bbe 0x36c01b80050ba6))) (w 0x480010006 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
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
  intro h6 h7 h8 h16 h24 h29 h31 h55 h59 h79 h80 h95 h112 h125 h126 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u78 := (R u112 (R u80 (R u79 Z807 79) 80) 112)
  have u76 := (R u112 (R u80 (R u79 Z810 79) 80) 112)
  have u96 := (R u112 (R u80 (R u79 Z813 79) 80) 112)
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u48 := (R u112 Z2435 112)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2400370 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R u34 (R Z1729 u2 2) 34) u36 36),Z2978,Z4098⟩,⟨(R u79 Z550 79),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3572,(R u79 Z550 79)⟩,⟨(R u18 Z974 18),(R u112 Z2255 112),Z3830,(R u18 Z974 18)⟩,⟨(R u82 Z1323 82),Z2654,Z3995,(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1778,(R (R Z3118 u123 123) u128 128),Z4116⟩,⟨(R u79 Z659 79),Z2096,Z3619,(R u79 Z659 79)⟩,⟨Z1052,Z2311,Z3875,Z1052⟩,⟨(R (R Z1393 u95 95) u123 123),Z2699,(R Z4019 u96 96),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z244,Z1852,(R u63 Z3268 63),Z4142⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z2154 98),Z3718,(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),(R u112 (R u80 Z2474 80) 112),(R Z3928 u76 76),(R (R (R Z1151 u24 24) u31 31) u55 55)⟩,⟨(R u29 Z1452 29),Z2767,Z4040,(R u29 Z1452 29)⟩⟩,⟨⟨(R u65 Z447 65),Z1905,Z3341,Z4160⟩,⟨Z934,Z2198,Z3787,Z934⟩,⟨Z1235,(R u98 (R u82 Z2586 82) 98),(R Z3951 u78 78),Z1235⟩,⟨Z1516,Z2922,(R Z4075 u96 96),Z1516⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u98 Z1735 98),Z2995,(R Z4102 u126 126)⟩,⟨(R u79 Z556 79),(R u40 (R u8 Z2027 8) 40),Z3578,(R u79 Z556 79)⟩,⟨(R u82 Z1000 82),(R Z2273 u76 76),Z3841,(R u82 Z1000 82)⟩,⟨Z1341,(R Z2671 u36 36),Z4004,Z1341⟩⟩,⟨⟨(R u8 (R u4 Z146 4) 8),Z1790,(R u127 (R u125 Z3161 125) 127),Z4120⟩,⟨(R (R Z697 u6 6) u16 16),Z2106,Z3639,(R (R Z697 u6 6) u16 16)⟩,⟨(R Z1074 u93 93),(R u125 Z2322 125),Z3881,(R Z1074 u93 93)⟩,⟨Z1400,(R (R Z2722 u55 55) u61 61),Z4024,Z1400⟩⟩,⟨⟨(R u79 Z340 79),Z1880,Z3317,Z4148⟩,⟨(R u82 Z903 82),(R u98 Z2161 98),Z3724,(R u82 Z903 82)⟩,⟨Z1158,Z2511,(R Z3935 u76 76),Z1158⟩,⟨(R (R (R u29 Z1470 29) u31 31) u61 61),Z2795,Z4047,(R (R (R u29 Z1470 29) u31 31) u61 61)⟩⟩,⟨⟨Z455,(R u98 Z1936 98),Z3488,(R Z4164 u126 126)⟩,⟨Z948,(R (R Z2217 u111 111) u123 123),Z3794,Z948⟩,⟨(R u29 Z1248 29),(R (R Z2615 u55 55) u59 59),(R Z3957 u78 78),(R u29 Z1248 29)⟩,⟨(R (R Z1628 u24 24) u31 31),(R (R Z2938 u59 59) u61 61),Z4079,(R (R Z1628 u24 24) u31 31)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u98 Z1740 98),Z3071,Z4107⟩,⟨Z569,Z2076,Z3594,Z569⟩,⟨Z1023,(R Z2299 u61 61),Z3859,Z1023⟩,⟨(R (R Z1366 u31 31) u59 59),Z2680,Z4009,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z225 65),Z1794,(R Z3198 u61 61),Z4125⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u34 Z2122 34),Z3683,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u18 Z1094 18),Z2348,Z3885,(R u18 Z1094 18)⟩,⟨Z1410,(R u125 Z2734 125),Z4030,Z1410⟩⟩,⟨⟨(R u79 Z344 79),Z1887,Z3325,(R Z4152 u126 126)⟩,⟨(R u82 Z910 82),Z2177,Z3738,(R u82 Z910 82)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2539,(R (R Z3939 u76 76) u126 126),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u29 Z1502 29),(R (R Z2881 u24 24) u55 55),(R Z4066 u96 96),(R u29 Z1502 29)⟩⟩,⟨⟨(R (R (R Z507 u66 66) u76 76) u78 78),(R Z1955 u104 104),Z3496,(R (R (R Z507 u66 66) u76 76) u78 78)⟩,⟨Z960,(R (R Z2222 u111 111) u123 123),Z3805,Z960⟩,⟨Z1265,Z2623,Z3981,Z1265⟩,⟨(R (R Z1632 u16 16) u24 24),(R u125 Z2955 125),Z4083,(R (R Z1632 u16 16) u24 24)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1763,(R Z3096 u59 59),Z4111⟩,⟨Z625,Z2088,Z3614,Z625⟩,⟨(R u29 Z1037 29),Z2307,Z3866,(R u29 Z1037 29)⟩,⟨Z1381,Z2691,Z4014,Z1381⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1827 98),(R u63 Z3235 63),Z4129⟩,⟨(R u18 (R u1 Z840 1) 18),Z2140,Z3690,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1114 82),(R (R Z2380 u78 78) u126 126),(R Z3922 u76 76),(R u82 Z1114 82)⟩,⟨(R (R Z1441 u76 76) u96 96),Z2755,(R Z4035 u96 96),(R (R Z1441 u76 76) u96 96)⟩⟩,⟨⟨Z406,Z1899,Z3333,Z4156⟩,⟨Z917,(R Z2193 u59 59),Z3763,Z917⟩,⟨(R (R Z1229 u72 72) u96 96),(R u34 (R u18 Z2560 18) 34),(R (R Z3946 u78 78) u96 96),(R (R Z1229 u72 72) u96 96)⟩,⟨(R u29 Z1508 29),(R (R (R Z2909 u104 104) u119 119) u128 128),(R Z4071 u96 96),(R u29 Z1508 29)⟩⟩,⟨⟨Z516,(R (R Z1984 u7 7) u55 55),Z3539,Z516⟩,⟨Z964,Z2239,Z3823,Z964⟩,⟨(R Z1286 u93 93),(R (R Z2645 u119 119) u123 123),(R Z3988 u96 96),(R Z1286 u93 93)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z2965,Z4093,(R u98 (R u65 Z1689 65) 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1730 98),Z2989,Z4099⟩,⟨(R u79 Z551 79),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3574,(R u79 Z551 79)⟩,⟨(R u18 (R u4 Z986 4) 18),Z2257,Z3833,(R u18 (R u4 Z986 4) 18)⟩,⟨(R u82 Z1328 82),Z2656,Z3996,(R u82 Z1328 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1780,(R (R Z3119 u123 123) u128 128),Z4117⟩,⟨(R (R Z669 u78 78) u93 93),Z2100,Z3620,(R (R Z669 u78 78) u93 93)⟩,⟨Z1053,(R u125 Z2319 125),Z3876,Z1053⟩,⟨Z1394,Z2700,Z4021,Z1394⟩⟩,⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),Z1866,(R u63 Z3269 63),Z4143⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z2157 98),Z3719,(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),(R (R u112 (R (R Z2482 u104 104) u111 111) 112) u128 128),(R Z3929 u76 76),(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55)⟩,⟨(R u29 Z1455 29),Z2768,Z4043,(R u29 Z1455 29)⟩⟩,⟨⟨(R u65 Z449 65),(R u34 Z1910 34),Z3434,(R Z4161 u126 126)⟩,⟨Z935,Z2200,Z3789,Z935⟩,⟨(R u29 Z1236 29),(R u98 (R u82 Z2587 82) 98),(R Z3954 u78 78),(R u29 Z1236 29)⟩,⟨(R (R (R (R Z1549 u78 78) u93 93) u96 96) u126 126),(R (R Z2933 u59 59) u61 61),(R Z4076 u96 96),(R (R (R (R Z1549 u78 78) u93 93) u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u98 Z1736 98),Z3007,Z4103⟩,⟨(R u79 Z557 79),(R (R u40 (R Z2032 u36 36) 40) u48 48),Z3579,(R u79 Z557 79)⟩,⟨(R u82 Z1007 82),Z2276,Z3847,(R u82 Z1007 82)⟩,⟨Z1343,(R Z2673 u36 36),Z4006,Z1343⟩⟩,⟨⟨(R u8 (R u4 Z158 4) 8),Z1791,(R u127 (R u125 Z3162 125) 127),Z4121⟩,⟨(R u80 (R u79 Z751 79) 80),Z2112,Z3641,(R u80 (R u79 Z751 79) 80)⟩,⟨(R Z1075 u93 93),(R Z2324 u111 111),Z3882,(R Z1075 u93 93)⟩,⟨Z1401,(R (R Z2724 u55 55) u61 61),Z4027,Z1401⟩⟩,⟨⟨(R u79 Z341 79),Z1881,Z3318,Z4149⟩,⟨(R u82 Z906 82),Z2170,Z3733,(R u82 Z906 82)⟩,⟨Z1161,Z2525,(R Z3936 u76 76),Z1161⟩,⟨(R (R (R u29 Z1471 29) u31 31) u61 61),(R Z2800 u126 126),Z4048,(R (R (R u29 Z1471 29) u31 31) u61 61)⟩⟩,⟨⟨Z460,(R u98 Z1937 98),Z3489,Z4165⟩,⟨Z950,(R Z2218 u111 111),Z3800,Z950⟩,⟨(R u29 Z1254 29),(R (R Z2616 u55 55) u59 59),(R Z3958 u78 78),(R u29 Z1254 29)⟩,⟨(R (R Z1629 u16 16) u31 31),(R u125 Z2943 125),Z4080,(R (R Z1629 u16 16) u31 31)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u98 Z1742 98),(R Z3092 u59 59),Z4108⟩,⟨(R Z588 u16 16),Z2077,Z3595,(R Z588 u16 16)⟩,⟨(R u29 Z1025 29),(R Z2300 u61 61),Z3860,(R u29 Z1025 29)⟩,⟨(R (R Z1367 u31 31) u59 59),Z2681,Z4010,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z226 65),Z1795,(R Z3199 u61 61),Z4126⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z2125 34),Z3684,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1100 u6 6) u24 24),Z2349,Z3886,(R (R Z1100 u6 6) u24 24)⟩,⟨Z1413,(R u125 Z2746 125),Z4031,Z1413⟩⟩,⟨⟨Z345,Z1892,Z3327,Z4153⟩,⟨(R u82 Z912 82),Z2181,Z3739,(R u82 Z912 82)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2541,(R Z3942 u78 78),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u29 Z1503 29),Z2898,(R Z4067 u96 96),(R u29 Z1503 29)⟩⟩,⟨⟨(R (R (R Z511 u66 66) u76 76) u78 78),Z1958,Z3528,(R (R (R Z511 u66 66) u76 76) u78 78)⟩,⟨Z961,Z2223,Z3806,Z961⟩,⟨Z1271,Z2630,Z3982,Z1271⟩,⟨(R u34 (R u1 Z1663 1) 34),(R u125 Z2956 125),Z4084,(R u34 (R u1 Z1663 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1766,Z3111,Z4112⟩,⟨(R u29 Z626 29),Z2091,Z3615,(R u29 Z626 29)⟩,⟨(R u29 Z1038 29),(R u125 Z2308 125),Z3868,(R u29 Z1038 29)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2693,(R Z4015 u126 126),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1828 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4130⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z2145 98),Z3697,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1115 82),(R u63 Z2394 63),(R Z3923 u76 76),(R u82 Z1115 82)⟩,⟨(R (R Z1443 u76 76) u96 96),Z2757,Z4037,(R (R Z1443 u76 76) u96 96)⟩⟩,⟨⟨(R u1 Z417 1),Z1900,Z3335,(R Z4157 u126 126)⟩,⟨Z922,(R Z2194 u59 59),Z3774,Z922⟩,⟨(R (R Z1232 u72 72) u96 96),(R u34 (R u18 Z2561 18) 34),(R Z3948 u78 78),(R (R Z1232 u72 72) u96 96)⟩,⟨(R u29 Z1510 29),(R (R (R Z2910 u104 104) u119 119) u128 128),(R Z4072 u96 96),(R u29 Z1510 29)⟩⟩,⟨⟨Z520,Z1997,Z3540,Z520⟩,⟨Z966,(R u112 Z2250 112),Z3826,Z966⟩,⟨Z1288,(R (R Z2646 u119 119) u123 123),Z3992,Z1288⟩,⟨(R u98 (R u65 Z1692 65) 98),Z2966,Z4094,(R u98 (R u65 Z1692 65) 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z1731 98),Z2991,Z4100⟩,⟨Z554,(R (R Z2010 u111 111) u119 119),Z3575,Z554⟩,⟨(R u82 Z997 82),(R u112 Z2261 112),Z3835,(R u82 Z997 82)⟩,⟨(R u82 Z1329 82),Z2665,Z3997,(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1781,(R (R Z3120 u123 123) u128 128),Z4118⟩,⟨(R Z694 u16 16),Z2102,Z3632,(R Z694 u16 16)⟩,⟨Z1065,Z2320,Z3879,Z1065⟩,⟨Z1395,Z2710,Z4022,Z1395⟩⟩,⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),Z1868,(R u63 Z3271 63),Z4144⟩,⟨(R u82 Z901 82),(R u98 Z2158 98),Z3721,(R u82 Z901 82)⟩,⟨(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),Z2488,(R Z3930 u76 76),(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55)⟩,⟨(R u29 Z1464 29),Z2779,Z4045,(R u29 Z1464 29)⟩⟩,⟨⟨(R u65 Z450 65),(R u40 (R u34 Z1917 34) 40),Z3452,Z4162⟩,⟨Z936,Z2205,Z3791,Z936⟩,⟨(R u29 Z1242 29),Z2594,(R Z3955 u78 78),(R u29 Z1242 29)⟩,⟨(R (R (R (R Z1550 u78 78) u93 93) u96 96) u126 126),(R (R Z2934 u59 59) u61 61),(R Z4077 u96 96),(R (R (R (R Z1550 u78 78) u93 93) u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u98 Z1737 98),(R Z3016 u126 126),Z4104⟩,⟨Z558,Z2064,Z3589,Z558⟩,⟨(R u82 Z1009 82),Z2277,Z3849,(R u82 Z1009 82)⟩,⟨(R (R Z1363 u31 31) u59 59),Z2678,Z4007,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z194,Z1792,(R u127 (R u125 Z3164 125) 127),Z4122⟩,⟨(R u80 (R u79 Z752 79) 80),Z2114,Z3644,(R u80 (R u79 Z752 79) 80)⟩,⟨Z1076,Z2329,Z3883,Z1076⟩,⟨Z1404,(R (R Z2726 u55 55) u61 61),Z4028,Z1404⟩⟩,⟨⟨Z342,Z1882,Z3321,Z4150⟩,⟨(R u82 Z907 82),Z2171,Z3735,(R u82 Z907 82)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2537,(R Z3937 u76 76),(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R (R u29 Z1473 29) u31 31) u61 61),(R Z2804 u126 126),(R Z4049 u126 126),(R (R (R u29 Z1473 29) u31 31) u61 61)⟩⟩,⟨⟨Z471,(R u98 Z1948 98),Z3493,(R Z4166 u126 126)⟩,⟨Z951,(R (R Z2219 u111 111) u123 123),Z3801,Z951⟩,⟨Z1259,(R (R Z2619 u55 55) u59 59),(R Z3959 u78 78),Z1259⟩,⟨(R (R (R Z1630 u16 16) u24 24) u31 31),(R u125 Z2944 125),Z4081,(R (R (R Z1630 u16 16) u24 24) u31 31)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u98 (R Z1745 u66 66) 98),(R Z3093 u59 59),Z4109⟩,⟨Z618,Z2080,Z3596,Z618⟩,⟨Z1027,(R Z2301 u61 61),Z3861,Z1027⟩,⟨Z1370,Z2682,Z4012,Z1370⟩⟩,⟨⟨(R u65 Z231 65),Z1796,(R Z3200 u61 61),Z4127⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z2134 34),Z3686,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1103 82),(R u112 Z2356 112),(R (R Z3918 u76 76) u78 78),(R u82 Z1103 82)⟩,⟨Z1424,(R Z2749 u119 119),Z4032,Z1424⟩⟩,⟨⟨(R u79 Z346 79),Z1893,Z3328,Z4154⟩,⟨(R u82 Z914 82),Z2183,Z3741,(R u82 Z914 82)⟩,⟨Z1212,(R u34 (R u18 Z2551 18) 34),(R Z3943 u78 78),Z1212⟩,⟨(R u29 Z1504 29),(R (R (R Z2906 u104 104) u119 119) u128 128),(R Z4068 u96 96),(R u29 Z1504 29)⟩⟩,⟨⟨Z512,(R u40 Z1960 40),Z3536,Z512⟩,⟨Z962,Z2227,Z3809,Z962⟩,⟨Z1277,(R (R Z2641 u119 119) u123 123),Z3984,Z1277⟩,⟨(R u34 (R u1 Z1668 1) 34),(R u125 Z2957 125),Z4090,(R u34 (R u1 Z1668 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1768 u36 36),Z3113,(R Z4113 u126 126)⟩,⟨(R u29 Z628 29),Z2093,Z3616,(R u29 Z628 29)⟩,⟨Z1039,Z2309,Z3873,Z1039⟩,⟨(R (R Z1390 u95 95) u123 123),Z2696,(R Z4016 u126 126),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1839 98),(R u63 Z3265 63),Z4131⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z2148 98),Z3708,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1126,(R u63 Z2396 63),(R (R Z3925 u76 76) u96 96),Z1126⟩,⟨(R (R Z1445 u76 76) u96 96),Z2761,Z4038,(R (R Z1445 u76 76) u96 96)⟩⟩,⟨⟨(R u1 Z426 1),Z1903,Z3337,Z4158⟩,⟨Z924,(R Z2195 u59 59),Z3784,Z924⟩,⟨(R (R Z1233 u72 72) u96 96),(R u98 (R u82 Z2577 82) 98),(R Z3949 u78 78),(R (R Z1233 u72 72) u96 96)⟩,⟨Z1512,(R (R Z2911 u104 104) u128 128),(R Z4073 u96 96),Z1512⟩⟩,⟨⟨Z521,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3543,Z521⟩,⟨Z967,Z2252,Z3828,Z967⟩,⟨(R u18 Z1297 18),Z2647,Z3993,(R u18 Z1297 18)⟩,⟨(R u98 (R u65 Z1694 65) 98),Z2972,Z4095,(R u98 (R u65 Z1694 65) 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u98 Z1732 98),Z2994,(R Z4101 u126 126)⟩,⟨(R u79 Z555 79),(R u40 (R u8 Z2021 8) 40),Z3577,(R u79 Z555 79)⟩,⟨(R u82 Z998 82),(R u112 Z2266 112),Z3837,(R u82 Z998 82)⟩,⟨Z1337,(R Z2670 u36 36),Z3998,Z1337⟩⟩,⟨⟨(R Z139 u68 68),Z1789,(R (R Z3122 u123 123) u128 128),Z4119⟩,⟨(R (R Z695 u6 6) u16 16),Z2103,Z3633,(R (R Z695 u6 6) u16 16)⟩,⟨(R Z1070 u93 93),(R u125 Z2321 125),Z3880,(R Z1070 u93 93)⟩,⟨Z1399,(R (R Z2721 u55 55) u61 61),Z4023,Z1399⟩⟩,⟨⟨(R (R (R Z299 u66 66) u72 72) u78 78),Z1874,(R u63 Z3273 63),Z4146⟩,⟨(R u82 Z902 82),(R u98 Z2160 98),Z3722,(R u82 Z902 82)⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),Z2499,(R Z3933 u76 76),(R (R (R Z1155 u7 7) u31 31) u55 55)⟩,⟨(R (R (R u29 Z1469 29) u31 31) u61 61),Z2782,Z4046,(R (R (R u29 Z1469 29) u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z452 65),(R u34 Z1922 34),Z3458,Z4163⟩,⟨Z937,Z2211,Z3792,Z937⟩,⟨(R u29 Z1247 29),Z2598,(R Z3956 u78 78),(R u29 Z1247 29)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u31 31),(R (R Z2935 u59 59) u61 61),(R (R Z4078 u96 96) u126 126),(R (R (R Z1627 u16 16) u24 24) u31 31)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u98 Z1739 98),(R Z3017 u126 126),Z4106⟩,⟨(R Z562 u76 76),Z2067,Z3591,(R Z562 u76 76)⟩,⟨(R u82 Z1011 82),(R Z2297 u61 61),Z3858,(R u82 Z1011 82)⟩,⟨(R (R Z1364 u31 31) u59 59),Z2679,Z4008,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z211 1),Z1793,(R (R u125 (R Z3175 u93 93) 125) u126 126),(R Z4123 u126 126)⟩,⟨(R u80 (R u79 Z755 79) 80),Z2115,Z3665,(R u80 (R u79 Z755 79) 80)⟩,⟨(R u18 Z1083 18),Z2339,Z3884,(R u18 Z1083 18)⟩,⟨Z1406,Z2733,Z4029,Z1406⟩⟩,⟨⟨(R u79 Z343 79),Z1886,Z3322,(R Z4151 u126 126)⟩,⟨(R u82 Z909 82),Z2175,Z3737,(R u82 Z909 82)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2538,(R Z3938 u76 76),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u29 Z1501 29),Z2859,(R Z4065 u96 96),(R u29 Z1501 29)⟩⟩,⟨⟨Z472,(R u98 Z1949 98),Z3495,(R Z4167 u126 126)⟩,⟨Z952,(R (R Z2221 u111 111) u123 123),Z3803,Z952⟩,⟨Z1264,(R (R Z2620 u55 55) u59 59),(R (R Z3960 u78 78) u126 126),Z1264⟩,⟨(R (R (R Z1631 u16 16) u24 24) u31 31),(R u125 Z2945 125),Z4082,(R (R (R Z1631 u16 16) u24 24) u31 31)⟩⟩⟩,⟨⟨⟨Z88,Z1746,(R Z3094 u59 59),Z4110⟩,⟨(R u29 Z624 29),Z2086,Z3613,(R u29 Z624 29)⟩,⟨(R u29 Z1032 29),(R Z2302 u61 61),Z3864,(R u29 Z1032 29)⟩,⟨Z1375,Z2690,Z4013,Z1375⟩⟩,⟨⟨(R u65 Z232 65),Z1798,(R Z3201 u61 61),Z4128⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z2137 34),Z3688,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1109 82),(R u112 Z2357 112),(R Z3921 u76 76),(R u82 Z1109 82)⟩,⟨Z1429,Z2753,(R Z4033 u126 126),Z1429⟩⟩,⟨⟨(R Z349 u72 72),Z1894,Z3331,Z4155⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z2191 u59 59),Z3756,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1215,(R u34 (R u18 Z2557 18) 34),(R Z3944 u78 78),Z1215⟩,⟨(R u29 Z1506 29),(R (R Z2908 u104 104) u119 119),(R Z4069 u96 96),(R u29 Z1506 29)⟩⟩,⟨⟨Z515,Z1969,Z3538,Z515⟩,⟨Z963,Z2233,Z3817,Z963⟩,⟨(R Z1282 u93 93),(R (R Z2642 u119 119) u123 123),(R Z3987 u96 96),(R Z1282 u93 93)⟩,⟨(R u34 (R u1 Z1669 1) 34),(R Z2962 u123 123),Z4092,(R u34 (R u1 Z1669 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1777,Z3117,Z4114⟩,⟨(R u79 Z657 79),Z2094,Z3617,(R u79 Z657 79)⟩,⟨(R u29 Z1043 29),(R u125 Z2310 125),Z3874,(R u29 Z1043 29)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2697,Z4017,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1850 u68 68) u104 104),(R u63 Z3266 63),(R Z4132 u126 126)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z2151 98),Z3716,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1129,(R u63 Z2399 63),(R Z3927 u76 76),Z1129⟩,⟨(R (R Z1446 u76 76) u96 96),Z2762,Z4039,(R (R Z1446 u76 76) u96 96)⟩⟩,⟨⟨(R u65 Z446 65),Z1904,Z3339,Z4159⟩,⟨Z926,(R Z2196 u59 59),Z3786,Z926⟩,⟨(R (R Z1234 u72 72) u96 96),(R u98 (R u82 Z2583 82) 98),(R Z3950 u78 78),(R (R Z1234 u72 72) u96 96)⟩,⟨Z1514,Z2912,(R Z4074 u96 96),Z1514⟩⟩,⟨⟨Z522,(R (R Z2006 u104 104) u111 111),Z3561,Z522⟩,⟨Z969,(R u112 Z2254 112),Z3829,Z969⟩,⟨(R u82 Z1316 82),Z2652,Z3994,(R u82 Z1316 82)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z2977,Z4096,(R u98 (R u65 Z1695 65) 98)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
