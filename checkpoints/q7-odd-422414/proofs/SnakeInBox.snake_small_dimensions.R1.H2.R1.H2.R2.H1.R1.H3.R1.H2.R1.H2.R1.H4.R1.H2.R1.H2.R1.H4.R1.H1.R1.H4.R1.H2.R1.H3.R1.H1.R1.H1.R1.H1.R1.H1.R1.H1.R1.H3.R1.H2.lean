import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2452350 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 133050571571216) (lf 155655) (lf 155655)) (lf 1515689) (lf 132506252353737) (lf 1941613)) (node (node (lf 17043571204103) (lf 12215148598) (lf 17043571204103) (lf 17043571204103)) (lf 133603213631667) (lf 135804250415303) (lf 16712130803)) (node (node (lf 1253401) (lf 133053390143546) (lf 1253401) (lf 1253401)) (lf 846779546229620890) (lf 53332555817045) (lf 3391773)) (node (node (lf 18144022437905) (lf 15704342629) (lf 18144022437905) (lf 18144022437905)) (lf 7047094345) (lf 106993846205060452603936802) (lf 3178845))) (node (node (node (lf 4765048839) (lf 15369175064) (lf 4765048839) (lf 4765048839)) (lf 129205167022219) (lf 63228026183699) (lf 925799)) (node (node (lf 114908697043081) (lf 16107044899) (lf 114908697043081) (lf 114908697043081)) (lf 101717107957927) (lf 66526963769431) (lf 1693419987324829752)) (node (node (lf 50029859676187) (lf 639043) (lf 50029859676187) (lf 50029859676187)) (lf 139100906021037) (lf 123709890977997) (lf 3162419)) (node (node (lf 88521223381137) (lf 133056611369066) (lf 88521223381137) (lf 88521223381137)) (lf 58829979623499) (lf 57731273252903) (lf 3178861))) (node (node (node (lf 92919001391241) (lf 117658213859356) (lf 92919001391241) (lf 92919001391241)) (lf 1941677) (lf 1089990970819895442) (lf 1666395641519816786)) (node (node (lf 12013723795) (lf 1425509) (lf 12013723795) (lf 12013723795)) (lf 66524279136281) (lf 136903762043033) (lf 139104664527069)) (node (node (lf 120409073868939) (lf 15704342606) (lf 120409073868939) (lf 120409073868939)) (lf 106115490054304) (lf 8265136760400524181660) (lf 3408193)) (node (lf 1400995) (lf 6241755149) (lf 66527500755017) (lf 3375481))) (node (node (node (lf 13624254603) (lf 12885426206) (lf 13624254603) (lf 13624254603)) (lf 16174817453) (lf 16443449557) (lf 1108019114164240562)) (node (node (lf 47830836371475) (lf 15369420854) (lf 47830836371475) (lf 47830836371475)) (lf 136901614182553) (lf 122610379350227) (lf 3293443)) (node (node (lf 8117288054694580748428) (lf 15369715802) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 43435608825863) (lf 1585320401054597152) (lf 3342667)) (node (lf 100616656707719) (lf 5302214671) (lf 1925227) (lf 9663922192)))) (node (node (node (node (lf 1335431) (lf 10200793112) (lf 1335431) (lf 1335431)) (lf 15637881001) (lf 1080987069898653896) (lf 132507057873101)) (node (node (lf 9961593089371192508422) (lf 1335363) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 1089973376620322978) (lf 122609976533143) (lf 16577880295)) (node (node (lf 84628054252196339615170568) (lf 12885540928) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 102816283967642) (lf 68725718605909) (lf 3440927)) (node (node (lf 53328528793617) (lf 16241279077) (lf 53328528793617) (lf 53328528793617)) (lf 14564270279) (lf 1089999767986790562) (lf 3408225))) (node (node (node (lf 10134610055) (lf 133051108442136) (lf 10134610055) (lf 10134610055)) (lf 1417261) (lf 120410953392339) (lf 843855)) (node (node (lf 1812111379) (lf 16643981347) (lf 1812111379) (lf 1812111379)) (lf 828762948696850582) (lf 66526426882073) (lf 136905641107641)) (node (node (lf 32437673615379) (lf 1876035) (lf 32437673615379) (lf 32437673615379)) (lf 139101174472861) (lf 121510733455517) (lf 3359031)) (node (node (lf 123708011454621) (lf 136355548954736) (lf 123708011454621) (lf 123708011454621)) (lf 129207314784459) (lf 128108608643271) (lf 3285391))) (node (node (node (lf 1138699) (lf 15369207836) (lf 1138699) (lf 1138699)) (lf 11745452199) (lf 6241820755) (lf 135806129692899)) (node (node (lf 14161436819) (lf 16107552880) (lf 14161436819) (lf 14161436819)) (lf 66524816023593) (lf 136904298930377) (lf 139104597410012)) (node (node (lf 981886983751221386) (lf 16912449614) (lf 981886983751221386) (lf 981886983751221386)) (lf 811075) (lf 15101321435) (lf 3522881)) (node (lf 434221) (lf 13758980237) (lf 132506789404873) (lf 3506553))) (node (node (node (lf 11476885643) (lf 14630469662) (lf 11476885643) (lf 11476885643)) (lf 16174620817) (lf 9003002018649834406036) (lf 68727597867093)) (node (node (lf 84022336846697872777953286) (lf 133053121708086) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1116998273120665752) (lf 121510733439131) (lf 3514795)) (node (node (lf 8117414157133615890572) (lf 133055537627226) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 98531217785703672605851654) (lf 123710025179345) (lf 3277139)) (node (lf 127005875364007) (lf 53331750412365) (lf 7181459531) (lf 100065222246416)))) (node (node (node (node (lf 89070240874630) (lf 100065759117336) (lf 89070240874630) (lf 89070240874630)) (lf 102816082665643) (lf 1080987069898621072) (lf 130307900154029)) (node (node (lf 95667176464522) (lf 14630469667) (lf 95667176464522) (lf 95667176464522)) (lf 7852171315) (lf 9076770979996205891734) (lf 16577781943)) (node (node (lf 6789122479188201341064) (lf 12885729344) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35738222026781) (lf 53332555767837) (lf 3227941)) (node (node (lf 53328528777241) (lf 16912449637) (lf 53328528777241) (lf 53328528777241)) (lf 15638077641) (lf 958565) (lf 3539297))) (node (node (node (lf 13355901063) (lf 10469269532) (lf 13355901063) (lf 13355901063)) (lf 7315365933) (lf 120410819158163) (lf 7584161873)) (node (node (lf 3422773267) (lf 12215238710) (lf 3422773267) (lf 3422773267)) (lf 1107986125593821334) (lf 123709622509781) (lf 1121531562716496056)) (node (node (lf 50031738740763) (lf 16241279043) (lf 50031738740763) (lf 50031738740763)) (lf 1135012671898615964) (lf 139103322218709) (lf 3522871)) (node (node (lf 864779649611399312) (lf 138555109113976) (lf 864779649611399312) (lf 864779649611399312)) (lf 128656552321162) (lf 135805190037671) (lf 3391859))) (node (node (node (lf 1812062219) (lf 133051376877596) (lf 1812062219) (lf 1812062219)) (lf 16174669997) (lf 5973385237) (lf 134706483716275)) (node (node (lf 116558434312338) (lf 102266795671606) (lf 116558434312338) (lf 116558434312338)) (lf 106115288719513) (lf 9150593986187843240136) (lf 1139544861982818492)) (node (node (lf 85837127663781805736280076) (lf 126458199326806) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1745097) (lf 1843297) (lf 3227973)) (node (lf 1417385) (lf 15906611405) (lf 128108608430249) (lf 3375485))) (node (node (node (lf 9887797121271134789642) (lf 15704342558) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 1080969475363504272) (lf 1540279456911474710) (lf 136905641320661)) (node (node (lf 100615582834823) (lf 12482887738) (lf 100615582834823) (lf 100615582834823)) (lf 1414163272303001642) (lf 122610245001371) (lf 3457297)) (node (node (lf 1288047087694594062) (lf 15369764960) (lf 1288047087694594062) (lf 1288047087694594062)) (lf 127008023044231) (lf 123709890896033) (lf 3424599)) (node (lf 8486285992611741450374) (lf 62127843434513) (lf 130307900334283) (lf 9664315408)))) (node (node (node (node (lf 1543626759) (lf 10201186328) (lf 1543626759) (lf 1543626759)) (lf 129204227498123) (lf 63228026200147) (lf 8855504637150434525356)) (node (node (lf 10035389081661512728588) (lf 15435874339) (lf 10035389081661512728588) (lf 10035389081661512728588)) (lf 1396146674501828646) (lf 53332287348821) (lf 66528305946681)) (node (node (lf 7969822190145161576584) (lf 131954281152576) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115557187757) (lf 105180088500219139439820828) (lf 3309863)) (node (node (lf 35736342700049) (lf 133056342933606) (lf 35736342700049) (lf 35736342700049)) (lf 15638012041) (lf 2007269) (lf 3211625))) (node (node (node (lf 40134926082057) (lf 102265050841116) (lf 40134926082057) (lf 40134926082057)) (lf 11611234445) (lf 133605092909203) (lf 16175145169)) (node (node (lf 10403094675) (lf 1425486) (lf 10403094675) (lf 10403094675)) (lf 35737953558569) (lf 136904298930391) (lf 1711436585663037532)) (node (node (lf 102814874558603) (lf 15033172046) (lf 102814874558603) (lf 102814874558603)) (lf 1441187618913452064) (lf 139103322218653) (lf 3506491)) (node (lf 352291) (lf 6241787981) (lf 1044962122311188646) (lf 3539315))) (node (node (node (lf 5033385995) (lf 1335326) (lf 5033385995) (lf 5033385995)) (lf 12953444497) (lf 14832804051) (lf 1108019665061036242)) (node (node (lf 30238650343447) (lf 117659958689846) (lf 30238650343447) (lf 30238650343447)) (lf 136901614297241) (lf 1558296054712647754) (lf 3187075)) (node (node (lf 121508719763613) (lf 136353804124246) (lf 121508719763613) (lf 121508719763613)) (lf 1876181) (lf 53332287299617) (lf 3162439)) (node (lf 1368103) (lf 5436465223) (lf 136904835670185) (lf 3539325))) (node (node (node (lf 918828891648401546) (lf 16912449566) (lf 918828891648401546) (lf 918828891648401546)) (lf 63225878470707) (lf 119311441748167) (lf 1135043461982863588)) (node (node (lf 118209782145159) (lf 15369453626) (lf 118209782145159) (lf 118209782145159)) (lf 103916399648939) (lf 999920078253801626) (lf 3277079)) (node (node (lf 18144022470681) (lf 136354475212896) (lf 18144022470681) (lf 18144022470681)) (lf 5436416071) (lf 1013431976446263456) (lf 3391835)) (node (lf 1384615) (lf 62128917192721) (lf 129758144512170) (lf 15369109520))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 136349106503696) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1384585) (lf 123709085524113) (lf 68727060930667)) (node (node (lf 43432789811215) (lf 12483584058) (lf 43432789811215) (lf 43432789811215)) (lf 133602945163411) (lf 119311441649815) (lf 16712130791)) (node (node (lf 31338296188951) (lf 136351925076026) (lf 31338296188951) (lf 31338296188951)) (lf 103366643826858) (lf 53332555817037) (lf 3490077)) (node (node (lf 35736342749209) (lf 15705350250) (lf 35736342749209) (lf 35736342749209)) (lf 5436416009) (lf 133606435250403) (lf 3244381))) (node (node (node (lf 9597689991) (lf 126454038577176) (lf 9597689991) (lf 9597689991)) (lf 6862972516324592599178) (lf 102157552558725185994768402) (lf 925775)) (node (node (lf 7674566190327676371080) (lf 16107462768) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 101717107957911) (lf 53332287348761) (lf 136905775456473)) (node (node (lf 50029725442067) (lf 14362001475) (lf 50029725442067) (lf 50029725442067)) (lf 139100906021021) (lf 139103322218715) (lf 3277107)) (node (node (lf 106113677893785) (lf 136355146301546) (lf 106113677893785) (lf 106113677893785)) (lf 58829979639883) (lf 6913024071) (lf 3244397))) (node (node (node (lf 110511187435657) (lf 119857237147676) (lf 110511187435657) (lf 110511187435657)) (lf 12684992653) (lf 1089990970954113170) (lf 1666395641519816754)) (node (node (lf 14161207443) (lf 1876142) (lf 14161207443) (lf 14161207443)) (lf 35737953542169) (lf 136904298930389) (lf 139104664527037)) (node (node (lf 981870491076804746) (lf 16107044942) (lf 981870491076804746) (lf 981870491076804746)) (lf 581699) (lf 9298167940976811344028) (lf 3440961)) (node (lf 1466531) (lf 14027432139) (lf 66527500754985) (lf 3408249))) (node (node (node (lf 10403045515) (lf 548894) (lf 10403045515) (lf 10403045515)) (lf 16174653585) (lf 16443482325) (lf 2007157)) (node (node (lf 30238650327047) (lf 126456051843126) (lf 30238650327047) (lf 30238650327047)) (lf 864792845495894168) (lf 122610379350219) (lf 3326211)) (node (node (lf 8117414157133615939732) (lf 126458467762266) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 56630687899719) (lf 123710025212121) (lf 3359055)) (node (lf 127005875314855) (lf 5302181903) (lf 7315742795) (lf 9663963152)))) (node (node (node (node (lf 1204363) (lf 10200834072) (lf 1204363) (lf 1204363)) (lf 15637749897) (lf 1008921229187940496) (lf 132507057873069)) (node (node (lf 96216999387275) (lf 639011) (lf 96216999387275) (lf 96216999387275)) (lf 1089971177395601554) (lf 9076798002144061571270) (lf 16577880279)) (node (node (lf 84628054252200188107210760) (lf 117660629778496) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1548349) (lf 68725718605901) (lf 3490079)) (node (node (lf 53330676293663) (lf 16242221170) (lf 53330676293663) (lf 53330676293663)) (lf 15638012103) (lf 827491) (lf 3440993))) (node (node (node (lf 11208351879) (lf 136349643374616) (lf 11208351879) (lf 11208351879)) (lf 4094009387) (lf 133605092925651) (lf 1648379043383132238)) (node (node (lf 1812127763) (lf 16644333688) (lf 1812127763) (lf 1812127763)) (lf 1107986675685277862) (lf 66526963769429) (lf 1121531563521933528)) (node (node (lf 50029859659795) (lf 15435874371) (lf 50029859659795) (lf 50029859659795)) (lf 139100905906333) (lf 139103053766861) (lf 3408183)) (node (node (lf 123705863905425) (lf 138554572243056) (lf 123705863905425) (lf 123705863905425)) (lf 129206375243915) (lf 128108608643239) (lf 3309935))) (node (node (node (lf 1006739467) (lf 126454307012636) (lf 1006739467) (lf 1006739467)) (lf 96218677297294) (lf 7852433491) (lf 135806129692883)) (node (node (lf 10182981059645553156114) (lf 16241770610) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 66524816023577) (lf 123709622395033) (lf 139104597409980)) (node (node (lf 1286173) (lf 119861129461846) (lf 1286173) (lf 1286173)) (lf 630857) (lf 15101321431) (lf 3547567)) (node (lf 10773348927599370633250) (lf 14832771277) (lf 132506789404841) (lf 3539321))) (node (node (node (lf 13624369291) (lf 15033171998) (lf 13624369291) (lf 13624369291)) (lf 16174817425) (lf 1761367) (lf 112434528969722038816768052)) (node (node (lf 84023517546404981246148614) (lf 136351656640566) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 1531963) (lf 121510733373595) (lf 3547567)) (node (node (lf 17044242358287) (lf 136354072559706) (lf 17044242358287) (lf 17044242358287)) (lf 127008023060679) (lf 123710025179297) (lf 3342675)) (node (lf 127005338427527) (lf 53331750412361) (lf 7181459499) (lf 102264245534736)))) (node (node (node (node (lf 1006706695) (lf 102264782405656) (lf 1006706695) (lf 1006706695)) (lf 129204361732267) (lf 1728595) (lf 139104396091597)) (node (node (lf 95667176464518) (lf 14631067738) (lf 95667176464518) (lf 95667176464518)) (lf 4094107701) (lf 9076798002144061472918) (lf 16577650871)) (node (node (lf 7969714099905612644488) (lf 15369502784) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 68723839311931) (lf 68725987057741) (lf 3309861)) (node (node (lf 35736342732817) (lf 16913309820) (lf 35736342732817) (lf 35736342732817)) (lf 14027399305) (lf 1876195) (lf 3162467))) (node (node (node (lf 13356032135) (lf 10940022812) (lf 13356032135) (lf 13356032135)) (lf 7315234829) (lf 133604958691475) (lf 132507057856721)) (node (node (lf 5570256915) (lf 12483674170) (lf 5570256915) (lf 5570256915)) (lf 1515577) (lf 136903762043093) (lf 1121530463204868280)) (node (node (lf 85232590957988797898440714) (lf 16643981379) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 1581121) (lf 123709890928797) (lf 3359035)) (node (lf 1008911880453062800) (lf 1679437) (lf 127008828350631) (lf 3424627))) (node (node (node (lf 2885804043) (lf 136349911810076) (lf 2885804043) (lf 2885804043)) (lf 12953444521) (lf 6241820693) (lf 134706483585203)) (node (node (lf 116558702747794) (lf 105565330604086) (lf 116558702747794) (lf 116558702747794)) (lf 136902151184567) (lf 8265118743802991411352) (lf 2023647)) (node (node (lf 103914654638235) (lf 128657222615126) (lf 103914654638235) (lf 103914654638235)) (lf 1876169) (lf 53332555800657) (lf 3260741)) (node (lf 1876137) (lf 15906480269) (lf 136905372803273) (lf 3391869))) (node (node (node (lf 95118293049483) (lf 16107044894) (lf 95118293049483) (lf 95118293049483)) (lf 1080969475229286544) (lf 1540279456911376406) (lf 139104664576213)) (node (node (lf 118207768879239) (lf 117660227125306) (lf 118207768879239) (lf 118207768879239)) (lf 1414163272303001626) (lf 120410684874907) (lf 3522833)) (node (node (lf 1288047087694561294) (lf 126458870415456) (lf 1288047087694561294) (lf 1288047087694561294)) (lf 117661167575174) (lf 1013431976714764496) (lf 3490135)) (node (lf 1384489) (lf 53331750395921) (lf 130307900334251) (lf 119856431841296)))) (node (node (node (node (lf 2617368583) (lf 117657945423896) (lf 2617368583) (lf 2617368583)) (lf 102816082649227) (lf 63228026216531) (lf 9298226494919463764140)) (node (node (lf 10035389081661512728584) (lf 15436374118) (lf 10035389081661512728584) (lf 10035389081661512728584)) (lf 1396146674501828630) (lf 66526426882133) (lf 1693419988130267224)) (node (node (lf 7969822190145161560200) (lf 133053792796736) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115557187741) (lf 105181121517887267174711324) (lf 3326247)) (node (node (lf 53328528744465) (lf 136354877866086) (lf 53328528744465) (lf 53328528744465)) (lf 8560262142083443769480) (lf 1892455) (lf 3228009))) (node (node (node (lf 84122371432583) (lf 105563585773596) (lf 84122371432583) (lf 84122371432583)) (lf 15906218155) (lf 133605361344659) (lf 132506990739664)) (node (node (lf 12013707411) (lf 14362722390) (lf 12013707411) (lf 12013707411)) (lf 35737953558553) (lf 123709622509721) (lf 1711436585663037500)) (node (node (lf 120407060603019) (lf 827470) (lf 120407060603019) (lf 120407060603019)) (lf 175926223011872) (lf 139103053717661) (lf 3522875)) (node (lf 417827) (lf 7315529805) (lf 1108013067185733798) (lf 3309941))) (node (node (node (lf 5033517067) (lf 1425438) (lf 5033517067) (lf 5033517067)) (lf 16174817455) (lf 16443416787) (lf 1108019665061036210)) (node (node (lf 47830836387863) (lf 119858981978166) (lf 47830836387863) (lf 47830836387863)) (lf 106115288604825) (lf 1558296054712647706) (lf 3195139)) (node (node (lf 121506572181645) (lf 138552827412566) (lf 121506572181645) (lf 121506572181645)) (lf 125358554317000) (lf 1585320401323098192) (lf 3211591)) (node (lf 10847144904496058220550) (lf 44535523106831) (lf 8855486620552901755048) (lf 3383707))) (node (node (node (lf 918828892453707914) (lf 1425443) (lf 918828892453707914) (lf 918828892453707914)) (lf 92484965266054652776169490) (lf 135804250415315) (lf 1117027414004498644)) (node (node (lf 819738705199775878) (lf 126456320278586) (lf 819738705199775878) (lf 819738705199775878)) (lf 103916399648923) (lf 990912328639266970) (lf 3490073)) (node (node (lf 18144022470673) (lf 138553498501216) (lf 18144022470673) (lf 18144022470673)) (lf 5973286983) (lf 1013430876934635680) (lf 3440987)) (node (lf 12416524455) (lf 132506252353741) (lf 129758144315562) (lf 126453501706256))))) (node (node (node (node (node (lf 1138823) (lf 138548129792016) (lf 1138823) (lf 1138823)) (lf 1908905) (lf 132505178546321) (lf 110016382146554406048989228)) (node (node (lf 43432789794827) (lf 12885426211) (lf 43432789794827) (lf 43432789794827)) (lf 133603213598867) (lf 122609976631495) (lf 16712130775)) (node (node (lf 48932092911641) (lf 138550948364346) (lf 48932092911641) (lf 48932092911641)) (lf 103366643826842) (lf 68725987057755) (lf 3359007)) (node (node (lf 53328528793625) (lf 16107044965) (lf 53328528793625) (lf 53328528793625)) (lf 7047159881) (lf 1053968771944571042) (lf 3318163))) (node (node (node (lf 11208302727) (lf 128653061865496) (lf 11208302727) (lf 11208302727)) (lf 8633859947400709554314) (lf 102158438002440724053245970) (lf 876647)) (node (node (lf 1204243) (lf 16241279011) (lf 1204243) (lf 1204243)) (lf 135802102669491) (lf 66526426882121) (lf 136905641238745)) (node (node (lf 50029725442059) (lf 14630469699) (lf 50029725442059) (lf 50029725442059)) (lf 106115557073053) (lf 123709890977949) (lf 3309875)) (node (node (lf 123705863938201) (lf 138554169589866) (lf 123705863938201) (lf 123705863938201)) (lf 50033081278475) (lf 6912794663) (lf 3309933))) (node (node (node (lf 110512261243017) (lf 123155772080156) (lf 110512261243017) (lf 110512261243017)) (lf 15906349229) (lf 1744981) (lf 1666395641519685682)) (node (node (lf 12013756563) (lf 15436464230) (lf 12013756563) (lf 12013756563)) (lf 66524816023605) (lf 123709622493337) (lf 139104664395965)) (node (node (lf 981886983818403986) (lf 16241279054) (lf 981886983818403986) (lf 981886983818403986)) (lf 614467) (lf 9298167940976811278492) (lf 3473729)) (node (lf 1859747) (lf 14832738507) (lf 108807456308923179341512744) (lf 3424633))) (node (node (node (lf 11476787339) (lf 639006) (lf 11476787339) (lf 11476787339)) (lf 12953395345) (lf 14832803989) (lf 68727597867123)) (node (node (lf 47830836371463) (lf 128655075131446) (lf 47830836371463) (lf 47830836371463)) (lf 1116998273120780456) (lf 122610379350171) (lf 3350935)) (node (node (lf 8117414157133615939724) (lf 128657491050586) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 56630687948871) (lf 123710025212113) (lf 3457359)) (node (lf 127004935774343) (lf 12322785372643846045710) (lf 7315742763) (lf 10939924496)))) (node (node (node (node (lf 1335435) (lf 10939990040) (lf 1335435) (lf 1335435)) (lf 1400875) (lf 1080978823225868432) (lf 139104127639757)) (node (node (lf 96216999387271) (lf 1335374) (lf 96216999387271) (lf 96216999387271)) (lf 1089973376418857106) (lf 8191327264458147414166) (lf 16577880247)) (node (node (lf 119307280507029) (lf 119859653066816) (lf 119307280507029) (lf 119307280507029)) (lf 35738222026805) (lf 68725718605853) (lf 3522847)) (node (node (lf 18143888220177) (lf 16643981413) (lf 18143888220177) (lf 18143888220177)) (lf 13490512009) (lf 860261) (lf 3490145))) (node (node (node (lf 13355835527) (lf 138548666662936) (lf 13355835527) (lf 13355835527)) (lf 3020251149) (lf 118211795902611) (lf 1974385)) (node (node (lf 3422740499) (lf 16912449571) (lf 3422740499) (lf 3422740499)) (lf 1107986675685277846) (lf 66526963769417) (lf 1121531563521933496)) (node (node (lf 32437673615371) (lf 15704342595) (lf 32437673615371) (lf 32437673615371)) (lf 864795044787617948) (lf 121510733389981) (lf 3424567)) (node (node (lf 123708011454617) (lf 136355683172466) (lf 123708011454617) (lf 123708011454617)) (lf 129207314768011) (lf 135805324288199) (lf 3482023))) (node (node (node (lf 1812045835) (lf 128653330300956) (lf 1812045835) (lf 1812045835)) (lf 12953444525) (lf 6241853525) (lf 135806129692851)) (node (node (lf 86321931657363) (lf 16644423800) (lf 86321931657363) (lf 86321931657363)) (lf 66524279021593) (lf 136904298930329) (lf 139104597278908)) (node (node (lf 51129237069845) (lf 123159664394326) (lf 51129237069845) (lf 51129237069845)) (lf 11953940565911115726914) (lf 14967070935) (lf 3178821)) (node (lf 1384611) (lf 15906513101) (lf 136904835915977) (lf 3187075))) (node (node (node (lf 13624500363) (lf 1875998) (lf 13624500363) (lf 13624500363)) (lf 864786797510852752) (lf 48934106488855) (lf 112434676543674628493180980)) (node (node (lf 100615582834835) (lf 138550679928886) (lf 100615582834835) (lf 100615582834835)) (lf 33539064487979) (lf 122610245066955) (lf 3178765)) (node (node (lf 10551681742394114621454) (lf 138553095848026) (lf 10551681742394114621454) (lf 10551681742394114621454)) (lf 118210990497927) (lf 123710025113761) (lf 3359063)) (node (lf 127005875298439) (lf 62128917192783) (lf 7181262891) (lf 105562780467216)))) (node (node (node (node (lf 2617319431) (lf 105563317338136) (lf 2617319431) (lf 2617319431)) (lf 102815948431499) (lf 50033618231379) (lf 139104396091565)) (node (node (lf 95667109314694) (lf 15033720928) (lf 95667109314694) (lf 95667109314694)) (lf 1499191) (lf 9076798001593970114710) (lf 9150697582724241866934)) (node (node (lf 7969822190145161576596) (lf 126456722931776) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 68723570860061) (lf 53332555702301) (lf 3326245)) (node (node (lf 53328528777233) (lf 128658296356966) (lf 53328528777233) (lf 53328528777233)) (lf 15638143177) (lf 1908965) (lf 3260771))) (node (node (node (lf 13745036271623) (lf 11678220316) (lf 13745036271623) (lf 13745036271623)) (lf 1417387) (lf 133605361377491) (lf 16175177961)) (node (node (lf 5570453523) (lf 12886327360) (lf 5570453523) (lf 5570453523)) (lf 35737953558581) (lf 119311441764505) (lf 2072701)) (node (node (lf 102814874558611) (lf 14362001486) (lf 102814874558611) (lf 102814874558611)) (lf 35738222010401) (lf 139103322218701) (lf 3391803)) (node (lf 1008911880453030032) (lf 6241755211) (lf 1108013067185963206) (lf 3473779))) (node (node (node (lf 5033287691) (lf 138548935098396) (lf 5033287691) (lf 5033287691)) (lf 11745435793) (lf 7852433429) (lf 135805995344051)) (node (node (lf 1237015) (lf 12214362166) (lf 1237015) (lf 1237015)) (lf 101717107875993) (lf 9150593986187708924056) (lf 2015454)) (node (node (lf 121506840682651) (lf 131955757547606) (lf 121506840682651) (lf 121506840682651)) (lf 1745101) (lf 53332555800609) (lf 3293509)) (node (lf 1876141) (lf 8707854109071898132620) (lf 136905372803241) (lf 3416479))) (node (node (node (lf 95118293082253) (lf 16241279006) (lf 95118293082253) (lf 95118293082253)) (lf 1466419) (lf 1540278906820018198) (lf 139104933028053)) (node (node (lf 118209782161559) (lf 119859250413626) (lf 118209782161559) (lf 118209782161559)) (lf 1414163272302936090) (lf 999920078253867210) (lf 3227925)) (node (node (lf 1288046537603203086) (lf 128657893703776) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 126457260597382) (lf 1013431976714764448) (lf 3539287)) (node (lf 3825541159) (lf 62128917192777) (lf 130307900137643) (lf 123154966773776)))) (node (node (node (node (lf 4764852231) (lf 119856968712216) (lf 4764852231) (lf 4764852231)) (lf 129205167055019) (lf 50033618214931) (lf 9298240007367613317292)) (node (node (lf 114908697059465) (lf 15704342563) (lf 114908697059465) (lf 114908697059465)) (lf 1396146674501730326) (lf 48934106603545) (lf 1693419988130267192)) (node (node (lf 1269787) (lf 136352327729216) (lf 1269787) (lf 1269787)) (lf 139101174472891) (lf 105181121531399715324264476) (lf 3244331)) (node (node (lf 53330676293657) (lf 138553901154406) (lf 53330676293657) (lf 53330676293657)) (lf 1663051) (lf 7047274567) (lf 3309929))) (node (node (node (lf 92919001325703) (lf 10469531676) (lf 92919001325703) (lf 92919001325703)) (lf 1548461) (lf 981902380739747986) (lf 1990771)) (node (node (lf 14161191059) (lf 14631157850) (lf 14161191059) (lf 14161191059)) (lf 66524816023607) (lf 136903762043081) (lf 1711436585662906428)) (node (node (lf 120409073885339) (lf 1876046) (lf 120409073885339) (lf 120409073885339)) (lf 175926222979104) (lf 139103053652125) (lf 3350935)) (node (lf 811043) (lf 5436448781) (lf 1108012517094375590) (lf 3342709))) (node (node (node (lf 10403029131) (lf 12214255646) (lf 10403029131) (lf 10403029131)) (lf 16174669969) (lf 14295916693) (lf 1108019665060905138)) (node (node (lf 47832447000599) (lf 123157516910646) (lf 47832447000599) (lf 47832447000599)) (lf 136902151184553) (lf 1558296054712582170) (lf 3227907)) (node (node (lf 121508719730837) (lf 123159932829786) (lf 121508719730837) (lf 121508719730837)) (lf 1630279) (lf 1585320401323098144) (lf 3342663)) (node (lf 100617059377319) (lf 5436465167) (lf 9150634525732254580904) (lf 83572547584016))) (node (node (node (lf 1171471) (lf 1425571) (lf 1171471) (lf 1171471)) (lf 92487031301390908245950482) (lf 119311441748119) (lf 1135041812513980628)) (node (node (lf 963853893275631750) (lf 128655343566906) (lf 963853893275631750) (lf 963853893275631750)) (lf 103916399583387) (lf 999919527894007962) (lf 3522841)) (node (node (lf 35736342749213) (lf 15435874405) (lf 35736342749213) (lf 35736342749213)) (lf 4899528713) (lf 1859683) (lf 3490139)) (node (lf 11342766217) (lf 123709085556881) (lf 1062978719843958954) (lf 128652524994576))))) (node (node (node (node (node (lf 1204359) (lf 85772107743256) (lf 1204359) (lf 1204359)) (lf 12416524425) (lf 132506252353681) (lf 139104396091627)) (node (node (lf 43432789794823) (lf 12886237248) (lf 43432789794823) (lf 43432789794823)) (lf 837769598262853778) (lf 122609976631447) (lf 16712130743)) (node (node (lf 84628054252200188107210772) (lf 12885450816) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 103366643761306) (lf 53332555816989) (lf 3408159)) (node (node (lf 35736342749201) (lf 16108003440) (lf 35736342749201) (lf 35736342749201)) (lf 14027399367) (lf 1089997568963535010) (lf 3375457))) (node (node (node (lf 13355786375) (lf 131951596797976) (lf 13355786375) (lf 13355786375)) (lf 8633913990596238000266) (lf 102158438020455122562727954) (lf 876623)) (node (node (lf 1543675923) (lf 16241680498) (lf 1543675923) (lf 1543675923)) (lf 100617327796375) (lf 48934106505241) (lf 136905641238713)) (node (node (lf 50031738724379) (lf 15033172035) (lf 50031738724379) (lf 50031738724379)) (lf 139101174472877) (lf 139103053766869) (lf 3326259)) (node (node (lf 123705863938193) (lf 133057014022256) (lf 123705863938193) (lf 123705863938193)) (lf 99740291179273090748661770) (lf 135805324288227) (lf 3342701))) (node (node (node (lf 900812294115631238) (lf 10469810204) (lf 900812294115631238) (lf 900812294115631238)) (lf 15906218125) (lf 5973385299) (lf 1666395090623021106)) (node (node (lf 14161240211) (lf 15704899690) (lf 14161240211) (lf 14161240211)) (lf 35737953443865) (lf 136903762026649) (lf 139104127525053)) (node (node (lf 981886983818403978) (lf 16643981390) (lf 981886983818403978) (lf 981886983818403978)) (lf 680003) (lf 9298154428528259072156) (lf 3506497)) (node (lf 368675) (lf 15906480331) (lf 136905372803303) (lf 3449251))) (node (node (node (lf 13624270987) (lf 14362001438) (lf 13624270987) (lf 13624270987)) (lf 16174817449) (lf 16443416725) (lf 68727329415253)) (node (node (lf 47832447049751) (lf 131953610063926) (lf 47832447049751) (lf 47832447049751)) (lf 1116994424628641944) (lf 121510733439179) (lf 3449251)) (node (node (lf 8117414155484147122316) (lf 131956025983066) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 47834057990151) (lf 123710025212065) (lf 3162451)) (node (lf 100617059360903) (lf 1712209) (lf 59930565173323) (lf 11678122000)))) (node (node (node (node (lf 1335443) (lf 11678187544) (lf 1335443) (lf 1335443)) (lf 10994736873683535806474) (lf 1080987069898653840) (lf 139104127639725)) (node (node (lf 79174434898054) (lf 14362632278) (lf 79174434898054) (lf 79174434898054)) (lf 4094074931) (lf 9076798002144061571222) (lf 16577781975)) (node (node (lf 119309428007061) (lf 123158187999296) (lf 119309428007061) (lf 119309428007061)) (lf 35738222026797) (lf 68725987057749) (lf 3195173)) (node (node (lf 35736342732825) (lf 16644874360) (lf 35736342732825) (lf 35736342732825)) (lf 14564335817) (lf 893029) (lf 3514795))) (node (node (node (lf 11208417415) (lf 10469228572) (lf 11208417415) (lf 11208417415)) (lf 7315234859) (lf 133605361361107) (lf 7584194665)) (node (node (lf 5570224147) (lf 16912769148) (lf 5570224147) (lf 5570224147)) (lf 1107986675685179542) (lf 66526963769369) (lf 1121531563521802424)) (node (node (lf 50029859659787) (lf 16107044931) (lf 50029859659787) (lf 50029859659787)) (lf 1135012671898730668) (lf 139103053766813) (lf 3506487)) (node (node (lf 123708011454609) (lf 138554706460786) (lf 123708011454609) (lf 123708011454609)) (lf 119860459298954) (lf 135805190037703) (lf 3359091))) (node (node (node (lf 2885787659) (lf 131951865233436) (lf 2885787659) (lf 2885787659)) (lf 11745468561) (lf 7852466261) (lf 134706483716307)) (node (node (lf 117108525703317) (lf 16912859260) (lf 117108525703317) (lf 117108525703317)) (lf 106115288719529) (lf 136903761928345) (lf 139104060407996)) (node (node (lf 85837127663781805736280084) (lf 15369683030) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1679561) (lf 123160269373654) (lf 3195205)) (node (lf 1417379) (lf 14027432077) (lf 136904835915945) (lf 3219847))) (node (node (node (lf 42333143965709) (lf 15435874334) (lf 42333143965709) (lf 42333143965709)) (lf 1080969475363537040) (lf 1540279456911474758) (lf 139104933028083)) (node (node (lf 118207768879251) (lf 105565599039546) (lf 118207768879251) (lf 118207768879251)) (lf 33539064487963) (lf 122610245066907) (lf 3244303)) (node (node (lf 1288047087694594070) (lf 15033213024) (lf 1288047087694594070) (lf 1288047087694594070)) (lf 127007083520135) (lf 123709890961617) (lf 3408215)) (node (lf 6715398561535624495238) (lf 53331750412305) (lf 58830516477995) (lf 9664225296)))) (node (node (node (node (lf 4764803079) (lf 10201096216) (lf 4764803079) (lf 4764803079)) (lf 129205167038635) (lf 63227757764691) (lf 139104127393965)) (node (node (lf 1187857) (lf 1876003) (lf 1187857) (lf 1187857)) (lf 31339772796951) (lf 1777753) (lf 2039929)) (node (node (lf 7969822186296669536392) (lf 128655746220096) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 68723839311901) (lf 68725987057693) (lf 3211559)) (node (node (lf 53330676293661) (lf 131956831289446) (lf 53330676293661) (lf 53330676293661)) (lf 14564270217) (lf 1941733) (lf 3309923))) (node (node (node (lf 40133852274697) (lf 100066027552796) (lf 40133852274697) (lf 40133852274697)) (lf 12684992683) (lf 120410953375891) (lf 16175177937)) (node (node (lf 10134659219) (lf 1425475) (lf 10134659219) (lf 10134659219)) (lf 66524279136309) (lf 123709622509769) (lf 68727329235005)) (node (node (lf 120407060603027) (lf 14630469710) (lf 120407060603027) (lf 120407060603027)) (lf 175926223011896) (lf 123709890863261) (lf 3440955)) (node (lf 319523) (lf 7315497035) (lf 1108013067185963174) (lf 3506547))) (node (node (node (lf 2885902347) (lf 286750) (lf 2885902347) (lf 2885902347)) (lf 16174669993) (lf 14564368595) (lf 133605898215603)) (node (node (lf 17044108140563) (lf 12214452278) (lf 17044108140563) (lf 17044108140563)) (lf 136901614297257) (lf 1794139) (lf 3162371)) (node (node (lf 103914386186389) (lf 133055269191766) (lf 103914386186389) (lf 103914386186389)) (lf 1876173) (lf 53332555735073) (lf 3342661)) (node (lf 125355869667490) (lf 5436465227) (lf 132506789159081) (lf 3441021))) (node (node (node (lf 112710479126669) (lf 16643981342) (lf 112710479126669) (lf 112710479126669)) (lf 63225878454323) (lf 122610110882003) (lf 9298276040563618513108)) (node (node (lf 118209782145171) (lf 123157785346106) (lf 118209782145171) (lf 118209782145171)) (lf 1414162721943142426) (lf 999920078253867162) (lf 3211543)) (node (node (lf 1318945) (lf 131956428636256) (lf 1318945) (lf 1318945)) (lf 1646665) (lf 1013431976714698912) (lf 3359067)) (node (lf 7046897705) (lf 53331750363153) (lf 129758144512202) (lf 9664503824)))) (node (node (node (node (lf 4764917767) (lf 123155503644696) (lf 4764917767) (lf 4764917767)) (lf 129204361715851) (lf 63227757748243) (lf 925803)) (node (node (lf 14026940559) (lf 15704809578) (lf 14026940559) (lf 14026940559)) (lf 1396146124410372118) (lf 53332287348809) (lf 1693419988130136120)) (node (node (lf 32437673631771) (lf 138551351017536) (lf 32437673631771) (lf 32437673631771)) (lf 103916399599773) (lf 123709890978005) (lf 3326251)) (node (node (lf 53330676293649) (lf 131957099724906) (lf 53330676293649) (lf 53330676293649)) (lf 50033081294923) (lf 7047274535) (lf 3342697))) (node (node (node (lf 110511187370119) (lf 10469621788) (lf 110511187370119) (lf 110511187370119)) (lf 1417357) (lf 1089988771796639890) (lf 64329148424243)) (node (node (lf 10403111059) (lf 15033811040) (lf 10403111059) (lf 10403111059)) (lf 66524279136297) (lf 119311441666201) (lf 1711436585126035516)) (node (node (lf 120409073868947) (lf 15435874382) (lf 120409073868947) (lf 120409073868947)) (lf 12953526433) (lf 9298167940976811344076) (lf 3375425)) (node (lf 1368227) (lf 7315628109) (lf 1908841) (lf 3252619))) (node (node (node (lf 11476770955) (lf 12482723870) (lf 11476770955) (lf 11476770955)) (lf 12953428113) (lf 14832836821) (lf 1099011914909499570)) (node (node (lf 30238650327059) (lf 12214640694) (lf 30238650327059) (lf 30238650327059)) (lf 136902151184537) (lf 1558295504352788506) (lf 3260675)) (node (node (lf 6936696433977169445004) (lf 14630559834) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 47834058006599) (lf 1585320401323032608) (lf 3162443)) (node (lf 127005338443943) (lf 5302214727) (lf 9150666052578913616040) (lf 85771570872336))) (node (node (node (lf 17043571204107) (lf 12214255651) (lf 17043571204107) (lf 17043571204107)) (lf 102816619585683) (lf 122610110881991) (lf 1135043461982748884)) (node (node (lf 963870385950048390) (lf 131953878499386) (lf 963870385950048390) (lf 963870385950048390)) (lf 102816351084699) (lf 1810525) (lf 3244315)) (node (node (lf 53328528793629) (lf 15436914790) (lf 53328528793629) (lf 53328528793629)) (lf 5973352521) (lf 63229100089443) (lf 3539291)) (node (lf 15637749927) (lf 132505178579089) (lf 129207784521898) (lf 131951059927056))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26ce3108623127d 0x23224dac38f06b5 0x1c124dbc8c50c42 0x26e639f87058fb6) (w 0x12bc41149bb82de 0x26fe3ed873e937b 0x5ba4e0c9b90675 0x1bac3a449c38262)) (q (w 0x25ca4e2c33d0e93 0x1d1a4dec99b137a 0x271e385833d0dd2 0x1f124e4c11d0609) (w 0x27363a189cb8f8e 0x13524e7c33d0d3a 0x160c2da49d1871e 0x275625f835a93a7))) (q (q (w 0x1f144ebc7c70f15 0x1a7c4ecc5610f8b 0x27760c5856093b7 0x5cc4efc7050f0d) (w 0x278e3ed87c093c3 0x1c4a399c7db0e65 0xd340e587550f0a 0x279e0cf856093cb)) (q (w 0x1a7c4f4c9cd0679 0x278e4f1872893d7 0x177a4f6c2b30559 0xf0c4da49ef83fe) (w 0x27ce37487c893e3 0x92a386c6eb0e19 0x47418349f5843a 0x27e6140830293ef)))) (q (q (q (w 0x27ee4b38507109d 0x213a4fec0e71385 0x87442f49ff8622 0x18944cb4a0190b6) (w 0x4c40b84a038c3e 0x62c0c387f4940b 0x70c1428010940f 0x1c863e687209413)) (q (w 0xcda505c2bd0531 0xc2c4e44a0d8626 0x61406c81729393 0x2846399873e941f) (w 0xc4c19c8a1385e2 0x148c48f4a158316 0x18ea50bc90d121e 0x1efc37a4a198c0e))) (q (q (w 0x15dc22b89f08deb 0x152427c84f70aea 0x1e0c3df87509437 0x146628c8a1d869a) (w 0x197250fc1e90b6d 0x1a4c36a4a218cde 0x289630385f69447 0xcec513c9b902e5)) (q (w 0x1f4c3ea87889453 0x28b634786d49457 0x1e32517c88f0021 0x28c63a3878d8f1e) (w 0x1eb43b24a338abe 0xb7c26686b28ecb 0x28d62ca8599131e 0x1cb251bc4010af1))))) (q (q (q (q (w 0x277c2af46e78dce 0x1f4c3ea87408e5b 0x4251dc33b1473 0x1dda51ec1370276) (w 0x29063c38a3f8fb6 0x1cd2521c6e90e71 0x291638387358faa 0x23d2521ca430ef9)) (q (w 0x4251ec883147a 0x4d409c88939126 0x1f4251eca3d027a 0x22bc0084a47947e) (w 0x221e44380109493 0x4244ac8950021 0x14c41ad48839106 0x9043674a4b8a6a))) (q (q (w 0x2752527c327149b 0x1a2c24549d5896a 0x28c419d4a51886a 0x51c005814494a7) (w 0x51e3ed8728828b 0x1a7a394c9e30539 0x273434f49f393e6 0x295e0a3873e94ab)) (q (w 0xbca52cc6930559 0x1ba43974a5b84ea 0x297e385829d14bb 0x29862cb85990d91) (w 0x1c24531c7c70ee1 0x1db2533c47314cb 0x29a63e0876d8fb6 0x42535c6e70e11)))) (q (q (q (w 0x27cc3b948819102 0x29b60f482b093e7 0x23aa537c52b06b5 0x29c646e88d90942) (w 0x1f4a539c76d0f0d 0x1ba43854a758faa 0x243c15e89788dd3 0x299c0b6470b91ba)) (q (w 0x253c44781d682db 0x29de3a6834c911f 0x29e62cb85990d95 0x22be4c988af03ad) (w 0x29ee439862310c9 0x246453ec6231211 0x72c372871494ff 0x1c5634686d48dcb))) (q (q (w 0x44540c0630495 0xc1c18180c50542 0x19bc3574a838422 0x2a1e2a586d4950b) (w 0xc0a544c5990cb5 0x123a545c30500d2 0x70c1584a8d886e 0x8742fd4a8f837e)) (q (w 0x2a4e337865a9523 0x1d8a54ac5830bf1 0x1f543bc47638fb6 0x136a54cc76f152f) (w 0x19bc3554a9b8836 0x171c4644a9d8d02 0x5740694a9f918a 0x299c0b9415d88ca)))))) (q (q (q (q (q (w 0x2a8e42d88bb1543 0x21c20aec0b702b9 0x16ea552c8730c3e 0x7a41254aa783d2) (w 0x21bc31488649553 0x219431388709557 0xc4c1888854955b 0x23ec188884a955f)) (q (w 0x214418889009563 0x20d418b88ce9567 0x213418b89a4956b 0x2ae64e38172956f) (w 0x2aee55585c714f5 0x2a0610d8a81060d 0x4255ec87d0021 0x2452547c693151e))) (q (q (w 0x2b064848abf8c52 0x2b0e49a862912a1 0x1962446c88d0021 0x123a562c5930b32) (w 0x7c2216c4b5085a 0x18844cf41f1837e 0x47c4254ac78c4a 0x1ab2564c8fb10de)) (q (w 0x231a565c5950b32 0x1622566c8c90c3e 0x2332567c06b0bf6 0x17ea568c8bb0942) (w 0x1872569c237048a 0x1eca56ac597079a 0x1f1e39b87b38f8e 0x1cfc3d7c7db0f5d)))) (q (q (q (w 0x2b660e882e495af 0x13dc27e83c50761 0x2b76100826c95b7 0x2b7e35e8a390671) (w 0x1caa570ca390d79 0x2b963d88ae38faa 0xe6a573c2750605 0x165c30d4ae98412)) (q (w 0xce450882f295d7 0x2bbe3e686d695db 0x1ec2578c66510ed 0x1ebc3e047b18faa) (w 0x2bd6572829e95e7 0x256257bc397008d 0x254257cc99b0d1e 0x2be657c86830d0a))) (q (q (w 0x2bee4d182bd122d 0xa578caf110f1 0x191236bc6d90dae 0x278c35046d98cca) (w 0x8d411349e3853a 0x70412542278496 0x89e1138afd837e 0x2bfe15d82bd1055)) (q (w 0x22d2580ca1105e9 0x1cea581c8b1057a 0x199435e46eb8dd6 0x24d434289468e77) (w 0x7142c98586960b 0x2c2639987d0960f 0x2c2e034806b0bfd 0x2c3603280670bfd))))) (q (q (q (q (w 0x1a82587c2bd0679 0x181c2fc4b118f8a 0x764106824a9627 0x198c18586cc962b) (w 0x2c6630386c8962f 0x161a58dc2bd10c1 0x161a58ec6830d02 0x29ba58fc68d0d22)) (q (w 0x118433d4a6f8a4e 0x2754077848c9643 0x2c9609f84f69647 0x2bf60088afd10f9) (w 0x1862593c27905e5 0x172431d4b298c6e 0x2cb6300863a9657 0x1d9a597c4630d9d))) (q (q (w 0x2cc63a687678f9a 0x25223afc7cd0ebd 0x16fc3504b338cca 0x2cde18e86cc966b) (w 0xdd259cc2c11239 0x2cee24a848f0712 0xd6a59ec43509f9 0xc5441d4b3f8a42)) (q (w 0x1ca6394869c9683 0x13d25a1c45f06b5 0x8142ee4b458a42 0x11841ad45dd8c76) (w 0x12c425b835a968f 0x2d2e11e832c9693 0x124c1e1838706b5 0x13241ad4b4d8ae6)))) (q (q (q (w 0x2b8e5718778969f 0xd6a5a8c1d105d1 0x19f43554b5388b2 0x2d5e28f8b3e96ab) (w 0x9ba5acc4a90d3d 0x176a137c27103a2 0x9c635586af0412 0x2b525adc2050d61)) (q (w 0x7ec0f84b5d8482 0xac45afc2ad03e3 0x2036406801096c3 0xd340018aef0e99) (w 0x2bbe362867e8e9b 0x2d8e18e831b0a8d 0x2d9624784590ae9 0xb9a0e6c1cd0021))) (q (q (w 0xd6a173c3410402 0x16645aa4b678802 0xf2c2ba4b698d56 0xa041844b6b8af2) (w 0x2dbe18c830696db 0x2dc62bb838f0ae9 0x1b225b9c30b0d9d 0x164c2c24b7588c2)) (q (w 0x2dde1c483728b0b 0x15125bcca530ab9 0x15822a1c54306aa 0x1a34158454587f2) (w 0x7ec0eb4b7b8502 0xc2415682b1042e 0x1b525bec2810d1a 0x118c32c4b7f8d16))))))) (q (q (q (q (q (q (w 0x2e0e21784f71703 0x1b32542c6811509 0x12f43554b858a46 0x8243574b878bb2) (w 0x277c2ae4b898d56 0x13f41e284f69717 0x2e3e06d816e971b 0x1c1a5c8c2810cc1)) (q (w 0x29140b84b938faa 0x2e56189818705e6 0x161e345868f0b0d 0x9e426d8ae30535) (w 0xe943a64ae38836 0xe1c2dd4b97873e 0x291417a4b998722 0xec25cdc11f171e))) (q (q (w 0x2e7627b84f500d6 0x2e7e14d8a6b02e5 0xce25d0c3170671 0x69c2064ba394aa) (w 0xd541a885730aea 0x186e1e8861a974b 0x2e9e2398a730ac1 0x1de25d4c1a30681)) (q (w 0x13744e18b939726 0x10543a64bab8262 0x1a0c3564415883a 0x132c262835a883b) (w 0x2ebe165833c975b 0x2d9a5a7c4c3169d 0x48426e4b6787f6 0x90430d4bb18746)))) (q (q (q (w 0x277c2b0461b8c76 0xfbc5dac1711767 0x47c0b74bb78106 0x36c2518a669773) (w 0x10a41d74bbb971e 0x5ec4034bbd86b6 0x141426e4bbf8fba 0x2f0e0fc824a9783)) (q (w 0x2f1626d8a410ab9 0x1df4320878f0f6d 0x1b8c39e8760978f 0x196a5e4c003074e) (w 0x7e40f74bcb8502 0x1ac4307867e979b 0x2f340f182a103ae 0x10f42db86590cc2))) (q (q (w 0xdcc5bb83510716 0x2f362c185f90da6 0x75c5e7c60b0bbd 0x1abc5e74bd18ce2) (w 0x196c22b82a103ae 0x1b4c1ad8bd10cb2 0x188c4644bcf83fe 0x7bc5e785c917a7)) (q (w 0x21f42da85bd03fe 0x2f3e2c186d31186 0x22d458181770671 0xc1c18d81610616) (w 0x484459883516fa 0x1d043bb8bc10262 0x1f4c3e887d50fb6 0x233446785050d72))))) (q (q (q (q (w 0x19c4339846708c6 0x196445f835b0cc6 0x152c1b5848910b6 0x22f45e78bcd090a) (w 0x18403586011172 0x17e41ce83ad0756 0x1b4c461887d0bfe 0xa1a3e9c00b0b06)) (q (w 0x160c3e986610442 0x2df600586d310fa 0xc1a52eca5d0ee5 0x18a44624bcd8616) (w 0x29ae535829a979f 0x18a445c4bd582de 0x275c2ae4bd7918a 0x29940b947718ee2))) (q (q (w 0x2ecc0b749d788e2 0x299e533816e9767 0x2df45eb4bd981ce 0x2f6e1108b6c96fb) (w 0x78c5eec5cb0b6d 0x19cc0eb861d17bf 0x160c3e986590432 0x1b4c1aa88c310fa)) (q (w 0x2f861f585608fa7 0x1f4e5be87d317ad 0x88a5bec0db1765 0x19842ff8a090476) (w 0x160c5eb4be38da6 0x2f8e43e87d317c6 0x16d42de81ff17a1 0xebc5eb854d06e6)))) (q (q (q (w 0x1f4c5f185f10cb2 0x1b4c1aa88c310fa 0x2f8e19188348fa7 0x2f962828507119e) (w 0x7845f3c2d5055d 0x2fae18d8ba897d3 0x203a3abc7570699 0xd541d74bed822a)) (q (w 0x18740f28bdc97df 0xcc2db41e583ae 0x7940e88bd10b6a 0xd542c186590ce6) (w 0x21f436987d317ae 0x3d440747d39186 0x1f4e3e986d497a3 0x1b5251cca390d7d))) (q (q (w 0x1e3c3b94bdd8d02 0x2fc61108a088ee7 0x88a5f9c1ab0af1 0x122a5fac2870016) (w 0x1d245d04bf786ea 0x1d2c3984bf98f22 0x2fee090885a8e63 0x2ff62458031091d)) (q (w 0xbca5ffc2d90d5d 0x6b41a04c01862a 0x2f5c34487d29807 0x3016398829e8fa7) (w 0x5c25fbcbfd17ed 0x1ac24efc55f13be 0x12e42b94c0785ae 0x302e24b85729813)))))) (q (q (q (q (q (w 0x1f4c1ad8609136d 0x2fc45fa49b79186 0x16d42db803303c6 0x17fc0eb867f0b9e) (w 0x160c34486590cc2 0xf1c3068611136e 0x230c43e87d306b6 0x26de0b188348fa7)) (q (w 0x1eea5fac0e702dd 0xd3433687550f0a 0x303610082ae8cdb 0x303e45a826b0fcd) (w 0x11c2608c18b0312 0x30563c58c1394c6 0x1ac260bc0c30559 0x30662e785b703f6))) (q (q (w 0x173c60dc1e30b6d 0xebc0028372983b 0x1d463a8834c983f 0x308646486231171) (w 0x308e2db803306e5 0x309e2df8c258b6a 0x27be2da89ef0b79 0x75a614c5c70d55)) (q (w 0x10ac2c18c250b96 0x3084305860906b6 0x2f5c3e988c310fa 0x30ae0d6880e8fa7) (w 0x30b64588b030582 0x26de185811d136d 0x1f4e3e9868917ad 0x1f9a617c66f0d91)))) (q (q (q (w 0xea45a24c31833e 0x30ce0ff85da968b 0x198c35e4c358d62 0x30e609884dc986f) (w 0x19623aac7550699 0x12e45fb4c3b8cfe 0x4845f188b2987b 0x2cc41a64be38262)) (q (w 0x1df63c7877c9663 0xa6a4dfc9bf0eed 0x149c3644c3f81ce 0x2fe65fc855c9883) (w 0x17e42fb806d075d 0x2c0c1658bd09887 0x273419c4bd1916a 0x1b22623c6a1188b))) (q (q (w 0x233a624c6730a62 0x13fc2828c4b8d92 0x15dc22f8578989b 0xc6c1824c4f8da6) (w 0x314e52586c898a3 0x315617c82370445 0x75a62bc5490da9 0x316e2e78c59846a)) (q (w 0x2b4462ec5bf0d35 0x1b5262fc8cd184a 0x172c62c4c618d12 0xebc630854d184a) (w 0x308443e806d1186 0x17dc54a868906aa 0x31665eb87d30b06 0x316e461887d18b5))))) (q (q (q (q (w 0x4460c828303dd 0x16dc612803308fe 0x1b3c61d8c5b0b6a 0x1a24330806d18aa) (w 0xd6c1e2887d152a 0x160c2fb88c318b2 0x2f5c6308bd70fa6 0x31562e3863a90fb)) (q (w 0x20c45a81af0fcd 0x1c1c35e8171156a 0x1de43ed87d50fa2 0x20d409084db0eee) (w 0x5c23bbc177119e 0x20c3f347798106 0x316616986ae8fb7 0x161262dc0bb01a5))) (q (q (w 0x70c1464585838a 0x7be0df81ee851b 0x19ea33bc5990ced 0x166433e467b8b32) (w 0x16260e285888cfb 0x88a145c1c30515 0x70411242238382 0x19e62cc8678844b)) (q (w 0xa1a144c1c30511 0x166433f42878386 0x18662cb86188cff 0x177a2edc5950bb5) (w 0x165c30e45df8b2a 0x2a9e3488aa68c3b 0x2c8259ec54d1679 0x71458e4b218b32)))) (q (q (q (w 0x2c7e0e28b1e963b 0x2bba5c8c68d1721 0x7142c34aef88c6 0x30a63418c288b0f) (w 0x83a604c54b1811 0x16342e2420f8372 0xe9e1a283a68b8b 0x9f2335c5910cd5)) (q (w 0x6ec13d427d8376 0x18162c7860484f7 0x108a213c347084d 0xd1c2124423868e) (w 0x76e0db81da884b 0x16021b4c34306d1 0x3bc21641bd837a 0x16062cb8b28885b))) (q (q (w 0x2fa2594c685170d 0x1a1c60e4b8781e2 0x30663418c1897d3 0x2f225d2c5331749) (w 0x7145674bc9868a 0x2e5e1a28b96959f 0x2a0a20ac3470829 0x240f24a83839e)) (q (w 0x1b86370800283cb 0xa371c6e30005 0x1b7400146db8db6 0xe36f80028dbb) (w 0x72a36fc70f0395 0x1c4c0e5470f8e22 0x1c463a7834c8397 0x18aa1a6c7530699)))))))) (q (q (q (q (q (q (q (w 0x1f54380462b8f56 0x1bc63d686f08e03 0x1c0a37dc78f0df5 0x1d2c37947038f1e) (w 0x1bf63a586fc8de7 0x1d62389c7cd0f25 0x1f3c36d474b8f9a 0x1b7e3e786de8db7)) (q (w 0x1e6a388c7cf0e21 0x1efc36e474f8f7e 0x1c3e3df870e8dbb 0x1e523a8c7bf0ea1) (w 0x1ea400147538f52 0xd363d4834c8007 0x1d52370c7850dc1 0x1cf438d47558f0a))) (q (q (w 0x1c7e39e871e8e37 0x1b8a393c73d0e4d 0x6fc00846e38e7a 0x7160e28010837f) (w 0x420e0c1c10021 0x73c00841c38386 0x1cf64448010839f 0x423acc8590021)) (q (w 0x229c00847859136 0x1e4e45180108f1f 0x423cac8330021 0x227c008479b9156) (w 0x463f280108f53 0x75a004c00903ad 0x3c0eb400d801a 0x162c1a481bc801f)))) (q (q (q (w 0x75e2c98588837b 0x16021a4c59915dd 0x1a45674581879a 0x1eae0bc8b9a8b13) (w 0x2eea3d6c189176d 0x165c0f247bf830a 0x129424d875483cb 0x70c1b8843c8f9b)) (q (w 0x31845eb47cf8192 0x1b3c11b800e8fab 0x7bc15686a70cfe 0xdcc32d85bd03fe) (w 0x10f400380c30192 0x30941d78355078a 0x1b43ea854b0a92 0x160c54a86890bee))) (q (q (w 0x230c3e9887d17ae 0x1f960938c008fab 0x70a419c2a3050d 0xce242cc00d0012) (w 0x32432d48898622 0x184c2ee489b887a 0x228e1a088b4913f 0x17062e085c313c9)) (q (w 0x50a0f8c1f10561 0x8922e1c30500d2 0x8961848305046e 0x5c2453c7490675) (w 0x29a423848ab9726 0x30b407389e58d3e 0x272c3504acf9162 0x2e6e0908bf495df))))) (q (q (q (q (w 0x19825c0c4591701 0x216a5dbc65b08b6 0x9045754bbb82e2 0x91430c4aeb8c76) (w 0x39407086e29803 0x39420a4c1d82e6 0x31963388c2898c7 0xce2633c08310b5)) (q (w 0x22e2634c3130596 0x1f54635c8c70c4e 0x31b651c833a8fab 0x10f2613c57d184d) (w 0x90456e4c6f8186 0x2b762e3863b0d62 0x14dc1fe81a70aed 0xcf44e686a098e3))) (q (q (w 0x31d631d85bf18e7 0x3400780091579 0xd0416d826118ef 0x104c32e4c799186) (w 0xba263ec27518f7 0x31fe5bd82ad03c6 0x20d4640c121171d 0x5dc0d681a9101e)) (q (w 0x32162e3861a9907 0x31b24f6c27513d9 0x31b62e3863b0c02 0x304a643c6031191) (w 0x22ca609c7090952 0xce441a8313027a 0x60c42d4c899742 0x1962645c2cb1912)))) (q (q (q (w 0x130c6324c8d8cc6 0x323e2108b9698cb 0x1ae2648c4db09ba 0x291c26d4c938c02) (w 0x136c54c8470992b 0x325e20d84a901b6 0x1a725fdcbfb09b5 0x136c3bd89cb0c5e)) (q (w 0xd04159885b0242 0x13fc35c86bd0616 0x1a3c45d841b106a 0x2f5c46485650daa) (w 0x22f446688cf0cca 0xd6c29885330a3e 0x15c43ea88cb1186 0x1f4451f8bfa9933))) (q (q (w 0x20d427f8c9917f7 0x1b5434788bb0836 0x22f45eb85330aca 0x232c461835b0a3e) (w 0x1d2419b4c998faa 0x2c0c55a86bd0fb2 0x1b543488c99116a 0x199429984ff0aca)) (q (w 0x233c3ea88cb119a 0x2f5c461835b0a62 0x203c2548ace9933 0x2e82567c1ad10b6) (w 0x22d455a8ae195c2 0x30b40bb841b159e 0x1a3c3488c4f1176 0x22f4299883509fe)))))) (q (q (q (q (q (w 0x14c446786650a3e 0x180c62188c6959f 0x190435c857d0c02 0x1dec51f87b30fa2) (w 0x216c20d812109b6 0x2b3c36a854b1176 0x14cc41a84ff1932 0x2334332851f117a)) (q (w 0x14c446787d51196 0x23245eb88c306b6 0x15f43008c429933 0x1ecc3e886410d72) (w 0x326e26d877b147e 0x12a44f2c0dd13c9 0xd0463c82b3101e 0xc2c5fd86bc993b))) (q (q (w 0x2fee20d8665193a 0x2c0c55a819315c1 0x22ec4588bfb116a 0x1f9c36a868f0d22) (w 0x13fc2b28571080e 0x233c33288bd106a 0x2fee31388c695c3 0x216c20d81211936)) (q (w 0x1b542a588bb1172 0x2f5c64c8ae1159e 0x233c27f88cd0cca 0x22f429988350a62) (w 0x232c461835b0a3e 0x1a0c36a4acf8faa 0x30846148bd695c3 0x230c1ad846308be)))) (q (q (q (w 0xb7463b4acf959e 0x2e4c26d4c999186 0x203c0908b8f1937 0x32760bb81ad10b6) (w 0x1af264fc6850da9 0x325618a8127192a 0x136432085e70d71 0x18fc26d45e794ea)) (q (w 0x58a650c6bd0fca 0x484366883508ce 0x2f52651c11d17c6 0x28ec35e4ca584f2) (w 0x28ee332850d062e 0x17fc653c23b0c39 0x2f441658bec9953 0x304a5e8c8b50566))) (q (q (w 0x106c6418bed81b6 0x304e0d6880f10b6 0x216a4f2c2c113c9 0x32ae2388c8381b6) (w 0x1d32656c7c10eda 0x4bc09583670a16 0x1f5c0ba84750d7a 0x1edc3d9870d0ee6)) (q (w 0x3092095c41b0f72 0xf92319cc430c66 0x39423680e1172e 0x19043da812b0eca) (w 0x231446386330afa 0x230433286290c4e 0xd6c222887b116e 0x106c1f384d71186))))) (q (q (q (q (w 0x1f9c04187d51196 0x22ec25288b9080e 0x15f433186408257 0x1ec430386330d92) (w 0x189c38388c5118e 0x5ec236c1710c52 0xd6c6518329106a 0x22ec20d84d71186)) (q (w 0x1e723b2c8b90106 0x7dc2e2850b0eaa 0x1a7c34d86bd06be 0x1dcc3e187d708de) (w 0x19043db87b10f66 0x231446386330afa 0x199409586290c4e 0x23041858765119e))) (q (q (w 0x1b4c31684d7116e 0x106c20387e710b6 0x15ec45c854b1176 0x1f544658acf0aea) (w 0x1d96461835b088a 0x12a406d818113ad 0x203c3b28c788f6b 0x106c45c80830f6a)) (q (w 0x216c2bd84070fce 0x2b3c2ba854b1176 0x11a23b2c7d51196 0x4d4657c4430cf2) (w 0xc4c06788b302c6 0x1ad4095830b156a 0x1ed440786d309ae 0x22e404188c306b6)))) (q (q (q (w 0x15ec20387e70836 0x15d42a588bb10b6 0x22d43ea88cb159e 0x4ae4668c210eca) (w 0x230c1ad8ca308d9 0x22ec20d88b909ae 0x1714371879e88db 0x384097835f0592)) (q (w 0x11bc34f869b01ca 0x1dcc3e1817302e2 0x1ee43db87b10e1a 0x231c319857d0c82) (w 0x4ac3148627118a 0x61c23688cf0cca 0x106c0418765116a 0x101c45d885b0fce))) (q (q (w 0x15ec45c86d30a96 0x2b3c43d88b70aea 0x1f5446584d7119a 0x1902095cc210c5a) (w 0x309c34d446d8f62 0x2c6446747658c82 0x231446387650cca 0x1ec43e086290c4e)) (q (w 0x36c238876f0eda 0x106c24b88b910b6 0x1d963ea88cb1176 0x1b24613c60717f5) (w 0x1a444624ca3919e 0x279431488b11963 0x1d9445c8ca30cca 0x118445d880f0836))))))) (q (q (q (q (q (q (w 0x4ac24b84b1098a 0x233456788c306b6 0x4ae61087d51196 0x2e5a3b2c6071885) (w 0xf7c23a80e501c2 0x1c2454b8a6309be 0x20c09081710e0e 0x6943f3885b106a)) (q (w 0x12a4252880f0356 0x12960bb887b1182 0x298c26f83df08dd 0x5c43838709152e) (w 0x216c41a80830242 0x5dc0d581a50fce 0x32b434f4cb3894a 0x1a7a656c2cb0cca))) (q (q (w 0x1d243e08339162e 0x1b5265ac7750eda 0x32d46554cb78d22 0x203c1658cad119e) (w 0x304c45a84a51966 0x129645c81770836 0x152c3148a2d1189 0x18143aa87a49957)) (q (w 0x32e63478bce9967 0x11142528cab1175 0x1f544658acf1172 0x1712252c8c306b6) (w 0x32f636f8cbb8f32 0x190265fccad1945 0x4aa660c46f0b46 0x5b2095c8cd094a)))) (q (q (q (w 0x2af20b6c3650106 0x13d427b80bf00d6 0x1296214848f17fa 0x330e14d863f0d3d) (w 0x272c65b88b1185a 0x1ed438488c50dce 0x36c0418b8f02da 0x6b4407885b0952)) (q (w 0x32c4616416d82ee 0x1cfc6448cb18c52 0x216a644c1770e0a 0x4740bb8c890ef2) (w 0x1cfc65883389913 0x1f9c0bb87790e0a 0x1b3c185885b080e 0x315c64488cf0c0e))) (q (q (w 0x2e7408e816d116a 0x22e43ea88cb09ee 0x15cc20387e70aea 0x1ed2644c549159e) (w 0x203c42d8cb18106 0x12a465f4cc5835a 0x289c5d04cc7901e 0x1a444588c2d01ce)) (q (w 0x5dc31488c50daa 0x69441a8cc5116a 0x1f9c45c885b0106 0x331c45c8ca3080e) (w 0x104c22d8cc5116a 0x232c461835b1912 0x1f9c2ba88b90faa 0x15245678573080e))))) (q (q (q (q (w 0x22ec65c84a4944f 0xd6c61088b9144e 0x15244668acf1186 0x22c2252c12b117a) (w 0x6045c74a27996e 0x1f2c386885b1913 0x32dc45882c10d3e 0x101c3f38629118a)) (q (w 0x1f9a651c11d0a92 0x328c2bb81af02da 0x322a0b6c11d0a92 0x5b445a82cb14aa) (w 0x2e7458c88cf0cca 0x5b62a484f71172 0x1c1452ac73f175d 0x203c0b68c209917))) (q (q (w 0x115c26284611176 0x22f425284970962 0x2b3c461835b0256 0x4ae3ea88cb119a) (w 0x1ac2252c50d1929 0x98464c8c958c72 0x15d4369857b1842 0xd6c09584c3159e)) (q (w 0x26dc3bc4ca39186 0x1d243868ba10672 0x15f415986410f72 0x18cc33184670d62) (w 0x18a44628c290b8e 0x308420387e7030e 0x22e42bd8ca3116a 0x152445e841b10b6)))) (q (q (q (w 0x1f54465854b1176 0x130c56785750da6 0x18ce461835b0256 0x233c33a8b1917a5) (w 0x4ac56788b90c66 0x22e45fd88c306b6 0x1b243078c768c67 0x26de46186751712)) (q (w 0x6a441a850d1939 0x14346368bce993b 0x328e4678835156a 0x69c3148add1189) (w 0x308464e88b51946 0x152c2b688bb0836 0x2b3c4db88cf0daa 0x230c1ad812b0986))) (q (q (w 0x232c45e863302ee 0x22e45fd88b90faa 0x26de3418bce8c67 0x315c09588b90c66) (w 0x18cc3418bd68c67 0x171c612412b8256 0xacc33186ae8c67 0x49c6504acf8d7a)) (q (w 0x31e46434add8a1a 0x2ad42fb88b5118e 0x1ae435e857d0616 0x28fc3d987d10c82) (w 0x325c26d880f0ef6 0x20d446781210cca 0xf441e285371496 0x106c09588c309fe)))))) (q (q (q (q (q (w 0x136a5ebc7d51196 0x312a63cc1210a1a 0x2f4a625c6630cca 0x2f5c2bd8c8787f6) (w 0x2dac2a588bb10b6 0x2f5e46688b90256 0x4aa64ec5670da9 0x32c44074ca1990e)) (q (w 0x328e0d381a50fce 0x1ad4332850d0eed 0x19ec58c4777906a 0x188c31388c9118e) (w 0x106c6518777119e 0x15cc2a588bb10b6 0x4ac1aa8c9d1942 0x1f5446588cd1172))) (q (q (w 0x22d25ebc8bd17ae 0x1a3c51d88bb1826 0xf4429b85dd106a 0x188c46483fb0ae6) (w 0x1b4c5b581771186 0x1f54465812b119a 0x14d46508572993b 0x2f5c3698c9d119e)) (q (w 0x2f5e45e88b90256 0x1dea64ec2750609 0x2f1c26c4ca18f66 0xc6c1688ba8978f) (w 0x59405c80d09963 0xb424a4cc782d2 0x1a6c2df863a9993 0x1b52665c77b1396)))) (q (q (q (w 0x321c2bb4ccd8ac6 0x321e09588b9199a 0x13643cb85090ea9 0x19041ef835f037a) (w 0x1f043b687af08de 0x17742df859b0d36 0x17843048ccb0c76 0x333620d86650766)) (q (w 0x15a445d8c2117f6 0x23044618c870a96 0x125c45c812b116e 0x321e46687d51196) (w 0xe8c667cccb09b1 0x15dc46384ff07a2 0x106c5e983fb199a 0x4ac45b88c11186))) (q (q (w 0x23343ea88cb0cca 0x32e445d4cd18da6 0x22e4643849719a2 0x18343098acc990f) (w 0x1b2265cc12b159b 0xd5465c8cd18cf6 0x233c09585350faa 0x321e5eb88bd190e)) (q (w 0x17da65ccbe310b5 0x30c419d4cd3878a 0x17e2618c63b07fe 0x193c5f2832b0446) (w 0x141c62686cf106a 0xf0c667464f89fe 0x160c5e74be5873a 0xeac3278be4999f))))) (q (q (q (q (w 0x104c6678c430bee 0x233463587d310fa 0x193e46588bd1172 0x2c645f2ccd31885) (w 0x189c46387d3199e 0x233c45c864f0cc6 0x1e344f3464f9196 0x30c41ff87470fce)) (q (w 0x230c63b49e78c76 0x18ec1f389e69863 0xcac45a8c310b96 0x184c367830b0652) (w 0x279e283883509fe 0x1092635c19716f1 0x193c61044259662 0x31de2e58c308c9f))) (q (q (w 0xf0c10b85dd0c76 0x230c62185f70bf2 0x9a42054cd58fa6 0x231466bc5cb0c76) (w 0xd541958c310c52 0x141c66886cf106a 0x22e4613863d09fe 0xf642ad4cd9917e)) (q (w 0x2a5c531878908de 0x29cc2374cdb8ef6 0x13641eb83df0ab6 0x308466c8cdb99b6) (w 0x22e445f88bb0836 0xcac66b8c3099b3 0x33443678cd786aa 0x189c46288c70c0e)))) (q (q (q (w 0x20d431188c90c52 0x22e445f84ff0a0e 0x7dc2e24cdd8c7a 0x3386608885a99bf) (w 0x9a4671c2631861 0x339e1f787e719cb 0x232454b87890ab6 0x32e43654ce98c46)) (q (w 0x1ebc3208cb98cc6 0x17dc2ad857d0f0e 0x136426d839d07ae 0x30c2675c627118e) (w 0x8f45e88ced84ce 0x2c6466886cf08ce 0x2f42677c607119a 0xd6c205846504d6))) (q (q (w 0x16fc31d8cef0796 0x2334461869b0d3e 0x272c65c8cef8c0e 0x32e6303863d0f16) (w 0x2eea678cce10ab9 0xc7441a88b5032e 0x83417b88b30646 0x198c31f85fb0d96)) (q (w 0x1374677839d07c2 0x32e438686eb1396 0x33ac67887910f16 0x189c463860719d2) (w 0x336466e86231192 0x18f446788b9117e 0x32e620d8cda9777 0x22f445f8bbb0c9d))))))))) (q (q (q (q (q (q (q (q (w 0x2f4419c88b48c9f 0x1b3c233830b0652 0x13fc4668c4d19a2 0x1a725ddc507106a) (w 0x2f444e581f30b8a 0xca419587431862 0x312c3678bbb08ce 0x231c3038b1919a2)) (q (w 0x18a431186271192 0x141c38888350f32 0x230427f85030aaa 0x12ac2568ad1116e) (w 0xd6a2aac8cd0c7a 0x1b3c5ddc53b0a7a 0x20d445a832917a3 0x312e461817f0316))) (q (q (w 0x339c2af4c4d90b6 0x33763038c4c99b3 0x4845f18bd11069 0xf840b84bd19186) (w 0x181c5e884dd19d3 0x188c4648627118e 0x1e1c51f87910e1a 0x337466c8bd190b6)) (q (w 0x188c31388c9118e 0x155645e88b90aaa 0x104c2fb839d09b1 0x1b3a66cc87d0b06) (w 0xeac1e28223047a 0x310c66a85f90bee 0x232446385830fa6 0x18a43118627118a)))) (q (q (q (w 0x155466ac8cb1172 0x155646788bf0c9e 0x233a327c1e317cd 0x117c5ba4be7984e) (w 0x18ec11a8c7696eb 0xf141e585fb184f 0x231c5ba835b19a2 0x2f9c3148627118a)) (q (w 0x335446788c30c7a 0x155461088cf1172 0x2f9e5ba8cd08aab 0x1b2a610c19d0671) (w 0x22d41948c778cf6 0x33442a0885b0316 0x122c061844099ab 0xd4466a4cdd8926))) (q (q (w 0x233c2aa8607069e 0x8c43024cd58aa2 0x3242677c6b90d7a 0x1812648c1710032) (w 0x17242da4cf38f46 0x33de1b5868f19eb 0x2cb267cc68f0bb9 0x33ee34d86b90b7e)) (q (w 0x216c3bc8be318ed 0x18ec38684050fce 0x157c1a885c90f22 0x135c2a88cd50aaa) (w 0x31da5f1c8cf0c0e 0xd44668854102b2 0x5dc2af8bd1069e 0x18f426b855117c6))))) (q (q (q (q (w 0x233c3038629118a 0x13725f1c627118e 0x20d442d81211156 0x1f9c2e485550342) (w 0xf5c1ee83ef0c76 0x181c5f183e70ab2 0x232426b8551119e 0x231c31488c50c46)) (q (w 0x2334257880f0c4e 0x33562be864297c7 0x32460988c911385 0x1d52674cce91781) (w 0x6f462187970766 0xc1413a86430afa 0x32444598ce9023a 0x1af4300830b10b6))) (q (q (w 0x28fc3d78a750d72 0x1e443c387890e1a 0x22dc4608ce10abe 0x189c46384d710f6) (w 0x30c2674c6650c52 0xc1452c831f05aa 0x20d437180e31162 0x4bc06a88b304ea)) (q (w 0x3244321811d0242 0x28fc3d7817102e6 0x33bc3ec87d10e1a 0x6f45e3842110b6) (w 0x1d543ab87a30f2e 0xf5c1ee83e90ea2 0x21ec45b88c10ab2 0x199467486290c4e)))) (q (q (q (w 0x12b431188c917c6 0x12bc4078ad10956 0x3d40f74559919a 0x2e6424881f9005e) (w 0x18ec6088bd106d6 0x216c31388c70c0e 0x2f1e31488c50d1e 0x2f1c2e48c4b17a1)) (q (w 0x189c463860710b6 0x2f425e3c629118a 0x2f1c25f855502ee 0x33ac20984d70aa2) (w 0x23243038787147e 0x189c46385590c46 0x66c6074bc7919e 0x1f6c0b94be3833a))) (q (q (w 0x18ec06a840510b6 0x1a3c1b585c90922 0x181c5e88629118a 0x1c3431388c7119e) (w 0x274459547db8f22 0x2f8c3ed8b7509aa 0x33ac2098bc7101e 0x15642a88787147e)) (q (w 0x188c46488cf0c0e 0x18a44628627118e 0x18ec2e485548fb7 0x156c2ae83e702ee) (w 0x233c3ed86070aa2 0x231431188c909ae 0x22ec31388c70c52 0x32ea2aac5591972)))))) (q (q (q (q (q (w 0x1a7c20c81f70e22 0x28fc4e584d90d36 0x13623edc7d10fae 0x1e8c66587510832) (w 0x1f6c35c8cef0c02 0xf9c1eb83eb07d2 0x1f6e33286270c52 0x1e9c2e2834b19dd)) (q (w 0x7dc14986e50f3e 0x1af434d869f0462 0x1e2c53a89cb0d72 0x1f6c4e8c55b0f12) (w 0x22dc46085550cca 0x188c46488cd10f6 0x15562ac86270c52 0x3344367835119ad))) (q (q (w 0x189c46288c70c0e 0x141c46788350c52 0x23242aa84ff0a0a 0x15562a8863d0c46) (w 0x33da2acc36b0b69 0x2cae5e787db8b06 0x189c46388cb0fa6 0xe2c1c3863a978f)) (q (w 0x310c1e18c2697a3 0x231454a85830bee 0x189c4638bc70c52 0x15544658ad109ae) (w 0xcf445a4c2797a6 0xac01280a29923 0xfbc0bb85bd0fce 0x2af42ad855d06e2)))) (q (q (q (w 0xeac1e483c30f12 0x160c66c85f7152e 0x10e41ad8629118a 0x1a2c461887d0856) (w 0x15544658c27178e 0x232c59586231192 0x2fec2aa86231192 0x1a242c18c3a9657)) (q (w 0x1f4c1a88bcf178f 0x155446588c30c0e 0x336c20986231192 0x2fec6138b2b1176) (w 0xd3c6678c429977 0x104c46584d710fa 0x22ec65d8bfb19b6 0x2cae61385551656))) (q (q (w 0x196265dc5830bed 0x332e34586730856 0x189c46385830ec9 0x232c26b88c513ce) (w 0x155461386231192 0x18a45958505119e 0x279e1b585ba8aab 0x2cae5d48c83101d)) (q (w 0xd5431d8ce50815 0x1a6c2df8cd106a2 0x309e46686c90cc6 0x11bc23980af084d) (w 0x65c0ca8c0e9907 0x1f4c2e489d2981f 0xcd44514ccf8d12 0x172c5e889d2866b))))) (q (q (q (q (w 0x19cc1d48c3106b6 0x1b2454a8cbb046e 0x1a2446186070d9e 0x15841ee8c1c9147) (w 0x1c343c5885b1822 0x2af43ba8a630092 0x1d5c209843b08de 0xddc1ae836f1876)) (q (w 0x230c3e98ccf06a2 0x22ec43d88b71182 0x228c2c1868915a2 0x320a66bc627118e) (w 0x2cc61ec83eb1662 0x230c1ad842f10f9 0x10ec1b78abc99b3 0xd442e48c3b13a6))) (q (q (w 0x32ec03683a919b2 0x233c2898cd7152a 0x230c34485831146 0x335e31388c709fe) (w 0x146c6738c0f0ac1 0x22dc46087510f06 0x81c11e8c308a37 0x11cc06a8113022a)) (q (w 0x5dc5f1880f06be 0x15825f1c3eb0ac2 0x2f8c28d83b9189a 0x1f043e4876d0f1a) (w 0x309c230846706a2 0x181c36786c919a2 0x22ec27f8551119e 0x337c34f451b95a2)))) (q (q (q (w 0xa5c13d4be38d36 0x9ac45a8313067a 0x11cc20f8297851e 0xfbc2ab87e708de) (w 0x33842b04c0f87b2 0x190c35d8c0f189b 0x1db43d78a750f1a 0x1f043e187c90e92)) (q (w 0x1c940de8be30f96 0x1c443aa87990f2e 0x144c31688b71182 0x303e31386010cca) (w 0x317c09e85f109f5 0x2c0c18986911166 0xc2c1598b2b116a 0x29d44e586bb0d3e))) (q (q (w 0x22ec46687890f16 0x2b44626860115a2 0x22ec23784730826 0xacc19a4cdb95a2) (w 0x158434f830b02ee 0x29d43c587c10d76 0x336c3b78a630eda 0x303c1bb83eb06be)) (q (w 0x2b4445d84ff0c02 0x20d446688cb0cca 0x22f466b851b0a2e 0x18a44628627118e) (w 0xa5c32143358aaa 0x1f043a487af0676 0x1a6c0de88b50f96 0x107c3cb872504d6))))))) (q (q (q (q (q (q (w 0x11cc3aa87e70b7e 0xfbc2ab863b08de 0x23041f383d907d6 0x19942898627116e) (w 0x155e13088b4852f 0x2f8c3e4878d1899 0x22dc46087110f32 0x3352392c6650c5a)) (q (w 0x1a441568c5f04ea 0x22ec1858b2b1606 0x2b4434f82b301aa 0x30c2581c8cd0cca) (w 0xcec45a826704c2 0x1d243d789cb1606 0x15843c887870f16 0xd7c2398ce115a2))) (q (q (w 0x22ec14b872506ee 0x2334465851315a2 0x335c28d8517106a 0x231431388c7117a) (w 0xa5e19a85550c52 0x1c96388879917c5 0x16fc31d83e71899 0x1db43c587c10d36)) (q (w 0x199419a829714c6 0x233466b88cb0a36 0x231c31488c515a2 0xa5e2aa88bd0c4e) (w 0x233c30388a319a1 0x231c14b84450a1e 0x22f431488c50c4e 0xa5e5e984ff0aaa)))) (q (q (q (w 0x190c32080b50845 0x10d43ed887c816b 0x18241d485f6866b 0x146e2a686d48847) (w 0x18a446287998d1e 0xa5c2aa8b03917a 0x1f0c53a8cee852f 0x19943a887250f46)) (q (w 0x2f8c3a787a29657 0x1db453a87c119de 0x2cac20b846f0ede 0x18a41ec83eb07d2) (w 0x19944e886650c4e 0x338a3a7c6270c52 0xfbc50c87e70b96 0x1f243c6855b07ce))) (q (q (w 0x1d3c4678607184e 0x18a431388c5118e 0x233443d88b71182 0x22ec31e88c90aa2) (w 0x22d24e8c2970c46 0xc2c11e8b7919da 0x10143f3819518ee 0x14bc2e488351432)) (q (w 0x233c303852714de 0x189c3a788c5118e 0x22dc46088c30c52 0x155445e88cd10f6) (w 0xa5c31188c91176 0x2cc23a7c9d10c7a 0xfac314872514d2 0x1b943cf49d187d2))))) (q (q (q (q (w 0x2f8c118829303ee 0x1ae435e869b0d3e 0x1dbc3b68a750f82 0x11145e3841308de) (w 0xfac1ec862913a2 0x298c3c58cf093a3 0xfa44e886691662 0x21ec45b88c11186)) (q (w 0x228c46788bb119a 0x188c4648627118e 0x23143a788cb052e 0x27462aa88bd0c52) (w 0xa4c0fb83771979 0x1a6c34f8c5f0462 0x21ec46086b90d7a 0x33620fbc8c5119a))) (q (q (w 0x333c2e48cbb0752 0x3232595c68913a6 0x272c23781f70826 0x1e243c5876d14ea) (w 0x2744467855b0f0e 0x160c34488bb1146 0x189c4638b2b06ba 0x1d3c4658629118a)) (q (w 0x22f414b86231192 0x28c3f341f78aaa 0xfbc0bb805f00ca 0xdbc2ad855d157a) (w 0x1f4c3c5838d070e 0x11bc65d85ff14c6 0x160c209843b09ce 0x181c5e8406586ba)))) (q (q (q (w 0x2e040328bc710fa 0x1a242c18b2b03ee 0x18a431388c5118e 0x188c46488bb1186) (w 0x22f43a788cb052e 0x1a2c28d40658aaa 0x1554581806483ef 0xa5e515855c80cb)) (q (w 0x28c42ae451b8d7a 0xd4443e474f8672 0x33ba3e9c8c3178e 0x2b42451c7550f4a) (w 0x19603285551606 0x15562de838b0b6d 0x15724e8c31d060d 0xc446354ad1982a))) (q (q (w 0x2cae1e28c429607 0x124a598c5831976 0xc22607c68f06e2 0x2f442454c158516) (w 0xe3c1ca8a18984f 0x309e3038c27189b 0x88462fc139060d 0x13e4063843e98d7)) (q (w 0x14841d48b45191b 0x203a65ec54906aa 0x15cc24b84cb02da 0xd442a488c316ce) (w 0x6bc66287e682db 0x132c4078cad116a 0x2d9c50d8573092e 0x152445d88cd1186)))))) (q (q (q (q (q (w 0x32b61a88065117e 0xfec5eb84971999 0x233445b88c11186 0x19445f812b117a) (w 0x328e651885a998b 0x32b2667cb670aed 0x32b6209843f018e 0x2f3a66ac5b51189)) (q (w 0x182c0074cd798c2 0x1554621843d03f2 0xd3c46185830fa6 0x2c21e4cd986a2) (w 0x32f46624cdb875e 0x22fc09588cb1176 0x5b2662cbfb00ca 0x19445f88cd195a))) (q (q (w 0xd441a788cb1176 0x203c1608a2682db 0x289e24b84cb0d3e 0x1a7c45a84a91855) (w 0x5dc65b8c2d1742 0x1d244e58a270af2 0x180435c87d90fae 0x2f3c20085c90c76)) (q (w 0x5b427f8525106a 0x199403288bf1176 0xd4433b88cd1196 0x203a0b6c8cf198a) (w 0x125c26588b5197e 0x230c66785731826 0x22fc2008351119a 0x2f3a513c41b00ca)))) (q (q (q (w 0x203c4f288b1196e 0x328c2bc84970996 0x22f420d8a270a8e 0x232c33288bb02da) (w 0x22fc200834f119a 0x33141a8867700ca 0x15ac5eb416d919e 0x335233bc549190e)) (q (w 0x1ec432086290afa 0x203c06d84710ede 0x125c2658389072a 0x23346518776944f) (w 0x22ec20d8065117e 0x2b40728b968eef 0xf7c23784750936 0x28fc3d784d90c8a))) (q (q (w 0x180435c87d10eda 0x18a446285c90c76 0x289c3bb857b09fe 0x106c33b83770802) (w 0x1b4c2a4885b117a 0x2304465866502da 0x22ec46788cd10f6 0x335c0b6c065117e)) (q (w 0x172466c8aea8937 0x126c3698549179e 0x5b43ea834f0802 0x274a0b6c065117e) (w 0x85c30e449b8d12 0x5b60b68bd28eef 0x1dde2ff87770bed 0xd0408c815d0235))))) (q (q (q (q (w 0x233610b830682bb 0xfec0954a278632 0x33725ebc5730802 0x304e1a8868f06d6) (w 0x2baa615cbd717a5 0x33ea616c34f0b92 0x5b2643ca751396 0x5b603288bf1956)) (q (w 0x4ac1e6835519a1 0x28da651cb710aee 0x189c4638bd3189a 0x292c0b68065117e) (w 0x22fc0b688c31946 0x2b346684ca380ca 0x3342566c35502da 0x2b340954cab8c26))) (q (q (w 0x13e2566c065117e 0x10fc00580c70762 0x31345fd43b1973a 0x19445f816d17ae) (w 0x2c1a566cacd17a6 0x181c50c8c430b92 0x189c4638bd317af 0x292c29a85230ae2)) (q (w 0x5b44618ca3159a 0x2fea2b8c065117e 0x19dc1a7840117ae 0x22fc2b8854902da) (w 0xaaa2b8cbd300ca 0x286233bc68d0502 0x23144638acd8b92 0x1004651c6290c4e)))) (q (q (q (w 0x19445f85710faa 0x34a032cbd302da 0x2de08c811b016e 0x5b63118ca31191) (w 0x15c6296852906b5 0x17dc2ff83d1194d 0xacc331841c9947 0x1d2453a83390d7a)) (q (w 0xf9c2af87910f12 0x1c741074c6d98da 0x171c6364ca78e1e 0x32b6570806498db) (w 0xfb446485d31431 0xcc0f74cbf87ce 0xac2662c5b70b6a 0xacc19e4cd5851a))) (q (q (w 0x804671840a99af 0x38423a4cd98c76 0x12cc1ad4cdf883e 0x17342ac4ce1897a) (w 0xd743df45598d06 0x7ec08e880f0b76 0x17c461884fb05c2 0x116c6128cd90c16)) (q (w 0x2d54358835106aa 0x22fc46185c71852 0x22ca3dfc8bb0d06 0x32644588a2704f2) (w 0x1efc5e94ce385a6 0x32b42a6806510b6 0xe2461247bf917a 0x1d2466b4ce58b6a)))))))) (q (q (q (q (q (q (q (w 0x9ac3c886ad116a 0x27c4205856108c2 0x18ec60883e7071e 0x19446183a90be2) (w 0xd6a66bc497117e 0x203c673c4cf098e 0x30443048aa301b6 0xf9c1ec83dd0c76)) (q (w 0x171c24b88bb1186 0x4740c28b7c99d3 0x115c26384fb101e 0x19f420e44c7892e) (w 0x39c40788b105b2 0x30445d94b7d81b6 0x1ab2675c4fb023a 0x277433188b519c6))) (q (q (w 0x1ec43c586410c8e 0x13bc238876f14c6 0x131c5be8ceb0826 0x232c2a688bb0d06) (w 0x335c67485c7092e 0x22fc2e38ce50afa 0x2f4c2a680650d06 0x216c45e8cad0f7e)) (q (w 0xf7455144c7979e 0x203c45d80db07b2 0x2d54267849719c2 0x31b455a85290ae2) (w 0xf44608826b116a 0xf9c1f7863b0fce 0x1a0c27f88cf1186 0x2d52294c0650b8e)))) (q (q (q (w 0x1a0c61487bf88c6 0x32646484aa38b8e 0x1ae433186ad0566 0x2ad627f86010c16) (w 0x26d622f83cb1369 0x26d431d8c111569 0x1e443c4874914ea 0x14a455184970ab6)) (q (w 0x233c46186830b8e 0x2d52294c06509fe 0x2f3a55ac3510ba6 0x182431d45298a52) (w 0x30462e68b5496fb 0x131c45f852917a5 0x30c2263c8bd10b6 0x1ac411e85298402))) (q (q (w 0x1a0c30385c70d9e 0x323664684f49923 0x32663078ad30d9d 0x335e0328c9117a5) (w 0x22d2671c60d06b5 0x15841338791114e 0xc2c11e83e71862 0x3134367863b1896)) (q (w 0x312e24b86070b8e 0x335e0328cd717a6 0x2f3a674c2df0d61 0x131c42d88bf19ae) (w 0xcf42ab8c3099af 0x2f4c2abc2b30402 0x29bc2e686830d62 0x5b2675c0651186))))) (q (q (q (q (w 0x2f3a676c8c3136a 0x1e443a48ced19d6 0x32fc41a817f0abe 0x335c27f8a6f0a5e) (w 0x22f403288c3098e 0xce2263c85b117e 0xc4c19d48358626 0x131e2638bfa997f)) (q (w 0x335e30783210d9d 0xc0c18380c50515 0x61406d8ba699d7 0xd441c88b5499db) (w 0x22f42a48c2a99e3 0x1a0c6084cfb898e 0x147c290812b179e 0x19426388bd19f6))) (q (q (w 0x148c6154c119186 0x22f426385491822 0x2d3c65e8bfa9823 0x304425c88bd1186) (w 0x16d2263c4c700ca 0x182c6184c118b7e 0x2ad43588cd905c2 0x231446486830b8e)) (q (w 0x30ae46186290c46 0xd5434185c716a9 0x188c61588c51192 0x203c03288c30c52) (w 0x233c2828cb90946 0x30ae45f88cb098e 0x1946158c9f1175 0x33ee13f82b09857)))) (q (q (q (w 0x3364294c60b0a51 0x2ad45aa86b106aa 0x188c46288c90b8e 0x30ac36988c30c52) (w 0xcac3674c2b80ca 0x155a67fc60f19fb 0x22d40cf855f1462 0x30c420282610fce)) (q (w 0x8041f383cb19b2 0x171c31d84ff0d62 0x1a0c45f86071922 0x155e6158bd300ca) (w 0x301e34185cf180d 0x1754615c2010d61 0x33662df8a189923 0x2f3a2abc557179d))) (q (q (w 0x4ac1aa8b550b8e 0x1942ab88c3156a 0xd441aa812a96ab 0x26dc5aa8bd28257) (w 0x188c54f49b780ca 0x2d560328a9f8c52 0x2f4c680cb671431 0x155c09589b716aa)) (q (w 0x1d322abcbfb1186 0x26401a837d009a 0x1084633809b07ca 0x23045e084d90832) (w 0x33841d9887b116e 0x1304407819b1186 0x1944658cb91176 0x28fc3b187910de6)))))) (q (q (q (q (q (w 0x131c282855b0f0e 0x323a026c557092e 0x27c42fb437d8832 0x2c45cb49b79186) (w 0xdf432086470cce 0x2f042be89b69783 0xd401b837d09b6 0x1ebc02683e10136)) (q (w 0x1e1c0cd86f3147e 0xffc2ad87e70f22 0x231c304863b07ce 0x171c43d88c10c4e) (w 0x230c67086231192 0x22ec260880f0966 0x131c28284971972 0xd62ab80651196))) (q (q (w 0x312a01bc31316f1 0x188c4648a19136a 0x2d542ab80651186 0xd642d8035119e) (w 0x75c672847f0b69 0x1a0c5aa8cad006a 0x2f3c45f855700ca 0x1365b38b7c806b)) (q (w 0x230c5a7812b17a6 0x2d542ab8065006a 0x11e443e403597f6 0x274c2c1838919ca) (w 0xa0410b83028137 0xc2c18988b306fb 0x30c4407819d15be 0xb4c16b82d9116a)))) (q (q (q (w 0x306466244c78566 0x2af410c85fe8aaf 0x30c4330843b09da 0x1a0435886d50542) (w 0x1f9e21d86608de7 0x31b243dca6f185d 0x914366487d8626 0x230606c816e9167)) (q (w 0x1b524dbc2810609 0x26c5e74abd88ee 0x2fec03280350d02 0xf9c596409b96aa) (w 0x1e1c3e8855b0d72 0x198c2634b2d8a0a 0x160c61486b10aae 0x189c46288c9118e))) (q (q (w 0x14145aa86290c46 0x22fc03280350d02 0x1bca263c8cf0136 0x30642db8cc506de) (w 0x274c2c18335184a 0x2a7c46288c9118e 0x1a0431486230c4e 0xd404d84c7117a)) (q (w 0x14a431d433580ca 0x1b2c1918540898f 0x1aaa294c66f185e 0x26c2abc66f153e) (w 0x19419a80350d02 0xcd630a86ca8137 0x1562379c89b0cb1 0x131c57545598b06))))) (q (q (q (q (w 0x23245b385d30d62 0x4ac34088c30c46 0xd43ea84c9069e 0x13242ab80650136) (w 0xd404d87d50d02 0xc5456e403580ca 0x26e10285da80cb 0x2f243ae834b06d1)) (q (w 0x7c02c80ab0dc6 0x11c423784d909b6 0x4ae11d822280b3 0xd2e53b875f074d) (w 0x1aca263c60f0d95 0x15c427c45578cc6 0x11bc00f83688d67 0x1834668475d88e2))) (q (q (w 0x106c02c475f86b6 0x226e62e8b2c80b3 0x22fe3c48c870f15 0x2dd426848c38aba) (w 0x226a462c607189a 0x1ebc660489b8f82 0x106c332889b0eda 0x1f163e2855c919f)) (q (w 0x15024e9c7110eb5 0xc741814add86a2 0x2cb6073817295d7 0x19625aac3c51685) (w 0x1a943794bc18ce2 0x31345ba835a979f 0x27143c84bd38c0e 0xd3c1aa84d097f7)))) (q (q (q (w 0x2d4e1e28b529897 0x1e1c3b68a3f00b1 0x22ac26d4c5d8aba 0x319e25085609157) (w 0x16ea643c4570881 0x1dcc3db4c8f83f2 0x32ae1aa8caa995b 0x1a0c2e782e10d61)) (q (w 0x1b241e68c009983 0xd5430c4c018d9a 0x341620d84709a07 0x2e8a683c41b08dd) (w 0x28241824d098cca 0x36c20d89d69a17 0x66416589ea9a1b 0x343e52182f493d7))) (q (q (w 0x22e23afca4b0ebd 0x13245254035806a 0x1b22688c5790aee 0x3645cf4d138c1a) (w 0x11b6236876e9a2b 0x345e1ad83d10c75 0x1b2268cc0dd15c5 0x346e309863b0d4a)) (q (w 0x1b5268ec2410d95 0x118433e46a38d46 0x1b52690c6ad1a3f 0x145c28d4d238d0e) (w 0x349e14b86b89a4b 0x136a694c3c900f1 0x1a1c3584d2b824e 0xbc06181be9a5b))))))) (q (q (q (q (q (w 0x239431388d69a5f 0xda699c3ad1a63 0x2fec2b040378a0a 0x34de10d83069a6b) (w 0x2fe269cc4bb0925 0x145c5bc4bf98a2e 0xb2c4754d3b862e 0x34fe10e83089a7b)) (q (w 0x35062828a33197d 0x1afa6a1c5830bfd 0x28e465f4d45862a 0x12bc165874e9473) (w 0x351e12e87e88e9f 0x3526094812d0dc5 0x352e1898b01197d 0x353629b853306b5))) (q (q (w 0xb0e18682c30671 0x235a6a7c17d0675 0x22026a8c8e30c52 0x354e470800f001a) (w 0x18de31b85f91a61 0xc1c2828a3d106d 0x234445f830b062e 0x1d2465f86650676)) (q (w 0x158450c879111da 0x235c31383ef11ca 0x1fa4469819f0c6e 0x18de46e825d04b6) (w 0x1d74285850913a5 0x106c51f876d00b2 0x21740c288c280b3 0x23ac46e86650a0a)))) (q (q (q (w 0x275467084b71022 0x23a41a7849711c2 0xe2431488e30936 0x188c4738a1911da) (w 0xe541c7862711ca 0x6f433286408ebb 0x1d545a7879711d6 0x1414285850911ba)) (q (w 0x106c68383df09b2 0x28fc3d7875d11b2 0x237c46a88e10eda 0x23a41bb834f092e) (w 0xe2431488e30936 0x188c4738a1911da 0xe541c7862711ca 0x23ac3328be28ebb))) (q (q (w 0x23743aa8b4f0f3a 0x2384282850b0a12 0xd3c24b88df11aa 0x238c24d88e906ee) (w 0x286447683890c52 0x189c472862311ce 0x1d743e08395071e 0x18ec3328c928a13)) (q (w 0x32e446e8b4f11d6 0x23843ae87d10a12 0x126c474834f092e 0x23b41c4862911c6) (w 0x239431188e71432 0x14261ca838f0c4e 0xb2c0cc89c50fb1 0x180446987e90d72))))) (q (w 0x18ec332825b04ba 0x2d3c26588eb1022 0x23a4458834f11c2 0xe2431488e30936) (w 0x188c4738a1911da 0xe541c7862711ca 0xebb 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,125355869667463),(6,125355869667467),(7,125355869667475),(8,657604719695413264),(26,174),(27,37782510941183410327478304),(38,72846451646456524242059469),(44,37726404966726342863708199141986265173064403140642),(50,940939013525403965817992208413),(77,131957033582792),(90,916177787583101432530488442964),(91,65289816507427531120648328),(149,1067455377946534026),(162,119859250954395),(163,3383607),(174,66801121396443998319747208),(182,1139525068424331343),(222,194620672491619),(223,91819019944070),(224,94018043199622),(225,98416089710726),(226,124804368777350),(229,14905419600110310195234),(230,92918531571846),(231,95117554827398),(235,16242262243),(237,1324114368224616454),(242,623996137482535104954158645383),(247,819750800968704134),(248,609136019389154500300470665350),(251,16309248215),(263,1342130966025822218),(273,837765199746654346),(274,8633918497494601515146),(275,8633913992245169733770),(311,131954281660560),(312,616568497505117774933978185928),(317,11289668611578937106450),(318,11289920813158069854226),(323,102266796662930),(324,133053390700723),(325,133053122240658),(326,133053390676114),(331,1715924790516842528),(353,11806208973589042167833),(371,9150454358654328242328),(410,1139544862318100653),(420,136355885326525),(421,2150183031385254387290908018622474),(422,14794739153262386675778),(436,12027736546106405347334),(446,8966176069101918019757),(467,12175328513094859710474),(472,599233709365916789913845137612),(522,2028466291749516060052333485178886),(526,1121530463204991160),(529,1085496717980950733),(530,2312442308819152052944432278290450),(531,12470512453668838203410),(534,9076798001594171072659),(566,1544798451580813394),(589,1094503917638443206),(594,4612208486017445355549),(611,1139544861915447469),(644,65591642124916429767172150),(652,2028478672963555933725056765018140),(653,37783211944482009621430304),(660,5132066197314388150353245138157755),(673,1135030266232520860),(674,12987016787981636993041),(682,1108012517094400166),(683,1121523865061097589),(684,9187573052624927908041),(696,1026942225773822109),(704,130307833077932),(706,15705358563),(707,135804988711127),(708,8929287106547042967691),(736,20106703344301110340738612848971055138),(737,65893393987040003142942866),(738,13282160193960348811304),(749,1080992019110232232),(750,74962293209726508034818248),(751,1117024664621220008),(755,69293514628534381390676508779802746962),(770,13429734148749316948012),(780,1080994218401956012),(781,76171219020335037466517712),(782,1135039063399170220),(789,1819515829223211086),(793,75264709154589450182508744),(795,2687555616014677310787310524180431908740202550),(807,9076838516395678572694),(821,13724918087124272185396),(822,2515308503280075497729613917339700),(827,1094477526137757862),(828,138555110105330),(829,136355885498580),(830,138554908754132),(831,138555110105300),(849,136904835842265),(857,68916963058801972490772634),(875,14351864145614343323654),(876,13651153631026661179442),(877,14499438098204019736582),(878,14647012050793696149510),(879,14499591230488700059682),(880,14942159955973048975366),(881,15089733908562725388294),(882,15089887040847405711394),(883,3449143),(884,3514655),(885,3547451),(888,3481873),(889,74357941011906633402073300),(890,3252501),(893,3514649),(894,3547417),(896,3416349),(897,3514653),(898,3383583),(901,9150593972441799458873),(902,3547423),(903,14647165183078376472610),(904,14499591248083033849922),(905,3187043),(906,16309272759),(909,3350823),(911,3350827),(912,3186995),(914,511804786775564539325184919369362346410050),(915,3350835),(916,36574286156372784414244886),(918,1292586425543950368),(920,3547447),(921,3383611),(922,3416379),(925,14020088512500852293692),(926,80273610948675),(932,3547457),(933,3187015),(934,2028448957264014187361744988487686),(935,36573585126059736060657689),(936,14647165200672710262850),(937,3285347),(938,14942313105852063088706),(939,15052993570294320398402),(940,80273610948638),(942,68010084145574467856883766),(943,626472622208501129055070486728),(945,3383631),(946,9335137998015014060236),(947,3187027),(950,3383639),(952,1544788004676763680),(953,3514711),(955,76171182131347189529133243),(956,10551893412126692425745),(958,3514715),(962,1035908187906162790),(966,3514721),(967,1089951383434608754),(969,1080944184179867760),(970,702641815480746012),(972,15503941847),(973,1116972981198831736),(980,1053922586415644778),(981,26296350451642499535708185),(982,3579064710499651502097),(983,3383667),(984,3416435),(985,3449203),(986,36573216146123571549315086),(991,5111783788617762967106087487774936),(994,1697910392007360544),(995,3039547),(998,122408203798455938494070850),(999,69823509818040105039192202),(1001,76171477315286115515252910),(1002,133605763907758),(1005,8966203116541158547657),(1010,11585118278274758623261),(1011,9076892583234062663827),(1030,684627416971264024),(1049,837771247530205330),(1050,11806479192865622130720),(1068,1026919132875260050),(1085,76473745663678469782593736),(1086,5050916748228279694518374927654944),(1088,819735405792378934),(1089,837749804301860922),(1091,864771402066083904),(1092,11806208973589243494429),(1094,80273610948686),(1095,117659288272982),(1097,981864992377716826),(1098,1008886590141939808),(1101,1020135434764016145685138858072),(1103,626472622171585122908373622984),(1105,517249969260297448407461202620828462153794),(1107,238048629981216),(1109,27808651527870649867649038),(1111,138550009200764),(1113,1139544862049927341),(1119,874058513190518806631391395928),(1120,10551785325735635533849),(1121,4888575735319791787859534280327200),(1122,76473708761182573084483798),(1126,1058449279075852442),(1127,4888370236064123175643592113455191),(1241,1884273),(1242,125359158403281),(1243,1094478076094898330),(1244,2629919),(1245,1445673074652561430),(1246,9150621011629736509529),(1247,2842945),(1248,157784281153568),(1249,10551947470165694996502),(1250,238048629948448),(1251,157784281120800),(1252,102816283074587),(1253,3449209),(1254,3088705),(1255,4464634540573453647904),(1256,1139516821147566234),(1258,1026940026482163865),(1259,26599578134303431016497166),(1260,1697910391738859552),(1261,36574286124865180886564896),(1262,12986944725439260139551),(1263,29319845686869884500393998),(1264,1589788262728384526),(1265,36573843362457421347078166),(1266,36574286084332234618626073),(1267,9076843046386672410790),(1268,207262304370720),(1269,4464634531777360371729),(1270,1107986123713880115),(1271,614092617278932528298211213510),(1272,1026940026280878283),(1273,1544801200426909752),(1274,1058448728514674830),(1275,103366643761179),(1276,1094478076094898346),(1277,8855419025868775497821),(1278,86441553801713007995387935),(1279,8855139778499468304443),(1280,129204092354590),(1281,16108011627),(1282,10551947470165694996494),(1283,1008885485730537503),(1284,1094477525801844870),(1285,11437526296992653131814),(1286,1441220604597854264),(1287,10551974489564368805902),(1288,2629947),(1289,1445688469694595114),(1290,309514328670813196232205615135),(1291,8154325639884241059904),(1292,1139543212648366288),(1293,8412728728488691105946),(1294,12876277769596593307714),(1295,9076843046387410460847),(1296,9335174032860487762098),(1297,14899929271),(1298,1139543212648317130),(1299,1058452027854921882),(1300,2398346963154150539278),(1301,3121505),(1302,15503966423),(1303,963850593868234838),(1304,2892097),(1305,1445708812874547232),(1306,1031448022679232632),(1307,8892344075504450085024),(1308,37782916774043986845720608),(1309,37783396492986988710068253),(1311,3383643),(1312,2892123),(1313,2842939),(1314,2580767),(1315,3121499),(1316,1134987379708313724),(1317,1139536065151606984),(1318,139102986404013),(1319,139102986444973),(1320,8966117539351138853062),(1321,194068164870176),(1322,1855549571292463129),(1323,2629943),(1324,968375087236792470),(1325,1414228693312036890),(1326,2810167),(1327,1292563883072208918),(1328,16980418780),(1329,3449175),(1330,2810143),(1331,26599578080260235488083990),(1332,3088727),(1333,1292563883072307222),(1334,9076838516396282732694),(1335,1139536064883155144),(1336,9150593984536427307062),(1337,2892119),(1338,3416445),(1339,14315123807345938333762),(1340,16980418748),(1341,1966110),(1342,12885827648),(1343,16107700288),(1344,846779546028261515),(1345,56826413437437686706446470),(1346,1139547611231617208),(1347,16510623959),(1348,1108019114365698226),(1349,103366643826827),(1350,74357129247075501364920467),(1351,7932924192900087103622),(1352,1062978718233223343),(1353,9335174032860487893170),(1354,1094504467595583658),(1355,3416411),(1356,2842967),(1357,12765664863547799822362),(1358,1139547611231748312),(1359,136904835448911),(1360,26599578080260235488051214),(1361,623997044361412295409798979800),(1362,16108044318),(1363,1044962120432017583),(1364,1040432130981970062),(1365,1884190),(1366,1916958),(1367,1134992872366907451),(1368,8486340029205837258813),(1369,8929061886975671803965),(1370,623997044508990757096660861129),(1371,9298212941231439749181),(1372,2398328948755641057294),(1373,16712015902),(1374,135254494601427),(1375,126456722743360),(1376,15436611648),(1377,15436791894),(1378,135256239546578),(1379,16108044391),(1380,1035930179346415643),(1381,136905708314808),(1382,9335137998015349522633),(1383,940909694565930950099722534969),(1384,29319845722928921511723030),(1385,129206173802669),(1386,1135039063399211180),(1387,3039553),(1388,1116998273120780461),(1389,8634076146023963771018),(1390,8265136760399987286172),(1391,37783211921949166198521888),(1392,16711999710),(1393,2332704912893443004169322554933270),(1394,3039543),(1395,103366643761203),(1396,65289669010057027776749704),(1397,1139516821147631786),(1398,19647258443769736931311642),(1399,1896081970556502072),(1400,1135043453391888414),(1401,3088755),(1402,1670865701679972374),(1403,977373487780929670),(1404,135797739929686),(1405,9150639008432972570679),(1406,80273879416966),(1407,1116976274834137143),(1408,1445688469694529562),(1409,3579082729848245280797),(1410,135797739798606),(1411,16242229475),(1412,3121467),(1413,129207784136843),(1414,129207784038539),(1415,1441218405574565920),(1416,1589837195895308344),(1417,1139543212648317098),(1418,96216797241383),(1419,139102985822269),(1420,1139544862318485724),(1421,864757652734271518),(1422,136905775415523),(1423,135804988711095),(1424,136355885498585),(1425,564567761230167837053526679699),(1426,8191345281055680061587),(1427,11585073225236054728730),(1428,1121530462063894697),(1429,8707921672962987213003),(1430,10551929453568162258958),(1431,1139545411738575036),(1432,8966180598543021744346),(1433,1134973634403524686),(1434,1693481561116835896),(1435,1139544860908855483),(1436,9150449786876590481433),(1437,74357424408490929508499590),(1438,1094495120404332698),(1439,8412728729038447345864),(1440,7084252354570109820987),(1441,1026942225639637192),(1442,8670983146620136865997),(1443,1103507267595632840),(1444,1026944424662982860),(1445,105565801365660),(1446,40878385816915916851598750864159367318),(1447,1121521666642092236),(1448,1116998273120706712),(1449,1026942225236975816),(1450,1026942225639629000),(1451,1026944424931451080),(1452,13872496542762007986201),(1453,1121531561642492073),(1454,138554573168849),(1455,609136019315345003808002588806),(1456,74357424232830200660017286),(1457,66801195268999683409158331),(1458,609134509597087682599794770070),(1459,1085492869623087313),(1460,76171514222288910174322900),(1461,1013431976446238880),(1462,1094477526070542490),(1463,869297544030929050),(1464,1013431976714641568),(1465,139104060407869),(1466,139104060383445),(1467,119311374540934),(1468,3579082729848245288992),(1469,1094477526070509718),(1470,1085496718383513805),(1471,16309272791),(1472,1108019114164330709),(1473,74357904041855093361516698),(1474,1139544861244612796),(1475,1107986124989735047),(1476,1121531563521802409),(1477,1292586425544015904),(1478,999919527894032538),(1479,10551929440923711389721),(1480,1094498968359362743),(1481,2842911),(1482,309504657042854804172140847118),(1483,2028466290842674116885172300431366),(1484,1108012515953549478),(1485,86441553801710807428620317),(1486,8634076146574324023500),(1487,16926990841650492131688462),(1488,11806479192865420607517),(1489,36574286084320138514333728),(1490,8855450587357031080093),(1491,29319698144468883111936022),(1492,869298094524833945),(1493,27808651491856696322809878),(1494,1026944424662892697),(1495,1441218405574377497),(1496,104576031414278396255133725),(1497,29319698112917294823981078),(1498,29319698112917294823981070),(1499,1108019114164265138),(1500,10551803340134145040406),(1501,1139536064882999453),(1502,68916704768357243251392650),(1503,5756068777307792465944),(1504,9187586567821520969938),(1505,96218677321870),(1506,29319845736440270149648410),(1507,623996742166823858302160109778),(1508,262466865186225991416331452422),(1509,9076897096180008706231),(1510,102815746965565),(1511,5050929131259435084918564071325908),(1512,132506990485703),(1513,9335137998015148269772),(1514,16926990841650492131721238),(1515,626470808782878213465190269129),(1516,26599578080272879938953242),(1517,8966176068551893532811),(1518,16712098014),(1519,9076883578784056795305),(1520,12986944725439193096224),(1521,931039717331005828323848421448),(1522,1062978719844114650),(1523,9335169527061367455961),(1524,1121523315976364201),(1525,869297544769020057),(1526,10588976081698453446681),(1527,119861063278730),(1528,8966176068551625236614),(1529,8302034751047790174353),(1530,10551929453568162258970),(1531,74357424408491479600349384),(1532,37782510927659966457446429),(1533,194068164837408),(1534,9076798002144061571207),(1535,9187586568370605449369),(1536,9335151511563212128465),(1537,1013416031648415897),(1538,1950088878576943126),(1539,1121523315305275561),(1540,1121520017039089872),(1541,1013431976714698841),(1542,1107986124989841558),(1543,8523395679932774531207),(1544,1108012517094375529),(1545,73148535482366097423524041),(1546,8929066404872709161106),(1547,9076748444953826705555),(1548,1121523315976634537),(1549,9076843046387410460841),(1550,8296213655892576140887563882840074),(1551,8043744298621432561863),(1552,11806353092076122865689),(1553,74357498236005668575838407),(1554,9076843046387410714824),(1555,626472017708697830293858042057),(1556,1121530463808970968),(1557,1121531562716496041),(1558,9298244509318174605513),(1559,1139547611231781084),(1560,11678351528),(1561,8855486620552901755047),(1562,5050929130352630048749248535003303),(1563,1711502556964552764),(1564,12765561280205473407007),(1565,623996742277540349892034724050),(1566,616568496988541382476781207752),(1567,11437373169657520209951),(1568,1139544861982810325),(1569,1062978719844090060),(1570,1697892797673570336),(1571,36573843362462369485094944),(1572,1139544312227045589),(1573,1117015867454570701),(1574,1139543212648243401),(1575,1112512817314529440),(1576,869297544366366874),(1577,9335151509363786260680),(1578,1121528814205984976),(1579,16510623963),(1580,9187586568370605531319),(1581,116560246309013),(1582,1282437145588709876344517400990511179273355296),(1583,846779545692643467),(1584,16309346526),(1585,16617195862012035563948715911994859530),(1586,9187573055923462873301),(1587,12987052816778589241376),(1588,96718677800160054363815961),(1589,1058449279075721355),(1590,5050916748228279694518374927663136),(1591,981902380739747991),(1592,1013431975707648145),(1593,4464580488581832179744),(1594,596758433233301074223644999712),(1595,9335169527061367390396),(1596,12765709898993713274909),(1597,1108019665060642899),(1598,1108019665059864627),(1599,41211057943803572014111866380367364246),(1600,86441553801698162977775641),(1601,846853145309220565352855535686),(1602,623997044324487282064988283088),(1603,1089990971155439762),(1604,10551929440373620023313),(1605,1292599617871151129),(1606,73148203431966121018425546),(1607,1108013067185733801),(1608,1121531563320475817),(1610,9187586566721338220728),(1611,299616249518986732073845473305),(1612,1139539913106604205),(1613,1292583676697788442),(1614,103366643630131),(1615,16711925975),(1616,3039579),(1617,9298240006267967611082),(1618,284744042757759830836367278102),(1619,262473513392650549699564290058),(1620,76171182140359338062610634),(1621,9335169527061703000269),(1622,3039575),(1623,41875712504036033588691230291850854546),(1624,869297544701911193),(1625,2271899778577775247328590166507564),(1626,849303339624973870246088081440),(1627,15503966391),(1628,34760196396652087829258319),(1629,1094504467595583690),(1630,8929282601297611768013),(1631,1441220604597854240),(1632,1121523315305160857),(1633,7626953570371634206016490371997718),(1634,74357498236005666428141736),(1635,66498742345056558871937164),(1636,74357129229057799958421639),(1637,1139544311555875029),(1638,12455247344577275073852433568325416348247224690693696763060290),(1639,72846193360510996046315680),(1640,9335169527061367455956),(1641,1062978719844114637),(1642,74357866968201516813566098),(1643,1139539913106481325),(1644,1139543212648169577),(1645,8043744303020015976651),(1646,609139647531830052522932469958),(1647,12618090908207934595091),(1648,1121521666105204940),(1649,9335119983616638746824),(1650,9076843046387410739414),(1651,1121521666105114777),(1652,9187586561773535764633),(1653,1089974476467519658),(1654,29319698144468883111927833),(1655,940944446718682437742161002572),(1656,623997044508990749949029916873),(1657,14610325769466728251436),(1658,9076883578784056942790),(1659,1085494518957662409),(1660,614092919547303438100322713800),(1661,9076640358011872919699),(1662,1139540462862180509),(1663,1139539913106366621),(1664,76473450479742294387597524),(1665,1080994218402029740),(1666,12618090910408166268950),(1667,12618090910408166268998),(1668,309521584070535900715876286496),(1669,8965964399367460831366),(1670,284753715345052483775252078606),(1671,1562782060006162458),(1672,76473745596118427655340192),(1673,1139544861915709645),(1674,16926990841650492131713038),(1675,72846340947973834312122568),(1676,2332704912893443004169322554933273),(1677,76473745654662473696542925),(1678,139104597016749),(1679,138554908754137),(1680,76171514222288910174331064),(1681,16711925943),(1682,37783211944479808718897181),(1683,37783211994024354570240032),(1684,914325292021031050),(1685,12765561280206010277917),(1686,1121523865061097655),(1687,116009685147786),(1688,15704965174),(1689,986399931039309878),(1690,3579064711051689263136),(1691,846779546028163211),(1692,74357239941050191607701654),(1693,4612122915974116802589),(1694,9150404751430072582169),(1695,1058448728716075162),(1696,37782510941179012280967200),(1697,1094503917571096746),(1698,14020088505352482938909),(1699,1085467577498910736),(1700,123615100291544634567647238),(1701,4611978784841578840090),(1702,1026944424931295389),(1703,1441187618913247261),(1704,15436529718),(1705,819749701456805942)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2452350,get4 s2452350 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2452350 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9742ad83ef0fd1 0x23744588497117e 0x286447686650eba 0x23a41c7862311ce) (w 0x238c31388e50936 0x274e1ca83890c52 0x234441b813d060d 0x31b443e830b062e)) (q (w 0x92446d88d3033a 0x204446c850904b6 0x1a0c67384bd0b76 0x1d7446e89d311d6) (w 0x238c1c4834f11c2 0x286447688b10c52 0x189c472862311ce 0x2782284c395071e))) (q (q (w 0x21742b080db0106 0x234c3f4819d07de 0x237446c825b04ba 0x339c26484bd1022) (w 0x239c1a7849711c2 0x1c923aec8b10c46 0x143c0cf83ef13b2 0x1c9631186290a26)) (q (w 0x237426589eb1021 0x97446987e90e4a 0x125c46f88d504b6 0x199428488b106ee) (w 0x2864476875d11d6 0x23a41c7862311ce 0x238c31388e50936 0x235c1ca83890c52)))) (q (q (q (w 0x199428288c28a13 0x1d760048d528e4b 0x21f63f4826b11a5 0x2174461c1890316) (w 0x15f460849d38e4a 0x1ec43e086410d36 0x36c238876f0eda 0x33344718bad1022)) (q (w 0x235c42e841b0c52 0x274c46e854b11b2 0x235447088eb0cca 0x34c4284849711be) (w 0x171c47149d38da6 0x2d3c46b804d0c52 0x33824ecc8e10986 0x238c46c85c716fa))) (q (q (w 0x125c47086291972 0x276446e850511ae 0x274e4748d3113a6 0x47422f845709f5) (w 0x18242f887ad06b6 0x97431d85b50fd2 0x142424b88e10b8e 0x152446e86d31a62)) (q (w 0x22c431488e310ba 0x4743d649d991ae 0x9742f887e909f6 0x2374369863b0b6a) (w 0x18a4471885d0a92 0x351a4f0c8d71162 0x1f243c6856107de 0x115c4f085bf0d36))))) (q (q (q (q (w 0x23ac268866508be 0x217446188b113b2 0x15242a688d711ba 0x142424b89d311b6) (w 0x2312461c8e91a62 0x34c42a4854d13b2 0x22c43d68d4693a7 0x20dc46b885d0242)) (q (w 0x32ac3af853d11ba 0x23845e98509092e 0x2c624ecc60716ea 0x171c3528b0719a6) (w 0x274c46d89d913c3 0x23b450c860717a6 0x230e69888e11186 0x286430389e117a5))) (q (q (w 0x1a8e351863a93a7 0x235a4ecc18510b9 0x237446c85051972 0x1a8c3048b4f19c2) (w 0x125c47089d311da 0x1a8e46188e91a62 0x14144678cb900b1 0x21f202cc6651136)) (q (w 0x2754408819b033a 0x1a6c1c0805911b2 0x1ae42ad87d71396 0x23842828725117e) (w 0x125c46f887f11aa 0xf7c46b40598cca 0x1db451f8d0709b2 0x1c9620d86b90fa2)))) (q (q (q (w 0x34343ebc08311ad 0x20dc0d387e910ba 0x23640bb87250a1a 0x2eb45a485771022) (w 0x117c332805911ba 0x1824303835b11da 0x142424b88e10c02 0x230c4748d310bc2)) (q (w 0x137c097885c80b3 0x17dc3cb839d0dc2 0x7c2be81bd015a 0x341c23886410c8a) (w 0x178443f88d50836 0x20445d788d28e4b 0x15dc25d81a902ee 0x141428688dd106e))) (q (q (w 0x32c084489b89fe 0x35403282cd0072 0x1254451827b0e1e 0x104c2108419051e) (w 0x1bd40de86410c86 0x1e843d187130e42 0x12ec1d9881119de 0x21fc46a88e11692)) (q (w 0x1ae4118849711be 0x21f201cc6650d7a 0x228c13d83f70626 0x190c2108419051e) (w 0x1c4c39081bd0c82 0x156c1dd8cef0f42 0x1ae435e803911ba 0x1c9446c8cf91136)))))) (q (q (q (q (q (w 0x28fc3d78a750f1a 0x1d2437e86eb0eda 0x1f2c3e087c30f92 0x237c46a86650d36) (w 0x18b469885e1092e 0x18ec2df88c311d2 0x23ac02c85dd0b36 0xe628488e10d46)) (q (w 0x292c4628cf90da9 0xe44768bd31956 0x238435188eb00b2 0xe64618d310a12) (w 0xc4c27b811d05e9 0xd6c468845f08ae 0x17e4211820d043a 0x96c46986d50b4e))) (q (q (w 0x18a4471850911c2 0x1f2c37586351162 0x16fc24b86650d36 0x2f4c5378caa80b3) (w 0x313c5d681b080cb 0x7ac4408637026e 0x17c42fa8ce50b72 0x115c27a84f71a66)) (q (w 0x974304835b08be 0x22c402c863b04b6 0x23a424b862911c6 0x1a5c03288ed1186) (w 0x1424698803911b6 0x2b844758a2d11c2 0x230c46b862911c6 0x118422b86588073)))) (q (q (q (w 0x160c211835b00b3 0x92445840658d12 0x1641ad8609152a 0x354434485830b7a) (w 0x34c428488e10072 0x239c31188d68073 0x317201cc0390197 0x343440841098a0a)) (q (w 0x23845a48bad11b2 0x11ec36a428f892e 0x238403284f5191a 0x239c31488e30a12) (w 0x4c43d642cd8c46 0x106646d885d0777 0x23844da8355059a 0xf341e18a9111a2))) (q (q (w 0xffc3f483fb11ba 0x125c01c862311ce 0x9242dd42cd9162 0x13442a6841888f7) (w 0x1b4c2fd847b0b8e 0x237454888d1059a 0xf341e183fb0fd2 0x142424b835507fe)) (q (w 0x239c31488e30072 0x102a166c8b10c46 0x11ee2b4841984ba 0x1a7c165825b11a5) (w 0x188c12e88e689a3 0xb3420585a79162 0x134231bc0390a12 0x217464487091396))))) (q (q (q (q (w 0x20443f4811d0cca 0x101c27b88eb11b2 0x15242618b49175a 0x2c6447488ed0c6e) (w 0xe44da849700ca 0x188c473862911c6 0xd6c22b84611162 0x1964708509059a)) (q (w 0x20c630828f11d1 0x101c40887e90302 0x239c31488e3175a 0x142420c88e10c46) (w 0x236c31188e70072 0x217416680651162 0x239c45882cd08f6 0xe601c85090c46))) (q (q (w 0x474032c21d060d 0xe601c88d6851f 0x34c2166c58300b1 0x62442e40398072) (w 0xb3634482cc88f7 0x23ac4088c6911a5 0x18de53989dc89a3 0x1aea351c0551791)) (q (w 0x117c59f46b98bca 0x1c4e36788ec8deb 0x2d3a390c0db1541 0x1c4a026c4c3009a) (w 0x1d2419d8cbf0616 0x23440cf85610f22 0x96c54887e911a6 0xf9c4da83c307fe)))) (q (q (q (w 0x22c424b860918aa 0x238c2e3804d11ba 0x239431188e70c52 0x1c4e47088d70c4e) (w 0x106462a85f30495 0xdcc612802d0066 0x171c026871319c2 0xe428488e10d06)) (q (w 0x18a4471862711ca 0x235c458862311ce 0x4743d6885c8e27 0xc2c468821d060e) (w 0x1e443a4833b197e 0x1fa41f7819f0ac2 0x23b412d825d11a6 0x1e860ef85b68e4b))) (q (q (w 0x1c923d1c47f0da9 0xd6c22f84611632 0x2394284849711c2 0x22c431188e70c4e) (w 0x12043d1472591ae 0x1c9401c85511896 0x16bc36a44818e26 0x4746a547258bee)) (q (w 0x234c27b885d030e 0xebc46884570fd2 0xf0c4f8840704b6 0x23b4002820d043a) (w 0x2f9c1b985f90c76 0x318434785af0b5a 0x1c4c28488e10daa 0x22c424088dd0e4a))))))) (q (q (q (q (q (q (w 0x18a4471862311ce 0xe446b862711ca 0x1424470872516aa 0x238c31388e50072) (w 0x222d6c8d70c52 0xdcc31d85cb04a2 0x23842d6847f0ad2 0x18a447180390a12)) (q (w 0x239c24088dd1162 0x1fa201cc8d70c46 0x96c12e88d313d6 0xb3440888e90cca) (w 0x181c1ad8bad11da 0x120446e80390c12 0x239c458871311d6 0x18a431188e511c6))) (q (q (w 0x238428488d70c4e 0x115c6374039892e 0x161432f86948903 0x157452084d88a13) (w 0x17e41e383ae8b5b 0x23843ae45af8bfe 0x1c4e0c5885c8d2b 0x5a2392c2591161)) (q (w 0x293205cc1650172 0x160c654475d847a 0xe541ad47a39976 0x1f0e2c182cd19ca) (w 0x21f618380c50605 0x1e244dc3d10bb9 0x228e0b081630486 0x5c245fc2db0d29)))) (q (q (q (w 0x116c33d48c38242 0x65441748c58c96 0x274e53784f6919f 0x9c23dfc7bf0d55) (w 0x2b9414e49e18cfa 0x1ac433182b30c82 0x7644f149eb8d56 0x28f62da85bd0b7e)) (q (w 0x102a520caf30c81 0x117c27b4a738786 0x2c0419d4aa186b6 0x2bce643849295cb) (w 0x1982580c0c10385 0x10dc59d4b3f850e 0x2df610d8c1496eb 0xaba550cb8d1541))) (q (q (w 0x6fc1254baf83d2 0x7fc0f74c118382 0x29620f7c5b50b7a 0x64c19d41f183e2) (w 0x4ac2fb4c4b8622 0xc24478412b8bfe 0xd6a627c27504f2 0xf442a04c6986d6)) (q (w 0x1912636c6cd0d96 0x2b2c4c74c6f84f2 0xa6613c8298990f 0x324e1ca838b0925) (w 0x1872654c6c50cf9 0xb42de4cb9848a 0xdac5504ccd8056 0x16da550c495091e))))) (q (q (q (q (w 0x185c3674cd38b8e 0x33be3378bca8c2f 0xf142fe82f9050d 0x33e630686c90d96) (w 0x1b2c27382f90bf9 0x13b436a4d338d92 0x1b5427086cc9a8f 0xa1c6a385ff05f2)) (q (w 0x32467c8ce10de6 0x164337865b0cb2 0x12ec17144e18d02 0x34cc18e86f30a52) (w 0x165c64382870d96 0x1a5c02c84e103a6 0x196c32c80c919f2 0x1b2a270c66f0d02))) (q (q (w 0x165442c860f0642 0x13845c486ab050e 0x19bc32d86590192 0xf1c2ff44e18d02) (w 0x87401a4cf98bf2 0x196406482871a67 0x11c26a5c6810cb6 0x6243f64d5381ce)) (q (w 0x33e26aac90f10c2 0x16541ca835b1a96 0x315a6a5c68100b2 0x85c2fe4d578d02) (w 0x134c17088590c22 0x134e1a783570752 0x355c2698d470eed 0xa1c02c84e1086a)))) (q (q (q (w 0x19640648d4b0d5a 0x1bca269c6810cb6 0x16432c84d3157a 0x47c41f44d38d02) (w 0x213a2fec8f110ca 0x2af647f8873023e 0x351e4bb86231271 0x239a6a5c5170ab9)) (q (w 0x8043564d578c46 0x21641ad85d91ab3 0x17dc2ff82170b2e 0x1bcc21184ed050e) (w 0x16426986d508ee 0x1a0432d86590192 0x356e30585f889a7 0x85c6aec2410bf1))) (q (q (w 0x3241438b8910b2 0x134c35585950cb6 0x2e7a269c6810cb2 0x32e41834d5f81ce) (w 0x1e3a65cccf90bf2 0x35864c5800d0012 0x358e129824d0011 0x3596129824d10b1)) (q (w 0x220a6b3c86d001d 0x35a647c800d0012 0x21b400680090eb1 0x12845e24d679ace) (w 0x35a60078d689ad7 0x35b627484590881 0x35be36584630cf5 0x3c4434d718d9e)))))) (q (q (q (q (q (w 0x35ce4898009001a 0x35d60f380f10561 0x35de32d8bb70cfd 0x1a7a252c6650949) (w 0x1a442de47c58f8a 0x35ee2aa83729af3 0x16da6bec5830b79 0x35bc66b4d7f8b06)) (q (w 0x35aa6b7c3210c1e 0xc846754d6b8836 0x360e22c843c9b03 0x44a597cb2f0cf5) (w 0x22cc3644d85807e 0x92c10982269167 0x361e30785f8844f 0x8f41834d898426))) (q (q (w 0x19e26c6c2111b17 0xfe44a14679965e 0x141c42a4b2f87de 0x79c1254d8f8a0a) (w 0x25ac257881c9b23 0x15dc1e781689b27 0x79c1584d958a6e 0x14145e24d978d26)) (q (w 0x210c28b896c9b33 0x2ccc4a24d8f9b1e 0x366e33786ca9667 0x10523b8c7711a09) (w 0x186220ac3a5073e 0x8742d74d9d87a2 0x368610e85fe9b3f 0x31ea284c6890a11)))) (q (q (q (w 0x16546124c7b8cc6 0x15da6d1c59306a6 0xd442a34da5879e 0x152c5164547869e) (w 0x1b2c6ce86cc9b4f 0x1a2c2748d829b3b 0x10f26d4c65b0cbe 0xd6a6d5c5490a96)) (q (w 0x359a6d6c3fd0806 0x9446b34daf8476 0x29bc2a04db184ae 0x118c5dd83cb1496) (w 0x36d61098d5a9b67 0x1ab435783951865 0x11841a88c349b6f 0x13e261acdb70cfa))) (q (q (w 0x10426dbc3ad0276 0x102a207c40f069e 0xfb42af441186aa 0x36ee02181129b73) (w 0x30b61a88b671859 0x1b3a69cc54b1a71 0x2e726d9c6cb1b66 0x36c442d4dbd8a92)) (q (w 0x37065b385729b7f 0x1b2a6e1c2d71a59 0x96c42d4dc58c0e 0x37261d184dc9b8f) (w 0x30f2202c40506b5 0x4f427b4c3d8a96 0x3736109885a9b97 0x110466e800706e9))))) (q (q (q (q (w 0xe541c4849a9b9f 0xa1c005812a9ba3 0x359c6e9c1e303be 0x160c344866117e2) (w 0x375e0ef885a9bab 0x375c2db4dd99ace 0x376e2e785b69baf 0x17fc6eec21f10b5)) (q (w 0x172c6e985b69bbf 0x1e8c11d8bf11ace 0x160c3448cbb0bfe 0x378610285b69ba7) (w 0x29ea550c54d1541 0x88c0ef85b70b96 0x1b42c186891ace 0x1b3c1aa8c3a9bc7))) (q (q (w 0xdcc5508b31075e 0x8dc1098cc50716 0x3140608de303a2 0x21b400380c90506) (w 0x1b42fa85830d12 0x379610482ae9bc7 0x37946e6cdcd1acd 0xcc0188c25050e)) (q (w 0x378c3ac837106de 0x378e03685830d12 0x28066f182eb1401 0x378e1b980070879) (w 0x37961b884390eb1 0x379e1ad83a91bc5 0xdbc621843b0eb1 0x2edc6f28de7069e)))) (q (q (q (w 0x17d40368a010cc2 0x28062c1868910da 0x336c21d83ad0eb1 0x30ec3078dd899b7) (w 0xdac1b7855519b6 0x17e4344886d06a2 0x37662c18a0119f2 0x3140608aa106e5)) (q (w 0x356c2ef4de9800e 0xdc40f28c2503a2 0x19643398de90eb2 0x2edc2fc83ad085e) (w 0x280467c8dd906b6 0x37a6344858310da 0x17e46f5c2411acd 0x172c6eb4ded8b06))) (q (q (w 0x332c6f681d10c3a 0x37a41d7800506e6 0x17e467c8dd906b6 0x160c344886d1402) (w 0x2edc6658dd29403 0x374e2c1868906aa 0x375e2c18a011bbd 0x37946e98ce31875)) (q (w 0x160c344886d06e2 0x30ea6e9ca011976 0x1a241ad8de30c1a 0x8ec0f24dd98b06) (w 0x160c1aa85ff1976 0x181c53d4ddf8d12 0xdcc6ec8ddf1bd3 0x32ec4368dd71ba6)))))))) (q (q (q (q (q (q (q (w 0x19cc0f24dd99402 0x1a241aa842f0cb2 0xd6c2118a7a83cb 0x8ec436837303ca) (w 0x160c50085ff1976 0x1a46e941e59bb2 0x17fc6ec81e5167a 0x13ea0f2c5831402)) (q (w 0x198461d80c50d82 0x279259ec43b0cb2 0x45c40489e58952 0x19842098d2f017a) (w 0x77c42e812b050a 0x1a246b381fb03c6 0x160c2ff8cbb0476 0x1d6459e86f30cc6))) (q (q (w 0xe342aa88671bae 0xd441c4836b06de 0x21dc5008cbb03ca 0x7962c1868910da) (w 0x8ec142cc191acd 0xdbc66d8cbb0bfe 0x19c42c1834f0712 0x173c6d74a0183ca)) (q (w 0x379c6128cf91976 0x21b46f28a0106b6 0x79433885830d12 0x16dc0198dd49403) (w 0x32ec11d8d670b9e 0x2cf60f285830d12 0x331401982830eb1 0xa1a6d7c6890b6e)))) (q (q (q (w 0x315453d4dd3855e 0x33e459e83c3078e 0x794338886d06b6 0x36d453d43c78b06) (w 0xa142c181d11b5e 0x19841e383890b9a 0x7942c186891402 0x379c2768bee850b)) (q (w 0x19641138ae10256 0x134a1e3c5830d12 0x173c6b383c70502 0xdbc6668033184a) (w 0x196c6f280c90eb2 0x1a2443682850cb2 0x3572142c1e50b06 0x359c2c182850432))) (q (q (w 0x8662c181e517d2 0xd6c1c48c191bd5 0xa1c5f885f919f2 0x142c1886d0ce2) (w 0x8640f282850016 0x7942c1821909a6 0xd6c1b58cda83cb 0x1443685ff19f2)) (q (w 0x7945db8661050a 0xa146ee86890b06 0x18242e4835a83cb 0x16f40ff8dcc8433) (w 0x79424d85830d12 0xa146f485f8850b 0x90430e436f8b06 0xa142fc836f19f2))))) (q (q (q (q (w 0x356c6b3436f8b06 0x1a242de81ff06de 0x160c14281e50936 0xa162e6835a83cb) (w 0x204a1b7c06b0291 0x20421e3c9030952 0x34aa500c8eb0952 0xe442ef4b3d8836)) (q (w 0x2fc61698d2c97d3 0x336e25084a9103d 0x336c41584a312f1 0x2534257881a99b7) (w 0xd441aa840c9b5f 0x336c6d789589b9b 0x2064251893499b7 0x2a3e5478a2e9b5f))) (q (q (w 0xabc15580c10519 0x375e1c980469bab 0x37661ad83930af1 0x1e26eec3251acd) (w 0x5a4367805d07a6 0x2eb451b4ddf82c6 0x32b43234de5869e 0x19826f3c41b1a0a)) (q (w 0x5e44604de98d02 0x300e16f8c029183 0x11a3b0c71f0ec1 0x67c4354deb871a) (w 0x286a503ca070fc2 0x2d242bc4ded8a4a 0x1bd625b86f49bdf 0x2c726f8c32d0d9d)))) (q (q (q (w 0x164c58f4b1d8b26 0x161e2c98586963f 0x12022c0c2410b01 0x118c654447d88fa) (w 0x32a60638d6c8903 0x30ca694c0611a51 0x15345284c338b2a 0x22fe16888be94a3)) (q (w 0x2a4a503ca071aa9 0x19cc6204a938d02 0x33be3468cee9883 0x316242cc00f10b1) (w 0x3e46cb4c598d0e 0x16262c985889aab 0x320255ac3531569 0x165c10c4c8182f2))) (q (q (w 0x30ee5628c3a8433 0x109261ec6851879 0x128c6764425868e 0xd161a2834a99db) (w 0x34ea0f8c69303e1 0x16342e0434b832e 0x1f0e34487c28b83 0x24604880050125)) (q (w 0x2df2049c5491689 0xd3c5eb4b458016 0x1d3e0ce874e96fb 0x2225a6c54b1699) (w 0x19ea044c6dd0dde 0x23e46b446ef8c9a 0x33260148cc897af 0x2b7a69dc1e719a9)))))) (q (q (q (q (q (w 0x19944f94d69862e 0x13fc27b49f39a0e 0x1a242c18c229adb 0xfbc4024c238936) (w 0xfbc41f4d979292 0xf0c1d74df38fbe 0x37de2cb8c429beb 0x37ee2c98df986ae)) (q (w 0x21aa6fec3750925 0x1a341464dff8ac2 0x177a700c2af0552 0x1cea701c5b70aaa) (w 0x10342b94e05948e 0x381e1a8835508b2 0x17e42fb806d0445 0x34623380d09c13))) (q (q (w 0xfc63fa83f11271 0x1cea5d7c691175d 0x33e430e4e0b862a 0x2cf450b4e0d8bf2) (w 0x3c6084e0f89fe 0x94c6b1800d1c23 0x3c3cd4e13849a 0x38564c78009001a)) (q (w 0x137a6bdcd7b0b79 0x2fc0a14e178746 0x31e452386bc9c33 0x386e031808e948f) (w 0x296270ec0bf0609 0xa046bb4e1f81ea 0x185433c83349c43 0x388e29b8b488cf3)))) (q (q (q (w 0x325e090850d192d 0x263c4c586651325 0x29243328d609327 0x24006800f0f36) (w 0x8742fc49939326 0x3400781c49c4b 0x380a713c5930012 0x6fa714c69103d2)) (q (w 0x19944d34e2b801e 0x14344b54e2d9356 0x1ac0a14e2f90a6 0x3412718c87d060e) (w 0x280446c4e3381b6 0x327e2a58c9e9403 0x38d634584350cb1 0x38de345843517f9))) (q (q (w 0x216271cc68d0cb9 0x38ee1848307063e 0xab271ec08d0495 0x38fe1408677005e) (w 0x2d0a720c55d10d5 0x125624784950712 0x359a721c4a91a09 0x340c33d4e458642)) (q (w 0x16ea681cd9d1ae2 0xaba723c58506e2 0x1ac2724c02b0052 0x1912725c391071e) (w 0x8f41814e4d995a 0x394605f83089c9f 0x35c2586cb0d13e9 0x3832681cd030482))))) (q (q (q (q (w 0x3dc52c4d5d9aba 0x394e0f482aa94b3 0x104c6b64e558d22 0xabc0f188589caf) (w 0x35ea72cc691055a 0x31ec35e4e5b83c6 0x28ac39d4c7b89b6 0x34845f84a2b8aba)) (q (w 0x3976310886e97e3 0x397e43a81e510e1 0x6b42ba820302b9 0x12a406e89e29cc3) (w 0xb7420e49e38582 0x399613c829a9cc7 0x389a733c2011c4d 0xb5c7134e639cc6))) (q (q (w 0x39ae17186ae9cd3 0x2084006800f1019 0x1ea2736c8210012 0x260c007800d0012) (w 0xb540ee82ae9cdf 0x84443e4e718da6 0x3c00481c09ce7 0x39de7138d769ceb)) (q (w 0x223273cc54d126d 0x24f4007800d0012 0x39f608f88429cf7 0xd273fc171140a) (w 0x96c6184e8184b6 0x3a0e3d987089863 0x3a16340866f0d59 0x39f2743c627127d)))) (q (q (q (w 0x189447d4e7d8262 0x3a2e18e86ca9d13 0x3a3607380d91035 0x3400780091129) (w 0x49c098882e9d1f 0x3a4e09088389d23 0x204c42f80db11e5 0x204406d88d89d2b)) (q (w 0x6143fa48d99d1a 0x340084e978302 0x3a6e257855a9d33 0x1e12747c9711d1d) (w 0x25fc006800f0012 0x35860078d609d3b 0x10d45c6849509ed 0xe3c5284e9f8a9a))) (q (q (w 0x39c14e4ea1870e 0x361e10b8d869d47 0x3a9615d81830671 0x394a753c3d30c39) (w 0x2e4c63c4e538da6 0x31be20d8c6e9d53 0x9f433587270f79 0x27402347278522)) (q (w 0x1654355409d8726 0x2c14347bd8b32 0x208c0c1886e9d57 0xc5c2868a469d5b) (w 0x3abe1708e7a948f 0x137271cc2811c71 0x189c49a4d0f9a1e 0x1e943024eb192a6))))))) (q (q (q (q (q (q (w 0x3ace3a48c208f4b 0x308275ac50f0ea9 0x143c3ab4c218596 0xeb42ff4eb78a26) (w 0x2f862568be09d73 0x375275ac5131d69 0x8147014ebb8c7a 0xadc3724ebd8b6e)) (q (w 0x86c72742b7857e 0x3afe09a8a2e9c9f 0x35ea760c55506b5 0x7e46624ec3999a) (w 0x3b1e09686d69d8b 0x1aba20ec5c70839 0x77c6ed4ec9899a 0x33ca765c5831bb7))) (q (q (w 0x18944a8470f8e1e 0x95c128888e99e7 0x18241d485fa9d9b 0x125c27f857a9d9f) (w 0x15d42998dac9da3 0x31c45d68ed38af2 0x19845db843c9dab 0x3b660ec829e9daf)) (q (w 0x2d9a212c37f0849 0x2a5c63d4edb98ca 0x3b344aa4c7b94ea 0x1b5a76ec9350c46) (w 0xdfc3a64edf81c6 0x12c22a80a70032 0x15742af86bd077a 0x5440a7817102de)))) (q (q (q (w 0x1c0c374878d0fa2 0x145c17987390e66 0xcf2025c315023e 0xef61fc837f9466) (w 0x2ec21fcc23f02bd 0xf345d644559726 0x3b8e2a484f69dc3 0x15d2772cdad0af5)) (q (w 0x2c62773cccf0986 0x13146d64ee98cc6 0x1b32775c5750aee 0x1ccc5934eed8cde) (w 0x4a47634eef8e7e 0x3b7e06f8ede9d8f 0x2d3a778cb4f146d 0x3bce2bb85790a6e))) (q (q (w 0x138245dcedd1175 0x13cc2ff4ef58b06 0x3bde064828689e7 0x1a242c186731d81) (w 0x3be646c88669d83 0x36a632f80c71b51 0x15dc2ba8ee117cd 0x292c2ba4ee18a46)) (q (w 0x14140988c7a9df7 0x3bfe2c18d7a9dfb 0x3bf60988a5b1df9 0x17ea780c2130bf5) (w 0x1012781c2350482 0x15fc32343ff87fe 0x15fe0768a2e880b 0x2a1474283950135))))) (q (q (q (q (w 0x3bb41ca8bba8137 0x306a782ca851d0a 0x3b0260dc6910412 0x1a445ef4ec18c1a) (w 0x175e2eb835a97bf 0x3752783c73f0675 0x6ac7754f0983ba 0x3c2e0338f029dd7)) (q (w 0x3c36428866510a9 0x3c3e4d18627128d 0x280e5018ac71329 0x2512563c2bd0671) (w 0x20da788c9a10c4e 0x14144b54f13857a 0x189c4724f159362 0xce435b869e9e2f))) (q (q (w 0x189c48b46b78f82 0x106c3224f199212 0x1e1431287a89e37 0x317e10d8c5e8f53) (w 0xac278ec35d0b75 0x3c004800d037e 0x251a78fc6d310b2 0x15742af84a107de)) (q (w 0x1b7437f81329e43 0x91411d83068267 0x3c8e0f48d7a8dff 0x3c961a1834708e9) (w 0x3972793c24b0069 0x2a96552887303ca 0x39760738a6b17e9 0x33e2794c5050d79)))) (q (q (q (w 0x18442fd4f2b8b06 0x3cb618b883e8c23 0x3cbe55681e51555 0x38f2798c3dd0ac1) (w 0x195c2694e3d843a 0x7644fa46578ca6 0x127c1f58ba69e67 0x85c3084f3586be)) (q (w 0x3ce612e89189e6f 0x3b6638486e71db1 0x200a79dc4a10ab9 0x3c86790855d0942) (w 0x187e313861f1285 0x3cf64298df318cd 0x145c4d88d9718cd 0x239a790cf211e7a))) (q (q (w 0x11a79ec8e30b8e 0xfb43ff4f3f8732 0x2dba7a0cb2f0fe2 0x188c4274b6f846a) (w 0x3d1620d8c789e87 0x25fa7a3c1dd0069 0x165449e8c250c52 0x16ea7a4c59306a6)) (q (w 0x5541824f4b8b9e 0xfbc49b415582b2 0x3d362ae85610a0a 0x34f657f8d3d1021) (w 0x2bfe57f8b391029 0x11ac46c80dd1011 0x3d3e31388249673 0x1b4c7a8c1dd1819)))))) (q (q (q (q (q (w 0x39d60068e749ea7 0x50a7aac6d30f79 0x327abc00f001a 0x3d6e5458f598642) (w 0x3d764d486071345 0x1b4c15682d51e3d 0x3d865328b2c9ebf 0x17e24c5c98b1ac1)) (q (w 0x23327b1ce271cea 0xeb42fd48cd8642 0x3d9e0df82aa9ecb 0x29827b4c009001a) (w 0x3dae1ab83590a82 0x3db640285050fe5 0x3dbe42783171355 0x259a7b8c0630285))) (q (q (w 0xc227b9c84f0242 0x230a7bac8591cea 0x3d5c184445588aa 0x14443ab4f779cea) (w 0x21647af45158a2a 0x3dee2e389629ef3 0x1a6a7bec1e31ba9 0x24627bfc5910b1a)) (q (w 0x171c3584cd999b2 0x252c07388da9f03 0x181c1318f629f07 0x301660287749f0b) (w 0x3afa7c3c215060d 0x1d40b24ebf8272 0x1400381429f13 0x1bfc10b85f89f17)))) (q (q (q (w 0x3dde42c8f768dff 0xc7c183823902bd 0x3e1e18f8f869f1b 0x3a66004800f1d31) (w 0x28827c7c7051659 0xc847ba4a218da6 0x1400381489eeb 0x3e4e03b81609f23)) (q (w 0x1ac27c4c32b1f11 0x2e41b74f958baa 0x33c0b0436f87aa 0xcac29e86169f2f) (w 0x1b4c42c8f688c2f 0x4ec09b888c9ed3 0x3d9e0e18f669f33 0xdd20fec1fd055d))) (q (q (w 0x3e6e1d78491000a 0x3e767bc82d51cb1 0x3d7a075c6f701d5 0xcac6cd46f78502) (w 0x160c72d4f5f8c1e 0xebc2fd4e5b8da6 0x153430b82170c1e 0x8240fd85b68c2f)) (q (w 0xdbc0b24f9f8da6 0x3b0e3698ec286df 0x3e527d0c37d0ded 0x250a7cac6d305c2) (w 0x214a301c9410c06 0xaf44a34f139e26 0xaf470a4fa391ae 0x3c3ca4fa58d2a))))) (q (q (q (q (w 0x2f5a7d3c00d0012 0x3c3c94fa98656 0x20fa7d5c00d0012 0x106c3234fad832e) (w 0x90c0b04faf84f2 0x8dc7044fb1865e 0x3bdc32d4fb38bf2 0x396a77bc6d30cb2)) (q (w 0x19443654b87970e 0x7f408c4e5b8606 0x9142fc41fd85aa 0x3ede20984fa9f6b) (w 0x337a7dcc4e30d9d 0x140c1a28bc906c6 0x106c26d84df0a02 0x3eee0bf883a99bf))) (q (q (w 0x193a309c61318a9 0x8d473a464f8da6 0x389a7dfc2051f7b 0x6243ef4fc1864e) (w 0x216476b4fc382fe 0x39de42c8e769f8b 0x3f1e7bb854d111d 0x3da273bc6d31ced)) (q (w 0x233c3f04f69801e 0x188c47f48cf9f86 0x3f260bf8bb89f87 0x389c2d78df91ce9) (w 0x3f2e0bd88449bf3 0x50a7e6c3ad0399 0x24627e7c3051516 0x20527e8c827033a)))) (q (q (q (w 0x20227e9c18b030a 0x3f120cec18b033a 0x224a7e2c00f1c4e 0x3f56007800d0012) (w 0x3f5e0c2817f100d 0x3f5c4048191105d 0x3eae4c38faa9faf 0x3f6640c84af128d)) (q (w 0x1f727eac9611fa9 0x3f641f78803095e 0x2baa7edc55d0abe 0x3f7653c88591cea) (w 0x26c274cc7f91d31 0x2e3a7efc82d095e 0x214a7f0c8190bfa 0x145c4a44fe38a2e))) (q (q (w 0x14146cb4fe5907e 0x213a7f3c5610aba 0x3f7a7f4c9ab0a2e 0x3eaa7efcfdb0a0a) (w 0x26c27f5c25f04d6 0x3f7c7f34fe39fc6 0x6240cd88089fbf 0x1f840c287dc8337)) (q (w 0x128c411419b8336 0x358673b8d609fdb 0x24dc2828b8b1385 0x21645494b8b91e2) (w 0x3fbe3038e089cef 0x3fc66828a651385 0x2dea7f9c31906f9 0x4244cc4ff58052))))))))) (q (q (q (q (q (q (q (q (w 0x258c4ce88991256 0x2c1c58f8f7c8213 0x25b46c98f4c9fef 0x364e7ed8fdf1eda) (w 0xcfe192833f07f1 0xfe64a48fd91715 0x2e2e482813112d9 0x7127a6c3cb0a7d)) (q (w 0x3df27b6c0f701f2 0x240f84f7d8d22 0x2471541f190b2 0x34746ce4e2b801a) (w 0x131e19384c69a3b 0xab415781f910b1 0x7c26cec31d14f2 0x120c5bb41f1859e))) (q (q (w 0x62474c44838062 0x3f7e09088f496ef 0xc941a04ff99072 0x45422e8c5a9ff7) (w 0x387e07a8e1f091e 0x3ff65dc89c31085 0x3ffe34881e31bc1 0x25527d3c8491f4d)) (q (w 0x272800c8270946 0x91c753409d8046 0x38de2a68e369d4f 0x3e1a59cc2951671) (w 0x9947f54f878272 0x3ea61918fa89fd7 0x3b2a616c3531859 0x30470e4ecb8d06)))) (q (q (q (w 0x391e2c38e469c3b 0x3a7a730c2db1cc1 0x3e1c30b4e9f8d16 0x33c61a98cf08c2f) (w 0x32ca703c4571c0d 0x163c3874cb38b1e 0x3b062cc8ec08e1f 0x2a8276ac1a11da9)) (q (w 0x5fc0254aa18d1e 0x2fc61698bf08097 0x30d270fc6931c3d 0x15247704c359596) (w 0x160c34486589dc3 0x38fe3468e3ea007 0x287a5e5c68d1795 0xd4c6f24a1f8d22))) (q (q (w 0xe3e1c78cf09bcb 0x2fe2678c68d1c41 0xd442084bf9832e 0x24c468389228823) (w 0x38b45ac49318686 0x388641389a912aa 0x2bca802c1c30611 0x39d2579ccc9005a)) (q (w 0x7c46ce50078476 0x7c618e8a790d26 0x179a6cec6eb05e5 0x1bca2f3ca970f62) (w 0x36c5dc50098a46 0x1eae18a87aaa017 0x20e2152c2a50605 0x1f7a806c8f50a1a))))) (q (q (q (q (w 0x5ec461500f8302 0x2efe5df8808a023 0x404e4398179109d 0x32362bb89f11919) (w 0x36b480acbad0af1 0x147e775851f0a42 0x403e5df8179201d 0x405e2ba84c5199d)) (q (w 0x3832792cf251245 0x6fc6bd5019848a 0x406e004800d001e 0x8d47ee501d9c4e) (w 0x15da80fc31d13f2 0x402453050218a46 0x280a804c59906b2 0x94c01a50238d22))) (q (q (w 0x409e13f81c2a04b 0x23ce47984a111ed 0x26cc4cb86291285 0x213a815ccb72053) (w 0x40b641388732016 0x2672817ce812055 0x2662818c9a50c4a 0x254a4d0c9a10c4a)) (q (w 0x29d46a24cf399e6 0x25cc31489389a8b 0x40d63148948a067 0x1afc35d85171e19) (w 0x20c31487faa06f 0x40d681a899ca073 0x233c3fa8fcb10d5 0x15e46eb811a919f)))) (q (q (q (w 0x30c61338c309baf 0x3f2e4aa902d11fd 0x40b64bd84a112b5 0x23f2809d013104d) (w 0x18944264e899d12 0x18944b2503b9096 0x5cc6ff503d92c6 0x1f2c3e4870d0f1a)) (q (w 0x37fe0bc88448f93 0x258a81fc1811005 0x31f469550418a0a 0x410e3998a3f05e6) (w 0x38a2822c24d0069 0x10d427a50479ffe 0x412e08f82f2a093 0x5e4428504d862a))) (q (q (w 0x2d245b2504f9052 0x382a5b2c3fd1b5a 0x6343f04e0b8a1a 0x6368078bbf105e) (w 0x39b47d381791acd 0x3a3a5dfc18d04be 0x403e4478e150942 0x145628a807f0dc5)) (q (w 0x3a72828cfe110c9 0x12844bb46218c42 0x240a829c9a912aa 0x3a0481448f391e6) (w 0x340c167901ea0ab 0x1b3a167c31d0682 0x14e419485770b02 0x296613f8a589a07)))))) (q (q (q (q (q (w 0x39d282bc1890a89 0x167457750598422 0x7047064aef8e12 0x2a3607b8a8ca0b7) (w 0x3f4e7e9819d10c1 0x1a345ed85851aed 0x2d7c5bd505d8502 0x21ca5afc2810d1a)) (q (w 0x3d4547505f8316 0x141414b8f28951f 0x128451188ba852f 0xac40648cd49e53) (w 0x3b5c36284f8a0c3 0xc242c2806d1796 0xc1a5edcbdb060a 0x80433b4f599eb2))) (q (q (w 0xc840a08f5703ba 0xa0410d89f90612 0x1a341408bda9eaf 0x3d6410a800c97b7) (w 0x2f6e0058bda9eb3 0xc1c182827f0381 0x15fe07a857ea0c7 0x13e420984ff15a1)) (q (w 0x3eec43044fd89fa 0x22ec349848e95a3 0x20327ddc4970942 0x3ae22bfc0bf0afe) (w 0x10ac32e5065843e 0x2036547880ca0cf 0x2a3e10e827f0611 0x2fec2b0863118e5)))) (q (q (q (w 0x73408082e898e7 0x11ac349880d1ece 0x65c0c5882e901b 0x1d62568cad11ecf) (w 0x62c43250698316 0x14bc27b506b9212 0x24540c5886ea0db 0x41a68348886a0df)) (q (w 0x442838c32320c5 0x1f9a57bc11515ee 0x41723f3c68d0506 0xd944a24bdb97b6) (w 0xd4422b8dfca0bb 0x356c1984dfd8882 0x41ce1108b13060e 0x41d648a8625122d))) (q (q (w 0x141c0908d6b19e5 0x40bc83989a12076 0x24fa6b5cbdb160e 0x13641ef89410c4a) (w 0x1e1c3b68a3f1a0e 0x317a839c41b0aba 0x41cc28290310646 0xd44d08cf30942)) (q (w 0x95c01a507797b6 0x356c2cb800d20f3 0x35ac83b82210bf2 0x2f6c5838aab2052) (w 0x35ae314893697b7 0x288c5ed907792c6 0x101620d840497b7 0x2a3e547821d2009))))) (q (q (q (q (w 0x341c32085a31329 0x1e243b687af0bce 0x199420d855d0f0e 0x33cc81889a10a0a) (w 0x40162508cf28bcf 0x215c00145e78bce 0xc2c61080e90df2 0x484091801f20c6)) (q (w 0x2f144988d07024a 0x1dc420d87490eda 0x268481d87910f0e 0x7e14a855d19e6) (w 0x41d400f85072075 0x40bc01a8bdb151e 0x2f6c54785e720e2 0xd45479005006a))) (q (q (w 0x7e38a8a2317b6 0x2a3c81e40e9917a 0x7e00f8bdb01d2 0x3414239905d1331) (w 0x48e6fe8b3a81d3 0x49631286291281 0x4960928e871329 0x337a2f3c2c90679)) (q (w 0x23c44a2888b0262 0xeec3fd46f98c52 0x39437c88fb0212 0x272c7bf80e91556) (w 0x1e1c3c5876d147e 0x12445d84a11fce 0x40e40b940e98bc2 0x2aac3c883f90e1a)))) (q (q (q (w 0x18a47ec41099fce 0x35407a8109137a 0x97407486930246 0xd4092821f1626) (w 0x7c8148551160e 0x227c1ad40e98016 0x26f431288248213 0x3a638a80e88247)) (q (w 0x3fbc58982370cf1 0xa5e18982968777 0x1be64ce83f98cca 0x220c3c783f91491) (w 0x167434d43f9910e 0x1db44e58d070ee3 0x14142ae87870f16 0x23ec48089050cca))) (q (q (w 0xa5c48448578942 0xa5e31489491666 0x40bc45d88570942 0x1be448a4883803e) (w 0x22ec42b84a11106 0x1a8a37cc01f205e 0x281461c86bf076e 0x28fc53a89c301ca)) (q (w 0x1e1c3c488750e1a 0x1414189855d0f22 0x266445289af0c52 0x29442b86f91236) (w 0x4942f084a107f2 0x40bc00f80e91176 0x23ec31488f08d47 0x17dc65583ae8df3))))))) (q (q (q (q (q (q (w 0x30e443a48838c0e 0x16b43c3841b147e 0x1be444184ff0aba 0x1a8c30385f7073a) (w 0x7c45d84a1024a 0x288c583902901d2 0x418a00fd0770e2a 0x189474e40e99a6e)) (q (w 0x95c6c68e6f0d47 0x24c63498a8c913f 0x227e814889f0069 0xd4547821d1d71) (w 0x227e00f8b07113e 0x13e430084ff1a4d 0x18a448449af8bee 0x272c3b8846e937b))) (q (q (w 0x32fc39f87430eda 0x18a444684371176 0x29045f147718826 0x3ad43cb879d037a) (w 0x1e14218835b06ee 0x1dc4495897d12fe 0x28ac332862d0826 0x28ac6b686f90626)) (q (w 0x26bc1d686f90626 0x10c621185e10cca 0x10c44cc86291289 0x40d45608125160e) (w 0x1dc60648c168863 0x40a400f889f0861 0x2c62218cf29205e 0xe3408b48c5918a)))) (q (q (q (w 0x231409243898712 0x40a421886d509ee 0x2c0c81d48c5803e 0x13fc29790751d12) (w 0x20fc18882f49333 0xbd24d7c9090bfa 0x18a448a8ab11592 0x2c4c10686f9135e)) (q (w 0x15743c886eb1332 0x128446284ff0a5e 0x10c436a86931176 0x40a48178b07113e) (w 0x401200fc715003e 0x41cc4d044319446 0x22ec83b90310a0a 0x224a44fcf291446))) (q (q (w 0x5043d443f987f2 0x145c41d48c5827e 0xd2c81d4915923e 0x266609d903120ea) (w 0x40ec3328aaf1a49 0x26848188e8920ea 0x23144cc87a9026e 0x6cc1598e1e9333)) (q (w 0xc4c28b825d15be 0x40ec09180350cca 0x26848188e8920ea 0x22ec25785510276) (w 0x1ea424b902f0942 0x125c25088bb1262 0x40bc44f88c51332 0x3662091c01f2052))))) (q (q (q (q (w 0x292451781b38836 0x25b2449c8930f1e 0x180418584dd206e 0x17fc2fc887d073a) (w 0x28fc53a8035043a 0x363c2ae87870f12 0x2c2c08e8893026a 0x28ec4204789960e)) (q (w 0x252c75f890b12ae 0x288c3c4902d0942 0x7c0918551205e 0x145c2508a2a8f13) (w 0x29244438a2f062e 0x4fc3ca880d0f1e 0x40bc5858789027a 0x1e260918b07003e))) (q (q (w 0x48c5838b0b003d 0x246c0d9891e8f1f 0xdc14b899c8367 0x22ec08e88570366) (w 0x7c817878920ee 0xdc3498b3a806f 0x1e3c1fc80c7017e 0xde00f902f0f12)) (q (w 0x15fc7dd80c71019 0xdc25084af1176 0xde00f902f0f1e 0x6ce3c286291119) (w 0x20ec48a83151455 0xa5e477891b123e 0x20fa1fcc3171a49 0x2036425878f8c52)))) (q (q (q (w 0xd2c78643f987f2 0x4dc14b903507f2 0x6ce5838b0b0366 0x24c47dd81c109e5) (w 0x128425788bb0afe 0xdc58581b3092e 0x7c81781230f12 0x41cc6794037960e)) (q (w 0x40ec36a85070d26 0x1ea409c903d1342 0x2c2c0e04123803e 0x40a409181b39626) (w 0x48e01b8b07003e 0x1a4c5e2841b19e5 0x268481d86d50a0e 0xbf46b84297a07a))) (q (q (w 0xbf658386071626 0x40a40918135052e 0x10c401b801f023a 0xdc00f902905fa) (w 0x5040d987a88247 0x2c1c00f8123027e 0x220a091d029006e 0x181c58585f71656)) (q (w 0xdc583801f024a 0x4dc19641b3a052 0x94427581c10d9e 0x2c4c1dd8b0b0bee) (w 0x48c0d981250c0e 0x40a48178b07006e 0x198200fc715003e 0x219201bc0c5018e)))))) (q (q (q (q (q (w 0x2b02091c8711b92 0x14fa0d9caab0316 0x26f483742979702 0x2aaa17ed02f003e) (w 0x7e00f82fd0316 0xbf6436818b1225 0xd2e39a83131df9 0xbca1fcc629128d)) (q (w 0x1d1c39c833913da 0xfe61fc899a8863 0x2062275c1a91a05 0x80482c44f38306) (w 0x1c579457f8496 0xd3c3068c528f13 0x215e30186ba8f53 0x419a441c21b0611))) (q (q (w 0x10e433048938ce6 0x18ea44fc68d0506 0x2dd2462c5950b2e 0x2c92498c69301ee) (w 0x41344784957886e 0x2f9a4ccc865107e 0x268625c8b49079a 0x2c9a4d7cc1b1ef9)) (q (w 0xacc73247c78f8e 0x27b669985f8937b 0x17fa511cb391df1 0xf442fb4a2f9c62) (w 0x10d40494a3b878a 0x12c4530875f1692 0x29060e7905a8127 0x7360df81cd1c05)))) (q (q (q (w 0xc5c524c66515bd 0x2ac61b6848c951b 0x1ea520c1c51481 0x31a4528407b847e) (w 0x2bce25d857494a3 0xcf2581c2e30d61 0xe1c2454ad795ae 0x2dd64c3835a9657)) (q (w 0x44a284c5090cb9 0x2bfc4694bdb81a6 0x187c311899e97cf 0xb40148492982f) (w 0x61c0be87de9837 0x31a609884da98a7 0x31a266fc0831009 0x3d32679c9c31726))) (q (q (w 0x3a5c4354d038822 0x3a3a0cdc19b103e 0x41ac49c4d2596ee 0x25d40c589169a4f) (w 0x21a40c5890c9a6f 0x34de69b88709adb 0x363e434817d1085 0x20ec40a817910c1)) (q (w 0x37f60c188069b33 0x387e09383151a1d 0x2a1a4dfc9bf0679 0x3644dd4e318d16) (w 0x164c6fb49bb9d4a 0x296e52d8c7a9bef 0x3a1e1a783510a7d 0x3a264b28627126d))))) (q (q (q (q (w 0x157a752cb931b91 0x1fcc18983ef14a6 0x294e73c895d121a 0x1ff41a587070ef1) (w 0x39e6098862712ea 0x24e41a58741197d 0x294c7978f191cf2 0x1a2c27f8a0716fe)) (q (w 0x35b44ae434b9c62 0x35b612e803494a7 0xf4414b434b8696 0x350214bcb310b06) (w 0x21ac43287e107de 0x1d043998a5a9a83 0x35040988cbf0e7e 0x1de252dc31309fe))) (q (q (w 0x3f526a0c3ef0e5a 0x296a73cc26904c6 0x2b0483b818b04ba 0xa5c5559033006a) (w 0xd2e718868b0696 0xd2a44dc3cb1135 0x189c4d2434b9d02 0x18a44ce4a5b9292)) (q (w 0x38c43458a5b052e 0x25021a5c34b1292 0x2ab24cec61f182e 0xd2c4ce4eb998d2) (w 0x3be620185789d7f 0x40a2786c439050d 0x1a2c75f8e31052e 0x188c49b434b8696)))) (q (q (q (w 0x3044194ebf92ce 0x9c63de82709067 0x196277ec7351df9 0x196a794c6ab0b52) (w 0x1a2c62c86591e1a 0x3d3616e8b5a9e1b 0x25227f7c265115d 0x97c7f750058c46)) (q (w 0x40c631189aa9fdf 0xa1a6fec17d1bf9 0x94c7134287a05e 0x100c5f95037849a) (w 0x21940c387f097e7 0x5f4435503b9212 0x2b46568890f108a 0x40f649c862712e9))) (q (q (w 0x157405384510849 0x1e340a78ffd0abe 0xbd439c87030dd2 0x3ae426e85ed0742) (w 0x229c3bf40a79d22 0x20fc4a08311014e 0x9743fe40a79276 0x189c1d0cd41029f)) (q (w 0x3cbc01a903d014e 0x3a4431e84ff1e32 0x1b2a053c54b08d6 0xac43288241047a) (w 0x39c40f48e291c4e 0x1096345803501ea 0x5ba053c0a71339 0x26fc634445194be)))))))) (q (q (q (q (q (q (q (w 0x114406a84910826 0x4c43458fa311ae 0x16ec55381d910ca 0x17244ce44518d16) (w 0x49401a836b08a2 0x13fc49e89091776 0x11465bf80a70696 0x189c01a81310741)) (q (w 0x40f4228899d1e5e 0x114627f8b7f0a96 0x1c0e01a825d1339 0x297e2a588a7940e) (w 0x3ae606680ef0225 0x11465bf8a5f08a1 0x3a2252fc62712c9 0x332c2a0445188a2))) (q (q (w 0x4166598858307a2 0x25da82dc34b2066 0x24e43ed905d8c46 0x25c482d8bbb2066) (w 0x11441a58b7f0a96 0x2b761a78adca0b7 0xc2c13a8d9d0f21 0xf9c6d988930abe)) (q (w 0x181c44d85dd0a82 0x154456e868b09fe 0x154482c8e912052 0x41647b590770696) (w 0x259a449c5510696 0x7fc42c4d9d8c46 0x1b042aa849b0cb6 0x2cc42c1836b0c1e)))) (q (q (q (w 0x37dc29d835b0d16 0x114482d88930a7a 0x95c71350638696 0xd4835c25120cf) (w 0x14f481486071886 0xd2c228905b1126 0x1b0477b5063a0c6 0x2cc42c1842520e7)) (q (w 0x3f4c01a825d2052 0x2dfc2a58a0720b6 0xd2c175845120c6 0x121c4198a2088a3) (w 0x11645a58c6c9067 0x1a2c7948490a0b7 0x20cc337905b1e53 0x416e2a582eb150a))) (q (q (w 0x196c636823d10b1 0x1ef482d85851996 0x152c345866f1712 0x21641958d1ca0b7) (w 0x174c2e685850cb6 0x2e243de905b1776 0x1144345866f0d56 0x3e6a82dcb7f0696)) (q (w 0x3d8c56983c516a6 0x416413886071b36 0x19bc5c487bd15ba 0x40a25a9c54b0d16) (w 0x2eec7cdc5d30b9a 0x2dfc419905b16a6 0x19bc54287bd0d56 0xd2c175868b08a2))))) (q (q (q (q (w 0x196c21c828688a3 0x1a2c5258593158a 0x2d4e0bd8010850f 0x14d4143859906b5) (w 0x6bc77c42878a62 0x3be67408450835f 0x152c4ce90592051 0x2dfc77c905b8696)) (q (w 0x41d6360865ca0c7 0x267283dc2590335 0x984713507d9df2 0x181c621826720ff) (w 0x40dc8398c42a103 0xd41a5853d05d6 0x1144831907d20e7 0x3a44179506396fe))) (q (q (w 0x420629e9080a107 0xd48148583208d 0x3be4831907d208f 0x122c41984909df3) (w 0x17342d4835b08b2 0x131c6cd858507a2 0x2e247868e271f82 0x19bc54287bd0d56)) (q (w 0xbac34584511df2 0x3eb448444518696 0x2b7482c889a8b53 0x226e31389829067) (w 0x37dc5e94ef9927a 0x27fe4ff89189e1b 0x3eb626a8dd12051 0x29c82c88332051)))) (q (q (q (w 0x1a2c23b8ac50696 0x158c568845f0a82 0x297a053cb7f08a2 0x29c49b895d1126) (w 0x11445bf856315a2 0x224e69e833c814f 0x16142dd81f91c4d 0x18ec36082410cb2)) (q (w 0xe544ce8ac5136a 0x11dc56280a71776 0x11445bf847f0d16 0x31347d64a5f8696) (w 0x2eec2b1845f14be 0xd2c053853d13aa 0x11445bf8477158a 0x297e74080a78d16))) (q (q (w 0xa1e2a584b7050d 0x29c22882eb207a 0x14f44194fad8696 0x25c449c905d17a6) (w 0x11441758fad050e 0x2672143c34b014e 0x416c5bf4a5f94be 0xd2c2a083571066)) (q (w 0xa1c2a8845108be 0x411c839428794be 0xa1c29e8f0d16fe 0x29c228834b14be) (w 0x161423b8c60814f 0xbcc13a8a930cba 0x49c6e4877f0dd6 0x1a2c49c8975108a)))))) (q (q (q (q (q (w 0x3f42143c66f0972 0x15742ad85a907da 0x420c63e84da8b53 0x28fc3c886eb1d22) (w 0x31542d448338f0e 0x11dc32c88330b0a 0x130424b868b16fe 0xa1c2a083d10796)) (q (w 0x19bc22f8c6d0616 0xd2c22880a70972 0x49c821428789fe 0x16142e78e6292eb) (w 0x11dc510865910b2 0x1a2c143832716fe 0x117c636854106ae 0x29c25c834b0cde))) (q (q (w 0x2de4486428788a2 0x31b4185849709fe 0x6441a5866f08be 0x2574260881d1086) (w 0x114405384b9050e 0x6447408d9c8323 0x1dfa0c8c287126e 0xca426c89131d66)) (q (w 0x104c15983a30616 0x2b2c4c1882114f2 0x25c44b0893d158a 0x1a2c27f81911776) (w 0x12f426084b90696 0x3c1a0c8c451014e 0x243c093818f2086 0x12e4345881f108a)))) (q (q (q (w 0xa1e18584c10cde 0x17542fb8ad31c4d 0x20cc2d443a39432 0x125c34582870746) (w 0xa1e18584c10cde 0x3a0474782dd0135 0x157204dc66f098e 0xa1c04d8fd71066)) (q (w 0x19bc25c84970d16 0xf1483b830b0982 0x150463683cb07a2 0x12e422f84ff20b2) (w 0x1144053834b0cde 0x37dc5dd409b8322 0x12f40c8809b0a7a 0x26e1a58451014e))) (q (q (w 0x37f4404818f105d 0x2a1c2a140a79b32 0x3cb44a441918d16 0x20fc0bc8818850f) (w 0xe8e09088c08697 0x114641f8c7910c9 0x150e478862711f9 0x342a2d4c21110b1)) (q (w 0x26c2a1483398be 0x364c7ec8b1094bf 0x26fc26d4a93928e 0x3cc2488413137f) (w 0x4e409a888d06e2 0xc12562c4ff023a 0x39ea2d4c3070b52 0x2a4c56285a9063e))))) (q (q (q (q (w 0x186c34585bf0b96 0x6445438d031f46 0xdfa0c8c68b1df2 0x1ff447282bd07de) (w 0x3f9a1bfc6271346 0x3e8c0c8849717f6 0x13fc78c903d06fe 0x6463458a8714be)) (q (w 0x3d46788b511ccd 0xa040f482b10cee 0x64652f81910d16 0x340c0c888c51909) (w 0x39ba0c8c68b150e 0x186e73d837f8c4e 0x281a0c8c25d0321 0x1a2c543819104ba))) (q (q (w 0x5c20c8c0351d12 0x9a45eb4a879d4a 0x28241124a9384c6 0x7b407c8b7a844b) (w 0x1a409a81c0958b 0x492588c9f9136e 0x15e20c8ce810322 0x4d40e24b518976)) (q (w 0x78c2438b7a98fb 0x77c7a544879c72 0xdc40f585bc990b 0x4d40e0830299e3) (w 0x20ce62f88331412 0xaaa63ec13918f9 0x340e1408e6903c6 0x342e09c81351119)))) (q (q (q (w 0x326c9cac51621 0x6444ce4d999f0e 0x38c414b86f88323 0x37f604d81910d16) (w 0x398e1e883c51521 0x3a96128825710b1 0x1164231865d2052 0xa5c731853f1bee)) (q (w 0x37f40c8868b1c62 0x116422f8bf68323 0x6460c88034852f 0x14fe22c84631c71) (w 0x24626fec1870ef1 0x9447134eb38c46 0x118c5c48e6a9e1b 0xfbc6b687ea9cd7))) (q (q (w 0xcf43a3878d0abe 0x2fec6dc4f2d91ee 0x217c0c58f2d11fe 0x23c427f88ef057a) (w 0x38c447b890311a2 0x416437c4db98136 0x38c452f8f2d8322 0x42047e14f4b8136)) (q (w 0x6446dc8f4b9e96 0x36e652f809b11e2 0x297c6dc8ef50df1 0x245a6dcc1910136) (w 0x2ae27c3c83b08aa 0x95c73d4fad8106 0x3f9e45c82511fa3 0x231c42681210741))))))) (q (q (q (q (q (q (w 0x13fc797903d0c4e 0xe867f38e3115a2 0x157c1f78e790fe5 0xcf44ae87470f1a) (w 0xe844b5890d057a 0x38c427f8ad11fce 0x41621d0cd31133a 0x1f82463c1911b4e)) (q (w 0x10420c9c82f0326 0x40a430385dd04ba 0x2b7401a8e630a82 0x231c6dc81911ed6) (w 0x23721d0ce310742 0x90472d47138e26 0x391c2e880090422 0x1a2c41981eb19e2))) (q (q (w 0xd4718c32314f2 0xc8c53c8bbb024a 0x391e0c88db90742 0x1c143c681711c81) (w 0x12fc449873f0e8e 0x92c1cd807d092e 0x814101840f140e 0x47442c825503f2)) (q (w 0xc1c181836d0c0e 0xc8c10e88331522 0x126c2e88df88407 0x80c01a439b86d6) (w 0x391c6358617075e 0x2eec29c853d09fe 0x36e41918b7f14f2 0x2b02101c1910742)))) (q (q (q (w 0x3c6463586170736 0x2dfc53c8bbb0406 0x6446dc83a10646 0xc742e18aea8407) (w 0xe8621c86530737 0xd412682531f8d 0x80c18e8a7908d6 0x103e5bf81911b72)) (q (w 0x103c5dd8e310249 0x36e4101831d14f2 0x17722e1c0350322 0x174653c86071b66) (w 0x194e6658a3b0a81 0x874575825310b1 0xd4419c31d14f2 0x2dfc2e1840f0c2e))) (q (q (w 0x80e1018db90322 0x39da207c45f1cd5 0x321401a45c39c4e 0x11dc23f86590b0a) (w 0x31b41908fc71712 0x19bc345846b081e 0x366a207c54b1ed6 0x2e247bb83210482)) (q (w 0x152c7b5840f0982 0x19bc6dc868b16fe 0x2882207c1910406 0x3f1c17c8b8908ee) (w 0x1b1c19083c50bf6 0x1a2c2358c6d0a82 0xcd217cc54b0cde 0x2e241388f770642))))) (q (q (q (q (w 0x152c56e82f908be 0x231c270859316fe 0x19bc6dc868b081e 0x324a17cc1910406) (w 0x152c5258f8b01f6 0x3ca47c580fa866b 0x2b74636827108b2 0x401c4e8887d066a)) (q (w 0x2a143558b8905be 0x3a2c53c83d119c2 0x1a2c17c8e81063a 0x644101866f1b72) (w 0x1aac2e98d1c81f7 0x1a2c1918a7919c2 0x183c73342f98cde 0x14f478282f909c2))) (q (q (w 0x14a41918a791776 0x3ec29e853b0a72 0x3ee0c88db90406 0x80e4848ab910c9) (w 0x1a64db806913f1 0x3f1a17cc71501f5 0x18ec2e5803504a2 0xf2c29f846b0212)) (q (w 0x3db44f7433587a2 0x7a47ab8b7b0912 0x1b14243440f8d16 0x11de1408a8b1eb6) (w 0x50a243c28118fd 0x11dc112848701ee 0x1a2c5628425081e 0x8962a58add1ed6)))) (q (q (q (w 0xd244db80690285 0x8942c2889f1796 0x3dac56e8541066a 0x14fc0c882f90a96) (w 0xd20a1c0fb14be 0x50c1918b111aaa 0x3ec0c88a5f0502 0x2dfc2a58f2d0287)) (q (w 0x1f6c7e142258136 0x2eec37c809b11e2 0x64404d88f9044a 0xc841be42258286) (w 0x2dec0f08b5e866b 0x17ec1108fc71eda 0x15041e883c51cc6 0x11ac7b5865320b2))) (q (q (w 0x64407d83350a7e 0x78417442218a96 0x3e471f8b7b1f42 0x14f41918df71622) (w 0x50c11282f90442 0x23c20a1c0fb0322 0x3d2c47e41e18c4e 0x64404d88f103c2)) (q (w 0x135424841e18286 0x33ec16885850b66 0xe8452c80f7113e 0x1a2c6368add0736) (w 0x89618e853f0502 0x5541678267203d 0x50c5bf854b044a 0x3ec0f082810322)))))) (q (q (q (q (w 0x2c4407c81f082ab 0x87436a82211b26 0xc7457581551fe6 0x1a2c0a181e10502) (w 0x2f5a0a1c0fb0322 0x19bc7af8bbb1652 0x2b4c196415591f2 0x9c422f8b5518da)) (q (w 0x4846a087eb1ada 0x2b7482c885f1ece 0x20e417c854b11ee 0x23c44778a5f02aa) (w 0x1a2c27f88f911ea 0x6440a1866f0136 0xc846818e2682ab 0x1a2c56281c500d2))) (q (q (w 0x19bc71c843919de 0x2a1423e82ac80d3 0x1a42c283351cd2 0x1a2c67782811c72) (w 0x94c5eb40698cde 0xf446cd8327006a 0x23e40aa8c5919c2 0x3ec0a1866f00d2)) (q (w 0x64a034c09b0322 0xa5c6e7409b98a6 0x251a07dc06917ee 0x2c243f241439666) (w 0x388c60941559c16 0xf5c4ef41919a9a 0xf742af419387c2 0x28fc386878702e2)))) (q (q (w 0x64e0c984dd0efe 0xac4159827515d9 0x3c7a0f0c1e9175e 0xa412541f19ea2) (w 0x88613f82a70386 0x2a02112c0291b21 0x346c5a74297847a 0x3ee5ab80fa859f)) (w 0x2172168c4cd19d1 0x17cc8d91446 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,125355869667463),(6,125355869667467),(7,125355869667475),(8,657604719695413264),(15,74961887318280646809296993),(26,174),(27,1108019114163789971),(28,14564114486),(37,2535548817783202240660741470543901),(38,75264524660127665212891353),(44,1108019114164297941),(50,1058449279075868826),(52,133605495619799),(61,112160656171146),(68,193138594659002634868287946758),(72,11678122127),(73,5132063719016052093979966962327752),(77,85771571175457),(78,114910240563337),(83,105563586494497),(90,916177787583101432530488442964),(91,65289816507427531120648328),(92,8117414157133615882380),(101,16107618358),(104,134700376170642),(116,6936818045462168944774),(117,118477903405421912725274630),(125,4990042283833455952005137478377672),(132,626472622171585122908642083016),(145,12766200791903456444442),(146,1917158),(149,8670987639222433071242),(153,1825580289944514897476308764278790),(161,1135043461780512846),(162,119859250954395),(163,3383607),(167,1085496164801658896),(170,37783396492986988307562525),(174,66801121396443998319747208),(182,1139525068424331343),(198,85772108693537),(200,4908915121298927841069898405699741),(201,29319845736435318991872026),(205,123155504037921),(206,83569393803297),(215,8302034751047320739985),(217,126456722890785),(222,194620672491619),(223,91819019944070),(224,94018043199622),(225,98416089710726),(226,124804368777350),(229,14905419600110310195234),(230,614092617278932527193330368646),(231,95117554827398),(235,16242262243),(237,1324114368224616454),(240,40878446560143557045033308636093612058),(242,133606435250206),(247,74357461319984127709397126),(248,74357350626000639762989206),(251,16309248215),(254,74356907723991188050747542),(257,7083901035863875960846),(263,1342130966025822218),(268,8892398125847945208020),(272,56524034381555443589898378),(273,837765199746654346),(274,824254950485975175),(275,6862977020473640075402),(311,131954281660560),(312,75264709168105197135397064),(317,11289668611578937106450),(318,11289920813158069854226),(322,9187528014429429596364),(323,1134992873239355453),(324,133053390700723),(325,133053122240658),(326,133053390676114),(327,1058449279075868699),(331,842269349196906635),(332,11437499272096421175334),(338,9113538351959217987754),(347,123617129618052973334986786),(353,11806208973589042167833),(358,1094503917571219669),(359,626472924403031017717950521552),(360,9187586561774139744409),(371,9150454358654328242328),(380,117659959230487),(382,125906967076897),(415,7121276473501243621524),(418,262473514573395310948597170186),(420,136355885326525),(421,702645109988270111),(422,14794739153262386675778),(436,12027736546106405347334),(439,39216688545572550453213186462837874828),(447,128654404550735),(452,7416487435122425118868),(455,9298280544713001541833),(465,10551947467966604615705),(467,12175328513094859710474),(472,599233709365916789913845137612),(477,626472622208528154501192302766),(478,34155733486830477442809873),(483,9150422813659485626426),(504,1008885488952279121),(508,16644882552),(511,1085492868750647441),(514,111829881547431942942285874),(520,123159598211216),(522,2028466291749516073564784185065478),(524,8892339564757191819439),(526,1121530463808970936),(529,1085496717980950733),(531,12470512453668838203410),(534,9076798001594171072659),(536,8681480432176133911903036615426074),(552,12765849529274463830094),(554,264946977058585738679398146062),(566,1544798451580813394),(573,819708462119526417),(576,134706416558269),(577,14564253847),(586,609135416291474911569611686038),(589,1094503917638443206),(594,37783396492986989851140125),(611,1139544861915488429),(616,6490985149463174725240367836741664),(617,9187577560622870315190),(629,9335106467319795687581),(633,684590028676145183),(638,4503237210804313755287719671758870),(644,614092012926716688527107997874),(650,1115169304938632429110081844723050369817632774),(652,2028478672963555933725056765018140),(653,37783211944482009621430304),(655,68917073752786556794642577),(673,15704997946),(674,12987016787981636993041),(675,1135028616763613340),(682,1108012517094400166),(683,1121523865061097589),(684,9187573052624927908041),(696,1026942225773822109),(703,8412557572458444800142),(704,15906717905),(706,15705358563),(707,16577749207),(708,1090000867430719627),(723,100065289560118),(724,8412562077157583814810),(726,29319845736440270149992480),(727,1058470171877130378),(736,2454431560583041301546289728946210),(737,9335174031210213376168),(738,13282160193960348811304),(744,76473708761182573486997692),(747,8892380107599735521449),(749,1080992019110232232),(750,74962293209726508034818248),(751,1117024664621220008),(755,1441218405574451232),(766,102265051004955),(769,1080992561818869838),(770,13429734148749316948012),(776,1058458625931321514),(777,9335174030110903369933),(780,1080994218401956012),(781,15704883368),(782,1135039063399170220),(783,1966187),(784,126455381295217),(789,1819515829223211086),(793,75264709154589450182508744),(795,12654903332112488210463),(807,8523400165387373060246),(811,9187573052623585460403),(821,13724918087124272185396),(822,2515308503280075497729613917339700),(827,1094477526137757862),(828,9335169527061702738093),(829,136355885498580),(830,138554908754132),(831,138555110105300),(842,100067102228534),(849,126455381295211),(857,68916963058801972490772634),(859,8357145076113027251948350610014240),(860,14020088509751536091179),(875,14351864145614343323654),(876,13651153631026661179442),(877,14499438098204019736582),(878,14647012050793696149510),(879,14499591230488700059682),(880,14942159955973048975366),(881,15089733908562725388294),(882,15089887040847405711394),(883,3449143),(884,3514655),(885,3547451),(887,1117028513717321907),(888,3481873),(889,74357941011906633402073300),(890,8412728729038447386839),(891,601707776092502978085568848022),(892,15436562490),(893,3514649),(894,3547417),(895,1058470169796780186),(896,3416349),(897,1917073),(898,3383583),(901,9150593972441799458873),(902,3547423),(903,277331515939561726010775109666),(904,14499591248083033849922),(905,1008906376451637281),(906,16309272759),(909,3350823),(911,3350827),(912,26599578080260235488075790),(914,106115087081526),(915,36272091640008663909163026),(916,36574286156372784414244886),(918,1292586425543950368),(920,3547447),(921,3383611),(922,3416379),(925,14020088512500852293692),(926,80273610948675),(932,3547457),(933,3187015),(934,2028448957264014187361744988487686),(935,4464548965583463874585),(936,14647165200672710262850),(937,3285347),(938,14942313105852063088706),(939,15052993570294320398402),(940,80273610948638),(942,16980345005),(943,626472622208501129055070486728),(944,2711851),(945,3383631),(946,9335137998015014060236),(947,3187027),(950,3383639),(952,1108001519159402643),(953,3514711),(955,76171182131347189529133243),(956,10551893412126692425745),(958,3514715),(962,1035908187906162790),(964,609139647531830051968814014599),(966,3514721),(967,10469826588),(969,1080944184179867760),(970,702641815480746012),(972,15503941847),(973,1116972981198831736),(976,9076843046387410395305),(977,76171292834334579537576138),(978,14905473674646081077292),(980,9335151508814030446797),(981,37782141862161457011204121),(982,3579064710499651502097),(983,3383667),(984,3416435),(985,3449203),(986,36573216146123571549315086),(990,136905708314840),(991,623997044508990752148858577112),(993,73450914551760238665187532),(994,36574286124867380446691360),(995,13688002049638943612954),(996,113949523036384571416559630),(998,122408203798455938494070850),(999,69823509818040105039192202),(1001,76171477315286115515252910),(1002,133605763907758),(1003,819684821075894287),(1005,8966203116541158547657),(1010,11585118278274758623261),(1011,1094498968963309715),(1030,15436316700),(1049,9335110953324888055980),(1050,11806479192865622130720),(1067,114856808354456192248561724),(1068,125356339462312),(1085,76473745663678469782593736),(1086,103366643761299),(1088,819735405792378934),(1089,842270998598467723),(1091,864771402066083904),(1092,11806208973589243494429),(1094,80273610948686),(1095,117659288272982),(1097,11807033199947460124704),(1098,1008886590141939808),(1101,15705350223),(1105,544755278406032920444406988938),(1107,128657894408225),(1109,27808651527870649867649038),(1111,138550009200764),(1113,139104597278893),(1117,1753174),(1119,869296444452053046),(1120,10551785325185745502233),(1121,10551947455322220896270),(1122,16175112400),(1126,1139539910891774106),(1127,123155772473377),(1145,9150593984536695742522),(1162,9298023790046486437952),(1176,69521425968616432762773638),(1195,8191345281056015605907),(1210,8377244306560908820678865173569565),(1221,133052451061874),(1225,9298276038909652959349),(1228,11585393033590585540658),(1230,1966314),(1232,626470808303217832652583919825),(1239,8929264587446643253417),(1241,1884273),(1242,125359158403281),(1243,1094478076094898330),(1244,2629919),(1245,19647258425742143007178777),(1246,11437814554856864014358),(1247,27808651527888793487278106),(1248,157784281153568),(1249,10551947470165694996502),(1250,238048629948448),(1251,157784281120800),(1252,102816283074587),(1253,3449209),(1254,3088705),(1255,4464634540573453647904),(1257,76472970805842434749694106),(1258,1026940026482163865),(1259,26599578134303431016497166),(1260,819708462119526425),(1261,36574286124865180886564896),(1262,12986944725439260139551),(1264,41875732796355807458372374233542721736),(1265,4464580488031405129753),(1266,4464634531228745654297),(1267,9076843046386672410790),(1268,207262304370720),(1269,41377211416037469320923458104017076246),(1270,129758144512187),(1272,1026940026280878283),(1273,309521584070549424160954171448),(1274,1058448728514674830),(1275,103366643761179),(1276,1094478076094898346),(1277,8855419025868775497821),(1278,86441553801713007995387935),(1279,8855301932278463569979),(1280,9150548930945954291766),(1281,16108044518),(1282,10551947470165694996494),(1283,123158188392481),(1284,1094477525801844870),(1285,11437526296992653131814),(1286,1441220604597854264),(1287,10551974489564368805902),(1288,2629947),(1289,1445688469694595114),(1290,309514328670813196232205615135),(1291,8154325639884241059904),(1292,1139543212648366288),(1293,8412728728488691105946),(1294,12876277769596593307714),(1295,1044962122311065775),(1298,1139543212648317130),(1299,1058452027854921882),(1300,2398346963154150539278),(1301,309521584070576447957808676896),(1302,15503966423),(1303,71032730812568866141847708),(1304,2892097),(1305,1445708812874547232),(1306,1031448022679232632),(1307,8892344075504450085024),(1308,37782916774043986845720608),(1310,4990044759108075033841701747089430),(1311,3383643),(1312,9298240006262598221958),(1313,2842939),(1314,2580767),(1315,37783211917454912755327005),(1316,309521584070553915114385768480),(1317,1139536065151606984),(1318,139102986404013),(1319,139102986444973),(1320,601708682971479263127449272524),(1321,1008926176184057889),(1322,1855549571292463129),(1323,2629943),(1325,16913350780),(1326,2810167),(1328,16980418780),(1329,3449175),(1330,2810143),(1331,26599578080260235488083990),(1332,3088727),(1333,1292563883072307222),(1334,9076838516396282732694),(1335,1139536064883155144),(1336,9150593984536427307062),(1337,1008921229120831632),(1338,3416445),(1339,14315123807345938333762),(1341,1966110),(1342,12885827648),(1343,16107700288),(1344,846779546028261515),(1345,56826413437437686706446470),(1346,1139547611231617208),(1347,264946977058585738679398121486),(1348,1108019114365698226),(1350,309521584070553915114117136413),(1351,71031291808897980798419078),(1352,1062978718233223343),(1353,132503634583610),(1354,1094504467595583658),(1355,3416411),(1356,2842967),(1357,12765664863547799822362),(1358,1139547611231748312),(1359,136904835448911),(1360,69823878784448976383066262),(1361,623997044361412295409798979800),(1362,16309420062),(1363,1044962120432017583),(1364,1040432130981970062),(1365,1884190),(1366,1916958),(1367,1134992872366907451),(1368,67103352950441143818174599),(1369,8929061886975671803965),(1370,76171514222288910778302665),(1371,9298212941231439749181),(1372,2398328948755641057294),(1373,16712015902),(1374,1080966175620202523),(1375,126456722743360),(1376,15436611648),(1377,15436791894),(1379,11806461178467179749408),(1380,1035930179346415643),(1381,136905708314808),(1382,9335137998015349522633),(1383,940909694565930950099722534969),(1384,123158188490785),(1385,129206173802669),(1386,1135039063399211180),(1387,203963769487392),(1388,1116998273120780461),(1389,8634076146023963771018),(1391,37783211921949166198521888),(1392,16711999710),(1393,2332704912893443004169322554933270),(1394,2398346977998295793690),(1395,103366643761203),(1396,65289669010057027776749704),(1397,1139516821147631786),(1399,10588976090494949449784),(1400,1135043453391888414),(1401,8302034753247283249305),(1402,1670865701679972374),(1403,455612715245090992391564951686),(1404,135797739929686),(1405,9150639008432972570679),(1406,80273879416966),(1407,1116998270905163831),(1408,98416425255046),(1409,616568497062287809880083726488),(1410,135797739798606),(1411,16242229475),(1413,129207784136843),(1414,8670987630975357599883),(1415,1441218405574565920),(1416,8965964399369407144070),(1417,1139543212648317098),(1418,96216797241383),(1419,139102985822269),(1420,1139544862318485724),(1421,864757652734271518),(1422,16712130787),(1423,16577749175),(1424,136355885498585),(1425,564567761230167837053526679699),(1426,8191345281055680061587),(1427,11585073225236054728730),(1429,74357129233564152391934153),(1430,10551929453568162258958),(1431,131947905556497),(1432,8966180598543021744346),(1434,1693481561116835896),(1435,1139544860908855483),(1436,83568722632727),(1437,74357424408490929508499590),(1438,104576326562183576145059869),(1439,74357904041848494076903570),(1440,7084252354570109820987),(1441,1026942225639637192),(1442,8929066404873044705419),(1443,1103507267595632840),(1444,1026944424662982860),(1445,105565801365660),(1446,4990037331166419951307432337694870),(1447,1121521666642092236),(1448,8302034750498034417817),(1449,44131105699797611298676765),(1451,1026944424931451080),(1452,13872496542762007986201),(1453,1121531561642492073),(1454,138554573168849),(1456,74357424232830200660017286),(1457,66801195268999683409158331),(1458,4990037331166493733776825523552401),(1459,1085492869623087313),(1460,76171514222288910174322900),(1461,1013431976446238880),(1462,1094477526070542490),(1463,106115422855322),(1464,1013431976714641568),(1465,139104060407869),(1466,1080980472493310064),(1467,6346436645264831029279),(1468,3579082729848245288992),(1470,76473487400253688167137481),(1471,16309272791),(1472,1108019114164330709),(1473,74357904041855093361516698),(1474,1139544861244612796),(1475,4990074472390318921646519547666585),(1476,1121531563521802409),(1477,9298140900131283918875),(1478,999919527894032538),(1479,10551929440923711389721),(1480,1094498968359362743),(1481,2842911),(1482,309504657042854804172140847118),(1483,2028466290842674116885172300431366),(1484,1108012515953549478),(1485,86441553801710807428620317),(1486,8634076146574324023500),(1487,16926990841650492131688462),(1488,11806479192865420607517),(1489,36574286084320138514333728),(1490,8855450587357031080093),(1491,29319698144468883111936022),(1492,869298094524833945),(1493,27808651491856696322809878),(1494,1026944424662892697),(1495,1040432681274695830),(1496,104576031414278396255133725),(1497,29319698112917294823981078),(1498,29319698112917294823981070),(1499,1108019114164265138),(1500,10551803340134145040406),(1501,1139536064882999453),(1502,68916704768357243251392650),(1503,869287097529466913),(1504,9187586567821520969938),(1505,96218677321870),(1506,29319845736440270149648410),(1507,623996742166823858302160109778),(1508,262466865186225991416331452422),(1509,1099011914909311159),(1510,102815746965565),(1511,5050929131259435084918564071325908),(1512,132506990485703),(1513,9335137998015148269772),(1514,16926990841650492131721238),(1515,102266125484090),(1516,26599578080272879938953242),(1517,534854175943384603354314457224),(1518,16712098014),(1519,1085494518957400233),(1520,12987052816778052313120),(1521,931039717331005828323848421448),(1522,1062978719844114650),(1523,9150449851754151936057),(1524,1117024664621293736),(1525,869297544769020057),(1526,10588976081698453446681),(1527,119861063278730),(1528,76171514222288910174134455),(1529,8302034751047320412305),(1530,10551929453568162258970),(1531,74357424408491479600349384),(1532,4612122915974116999197),(1533,194068164837408),(1534,9076798002144061571207),(1535,9187586568370605449369),(1536,9335151511563212128465),(1537,1121520015226929305),(1538,1544764912113598486),(1539,1121523315305275561),(1540,1121520017039089872),(1541,1013431976714698841),(1542,1107986124989841558),(1543,8523395679932774531207),(1544,788210208669253766),(1545,73148535482366097423524041),(1546,8929066404872709161106),(1547,16108044367),(1548,1121523315976634537),(1549,9076798002144061022343),(1550,8296213655892576140887563882840074),(1551,8043744298621432561863),(1552,11806461196059701379097),(1553,8966176093294126874824),(1554,9076843046387410714824),(1555,626472017708697830293858042057),(1556,1121530463808970968),(1557,1121531562716496041),(1558,9298244509318174744777),(1559,1139547611231781084),(1560,16174817452),(1561,1080992019110232231),(1562,623997044508990756547039002791),(1563,1711502556964552764),(1564,12765561280205473407007),(1565,76171477328801312108347602),(1566,9187514500331140169928),(1567,11437373169657520209951),(1568,1139544312226996437),(1569,1062978719844090060),(1570,1697892797673570336),(1571,36573843362462369485094944),(1572,1139544312227045589),(1573,1441187618846122001),(1574,1139543212648243401),(1575,6272586602631016144947),(1576,869297544366366874),(1578,1121528814205984976),(1579,16510623963),(1581,116560246309013),(1582,1282437145588709876344517400990511179273355296),(1583,846779546028187787),(1584,16309346526),(1585,16617195862012035563948715911994859530),(1586,9187573055923462873301),(1587,12987052816778589241376),(1588,12765561280206010277919),(1589,1058449279075721355),(1591,111829918476942290041921591),(1592,1013431975707648145),(1593,36574175444400737622622240),(1594,596758433233301074223644999712),(1595,9335169527061367390396),(1596,12765709898993713274909),(1597,8458373944670886119360754182750234),(1598,1022419930287661190),(1600,10551947485558790660121),(1601,846853145309220565352855535686),(1602,9187586561222571843753),(1603,135255299653752),(1604,10551929440373620023313),(1605,1292599617871151129),(1606,40213771819023458915160359232547225760),(1607,1108013067185733801),(1608,1121531563320475817),(1609,9076847545038497456278),(1610,9187586566721338220728),(1611,309521584070549423607439925273),(1612,1139539913106604205),(1613,1292583676697788442),(1614,103366643630131),(1615,16711950551),(1616,3039579),(1617,9298240006267967611082),(1618,284744042757759830836367278102),(1619,262473513392650549699564290058),(1620,133055739748507),(1621,9335169527061703000269),(1622,3039575),(1623,41875712504036033588691230291850854546),(1624,869297544701911193),(1625,277331515939597768003812868140),(1626,849303339624973870246088081440),(1627,15503966391),(1628,76171182131347188388020378),(1629,1094504467595583690),(1630,8929282601297611768013),(1631,1441220604597854240),(1632,1121523315305160857),(1633,7626953570371634206016490371997718),(1634,74357498236005666428141736),(1635,66498742345056558871937164),(1636,9076798001593969664135),(1638,1108012517093924999),(1639,72846193360510996046315680),(1640,9335169527061367455956),(1641,9187586566722344992934),(1642,74357866968201516813566098),(1643,1139539913106481325),(1644,76473228997194221915807808),(1645,1117015867252736089),(1646,609139647531830052522932469958),(1647,9297807599670978142223),(1648,1121521666105204940),(1649,9335119983616638746824),(1650,9076843046387410739414),(1651,1121521666105114777),(1652,9187586561773535764633),(1653,1089974476467519658),(1654,3579060207452397232153),(1656,9076838540038265757831),(1657,27808651527885493341773846),(1658,9076883578784056942790),(1659,1085494518957662409),(1660,129207784546474),(1662,1139540462862180509),(1663,1139539913106366621),(1664,76473450479742294387597524),(1666,12618090910408166268950),(1667,12618090910408166268998),(1668,309521584070535900715876286496),(1669,842259452384034894),(1670,284753715345052483775252078606),(1671,27808651491857247890653210),(1672,76473745596118427655340192),(1673,1139544861915709645),(1674,16926990841650492131713038),(1675,72846340947973834312122568),(1676,2332704912893443004169322554933273),(1677,76473745654662473696542925),(1678,1139544862251368636),(1679,138554908754137),(1680,76171514222288910174331064),(1681,16711925943),(1682,8264916056526427529247),(1683,123158187851809),(1684,111611974123661),(1685,12765561280206010277917),(1686,1121523865061097655),(1687,116009685147786),(1688,15704965174),(1689,15772115115),(1690,3579064711051689263136),(1691,1053965470992777249),(1692,9076811512392046551190),(1693,609139646203506830684535799943),(1694,1116992773347090489),(1695,1058448728716075162),(1696,29319845682366284873023505),(1697,1094503917571096746),(1698,15385147566806989758493),(1699,16107962464),(1700,123615100291544634567647238),(1701,12987070831177165439005),(1702,1026944424931295389),(1703,1441187618913247261),(1704,15436529718),(1705,12617969311018801094687),(1706,968374537145409671),(1707,131953609793590),(1708,1121531563521933481),(1709,1085496717980573866),(1710,1135039063265132714),(1711,26296202859679909463449614),(1712,76171477247725520075161714),(1713,125357279010951),(1714,1026926829926473874),(1715,11544100894),(1716,37783211921949165929889821),(1717,14630576218),(1718,1974417),(1719,9335169527061300076717),(1720,1139547061408858300),(1721,105564660367424),(1722,9076622340865188372615),(1723,9298276041113441419442),(1724,1040455772025577638),(1725,9076838540038198575238),(1726,9076892588182670459046),(1727,9076892588182737838246),(1728,9335142475223409205418),(1729,995415378779332754),(1730,65289410570967669760229511),(1731,1139539913509134509),(1732,1139539913509036205),(1733,102815948423322),(1734,102816082665626),(1735,981870486714064929),(1738,68010268631032906560807060),(1739,1134986279256858705),(1740,1026923530653245579),(1741,1139547611231781052),(1742,131956025802831),(1743,8670987648018593210506),(1744,1058470170803527855),(1745,135255434240214),(1746,8302034753246612160653),(1747,15503990999),(1748,9003105606939358675099),(1749,1013432525933666450),(1750,1026944424327389329),(1751,963853889651286094),(1752,16174669854),(1754,1085496717980590253),(1755,8670969634721742692491),(1757,65289410570967669760229521),(1758,8634089657373206134988),(1759,1974302),(1760,72846193360510996046348500),(1761,1121523865061089449),(1762,1139544862318485692),(1763,16174817310),(1764,12765628834750780792858),(1765,8191345281055680061597),(1766,131955691233424),(1768,1094503917571219657),(1769,74355800923855863065788562),(1770,9076888057641853968550),(1771,37389040611228483354066910387989774470),(1772,564568668182813991053554876553),(1773,9187586561224450891945),(1774,869298643206905886),(1775,626464157735231702525732356240),(1776,1108012517094138022),(1777,8043744303020015943879),(1778,8892344075503443116185),(1779,34760233285634986286137366),(1780,1121529913046352050),(1781,896308694488260742),(1782,8412728727934975844506),(1783,68917073752784360993030304),(1784,76473265944725569829961884),(1785,702640713217220636),(1786,119860794843274),(1788,1058465770743595146),(1789,15772459226),(1790,10551893430268634284049),(1791,8264843959342521901081),(1792,6863017558367844614290),(1793,74962477695182193261084838),(1794,12802603403636021887036),(1795,8855450587356829737104),(1796,8707921672960638042284),(1797,114852565094406981922807837),(1798,9298240006267967209642),(1799,57493593705626474551430957115814404125),(1800,68915228853171165716365446),(1801,125357279010958),(1802,136350985945208),(1803,12765628834200420999194),(1804,981870491076845706),(1805,85221816000646),(1806,103366643605651),(1807,37782326473734976247775261),(1808,7626810007715158032282968411471928),(1809,8412728729038313152669),(1810,1062978719843836079),(1811,15235121320),(1812,74962256293718160435437736),(1813,125355869667495),(1814,9298249016208954138736),(1815,9150566931049000927325),(1817,103367400738063698075312153),(1818,1099011914909573335),(1819,1094495120471548039),(1820,1099011913835569335),(1821,8412557564211637756058),(1822,8670811983992216232071),(1825,103367622207080622914215958),(1826,1139514622124294174),(1828,1107986675684991111),(1829,1121531561172869304),(1830,1544798451580682290),(1831,842270998598623371),(1832,842270998262898835),(1833,8523400165938068603055),(1834,1040432681274720431),(1835,999919524135018579),(1836,8523422683936205406358),(1838,26296202859679909463449626),(1839,127001244287006),(1840,8302034751046783672473),(1841,1058467422225785007),(1842,11437499272096421175318),(1843,15235227820),(1844,1121521114201645228),(1846,94569275523096),(1847,128654404550762),(1848,8228072111824878903446),(1849,846779546028318867),(1850,125355869692072),(1853,11544100942),(1854,981870484633411611),(1855,86446239585456102966550542),(1856,1974465),(1857,3039519),(1858,1139547611231748280),(1859,1135030266232520905),(1860,15705260122),(1861,1139544861982597307),(1862,963853886832238615),(1863,123156846411872),(1864,85768014356507),(1865,6862891406993494630427),(1866,963872585039691799),(1867,1008885483583037465),(1868,94569275457552),(1869,12987052816778924785689),(1870,126455381295206),(1871,8966144560948835467414),(1872,1094495120404390089),(1873,11437373169657520111647),(1874,132506453434543),(1875,138554573168781),(1876,10588994098295986184221),(1877,102266796662923),(1878,1035911484024561697),(1879,1121498023584800846),(1880,15705227350),(1881,131954280882240),(1882,122408351372412926619615298),(1883,123315045737123898500644930),(1884,65289927079803932852248712),(1885,9076635854963142344819),(1886,9150693078025170075814),(1887,16107913306),(1888,76473598089726430331855014),(1889,8523413698179507732623),(1890,74357498236005666428141735),(1891,117570471193471488694116358),(1892,9187586568371209437337),(1893,9187573052624927580329),(1894,132505513877590),(1895,1085496717511073962),(1896,1013424276105830489),(1897,68917073752784907527233681),(1898,8412728729584041926801),(1899,74357904041852894002430098),(1900,1292624905967648790),(1901,75264598474125008059506897),(1902,14362730582),(1903,117570471175457090184601610),(1904,626472622208469602208008372377),(1905,1013430877135978650),(1906,68917073743777711762178193),(1907,75264524628598619127906464),(1908,1139543212648267893),(1909,8412728729588269785233),(1910,1139547611231649980),(1911,11843327642267988451354),(1912,616566985757479887894736347296),(1913,75264044999740253589995677),(1914,9335174031210683621558),(1915,9003105606939492958390),(1916,1917157),(1917,76472970819354883301900448),(1918,8458373944668930638387599567708191),(1919,74357904082392437474246790),(1920,1062978718233125037),(1921,15772237997),(1923,226503757889568),(1924,74357866968202067710435497),(1925,129204227268747),(1926,132506386292904),(1927,16644915320),(1928,16242262130),(1929,9150404801458388541468),(1930,9298276025712023183453),(1931,128655074910262),(1932,15705047104),(1933,13651113095329869389874),(1934,1108013067185471559),(1936,871585959133831136440144814112),(1937,74357461319992923869536390),(1938,188030850195478),(1939,11409866894),(1941,1094503917571121322),(1943,1990686),(1944,12986944725439192760335),(1945,1058448728514478119),(1946,3579060206902842753046),(1947,1058458625931436205),(1948,864787345454268480),(1949,12987052816778924843040),(1950,9187527987483609186358),(1951,1049431081818857606),(1952,131951059804241),(1953,131951864963100),(1954,104576695600647841765384221),(1955,12282306727),(1956,16510656726),(1958,1121531561642565801),(1959,128653061644312),(1961,1004403333962997910),(1962,136904567415000),(1964,9335079424827686338699),(1966,9335169524304802873450),(1968,12654858277971051143182),(1969,1062978719977930920),(1970,1062978719373934731),(1972,8412719701495811244200),(1975,9298239962829606625341),(1976,981870491076804751),(1977,8855419025868774957083),(1978,9335079425928473149594),(1979,8412697185146203603100),(1980,68916999790144038502604950),(1981,9187564044325288198234),(1982,8929264565456276480169),(1983,206716307021912),(1984,9187586566722344911032),(1985,8043744286519219970071),(1986,9335137998015147868305),(1987,38883813485617791311710777597212483598),(1988,76472675437228434505547921),(1989,119857237680263),(1990,6899861494274374975636),(1991,15237402448290388369422),(1992,119859250946183),(1993,66498483964537087903039633),(1994,9187564038827596390553),(1995,66498779112442267255906444),(1996,986374640459890766),(1997,16712016073),(1998,69823878802445780156358806),(1999,1040455773703315625),(2001,1116992768381034553),(2002,9150404810261393842233),(2003,94569275555868),(2004,1139514620849135674),(2005,131952939434096),(2006,23878683266337681841504273),(2007,111829881506892948957519927),(2008,5111711971772919562675227693629588),(2009,8707921672960839467182),(2010,1058470169930997930),(2011,990912328102002771),(2012,9335115473419337556156),(2013,67103131445364080509722713),(2014,15302221992),(2015,15638233259),(2016,1139535513248047272),(2018,74357904050860093257121960),(2020,10551974491763392094230),(2021,708174245916458613843268861984),(2022,8670956114573656211590),(2023,8043627195683594010770),(2024,132502896607310),(2025,105563317608481),(2026,119858311528538),(2027,85772108308513),(2028,1116976276981882958),(2029,106394622395774242019573792),(2030,9334921799391759401128),(2031,8043618117555973234715),(2032,708157923277918343473653874719),(2033,9298275991627162722397),(2034,1134992874514653262),(2036,9298239962829606887517),(2037,12953198704),(2038,8486186877131357364311),(2039,138551418298492),(2040,284753715345052498618726211606),(2042,8965959893569615552647),(2043,8929246551057766998185),(2044,8043618171433854951451),(2045,869295894763405469),(2046,86446239585456102966550550),(2047,127008761110697),(2048,8855401009271242760281),(2049,1099011915513651410),(2050,16912449649),(2051,130307430113448),(2052,76473634983210179100418262),(2053,86441406101644783734988825),(2054,8043618171438351753274),(2055,9150593984535756865625),(2056,10551947454772330766350),(2057,1080949682677350433),(2058,68917073752780512433537177),(2059,72846193360510996045889689),(2060,76171182140359338062487722),(2061,74357461329006722274394280),(2062,9076838541137710252200),(2064,9335065933273680707744),(2065,135805794074807),(2066,1581225),(2067,842273747645841542),(2068,1966310),(2069,16107946167),(2070,9298167937122211668057),(2071,14899749047),(2072,138554572243023),(2073,15436873824),(2074,16913318012),(2075,15235293359),(2076,1035907084434268175),(2077,105562780581921),(2078,15705309280),(2079,9150233644879191466009),(2080,8486484127351483146333),(2082,1581229),(2084,8966117539901095993546),(2085,11584825526706189361181),(2086,11585118260681968443421),(2087,8928926776787827171359),(2088,86445058993886516537311264),(2089,9150666047630171045977),(2090,1884353),(2091,12987016787981636984849),(2094,131956428505167),(2095,1080925489730166817),(2096,74357867080793157906251926),(2098,1058470171944280203),(2099,132506386292908),(2100,7084207325725359611937),(2101,16175095983),(2102,9335052420824926757018),(2103,1035933474257379361),(2104,76471457997153916479946886),(2106,76473634983214576811262130),(2107,15436824666),(2108,1974441),(2109,1008912431148367905),(2111,132506386440360),(2113,11585257889863274291250)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2452350 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x387a19ac59316cd 0x8047e2437d8a1a 0xe8612880348737 0x11d21ebc1271a1d) (w 0x115441c440f94ca 0x109647a88f111fa 0x219440c87ab11e1 0x34aa22ac949107e)) (q (w 0x106c22844779486 0x114649a8949126e 0x11f60b789c31d25 0x5ca243c31919d5) (w 0x87451744898106 0x1386014878889ab 0x642294c54b0af1 0x80417141918a4a))) (q (q (w 0x184a29ece810a77 0x26e441a453f87f6 0x26e40b84541940a 0x59a2e9c11f1896) (w 0x47c0b84613848e 0x194e2a689308c2f 0x3c223c4c13d1c75 0x2c07e47ab8402)) (q (w 0x2cc3a6489f800a 0x2a43a640b38892 0x19d4614445388a6 0x231e1208c548e9b) (w 0x35c08380a902dd 0x269c31189448153 0x23661e685fa81af 0x1874753824502d1)))) (q (q (q (w 0x274610e8bc29263 0x6ac4efcbad0af5 0x162427283ae93df 0x361c4668a911cc6) (w 0x3ee22c4c60f19ae 0x28863078f03047a 0x3942511c4131c71 0x60440a4a2f84fe)) (q (w 0xa5c1508e4e9477 0x19945348b589487 0x1a242de4a599c86 0x288e3318a2294bf) (w 0x2d6253cc1e91af1 0x4fc2a74a8b8cca 0x367c62f84d4958b 0x16ec4b944d58a92))) (q (q (w 0x2b76369835d06ca 0x2bb636985d51ab1 0x9e4584c11f1cb9 0x2cce52e84729653) (w 0x1ac25aacce71f29 0x14f62ea8dc30a7a 0x14f42b18569059d 0x175c68042cf8da6)) (q (w 0x175e20d84de8a7b 0x31ba5afccad08e9 0x13347ca47c78f8e 0x2e4c26f42cf859e) (w 0xf161e283ae96f7 0x38425c9c68717fd 0x9445e1c00d0012 0x31bc6508d2a97ff))))) (q (q (q (q (w 0x316613c88fe98a7 0x28762538a1d0a39 0x317e0908b7b1735 0x1422636c1e90069) (w 0x142632f865d163e 0xbd258fc00706e5 0x2f9a118c231045e 0x14d46554be79a7a)) (q (w 0x14e40d3857498ff 0x332e50f8034995b 0x33be7078ca118dd 0x3bea67dc9f50069) (w 0x2c1d74d03946e 0x191465084da9ab3 0x2d9a322c275023a 0x18ca62acc550b32))) (q (q (w 0x185467e46338d06 0x3f4c0c1890e99fb 0x364e3418c909b23 0x281266ec68519b9) (w 0x31526d9c13116f6 0x22e23a6cc290e9a 0x364c614ce7b04a2 0x23dc444884498ab)) (q (w 0x11f447a4d93921e 0xf0c621447d9ffa 0x36d445c4db98bee 0x8f47134dcf824a) (w 0x2c745838c911b36 0x37de62a81250c0e 0x22e46fb8dcf1fa1 0x60c4dd4c5598aa)))) (q (q (q (w 0x37de12a80349377 0x1cfc19e4e0f9b9a 0x3a8c70fc1471c23 0x40a40f488d71f46) (w 0x2c7c66a4e3183b2 0x235c0f48aa71732 0x2c7e49a80d501ce 0x38e661283870b69)) (q (w 0xe1c1b9802d13e9 0x121c73d4e3f8b66 0x33c7c68e7a890f 0x36b440c883f1a16) (w 0x38c481d818302fa 0x2a9c0f584871212 0x24f410e8e3f0b76 0x22e42b68865126a))) (q (q (w 0x152c5f48e390b06 0x121e814899d0da6 0x235c7d7827915e9 0x25142dd8aa703b2) (w 0x1ec47d788d6954f 0x1c018876f19aa 0x16cc1c3837308ea 0x23c458f8aa706ba)) (q (w 0x160c4a2841b090e 0x1b4c5f48e390afa 0x219449a8549126e 0x22e4814899d0a96) (w 0xc4c81b8908890f 0x19043dc86eb05ea 0x4c420d89490286 0x23c44a2875f041a)))))) (q (q (q (q (q (w 0x2a4465d85fb0afa 0x10341e683c31b72 0x383c0ef8dad1732 0x267481488b9090e) (w 0x152449b893d0da6 0x121e2a58865126a 0x3e722d9c2131ce9 0x3a8c46b4aa781da)) (q (w 0x1bca57ac1d903d2 0x1b4c59885310d82 0x2c7e2c1854b0a92 0xc8c4848d4f107d) (w 0x235a5f4c30b063a 0x36c07388190dee 0x242237bc93d01aa 0x36c2384d4f9f46))) (q (q (w 0x77c0064e0f8952 0x16bc26a8b0d047a 0x135610e85490b06 0x30fc13a83230605) (w 0x1cc41608a591292 0x2c3606d8e430eea 0x60c3f882591211 0x2aa403e81730f6a)) (q (w 0x320441f8b0d11ae 0x36c72187750e1a 0x342c71d4b0d8836 0x87449e82551c7a) (w 0x31ac724808e9a17 0x28a4101830b0566 0x32c44848d0b2076 0x31ae03e88650da6)))) (q (q (q (w 0x11443238be915cd 0x1c1454b87b10e7e 0x20fc09081750e0e 0x24d420d886518d6) (w 0x31ae10e807d126e 0x40ec4848ad70c8d 0x93c12682b304ea 0x3547ce8baf0562)) (q (w 0x7a4761857d18d6 0x87449e86d31552 0x2b5e49b89350836 0x3e8c41f8beb1211) (w 0x5d461f81210566 0x191c3dc870d0e62 0x2fae46b80e70836 0x1cfc3208be90285))) (q (q (w 0x5d438387050f62 0x9d46278303023a 0x1f4761857d17d6 0x2c3440c841b13ea) (w 0x39c4a3821d128a 0x39ea5f4c93511ae 0x40a40ef8beb847a 0x2b5c5f48ceb1172)) (q (w 0x13544a28b0d1032 0x152449b893d043a 0x152c4a38865126a 0x2b5e45c9029133a) (w 0x341463481771da1 0x1ba43b9877d02de 0x92a586c41b0262 0x764106857d1d86))))) (q (q (q (q (w 0x1edc14f82f70c8e 0x9e4586872f0e72 0x152449b81310836 0x21942a5893501ce) (w 0x313e3698ebc97d3 0x3b5c00582490b5d 0x1524369829f04ea 0x21942a5893501ce)) (q (w 0x31a2635c1d90b06 0x16ba658c4711da2 0x9d400582f7041a 0x32c42098661167e) (w 0x1df439a816f02ee 0x1cbc39586e90ee6 0x25142c18c4f18d6 0x1b4c46b80e717d2))) (q (q (w 0x2674243854b126a 0x23c409888b92052 0x152449b886515ae 0x32641008e7a97d3) (w 0x31a426f84ff073a 0xb542d94c6b8262 0x383c03e88191552 0x1dec3868a6302ea)) (q (w 0x9d47298c6b0efe 0x1edc32086470286 0x4c44a3893d161a 0x251420d857d10ca) (w 0x24dc2a589350b06 0x23c11345b38a92 0x2c16a8859049e 0xac466a8819000e)))) (q (q (q (w 0x16cc06a80db175e 0x2fa40f48c4f0b06 0x40a445c8ad711e2 0x24f43698487133a) (w 0x121e432854b126a 0xed41d38761041d 0x31a426f822b00b6 0x1bac3be82f705e6)) (q (w 0x4c432387b90f6e 0x92c112808e80b7 0xb64109824f113e 0x1b4c1588e531cd2) (w 0x9e446b43a783ae 0x16c13a83a70b67 0x21942be81d70bc2 0xe9e49a89450836))) (q (q (w 0x376c7618fbd0495 0x24dc49e86d3074e 0x152c4788549090e 0xed42f78344874f) (w 0x3ebc029844d06f6 0x11d463484df05ee 0x1cd43d881751aa6 0x1cac37487730efa)) (q (w 0x39c13c829f0e5e 0xe9c0ec81e911ae 0x219447881311276 0x152c49a89450836) (w 0x250c4d98549126e 0x131c68e4345806a 0x40a21bdc66f064e 0x131e4ce83a78b06))))))) (q (q (q (q (q (q (w 0xc2c2f7ceed1291 0x20623b0c339106a 0x2fd45c788d705b2 0x252429c883e913f) (w 0xce441a87610622 0xacc44f87050e7e 0x84c1208a948ec3 0x227e4ce90291172)) (q (w 0x1d8481d824f1171 0x152c49a90451212 0x21944788131090e 0x2b5e1a28549126e) (w 0x39ea3b0c1830ec1 0x20643b0890905ba 0x152c49a8ad71d5e 0x21944788131090e))) (q (q (w 0x1d861a28549126e 0x3fea56bd0251cf5 0xbb463d4b0d8352 0x4c439a899904ea) (w 0x20fc286886511e2 0xd2c3838fe085db 0x2524586845505da 0x1b4c0808ad706f6)) (q (w 0x21942a58935126e 0x1d841a28549090e 0x300c7a68bea85db 0x20621a5c6d3099a) (w 0xbb6243834b05da 0x25242c1831310ad 0x1ab47428ce50cc6 0x173c73d434b8d62)))) (q (q (q (w 0x1c1c53a89b30696 0x250c3698183171e 0x4c4243854b126a 0x152449b886511e2) (w 0xbb44848761068a 0x39ec66089b28697 0x250c1a58819099a 0x26cc4a1434b890e)) (q (w 0x60c4e08b8e86f7 0x180454a860288ab 0x834795899c90af 0xf0c0d2836e9333) (w 0x32ec11b8239107e 0x180c42b84ff0a1a 0x1f4435d86bd0c02 0x20644cc82f50e66))) (q (q (w 0x25241ad831308aa 0x24f4331866f0ce2 0x23c4098854b126a 0xd142a4893710ca) (w 0x17341a582ed1212 0x17ba1a5c48706f6 0x206422a830b0626 0xd2c3578ec90ac6)) (q (w 0x121c2a589350da6 0x24dc43288f10262 0x24243b083450a92 0xc4c22a434b85da) (w 0x3a1426689491032 0xbb4484834b0d62 0x23c409883450ec2 0x24d42a489370da6))))) (q (q (q (q (w 0xbb624388650a96 0x39ea1a2c183171d 0xc6c1a082dd208a 0x24dc640883f0352) (w 0x21942a589350a92 0x206216ec2ed090e 0x121c36982dd05a2 0x341406d881885a3)) (q (w 0x27aa1a5c497099a 0x16d42dd857d03b2 0x15f42db436f8da6 0x1ec4751864103b2) (w 0x11d43ba876f0e62 0x198c073836f06ba 0x133416c86ab11ae 0x106c15988650da6))) (q (q (w 0x24dc2a58935128a 0x361c4ce436f8a92 0x3e7c1a88e7b0cfa 0x3c7222ac6d3184a) (w 0x1dcc45c847515ea 0x19043dc87b70e62 0x1b4c33184550afa 0x115649a89450566)) (q (w 0x22e469f811d0689 0xb442f7c2751212 0x75c38687b10c8e 0x33943ba876f0afa) (w 0x36c22a86ab0696 0x251420d836f1032 0x24d42a489370da6 0xbb424388650a96)))) (q (q (q (w 0x308c4ce42d186f6 0xce44e4834486df 0x11560c187490e1a 0x180e1bd85831339) (w 0x13544ce476185a2 0x3e7c44f8e7a90af 0xb46168837b0ec2 0x11b620d846d0695)) (q (w 0x15f4236836f1289 0x1ab42648ce50cc6 0x1b4c1bd82d10d62 0x152c49a8549126e) (w 0x2f3a168c48710ca 0x152c2a486d30986 0x32e458585ae86df 0x2a1417685491a66))) (q (q (w 0x121c168860306de 0x344c5a7436f933a 0xdee36986af0ac6 0xd6c236cd3319f1) (w 0xdec33a8e7b0bb2 0x26721bdc93d1b0e 0x26722ecc2ed13da 0x1bfa236c2ed08da)) (q (w 0x1ddc30e83af1616 0x26741bd85d908da 0x121c17682d10a92 0x379c16e85ee86f7) (w 0x20643ba80db0e1a 0x1abc76484970696 0xbb424388650da6 0xdbc4a28549126e)))))) (q (q (q (q (q (w 0x15f44ce854b126a 0x2fbc78142dd86f6 0x114433e8e7b1b32 0x198c32087b70efa) (w 0x106c176893d05ba 0x24dc2a58935128a 0x173c2be899d0a92 0xb441b78b07090e)) (q (w 0x335c73d42dd86f6 0x17342e782dd1496 0xdbc4ce837b160e 0xb441768487127a) (w 0xd2e0be883e85bb 0x1f406d81830405 0xb6455489091032 0x80e159886505a6))) (q (q (w 0x24241ce817d18bd 0xc7c18c8ad3107e 0x106c10188d719d6 0x40a445c84d5128a) (w 0x24dc49e8e7b042e 0x21942a589350a92 0x121c16e820905da 0x293a168c99d05a2)) (q (w 0xa8435842dd8a72 0xbb636985cd0aaa 0x20ca1b7c2131f69 0x188c7d5437b99ae) (w 0x201c06d848888a3 0x121e5d7803488db 0x405a2ecc5371f25 0x15722f7cde51a9a)))) (q (q (q (w 0x271c0b846038a0a 0x1dde06681608ec3 0x3782069c46501a5 0x132c5f9483383be) (w 0x22e67758a4b113f 0x8d41208d9b19d5 0x18341d48a909333 0x17be0d285ee9393)) (q (w 0x273e31d85bf139d 0x10f24f5c13d09f5 0x13a622c84e9018e 0x13723a9c7530e45) (w 0x31ba2f1c6bf0bc6 0x39c6a98e650d32 0x1ecc531877f0e62 0x3ef256bc41b0ef6))) (q (q (w 0x37c257ac3410402 0xbe455c4b0d8c0e 0xfdc53b4bcf97ce 0x160c2d74be987e6) (w 0x24e25b809297d7 0x302425c868501f5 0x96401a44b78a96 0x1ffc5f9c91917df)) (q (w 0x25dc0c4818b1807 0x29b63488a6c98d7 0x40a263dc17d1111 0x8745014c8183d2) (w 0x213c0be88729933 0x4d409c87929963 0x335e5d790289973 0x342e100823d1f55))))) (q (q (q (q (w 0x18c0744d1399ae 0x86c68980050496 0xa9415840e99902 0x9fc6b242a58552) (w 0x27dc3bc4d13930e 0x342c19e873f0e0a 0x21cc0c389430566 0x32042bf808d0ffe)) (q (w 0x9fc3c9898719ae 0x3a6689891901d2 0x3a6074821d1339 0x3a41548d0b0549) (w 0xb547d542a59902 0x29b464c82a48553 0x8047d540e981d2 0x92c0458272854b))) (q (q (w 0xc0a640c21b13ef 0xa8c15282111a16 0x18c3c942a581d2 0x3266074824b044a) (w 0x18c4c3823d1785 0x32640ee81e70f26 0x32660748a2f0612 0x246443981871451)) (q (w 0x1f40458d650ffe 0x3264153824b0442 0x28bc06a89870616 0x18c110408b81d2) (w 0xc1c110c2a70496 0x22e074808b0606 0x7a469785851721 0x86e10d821d0cee)))) (q (q (q (w 0x3266045821d2045 0xaac42c8fff1405 0x75c10889871932 0x87407482a50436) (w 0x7a450140e98116 0x22e045821d01d2 0x1e4a074cd211a59 0x321210dc0f701f2)) (q (w 0xa963438c070906 0x2fb2241c627133d 0x363c4864c078836 0x2694286884c9933) (w 0x240c15e88ee934b 0x210c61c883899af 0x4c447f4d13905e 0x34fc01a4d1d92ce))) (q (q (w 0x35963418f809a43 0x192c182834909ed 0xd2634086d30c9a 0x1cd453a86b905e1) (w 0xe8e75483a28c97 0x1fc2326ca452099 0x1a246bf46b98c46 0x11cc52e8e649aff)) (q (w 0x363e2548a5d81ba 0x161474585f315d5 0x17ce34486490caa 0x20d2324cbd318a9) (w 0x109a32ace6514ae 0x111e2398475088e 0x72a52bc3e308e5 0x39c23a4aeb861a)))))))) (q (q (q (q (q (q (q (w 0x376e22e81669b33 0x10226ddc1a11b75 0x81450c4de1974a 0xaec06c8ab89be3) (w 0x14e40d285769c63 0x38fe0628f709c77 0x390615d81831a29 0x44408a83971685)) (q (w 0x2d0e0338df4872f 0x131626284cb0ebd 0x391e073840f1659 0x814074c68701d1) (w 0x2162727c2a30502 0xa8c3438acb052e 0x11c2727ce4f054e 0x95c5014e4d9c9a))) (q (q (w 0x8940eb8fbd1ffe 0x3924153828113ea 0xa8c3438acb204e 0x2b5656a8db89407) (w 0x21aa501ca030069 0x39467e9881f1b22 0x2322729c4a30fb9 0xf0c46c48c98116)) (q (w 0x2b2c752803491b3 0x25da72dc2a30d0e 0xa9c5404e6ba002 0x280a540c0351406) (w 0xa948144e4f9c9e 0x396c54082fb1eb2 0x280c15186871596 0xcea152c0351c9e)))) (q (q (q (w 0x17ea17dc9191ede 0xbf44b843ab8756 0x3d041f8897685fb 0xb5c2ea80e887e3) (w 0x23142b4840a81d3 0x3a941a983570f7a 0x280e343803504ba 0xa5c52181e91869)) (q (w 0xa8464042978d0e 0x74c2ca8acb17e2 0xa04343829703e2 0x396461a4297854a) (w 0x280c14b80349487 0x3a452182ae852f 0xa04343885905ae 0x321c7b440e9854a))) (q (q (w 0x290e31188f09407 0x188c4a34a8191fe 0x38525f8c9a91597 0x188261ac24d04a6) (w 0x30c47138fab1c52 0x188601a8253049a 0xdf2618c6651e35 0x17e42fb820d073a)) (q (w 0x32062508d4a86fb 0x188434b82d31405 0xd412686d304a6 0x1886127803485a7) (w 0x280e0ea8edb118d 0xd2643c1fb1ce9 0x13346964e4f94da 0x33341134e5985b2))))) (q (q (q (q (w 0x33360f48d7b000a 0x128c72dc0dd08e5 0x39e65a786b09cef 0x2ee2742c60711fd) (w 0x36c679464d8c9a 0x35166a287069d17 0xaba169c2d3205d 0xac7fa42a5854a)) (q (w 0x28bc11b8e1c9d27 0x13ce2798864945f 0x321c544ce271511 0xa043468b6d046e) (w 0x39cc01a4c8783f6 0xac464389b69ce7 0x26de140868d055a 0x1552643c9c70689))) (q (q (w 0xa941554ea983d6 0x10a44e942a58d0e 0x152445c49d386a2 0x11844d08c8c9d5f) (w 0x268a230c5752042 0x165c80349a18942 0x2a265448e749347 0x20ec430817b0fd9)) (q (w 0x1534824409b8136 0x32163418c84991b 0x255a678c68f19e1 0x4046c849578a9a) (w 0x3b460bc900a9b23 0x194a295c52b1955 0x15248104653800e 0x17660d385d89957)))) (q (q (q (w 0x1ea276dc5932011 0x2efc05347a986ae 0x2d560e98b54977f 0x38c26e7cdcf2051) (w 0x9047124e318306 0xd661ac89d29df7 0x1efa2eec8c50bb9 0x37c47c247bf8f7a)) (q (w 0x3c168098fca93a7 0x14f26a0c1891a81 0x1b4c0f8453d83a6 0x329e0dc8ca683e3) (w 0x174a6f7c54b1bdd 0xb046c745d382fa 0x88617f82209b1f 0x131217fc23d1331))) (q (q (w 0x1a4466644c5899a 0x2d962a58b649333 0x3782059c3470165 0x1ef44f04ccd86a2) (w 0x7e34b801e93c3 0x3eb21acc54d06b1 0x74c1674de1830e 0x24e25c8092859f)) (q (w 0x3ea666c3551999 0x1a440f040fb8a96 0x3c764e0817083c3 0x2cb278fc2db0011) (w 0x11d2794c13300a2 0xd2432f4f2b86ba 0x17cc32e43498cc2 0xc1459b8da909d2)))))) (q (q (q (q (q (w 0x12843e244e9863a 0x197e1908e268be7 0x2172441c1411105 0x28c479d4b1b9636) (w 0x16862d08368966f 0x15d20d1c1a315e9 0x266401a4da98352 0x115c5e98dbc9e5b)) (q (w 0x15245308ccf07f6 0x20c6b343fb9956 0x3f415844579d32 0x3c715800910b2) (w 0xc7618e8fdc999f 0x36f66fc8dfb0019 0x30c64348c3110ed 0x21e27a5ce7d1fbd))) (q (q (w 0x37fc40f4cdf99be 0x4840c94dff9fae 0x36f41098cf89ea3 0x15642c18ecb06b6) (w 0x1566338854d1bf6 0x87c54a824110b1 0x33c452f81c303be 0x160c21c84850cb6)) (q (w 0x1a2c2a68dfb2006 0x196e83c9028890b 0x297e81482511d3a 0x297a7abc2571b79) (w 0x1e8252fc0350c52 0x3d666da8dbd0b96 0x3d6e01a868b1065 0x36245f58eab1aed)))) (q (q (q (w 0x36f471482131df6 0x3d6c755c5831eb2 0x15343458a5f0b06 0x15642424f5b806a) (w 0x15665c48dbc890b 0x15347afc2511ead 0xd47ad84852052 0x3d6e1d0899c890b)) (q (w 0x3d6c7b3c2571cdd 0x189c01a8485133a 0xd44ce8fd1090b 0x3da64ce803504a2) (w 0x310a7b5c54d1ebe 0x3b2c61d83550c3a 0x22341098e750872 0x24f42a6868b17d6))) (q (q (w 0x40a42c18cf1090a 0x357221ccf691ed6 0x40a42c18439043e 0x36f221ccf691ed6) (w 0x1a2c21c8d891066 0x3dac81485830a9a 0x3efc31d44399ed2 0x121667c86091b72)) (q (w 0xc1a21cc4390069 0x5a2304c5af1616 0x5160a4814500ba 0x240a678cfb102c5) (w 0x29327b4c8130596 0x4c44784f6b8642 0x385a7b6c865126e 0x84c5f54e178262))))) (q (q (q (q (w 0xf4c1e485f69ee3 0x39fc7fc81708793 0x3e1658581489f03 0x30327c6c2131ab9) (w 0x18c0a44c0d83f2 0x1c005808e8293 0x31ae63588729f3b 0x234258dcb1b10ed)) (q (w 0xaf44d44cd799ae 0x1d927cfc8e71232 0x188c4d44485890a 0x3bb41228c2e9f43) (w 0x30be15e8834848b 0x1ac27d8c2050c75 0x252223fcc8508fe 0x12243fa4fb58a0a))) (q (q (w 0xc5c4824e979d2e 0x58a557caaf1072 0x3ed449b4145828a 0x28e61898a389f6b) (w 0x17de2fb89a30bfd 0x29b25f2cbe50af5 0x15f4583864704ea 0x11405b4fb98c7a)) (q (w 0x117c4da8d169f7f 0x24641f6890888bf 0x3f0e260848e9a2f 0x3f1e2c18c190bed) (w 0x19827e5c253140d 0x13dc58080bf038a 0x10d45fe83ad091e 0x27da7e9c439191a)))) (q (q (q (w 0xb2c43b49f7843e 0xc448414fdd9012 0x6b47704fdf905e 0x128471b88ba9dc3) (w 0x9546b34e37892e 0xefc28c4fe1849e 0x36b42038ccc8a33 0x32b45b88b46999b)) (q (w 0x2d246664b478a72 0x2e82656cc711bde 0x3336430882f014e 0x280c22f8dc31acd) (w 0x3f9e4368aa50b8e 0x117e2e3845f1545 0x21b45258fe714f6 0x20241658ccc9fcf))) (q (q (w 0x3d42434ccd90c2 0x6f43a9827a9fe7 0x136432080b10bd2 0x106c61884a509b6) (w 0x219a13dc87710d2 0xacc162827b1fe6 0x1ebc51f82950b36 0xc5c43b873b0fa2)) (q (w 0x333419b82d310c2 0x2bc439d87d90e92 0x20bc1698861062e 0x21d213dc87710f2) (w 0x3f9c13d84d99e5e 0x21b45ab8a4b1a9a 0x794556427b89fe 0x55613c815483cb))))))) (q (q (q (q (q (q (w 0xcdc3a9ce8110c1 0x21d439d87d90e92 0x79422f887709fe 0x21b4525887914f6) (w 0x33366e38b1a9863 0x1d4a6e3c41b13c9 0x117c6668c31062e 0x21e413d81e514f6)) (q (w 0x21b46a6882f1496 0xb6476441e59556 0x392c2bd427b8d0e 0x18a440c445f8992) (w 0x1d9429e8f0c8ea7 0x14d42988125006a 0x1e523b2d0290a46 0x3efc525479596a6))) (q (q (w 0x14e40e982db175a 0xa125a9c5350a62 0x1d7429a853103aa 0x314a142c75d0eca) (w 0x23c441f88d70836 0x1d943ae4c31926e 0x314c3a680d698a7 0x314e11e82411b36)) (q (w 0x2ca646d8b2910d1 0x2c0c666c6830ec9 0x2dc3698dd89607 0x31bc4734dd98d62) (w 0x1d34618862312ce 0xcdc39f87af0eca 0x13fc0ea8dd90566 0x148c29a85310a72)))) (q (q (q (w 0xbac12082850eba 0xacc59e8b289bb3 0x1cfc3418a3f0d62 0x37640bb833b0eca) (w 0x1d7429184ff0622 0x33bc50b4b3d850a 0x1ad42a88b3d11a6 0xa1458186cb0cc6)) (q (w 0x7443ae823d0482 0x213c3118c309607 0x13fc58187650e9a 0x198c3ae85230a72) (w 0xbac11e82410d96 0x2efc745882e9607 0x744421841b100e 0x1d74291853909fe))) (q (q (w 0x2cf61428b031cb2 0x3c1431182030069 0x1dfc3b2870d0e9a 0x14e427f841b1a56) (w 0x30c66968e5905d6 0x1cfc3828ed110d1 0x2074486818f1112 0x34b41598b3d1862)) (q (w 0x8d48228b031cb2 0x148c1208c53050a 0x321c4344b038eba 0xc1c0c7811d121a) (w 0x8d447a881d121a 0x396411e875d0a46 0xa1469682b305a6 0x484183885e967b))))) (q (q (q (q (w 0x2b9c4774c31823a 0x1d243d9833d1e36 0x30c426d877f0ef6 0x74459e841b177e) (w 0x198c29c84ff046a 0x8f4120875d0d96 0x34b415982d31cb2 0x106c32247b3850a)) (q (w 0x20e442183070606 0x14e427f82350f66 0x1d7436586630a46 0x20e2322c23d0482) (w 0x5f44df47b39b02 0x26fe27f885f0242 0xbfc4df904511dd 0x9046cd87b30836))) (q (q (w 0x8f411a875d0a72 0x333435847b38c8a 0x1d7414287b30566 0xa146c088f4850b) (w 0x8d46298b030c8a 0x148c11e82411b36 0x1d92142c8bb0eba 0x152c66e8a4b06d6)) (q (w 0x9040ea8d9b050a 0x1d742918531047a 0x1ece3458c76850b 0x19e24dfcfbf1f89) (w 0x3dd47bc89690c8a 0x3e0c08e81fd136e 0x39fc0b9817101aa 0x159c29c86d31f02)))) (q (q (q (w 0x152c4a588690ac6 0x3a220fec54912c2 0xacc05b83991432 0x32643118967067a) (w 0x1c1439f8937121a 0x20c311896703fa 0x158c2b385650a62 0x14e464c893710d2)) (q (w 0x7f62a489611496 0xcf4322c2b3016d 0x22f412e8d9c9297 0x152449b81fd0fe6) (w 0x83483a85fa83fb 0xbd413a839d10ea 0x1374209841b0246 0x34ac09383111fbe))) (q (q (w 0x13fc417885f10c2 0x5d2091ca3f0e66 0xe941cf837718c6 0x344c5258c691d22) (w 0x20c4424883f1072 0x14e427f8549108e 0x152c45d8a3f0e0a 0x20c658f876486ef)) (q (w 0x245c4188a9b1235 0x242c48481211762 0x14e427f854b1076 0x2df4427484783fa) (w 0x152441f8a4b0c46 0x1b4c7a485650a72 0xf844a248bd8a96 0x136c26e88c30836)))))) (q (q (q (q (q (w 0x28fc382812102fa 0x2c0e313884c95cf 0x13fc573883f117a 0x2c0c41f4b3d8a72) (w 0x8040074b038a72 0x28c08c8bdb047e 0x230c0b7807d01aa 0x2c0a5d8c12102fa)) (q (w 0x2cf476d8bb11062 0x14c429c854b0da6 0x7f42b185670aca 0x2c0e51f88470e0a) (w 0x2c0c4a78bb11081 0x14c429c854b108e 0x7f42b185670aca 0x5b2423ca3f0e0a))) (q (q (w 0x21940f28a7b04ba 0x29ea423c565108e 0x2b62581caad16fa 0x8f411a80b713f2) (w 0x8044df4ad9850a 0x38747e749bf9eee 0x26fe56c89be9763 0x14e42a486d31606)) (q (w 0x158c2b385650a62 0x2b660f2854b10da 0x2dc5dfc2b3066d 0x218456c885f0622) (w 0x159c2988539105e 0x2b66423873f0ac6 0xc1a618c5fb1339 0x3a4441c8f751f7a)))) (q (q (q (w 0x314e100811d0242 0x318e1838e3f0605 0x1c005824f0129 0x344a04acbdb1f4e) (w 0x3e9c6318f03073a 0x2a5c6e4884d1f7a 0x25406a81750e0e 0x20fc41d83370616)) (q (w 0x80403e82b309fe 0x5f419e409598a6 0x19e03383c4866f 0x24246b9824f02d9) (w 0x15241008095066e 0x159c2b285310a72 0x211c39f81fd0ac6 0x256159835315b2))) (q (q (w 0x80411f800d00f5 0x14d429c80950146 0x2dc1a985670aca 0x158c2b385310a72) (w 0x2567a48a4a80f7 0x1ee2a586d300f6 0x74c0ea88c504e5 0x1cfc322833682db)) (q (w 0x1ffa19bc8c30e0a 0xcdc04186458c46 0x26c2b185670a62 0xb4403d81fd0a72) (w 0x2df219bc2d11d66 0x24240418f871062 0x159427f85490fda 0x20c652585390136))))) (q (q (q (q (w 0xd4423c25717fd 0x159403d816d066e 0x2cf44df8376866f 0x159c29885490da6) (w 0x152c42081fd0ac6 0x15940b68a4b1076 0x20fc03d87df0106 0x1cfc4a543778a72)) (q (w 0x14c419b883b06ee 0x14e404d85630ace 0x1cfc625433780f6 0x20bc42f812306ef) (w 0xbfc172412390c2 0x2ec410082a31ace 0x21f2151c2011c8a 0x39141518bdb1f7a))) (q (q (w 0x1f8409180b70402 0x1b4c0b6833710ce 0x14c429c85490a96 0x7f42b185670aca) (w 0x36f430d40b780f6 0x1d92151c2d502db 0x24408d8c5b1caa 0x3e745ed802901fe)) (q (w 0x159c2b1807b016e 0xbfe2a585390a62 0xa8c1288f031339 0x2f6c01480ff05fe) (w 0x2dc0488f9d00ce 0x14e42a4854b00f6 0x19e2b185670a62 0x10943118d0111fd)))) (q (q (q (w 0x3a4441c407b8106 0x2a7417240b78242 0xbfe4898a4a8547 0xcde29c88491495) (w 0x3aca212c8f91495 0x1ec3f548319062 0x217c21283990086 0x13fc2a488f911e2)) (q (w 0x1ee03385310a72 0x2132212c5d3109d 0x188c2128a190ba6 0x2002212c083150e) (w 0x1ff420d8765163e 0x3a4427f8a871156 0x10c43f448018a72 0x2eac3be80d501ce))) (q (q (w 0x20041f086d309ba 0x13fc21287df0622 0x14e40fe8e910aca 0x109603380430732) (w 0x312c39f89751679 0x1fc4188863b0d82 0x1b4c212883f05a2 0x7f42b2853909fe)) (q (w 0x109603380430732 0x10c21281230fc1 0x19c0fe85390da6 0x25403d854b1176) (w 0x20c203dc54b0da6 0x242443082ff0086 0x19c0fe807b1226 0xbfc0be833680f7))))))))) (q (q (q (q (q (q (q (q (w 0x14e404d804303ca 0x152c3698f48812b 0x3dda0feca4b0247 0xc847394425839e) (w 0x11401f84251eee 0x25403d81fd06a6 0x10962a4853900ce 0x27e433c8d6f1339)) (q (w 0x1b4c1cb86b101fe 0xc8406983990ac6 0xfc0058f77042a 0x15242a585350ace) (w 0x7f41a98539008a 0x2006033809500f6 0xc8401f8a830069 0x14e402285491eee))) (q (q (w 0x25403d81fd06a6 0xa8c6c0403f80ce 0x3ddc10a8801007e 0x158c29c8549084a) (w 0x1141a9809500f6 0xfe03381fd0732 0x2d4c2a490451b79 0x16d2033c03f0ace)) (q (w 0xe343b2899d20fe 0x2f6a03dc03f0da6 0xb4c0078f1f01fe 0x1ec04ac15d208a) (w 0x14c429c854b00ce 0x159c01f8b530ac6 0xe6404a40679496 0x14c429c854b00ce)))) (q (q (q (w 0x159c01f8b530ac6 0x39f47fc403f9496 0xfe091803e80cf 0xb4c193828505cd) (w 0x1b1c7d88a7a80f7 0x1b4c6b38f4d05ce 0x964407409585a6 0x298c0b78e0f031a)) (q (w 0x136c3bf877b0e1a 0xb4c17c88bb09fe 0x158c01f807b012a 0x152c29c85650ace) (w 0x13741af841483fb 0x1c1c5ec8a9706ce 0x23a44148bf50952 0x413c4a28989114a))) (q (q (w 0x22ec27f81fd0836 0xfc03d809505a6 0x14e42b285670ac6 0x5e467941fd8a96) (w 0x214c4158903042b 0x104c5f6847c850b 0xa8e45d865d09d2 0x2ca4584896904ea)) (q (w 0x1b145b182c111ea 0x3d340bc82e712d6 0x210c46d8fd5103a 0xd9e16982f91176) (w 0x420c46882c1187d 0x1c2413a87350dce 0x22ec23e82a30e0e 0x188c41342a385a6))))) (q (q (q (q (w 0xb4c17c82a30733 0xb441328fa1031a 0x1b143638b631f62 0x3f147a682e70616) (w 0x2541b382d31db6 0x158c01f807b0aca 0x14e429885350ace 0xa8e369854b0a92)) (q (w 0x7f44d6841b0509 0x3d341738b63016e 0xb4c17c88bb09fe 0x1ec2b2809506ce) (w 0x14d42b38563007e 0x152c2a485390a62 0x8520fec2a30da6 0x3e9c4c58bd70836))) (q (q (w 0xa8c0fe831d1cda 0xbe403d809506ce 0x152c36982d31176 0x14c429c84ff0a92) (w 0x158c2b385650a6a 0x2acc19d407b807e 0x1cfc26d841b1236 0x11f43838705152e)) (q (w 0x13fc2a588bb016e 0x14e401f807b014e 0x162478840958a92 0x5ba05bc98b006a) (w 0x233442641fd9936 0x48441f8fa70c4e 0x2dc20d81fd023a 0x13fc2a580951176)))) (q (q (q (w 0x14e401f807b014e 0x2de2a588ba812b 0x20943118b7d104d 0x208440c8a4b0c4e) (w 0x159404a80b701b6 0x79204ac549007e 0x15942a480951606 0x188c5be8966812b)) (q (w 0x24dc4b08a4b1d12 0x2562a48565012a 0x3a24311853d12cd 0x152449b85350a62) (w 0x36c20d81fc816f 0x188c4aa8827134e 0x14f445e82d10242 0x77c525855503ae))) (q (q (w 0x152c3698765006a 0x29c29a853109fe 0x74c29c803f00f6 0x29ea01fc095016e) (w 0x25401f8aad0a7a 0x3f1201fc5350a62 0xfc3698edb0742 0x292a03dc5490a96)) (q (w 0x1ec4ce40958b9a 0x2f942c1876480f7 0x159c2b2807b0c1e 0x1b4c76d8fc50ac6) (w 0x1ee2a4854b007e 0x1ec05bd0791339 0x8563378b8880f7 0x1d9403d8b1f007d)))))) (q (q (q (q (q (w 0x1ee188833a807f 0x1c1439f8f6910a6 0x29c03388bb171e 0x1cfc03d42858596) (w 0xa8e45d8b8f0e0a 0xd9e122832d1dd9 0x214220ac03f1202 0xfc20a82a306ce)) (q (w 0x152414280a700ce 0x31ec48142858a96 0x3bb43318b5910a6 0xce41858ab30d9a) (w 0x1c244e5803f050a 0x22ec5c787050e7e 0x29c2a480670a96 0xb4462a8946850b))) (q (q (w 0x137c23a849707be 0xa8e20d8d051c86 0xa8c421807b11e9 0x1c1c54b80db050a) (w 0x1c1439f870914c6 0x19c2a588bb171e 0xa8a03dc0a70a92 0x298c3838a9701b6)) (q (w 0x152c45d8b8f0e12 0x160c2428918850b 0x246c5608f190c46 0x1ec4868909050a) (w 0x1524033803f14c2 0x944586407b814e 0xd4412882706cf 0x1ec40c86270c46)))) (q (q (q (w 0x181c7b3407b807e 0x313c16a8ff6882b 0x13143e38cc111ce 0x259c4d3902903be) (w 0x188c20a8fab133a 0x22ec53085490c4e 0xd436686630a96 0x235a212c03f0d9e)) (q (w 0x1f1c10081251efa 0x24dc4a28e7b0c0e 0x22ec2a4842505a2 0x1b3c36686630a96) (w 0xc444844425807e 0x10544ff44db907e 0x109426d86270c46 0xd403d854900ce))) (q (q (w 0x23f203dc03f0d9e 0x23c431386231d0a 0x1ee01f86cf00f6 0x1ec30786151339) (w 0x2f2203dc03f0d9e 0x39407080530bda 0x3e0417a84df076a 0x1ccc51f8ae708fa)) (q (w 0x20fc0be888b0e0a 0x105649b89450836 0x29840928b070909 0x5f420a8f06884b) (w 0x19c2a588bb107e 0x94419644158a92 0x7a46858dd488fb 0x29145cd44e98da6))))) (q (q (q (q (w 0x5f427488e7164e 0x40a44278967134e 0x1054311803508fa 0x1524033854b1176) (w 0x23fa20ac07b0616 0x23c4311803508fa 0x22d220ac07b082a 0x10544848eb308fa)) (q (w 0x3624196407b80f6 0x1ec81480350b06 0x36b44f74415933a 0x1b3c307899c88fb) (w 0x3b02274c03f082a 0x14f6814803503be 0x15243698fc50c32 0x159e01f8a610a96))) (q (q (w 0x1b3c2b3860d1339 0xfc20a86cd09d2 0x13a683c841580f6 0x298436986151f89) (w 0x1ec2a4854b007e 0x1b3a03dc4e9082a 0x1ee01f807b1696 0xfc53d83671559)) (q (w 0x1ee03d885b00f6 0x1ec1b3ce8114f5 0x13a65b38fb0882b 0x3f122b3c03f1499) (w 0x29842b38589a04a 0x152c01f86d30a92 0x77c62745b580f6 0x18562c18e090bdb)))) (q (q (q (w 0x3f142749029133a 0x19cc2da83270d86 0x15242a58a610cde 0xc9e01f807b0da6) (w 0x29843698b4f0429 0x22cc2c444e9807e 0x152c2a486d3064e 0xc9e01f807b14c2)) (q (w 0x385a2c4d02500f5 0x9e420d84051942 0x3f547378d7b0f0a 0x3c004869517ae) (w 0x389c73d8dbd001a 0x1b4c527898b1c56 0x152c45d803f14c2 0xc9c20a807b05a6))) (q (q (w 0x31ba03dc5890a92 0x1ec439a8b27162e 0x3c441518e88864f 0x2a5c2a588bb0a92) (w 0x10163848a630e0e 0xd420ac2571315 0x16264a28623134e 0xd42dac2571fa9)) (q (w 0x24dc31189670d8b 0x22ec2a485890546 0x298c3838a970a96 0x1ec01f8cff0e12) (w 0x1b1468e42a3880a 0x4c4744862319fe 0x1ec01f82a31eda 0x3e247ea42a38a92))))))) (q (q (q (q (q (q (w 0xd43f981a704aa 0xb4c48681830912 0x4747b6813111b6 0x101603d803f0a92) (w 0x16266b982d30d29 0x1b165278cff1e31 0x1fa23bdcdf70fd9 0x16243bd82d30e4a)) (q (w 0x10141a28c890d8a 0x152c45d803f0546 0x93c73642a380f6 0x61c3ee803504aa) (w 0xb4c40a881d1386 0x16261ef8474880b 0x1c2454b8a6309be 0x4c420d84050e0e))) (q (q (w 0x206440e88111052 0x152c45d85490546 0xd47dc84848547 0x188c3138827104a) (w 0x101640c8a610f6e 0x147422683df1a0d 0xe7c1d286d70f02 0x1dcc3be84df18d2)) (q (w 0x20a4098841b080a 0x206440e880b102e 0xbe407280db01c2 0x154435a82a301aa) (w 0x152403d814b007e 0x216a151c54b1176 0x29ec5568cfd1eae 0x1ec01f85490546)))) (q (q (q (w 0xb4c19482e68547 0x13a43d4899c873f 0x91433785c315da 0x17b21d2c03f14c2) (w 0x2c6481480350b06 0x40a429e8614880b 0xfc1d2840503a2 0x121419a8df089d3)) (q (w 0x1524202867309d2 0x2dc01f83a514c2 0x33f467f899c866b 0x13a619a8fc5074b) (w 0x15242a586d30546 0xa8e03d803f14c2 0x13a229ec3351f89 0xfc53085490da6))) (q (q (w 0x274a274c54b00f6 0x3c6448c87ed080e 0xfc53081830302 0x3994193872a8bdb) (w 0xc9e40e88290262 0x4c41f18d8f12d5 0x185613c8e5d1a2a 0x4c43038b731375)) (q (w 0x25a448d8f11134e 0x152431185ed0c2a 0x60c14245ed807e 0x24dc4848f6d128a) (w 0x2bfc01f83270bda 0x152c45d8b3909d2 0x371a142c5490546 0x21dc53d8aad1dd2))))) (q (q (q (q (w 0xa14434880910ea 0x22ec151803f0a92 0xb9a142c4e90a96 0x1ec14283290352) (w 0x15ea142c2a3052a 0x1aa46de83278b02 0xd0436786cd0402 0x152416e83290352)) (q (w 0xa5429d42dd807e 0x19d45308ce28a77 0x17b601f86cf050a 0x75c4ce86330249) (w 0xa14274854b0bda 0xd3c7cd8e788bdb 0x2984369853b0bda 0x1ec16e82a3007e))) (q (q (w 0x34744dd45ed850a 0x29ec3118919104e 0x1d3230ac54905a2 0x1854212853f169e) (w 0x15242f6830b0d86 0x13a4151803f14c2 0x17b603d828505ba 0xc2c30a841d0849)) (q (w 0xfc2f686cd0a76 0x13a403d828505ba 0x1d32142c5490546 0x23fc29f860717a6) (w 0x1be4313862311fa 0xa14478803f14c2 0x23f475580348547 0x15243698627066a)))) (q (q (q (w 0x24041b288fb11e2 0x3da465a8d0508e6 0x60c15183c71206 0x204c45d803f11de) (w 0x23c42a488f510be 0xa162a582851d2a 0xa140d482dd073d 0x104007428580f6)) (q (w 0x2fc12380790226 0x5140b181690016 0x19ec5908355019e 0x8041208fc48547) (w 0x1b3c151854b0da6 0x298403d8285034a 0xb7601f86cd0a92 0xdcc1e98f9102c9))) (q (q (w 0x15ec2dd86190996 0x77c2c0820504ae 0x15242a586d3006a 0x1b3c03d8285034a) (w 0x2e1c59f4335807e 0x152c19a86d30b06 0x6946ef80cd1b56 0x1b34339807b050a)) (q (w 0x4341934335807e 0x161459f80351ce2 0x19cc6ef80cd1b56 0x1b4c2b38fc5066a) (w 0x1b3c36682a30a96 0x298403d8285034a 0x17fa086c549007e 0x594694807900be)))))) (q (q (q (q (q (w 0x3d1c155405f9f0a 0x1e40b243278da6 0x46407f80051f22 0x2eb41ad8045064e) (w 0x434306805f0ca2 0x3f146ef80cd0ce6 0xa8c16e85670da6 0xa140d286cf0d9a)) (q (w 0x152401f8a6100f6 0x2e40a440458a96 0xf341e980a302ca 0x3f14022804108fa) (w 0x1b3415186730ace 0x29842a486d30d9e 0xa140d2854b007e 0x1b4c29e404180f6))) (q (q (w 0x152c01f8a610a92 0x11603d80410656 0x17e46981870fd1 0x1e648681870fe5) (w 0x5b2086cdbd06fd 0xa8e2a48149a0f2 0xb7603d80410656 0x2e643af82551b99)) (q (w 0xd426281df0af6 0x1b4c4ce816d2052 0x69401f8a610a92 0x1ec020832b050a) (w 0x110a020c2dd008a 0x33c08984690186 0x18641708dbc808b 0x1b4c1ad8b6708be)))) (q (q (q (w 0x1b3c1e68a610a92 0xa140d284cd0af6 0xfc366867500f6 0x1ec01f83a50082) (w 0xf342ac861885bb 0x2c1a193c6d30d86 0x26746de8db91982 0x13342bd8549064e)) (q (w 0xa140d2803f0082 0xc9e03d82dd0656 0x2433a80470089 0x3e545b384070802) (w 0x29842a4854b064e 0xfc02084cd0af6 0xb741958285034a 0x8542e1404580f6))) (q (q (w 0xb741958045064f 0x1ec1428041099a 0x10601f8a610da6 0x216473a8fa90605) (w 0x1161758a611eee 0x1ee2e785d52051 0xfc02082010089 0x1040228b5b0a92)) (q (w 0xa163698549007e 0x1ee03d86d31855 0x188c4ce860d16e9 0xeac016808e85bb) (w 0x77c1258255190a 0xb745ba8035043a 0xb44311899d2052 0xb3c26184c90082))))) (q (q (q (q (w 0xfc2a48045050a 0x41e402242858082 0xfc2a482d1059f 0xf7c72342dd8082) (w 0x27440be8c5f00fa 0x33ac1918045109e 0x87420d88e71232 0x259c4d3808b06f6)) (q (w 0xa8c4ce8a7b12aa 0x152c16e8623006a 0xa8e2a48041007e 0x1042a4803f059d) (w 0x1f5216ed029059f 0xd3c53082dd10ae 0xa8c020803f059e 0x230c596883685bb))) (q (q (w 0x1b0c20286188657 0xfc02282a3050a 0xb7416780410a92 0xcd6167899c850b) (w 0xa1419a83a71885 0xb7416785490546 0xb3e6998040850b 0xb7618186510c11)) (q (w 0x1b340208549059e 0xa16151803f050a 0xa1401f80b70089 0x102022c5490082) (w 0xfe022803f1ed6 0x180a020cb491825 0x13cc4844045892e 0x90c11c89f8850b)))) (q (q (q (w 0x11cc1ec89dc8487 0x1c143c3870914c6 0x341454c8d2a8547 0x39c47bc42cf8836) (w 0xdee31e8ab4866b 0x21ac48785d311ed 0x1ef42e1437f908a 0x160c01b4215842a)) (q (w 0x1f479988ee873f 0x283c4e1829d074b 0x1a821d3c70d0e62 0x1e443e585610c62) (w 0x24744698be7074e 0x247a1d5c035102a 0x1a841d583e719b2 0x1e443e585610c06))) (q (q (w 0x2f9c48e84af074e 0x234c06c85511b22 0x14409943a7902a 0x2a414e8e650036) (w 0x1bf43988a0f02de 0x352c34f87cb0e1a 0xf9c50c891f0cca 0x12bc44289070ac2)) (q (w 0xeae06c85511b22 0x283c14e8e650749 0xe9606c870d0e62 0x1a842df83ab1a2d) (w 0xe943c887cb0ac2 0x234c48e84af074e 0x20542a88d9117ce 0xe0e1c18452874b)))))))) (q (q (q (q (q (q (w 0x221a1d2c3a50069 0x35f21d3c0ef01e6 0x10e45bf43ab8d12 0x10d43458cc8878f) (w 0x227c5ab43d38a9a 0x85612282148803 0x21ca105c20b1e7d 0x91648c87ff030e)) (q (w 0x28ea02fc05f10b9 0x101648987ed0bde 0x61c3ee87f90bdd 0x31a2202c4050306) (w 0x31ba20ec41b15ae 0x37441ad44258cca 0xf2c27a42cd859a 0x3a8421a840b14e6))) (q (q (w 0x106c09884de8817 0x114e250846e8887 0x21da03cc07910d1 0x26b44b5882b1c66) (w 0x60c43b445f92b2 0xd1441344699056 0x270a23ec8731a3a 0x34ea257c8351372)) (q (w 0x2e2c5c744c3800e 0x26da264c82d10f2 0x2e4476b80c70186 0x2122265c2810d1a) (w 0x79448984df82fa 0x227c2bc857516ca 0x12ec2a5809b02ee 0x21b2274cad1014e)))) (q (q (q (w 0x2d4226fc91309be 0xfc45c44f38a96 0x14f67a1883e8a77 0x3af229fc627107d) (w 0x1d2435b455983d6 0x130a2b3c7750eda 0x188c41f458181e2 0x175680c85f88b87)) (q (w 0x17b610e8efb1c19 0x334a2ffca311069 0x2fda304ce2b1c4e 0xc9400746159656) (w 0x18c67f689728c33 0x32b2339c5c70249 0xb045354675834e 0xc02354c0d91182))) (q (q (w 0x31420d1c31b0346 0x2d5c80b4301827a 0x2d5a35bc5491bca 0x152477385211de2) (w 0xd9425084728a43 0xbc01489f48d87 0x1b5e160829c8d8b 0x1cae8268a450c2d)) (q (w 0x83c302871f0f4d 0x8b4027806f0bca 0x1c0453a81510d7e 0x396a027c33b0e82) (w 0x1052037c3e30952 0xab220ac8cb04a2 0xbd2156c2d90d0e 0x105406b45e58626))))) (q (q (q (q (w 0x231c2e38e3881af 0x18162338612882b 0x1c7e0f381e9003d 0x323a3a6c3d917b1) (w 0x7ac71e477b840a 0x1e0611e8e668eff 0x4052223c76b088d 0x9446b94785835a)) (q (w 0x1ea616987a784ae 0x1e0672a87810605 0x22d416987a914fd 0x60424447a985a6) (w 0x1f56794816e8f7b 0x15cc6e0842b0c29 0x208a30ac68b0a96 0x1fce6d387538ea6))) (q (q (w 0x25610a80951539 0x20d2400cea116ad 0x1a2405c313159e 0x108c3e148019002) (w 0xeac06b47c38b06 0x14042818a768757 0x6760ce881e901f 0x35a414c2cd1fa5)) (q (w 0x1f5c3f448319dfa 0x200c04189468faf 0x94c126831c9083 0x3744734851806a) (w 0x2d9c7794857904e 0xfec681485b8a66 0x35a1fdc523007e 0x9c023486798c2)))) (q (q (q (w 0x9e24681170712 0x1fca1c4c59910b1 0x148c771487581b2 0x198633080d690fb) (w 0x176a452cde901ad 0x2cc406b45db8b06 0x22ce07388ba9157 0x4c47d78e8302e9)) (q (w 0x1b4c24648b981ce 0x21d474644918922 0x22f65db80d690eb 0x26a2460cbdd01ad) (w 0x3852462cacb04ba 0x232e10e8307047a 0x251c46582571f41 0x263c7528fa09197))) (q (q (w 0x61c78e48cd928e 0x21dc0478d63123a 0x18c08e898f00fa 0x2334181830b1196) (w 0x3c3c4628803043a 0x5dc2a4851e918b 0x137e053809b09be 0x29f448c825d1169)) (q (w 0x231c304451f8136 0x5f42e18cb0919b 0x23a653d85c394fe 0x2a921a5c34b1211) (w 0x170e04d8d6d0b86 0x3c6456084d51169 0x27f43008d44916b 0x1ea44778c4311a6)))))) (q (q (q (q (q (w 0x244c56088b50b06 0x243428684391216 0x3c6401f891f0a92 0x36d453f490190c2) (w 0x247440a8cc11ae6 0x10e448584a10946 0x295c596491b8b06 0x1e443c3870d0eda)) (q (w 0x274c3f6494581ce 0x246448a83e707de 0x2514311855d0ac2 0x2b0248ac9131212) (w 0x245401a84971236 0x10e4487890b11a6 0x2404485cf190f52 0x240641d88610b86))) (q (q (w 0x242e43085c31215 0x308c48c821906f9 0x2b0431188ef0b06 0x24244898439116a) (w 0xfc48f8549121a 0xd3c1aa890b1e32 0x53a1bec83b1202 0x270442681210ef2)) (q (w 0x178a0a7c627156e 0x2eba2f1ca9714ea 0x5bc15988d701aa 0x1d043838ba11736) (w 0x250428681210bc6 0x3ac40a78287107e 0x296c4ce8e89006a 0xdf421c85c3024a)))) (q (q (q (w 0x53e797803f0a92 0x23c22f1c3171e0d 0x22437b804f05ea 0xd1c1f080551116) (w 0x31e426e80e501c2 0x1ccc51f88c302de 0xd412885e30e0a 0x48418b90291366)) (q (w 0x13e21c8ac30a1a 0x13c4b185491ad5 0x3cbc2a4837d0b86 0x13e01f9035101a) (w 0x287c4cc82051f89 0x10e436984cb006a 0x13c2c185491bf6 0x18d462145e3829e))) (q (q (w 0x195c21e855906aa 0x7ac76b8b3f1afe 0x160c21c86d3000e 0x3bfc0ef8eaa8ab3) (w 0xe2237bc4390da6 0x1bdc26985c71f1a 0x1b4c77f81df0b06 0x268c6ae48b58872)) (q (w 0x308c1a78c431eb2 0x3bfc0ef8583116a 0x2faa45ac4390da6 0x22d476b800b0492) (w 0x1b4c01a85591dfe 0x160c2a4803f0872 0x37ec26a80348ab3 0x13c2f185590a92))))) (q (q (q (q (w 0x3b64596404f829e 0x1566073807d1d86 0x178e126824f140d 0x359a45acfe1140d) (w 0x281c7e5904516ee 0x3e5a461c0350aa2 0xebc0308dad00d6 0x93c5e1490187fa)) (q (w 0x27c01a890b84aa 0x3fa04fc5691eaa 0x44c08d802905b2 0xd204ecf9d013a) (w 0x1aac233809d17fe 0x1b4c6e68f950c72 0x15a47aa856d0a96 0x15a47aa8b66813b))) (q (q (w 0x3c0c0358df48237 0x8fc11e8165133a 0x1ac402782e11f8a 0x15243698b6919d2) (w 0x15b42b2854b007e 0x27408d85691eaa 0x3d547de8c30922b 0xf0c1e682050ad2)) (q (w 0x46c48a8391081a 0x246204ec09f013a 0x18847e2409f88fa 0x152436986711712) (w 0x36b42b48f550a96 0x373223ec5691eaa 0x3f1423e89158742 0x15242a586d31712)))) (q (w 0x176a48dc5691eaa 0xe4448d86f316ce 0x152436986ab1712 0xe462b48f550a96) (w 0x2edd045009d 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14794586003383372562438),(4,125355869667463),(6,125355869667467),(7,125355869667475),(8,657604719695413264),(15,8486502173637977514081),(19,36890458415883496521294012752573137040),(26,174),(27,1108019114163789971),(28,14564114486),(31,16980386015),(32,4908915121298927841068248936841417),(34,12987485177736650776608),(37,2535548817783202240660741470543901),(38,75264524660127665212891353),(39,1094498419476005020),(44,1108019114164297941),(45,2332739577330310856690096788619295),(47,864791193677381665),(50,1058449279075868826),(51,981886983817388059),(52,133605495619799),(55,103367622080973234130591759),(60,981890281547448353),(61,136904164704425),(68,193138594659002634868287946758),(69,1080966727188471920),(72,11678122127),(73,76473229073770815925461207),(74,626472924587566015748528414936),(77,105563586428961),(78,1121520017240367257),(79,708174246064059604523383914583),(83,105563586494497),(84,708186330525489717430808944659),(89,2028471242300489109506482273075206),(90,916177787583101432530488442964),(91,1917097),(92,8117414157133615882380),(101,16107618358),(104,134700376170642),(105,121506505072786),(107,1982578),(116,76171514141193877023252652),(117,118477903405421912725274630),(125,609136020975763665466160767176),(132,626472622171585122908642083016),(134,119858311528527),(141,9187564039927578132689),(145,15369773279),(146,1917158),(149,8670987639222433071242),(153,1825580289944514897476308764278790),(161,1135043461780512846),(162,544759510679549847462585991314),(163,3383607),(164,16175022252),(167,8966171585845671755932),(170,37783396492986988307603485),(174,66801121396443998319747208),(182,14631141544),(198,85772108693537),(200,599232802892935527474352808093),(201,29319845736435318991872026),(205,123155504037921),(206,1008889883777048600),(209,68915893003517312235683993),(215,8302034751047320739985),(217,126456722890785),(222,194620672491619),(223,91819019944070),(224,94018043199622),(225,98416089710726),(226,124804368777350),(229,14905419600110310195234),(230,614092617278932527193330368646),(231,95117554827398),(235,16242262243),(237,1324114368224616454),(240,4685689757393953241241532473016346),(242,123709890822174),(247,74357461319984127709397126),(248,8412719700945518559382),(251,16309248215),(254,27808651527870649867649046),(257,616563961856321683957622693966),(261,128102769434758),(263,1342130966025822218),(266,9335174032860487844056),(268,8892398125847945208020),(269,8855405529915917942896),(272,6899906540717217112215),(273,837765199746654346),(274,824254950485975175),(275,6862977020473640075402),(280,1414190210337841178),(289,1094477526070567053),(290,1080969473349779489),(311,131954281660560),(312,75264709168105197135397064),(317,1121530462734835865),(318,11289920813158069854226),(322,105563317452833),(323,1134992873239355453),(324,133053390700723),(325,133053122240658),(326,133053390676114),(327,1058449279075868699),(331,76171514118675878886400139),(332,11437499272096421175334),(337,710606902247952746125117874198),(338,1121499123901980838),(340,8855270421928506237040),(342,1121496924475826326),(347,123617129618052973334986786),(353,11806208973589042167833),(358,8966176092744169758924),(359,284754017687192385712879280150),(360,131956496654414),(361,1581239),(366,74055672627481631610331306),(371,9150454358654328242328),(374,616563963369134864528970277043),(380,117659959230487),(381,96723363809152957745594400),(382,125909115338785),(383,9335065932722649694272),(384,986394433817034909),(398,1139516821147582632),(403,76473745677193116955377836),(405,708156714351824009264122552334),(410,68916999790145688038482070),(411,1139534415615557660),(415,7121276473501243621524),(418,10551929459065653248025),(420,73450582456313818746601626),(421,864776895596863519),(422,14794739153262386675778),(428,1139531116678127770),(435,1581086),(436,12027736546106405347334),(439,1058470169931014317),(443,1855518784564207633),(445,76171514222288359344644211),(446,1094497317883707456),(447,67706930285898837291835406),(449,136128400686889749762659555718424179056646),(452,134702188298408),(455,9298280544713001541833),(456,75264635376622553555263697),(459,564567458592767445992035500180),(460,131951596527640),(461,74357904050860093257228460),(463,9076892588182670106771),(464,1974445),(465,37782289539703984942719001),(466,5030619471559233034823523358998559),(467,7932964726946336424000),(469,1058472919313989746),(472,599233709365916789913845137612),(477,626472622208528154501192302766),(478,34155733486830477442809873),(482,121510666264714),(483,1990871),(484,129207784546445),(489,1094495120403849351),(491,27808651491857247890653213),(504,131956428898385),(508,16644882552),(509,9335137994166656262304),(511,1085492868750647441),(512,68917073752787660265693329),(514,596755109204125761569277878303),(517,73450508682853272472133776),(519,1292580927314640918),(520,123159598211216),(522,75264709154589450182508717),(524,8892339564757191819439),(526,299616249518986732075724759071),(529,1085496717980950733),(530,916113412467674390415538610231),(531,12470512453668838203410),(534,9076798001594171072659),(536,8681480432176133911903036615426074),(540,16309280983),(545,104576326557677776622018591),(547,1010262439420710375717817466898),(552,131952939434063),(553,12618117935304398225478),(554,1072112597870639041122626953241),(555,774711504548782095),(559,846825949201222249091968204888),(560,5132056293491547269008008486281376),(564,1116976278525190177),(566,5801155429879026014521381324292113),(571,11621863147636018077725),(573,819708462119526417),(574,9187573047126832849041),(575,5050929127934815280489588638212265),(576,134706416558269),(577,131957099724879),(578,9335137998015148343514),(579,127005942538390),(580,10551893412126692392977),(584,972895731106496662),(586,609135416291474911569611686038),(589,1094503917638443206),(594,37783396492986989851140125),(599,309512515282083774287235506198),(603,75264118800228997047910600),(609,74357866968201517417545863),(610,76473487373228242582053017),(611,16309420259),(612,708177872841491408119566884896),(613,8966135553199758074039),(616,6490985149463174725240367836741664),(617,9187577560622870315190),(618,601709892008019879543866613935),(620,933918),(621,864776895597092923),(623,1013430325567782945),(624,74357867130350348140667015),(628,9076766463748570529825),(629,9335106467319795687581),(633,1013428127618302105),(638,4503237210804313755287719671758870),(644,74962403921718345767469234),(650,1115169304938632429110081844723050369817632774),(652,2211030263823540322784191168659484),(653,37783211944482009621430304),(655,105563585773601),(656,9187564041576979849376),(660,1013428677844271264),(661,9335169527061702992077),(669,1139536065151049873),(670,16107405340),(671,10469859356),(672,309512515282083774287235506190),(673,15704997946),(674,12987016787981636993041),(675,1135028616763613340),(682,1108012517094400166),(683,1121523865061097589),(684,38386042755045811436402874698680238111),(691,849264650346164774728439889952),(696,1026942225773822109),(703,8412557572458444800142),(704,74357866968201517417570439),(706,15705358563),(707,16577749207),(708,12617964804670193491990),(720,98531328466168114862940166),(723,100065289560118),(724,8412562077157583814810),(726,29319845736440270149992480),(727,1058470171877130378),(729,819718359335002163),(730,1085487368709177434),(736,2454431560583041301546289728946210),(737,133603548954657),(738,13282160193960348811304),(744,76473708761182573486997692),(745,2398342459004633096206),(746,9298240006267967348906),(747,12765664862997775466522),(748,8301958157414907936913),(749,1094498419475849372),(750,9150670557827942711496),(751,1117024664621220008),(753,123157047779361),(754,11585118263981107396634),(755,1441218405574451232),(758,9298240006267967332527),(759,8892357587953001930905),(761,36574286124867380379582496),(763,129207784521896),(766,102265051004955),(767,13023964301730452537376),(769,12987070831177367224352),(770,606662256222175263997708968090),(772,75264709154589450316382376),(776,1058458625931321514),(777,71636972226331059042861204),(778,601711705359855813340008480983),(779,10551803340134145040398),(780,8412584596254762442899),(781,15704883368),(782,1135039063399170220),(783,1966187),(784,1417361),(789,1819515829223211086),(792,8486511163792654278743),(793,9187564043226314358984),(795,12654903332112488210463),(802,131951059656720),(804,76473745654670720771915854),(805,126035128903319903525101618),(806,37781108803955435071840278),(807,8523400165387373060246),(809,1035948325248360595),(810,309519768837001462063827255318),(811,9187573052623585460403),(813,1884329),(815,1139535512979595432),(816,1108009767241400434),(821,13724918087124272185396),(822,2515308503280075497729613917339700),(825,136905372811497),(826,8412728729587934273681),(827,1094477526137757862),(828,9335169527061702738093),(829,136355885498580),(830,138554908754132),(831,138555110105300),(842,100067102228534),(849,126455381295211),(852,36572035410387666330664985),(857,68916963058801972490772634),(859,8892357587952800628889),(860,9664602128),(865,103367622153040725921095702),(866,1058448728514551943),(875,11437526291493953937430),(876,13651153631026661179442),(877,14499438098204019736582),(878,14647012050793696149510),(879,14499591230488700059682),(880,14942159955973048975366),(881,15089733908562725388294),(882,15089887040847405711394),(883,3449143),(884,3514655),(885,3547451),(887,1117028513717321907),(888,3481873),(889,74357941011906633402073300),(890,8412728729038447386839),(891,614091710400100373839918522502),(892,15436562490),(893,3514649),(894,3547417),(895,1058470169796780186),(896,3416349),(897,1917073),(898,3383583),(901,9150593972441799458873),(902,3547423),(903,277331515939561726010775109666),(904,14499591248083033849922),(905,1008906376451637281),(906,16309272759),(909,3350823),(911,8191178623677325320289),(912,26599578080260235488075790),(914,106115087081526),(915,36272091640008663909163026),(916,36574286156372784414244886),(917,37781108803955435071840270),(918,1292586425543950368),(920,3547447),(921,3383611),(922,3416379),(925,14020088512500852293692),(926,80273610948675),(932,3547457),(933,3187015),(934,217903744039531901117022855194),(935,4464548965583463874585),(936,14647165200672710262850),(937,15436283928),(938,14942313105852063088706),(939,15052993570294320398402),(940,80273610948638),(942,16980345005),(943,626472622208501129055070486728),(944,2398328948755641090062),(945,3383631),(946,139103657795805),(947,3187027),(950,3383639),(952,1108001519159402643),(953,3514711),(955,66496823744058005826723980),(956,10551893412126692425745),(957,135255433986217),(958,3514715),(959,8671010148973494280327),(960,69823841746828046554751146),(962,68917073752780512433807513),(964,8412701688745696755869),(966,3514721),(967,10469826588),(969,1080944184179867760),(970,47153494062834282639138847),(972,15503941847),(973,1116972981198831736),(976,9076843046387410395305),(977,76171292834334579537576138),(978,14905473674646081077292),(979,132504037482560),(980,1499200),(981,9076888057641786794153),(982,3579064710499651502097),(983,3383667),(984,3416435),(985,76473708788204720000499900),(986,36573216146123571549315086),(990,10551893411576533925905),(991,76171514222288910174363864),(993,601711705544336766525186449622),(994,36574286124867380446691360),(995,287236849089221411937397956634),(996,113949523036384571416559630),(998,122408203798455938494070850),(999,69823509818040105039192202),(1001,76171477315286115515252910),(1002,26125345419253054536899987026500122338348176130054),(1003,819734300642762767),(1005,8966203116541158547657),(1010,11585118278274758623261),(1011,1094498968963309715),(1017,123709487775768),(1024,8966144564247773503697),(1029,63144820787425168969048615455581233184),(1030,15436316700),(1031,117269494288334069109948482),(1044,4990074472390318944167818635698380),(1048,8458373909005213131386417303740447),(1049,1108012517094187177),(1050,11806479192865622130720),(1056,1116971880478400527),(1059,132506453401742),(1064,16980123835),(1067,8855256894083166822423),(1068,125356339462312),(1069,616566985757479887895876862109),(1075,15503966322),(1082,1013393482733314071),(1085,76473745663678469782593736),(1086,1139534415481421978),(1088,819735405792378934),(1089,986391134678147211),(1091,864771402066083904),(1092,11806208973589243494429),(1094,80273610948686),(1095,117659288272982),(1097,11807033199947460124704),(1098,1008886590141939808),(1101,15705350223),(1103,1013431975439179921),(1105,544755278406032920444406988938),(1106,1121520566123511922),(1107,128657894408225),(1109,8707921675711766282354),(1111,138550009200764),(1113,117651435413527),(1114,1008911881391579166),(1116,284755831075917288663582760974),(1117,1753174),(1118,1108009767442727026),(1119,869296444452053046),(1120,16711925874),(1121,9664471073),(1122,1116995523670302840),(1123,1121528813870252205),(1124,131953946189936),(1125,9150643509288452178040),(1126,75264709154589450316677288),(1127,123155772473377),(1132,129206643695786),(1140,131954281512993),(1145,9150593984536695742522),(1152,37887561966790435457993549101581672593),(1157,125356070805646),(1162,117112015528080),(1176,623994324093756131316914692244),(1186,106690950599804599530684447),(1195,990912328974688403),(1225,9298276038909652959349),(1228,69823804974938738677637293),(1230,1966314),(1232,9150638961153368858711),(1234,9298212941231439978587),(1239,8929264587446643253417),(1241,1884273),(1242,125359158403281),(1243,1094477526070411414),(1244,2629919),(1245,2398346975798534291481),(1246,11437814554856864014358),(1248,157784281153568),(1249,10551947470165694996502),(1250,238048629948448),(1251,157784281120800),(1252,9335110967619747274927),(1253,3449209),(1254,3088705),(1255,596758433233301089616807788576),(1256,1058448728514699406),(1258,1026940026482163865),(1259,26599578134303431016497166),(1260,819708462119526425),(1261,36574286124865180886564896),(1262,12986944725439260139551),(1263,68917073743773313178796185),(1264,5111783788617652277633345658716360),(1265,4464580488031405129753),(1266,4464634531228745654297),(1267,9076843046386672410790),(1268,207262304370720),(1269,8117553796212875288733),(1270,129758144512187),(1271,68917073743773313178738833),(1272,1026940026280878283),(1273,309521584070549424160954171448),(1274,1058448728514674830),(1275,594282250333222840224126910603),(1277,8855419025868775497821),(1278,86441553801713007995387935),(1279,8855301932278463569979),(1280,9150548930945954291766),(1281,9187573055923462873261),(1282,10551947470165694996494),(1283,123158188392481),(1284,1094477525801844870),(1285,11437526296992653131814),(1286,1441220604597854264),(1287,10551974489564368805902),(1288,2629947),(1289,1445688469694595114),(1290,309514328670813196232205615135),(1291,8154325639884241059904),(1293,8412728728488691105946),(1294,168796671290074395025922142542957067337753),(1296,1139539913308070061),(1297,1094477526070108243),(1298,1139543212648317130),(1299,1058452027854921882),(1300,2398346963154150539278),(1301,309521584070576447957808676896),(1302,15503966423),(1303,842273747243294867),(1305,1445708812874547232),(1306,1031448022679232632),(1307,8892344075504450085024),(1308,4612172457769041354784),(1310,4990044759108075033841701747089430),(1311,3383643),(1312,9298240006262598221958),(1313,12483174458),(1314,2580767),(1315,37783211917454912755327005),(1316,309521584070553915114385768480),(1317,1139536065151606984),(1319,139102986444973),(1320,601708682971479263127449272524),(1321,1008926176184057889),(1322,1855549571292463129),(1323,12617969311018599497743),(1324,309521584070549423609117614102),(1325,16913350780),(1326,284752808613717738307371589657),(1327,1884239),(1328,16980418780),(1329,3449175),(1330,2810143),(1331,26599578080260235488083990),(1332,3088727),(1334,1040432131183337622),(1335,1139536064883155144),(1336,9150593984536427307062),(1338,3416445),(1339,14315123807345938333762),(1340,1040455772025577647),(1341,1966110),(1343,16107700288),(1344,16107651130),(1346,1139547611231617208),(1348,9076892556842629423272),(1349,113643639274792352479641625),(1350,309521584070553915114117136413),(1351,71031291808897980798419078),(1352,1062978718233223343),(1353,132503634583610),(1354,1094504467595583658),(1355,3416411),(1357,12765664863547799822362),(1359,136904835448911),(1360,69823878784448976383066262),(1361,623997044361412295409798979800),(1363,69823878802445780156358803),(1364,1040432130981970062),(1365,1884190),(1366,1916958),(1367,1135009371148263485),(1368,67103352950441143818174599),(1371,9298212941231439749181),(1372,2398328948755641057294),(1373,16712015902),(1374,1080966175620202523),(1375,126456722743360),(1376,15436611648),(1377,15436791894),(1378,8265145765399077544083),(1379,11806461178467179749408),(1380,1035930179346415643),(1382,9335137998015349522633),(1384,123158188490785),(1385,129206173802669),(1386,76171182131347190468714668),(1389,8634076146023963771018),(1390,574471886302310373981977960519),(1391,37783211921949166198521888),(1392,16711999710),(1393,2332704912893443004169322554933270),(1394,2398346977998295793690),(1396,65289669010057027776749704),(1397,1000285777286429109445917474850),(1399,10588976090494949449784),(1400,1135043453391888414),(1401,8302034753247283249305),(1402,1026926830530420896),(1403,455612715245090992391564951686),(1404,135797739929686),(1405,9150639008432972570679),(1406,80273879416966),(1408,98416425255046),(1410,135797739798606),(1411,16242229475),(1413,129207784136843),(1415,1441218405574565920),(1416,8965964399369407144070),(1417,1139543212648317098),(1418,96216797241383),(1420,1139544862318485724),(1421,1116998272918429726),(1422,16712130787),(1425,564567761230167837053526679699),(1426,8191345281055680061587),(1427,11585073225236054728730),(1430,10551929453568162258958),(1431,131947905556497),(1433,1400667868462891030),(1434,1693481561116835896),(1435,11843354684208932642848),(1437,74357424408490929508499590),(1439,74357904041848494076903570),(1440,7084252354570109820987),(1441,119860794843279),(1442,8929066404873044705419),(1443,5132056289260196206371665603698833),(1444,1026944424662982860),(1445,105565801365660),(1446,4990037331166419951307432337694870),(1449,76472860120860096462061721),(1450,9187564038826791084185),(1451,1026944424931451080),(1452,13872496542762007986201),(1454,138554573168849),(1455,1670883296013762582),(1456,74357424232830200660017286),(1458,609135416402128351112214003857),(1459,1085492869623087313),(1460,76171514222288910174322900),(1461,1013431976446238880),(1462,1094477526070542490),(1463,106115422855322),(1464,1013431976714641568),(1466,1080980472493310064),(1467,6346436645264831029279),(1468,3579082729848245288992),(1469,1292583126337929242),(1472,1108019114164330709),(1473,74357904041855093361516698),(1474,1139544861244612796),(1478,999919527894032538),(1479,10551929440923711389721),(1480,1094498968359362743),(1481,1121530462130856089),(1482,309504657042854804172140847118),(1483,2028466290842674116885172300431366),(1484,1108012515953549478),(1486,8634076146574324023500),(1487,16926990841650492131688462),(1489,36574286084320138514333728),(1490,8855450587357031080093),(1491,29319698144468883111936022),(1492,869298094524833945),(1494,1026944424662892697),(1495,1040432681274695830),(1497,29319698112917294823981078),(1498,29319698112917294823981070),(1500,10551803340134145040406),(1501,1139536064882999453),(1502,68916704768357243251392650),(1503,175934276116540),(1504,9187586567821520969938),(1505,1026916933852004494),(1506,29319845736440270149648410),(1507,623996742166823858302160109778),(1508,262466865186225991416331452422),(1509,1099011914909311159),(1510,102815746965565),(1511,5030567478077583048824485442740238),(1512,132506990485703),(1513,9335137998015148269772),(1514,16926990841650492131721238),(1515,102266125484090),(1516,26599578080272879938953242),(1519,1085494518957400233),(1520,12987052816778052313120),(1521,931039717331005828323848421448),(1523,1116998272919207993),(1524,117269494288329120636485649),(1527,1581201),(1528,16644964472),(1529,131951127035968),(1530,10551929453568162258970),(1531,74357424408491479600349384),(1532,4612122915974116999197),(1533,194068164837408),(1534,9076798002144061571207),(1535,1085492866267283598),(1536,9335151511563212128465),(1537,131948912050192),(1538,1544764912113598486),(1539,86744892187379471762055193),(1540,1121520017039089872),(1541,1013431976714698841),(1542,135252212523158),(1543,8523395679932774531207),(1544,788210208669253766),(1545,73148535482366097423524041),(1546,8929066404872709161106),(1547,16108044367),(1548,1121523315976634537),(1549,9076798002144061022343),(1550,8296213655892576140887563882840074),(1551,8043744298621432561863),(1552,11806461196059701379097),(1553,8966176093294126874824),(1554,9076843046387410714824),(1555,626472017708697830293858042057),(1556,16174612558),(1558,9298244509318174744777),(1559,96718677800160054364004384),(1561,1080992019110232231),(1562,136352395288696),(1563,1711502556964552764),(1564,12765561280205473407007),(1565,76171477328801312108347602),(1566,9187514500331140169928),(1567,11437373169657520209951),(1568,1139544312226996437),(1569,1062978719844090060),(1570,1697892797673570336),(1571,36573843362462369485094944),(1572,1139544312227045589),(1573,1441187618846122001),(1574,1139543212648243401),(1575,9150666051479267958950),(1578,1139547611097399374),(1579,16510623963),(1580,8855274888140710928435),(1582,1282437145588709876344517400990511179273355296),(1585,8043627195683057139855),(1586,9187573055923462873301),(1587,12987052816778589241376),(1589,131956428636193),(1590,15503646887),(1591,111829918476942290041921591),(1592,1013431975707648145),(1593,36574175444400737622622240),(1594,596758433233301074223644999712),(1596,12765709898993713274909),(1597,11806208973589243486237),(1598,1022419930287661190),(1599,9335169527061703041229),(1600,106390084357094681826557981),(1601,846853145309220565352855535686),(1605,1292599617871151129),(1606,1094495670428688586),(1608,1121531563320475817),(1609,9076847545038497456278),(1610,9187586566721338220728),(1611,309521584070549423607439925273),(1612,981890282352754721),(1614,103366643630131),(1615,16711950551),(1617,9298240006267967611082),(1618,284744042757759830836367278102),(1619,32040223802813787805122570),(1620,133055739748507),(1621,1139534415481405600),(1623,41875712504036033588691230291850854546),(1624,1080949679992610849),(1625,277331515939597768003812868140),(1627,15503966391),(1628,8855279414832968810608),(1629,1094504467595583690),(1630,8929282601297611768013),(1631,1441220604597854240),(1632,1121523315305160857),(1633,7626953570371634206016490371997718),(1634,74357498236005666428141736),(1635,66498742345056558871937164),(1637,127558852821175),(1639,74357350585468242915295384),(1640,9335169527061367455956),(1641,9187586566722344992934),(1642,74357866968201516813566098),(1643,9150449853955188408377),(1645,1117015867252736089),(1647,1134986279256711183),(1648,1121521666105204940),(1650,9076843046387410739414),(1651,1121521666105114777),(1653,1089974476467519658),(1654,3579060207452397232153),(1656,623988277804297944960393756820),(1657,27808651527885493341773846),(1658,9076883578784056942790),(1659,1085494518957662409),(1660,129207784546474),(1661,129205166981262),(1663,1139539913106366621),(1664,76473450479742294387597524),(1665,76473450448213248302579872),(1666,12618090910408166268950),(1668,309521584070535900715876286496),(1670,284753715345052483775252078606),(1671,27808651491857247890653210),(1672,76473745596118427655340192),(1674,16926990841650492131713038),(1676,2332704912893443004169322554933273),(1677,76473745654662473696542925),(1678,8855419042361449373723),(1679,138554908754137),(1680,129205167079578),(1681,16711925943),(1682,8264916056526427529247),(1683,123158187851809),(1687,116009685147786),(1688,15704965174),(1689,15772115115),(1690,3579064711051689263136),(1691,1053965470992777249),(1692,9076811512392046551190),(1694,1116992773347090489),(1695,1058448728716075162),(1696,3579082724898160984081),(1697,1094503917571096746),(1699,16107962464),(1700,123615100291544634567647238),(1701,12987070831177165439005),(1702,1026944424931295389),(1703,1116998272918601785),(1704,15436529718),(1705,12617969311018801094687),(1706,968374537145409671),(1707,131953609793590),(1708,119860459298963),(1709,1085496717980573866),(1711,26296202859679909463449614),(1712,76171477247725520075161714),(1713,125357279010951),(1714,1121528813870317752),(1715,11544100894),(1716,37783211921949165929889821),(1718,1974417),(1720,1139547061408858300),(1721,105564660367424),(1722,9076622340865188372615),(1723,9298276041113441419442),(1724,1040455772025577638),(1725,9076838540038198575238),(1727,1094503917638443174),(1728,9335142475223409205418),(1729,995415378779332754),(1730,65289410570967669760229511),(1731,1139539913509134509),(1732,1139539913509036205),(1733,102815948423322),(1734,102816082665626),(1735,36574249186331140179812377),(1737,792349332072929274772731658272),(1738,68010268631032906560807060),(1739,1134986279256858705),(1740,12617964804669589348383),(1742,131956025802831),(1743,8670987648018593210506),(1744,1058470170803527855),(1745,135255434240214),(1746,8302034753246612160653),(1748,8302034753247350628509),(1749,1013432525933666450),(1750,1026944424327389329),(1751,963853889651286094),(1752,16174669854),(1753,27506087995559712257204238),(1754,1085496717980590253),(1755,8670969634721742692491),(1756,1062978719844090065),(1757,65289410557456870878118033),(1758,129207247405224),(1759,1974302),(1760,72846193360510996046348500),(1761,1121523865061089449),(1762,1139544862318485692),(1763,36574286205931623916429337),(1765,8191345281055680061597),(1766,131955691233424),(1767,126459005214798),(1769,74355800923855863065788562),(1771,37389040611228483354066910387989774470),(1773,66498779342142890883367052),(1774,869298643206905886),(1776,2914878328410294370321),(1777,8043744303020015943879),(1778,8892344075503443116185),(1779,34760233285634986286137366),(1781,896308694488260742),(1782,8412728727934975844506),(1783,8412728725739174199456),(1784,1139543212648169641),(1785,702640713217220636),(1786,119860794843274),(1787,1384593),(1788,1058465770743595146),(1789,15772459226),(1790,10551893430268634284049),(1791,1008892088638775327),(1792,6863017558367844614290),(1793,74962477695182193261084838),(1794,12802603403636021887036),(1795,8855450587356829737104),(1797,114852565094406981922807837),(1798,9298240006267967209642),(1799,12618117929806504124441),(1800,226503757856800),(1801,125357279010958),(1802,136350985945208),(1804,981870491076845706),(1805,85221816000646),(1807,170978420654112),(1808,7626810007715158032282968411471928),(1809,8412728729038313152669),(1810,1062978719843836079),(1811,15235121320),(1812,74962256293718160435437736),(1813,125355869667495),(1814,9298249016208954138736),(1815,9150566931049000927325),(1816,292764214429425678),(1818,1099011914909573335),(1819,8966103982366392066137),(1821,9335065933272942092441),(1824,2398324455051618361358),(1827,26297162157928485549760526),(1828,1107986675684991111),(1829,1121531561172869304),(1830,35063091916325800731099158),(1831,127005875388566),(1832,123158188458017),(1833,5608458770086332391440),(1834,1040432681274720431),(1835,999919524135018579),(1838,26296202859679909463449626),(1839,127001244287006),(1840,8302034751046783672473),(1841,1058467422225785007),(1842,11437499272096421175318),(1843,15235227820),(1844,1121521114201645228),(1845,8855446079355061403737),(1846,94569275523096),(1847,128654404550762),(1848,8228072111824878903446),(1850,125355869692072),(1851,12618009843414642122777),(1852,75264709114055404201541816),(1853,11544100942),(1856,1974465),(1859,1135030266232520905),(1860,15705260122),(1862,963853886832238615),(1863,123156846411872),(1865,1094477526070321287),(1866,963872585039691799),(1867,708169407630230618701450911766),(1868,94569275457552),(1869,12987052816778924785689),(1870,126455381295206),(1871,8966144560948835467414),(1872,1094495120404390089),(1873,11437373169657520111647),(1874,132506453434543),(1875,138554573168781),(1876,9076838540037326233735),(1878,1035911484024561697),(1879,9335079445721829810321),(1880,15705227350),(1881,131954280882240),(1882,122408351372412926619615298),(1883,123315045737123898500644930),(1884,65289927079803932852248712),(1885,9076635854963142344819),(1887,16107913306),(1889,8523413698179507732623),(1890,74357498236005666428141735),(1891,117570471193471488694116358),(1892,9187586568371209437337),(1893,9187573052624927580329),(1894,132505513877590),(1895,1085496717511073962),(1897,68917073752784907527233681),(1898,8412728729584041926801),(1899,74357904041852894002430098),(1902,14362730582),(1903,117570471175457090184601610),(1904,626472622208469602208008642713),(1905,1013430877135978650),(1906,68917073743777711762178193),(1907,75264524628598619127906464),(1909,8412728729588269785233),(1911,11843327642267988451354),(1914,9335174031210683621558),(1915,9003105606939492958390),(1916,1917157),(1917,1058470169796796589),(1920,1062978718233125037),(1921,15772237997),(1923,226503757889568),(1924,74357866968202067710435497),(1925,129204227268747),(1927,16644915320),(1929,9150404801458388541468),(1930,9298276025712023183453),(1931,128655074910262),(1932,15705047104),(1933,13651113095329869389874),(1935,8412584594056007590023),(1936,871585959133831136440144814112),(1937,74357461319992923869536390),(1938,188030850195478),(1939,11409866894),(1941,1540340479806816278),(1942,8523413693229826498733),(1944,12986944725439192760335),(1946,3579060206902842753046),(1947,1058458625931436205),(1948,864787345454268480),(1949,12987052816778924843040),(1950,9187527987483609186358),(1952,131951059804241),(1954,104576695600647841765384221),(1956,16510656726),(1957,8043618171432042995739),(1958,1121531561642565801),(1959,128653061644312),(1960,29319845736435318991872029),(1961,1004403333962997910),(1962,136904567415000),(1964,74357830295416143441772719),(1965,1917101),(1966,9335169524304802873450),(1967,132506923516079),(1968,12654858277971051143182),(1969,1062978719977930920),(1970,1062978719373934731),(1974,119859250315291),(1975,9298239962829606625341),(1976,73450914551754738288140426),(1977,8855419025868774957083),(1981,9187564044325288198234),(1982,8929264565456276480169),(1983,206716307021912),(1986,8670987648018525937810),(1989,119857237680263),(1990,9298240006267967234221),(1991,15237402448290388369422),(1993,66498483964537087903039633),(1994,9187564038827596390553),(1996,986374640459890766),(1998,9866182799),(1999,9150666030035837517881),(2000,136355548954703),(2001,1116992768381034553),(2002,9150404810261393842233),(2005,131952939434096),(2006,23878683266337681841504273),(2007,111829881506892948957519927),(2009,8707921672960839467182),(2010,1135026959375114318),(2011,990912328102002771),(2012,111834013960417611940257874),(2013,67103131445364080509722713),(2014,15302221992),(2016,1139535513248047272),(2017,75264709069012260095205526),(2018,74357904050860093257121960),(2019,9187573052624927916234),(2020,10551974491763392094230),(2021,1008902535140999201),(2022,8670956114573656211590),(2024,132502896607310),(2025,74357904082386390496248023),(2026,119858311528538),(2027,85772108308513),(2028,1116976276981882958),(2029,106394622395774242019573792),(2030,1116976274834137118),(2033,9298275991627162722397),(2034,1134992874514653262),(2036,9298239962829606887517),(2037,12953198704),(2039,138551418298492),(2040,284753715345052498618726211606),(2048,8855401009271242760281),(2049,1099011915513651410),(2050,16912449649),(2054,8043618171438351753274),(2055,9150593984535756865625),(2056,10551947454772330766350),(2057,1080949682677350433),(2061,74357461329006722274394280),(2062,9076838541137710252200),(2066,1581225),(2067,842273747645841542),(2068,1966310),(2069,16107946167),(2070,9298167937122211668057),(2072,138554572243023),(2073,15436873824),(2074,16913318012),(2075,15235293359),(2076,1035907084434268175),(2077,105562780581921),(2078,15705309280),(2079,9150233644879191466009),(2080,8486484127351483146333),(2082,1581229),(2085,11584825526706189361181),(2086,11585118260681968443421),(2088,86445058993886516537311264),(2089,9150666047630171045977),(2090,1884353),(2091,12987016787981636984849),(2094,131956428505167),(2095,1080925489730166817),(2096,74357867080793157906251926),(2098,1058470171944280203),(2099,132506386292908),(2100,7084207325725359611937),(2101,16175095983),(2102,9335052420824926757018),(2103,1035933474257379361),(2104,76471457997153916479946886),(2107,15436824666),(2108,1974441),(2109,1008912431148367905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2452350 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37d4035807302c9 0x8e412385fa80e7 0x15242ed8073198e 0x1ce11e856d0aca) (w 0xb7418f8319009d 0x1ca11cc549042e 0xe441cd8671013a 0x3d542a585490da6)) (q (w 0x319409240738ad2 0xb76039847d1b9a 0x1cc16e811b1339 0x152c369901c80e7) (w 0xe462a58f2c85bb 0x75c30882130069 0x10341e182dd0722 0x82408d827105c6))) (q (q (w 0x15a47aa8b690cfa 0xfc369838f013a 0x18e4355411b80e6 0x46e48a811a8413) (w 0x152c3698ccf05c5 0x46c16ec20104e3 0x46e04e85691eaa 0x7a455481d71d85)) (q (w 0x10344f083c31e6e 0x152c10882511b9a 0xfc369838f0ad2 0x8041718271006a) (w 0x2742b48f550236 0x8dc57a407380e6 0x5b482280728237 0x152436980731e9a)))) (q (q (q (w 0x152408640738ad2 0x15a47a6825f021b 0x1cc20382d10da6 0xb743108072846f) (w 0x2742b48f55046e 0x239c1d1884e80e7 0x21cc4d5882712ce 0x1b4c2b48c94846f)) (q (w 0x31b4619427180e6 0x1cc3588e4b054a 0xb7613886d30ad2 0x267454f8efb15a9) (w 0x1cc358803f0a92 0x9c416886d30ad2 0x2d0c5698cea871f 0x15244fa821d1b7a))) (q (q (w 0x2c1c2e785ab006a 0x1ac416e838f03ae 0xb76369856900e6 0x1c141c7c3131e0d) (w 0x209c04f88ff0306 0x188c53d89ab1232 0xfc2a582dd1176 0x152413882d1013a)) (q (w 0xd0411e845085bb 0x1cc2b682dd1e9a 0x9c416886d30ad2 0xd0411e8fc485bb) (w 0x15b42a585491e9a 0x15a403982dd1eaa 0x8f466343918da6 0x15247e2839b847e))))) (q (q (q (q (w 0x3d542b685650a96 0x1cc3578671013a 0xe4402786d30ad2 0x173c814409d85ba) (w 0x15a403986b1013a 0xb42039c2710da6 0x60c3ee409d8c46 0x61c40442718fc2)) (q (w 0x3e7a0ccc2710332 0x9d481482b31caa 0x23fc5ca854104de 0x61c31189ab1a3a) (w 0xb446ce86450106 0x3acc01f80730a92 0x2d9a137ca7b05a2 0x9be13781238246))) (q (q (w 0x152436984c70de5 0x1cc33f81230a96 0x20c45c4271807e 0x23fc3ff88e70afa) (w 0x26743118db912ce 0xb4c2a588bb0a92 0x9bc0918b5d05a2 0x29ec13880d7007e)) (q (w 0x94408641238246 0x5b2137c03520f2 0x9442da427184ae 0x95c5eb42dd806a) (w 0x175a1c8c03504a2 0x1c2454b8a630b12 0x94413843a38e0e 0x15240918dcd08fb)))) (q (q (q (w 0x11f401a4123806a 0x3a622d5c5490b13 0xd412b85b584a2 0x176e3f886230ffe) (w 0x68a308c54908f9 0x914427811d04ea 0x2cb48088175053e 0x2e64386873103b2)) (q (w 0x2364320840d0f72 0x39c2be80d71c5a 0x239c2f6882709aa 0x48c10e8611132e) (w 0x22ec3da86d31e92 0x68e01f85db0a96 0x61c15e89c71659 0x2674472825b122e))) (q (q (w 0x20c45d81a30c73 0x18a4311854b0bb6 0x22ea0d1c0350c4e 0x40a231cc54b0c72) (w 0x35c31c84d50c22 0x22ec09181a30836 0x1b4c7a485db0106 0x68e01a86270a96)) (q (w 0x68c4d488c5108d 0x1b4c7a48623006a 0x68e09180730a96 0x152431182dd12cd) (w 0x16ac53d41a38346 0x30a20d1c1a30b57 0x176e0d182d1016e 0x274439f807d1f1d)))))) (q (q (q (q (q (w 0x353c4848e7b067a 0x1cc12d82512076 0x21942a588bb0246 0x176c0d182d111ae) (w 0x41e473d41a3806a 0x2d6231cc2d10bb7 0x1dd43e58e0f1446 0x115606b828108aa)) (q (w 0x191606d82cb14b2 0x35c0a1841b148d 0x2524432804f107e 0x24d42a48937007e) (w 0x32ba355c9090a96 0x58c0b481350486 0x1aac31c80cf063e 0x24245b386451032))) (q (q (w 0x24dc1688935128e 0x152449e88651292 0x15a42b2854b007e 0xb4c09180730ada) (w 0x184404542438346 0x90c0d181230c46 0x27a45454123806a 0x48c2038a7a8487)) (q (w 0xd47c68ad48ad3 0x101c01f8549133a 0xc4c17946398246 0x34742f246458262) (w 0x17ec548820d11fe 0x33c81b89311232 0x31e4413884f1202 0x1bac3b9877d1c1e)))) (q (q (q (w 0x106c32087b90f6e 0x26a401a80d71c5a 0x26744aa89671356 0x164c6d68623098e) (w 0xb442b486390afa 0x1cc091840707fa 0x152c2a485650ada 0x3a941814073807e)) (q (w 0x48e10e897f0616 0x97419d81870ff5 0x265481480350246 0x48e3a386270c52) (w 0x5cc1f183dd174d 0xff606d84a30546 0x15961f7872d0911 0x1f122b4ca9501ad))) (q (q (w 0x35a2b6c1431fca 0x18f41464435886a 0x179634680d6851b 0x35a31cc68b01ad) (w 0x196406b46818d02 0x197632e80d68cb3 0x19ea2c1c58301ad 0x18f433e467b8c7a)) (q (w 0x1a2e50480d68cfb 0x35a0ebc63d03ad 0x18f414546518ca2 0x110631e84408517) (w 0x35a337c66f01ad 0x10bc06b442b8856 0x10ce21980d6885f 0x35a21fc63d087d))))) (q (q (q (q (w 0x1a2406b443b8876 0xa0614080d68d13 0x35a144c63d0511 0xa0c06b46718ce2) (w 0x1a3631e8b068507 0x35a355c63d16d1 0x2e0c06b472d9722 0x236661d80d6908f)) (q (w 0x35a38ac71501ad 0x2f1c06b49019892 0x246e31e8cd0922b 0x35a498cc6501ad) (w 0x126c06b47db8fb6 0x1f4e3e980d68937 0x35a4a0cb8101ad 0x18f4551494b9882))) (q (q (w 0x25d665d80d692d3 0xec24c4c63d1825 0x1bcc06b43b18c7a 0x262e31e8cbc8de7) (w 0x35a3afc63d0ebd 0x18f466a405980b2 0x134e26980d69347 0x2d123d1c7a301ad)) (q (w 0x18f43df49a78c7a 0x120631e84808f7f 0x35a4d6c63d1951 0x308c06b49bf9aee) (w 0x278671a80d693a7 0x38b233cc63d0cf1 0x18f44c949e98c7a 0x27e65e580d69327)))) (q (q (q (w 0x35c233bc67701ad 0x2cfc06b4a098c7a 0x21ee43d80d69433 0x35a0fbc1f701ad) (w 0x3a7c06b4a1f9d42 0x28c631e8d1e9447 0x35a51dca8501ad 0x3bd406b4a4d9dae)) (q (w 0x29ce6a180d694d7 0x33aa53ececb01ad 0x3bdc06b4a838c7a 0x2a1e31e8e20950b) (w 0x3df254ad00301ad 0x18f47844a998c7a 0x1f9e3f380d6953b 0x14aa1ddc63d0775))) (q (q (w 0x18f4270452b8c7a 0x2a7e31e906089c3 0x35a4d7c63d135d 0x1a406b4037806e) (w 0x2a8e64680d680d3 0x35a552cb1101ad 0x195c06b4a5194a2 0x50e31e81428caf)) (q (w 0x35a559c63d18fd 0x18f43d54ab596da 0x2b2e7e280d68f57 0x35a284c50901ad) (w 0x35fc06b44d589aa 0x280e50180d6959f 0x35a544ca8901ad 0x18f460a49b7936e))))))) (q (q (q (q (q (q (w 0x118631e846095a7 0x35a262c63d0989 0x3a4c06b43498692 0x2b5e31e8d8095ab) (w 0x3b8256ccbc101ad 0x3dc406b4ae78c7a 0xc9e19380d695db 0x35a57acfd301ad)) (q (w 0x18f40204aff9f8e 0x10e621c80d68083 0x35a581ce3701ad 0xe7c06b43c7878e) (w 0xb3616680d6873f 0x130a22fc63d08bd 0x18f42c044c38c7a 0x85610a80d68b03))) (q (q (w 0x35a205c40b01ad 0xf4c06b44cb8996 0x64631e819087a7 0x35a30ac61501ad) (w 0x200406b4095812a 0x1f0e3e180d69003 0x35a414c82901ad 0xdf406b45c38b86)) (q (w 0x53e0a780d686fb 0x35a37bc6f701ad 0x8e406b404f809e 0x35e26380d68473) (w 0x3baa263c63d0ad9 0x68c2bd44018802 0x16542db41a38aea 0x15b636988591c4e)))) (q (q (q (w 0x2a322dbc9ff11fd 0x19cc4ce463d857a 0x954127800c8ce7 0x11de23b87e4951b) (w 0x150c39f81471cc9 0x2c1e6038b8e8fcb 0x124424989ad0c71 0xd3c25c875e8923)) (q (w 0x14ec3f449ad86aa 0x1cec28c86ba9613 0x2f4c20445198cca 0x2e741ad8af50962) (w 0x2a8c50f84350786 0x5e442e43c38c72 0x237429c8409906e 0x23724ecc81113b2))) (q (q (w 0x23840bf817b1612 0x237250fc9d910ba 0x287c41b853908f6 0xd0412f88be88f7) (w 0x1fa438988d30652 0x287c41b853908f6 0x234a23dc17713b2 0x238429d87130e4a)) (q (w 0x1c4c20488108e27 0xca45a386cc8813 0x2374469803f18e2 0x102442e81850306) (w 0x5dc47087131022 0x43c6ca440988f6 0x68c1a0803f175a 0x624194881111ba))))) (q (q (q (q (w 0x238442e805f0302 0x10243f4847b02ee 0x20dc0bd885c821f 0x43e20487e9021e) (w 0xd064f780731dd5 0x3b92204c5d91759 0xcba23dc0cf02b6 0x2844ef432f847a)) (q (w 0x10e0218d4d00ee 0x28612682530d29 0x1dc5d6847b0225 0x176605088b088f7) (w 0x169c46b405f80be 0x196202fc05f0b4f 0x69c76947138826 0x134602f84d08e4b))) (q (q (w 0x354245fc5a70fd1 0x2b845f349d9945a 0x17c6d488d3067a 0x239c2f78d510072) (w 0x34324efc8e10c46 0x14944b488db1402 0x1c1439f89df0a72 0x276445d82f90912)) (q (w 0x17c47085ef1022 0x1f5c3f48d510072 0x235c31188e70b4e 0x239c458861110ba) (w 0x1aea4ecc8d70c46 0x27be3a089df94ea 0x1852500c52500d1 0x12e45008dc11262)))) (q (q (q (w 0x29f434a4a1f8a96 0x238c47288b11406 0x276446b86290c4e 0x169c3eb4a038196) (w 0x217402f8a051547 0x1de445f4af591a2 0x22ec21a84f7023a 0x1524292885d00be)) (q (w 0x2a8c42e48bf93b2 0xbe42f78d569547 0x22fc2358aa302e6 0x238457a88db0a92) (w 0x22fe46b885d00be 0x1adc34485831eb1 0x239c47188e51162 0x238431186290c4e))) (q (q (w 0x13440d288d713b2 0x280c45f87050e7e 0xe46d444d191a2 0x22c64ec854b1402) (w 0x1adc130826702d9 0x245447142678352 0x18a4209853311ca 0xe43da81a30c4e)) (q (w 0x188c47382671022 0x1fa43eb88b11176 0x1ad426881a90b4e 0x23ac4ec885d11c2) (w 0x2eb2133c8d71406 0x13ac17386cf0c1a 0xfc0d483291b52 0xe42ba42e78a72)))))) (q (q (q (q (q (w 0x99c4768539007e 0x2f9c17c8de089a3 0x235c23584d1034a 0x234c42e85a70fd2) (w 0x280c13388ed05ce 0x1cfc449446b91c2 0xf0c46d8a050e0a 0x234402f80390ae6)) (q (w 0x21742d387d7007e 0x276429c82e711a6 0x2384501826711da 0x2bca173c46b1176) (w 0x22ec17383c3834a 0x23b401f853908d6 0xf34367426784ce 0xb9e01f83231c76))) (q (q (w 0x13542c18ec5159d 0x3c5c31488e30b92 0x11ae46b86d311c2 0x28da268c5ed1989) (w 0xe40d18d4d08d6 0x276413388e10196 0x28045e7446b8b4e 0x6a446989d900be)) (q (w 0x169c3eb846b034a 0xbe47d644eb90ba 0x18523dac85d00be 0x1ed4470854b145a) (w 0xe45f388d709d6 0x234c2d387e913b2 0x13ae23581a50352 0x48a30ac9d91182)))) (q (q (q (w 0x15ac0398c91119a 0x122437486150d02 0x238446b8a1f05f2 0x1fa4133885d00be) (w 0x6a446981a50b4e 0x32c4ec84eb08d6 0x11ae2c185ec84cf 0x2822275c11d1f6d)) (q (w 0x2f4467a43218642 0x1f2c3508f0e8ad7 0x22241888eee8b4f 0x213448b88fd024e) (w 0x311434e461592ca 0x353c4a389090f6b 0x1ed615e87b49127 0x3a458d06f12e5))) (q (q (w 0x3245fc39705b6 0x62400848e585b6 0x41ec01a4011912a 0x280e6b68a0692cb) (w 0x21b40c48bef0ff1 0x94c6b34a0992e2 0x10744294a1f849a 0x2072421c8431072)) (q (w 0x210c0bc8813059e 0x100c0d78d11092e 0x21d401f818d02ee 0x22ec6ff82d3021e) (w 0x13fc52580a710a2 0x21220d7cdff0a46 0x37ba0bcc82102f2 0x14d40bc81af1b5a))))) (q (q (q (q (w 0x5dc0c68dff0a62 0x6be4b28e5082f3 0xd9c0bcc1790a72 0x29c410c5391ca2) (w 0x346408282ce9087 0x214442f812701ba 0x20bc2018def1176 0x21b44048869031a)) (q (w 0x5dc291853503ca 0x43c410817909fe 0x21aa093c84305a6 0x5e441081271fae) (w 0x5e6822809a824f 0x359c7ea841d17ad 0x21440ae82df1c2a 0xe4c3b280411176))) (q (q (w 0x148c01f84ff06a6 0x49c0bb8b530a6a 0x5e404d82d3021e 0x1fe2020c8cf0ade) (w 0xcdc52581e502f6 0xd4c020878482bb 0xfc29a809b02ba 0x2dd2020c127119e)) (q (w 0x15e449e84070c46 0x2f5c20e88bb0976 0x75451a8961063a 0x14c427f8b530a76) (w 0x43c0bb85230a6a 0xcdc0be82ff05a6 0x79401f8127113e 0x104093803f113e)))) (q (q (q (w 0x2f605e86608083 0x1a52087c8670b09 0x334c20a8d6503f6 0x29940b841278d12) (w 0x1b8c3b380851906 0x3943ab8a771a92 0x2b34476415d81c2 0x574222850f06b6)) (q (w 0x2f842b083b907ce 0x235443f88df1e76 0x22ec26b88e100be 0x5762c1842303ee) (w 0x181c4a5856b06b5 0x5e62c184230d12 0x23642df835113a5 0x2a5433181790d36))) (q (q (w 0x1db44e5846f0826 0x29c40ae87870f16 0x160c3e1812711d6 0x7dc45d88e10d12) (w 0x18a447141278aa2 0x188c473812702bb 0x174c469412791a2 0x10040d687e90fae)) (q (w 0x7dc17c88e10d6e 0x234413388370a92 0x49e09388dd1aae 0xe240038db503dd) (w 0x10bc45e8a951432 0x355c21185c906b6 0x160c1d5849b03fe 0xd741b288e30d12)))))))) (q (q (q (q (q (q (q (w 0x7dc45d88e1024e 0x46e08d8e74824f 0x251a0c6c66513c9 0x6542af41fb898e) (w 0x6564bd88051b2e 0x20b44d88d8f1209 0x95c45742cf91da 0xb7e31189ab04a2)) (q (w 0x1ebc19c82ef0c8d 0x1e443c385e90e92 0x3cec5e28c5d0b5a 0x259a177c4a10836) (w 0x44217fc62308fa 0x9e4602403d807a 0xd9624b80391a0a 0x100e81e84a11e1d))) (q (q (w 0x1fd220acdaf1271 0x944304442f9ca6 0x7146cf444584ae 0x3c544bc44c78efe) (w 0xb5c734901a8a63 0x95c30d45359b46 0x143429f456b933a 0xa1a29fca5b134a)) (q (w 0x1aaa2b7cab70c4e 0x15822d6c3510b9a 0x2d0448f461b87de 0x18a449e46ab955e) (w 0x1ade0e981d51d3a 0x1ada3c2c52314c1 0x27b44c1478b8d06 0x1fe6098886c8f87)))) (q (q (q (w 0x1ada410c6231279 0xc4c50948438d22 0x83447c8279141a 0x260c7d285f91c4a) (w 0x189c3448d7304da 0x210c47086b71d02 0x74c457878b0b26 0x165431d840703aa)) (q (w 0x20844c3893d0b2e 0xf5c4f688f884db 0x17dc2fc839d041a 0xcdc0e985931df2) (w 0x1664365830b06a6 0x258453084ff0b2e 0x2824136c26d0f0a 0xf5e3449054866f))) (q (q (w 0x1bac593811f10d9 0x263c4478f3b0f22 0xf5c82a86830d1e 0xca44708849066e) (w 0x25c40ea81d305a6 0x1664365830b04da 0x23e453084ff0b2e 0x3e94177888e866f)) (q (w 0x1a0c348868f131e 0x74c312862712fe 0x25c4494889703aa 0x1fe468742ef84da) (w 0x17dc2fc839d041a 0x1b2c18581d30b26 0x298427f85970b32 0xbba1ebc96111f2))))) (q (q (q (q (w 0x18944bf886705fa 0x74c6b9826d0da6 0x25841eb898303aa 0xcb429784ff11f2) (w 0x166436581d5066e 0x2b1a177ca610b2e 0x1a0c3514337966e 0x25fa1ebc1d503a6)) (q (w 0xcdc4a786250d1e 0x298427f830b11c2 0x1b2c1918849032e 0x9b44b885970b32) (w 0x74c177831d1ae6 0xc761eb898f03aa 0x74c18e86910d45 0x164c17787c303aa))) (q (q (w 0x20844c342ef8b2e 0x3e947408912863b 0x1a24348899313b6 0xf9c0e981d5201e) (w 0x165c2ca831d0c76 0x1a3c1368971131e 0x74e177878b0d6e 0x9b418e8e8105f9)) (q (w 0x37ec44d41d383a6 0x14946e541d5927a 0x315c0ea426d8a92 0x106401a41d383a6) (w 0x18ec0e9835706a6 0x31ca0e9c5970b2a 0x130a0eac2bd0942 0x74c18e42ef81f2)))) (q (q (q (w 0x225217ec53b03a7 0xc4c3a7431da0d2 0x11c453486a086a7 0x270c0988b7a86af) (w 0x10662bc8e5087af 0x23ba261d02d1361 0x85229dc6ab155e 0x18dc23842158d02)) (q (w 0x4600887588b27 0x32273c4e71b05 0x11040344595a04a 0x74c822859480d3) (w 0x165e0e986748b2b 0x27c21adc1d306b5 0x74c4ea459983a6 0x18de0e98a1a8c4b))) (q (q (w 0x2c8a33ac1d314dd 0x74c5a446a383a6 0x1ade0e98b4c8d57 0x2d9a365c1d31779) (w 0x74c5d6474f83a6 0x1e2e0e989148f0b 0x32007c1d3001d 0x74c004400d83a6)) (q (w 0x1f0e0e989688013 0x2f4a3fcc1d319c1 0x74c680482183a6 0x21260e989b49087) (w 0x1d7a2b8c1d30ae1 0x74c673475f83a6 0x1360e9804c90db 0x2162447c1d31775)))))) (q (q (q (q (q (w 0x74c550485983a6 0x225e0e98d62912b 0x384a44dc1d31b81 0x74c24a489f83a6) (w 0x21ee0e9887a892b 0x3baa46cc1d31445 0x74c76a48e183a6 0x244e0e98f6291f3)) (q (w 0x358248ac1d31ce9 0x74c5b2492983a6 0x1ace0e986b2927b 0x15fa084c1d30211) (w 0x74c2d4457f83a6 0x252e0e98a508b53 0x388a4a7c1d316ad 0x74c6a6496183a6))) (q (q (w 0x25a60e98bfe92cb 0x7c21ffc1d307fd 0x74c5e141f183a6 0x25fe0e98aca92e3) (w 0x3ea1a0c1d30681 0x74c68140fb83a6 0x1e260e987889307 0x13522f7c1d30bdd)) (q (w 0x74c55344d583a6 0x263e0e98dee930f 0x3ef24c9c1d31bd9 0x74c25b49a583a6) (w 0xe5e0e98396896f 0x3a2324c1d30c91 0x74c71540e983a6 0x27560e98ea4936b)))) (q (q (q (w 0x3aba230c1d308c1 0x74c26249e583a6 0x27b60e98f1e898b 0xcd24f8c1d315cd) (w 0x74c193433583a6 0x28260e98e78864f 0xb32242c1d30909 0x74c30442cd83a6)) (q (w 0x18660e986188c13 0x3b9a290c1d30a41 0x74c04a4a0d83a6 0x10060e98400812b) (w 0x642414c1d31051 0x74c485419183a6 0xfee0e983fa9217 0x2332400c1d31001))) (q (q (w 0x74c42d48cd83a6 0x284e0e98a8c90b7 0x10224d6c1d31359 0x74c021440983a6) (w 0x11ee0e9847a8087 0x22fa392c1d30e49 0x74c47248bf83a6 0x1bd60e986f491cb)) (q (w 0x46a0bcc1d302f1 0x74c222411b83a6 0x111606e86d683a7 0x2a2236bc6630cb9) (w 0x9d4184821104ae 0xe0c0854a1b987e 0x24821c1c3b9020e 0x96c4834a238c4e))))) (q (q (q (q (w 0x9743f74a358316 0x24b426b8f5e946f 0x1f44b44a4b9446 0x153449182571c8e) (w 0xd0c51a8a4b124a 0x28da492c927068e 0x22da525ce470106 0x11f445b4925924a)) (q (w 0x248a492c9250a92 0x604528ce47145a 0x205c12e87ef0106 0x24941a383430bde) (w 0x20c0bd8a508fdf 0x20f451b83470686 0x28b23f7c9250fde 0x292c491483d924a))) (q (q (w 0x1fbc4938a35107a 0x1fbe49083470686 0x27841ad84631051 0x1a3c2c187db0846) (w 0x218c3f788b68fb7 0x1fbc314892a8fdf 0x18a449047ef9242 0xd0c22948299256)) (q (w 0x26d47014453868e 0x11ac5358d871066 0x2482235c5830d12 0x1fbe3f7892f0c46) (w 0x226a41ec03f10cd 0xd442a48523189a 0x182e3058f00924b 0x1b52495c43910cd)))) (q (q (q (w 0x11440549e180e6 0x202e01f86d4808b 0x205c16c8baf116d 0x114c06a84a31266) (w 0xd0c4918f2508de 0xd0e3f788d5068e 0x13da1a3c3112095 0x24ba229c3a90d96)) (q (w 0x248445b862313aa 0x205e03e8ab888df 0x3dc39e821f1552 0x27143ba83431aaa) (w 0x29b472a80d50566 0x241c431818b08de 0x1fbc46a892705a6 0x288c4968829116e))) (q (q (w 0x1fbc65b88d481ef 0x3d7c49743439052 0x2484313892d0c46 0x22dc07b83430a92) (w 0x2a3c09f81be81ef 0x243a1a1c1e720ca 0x1032237c97b10a2 0xbf417385770bde)) (q (w 0xb9e29c803f16e2 0xeac39ec1eb0069 0x293432b86f68fdf 0x1bde34485831432) (w 0x1bdc0058aed1b79 0x7bc495886709aa 0x126c0ff85830d12 0x59a0f7c7ef0756))))))) (q (q (q (q (q (q (w 0x3ecc1418037017a 0xf142fa81c10792 0x132c09585af075e 0x139c6ed40378872) (w 0x69406840bd9b56 0x19fa068c16502ce 0x3444a089650b9a 0x356c2ea80bd0cb2)) (q (w 0x17dc4da806100da 0x13c01b800b1616 0x160c3448439007e 0xb4c3f7849b03fe) (w 0x219c1d581ef03d2 0x2824307878a806f 0x15a40f182a10712 0x1a2467c835b0aaa))) (q (q (w 0x1b042b940618b06 0x233426840bd807e 0x286405e878b1832 0x2c526843d00c2) (w 0xe2c1b583af0de6 0x15a4344835b070e 0x160c67c82cd14e6 0x59c0274061806e)) (q (w 0x3a9c1698f850e2a 0x10cc32b845d13f2 0x2b6433880950baa 0x33e416685691262) (w 0x1a240308941117a 0x177c4e9404f8b06 0x307a04ac61d03a2 0xdc67c8a730856)))) (q (q (q (w 0x2f62c1806106a2 0xe242e587a10fa5 0x196403088bd1ab6 0x13c05e85830d12) (w 0xa9c2688a1881a3 0x10e42478e030bbe 0x34430e809503a2 0xd4467c82cd0ad2)) (q (w 0x160c3448061117a 0x29cc6ac80bd009e 0x1a24405858319f2 0x18623c8de2809f) (w 0x1e2c60486a513a5 0x160c34480610cb2 0x374a030c83d006e 0x1c01980310d4e))) (q (q (w 0xdcc4e982390cc2 0x15cc4bf86f31bc6 0x160c3448c191812 0x26fa019c061006e) (w 0xd3c019878b0f9e 0x1a246dc8c431156 0x1b441e80370b06 0x310a036c04f12ea)) (q (w 0x1b62c1806d06aa 0x15cc21c863513a5 0x20f41aa87a306a2 0x2504027806d0bea) (w 0x2784344858300b2 0x10e42b940598d12 0x184019878b1bc6 0xdc1ad83d1079a))))) (q (q (q (q (w 0xce02c806d107a 0x2934265800b0445 0x7e41248389198a 0x15541c5836b0de6) (w 0x8ec01b85830d12 0xcc02c804f00da 0x2c437184468067 0xf8c0428087036e)) (q (w 0x3a8c61f80e70bfa 0x3dc26c8bf5165a 0x2b424c8726806f 0x352c28b8d691772) (w 0x234446e88370096 0xdc46f887f11da 0x1db43c680f709b2 0x1cfc3a38705028e))) (q (q (w 0x14ec1be85c30672 0x4bc0b840379176 0x1f4485404f810a 0x18621c854e80b3) (w 0x1b60b789b90671 0x25649f8dfd0ff5 0x2f32058c08b11fd 0xaac157833b0442)) (q (w 0x1d8438282b30e7e 0x8744fa807d02e2 0x2f634881e90f52 0x34bc36585c90b75) (w 0x1a3c5fe8371181e 0x4ae214835a81a3 0x25c2097c07d15f9 0x21a20b2c9d11b1a)))) (q (q (q (w 0x78e486881d0306 0x20543f6818110c1 0x18a475641998332 0xcc32d41ef957e) (w 0x88603081f9816e 0xef2111c5831831 0x14043364239833e 0x222211dc0f70a06)) (q (w 0x974047418f831e 0x389c004800d1c1a 0xc9c03d821d12e2 0x184c01b407b8da6) (w 0xdbc15980bb0bf2 0x1ac434581cf0426 0x22942e68ea90712 0x13b4278867106b6))) (q (q (w 0x134c83283a909c6 0x1b4c535858315fe 0xc7c4bf40378872 0x73e21c86d3154a) (w 0x2542124ce550069 0x96c1bf42a18c62 0xa9e01a862312ee 0x24e43fa886b0106)) (q (w 0x12845da42ab8a92 0xc9e314899b1592 0xd41b9c6d30f55 0x2af43d687fe86fb) (w 0x188c829437f8c46 0xcea1bfca7b06fe 0x235c16987a909b6 0x2ecc3c880e70e92)))))) (q (q (q (q (q (w 0x251c4a184a10a8a 0xdfc47885fd0fe2 0x233c2a688bb14f6 0xdfe2a483f10556) (w 0x95c367823d1225 0x152431384031eba 0x13fc7f183878c5a 0x200c08f8d410f5a)) (q (w 0x22ec481887710a6 0xdfc15580350a9a 0x96c62588608717 0x217c41787e10757) (w 0x1e443a4837f006a 0x12842a488cf0ac2 0xebe155854d1176 0x193c1dec56d14d9))) (q (q (w 0xf2641b81e904a2 0x95c0f482510779 0x3541e4861711a2 0x22ec0418489064e) (w 0x782193c0350a9a 0xef63d480d50622 0x1fec3f48fc9023e 0x251419387eb0fbe)) (q (w 0x1e443868629075e 0x152401a88cf0ac2 0xe2c15584a106fe 0x1fa2193c54d1176) (w 0x1fec5ec8a67077a 0x1f8408f862907b2 0xebe6f983ef0fd6 0x22ec1c584a1064e)))) (q (q (q (w 0x152401a88cf0a9a 0x145479d43278556 0x10c4374878d0c2e 0x235c169890909b6) (w 0x35407380e501c2 0x24ec2a688bb0da6 0x20fc47888651116 0x39ea1c5c0f70bfa)) (q (w 0x94409283bd9be2 0x18fc18582f28793 0x433184270d9a 0xf242cd836917c6) (w 0x1c443ce87690eb6 0x13fc2888755069a 0x1e1c2388f211e76 0x1c1439a89cb14c6))) (q (q (w 0x5bc53387070e12 0xf9c1f983f70716 0x18b42a48035119e 0x135c432893b06fe) (w 0x1fc42fe883f11e2 0xaac19389470942 0x607b854d1176 0xb4c48484db0861)) (q (w 0x1e3406a80e711ae 0x128400085611766 0x219447885fd128e 0x153445d86d3064e) (w 0x61558549119e 0xb4c13a83471211 0x2fd406a88d7055a 0xc9e38686eb1f92))))) (q (q (q (q (w 0x157c24b8c551fc9 0x16cc33543698ac2 0x12c33182911726 0x6543dd83150d7a) (w 0x12642a98c550eaa 0x222c49d8697092e 0x3dc3f883f707e6 0x315468d886c832b)) (q (w 0x352c2ae894909fe 0x20fc1b483e7032a 0x39ec510899c832b 0x26cc24b8fe51982) (w 0xfc44a185610abe 0xc9c3c887d9032a 0x2194478883f0bfa 0x1524467854d1176))) (q (q (w 0x3eaa0cac0010556 0x305c3118cc11442 0x188c7f44327a052 0x15842af8497064e) (w 0xc9e2a488cf07e2 0xda636981d32069 0xda428b81d31095 0x74a1bfc6290da6)) (q (w 0x36d44ca438b8da6 0x8541c58e9d0d1a 0x158210ac0351f2a 0x18a410a8497075e) (w 0x233c2a688bb0c4e 0x41558549006a 0xd427f837f032a 0xaac0008195064e)))) (q (q (q (w 0xfbc7ca85b4842b 0x8542ae855f092e 0x152401a88cf064e 0x8560ca80010556) (w 0xab43f68275068d 0x2fd406a87d705a6 0x1f7c08f8fc90c2e 0x2eba156c7eb0fc2)) (q (w 0x2344564832785b2 0x2cb430b862901aa 0xdfe04187790912 0xe2e01a83ab14f5) (w 0xd41bf83ab90be 0x1bac1568749032a 0x410a87910e1a 0x22ec2a488cf0556))) (q (q (w 0xc9c41b437f8a9a 0x2cb43148ac901aa 0x20bc04187790912 0x1c3437582ad06fe) (w 0x40ca82150f22 0x153445d80350556 0x20ba000c549119e 0x185c74a419588da)) (q (w 0xe2a10ac0830912 0x128c2b087910e92 0x21ac42f880907de 0x22ec8288195042a) (w 0x152400088cf0a9a 0xab625185608557 0x21ac432880907de 0xd412d8976864f))))))))) (q (q (q (q (q (q (q (q (w 0xab4153437f8c46 0xdda153c8bb0106 0xdfc48743778e0a 0xa9c1f788f706ee) (w 0x4002153c7050f0e 0x188c150803503a6 0x207c1f785610c52 0x1e1c19386d3054e)) (q (w 0x233c00082ab0e0a 0xa9e2a4854d1176 0x3d041bb8e811211 0x24e440c88f1055a) (w 0x233c2a688bb054e 0x1c143c380010a92 0xab440342a78556 0x1e1c15388451be6))) (q (q (w 0x153445d82ab0e0a 0xa9e0008549119e 0xaae48782cb1b25 0x9d413c86d716b1) (w 0xb4c46e86a90582 0x1f2439f84130556 0x20c08f870513ae 0x23dc4228e9712f2)) (q (w 0x336c36982ad1272 0x419380db054e 0x153445d8549119e 0xdfe1ec8a668557) (w 0x24e447b8845023e 0x16821c5c8bb01b6 0x111416085a70042 0xb4c13088d7077a)))) (q (q (q (w 0x29dc48486e70e96 0xddc384870d14ce 0x17f482889470a22 0xfcc1fb893b11e2) (w 0xfbc7ed8f211be6 0xaac1f383f10716 0x233c45d832701b6 0x152400082a719b6)) (q (w 0xeaa155c0f70a9a 0x1c348288195042a 0x233c45d87910e92 0x6562a685490002) (w 0xaac40f861b1031 0x15341538cdb032a 0x6560008549119e 0x36c5d9837f1175))) (q (q (w 0x1fac3f087df023e 0x1fd43f8842f0fba 0x15244678001032a 0x39da0cac54d1176) (w 0x8563848a6307b2 0x29ea153c6291045 0x269a155c561128a 0xa92193cd9f1616)) (q (w 0x7fe16b8dc303fe 0x1a3409283270069 0x64c12d906e86ef 0x40d4282886f0262) (w 0xddc01a88fb090a 0x258c34681252052 0xe2e0d2857a86ff 0x2fd403e811d02c9))))) (q (q (q (q (w 0x324c4f343ab965a 0xc7c6fc43af8d1e 0x32e412a8307134e 0x28b410e877f0a9a) (w 0x81c08a43078116 0x33425d81a51d72 0xc7c10b8a82822b 0x85e12c8918840f)) (q (w 0x5c4382873f05f5 0x1e921dec8730666 0xedc02a82330dc2 0x54435f80af0032) (w 0x29d40b78c7909ba 0x1d043828a3f0e02 0x2be07b850d0e7e 0x26ac7b783bd05f6))) (q (q (w 0x21cc2f083331142 0xe7a0a8c967109e 0x27943ff42338d12 0x404c0bf817b12ee) (w 0x26ea17dc84f10e6 0x6521cfc9190b6e 0x26a434186d504b2 0x213c439839f0d52)) (q (w 0x1b521cfc8ff04f2 0xede34182590002 0x13941328a4f1f55 0x9641f843c9832a) (w 0x414c07383d19766 0x25dc1e48a2d12aa 0x21cc17d83b713e2 0xf2608e839f104e)))) (q (q (q (w 0x1ffc0bd87791285 0x1ce42a486e90802 0x26ac025904d12ee 0x21cc4c288a10792) (w 0x209c47f8279109e 0x47409f8137073e 0x15347e143c981ee 0x2b1c4aa8f9f15f2)) (q (w 0x1ba439f8bf518f6 0x32c41a387390e66 0x209c1e489190b6e 0x31c05f811d073e) (w 0x166c09b884f10e6 0x239c09f88ff04f2 0x1ffc2a484008793 0x404c0bf817b12ee))) (q (q (w 0xf221f9c84f10e6 0x40a406280bf14da 0x8cc4ce40c5806a 0x1f12062d029018a) (w 0x26a44bb82c1030a 0x13fc24b84bd0dea 0x8cc4a590288467 0x1974331846306b6)) (q (w 0x3bc0608873104e 0x13dc5c6863911b2 0x19721e4c43b018a 0x1c1c13a8a75186e) (w 0xc540738bb90c9a 0x6242b28942862b 0x13dc27f8feb0ffe 0x21cc073843b018a)))))) (q (q (q (q (q (w 0xfde1e4897712aa 0x26ac18a86892051 0x149443e884f07e6 0xc5643988ff09fe) (w 0x16dc189906d1355 0xfdc48c818b066e 0x13fc439831512ee 0x23fc21d80c509ee)) (q (w 0xc564d483c912aa 0xc521e4c0d70fcd 0xc561e488e71182 0xc54003868b1a41) (w 0xd221e4c00b018a 0x1c34583c9021e 0x2c062843b062a 0x1a2c06b8348821f))) (q (q (w 0x10ec062800b000e 0x10ec06b8660862b 0x17e21a4c10f0da6 0x84c2718167048e) (w 0x29f47d585f706de 0x213c01a8c172052 0x194433789ab0096 0x250c06289851142)) (q (w 0x43c439854912ee 0x2ec13a831511fe 0x1962025c0f70692 0x1b4c21d804b01ae) (w 0x1e7c2e2404b821e 0x1a6c15b835f057e 0x1f0411484730d3e 0x1cbc0a38fab0ee6)))) (q (q (q (w 0x76401a829f03be 0x35c5428d7b0cc6 0x26a48298629132e 0xa0c47380e70096) (w 0x2284003834904ea 0x250c2a486d3130a 0x43c439854d12aa 0x94c7d5404b862a)) (q (w 0x12c062828916de 0x35e14a8f9f006a 0x13fc48c8fc102c5 0x27740ef817705f6) (w 0xf6401a8b2d0ab6 0x16fc51e85bb07c6 0x1a844cb835d13d2 0x1f0436184730d3e))) (q (q (w 0x51c37487730f1a 0x414c06b8c3f0e5e 0x9d402580c51352 0x25dc4a186d30176) (w 0x255443980e70a92 0x62c19e40d78a9a 0x51c39f854912ee 0x15344aa8873187e)) (q (w 0x1ffc0c48488821f 0x43c48c803504b2 0x250c61f872f0dd2 0x21cc073854912ee) (w 0x31aa087c54d12aa 0x93c7d542838a92 0xaac4cb83f10b9e 0x25dc01a89550c52))))) (q (q (q (q (w 0x35c2a689430a92 0x1abc35684970506 0x9d406b810f0566 0xff441340d78da6) (w 0xa0e4bb818b12aa 0x7a41278f9d044d 0x3eac14ad0290016 0x246414180351ce2)) (q (w 0x35c47382d3204e 0x15342a4894310e6 0x35e003800b1602 0x2af415bc1e12051) (w 0x246447f83f30b6e 0x93c15442bf85a6 0x684678852d072e 0x1c0058b010176))) (q (q (w 0x324062906d05a6 0x40a40f4822685f7 0x2a6481443158016 0x3e7418a8fab0552) (w 0x2c58082bf05f6 0xaa601a804b000e 0xbee42783f30c99 0xaa4144c2890095)) (q (w 0x2a1c43e89768553 0x51c3c687c11d36 0x363c14d83d90e5e 0x13fc57089a90582) (w 0x250c47f902909ee 0x239c42b882712aa 0x12c0648275018a 0xc5606b82a912aa)))) (q (q (q (w 0xc5618a80d72055 0x2c58088950ca5 0xd2606280c9000e 0x2c58088952051) (w 0xc541afc0c9000e 0xbec4394315818a 0x62c136897685f7 0xd7a1e4c87307e6)) (q (w 0x40947d5435f818a 0x3240058adb144e 0x2b844d443f7818a 0x239c27f884f0c7a) (w 0x100634689191356 0x399c1cb828310e5 0x1004136820702b2 0xf245c680650bda))) (q (q (w 0x2ec02580351232 0x2b6c4a1827f164a 0x35c18a835f07ee 0x1c0058b010192) (w 0x2c744d440bb818a 0x1b1c19b85f90daa 0xd4032821d0616 0x213c4bb8919032e)) (q (w 0x2ec836887d10a2 0x9fc4738b2509fe 0x314064800b15b6 0xd7c4aa831501ae) (w 0x35e6908c168177 0x16e44cb41599286 0x82c2be85a303b2 0x1b9c08b8647053e))))))) (q (q (q (q (q (q (w 0x1c241ae84970f62 0x2cb472389d70e0e 0x27a44d4419781ce 0x3640c186548417) (w 0x94c30c426d8576 0x3bc24a427f9752 0x118c34286ee86bf 0x15344ab88951676)) (q (w 0x324003800b1602 0xd4032899c8793 0x3140ac43f7818a 0x20c02c87fe82b3) (w 0x190c2be85588803 0x40a44ce87b102ca 0xd42008b2d0e0e 0x31ac4aa88731286))) (q (q (w 0xf2447384f71dc6 0x2ec81386630902 0xfdc0ac82750192 0x12c062800b000e) (w 0x39c414a83888177 0x250c2a48283006a 0x1c0058b0110e6 0xb4c48c8349062a)) (q (w 0x2e920acc0bb0512 0xafc836867d1462 0x5641548283006a 0xa2416983491232) (w 0x1c58080c9062a 0x2ec4a180c50016 0x40a20acc8730096 0x10c23d42899c9e)))) (q (q (q (w 0x10c6d288a28087 0x3340d2852502c2 0x6b448c41618016 0x148c39a8637068e) (w 0xbec5dc89ab0e0e 0xa56439884f07e6 0x14940b080c309ed 0x2ec47f80c5052a)) (q (w 0x1ffc0418e408187 0x264c0d481a71232 0x58647382791286 0x2af401a839f2051) (w 0x39c061882702c2 0x31481588e704f2 0x21cc02580bb11fe 0xf7450740c392aa))) (q (q (w 0xb4c47382ab042a 0xa0c73581851232 0x25544398943104e 0x9fc01a416192ee) (w 0x14bc67f8faa842b 0x3f2452283468507 0x40a45709052852b 0x5cc1ee82aa8553)) (q (w 0xafe07382a30316 0xf641ee8f6108e5 0xaae07382ab062b 0x1ffa1a4c2db1f55) (w 0x2464155818904b2 0x21cc4a182a9057e 0xd4061897712aa 0x239c07682888553))))) (q (q (q (q (w 0x30c0b082a90713 0x2af41cf40c382b2 0x12f410582328553 0x41b42b8836b0916) (w 0x86c41388e70552 0x13dc5c6889506be 0x10dc814868f006a 0x12c062800b0186)) (q (w 0x9fa061c8730176 0xafc48c90450692 0x25dc4aa88731286 0x15342a48161006a) (w 0x1b4c2d642338186 0x72c75a85648553 0x3eac0d082290ffe 0x26ac154857119e2))) (q (q (w 0x62c66089851142 0x3dc2a489771232 0xae415a82830397 0x43c159827f1232) (w 0x125c8298cc1093e 0x250c06280cd0466 0x15240b0803512ee 0x23fc13c899d2052)) (q (w 0x2554073804b0176 0x31643980c30a9a 0xaac48c83b720a5 0x31442783f3052a) (w 0x23fc4a1827901ce 0xd44bb895510e6 0x2ec2a6854902c2 0xe2481480c30096)))) (q (q (q (w 0x15342a4816102b2 0x26e4596404b8186 0xcc4ce40bb958e 0x31602580c3a052) (w 0x3474087c2b70069 0x23fc189804b10e6 0x5ba0acc2d31232 0xc4c0ac80d51382)) (q (w 0x246447f88731a3a 0x566464804b05a6 0x2c003813520e1 0x26ac349880a8467) (w 0x127450e427f82b2 0xf5c53183b508e2 0x27c06d870919e6 0x21cc4b389850836))) (q (q (w 0x27e07b882711fe 0x12c04f827f12a9 0xb4c062814b0aa2 0x27e0ac89ab0466) (w 0x15d44a184c50905 0x14e401f809f034a 0x27e06281591356 0x60c41388f90489)) (q (w 0xb4c48c8873013e 0x15ec6dd896482b3 0x2e465c832e8467 0x1cc11985630812) (w 0x3b417e804302b2 0x9140c18827019a 0xb4c48c809f02ee 0x31ba021c873000e)))))) (q (q (q (q (q (w 0x27a447f809f8f62 0x354c4d48cb90ede 0x1c24b84cd0812 0x33402188e710e6) (w 0x259c062841b05fa 0x35c47f40b98096 0x1a3415489a9083a 0xf1465180c1017e)) (q (w 0x15ec11984ff12ca 0x1cc4aa84830172 0x259c005854b05a2 0x10c473804b10e6) (w 0xbf40d280cd018a 0x17a45e440b991f2 0x175c040808300fe 0x23fc68e8faf02ea))) (q (q (w 0x20607389671142 0x27a418d8f9f0d3d 0x20409a82e702c6 0x1c3454b87b10f82) (w 0x354c3ba876f0eda 0x26a41d985370836 0x12ec266878512aa 0x12c4b380a5092e)) (q (w 0x31402188e710e6 0x2e43ff81a5019a 0x2960b280348103 0x2fe4a184831f3a) (w 0x852060c0b9026a 0x33cc57182450566 0x31420d80b909fe 0x10c47380e712ce)))) (q (q (q (w 0x21cc0608d1d11fe 0x69402181a30096 0x263a060c0810172 0x454023834f0726) (w 0x3044aa80ef1d72 0x1c0d280b90102 0x9e454888fe8103 0x189c68a8035133e)) (q (w 0x16641e689430106 0x25844d485770582 0x60425c86ab0962 0x64481440b98a96) (w 0x3142a580b90346 0x209c3ff804311ce 0x2fa05cc8730102 0x33cc0fe88ff023a))) (q (q (w 0x10c473887509fe 0x20441387ff0302 0x2e44aa841b10e6 0x2fe0258967018a) (w 0x125c68680831285 0x2e44aa80bf0346 0x12c4b387ff0302 0x21cc0408827018a)) (q (w 0xeac01a40b98086 0x306439899d017f 0x5664398b8f1a3a 0x1c340ac818317e5) (w 0x21d424b8d050eea 0x10c47380b910e6 0x259c0628081104e 0xaa434641598096))))) (q (q (q (q (w 0xf140c68ca31352 0x120c2bd89ab12ca 0x1c944a18073007e 0x259c005841b02b2) (w 0x10c47380c50096 0x31605c8081104e 0x25540acc54b0b2d 0x329205cc0b9018a)) (q (w 0x250a062c8ff1a3a 0xaec4e388730f7a 0x6a448c81a70ffe 0x239c43a80b902ee) (w 0x20441388730086 0x11d41ef89428087 0x259c20d80818bae 0x1c245318707152e))) (q (q (w 0x12c0218f7302de 0x28b481440b990e6 0x2e605c89550a96 0x2e4658817b1805) (w 0x2e64398043109e 0xf1449e85871945 0x152c00588e10af2 0x267c0d582fd0976)) (q (w 0x21d406a804b0c4e 0x21cc05c80e712aa 0x327c3af418d9286 0x123c2098c791356) (w 0x26243478a97085a 0x1de4814899d0e0e 0x250c0c687ff02f6 0x10c7b9884f12ce)))) (q (q (q (w 0x12ec2a580d50096 0x2e443a80e712aa 0x1dc459d40b990e6 0xd441a81e10566) (w 0x228400383bd015e 0x3dbc65888731ee6 0x259c4d582d31232 0x2c10d884f0096)) (q (w 0x23fc4a186270d26 0x239c021854b1192 0x9ec4d4418d8172 0x36c33189e9104e) (w 0x255420d81fd148e 0x259c4d5850d031a 0x12c4398f73109e 0x239c16989191962))) (q (q (w 0x43a0c6c0430172 0x246465888ff0b6e 0x3dcc05c88e705a6 0x21cc06a804b0086) (w 0x43e05c88e71192 0x1c2454b8a630101 0x106c087816f0e0e 0x12c4398f7312ce)) (q (w 0x239c16989191962 0x2672021c0430172 0x25540c686ab135a 0x32414440818086) (w 0x1a4c005821b091e 0x2e4473804312aa 0x30c040818d007e 0xe0411d40438096)))))))) (q (q (q (q (q (q (w 0x1a842ae86030522 0x1c144e587870d3e 0x5bc5d98bd50e12 0x2e607b87cc8103) (w 0xa064c0f70db9 0x3dc370400381ee 0x63607b86e2821f 0x1d420c8c0f71839)) (q (w 0x3dc1a641a381ee 0x6ae07b87548353 0x1d5a0f0c0f714ed 0x3dc36d421581ee) (w 0x8ce07b8d488437 0x32ca11dc0f70b81 0x3dc75a427b81ee 0xa2607b8eb684ff))) (q (q (w 0x3b1a148c0f71dbd 0x3dc09942b781ee 0xafe07b8be88267 0x1f52044c0f70111) (w 0x3dc40742e781ee 0xd2607b8518865f 0x267207bc0f70705 0x5421a6d02908d6)) (q (w 0x24620a8c8731ee6 0xdae4bb835fa0be 0x3d2a1c0c03f1c75 0xfc4c143838296) (w 0xe7e3408ad88713 0x15921dbc6830c11 0x1a46c143bd8312 0x74e34181d280d3)))) (q (q (q (w 0x3d42049c6f50125 0x216c506417f82fe 0xf360c283fc8793 0x102a1fbc6850f65) (w 0x1a1c29a43fd8a9a 0xbfe17f89368803 0x101650384050135 0x23fc42785d30ffd)) (q (w 0x103c5fa44099232 0xa6c469440b81ce 0x1dd43a487310672 0xf6c239440f88ea) (w 0x322c52a81730eda 0x23b21edc0db1362 0x26aa215c95b128a 0xd44a4862306d2))) (q (q (w 0x10be5fd82ac86d3 0xf6c169891f0316 0x25244ad882d0596 0xb4c48f818b1362) (w 0x10c612e880487b7 0x1582219c0d50912 0x1c143c3825d1b2e 0x247c0c589490866)) (q (w 0x944457443385a6 0x40144d584331ce2 0x25ec43c803507b6 0x15242a683690986) (w 0xa8c1ee8b2c87b7 0x256c073842b0ac2 0x25ec4a488ed0316 0xf6c2a483690986))))) (q (q (q (q (w 0x1582219c54d10f2 0x96c48f442b8856 0x3fbc48f44338866 0x21e40c4818b100a) (w 0xfb4215443992f6 0x21e401a84331356 0xda4261897b1292 0x152421c83db0a9a)) (q (w 0xf6e16080f686d3 0x330a1f6c08d0069 0x1c6c0ed442b857a 0x67c69a4433842a) (w 0x30a04bc0971b2e 0xa401589a30a92 0x2420cfc6d3000e 0x2460cf826304a2))) (q (q (w 0x268c048820112fd 0x1c01580291c92 0xa62a585490da6 0x79c1138f5312e1) (w 0xae0148035000a 0x89c00487ab03f1 0xa42a486d3000a 0xa60158035005e)) (q (w 0xc436281d71af1 0x188c058402b83da 0xac15889d505a2 0xa417586d3006a) (w 0x2b542bf402b83da 0xac01481ed0cee 0xbe092802b806a 0x367c4fa868d15a9)))) (q (q (q (w 0xac01a81e7005e 0xa600285490052 0x17f2015ce07087d 0x2b94017cac90c52) (w 0x1c4a018cac10df2 0x15c17940918cc6 0x23e4413405785e2 0x9140c5818312ee)) (q (w 0x67e48c88731962 0x329a0f6c54d1b6d 0x2c9c17b830d061e 0x9e40b887070e6a) (w 0x28a40f688b2844f 0x26ac30e83130a5a 0x33c0cb42b191ce 0x22ec07f8413087e))) (q (q (w 0xac429781ed09f6 0x1024718813b104e 0x3f344a185fb0106 0x74448c800b000a) (w 0x9e412287ff10e6 0x92a07fc8ff11ce 0x3fc68e822700fa 0x23fc1468e5511ce)) (q (w 0x12400585e1130a 0x21cc0f98919043e 0x2b3c12a82450402 0x2b4a024c1df040a) (w 0x1244fa808b00c6 0x2c0ef8205159e 0x3c0c7134049843e 0x11ac569806b1616)))))) (q (q (q (q (q (w 0x12410f800b0116 0x18e777833a8017 0x24642db8abd1962 0x364062406b91fe) (w 0x395c2ae40ff8576 0x1d1c3b6878d08e2 0x5c17341978e7e 0x1dcc08580a908e6)) (q (w 0x30fc39786fb0dd2 0x4c099401781b2 0x4e028810b0152 0x85a028c5490aed) (w 0x41ec72840a984ba 0x40601a81010aa2 0x4ce44686230f25 0x7b612682531d31))) (q (q (w 0xd450f80350312 0x3ebc20d8b5e83e7 0x22e210bc57d0b06 0x15f4073821707c6) (w 0x9741af42178b06 0x230c6938623006a 0x389c2fb42278aa2 0xac610f8f64851b)) (q (w 0x82e0a186230415 0x29ea173cc5911cd 0xe8453d430d9b7e 0x36606c8bd48813) (w 0x3ed481a86292081 0x14148188fb48873 0x81423f443b9d7e 0x5b221ec6d30402)))) (q (q (q (w 0x153427f843b0eba 0x10fe8148035087a 0x30e426e828f1501 0xe742af8787147e) (w 0x8f41278f031e82 0x5b4147c035133a 0x3afc01a843d087e 0x10f6186854d2052)) (q (w 0x10f421fc54d08f9 0x8d46c5443d806a 0x25dc0e98034846b 0x10f449c90330c46) (w 0xb0406c443d8a96 0x188c2c4897681b3 0x11162a5854d1272 0x9e45058b1505ed))) (q (q (w 0x5c403e88410fae 0x111e38281470e66 0x118e129824d02d9 0x24246a784471c21) (w 0x11ae0418760888f 0x188c3ff89191f3e 0x93c0b6446d888e 0x184231846d04aa)) (q (w 0x3afc098843d0a96 0x11b6186854d087e 0xacc554807d0ec1 0x7a43d58ebb134a) (w 0x3afc098846d0f52 0x184369843f2052 0xbac186854b0a9a 0x36613c80d888db))))) (q (q (q (w 0x64a236c46d0069 0x40a44b184850872 0x2b1a23cc6290d1a 0xcba23dcb271422) (w 0x13c5f0847f8522 0x22b44c886e90f1a 0x1d1c19e44818a0a 0x122e2c48a808907)) (q (w 0x64c08e82350291 0xc34222846d0916 0x3e7414541498a9a 0x213c06b8165060e) (w 0x1841bf8149133a 0x1534236848b0a96 0xd40bf86290c46 0x11141868193023a))) (w 0x1af 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8228234247457905778832),(1,1805962143481282566),(4,11544100999),(5,594282251772145447413943984240),(6,11544101003),(7,11544101011),(8,8264798949741574537249),(9,214036185039945389884543622185169514101459907418177551),(11,1003653327783565184292127319654322263709417497),(15,8486502173637977514081),(19,36890458415883496521294012752573137040),(20,123710024900743),(21,594279229125654109898230857843),(23,126456320720923),(24,69520319015320778638180384),(25,1058472921126355058),(26,174),(27,186345389121381449360283387340814453201203685057511514),(28,14564114486),(30,55616823422429918951276679),(31,16980386015),(32,9335065932719696273441),(33,131956496031856),(34,4237620758467613838740568924691081802153418784),(36,594282251772145440816471564400),(37,131956093378672),(38,9187564045425740357849),(39,10551947481160811274251),(40,1013430877135962272),(43,1414163272303001611),(44,11745239055),(45,2332739577330310856690096788619295),(47,12214255649),(48,123160269373554),(49,34759015660898587941011482),(50,1058449279075868826),(51,981886983817388059),(52,995415378645115026),(53,72542633564357355266506807),(54,19647258430245742634549270),(55,103367622080973234130591759),(57,15101321425),(60,981890281547448353),(61,616565172184242473573832556658),(64,1349350269887736214376938461898709597021224982),(68,23575307942155871548686342),(69,1080966727188471920),(72,1108009760999751763),(73,9335110970919221928151),(74,86446682253294318181933082),(75,76166901865149464704385041),(77,105563586428961),(78,131956496654449),(79,126034796857414182844719159),(80,106115087327286),(82,129205166882958),(83,105563586494497),(84,96216999133248),(87,3579439764158967585178246059538173872339894287),(88,1080964527627829306),(89,2028471242300489109506482273075206),(90,916177787583101432530488442964),(91,1917097),(92,14942407690241203429452),(93,299607786041985620508739362830),(94,581901640830118012546023940122),(95,86446866914381592246091807),(96,86447051381836075384627232),(97,131956496613490),(98,39881261899389527615064919489227513878),(100,1787947744971800582),(101,16107618358),(104,4888632709881555368296136372732039),(105,121506505072786),(107,67405547363172987420925984),(108,299616248301339463385859964953),(116,9298280512273448853676),(117,118477903405421912725274630),(123,25577393817150391245278141298661327990851740188678),(125,74357424422005027328680136),(127,39881261899389527615105451885873848345),(128,6509830169),(132,76473708761179823500034248),(134,1013432523248959567),(135,1823976541990764550),(138,68010010214469245141696659),(141,106114349072544),(145,15791448857819310727199),(146,1917158),(147,4766908530817115286564888622915607),(149,986406530055766216),(151,80273610948623),(153,131951194357894),(161,1135043453391888462),(162,544759510679549847462585991314),(163,3383607),(167,8634089659020661194866),(168,623994324019960121431320698912),(170,37783396492986988307603485),(172,123709487816849),(174,126456051654710),(176,1080987070233772144),(178,1058448728514576526),(182,14631141544),(188,9335137998015349612658),(198,1841990940500246534),(199,11806208973589243469849),(200,1012721393541430119660534218762),(201,29319845736435318991872026),(202,1004423125910388880),(203,6511203194343999572902320936321046),(204,105563317993505),(205,123155504037921),(206,1008889883777048600),(207,1080985969245421601),(209,1787984033285242952),(212,1805998431794724936),(213,1824012830304206920),(215,15033630753),(217,126456722890785),(222,194620672491619),(223,91819019944070),(224,94018043199622),(225,98416089710726),(226,124804368777350),(229,466930023380962569740023778191880032239178199845655669082456190860561509830090774),(230,614092617278932527193330368646),(231,552187150878355134563725918322),(233,136905372786863),(234,36574175444400187866800160),(235,15705333875),(237,1324114368224616454),(240,1747451636638908488),(241,981890282084319265),(242,123709890822174),(246,106114617311248),(247,1035933477612675105),(248,1004403333963022486),(249,106112536551457),(251,14698602610),(252,123709689241714),(253,5111781285532056648456095901614112),(254,27808651527870649867649046),(255,1121515067021910185),(257,616563961856321683957622693966),(259,8670811987840976789619),(260,9187586568372283441361),(261,1135043461646295155),(263,1342130966025822218),(266,1837523629186318408),(267,4766938253766190357722830500978719),(268,8892398125847945208020),(269,1769933346462318598),(272,122610177613938),(273,9187537021627878678642),(274,824254950485975175),(275,12885696545),(280,1414190210337841178),(281,15089702383366206349318),(282,12550774938),(283,623994323392608693341295345746),(284,4169401060404111015953),(285,299613227610234533879222730786),(289,309521584070531397115980283929),(290,1080969473349779489),(292,127005942538418),(307,123707273224246),(310,37783174906860529969782809),(311,132506252468303),(312,132505782313132),(317,33853944816845430664527916),(318,11289920813158069854226),(319,14942425704640249831496),(320,102816619585650),(321,76473413586246996115824752),(322,105563317452833),(323,1134992873239355453),(324,15053106169082507141192),(326,129206173663400),(327,72541932187227001484214303),(328,14351814606019314769930),(330,29318849468124207614500886),(331,76171514118675878886400139),(332,11437499272096421175334),(336,8486511197880870289497),(337,710606902247952746125117874198),(338,1121499123901980838),(339,126454038388760),(340,76171514154724469329436787),(341,594240538555127000283929116703),(342,12986944724889504055321),(344,1062978719373975691),(347,14351832620417824284678),(351,14315123814493300858897),(353,11806208973589042167833),(358,1058472920589369458),(359,5111781294601472406989464989786182),(360,131956496654414),(361,1581239),(366,16175022170),(367,138550210166863),(371,8855274924974552252467),(374,616563963369134864528970277043),(375,74356870844021537101635699),(380,117659959230487),(381,594277413301553595426307194902),(382,139103321661585),(383,14631166042),(384,986394433817034909),(390,30),(394,217903744039531901117022855190),(398,8265006116423945207841),(400,9335169523759543853171),(403,71032730812568316050530419),(405,708156714351824009264122552334),(407,14315123814493904920648),(410,8228072111825080230038),(411,299610809352780439751368302624),(415,7121276473501243621524),(416,1013430876128878737),(417,71032730817071915745009831),(418,10551929459065653248025),(419,11584848044704326213661),(420,517249969361716922252418954640481151582236),(421,864776895596863519),(422,1080966727121363058),(425,37783396411922745173434393),(427,36573843362474465589395478),(428,1139531116678127770),(429,14228750536),(431,1080969471202172961),(434,537320987417808517285672173590),(435,1581086),(436,138553432170620),(437,1080987068757049377),(439,1058470169931014317),(441,8228085627022210310259),(443,1035947773613490291),(445,76171514222288359344644211),(446,1004404983767310451),(448,1139534414742790297),(449,981886975428763675),(451,344406966280471959653569513418511543361615),(452,1139543211977146528),(453,8302025743848535466137),(455,1855551770315939872),(456,16174759994),(459,66800678634040638034854036),(460,131951596527640),(461,8117522250671699763352),(463,1121520566325100658),(464,1974445),(465,710612342524821478048868286486),(466,5030619471559233034823523358998559),(467,7932964726946336424000),(469,708172733763010338040922243103),(471,8523395679382079324310),(472,579423041886100378984556101747),(475,1121528813869957288),(477,626472622171607639805522198643),(478,3579082724898160951313),(481,8302034753247283224729),(482,121510666264714),(483,1761394),(484,9187564039927510597789),(486,3579060206902305873945),(488,39881383611196443409118786791281999894),(489,986406525491798130),(491,27506087995559712257204246),(493,209531928449054416897175884165599798392596960473333766),(502,9731956871),(504,131956428898385),(505,1080984317562060833),(507,9335165020161795850428),(508,16644882552),(509,1139543211977171104),(510,8265127751551800180850),(511,132505379938449),(512,9187518997881440100524),(513,1117021365481447511),(514,8892330548208060342303),(516,1417246),(517,26297162157928485549760538),(519,31905163512812197951481212663652155414),(520,123159598211216),(522,1008923974476439630),(524,67103352918906048070484001),(526,299616249518986732075724759071),(529,1085496717980950733),(530,916113412467674390415538610231),(531,12470512453668838203410),(533,7626953570371634206016490975977494),(534,9076798001594171072659),(535,29319661219447291024506905),(536,1135039608993579024),(537,252569994259103259348777099270),(538,120410953375858),(540,1135033564565086301),(541,1135039062123225181),(542,136904164696096),(543,132506118185135),(544,981901281160478835),(545,104576326557677776622018591),(546,14967038048),(547,337592013149301664140543810773187383517210),(552,131952939434063),(553,4766915968734585979564082393727114),(554,3793263718511453111298992850067481),(555,774711504548782095),(559,846825948315760485068392259672),(560,626471714886888568383459295347),(561,14631313583),(564,1116976278525190177),(565,23878683266337681841537041),(566,122609975386144),(567,1008909129190473792),(571,37782326473739374294351901),(572,4766935775166914181580897579687962),(573,299616248522722925113529073690),(574,16175022255),(575,16617317571327355649384538369299767306),(576,583966414772609378673503750622413647503383),(577,235299850879008),(578,1139543212648317146),(579,127005942538390),(580,10551893412126692392977),(581,14631256122),(584,67103537422388229118845078),(589,1058473471284658290),(594,37783396492986989851140125),(599,309512515282083774287235506198),(603,9187514500331140153544),(610,9335110970919087186035),(611,581901641973834159522176966794),(612,708177872841491408119566884896),(620,933918),(621,864776895597092923),(623,1013430325567782945),(624,74357129242571347149774963),(628,9076766463748570529825),(629,990912328101421083),(633,1013428127618302105),(638,4503237210804313755287719671758870),(644,74962403881174953736159346),(653,37783211944482009621430304),(655,105563585773601),(656,1121528813467689120),(660,1013428677844271264),(661,9335169526510470668403),(664,9298276029017134923869),(669,1135012671697158205),(670,16107405340),(671,1135035759427559515),(672,309512515282083774287235506190),(673,15704997946),(675,1135028616763613340),(683,1121523865061097589),(691,849264650346164774728439889952),(693,15704907948),(695,1135035759427330109),(696,121510733349021),(704,74355800919350063542624371),(705,129208120270962),(706,15705358563),(713,240186967199498103152007438358),(714,1581195),(724,846779546028277914),(725,15101321246),(737,105563586183201),(744,76473708761182573486997692),(745,2398342459004633096206),(747,12765664862997775466522),(748,12953501750),(749,16174645326),(750,9150670557827942711496),(753,123157047779361),(754,16577388658),(755,1441218405574451232),(758,9298240006267967332527),(759,1085491220153868441),(761,36574286124867380379582496),(763,129207784521896),(766,102265051004955),(767,13023964301730452537376),(769,12987070831177367224352),(770,606662256222175263997708968090),(773,1085496716369977517),(776,132506252468399),(778,38884340917427581238689006064270499872),(783,1966187),(784,1417361),(786,119311441690777),(789,1819515829223211086),(793,9187564043226314358984),(796,16577650802),(798,309521584070553915114050027549),(802,94905288935630121780789279),(804,9335174030111171772494),(805,126035128903319903525101618),(806,37781108803955435071840278),(810,309519768837001462063827255318),(813,1884329),(815,1139535512979595432),(816,1108009767241400434),(825,16712024297),(826,139103053766856),(828,9335169526508390031475),(829,136355885252723),(830,138554908508275),(831,138555110105300),(836,16577781874),(838,15436898419),(842,100067102228534),(849,67103316034431699526033555),(857,8191340768109532520602),(859,609134509523300706304889806998),(860,9664602128),(866,1058448728514551943),(876,13651153631026661179442),(879,14499591230488700059682),(882,15089887040847405711394),(883,3449143),(884,3514655),(885,3547451),(888,3481873),(892,15436562490),(893,3514649),(894,3547417),(895,1058470169796780186),(897,1917073),(898,3383583),(901,9150593972441799458873),(902,3547423),(903,277331515939561726010775109666),(906,14899667058),(911,8191178623677325320289),(912,26599578080260235488075790),(916,36574286156372784414244886),(917,37781108803955435071840270),(918,1017928977057505394),(920,3547447),(921,3383611),(922,3416379),(925,14020088512500852293692),(926,15503515783),(932,3547457),(934,217903744039531901117022855194),(935,132506252378321),(937,15436283928),(940,80273610948638),(943,76473708734155476956676211),(944,2398328948755641090062),(945,3383631),(946,139103657795805),(947,3187027),(950,3383639),(953,3514711),(955,66496823744058005826723980),(957,135255433986217),(958,3514715),(959,8671010148973494280327),(960,69823841746828046554751146),(962,123709622419609),(964,986391134141218973),(965,76171477279255118197964914),(966,3514721),(967,10469826588),(969,1080944184179867760),(970,47153494062834282639138847),(972,15503941847),(973,1116972981198831736),(976,9076843046387410395305),(979,132504037482560),(980,1499200),(983,3383667),(984,3416435),(986,36574286156377732552253472),(991,76171514222283411877986419),(993,76171514199764863985320051),(995,287236849089221411937397956634),(1003,819734300642762767),(1005,8892389116448727556210),(1010,97024930938033243708383254),(1017,123709487775768),(1020,136903762043084),(1024,1013431426623348850),(1030,15436316700),(1035,5276061569845184159766),(1040,1139543212648243404),(1048,8458373909005213131386417303740447),(1049,1108012517094187177),(1050,11806479192865622130720),(1056,1116971880478400527),(1057,9335137998015416770772),(1059,74357276834540539056701554),(1060,14832836817),(1064,16980123835),(1068,12013895848),(1075,15503966322),(1078,136903761952921),(1082,1013393482733314071),(1085,9335174027361318928498),(1088,819735405792378934),(1089,986391134678147211),(1091,864771402066083904),(1095,139103053611165),(1097,614076294640027436117242904608),(1099,12953444487),(1101,8892344075504718643412),(1103,12953444494),(1107,128657894408225),(1112,1035951072483262497),(1114,1008911881391579166),(1117,1753174),(1119,4482917660280064795871778228568211),(1120,16711925874),(1122,1116995523670302840),(1123,1121528813870252205),(1125,9150643509288452178040),(1127,123155772473377),(1138,869296444452053131),(1140,131954281512993),(1145,9150593984536695742522),(1148,1013431972486389905),(1152,1139540463198052466),(1157,11745239182),(1162,11544125608),(1165,9335169523761758765171),(1170,9335137998014946959561),(1172,9298276028464292495474),(1186,106690950599804599530684447),(1191,123709890977992),(1202,123709890822301),(1204,132502896574606),(1208,96218811531406),(1215,9076779986643154436210),(1219,8523400165387574386835),(1220,69823657419017042332819571),(1221,8670983144970533838963),(1225,1013430323420307610),(1228,69823804974938738677637293),(1230,1966314),(1232,9150638961153368858711),(1234,1401000),(1235,6899902034917157068915),(1239,8523413677836462268531),(1242,11544101031),(1243,842273745968218226),(1244,2629919),(1245,2398346975798534291481),(1246,11437814554856864014358),(1249,10551947470165694996502),(1250,238048629948448),(1251,157784281120800),(1252,9335110967619747274927),(1253,3449209),(1254,3088705),(1255,596758433233301089616807788576),(1256,1058448728514699406),(1258,16174702767),(1259,26599578134303431016497166),(1260,1013409982253522998),(1261,36574286124865180886564896),(1263,1878069771875745852),(1265,4464580488031405129753),(1269,8117553796212875288733),(1270,869296444452053127),(1271,1445724207648178236),(1272,76473708689116180872634483),(1273,309521584070549424160954171448),(1274,1058448728514674830),(1275,594282250333222840224126910603),(1277,8855419025868775497821),(1278,86441553801713007995387935),(1279,8855301932278463569979),(1280,1013431426622922866),(1281,132506185105441),(1282,10551947470165694996494),(1283,123158188392481),(1285,11437526296992653131814),(1289,11745239179),(1290,309514328670813196232205615135),(1291,8154325639884241059904),(1293,421991013631357837808608328449515005075487),(1295,12953444382),(1296,1139539913308070061),(1298,1139543212648317130),(1300,2398346963154150539278),(1301,309521584070576447957808676896),(1302,15503966423),(1303,842273747243294867),(1305,1445708812874547232),(1308,4612172457769041354784),(1309,1139547609419415666),(1310,4990044759108075033841701747089430),(1312,9298240006262598221958),(1313,12483174458),(1314,2580767),(1316,309521584070553915114385768480),(1321,1008926176184057889),(1322,1855549571292463129),(1323,12617969311018599497743),(1324,309521584070549423609117614102),(1325,16913350780),(1326,284752808613717738307371589657),(1327,1884239),(1329,3449175),(1331,26599578080260235488083990),(1334,1040432131183337622),(1336,9150593984536427307062),(1338,3416445),(1340,1040455772025577647),(1341,1966110),(1343,16107700288),(1344,16107651130),(1345,846779546498056307),(1346,9003029044094077157490),(1349,113643639274792352479641625),(1353,132503634583610),(1355,3416411),(1357,12765664863547799822362),(1358,74355800923858062693179507),(1359,74356723270068946821365875),(1364,1040432130981970062),(1365,1884190),(1366,1916958),(1368,67103352950441143818174599),(1369,9335169526510873321587),(1370,842273747041992818),(1372,2398328948755641057294),(1373,16712015902),(1376,15436611648),(1377,15436791894),(1378,8265145765399077544083),(1379,11806461178467179749408),(1384,123158188490785),(1385,6899902032168378056819),(1387,9334894774494520754291),(1390,574471886302310373981977960519),(1391,37783211921949166198521888),(1392,16711999710),(1396,65289669010057027776749704),(1397,1000285777286429109445917474850),(1399,10588976090494949449784),(1400,1135043453391888414),(1403,455612715245090992391564951686),(1405,9150639008432972570679),(1406,80273879416966),(1409,8080281956762583310425),(1410,135797739798606),(1411,299616249482075199291347124249),(1413,129207784136843),(1415,1441218405574565920),(1417,1139543212648317098),(1420,1139544862318485724),(1421,1116998272918429726),(1427,11585073225236054728730),(1430,10551929453568162258958),(1431,131947905556497),(1433,1400667868462891030),(1434,1693481561116835896),(1445,105565801365660),(1450,9187564038826791084185),(1456,74357424232830200660017286),(1461,1013431976446238880),(1464,1013431976714641568),(1467,6346436645264831029279),(1468,3579082729848245288992),(1474,1139544861244612796),(1479,10551929440923711389721),(1482,309504657042854804172140847118),(1483,2028466290842674116885172300431366),(1484,1108012515953549478),(1486,8634076146574324023500),(1487,16926990841650492131688462),(1489,36574286084320138514333728),(1491,29319698144468883111936022),(1495,1040432681274695830),(1497,29319698112917294823981078),(1498,29319698112917294823981070),(1503,175934276116540),(1514,16926990841650492131721238),(1515,102266125484090),(1516,26599578080272879938953242),(1519,1085494518957400233),(1520,12987052816778052313120),(1523,1116998272919207993),(1527,1581201),(1528,16644964472),(1530,10551929453568162258970),(1531,74357424408491479600349384),(1532,4612122915974116999197),(1536,9335151511563212128465),(1541,1013431976714698841),(1542,135252212523158),(1543,8523395679932774531207),(1544,788210208669253766),(1547,16108044367),(1549,9076798002144061022343),(1552,11806461196059701379097),(1554,9076843046387410714824),(1555,626472017708697830293858042057),(1556,16174612558),(1558,9298244509318174744777),(1559,96718677800160054364004384),(1562,136352395288696),(1566,9187514500331140169928),(1567,11437373169657520209951),(1571,36573843362462369485094944),(1575,9150666051479267958950),(1585,8043627195683057139855),(1587,12987052816778589241376),(1590,15503646887),(1593,36574175444400737622622240),(1594,596758433233301074223644999712),(1598,1022419930287661190),(1600,106390084357094681826557981),(1601,846853145309220565352855535686),(1605,1292599617871151129),(1608,1121531563320475817),(1611,309521584070549423607439925273),(1612,981890282352754721),(1614,103366643630131),(1619,32040223802813787805122570),(1621,1139534415481405600),(1624,1080949679992610849),(1627,15503966391),(1631,1441220604597854240),(1632,1121523315305160857),(1637,127558852821175),(1643,9150449853955188408377),(1645,1117015867252736089),(1647,1134986279256711183),(1650,9076843046387410739414),(1654,3579060207452397232153),(1657,27808651527885493341773846),(1659,1085494518957662409),(1661,129205166981262),(1666,12618090910408166268950),(1668,309521584070535900715876286496),(1670,284753715345052483775252078606),(1676,2332704912893443004169322554933273),(1678,8855419042361449373723),(1681,16711925943),(1682,8264916056526427529247),(1683,123158187851809),(1687,116009685147786),(1688,15704965174),(1689,15772115115),(1691,1053965470992777249),(1692,9076811512392046551190),(1694,1116992773347090489),(1695,1058448728716075162),(1699,16107962464),(1701,12987070831177165439005),(1703,1116998272918601785),(1704,15436529718),(1705,12617969311018801094687),(1706,968374537145409671),(1707,131953609793590),(1711,26296202859679909463449614),(1714,1121528813870317752),(1718,1974417),(1722,9076622340865188372615),(1725,9076838540038198575238),(1730,65289410570967669760229511),(1732,1139539913509036205),(1739,1134986279256858705),(1740,12617964804669589348383),(1743,8670987648018593210506),(1744,1058470170803527855),(1752,16174669854),(1753,27506087995559712257204238),(1754,1085496717980590253),(1755,8670969634721742692491),(1756,1062978719844090065),(1757,65289410557456870878118033),(1758,129207247405224),(1759,1974302),(1761,1121523865061089449),(1762,1139544862318485692),(1763,36574286205931623916429337),(1766,131955691233424),(1767,126459005214798),(1771,37389040611228483354066910387989774470),(1774,869298643206905886),(1778,8892344075503443116185),(1779,34760233285634986286137366),(1781,896308694488260742),(1785,702640713217220636),(1787,1384593),(1792,6863017558367844614290),(1794,12802603403636021887036),(1797,114852565094406981922807837),(1799,12618117929806504124441),(1800,226503757856800),(1802,136350985945208),(1804,981870491076845706),(1805,85221816000646),(1807,170978420654112),(1811,15235121320),(1812,74962256293718160435437736),(1815,9150566931049000927325),(1824,2398324455051618361358),(1827,26297162157928485549760526),(1830,35063091916325800731099158),(1832,123158188458017),(1834,1040432681274720431),(1838,26296202859679909463449626),(1839,127001244287006),(1840,8302034751046783672473),(1841,1058467422225785007),(1842,11437499272096421175318),(1843,15235227820),(1845,8855446079355061403737),(1846,94569275523096),(1847,128654404550762),(1848,8228072111824878903446),(1851,12618009843414642122777),(1853,11544100942),(1856,1974465),(1859,1135030266232520905),(1860,15705260122),(1862,963853886832238615),(1863,123156846411872),(1868,94569275457552),(1870,126455381295206),(1880,15705227350),(1881,131954280882240),(1884,65289927079803932852248712),(1885,9076635854963142344819),(1887,16107913306),(1889,8523413698179507732623),(1892,9187586568371209437337),(1894,132505513877590),(1895,1085496717511073962),(1902,14362730582),(1905,1013430877135978650),(1917,1058470169796796589),(1921,15772237997),(1925,129204227268747),(1927,16644915320),(1929,9150404801458388541468),(1932,15705047104),(1933,13651113095329869389874),(1937,74357461319992923869536390),(1939,11409866894),(1941,1540340479806816278),(1944,12986944725439192760335),(1946,3579060206902842753046),(1948,864787345454268480),(1949,12987052816778924843040),(1950,9187527987483609186358),(1954,104576695600647841765384221),(1958,1121531561642565801),(1959,128653061644312),(1965,1917101),(1974,119859250315291),(1981,9187564044325288198234),(1983,206716307021912),(1989,119857237680263),(1993,66498483964537087903039633),(1994,9187564038827596390553),(1996,986374640459890766),(1998,9866182799),(1999,9150666030035837517881),(2000,136355548954703),(2001,1116992768381034553),(2006,23878683266337681841504273),(2010,1135026959375114318),(2012,111834013960417611940257874),(2013,67103131445364080509722713),(2021,1008902535140999201),(2024,132502896607310),(2028,1116976276981882958),(2030,1116976274834137118),(2034,1134992874514653262),(2040,284753715345052498618726211606),(2054,8043618171438351753274),(2066,1581225),(2067,842273747645841542),(2068,1966310),(2070,9298167937122211668057),(2072,138554572243023),(2073,15436873824),(2074,16913318012),(2075,15235293359),(2076,1035907084434268175),(2077,105562780581921),(2078,15705309280),(2079,9150233644879191466009),(2082,1581229),(2089,9150666047630171045977),(2090,1884353),(2091,12987016787981636984849),(2094,131956428505167),(2098,1058470171944280203),(2099,132506386292908),(2101,16175095983),(2102,9335052420824926757018),(2107,15436824666),(2108,1974441)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2452350 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8d406b82710161 0x188c0c98035023a 0xc34222846d0916 0x10fc01a40d78a9a) (w 0x3541858a288293 0x4740f8807d00ca 0xd40f480bd13ea 0x524814899d051e)) (q (w 0x11b424582d31212 0x35c2a6830d088a 0x1cec32f894882ff 0x1d043f88a7504aa) (w 0x251c7d18ac70472 0x24220f8c30b11ae 0xc9c4a181f108c6 0x874541899d006a))) (q (q (w 0x152c030899d006a 0x10f4222846d0916 0x10fc06b817f0a9a 0xb7475f40d7806a) (w 0x35e2a680d702ff 0x2c410e83231505 0x5244ce843b13f6 0x152c0308623006a)) (q (w 0x1534222846d0916 0x47405e414981ae 0x267410e80651506 0xd47e880352052) (w 0x20fc19186cf0482 0x5fc28381491f6a 0x11b424580d709fe 0x152c2a68061088a)))) (q (q (q (w 0x4c447740bd861a 0x86c07540d7921a 0x13c50289c3010e 0x178c5bb8a1e809f) (w 0xd7a075c25304b2 0x281c693825d0c46 0x11142a5803501d6 0x33c1ad40bd817a)) (q (w 0x2064740839881d7 0x1fcc40f41498202 0x1a3c27083c683e3 0x6040f64271817a) (w 0x287c12c814903e2 0x60681f88768293 0x40a20a4c1490069 0x17bc4b28a011312))) (q (q (w 0x2f425d85750a4a 0x2dac2a3840c83db 0x12ec2ba80410af2 0x5dc0a481ed017a) (w 0x5ee0bd86b88083 0x1041f9853d14f6 0x1060bb814903da 0x375a0f8c0bd0da9)) (q (w 0x1e52002c00511ca 0xa2e05e83750d46 0xa2c4f680f3004d 0x7c43478261000a) (w 0x37940f28b6b1cc2 0x1043a7846508b2 0x12ec2ba857903da 0x1605e81770292))))) (q (q (q (q (w 0x12ec2bc88010ae9 0x5dc0a48005017a 0x8bc387400597de 0x27b401e8008804f) (w 0x3f2c57b403d81e6 0x1654008404182ee 0x145f7814901de 0xb6c6928ddc83cb)) (q (w 0x5220f6c8cf064a 0x7940028bef0082 0x44126800e8083 0x7b40b1816900ba) (w 0x5240bb804105b6 0x1760028bef119e 0x5dc02e824d0079 0x4201ec0350292))) (q (q (w 0x176467813b026e 0x4de25f80f31b09 0x10dc008833f11c9 0xe5c089838d091a) (w 0x12fc09b81e500ba 0x5dc05e85710a5a 0x145f788cf0292 0x91c45f405d807a)) (q (w 0x57c31c83f70882 0xca42488493091a 0xd4425f8e87071a 0xd209dc0bd069e) (w 0x4ec02382db0082 0x2fbc467814902ee 0x79402e803d000a 0x1062f18034807b)))) (q (q (q (w 0xf408882db1d1e 0x140a4817703ca 0xd201ecbef03e6 0xf601e8047912e) (w 0x104004800d0021 0x524467803d019a 0x16812800517de 0x2f434284c11835)) (q (w 0x1dc1f680a28023 0x241b68ae8807b 0x17603b807506b6 0x306c100869305c9) (w 0xec08c80a30022 0x3cc0028177017a 0x442bc8a068023 0x10640028177017a))) (q (q (w 0x460028177017a 0x140bb80bd0831 0x25940ad813680eb 0x33c02e40a38af6) (w 0x281c01d81190226 0x4403a80f30146 0x2b42008c00502ee 0x5dc05e80110af2)) (q (w 0xec01e4011800a 0x12ec3128ad1140e 0x46008800502ee 0xf605381590331) (w 0x14008805d9ca2 0x12ec4b285748023 0x2f40cc8a070136 0x441c9800502ee)))))) (q (q (q (q (q (w 0x39440ac80a680eb 0xee00280750076 0x269201ec0050079 0x2ac203ac24b0402) (w 0x15d4292896500d2 0x44c00380bd019e 0x5dc01e84bb01e6 0x34c2ba40698076)) (q (w 0x3cc25d811300d2 0x1c0bb80bd007a 0x104004403d8076 0xec07981190402) (w 0xf40bb80051ca2 0x106311819e8077 0xec25a83ff1a4e 0x4401e8e51140e))) (q (q (w 0x14a2008c005017a 0x564474403b82ee 0x91201ec407000a 0x26c2f780698c46) (w 0xf481d80bd0332 0x1ddc220403d800a 0x28e1aa83cb079e 0x28e05180c70881)) (q (w 0xdaa053c0bd1459 0x25da069c0050c46 0xd411380f384ba 0xf45038d270c46) (w 0xee01d803d800a 0x172089c4691239 0x5dc2794119800a 0x22c201ec119007a)))) (q (q (q (w 0xf408ccd270c52 0x31c7c9403d800a 0x334216848f06b6 0x67a063c0bd01de) (w 0x349c05e862304ba 0x259409bc035000a 0x52625f8dba8277 0x349c01a825d01a5)) (q (w 0x52409d80c70976 0x1a3c077800502ee 0x3ae2066c0cd007a 0x12ec08a8d391bd6) (w 0x140bb80cd140e 0x3bc01e868f0022 0x1a3c00280ef09d2 0x89c487403d807a))) (q (q (w 0x349c05e8040819b 0x349a020c0050076 0x9a400640d38c46 0xf418e804104c6) (w 0x1401d8a070022 0x12ec09b8a06801b 0x4ca006c005001a 0x172008c6230086)) (q (w 0xd2002c005001a 0x269c01a400d93a2 0xf62a88d368077 0xf4132825f1cdd) (w 0x1ff40c48870807b 0x26844a9403d807a 0x3932020c68f0d06 0x17620b86670932))))) (q (q (q (q (w 0x3be03e889f0069 0x51c596801b053d 0x39ba08ac0e70e0a 0x4de01a824d04a6) (w 0x4ee1f3878d0559 0xab41ec83dd0e41 0x41e47374149928a 0xf4639899f0742)) (q (w 0x196a01ec137122e 0x1b4c69f88591066 0x4f464e41378dfe 0x2fe4478883f002e) (w 0x135c44582bb0caa 0x36c2a48939030a 0x176a0adc0bd126a 0xb44039863b0482))) (q (q (w 0x4946168c2482bf 0xfc05e86d303ae 0x5a613c829e82c7 0x153a0c2c297204d) (w 0x63c28e4189817a 0x1b943c182c7106a 0x1cfc10a81a30586 0x270c6798705076a)) (q (w 0xa820c7c0db07ae 0x18a4735803503a6 0x2f466d84150c46 0xf5c1ef840a8347) (w 0x25ac4a3841b0262 0x7b605e88ba83cb 0x251c311826f1351 0x188c137882683e3)))) (q (q (q (w 0x7b40f884a91032 0x231c6de41f18346 0x34742a186f91922 0x2e3a113c6d30262) (w 0x36c31182270746 0x8a40b642278836 0x23c4484818f1922 0x89c49d888b05a2)) (q (w 0x1cc2a886d30836 0x231c4b1418f8a92 0x3a2464886291b7a 0x1b4c0c78ebf126e) (w 0x63e16980730a92 0x10244328dc30219 0x944045410d9576 0x373a123c623006a))) (q (q (w 0x57c2e3824b8d1a 0x7fc0b6824705a2 0x152424b810d031e 0x127425381f10346) (w 0x171c37c410d83da 0x175a0c7c1311a3a 0x1c1c1ef81ff952e 0x106c0c78b8f0816)) (q (w 0x3dec75f425f8c46 0x188c3148f3d04be 0x102c2d1805a84bf 0x171c20d8279127e) (w 0xb4449b88f111ae 0x19cc2f0825f1eda 0x89c0bf425f8a92 0x1cc2a4825f02be))))))) (q (q (q (q (q (q (w 0x2aac64883b6844f 0x97e3698a7b0812 0x171c6de8207046d 0xfc2a486730b9e) (w 0xb8c1268e26840f 0x81c3588c250402 0xd417f82a90836 0x2f4369862306ee)) (q (w 0x4342a4825f044e 0x68c01f81f103da 0x92c0b6410d892e 0xb440af8c910b8e) (w 0x15240f886d3021a 0x208a086c4970346 0x18a4413803503a6 0x7c408688190c46))) (q (q (w 0x188c6b689a8821b 0x6062548181128e 0x346437c87c311fd 0x2720c7c4ff031e) (w 0x1f0c48c409d8c5a 0x98475f41f19582 0x63c18c8a82840f 0x17c08d816d040e)) (q (w 0x60c0f882d31e9a 0x4140c087bf04be 0x22ec01f85490da6 0x4340bb857b017a) (w 0x68c04e849700e6 0x209c1378818820b 0x4160d1809d020a 0x436787803307f1)))) (q (q (q (w 0x7e401a825112fd 0x2f42a480c30da6 0xd2082c1050346 0x474465406580ca) (w 0x218208dcb8f006a 0x34220c0c90f074a 0xd4c81a418f8626 0xf3443b41a38872)) (q (w 0x29e20f8c91d128e 0xd40eb812506ba 0x31d43b6860708e6 0x6520fcc2cb14aa) (w 0x1b34293852f07fe 0x198c3a48c210616 0xf9c15689db0f22 0x23c2103c2cb03f2))) (q (q (w 0x3424189885f079a 0x81e165820706d2 0x139405b88590609 0xc2c33c86cd1b8a) (w 0x1e4433187491842 0x7e41f382ad13b6 0xb4c0f882070596 0x81e121836883f3)) (q (w 0xb4c0f882cb03f2 0x7e406d8dbe83f3 0x2f41658c7302c2 0x4140f6818903e2) (w 0x16fc56e41f985a6 0x1dd43e584730d42 0xb2c01a81e9138a 0x25e449c903301b6))))) (q (q (q (q (w 0x7b43d481f910d6 0x51c52a41f9820a 0x35c58342279cca 0x5244a340d7921a) (w 0x2f9a11bc8eb10ee 0x22ec11b82c10bb2 0x92e08280bd03f2 0xf3446b822711e1)) (q (w 0x89e05e82f91176 0x986468814911e1 0x9960658e8111a5 0x7415680f70ab9) (w 0x2e7c09686fb0f1a 0x36449d888b0e5e 0x52452e8e6504f2 0xbe4113826104ca))) (q (q (w 0x2f40fc88bb046e 0x1d1a07bc24b020a 0x181c5878c750276 0x4ec05b8e7a8277) (w 0xc2c0ad42278742 0x235c11383691a12 0x8dc63983cd02c2 0x2f40fc88bb0312)) (q (w 0x5a0adc24b020a 0x7ec0a5830104ea 0x524445890910a2 0x3dc175815b04ca) (w 0x2f40fc88bb020a 0x5e125818909ae 0x218207bc13b040d 0x2ab401a80f704b6)))) (q (q (q (w 0x92c00b885d14f6 0x62445d8105046e 0x2e7a00bc1f9017a 0x3de52e827907c6) (w 0x1cfc545833d08dd 0xeac38487051396 0xb0401a80f711ee 0x25e446e903d1272)) (q (w 0x22ec17c801710d6 0x6bc05e810503f2 0x4ee2ff8602802f 0x1152030c01700c1) (w 0x68c37c415b8596 0x2f7c12889288347 0x7c44ac41af8b06 0x112422585f283e3))) (q (q (w 0x740c6876b084e 0x4b40948e0f08e6 0x29545c781730eda 0x56c44588f11916) (w 0xb2c0f680db079a 0x135c3d484d903e2 0x5c08280bd00c2 0x56c43541f185a6)) (q (w 0x272c59a849a83f3 0x270c533870906ba 0x253443580db0262 0x243c4bc82cb017a) (w 0x299a0fdc95d05a6 0x36c09889c315de 0x2f44a6897310d6 0x81c0fd903c840f)))))) (q (q (q (q (q (w 0xb2c00b810511ee 0x2574169890f12f2 0x253400b81f903e2 0x7c44878979017a) (w 0x5e40d741f985a6 0x40cc3118977006a 0x7c40fc903d1272 0x6be1698e51002e)) (q (w 0x12120f8c5831479 0x16944f141f98b06 0x541ed41fb8b3a 0x1e1c085829d0aba) (w 0x1db409686fd0e62 0x39dc5ec8ced0eea 0x42e36981f0802b 0x7c619e89b90755))) (q (q (w 0x95c2c18db50d29 0x32c314803511c6 0x24fa103cd3111ae 0xb041ae810b03f6) (w 0x4c0a6855c8217 0x1c3437e8787020e 0x1c8400a87750eda 0x4e1608e7717b2)) (q (w 0x42c05b8c291339 0x52449d888b0026 0x41426c8237040e 0xbe426b88bb002e) (w 0x4e0d780bd00c2 0xd412b8db51d1d 0x40cc311858312ee 0x5c0098939207a)))) (q (q (q (w 0xd200ac1010027 0x66c19986230152 0x4c00a89391ca2 0x270c08d89028027) (w 0x21dc3ba80db0e1a 0x218200ac96b08be 0x1ea45f3401781ae 0x23b464b883680c3)) (q (w 0x35e13388db10ba 0x25b2030c2cb00c1 0x1dd43e58d051516 0x41e52c88f48203) (w 0x5c19c84c90626 0x1d2419e87a8802f 0x5401f80610202 0x414009854903da))) (q (q (w 0x90a085c2d3017a 0x36c43c88611fba 0x5406b82d30216 0x7b401f8549017a) (w 0x3db2085c1050026 0x2e3c0b9876d14ae 0x13646458a5502b6 0x4146a882d31582)) (q (w 0x136208dc5490066 0xcc1fc811b01b6 0x4c0f685490216 0xcf41d588608217) (w 0x5e16080dd002e 0x302083c1070991 0x399400b810704b6 0x4043a4870d0e62))))) (q (q (q (q (w 0x5404e80350582 0x37401f8549017a 0x41400981ed0216 0xeac0378f6c802b) (w 0xd45c781730eda 0x37426c8c8b14aa 0x3a0406140178a92 0xfe400b8ac100df)) (q (w 0x7b408580150066 0x26a200ac0130a92 0x44c04e803504b6 0x60c43c40178026) (w 0x18452c40c1923e 0x1ebc7dc8a788203 0x41e3e0835d006a 0x36c54589f310de))) (q (q (w 0x30408080d50206 0x78c142841b0c52 0x22ec01f810505a6 0x5c0098549017a) (w 0x78c08080c08207 0x5c45d803f0a92 0x4c05e810305f2 0x82c6e38ebe8183)) (q (w 0x17c01a80c104b6 0xfc2a480170206 0x5e05e88bb0026 0xcc03781ef0509) (w 0x4c2a48015002e 0x5e05e8eb0802b 0x3c3c744810114b5 0x40606d8aac8183)))) (q (q (q (w 0xb0452c40c18182 0xbe406b8e8914b6 0x2f478780c105a6 0x5400b803f0a92) (w 0x152408640c18026 0x150a06bc0c10026 0x296c78c81cf095e 0xa47448aad016e)) (q (w 0x40e0a78549007e 0x51c2a1811d1435 0x295401a84af068a 0x296c26c8f191916) (w 0x40c13380c31d12 0x1b4c01f854900c2 0x3040a7801701ae 0x3c62030c0150026))) (q (q (w 0x30403084d90306 0x5400b8101002a 0x3042a4806e802b 0xd2009c013002a) (w 0x395469e4015953a 0x1b6434f82750566 0x1db401a87b10f82 0x106c68286650ede)) (q (w 0x20ac31488230066 0x41c34f4017903a 0x208c24382b313e6 0x41420d86290cca) (w 0x20b405e881b1056 0xcc15340618026 0x5c06a82f900c2 0x62401f882d1032)))))))) (q (q (q (q (q (q (q (w 0x2f440d8105103a 0x1f7200bc013102a 0xa8c01a848904ba 0x206c0828623104e) (w 0x4c0ce881f017a 0x2514798817280c3 0x10ac238406f8546 0x3064e586e714c6)) (q (w 0x152440c80611011 0x5e0098815002e 0xbe406a848714bd 0x1860098819017a) (w 0x1b4c0308c0d05d1 0x2f400b82f901aa 0x2747408826802f 0x4c00b80bd0a9e))) (q (q (w 0x204474082aa80c3 0x66a06bc80905a6 0x152440f80d704d6 0x41400980bd1036) (w 0x4c1cc801700c2 0x4c7a780131032 0x35ea009c0131032 0xbb41ad401798da)) (q (w 0x1044424839a80c3 0x231c6b28195036a 0x35e2a4801304c6 0x173c2c18ce50445) (w 0x52080c0bd0da6 0x5b400ac6d305ae 0x3fc405841038026 0x4c08282ff118e)))) (q (q (q (w 0x4946da9028820f 0x27401a81070d1a 0x36c081818900e6 0x30a081c0bd1176) (w 0x8844bf81890742 0x2f43698103020f 0x1d2415d833c8207 0x3fc43ba88d111de)) (q (w 0x3992085c0db1a0a 0x23d415d810d9c3e 0x36c085890d11b6 0x44e20989d68217) (w 0x22ec081810b020d 0x40e08280bd0da6 0x3f605e8a2f01f9 0x3a405e84010491))) (q (q (w 0x5b2074c013007e 0x2d82074c0e90cb6 0xb440c28251118e 0xa4074824701fa) (w 0x1b4c0c48073007e 0x2672074c1030026 0x25c207ec67302c6 0x343403e89d1047a)) (q (w 0x41410e82ff1506 0x2f407488bb0206 0xd4009818901fa 0x3a605e86d3020e) (w 0x4a4597801d0111 0x39742178a5d025a 0x242449c8e410576 0x2a0431182791116))))) (q (q (q (q (w 0x40e45d81610196 0x3aec159881700e9 0x41e36987a903d2 0x95c1db82e301ad) (w 0x4c08281070206 0x22ec06d80e90a92 0xeda06bc035017a 0x80c15240db84a2)) (q (w 0xaec0f8410383d2 0x24d4484810311ae 0x5844ce8623043a 0x152400980bd03a6) (w 0x35e01a80e901ae 0x9b446b80151cf5 0x19241b48dcf0df2 0x494009868d0846))) (q (q (w 0x2b0c2a49033079a 0x35c8148ac1017a 0x13c46d0401581d2 0x49401a8015026e) (w 0x5607480d70d1a 0xe7c3308061006d 0x17dc1d484ed059a 0x1a5c36981010b06)) (q (w 0x36a01bc54909ae 0xdc030c99d016e 0x5407480350026 0x94432d8e7a802b) (w 0xf3406bc0352052 0x5456190331582 0xc3405e80e90a92 0x29ea074ce51002b)))) (q (q (q (w 0x3f412f8abb009a 0xd479c81831cbe 0x2740cc82850c4e 0x13600a801301d2) (w 0x13455581831581 0xedc2284015802a 0x4094822804d9cf6 0x2da009c0150026)) (q (w 0x4c82a40e98202 0x9447364013802a 0xe64009803504ae 0x6fa009c0131032) (w 0x27d409f814103d6 0x1f5a00ac8c51196 0x1660b980bf00b2 0x2fe0ed810f0e31))) (q (q (w 0x188c47f825117ad 0x40601a88f106fa 0x24d43118ecd20a5 0x52081c035017a) (w 0x40c00ac4030942 0x2f476e4103806a 0x95c1288456820b 0x188c15180b102e6)) (q (w 0x41e12083208163 0x1dec1f8835d174d 0xd43698e7b04ae 0x3f94143851a8217) (w 0x41c105878906d2 0x42c0e882510422 0x41408187a90162 0x2f42a78101006a)))))) (q (q (q (q (q (w 0x2344c381328163 0x242c509824f04ba 0x4745da408d8026 0x275411a807d07e2) (w 0x2ebc536833500ea 0x40c04680b101aa 0x7a405e854f0202 0x23a046c013006a)) (q (w 0x1d4120824f0562 0x35ec0eb8ebb1c4e 0x1b4c175837d0b02 0x2c60f48013017a) (w 0x25dc76189d50f01 0x23dc31189f5043a 0x2c40468939207a 0x2f42a7803503d2))) (q (q (w 0x95c1288694811b 0x40604680350196 0x23cc478806f11dd 0x4742d4410381ce) (w 0xce40b782570616 0x7543a187091286 0x1bc4a38d4f0182 0x41605e88bb01ce)) (q (w 0x319c53183d908e5 0x3c6402c89450e12 0x54082891d1212 0x404073854f006a) (w 0x41605e808d1176 0x1cfc1c38cbf06d1 0x2cb41de870509fe 0x26a407388411006)))) (q (q (q (w 0x97425089470c46 0x24744a386231352 0x40c2a780350942 0x40405e88bb020a) (w 0x3043a1833c820b 0x39c03789471a9e 0xc5463340c19176 0x24744848107928a)) (q (w 0x40407381050182 0x41605e808d1176 0x2f445d89c700b1 0x46e39f8b0e80b3) (w 0x16447b8e65028e 0x25e4487870b207a 0x22ec08080e7020a 0x23605e8035011a))) (q (q (w 0xb640f482a51d75 0x23fa080c0130da6 0x416478862303a6 0x2a0a099c1d311cd) (w 0x330410e804d047a 0x74c60b41378026 0x1820a6c1370293 0x104c4f54137826e)) (q (w 0x1e1c6a58471107e 0x1c24382836914c6 0xeac4e48e630752 0x75c319899c829f) (w 0x1bc436814f02b7 0x4dc24b84cf0072 0x58605e88bb0026 0x53601c814d11ad))))) (q (q (q (q (w 0xaac436821d1d9d 0x58424b89091e32 0x4140a680e7026e 0x4c05e81011176) (w 0x153c05880348203 0x13c40e540b1817a 0x13433e80cf1e06 0xacc15a82b90d5e)) (q (w 0x213c14183690caa 0x1b4c0e98919052a 0x4c660862305d6 0x9e405e88bb01ce) (w 0x127c09981490202 0x188c05e88bb092e 0xfbc79c87ec819f 0x39c03789450ac2))) (q (q (w 0x22ec31180cf0266 0x3ac0b3406f817a 0x13c41d484e30552 0x8f411f8f031442) (w 0x4c660804d809a 0xa5441f849700c2 0x2f445d80e704f2 0x2ecc2758592819f)) (q (w 0xa54026883e81d7 0x2f445d80e704f2 0x13603080131982 0xd412e860b0215) (w 0x21b41d480bd1176 0x45411940618026 0x9e465f80630e7e 0xda402e82150626)))) (q (q (q (w 0xfd403b83d50c1a 0x250c07583e707e2 0x222c49d83a900c2 0x20fc2678571019e) (w 0x22ec0738279052a 0x153c026886d0766 0x56c0098035017a 0x242446b804d099e)) (q (w 0xd408080b100de 0x23405e854f0026 0x188c0e98976809b 0xd4046804d1272) (w 0x1346d88a7a809b 0xb545eb404d806a 0x17600986d31d76 0x38a2030c12103f9))) (q (q (w 0x1d2465f406f935e 0xd40c580a880ef 0x1345038d270c46 0xd4693862301e6) (w 0x132046c04d140e 0x13601a808d116a 0x1765eb81dd00b9 0xcd4112808f13e9)) (q (w 0x4c02e821d0686 0x3e74569405da0ca 0x8746d084f102ca 0x1a3402e868d0df2) (w 0x25a40768e7080bb 0x160404780131822 0x23683280130da6 0xfe425080c11aa1))))))) (q (q (q (q (q (q (w 0x174175808d1582 0x2f42a7825103da 0x40a401a804d0d1a 0x1760269033009a) (w 0x172046c0e702d1 0x134814803504ba 0x18a45aa8e9c80bb 0x2d5473d40a98026)) (q (w 0x36d421180a90026 0x2f42a7803500ba 0x134814804d0d1a 0x1740268aaa80bb) (w 0x2a60738ff080bb 0x17602e804d0249 0x40cc02e804d0365 0x1b4c00b404d809a))) (q (q (w 0x5e0eb8029017a 0x99c46d8f45106d 0xaa44b2857a80bb 0xfc0398013099a) (w 0x252416f80348163 0x132067c04d007e 0x3ce01a80eb8c22 0x7a45548f0b13ed)) (q (w 0x4401a821f0092 0x27401480f305a2 0x39c0304049809a 0x18647588531c5e) (w 0xcac02e83e31b31 0x1edc38687730efa 0x18433286410f72 0x4740ff405d8836)))) (q (q (q (w 0x391c465870707be 0x200c42089030912 0x3ce07380350836 0x1dcc59683e308e9) (w 0x4063dc87b70e1a 0x85c07986650c82 0x17412e826701ce 0x106c02685490afa)) (q (w 0xd402480cf03da 0x2e4054883681e7 0x2e6285850d201a 0x1e5c05c8e051535) (w 0x19c29d858b037a 0x17620d806100ba 0x18607381e51205 0x1faa033c0e70201))) (q (q (w 0x335c12e80b99f5a 0x184033842511de 0xc9c02e826701ce 0x1342a4803f01e6) (w 0x17842cd81ed0836 0x74c01a8049019e 0x14cc1c54067806a 0x224c10c8497050e)) (q (w 0x50c4a389cf06ae 0x16fc2e380e71a9e 0x19c484815f11ae 0x13401f80730026) (w 0x19e02481ed0836 0x24642a480590189 0x27447380e7006a 0x2c202cc1ed009a))))) (q (q (q (q (w 0x1647cf8151034a 0x4c02480671232 0x13404e803f0a92 0x1b4c0148f228093) (w 0x18d44e74059817a 0x199402c8d31057a 0x2674787803502c6 0x75c07e8a5b1e32)) (q (w 0x13401f80730092 0x11ec13388368093 0x36f2033c313094a 0x40a401a82510cb6) (w 0x1342a48049024a 0x1342a4817e8093 0x10c401a40498092 0xfc48f89ab030e))) (q (q (w 0x41ac02c4073813a 0x93c1b989f680b3 0xb44122808b0022 0x12404e81e900b2) (w 0x5c01a804d0052 0x9743fd4011809a 0x18a412e903a802f 0x40a401a8187002e)) (q (w 0x4602480111582 0x1f1a005c00b098d 0x347447f80178626 0x32c4058820b0016) (w 0x3ac02182451232 0x7b404e803f0a92 0x1cc008805f02ee 0x16f2005c04d0092)))) (q (q (q (w 0x1f040ec876d1e56 0xaf42df869d0e52 0x267478781630cca 0x75c07e8a5b1e32) (w 0xfc36980350016 0x4402f80e7009a 0x2e0f6841b0092 0xfe437389bd1d91)) (q (w 0x2c9c33186650e6e 0x1be409883130f8e 0x40d45608035064e 0x1b4c005868d024a) (w 0x13401f85490026 0x124008805f01ce 0x35b475f400b83da 0x1524024800b00f2))) (q (q (w 0x2e02685ab009a 0x4600489b51af5 0x1b4c126903704a6 0xfe0058029817a) (w 0x4605e86d30021 0x2a01fc03f0069 0xfc814400b9d02 0x84059400b8016)) (q (w 0x354c14e856106f2 0x4b40a3878d08e6 0x1cfc3a385670a26 0xc4c617833700da) (w 0x93c008403f857a 0x401a800b0b06 0x42021c1890026 0x10c38140499c4e)))))) (q (q (q (q (q (w 0x37dc0c480130002 0x60c480130002 0x13c427186050cfd 0x2a141b78d890bf2) (w 0x160c2fb82131332 0x12401a800b017a 0x2e5440140438312 0x122026c90310ee)) (q (w 0x600080431eb6 0x2c01a80371eb5 0x600081890092 0x2c2c18257189d) (w 0x2dc01bc03503be 0x2c00080e90002 0xa3427686608003 0x2c3698e2710b2))) (q (q (w 0x16600584d88087 0x1ce073812711ad 0xfa045ca210311 0x183443d403f8942) (w 0x4c51d84cf10da 0x297c06b409d8016 0x10a000c0010163 0x4c045809d05c2)) (q (w 0x944021408b8312 0x4c0c480351f2a 0x13bc55a409da052 0x2c0e281c10e5a) (w 0x3b456289b68167 0xa044418d750166 0xd400580bd0da6 0x10a059c1890026)))) (q (q (q (w 0x3c642c180371df6 0x40c480350016 0xdc77d80108087 0x4601a800b0b06) (w 0x104c33189d50a11 0x1dd43e584710d3e 0x3c3c07382bd138a 0x541a680431a62)) (q (w 0x22ec0c480350016 0x400880b3017a 0x4008903d00b2 0x3a406d834c8023) (w 0x4405980350016 0x2cc0ae40118002 0x2b0200ac0110002 0xd41d586e90246))) (q (q (w 0x445d80150022 0x560088125017a 0x1f2c23880910d3d 0x7c44e285850eea) (w 0x235c6a784a101ce 0x1b4c00a8909128e 0x4445d80350016 0x16400080b3017a)) (q (w 0x27201bc0112066 0x10e01b8011092e 0x21b4372822900f5 0x15740a783630512) (w 0x298c3c3804308e6 0x1c2438282b9056a 0x22c1d581f106d2 0xdc00980350016))))) (q (q (q (q (w 0x24fc445893b1212 0x5446b80e70022 0x405988bb0312 0x13640088125017a) (w 0x600890330016 0x281c31082550091 0x408c80350002 0x401480348003)) (q (w 0x30a000c00120aa 0x2c000854908fa 0x3dfc4c64001806a 0x4600087148017) (w 0x2c9a009c001196d 0x247447589b10626 0xa62f78874802b 0x207201bc00110cd))) (q (q (w 0x243464c81830bde 0x2a7c7dd40438002 0x25e429881928093 0x12607a804880b3) (w 0xd412b83a11c29 0x22e1d08e2680f7 0xd4048d06b0909 0x104c0428db2813b)) (q (w 0x2e5c197848f0522 0x22ec24b84ad0082 0xf406a80df01c6 0xaf42808bd51cba) (w 0x2604698819304f2 0x189c04e903d113a 0x1ec3d380010262 0xf60098391006a)))) (q (q (q (w 0xaf45ea84810905 0x64c28288ed04f2 0xc4c23d40418262 0x1044bd88dd010b) (w 0x14140c940418262 0x2ce487891f013b 0x4c401e80590082 0x101201ec0130722)) (q (w 0xd401e80b784ba 0x1c14244403d8002 0x2e205ec73f0fd6 0x21d46e388bb02b2) (w 0x2e600085ef1026 0x2e441c900d0c79 0x335c04889050cca 0x23bc48188fd11a2))) (q (q (w 0x4c01e80350c4e 0x30e0488f0e8173 0x36430a85ef1049 0x30c0488d3115f6) (w 0x30e00080350c4e 0x281471783e109b9 0x20ac374877d0bde 0x26c400a826d0e72)) (q (w 0x4098891d11d6 0x1f64386804e802b 0x1740338e0b0842 0x99c43f88ed106e) (w 0x4c431382cb057a 0x20dc0578540809f 0x11ec19c887f11da 0x2f5202ec1310a76))))))))) (q (q (q (q (q (q (q (q (w 0x17413382790052 0x4c4313862d009e 0x20ea014c001002a 0x3640aa88150bde) (w 0x5401488d3123e 0x4c05c81310186 0x2dc000803d0b36 0x22ea00ac001006a)) (q (w 0x23441e388f70206 0x15aa014c0150022 0x5401a81f91eb6 0x237404e88ec807b) (w 0x2041e3902c809f 0x22ea02ec99112f6 0x2060738067878e 0x4c404084af00b9))) (q (q (w 0x16402780b3057a 0x440148131007a 0xe842b54029802a 0x5401a80290066) (w 0x560008035016e 0xe0c11982890691 0x11ec1c2844d14ea 0x2e8c56f874101c6)) (q (w 0x30bc32a83130f6a 0xaf4048896d0cca 0x257c448801311b6 0x294a014c96b11ea) (w 0xfc033403d8086 0x25b400888db0102 0xa401981f912ba 0x2434744896b007a)))) (q (q (q (w 0x54448895f11ea 0x30bc4a44015806a 0x2424478894711ae 0x251c0248fd88053) (w 0x436a40338002 0xd412e8446807b 0xfe00a88f11eda 0xcec2f3830f15d5)) (q (w 0x4c01f4043821e 0x1a6a01fc00110ce 0x18ec2df8cbf139a 0x1dc3ec40498cca) (w 0xc4c02486010d76 0x17bc1a540498cca 0x13e00082851a4e 0x51200ac015007e))) (q (q (w 0x2624063844108ba 0x40d0868f091e 0x183433d86d0807f 0x1ffc01f8625096a) (w 0x22ec0c984ff08d6 0x209c18589ff01aa 0x11ec4ce80c51cba 0x239c7cf82e701fe)) (q (w 0x188c00a8fa10262 0x10600a8fa10082 0x1d8411c807f08fd 0x2624447803f0fe2) (w 0x252424b84ad01aa 0x206418584db1176 0x7540428c7317aa 0x353c13c80d908f6))))) (q (q (q (q (w 0x24ec445894711ae 0x2a0409880411286 0x351c00080150026 0xfe00a8ebf002a) (w 0x123c2068dcd0145 0x69417e868f1312 0x35445d8381098a 0x397441389ff1356)) (q (w 0x11ec042899d018a 0x239c7cf82e701fe 0xfc0098a810262 0x3e843118001002a) (w 0x14e41e14041802a 0x136c40c89491176 0x11ec06c80851cba 0x251c46b8d4f04f2))) (q (q (w 0x4c54081310082 0x3afc000803f002a 0x540cf403f802a 0xfa020c001007e) (w 0x2efa02cc04101a6 0x9d43dc8e550e92 0x252402d86410626 0x1bc17e857d0286)) (q (w 0x187c01a82852076 0x5420d8a430c46 0x10401f80051176 0x23e440e405b80b2) (w 0x60c02d8c9900f2 0x16e0008059007e 0xbf40a180171291 0x4c431182852076)))) (q (q (q (w 0x3afc00288bb1486 0x10402c805b00be 0x27a00bc03f002a 0x27f472e87070d32) (w 0x5c53f403f8152 0x157a00ac037002a 0x246a00bc3e90a26 0x8cc144404186b2)) (q (w 0x1f8c3fb816f17c2 0x20c382878d0abe 0x1cfc3a383dd010e 0x1661898cbf1452) (w 0x2c3a02dc1bd0169 0x14bc41b8df31466 0xc2c18886cf09fe 0xfbc74c405d8c0e))) (q (q (w 0x13fc02088ba80cf 0x474033855f18ce 0x5ac14d404182e2 0x1f5c13c82bd08f6) (w 0x1be071810e80cf 0x4b4445862b11ae 0x28a40b880410156 0x1c140a3878d00ce)) (q (w 0x17419d873f0e8e 0x181c31685e10b36 0x95c1288e8f1c2a 0xd400a83910026) (w 0x1bb411680708083 0xa441788099002e 0x4b439986f10f1a 0x28a439f87450e8e)))))) (q (q (q (q (q (w 0x174c1898cbf009a 0x21044d8827907de 0x13645488eb1006 0x85404c83c10abd) (w 0x12ac11986f10f1a 0x38c3a28747095a 0x1d8455c833d012e 0x26444028d97057a)) (q (w 0x16a033c8ed115a 0x71c3b481910f2e 0x9ec0d482150356 0x2f84096850f0b1e) (w 0x5c439d86bb002e 0x1c143d78a750f1a 0x32fc39f87410e8e 0x16e03383130cca))) (q (q (w 0x337c042816b00b1 0x136026805b0fae 0x1ccc02b812900dd 0x21432a83130c56) (w 0x353c4a4873f04f2 0x222c4a3802911ae 0x5426b859b009a 0xe44009862d0bc2)) (q (w 0x29d41a4404d8082 0x1ed43a0844d070a 0x30bc3958d0915be 0x20c189866504f2) (w 0x1fd44bd88dd0e16 0x1344b789791272 0x5426b83910082 0xd841f240418026)))) (q (q (q (w 0x43c13f808707d6 0xe7432381bd0f2e 0x13fc27b84f90826 0x9ea026c0010bc2) (w 0x157c227822f07d6 0x1345bc86bd1472 0x29d43c682f1002e 0x4a439987630f5e)) (q (w 0x1d043a3811d025a 0x178465f80630e7e 0x1aca026c31304f2 0x1660008db708a6) (w 0x12b42c6818d0511 0x4b409481b901c6 0x195468487b515be 0xc4c3328085142a))) (q (q (w 0x1066b6804080b7 0x2cd42dd40639502 0x303c3478371092e 0x399461f80d51176) (w 0xd40a389cb03d6 0x36dc39f87430f26 0x12c035833d0a5e 0x239c7cf804b8002)) (q (w 0x188c7d0801505ce 0x19e03180410026 0x22ea035c2b31d75 0xce4a384a10066) (w 0x7a4019806b18e5 0xce34889471286 0xebc2978f9900b1 0x76406a883f181e))))) (q (q (q (q (w 0x1ccc14c8e65068e 0x38440008279028e 0x75463988bb092e 0xd401988d71a9e) (w 0x540338943128e 0x26aa02cc0630082 0x22844c288e7009a 0x542cd80130c46)) (q (w 0x19e02c80630082 0x224c3a0862f13bd 0xc4c01a80330052 0x19c4a181431292) (w 0x351c031804100b2 0x1e2a019c0370082 0xadc42380e50226 0x42c18689023a))) (q (q (w 0x16607386548083 0x2eca031c6071235 0x39c27e811d0e9a 0x234c05388bb0942) (w 0x243c48e80150f52 0x19e00080331212 0x3442478437110d 0x43478625074e)) (q (w 0x1284073810680d7 0x234c0c0806b1176 0x19c1d483ad0f52 0x2424487891d002a) (w 0x1045ec40678066 0x143c1ec83dd03c2 0x251479d8c67002e 0x1ea446980731e6a)))) (q (q (q (w 0x1f6c48f88bb0942 0x221400a806702f2 0x243c48e88ef1222 0x242475980331212) (w 0x1e6400a40178066 0x215408f847a8067 0x29d439d890511da 0x148c29d833b0e82)) (q (w 0x2f2020c4ff0a4a 0x23440738b0f1526 0x1e6403d88bb11e2 0x2d2a033c0150026) (w 0x1b3c22d8ee302a6 0xfec30380631632 0x3c4c02c885480d7 0x174c3f4406f906e))) (q (q (w 0xe42b984070fae 0x14ec037811f08f6 0xf8c16740398002 0x9e432a8d5f1292) (w 0x17bc4ec8be71d1a 0x104033806b0072 0x5c3cc88bb00f6 0xe60008013002a)) (q (w 0x1d7c1d68d2f1731 0xd6427c8ee30d6e 0x404985730d1e 0x19e01c8a808083) (w 0x14ec08f847b0195 0x5429285230a7a 0x11ec31189fe80df 0x3643f940719aae))))))) (q (q (q (q (q (q (w 0x11ea03cc9d9034a 0x1e403888d709b6 0x24c0208575023a 0x11ec6ab40418002) (w 0x1c629e853b023e 0x290203cc6552061 0x12ec1b8848f086e 0x1e406a88751a72)) (q (w 0x1c44ec8db7057a 0x43478015002e 0x1ed431786ba80f7 0x25243a0831314ea) (w 0x250c46b80290286 0x19c037804100f6 0xe45f88015002e 0x188c02540418026))) (q (q (w 0x2a046ab82bd04f2 0x54009803917e2 0x353c073810c8097 0x22ec540804b11ae) (w 0x12e00980390082 0x276407382bd00f1 0x1644a4406780e2 0x12c03388d71a9e)) (q (w 0x2fc402088bb1502 0xdc00b80130072 0x106326883a8073 0x154426b8525142e) (w 0x2f9c25480f68097 0x234c073891d102a 0x17bc020891e80b3 0x234c13c804b00d6)))) (q (q (q (w 0x164759800111de 0x234c01988bb01ce 0x23bc00b80150f52 0x5e01b80391212) (w 0x349c0c5905d1406 0x101c0284033802e 0xe60008177080a 0x40ea020c5250681)) (q (w 0xe64142404b80d2 0xe40c1804b0082 0x144c584df0a4a 0xdc0198015002e) (w 0x10600b80cd0067 0x147c292803914fd 0x10400a80170066 0x40f420180c0802f))) (q (q (w 0x2922019c8bb1a62 0x34c47878a5b057a 0xcc67b86750a76 0x5427f801703ae) (w 0x10600b899d0026 0xcc0eb85c91995 0x267400b81d719ee 0x5c00a80410ae2)) (q (w 0x2e72019c017114e 0x33dc000852b0256 0x1284060404183ae 0x16c52d404b9176) (w 0x9e415e804b0082 0x40f42a180131a62 0x5c00a899d1e1e 0x3c6400b88a70066))))) (q (q (q (q (w 0xce0008867002e 0xfec2308c011955 0x253a025c0010a46 0x16601c8051985a) (w 0xcc00a852300a1 0xf8c2074051802e 0x11ec05d80e70bfa 0x150c6988279057a)) (q (w 0x116c5c2830b1e1e 0x2e741d888bb0826 0x5c00a852b0082 0x402880330026) (w 0x47c325884c80b7 0x2b1c23d86650e82 0x150c6988a5b04f2 0x5c02d853b1e1e))) (q (q (w 0x1f9419c405b8026 0x2e7422d83b080cf 0x42958041170a 0x150c32a8a5a8083) (w 0x21d4033830b0082 0x16c4ec85ef17ce 0x4c00b8033002a 0x5c4ce800100a2)) (q (w 0x5c78c800110ce 0x12c02c899c8083 0x5c019804102ee 0xe44ce404b802a) (w 0x10402585c30a4a 0x5600b80150066 0x36d458982571229 0x49400a868d0776)))) (q (q (q (w 0x5437c4033802a 0x7c34982ee8073 0x5481440418002 0xa2019c0330097) (w 0x1d2445d804102ba 0x28ac3ec82bd0942 0x199401a873b15be 0x1be481a831307f2)) (q (w 0x20640788e0080a3 0x128468482b30596 0x10400388bb14be 0xd4819801f0e3e) (w 0x437c90350626 0x226402688e28083 0x282a02cc62912fa 0x1cfc13c859f028e))) (q (q (w 0xa449f88d71126 0x14421c804100b2 0xfe481986650626 0xcc00a86f9206a) (w 0x54092804b0c5a 0x10600a83f88067 0x442585ef1045 0x1b3c49283c48097)) (q (w 0x14610f86070ba2 0x116c6dc815320d9 0x2c640318573065a 0x20841c480510eca) (w 0x2c4c5128ab31b6a 0x5434686070776 0x45a028c0010066 0x14481a40598f0a)))))) (q (q (q (q (q (w 0x540924051802a 0x14600a902900a2 0x1d4a02dc9ef0671 0x4c41a440638596) (w 0x6c413d814b0462 0x15cc34e8407070a 0x15d43998a751396 0x13fc226858f077e)) (q (w 0x125c39f87410e86 0x63c41a8adf00b6 0x1784316855100c6 0x18e00083130cca) (w 0x1260008c0b0091 0xefc01881b9004d 0x1d0453a86bb0d7a 0xc4c332862d197e))) (q (q (w 0xe42f082c9058a 0x9e020801500a2 0x252018c0010bdd 0x8c40dd82770476) (w 0xbc179869d080e 0x1c1439989cb0092 0x1cfc3a184ff077e 0x20d456f805b089a)) (q (w 0x18c0188027031e 0x10433280390626 0x4940288033002a 0x9e00a9029002a) (w 0x9c019c0151581 0x179438f82ae804f 0x3e400f40418002 0x3c440c40498002)))) (q (q (q (w 0x14615982cb0082 0x17940f38075055d 0x1fc021405b81f2 0x181c61385dc8087) (w 0xf4c02d40638002 0x18e1fe806280cf 0x43b289011135 0x106024804080d3)) (q (w 0x49424290670069 0xaf40ae8d4e8093 0xd4128804880d7 0x21fc02187e88093) (w 0x39c07080e50e92 0x2ecc5da87910b22 0x31d41f38c6713b6 0x5402440438942))) (q (q (w 0x210c1ca81088093 0x181c48080690e9e 0x54024902880d3 0x18a024c015206a) (w 0x65a031c639086a 0x1284021806f823a 0xce403188bb00e6 0xd4819825d00ba)) (q (w 0x44035860700d2 0x5401c83f9024a 0x40a400080270092 0x4600a9035002a) (w 0x21642a082d51039 0x355412882b300fa 0x400f804100b6 0x20c43a080288083))))) (q (q (q (q (w 0xd418986390082 0x64c1fc81a3004e 0x10e401c90770262 0xa600886b5002a) (w 0x235c09d8051003d 0xa445d83370942 0xc4c01384390326 0x4435a803507f2)) (q (w 0xe400a90770262 0xc43c740298002 0x9f44dd88750096 0x1c74391820f0392) (w 0x14c05780c90006 0x191417a81bb015a 0x12bc39f80190e66 0x1c5403588350a82))) (q (q (w 0x41dc09880292066 0x5409283f90bc2 0xe40088313004e 0x5481480010c5a) (w 0x319c3b382be8007 0x19a43b6878d1906 0x2e8c2ce873f0e8e 0x1443f88c47106a)) (q (w 0x22ec52f893f1276 0x7c581825d00ce 0x481984d70626 0x1284037806c8033) (w 0x20d40fb88bb00e6 0xc4c819801900d6 0xe4008800307f2 0xd40008015004e)))) (q (q (q (w 0x206200cc015024a 0x13dc81c84131c1e 0x264c0188525034e 0x1b40b9811d005e) (w 0x22ec382876d00e6 0x1ac41a81f70e7e 0xc4c00a83f90e2a 0x9c00180390022)) (q (w 0x5409280010032 0xe01980152052 0xc0c580152065 0x13c314804a8023) (w 0x440c1817d2052 0x545608003002a 0x460008ae08007 0x2fda00ac0011a45))) (q (q (w 0x6600084290966 0x230200fc4bd06f5 0x6dc05f40278002 0x28b445d402983ea) (w 0x4a4014829e805f 0x10ca014c2791cca 0x105c1bc80210772 0x2c23985610aba)) (q (w 0xb4c050403393ae 0x2340fa80328073 0x272c3738a630f0e 0x2cb45cf87090e0a) (w 0x415a019c27901ce 0xa4044872f0f1a 0xa7a014c129025a 0x6e00d801d1666)))))))) (q (q (q (q (q (w 0x222c4a1802907a1 0x6c01a85510556 0x39c13c859b0066 0x30d200dc03504b6) (w 0xd401c801b0942 0xc542b0401b9176 0x2344479894501ce 0xb4c2a8801b11e2)) (q (w 0xb4c2ec401b9176 0xa4c11586de803b 0x86c096805705ee 0x840fa81db0e2e) (w 0x2c0468473036e 0x1cd44e586e714c6 0x2e7c3838709083e 0x9e40738b2d13ae))) (q (q (w 0x149417d400b81de 0x6b44f885751356 0x125c4d484a9104e 0x193441f40218002) (w 0x27c42ba89490a4a 0x251c2548819035a 0x125c6a380210c46 0xd4005825b0002)) (q (w 0x22ec00e80e704f2 0x188c74088fe8017 0x166c00d800b11e2 0x2e0008037145a) (w 0x4c413c803f00c1 0x32c0058ebf005e 0x3a04540800105a6 0x2e0008ae1006e)))) (q (q (q (w 0x329a00dc50d08ed 0x7d4149822b0bd6 0x2c9c17b844300aa 0x1bac54b81751cca) (w 0x1dbc2c5870d0e62 0xd946828de70eea 0x1445d80e7092e 0x76098805f04f2)) (q (w 0x2c6a3825903e5 0x2dc42064021806a 0x14f2014c0010aee 0xa429283f302f6) (w 0x140bb898b04b2 0x2c0108035133a 0x13fc20e8bf0805f 0xbc75f801d0aea))) (q (q (w 0x17c00288bb02ee 0x4005802105a6 0x3a04540800115c2 0x96c814800110ce) (w 0x13d2005c367006a 0x444d401d8002 0xbe00083c88043 0x732000c0010055)) (q (w 0x367c01a402b838a 0xe64e480348067 0xd201fc7a10069 0x17b401a404193aa) (w 0x12636280348087 0xd2027c77f0069 0x1445d4035918a 0x2c0018aaa800b))))) (q (q (w 0x20fc018881880a3 0x1aec31a855680a7 0x191202ac22f0bf2 0x11202dc9fd148a) (w 0x1ccc3c6873f0fa2 0x41e44d240458e72 0xd6a02fcb1300bb 0x1a143fc837b0032)) (q (w 0x83402a8ca68033 0x1562f0805705e2 0x15202bc733071d 0x206403b886d0fb2) (w 0x9e434684231276 0xad415c82b30626 0x558caa 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,72543851175597248313688179),(1,136352328269855),(2,704545),(4,11544100999),(5,1581242),(6,129205167005838),(7,11544101011),(8,2040039),(9,1892535),(10,2039991),(11,9150643533478849101855),(12,623997044324469261068536479859),(13,4612095891077415190557),(14,120960977617098),(15,76171514222288359277535347),(16,1085491220020134100),(19,2039922),(20,8855450586256713711760),(21,74962477695182187892129926),(23,1121528813467205789),(24,132506251927705),(25,1058470171877269642),(26,136351992373368),(27,1892466),(28,1139539913039519931),(29,842273196212314227),(30,246),(31,1108013067185963177),(32,1974451),(33,1135039063265132731),(34,52343403263126653600875749773700194336),(35,1581191),(36,129205166858375),(37,8892366595144202551320),(38,1440709695088790153299303173598973423823714825736932294687),(39,1058472918575620231),(40,16644882618),(41,1085491210489135128),(42,1925000745264785511203040090368823608072441368638098964502),(43,1418702606461001760),(44,68009604453651418717520008),(45,2535526531840143661293822783258655),(46,1974443),(47,139104396075234),(50,129205234262170),(69,16175095976),(77,105563586428961),(82,129205166882958),(83,1892567),(88,230),(93,299607786041985620508739362830),(101,16107618358),(125,74357424422005027328680136),(140,126458871152673),(141,1855549571292651552),(146,1917158),(151,80273610948623),(204,105563317993505),(225,98416089710726),(235,15705333875),(260,9187586568372283441361),(261,1135043461646295155),(307,123707273224246),(310,37783174906860529969782809),(312,1040451375119589511),(464,1974445),(475,1121528813869957288),(504,131956428898385),(529,1085496717980950733),(540,1135033564565086301),(572,4766935775166914181580897579687962),(578,1139543212648317146),(603,9187514500331140153544),(656,1121528813467689120),(671,1135035759427559515),(695,1135035759427330109),(802,94905288935630121780789279),(806,37781108803955435071840278),(810,309519768837001462063827255318),(815,1139535512979595432),(838,15436898419),(892,15436562490),(898,3383583),(902,3547423),(925,14020088512500852293692),(926,15503515783),(932,3547457),(940,80273610948638),(944,2398328948755641090062),(957,135255433986217),(973,1116972981198831736),(984,3416435),(1003,819734300642762767),(1030,15436316700),(1064,16980123835),(1088,819735405792378934),(1091,864771402066083904),(1117,1753174),(1140,131954281512993),(1165,9335169523761758765171),(1230,1966314),(1283,123158188392481),(1301,309521584070576447957808676896),(1312,9298240006262598221958),(1325,16913350780),(1336,9150593984536427307062),(1338,3416445),(1341,1966110),(1343,16107700288),(1345,846779546498056307),(1365,1884190),(1366,1916958),(1376,15436611648),(1379,11806461178467179749408),(1385,6899902032168378056819),(1387,9334894774494520754291),(1391,37783211921949166198521888),(1400,1135043453391888414),(1406,80273879416966),(1410,135797739798606),(1413,129207784136843),(1421,1116998272918429726),(1430,10551929453568162258958),(1530,10551929453568162258970),(1566,9187514500331140169928),(1585,8043627195683057139855),(1587,12987052816778589241376),(1598,1022419930287661190),(1600,106390084357094681826557981),(1661,129205166981262),(1688,15704965174),(1689,15772115115),(1704,15436529718),(1718,1974417),(1759,1974302),(1787,1384593),(1804,981870491076845706),(1805,85221816000646),(1811,15235121320),(1843,15235227820),(1856,1974465),(1860,15705260122),(1887,16107913306),(1927,16644915320),(1932,15705047104),(1933,13651113095329869389874),(1939,11409866894),(1989,119857237680263),(2066,1581225),(2068,1966310),(2073,15436873824),(2074,16913318012),(2082,1581229),(2107,15436824666),(2108,1974441)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2452350 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (q (w 0x154314897d0099 0x18b402b82f10372 0x22ec073826d0626 0x17c81a84230032) (w 0x2b04555868d04f2 0x14400586f92066 0x6600581192052 0x112026c00b1581)) (q (w 0x16c3228479160a 0x41dc21c90350262 0x9e402690331556 0x121402886970df2) (w 0x464814868d0032 0x37432a40198016 0x6401340458576 0x116c104401980a2))) (q (q (w 0x3ec25b8c3d0042 0x17c34284b9003e 0x18a4029401f8d1a 0x39c32640218096) (w 0x22ec02280211556 0x9e402f9035003e 0x40a4028804d0df2 0x144013868d0032)) (q (w 0x6c017880c803f 0x40d483b82790836 0x1434684850df2 0x6400f81770a42) (w 0x14401380512052 0x1400b8a7a800b 0x5c6df40198016 0x5e00c800b000a)))) (q (q (q (w 0x1600b80110009 0xc5564017933a 0x49200cc0050016 0xfc1db401b800a) (w 0x1a0c1d0800503ae 0xdc00b80190b8e 0xc404d40058036 0x14009885c802f)) (q (w 0xe028800b0006 0xc00a80051aa1 0x140088002800b 0xa002cd330007) (w 0x4fc001400b8282 0x6609e8002802b 0xa00dc1390005 0x4d4001401f8636))) (q (q (w 0x9e18180028043 0xa017c3230005 0xc7c00140318612 0xee01d8002807f) (w 0xa019c0330005 0x31f4001404599f6 0x13654180028097 0xa028c0650005)) (q (w 0xe4001400d801a 0x14e32f80028073 0xa02acad30005 0x318c001405795ae) (w 0x10e021800280b7 0xa024c0490005 0xd4001404f809e 0x17e4288002806b))))) (q (q (q (q (w 0x2182001c0a50005 0x1c3419d88d317ea 0xaf43b040618e92 0xce585803280c7) (w 0x12e70c80490095 0x20dc47683170675 0x1f5a032c8d304ce 0x112033c17117ea)) (q (w 0x662011c023004a 0x399c71381111bee 0x960bb8157007e 0x5e6b680170331) (w 0xf2002c0051339 0x8f4007403d8b62 0x37dc002805500a2 0xec02a8007011e))) (q (q (w 0xdc4ce80050006 0x1e1c64040038162 0x1c1448f883b121e 0x28aa003cb2d0176) (w 0x20dc53888dd0a2e 0x1cea007c8eb11da 0x29d47448a5b0a7e 0xee78c8ac70e82)) (q (w 0x2b7a01fc05d0005 0x21e4578882f0a1a 0x1464308b1b10d2 0xc020803f0061) (w 0xc605380b08007 0xea002c05d0009 0xbc026403b8ade 0x8400d8a41005f)))) (q (q (q (w 0x22ec05d8886807f 0x9c347805f0616 0x1d640e1802b1482 0x2c43cd812f1102) (w 0xc0058015000a 0x21ac05d890e8057 0x1061f88c6711ba 0x1b2448d846700b1)) (q (w 0x7401485f10362 0x1e4402085230002 0x1a3c18588bb00c2 0x8143bd804d0b72) (w 0x15c01c82730402 0x5400c811d00be 0x8c024804f0006 0x3c9c016803500fa))) (q (q (w 0xac05880050e7a 0x8f402383308003 0x1ec41058642803b 0x29ec45d80670e0e) (w 0x29c00e802704ea 0x13c00080430afa 0x47405880190056 0x32000c0050006)) (q (w 0x112006cdf71c36 0x14c00ec05b007a 0x3401f80010066 0xa60588003000a) (w 0x29fa015d0451c4d 0x1c1439f8065158e 0x3c9c03e803502e2 0xd4003800e805b)))))) (q (q (q (q (w 0x22ec793802d00fa 0xac0288031007a 0x4019811d0616 0xc002800d007e) (w 0xfc00e80290162 0x401980050162 0x2ec53f40078006 0xc2c00f80cb14f6)) (q (w 0x82c3d88f1a801b 0x29ec0b887071d7e 0xbc006802704ea 0x1f401a82711176) (w 0x1c39e8f8b1e4e 0xc08e80b10002 0x2bf2000c99d000a 0xe840048007811e))) (q (q (w 0xc00a800b1ada 0xca004c00120f2 0x41e400180090116 0x1c1408d400b8002) (w 0x2ab40338d311e1e 0x29c6b688bb1e32 0x4001811d00be 0x3c3a006c00b0162)) (q (w 0x3e6988f190076 0x1f401a80631a61 0x1c39e8f271e32 0x2ab400780210036) (w 0x240068e811ada 0x47405880010016 0x10a000c0050006 0x1e02f90250056)))) (q (q (w 0x12c01180250099 0x6400d803f0066 0xc00388e9000e 0xe4ce8001000a) (w 0x3a046b68017140d 0x2c401b80010006 0x2c400880b10026 0x0)) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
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
  intro h23 h55 h59 h61 h79 h88 h90 h95 h97 h103 h119 h125 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u24 := (R u88 Z1182 88)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2452350 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3915,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u88 (R u82 Z1007 82) 88),Z2054,Z2753⟩,⟨⟨Z305,Z3984,Z305,Z305⟩,Z1274,Z2204,(R u127 Z3045 127)⟩,⟨⟨Z565,Z4062,Z565,Z565⟩,(R Z1494 u95 95),Z2330,Z3452⟩,⟨⟨Z782,Z4143,Z782,Z782⟩,(R u34 Z1811 34),Z2511,Z3742⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3933,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1069,Z2083,(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨Z392,Z4009,Z392,Z392⟩,Z1369,Z2229,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z622,(R Z4079 u103 103),Z622,Z622⟩,Z1535,Z2357,Z3553⟩,⟨⟨Z814,Z4159,Z814,Z814⟩,Z1860,Z2604,Z3810⟩⟩,⟨⟨⟨Z184,Z3950,Z184,Z184⟩,(R u88 (R u82 Z1115 82) 88),(R Z2115 u97 97),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u65 Z446 65),(R Z4026 u23 23),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1404,Z2259,Z3220⟩,⟨⟨Z664,(R Z4109 u103 103),Z664,Z664⟩,(R (R Z1655 u95 95) u128 128),Z2377,Z3615⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1923 34),Z2655,Z3858⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z3966 u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u88 Z1223 88),(R u98 Z2157 98),(R Z2964 u125 125)⟩,⟨⟨Z525,Z4043,Z525,Z525⟩,Z1440,Z2303,Z3325⟩,⟨⟨Z719,Z4126,Z719,Z719⟩,Z1753,(R (R Z2460 u47 47) u64 64),Z3670⟩,⟨Z951,(R u55 Z1974 55),Z2700,(R Z3897 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3919 u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1011 82),(R Z2058 u103 103),Z2782⟩,⟨⟨(R Z323 u23 23),Z3991,(R Z323 u23 23),(R Z323 u23 23)⟩,(R Z1283 u90 90),Z2214,(R u127 Z3055 127)⟩,⟨⟨Z589,(R Z4067 u103 103),Z589,Z589⟩,(R (R Z1499 u95 95) u125 125),Z2335,Z3463⟩,⟨⟨Z786,Z4147,Z786,Z786⟩,(R u98 Z1827 98),(R Z2539 u97 97),Z3759⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3937,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1076,Z2091,(R u63 (R u55 Z2823 55) 63)⟩,⟨⟨(R u1 Z411 1),Z4013,(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1388 u95 95),Z2233,Z3113⟩,⟨⟨Z630,Z4088,Z630,Z630⟩,Z1542,Z2362,Z3572⟩,⟨⟨Z819,Z4163,Z819,Z819⟩,Z1886,Z2623,Z3823⟩⟩,⟨⟨⟨Z194,Z3954,Z194,Z194⟩,(R u88 Z1156 88),(R u34 Z2122 34),Z2940⟩,⟨⟨(R u65 Z452 65),(R Z4030 u23 23),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1412,Z2266,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R Z670 u79 79),(R Z4113 u103 103),(R Z670 u79 79),(R Z670 u79 79)⟩,(R u34 (R u1 Z1669 1) 34),(R u127 Z2411 127),Z3619⟩,⟨(R u18 Z894 18),(R u98 Z1938 98),Z2679,Z3863⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z3971 u79 79),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u88 Z1227 88),Z2166,Z2977⟩,⟨⟨Z533,Z4047,Z533,Z533⟩,(R Z1446 u90 90),Z2309,Z3337⟩,⟨⟨Z723,Z4130,Z723,Z723⟩,Z1769,Z2466,Z3703⟩,⟨Z961,Z2013,(R u55 Z2712 55),Z3901⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3923,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1051,(R Z2062 u103 103),Z2789⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z3997,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,(R u18 Z1297 18),Z2220,(R u127 Z3062 127)⟩,⟨⟨Z612,Z4071,Z612,Z612⟩,Z1503,Z2342,Z3491⟩,⟨⟨Z790,Z4151,Z790,Z790⟩,(R u98 Z1837 98),(R u34 (R u18 Z2561 18) 34),Z3764⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3941,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1094 18),Z2097,(R u55 Z2865 55)⟩,⟨⟨(R u1 Z423 1),(R Z4017 u23 23),(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1393 u95 95),Z2250,(R Z3122 u128 128)⟩,⟨⟨Z634,Z4097,Z634,Z634⟩,(R Z1552 u90 90),Z2367,Z3579⟩,⟨⟨(R Z824 u79 79),Z4167,(R Z824 u79 79),(R Z824 u79 79)⟩,(R (R Z1901 u97 97) u103 103),Z2635,Z3835⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3958,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u88 Z1212 88),(R u34 Z2132 34),Z2947⟩,⟨⟨(R (R Z509 u66 66) u90 90),Z4034,(R (R Z509 u66 66) u90 90),(R (R Z509 u66 66) u90 90)⟩,Z1426,Z2270,(R Z3228 u125 125)⟩,⟨⟨Z695,Z4118,Z695,Z695⟩,(R u98 Z1736 98),Z2435,Z3635⟩,⟨(R u82 Z906 82),(R u98 Z1948 98),Z2683,Z3873⟩⟩,⟨⟨⟨(R Z272 u2 2),(R Z3976 u79 79),(R Z272 u2 2),(R Z272 u2 2)⟩,(R u88 Z1233 88),(R (R Z2193 u47 47) u59 59),Z2994⟩,⟨⟨Z546,(R Z4053 u103 103),Z546,Z546⟩,(R (R Z1469 u31 31) u61 61),Z2317,Z3395⟩,⟨⟨(R (R Z748 u31 31) u47 47),Z4134,(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,Z1792,Z2476,Z3719⟩,⟨Z966,Z2021,Z2732,(R Z3906 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3928 u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1059,Z2070,Z2802⟩,⟨⟨(R Z377 u24 24),Z4005,(R Z377 u24 24),(R Z377 u24 24)⟩,(R (R Z1363 u31 31) u59 59),Z2224,Z3087⟩,⟨⟨Z616,Z4075,Z616,Z616⟩,Z1528,Z2351,Z3505⟩,⟨⟨Z794,Z4155,Z794,Z794⟩,(R u98 Z1841 98),(R u98 (R u82 Z2587 82) 98),Z3794⟩⟩,⟨⟨⟨Z161,Z3945,Z161,Z161⟩,(R u82 Z1108 82),Z2106,(R u88 Z2904 88)⟩,⟨⟨(R u65 Z437 65),(R (R Z4022 u23 23) u103 103),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1399,Z2255,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z652,(R Z4105 u103 103),Z652,Z652⟩,(R (R Z1629 u31 31) u64 64),Z2371,Z3595⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1916 34),(R Z2643 u119 119),Z3841⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z3962 u79 79),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u88 Z1216 88),(R u98 Z2148 98),(R Z2959 u125 125)⟩,⟨⟨Z518,Z4039,Z518,Z518⟩,Z1430,(R (R Z2297 u47 47) u61 61),Z3318⟩,⟨⟨Z713,Z4122,Z713,Z713⟩,(R u98 Z1742 98),Z2453,Z3642⟩,⟨Z917,(R u55 Z1964 55),Z2693,Z3879⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z3980 u79 79),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1248,Z2198,(R Z3013 u90 90)⟩,⟨⟨Z558,Z4058,Z558,Z558⟩,Z1478,(R Z2326 u125 125),Z3427⟩,⟨⟨Z778,Z4139,Z778,Z778⟩,(R u34 Z1800 34),(R Z2486 u128 128),Z3735⟩,⟨(R u88 (R u82 Z997 82) 88),Z2031,(R (R Z2748 u119 119) u125 125),Z3911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3916,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u88 (R u82 Z1008 82) 88),Z2055,Z2755⟩,⟨⟨Z309,Z3986,Z309,Z309⟩,Z1277,Z2205,(R u127 Z3049 127)⟩,⟨⟨Z571,Z4063,Z571,Z571⟩,(R (R Z1495 u95 95) u125 125),Z2331,Z3456⟩,⟨⟨Z783,Z4144,Z783,Z783⟩,(R u34 Z1812 34),Z2525,Z3745⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3934,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1070,Z2086,(R u63 (R u55 Z2814 55) 63)⟩,⟨⟨Z401,Z4010,Z401,Z401⟩,Z1370,Z2230,Z3105⟩,⟨⟨Z625,Z4081,Z625,Z625⟩,Z1536,Z2358,Z3559⟩,⟨⟨Z815,Z4160,Z815,Z815⟩,Z1866,(R u55 Z2606 55),Z3813⟩⟩,⟨⟨⟨Z185,Z3951,Z185,Z185⟩,(R u82 Z1119 82),(R Z2116 u97 97),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u65 Z447 65),(R Z4027 u23 23),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1406,Z2261,Z3221⟩,⟨⟨(R Z666 u79 79),(R Z4110 u103 103),(R Z666 u79 79),(R Z666 u79 79)⟩,(R u34 (R u1 Z1663 1) 34),Z2378,Z3616⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1932 98),Z2656,Z3859⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z3967 u79 79),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u88 Z1224 88),(R u98 Z2160 98),Z2965⟩,⟨⟨Z529,Z4044,Z529,Z529⟩,(R Z1441 u90 90),Z2304,Z3327⟩,⟨⟨Z720,Z4127,Z720,Z720⟩,Z1754,Z2462,Z3680⟩,⟨Z952,(R u55 Z1977 55),(R u55 Z2703 55),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3920,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1012 82),(R Z2059 u103 103),Z2783⟩,⟨⟨Z329,(R Z3993 u103 103),Z329,Z329⟩,(R Z1285 u90 90),Z2217,(R u127 Z3056 127)⟩,⟨⟨Z590,Z4068,Z590,Z590⟩,Z1500,Z2337,Z3465⟩,⟨⟨Z787,Z4148,Z787,Z787⟩,(R u98 Z1828 98),(R u34 (R u18 Z2551 18) 34),Z3760⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3938,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1081 18),Z2093,(R u55 (R Z2829 u23 23) 55)⟩,⟨⟨(R u1 Z417 1),Z4014,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1389 u95 95),Z2235,(R Z3118 u128 128)⟩,⟨⟨Z631,Z4091,Z631,Z631⟩,Z1546,Z2363,Z3574⟩,⟨⟨Z821,Z4164,Z821,Z821⟩,Z1888,Z2624,Z3824⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3955,(R u1 Z195 1),(R u1 Z195 1)⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2125 34),Z2941⟩,⟨⟨(R Z484 u2 2),(R Z4031 u23 23),(R Z484 u2 2),(R Z484 u2 2)⟩,Z1413,Z2267,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z671,Z4114,Z671,Z671⟩,(R u34 Z1719 34),(R u127 Z2414 127),Z3620⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1942 98),Z2680,Z3864⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z3972 u79 79),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u88 Z1228 88),Z2170,Z2989⟩,⟨⟨Z536,Z4048,Z536,Z536⟩,Z1447,Z2311,Z3339⟩,⟨⟨Z735,Z4131,Z735,Z735⟩,Z1780,Z2468,Z3706⟩,⟨Z962,Z2016,(R u55 Z2713 55),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3924,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1053,Z2064,Z2793⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z3998,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,(R u18 Z1299 18),Z2221,(R u127 Z3063 127)⟩,⟨⟨Z613,Z4072,Z613,Z613⟩,Z1504,Z2343,Z3495⟩,⟨⟨Z791,Z4152,Z791,Z791⟩,(R u98 Z1838 98),(R u98 (R u82 Z2577 82) 98),Z3765⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3942,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1095 18),Z2100,Z2897⟩,⟨⟨(R u1 Z424 1),(R Z4018 u23 23),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1394,Z2252,(R Z3123 u128 128)⟩,⟨⟨Z643,Z4099,Z643,Z643⟩,Z1606,Z2368,Z3589⟩,⟨(R Z827 u79 79),Z1905,Z2636,Z3837⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3959,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u88 Z1213 88),(R u34 Z2135 34),Z2948⟩,⟨⟨(R (R Z510 u66 66) u90 90),Z4035,(R (R Z510 u66 66) u90 90),(R (R Z510 u66 66) u90 90)⟩,Z1427,Z2271,(R u127 Z3258 127)⟩,⟨⟨Z700,Z4119,Z700,Z700⟩,(R u98 Z1737 98),Z2446,Z3637⟩,⟨(R u82 Z909 82),(R u98 Z1950 98),Z2690,Z3874⟩⟩,⟨⟨⟨Z281,(R Z3977 u79 79),Z281,Z281⟩,(R u88 Z1234 88),(R (R Z2195 u47 47) u59 59),Z2997⟩,⟨⟨Z547,Z4054,Z547,Z547⟩,(R (R Z1470 u31 31) u61 61),Z2320,Z3399⟩,⟨⟨(R (R Z749 u31 31) u47 47),Z4135,(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,(R (R Z1794 u97 97) u103 103),(R Z2482 u128 128),Z3722⟩,⟨Z970,Z2026,Z2733,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3929,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1063,Z2076,Z2804⟩,⟨⟨(R Z378 u24 24),Z4006,(R Z378 u24 24),(R Z378 u24 24)⟩,(R (R Z1364 u31 31) u59 59),Z2226,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z617,Z4076,Z617,Z617⟩,Z1529,Z2354,Z3506⟩,⟨⟨Z795,Z4156,Z795,Z795⟩,Z1850,Z2594,Z3795⟩⟩,⟨⟨⟨Z172,Z3946,Z172,Z172⟩,(R u82 Z1109 82),Z2109,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u65 Z440 65),(R Z4023 u23 23),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1400,Z2256,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z653,(R Z4106 u103 103),Z653,Z653⟩,(R (R (R Z1630 u24 24) u31 31) u64 64),Z2374,Z3596⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1917 34),(R Z2645 u119 119),Z3848⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z3963 u23 23) u79 79),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u88 Z1217 88),(R u98 Z2151 98),(R Z2960 u125 125)⟩,⟨⟨Z519,Z4040,Z519,Z519⟩,Z1437,(R (R Z2299 u47 47) u61 61),Z3319⟩,⟨⟨Z715,Z4123,Z715,Z715⟩,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2456 u47 47) u64 64),Z3644⟩,⟨(R Z940 u23 23),Z1965,Z2696,Z3881⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z3981 u23 23),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1256,Z2199,(R Z3015 u90 90)⟩,⟨⟨(R Z559 u79 79),Z4059,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1479,(R Z2327 u125 125),Z3437⟩,⟨⟨Z779,Z4140,Z779,Z779⟩,(R u34 Z1801 34),(R Z2487 u128 128),Z3737⟩,⟨(R u82 Z998 82),Z2051,(R (R Z2750 u119 119) u125 125),Z3912⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3917,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u88 (R u82 Z1009 82) 88),Z2056,Z2776⟩,⟨⟨Z315,Z3987,Z315,Z315⟩,Z1280,Z2207,(R u127 Z3050 127)⟩,⟨⟨Z584,Z4064,Z584,Z584⟩,(R (R Z1496 u95 95) u125 125),Z2332,Z3460⟩,⟨⟨Z784,Z4145,Z784,Z784⟩,(R u34 Z1813 34),(R Z2537 u97 97),Z3756⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3935,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1072,Z2088,(R u63 (R u55 Z2817 55) 63)⟩,⟨⟨Z406,Z4011,Z406,Z406⟩,Z1371,Z2231,Z3111⟩,⟨⟨Z627,Z4083,Z627,Z627⟩,Z1540,Z2359,Z3560⟩,⟨⟨Z816,Z4161,Z816,Z816⟩,Z1867,(R u55 Z2613 55),Z3816⟩⟩,⟨⟨⟨Z187,Z3952,Z187,Z187⟩,(R u82 Z1120 82),Z2117,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u65 Z449 65),(R Z4028 u23 23),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1407,Z2262,Z3222⟩,⟨⟨(R Z667 u79 79),(R Z4111 u103 103),(R Z667 u79 79),(R Z667 u79 79)⟩,(R u34 (R u1 Z1666 1) 34),Z2379,Z3617⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1936 98),Z2670,Z3860⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z3969 u79 79) u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u88 Z1225 88),(R u98 Z2161 98),Z2966⟩,⟨⟨Z530,Z4045,Z530,Z530⟩,(R Z1442 u90 90),Z2306,Z3328⟩,⟨⟨Z721,Z4128,Z721,Z721⟩,Z1763,Z2463,Z3684⟩,⟨Z953,(R Z1980 u47 47),(R u55 Z2704 55),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3921,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1023,(R Z2060 u103 103),Z2787⟩,⟨⟨Z332,(R Z3994 u103 103),Z332,Z332⟩,(R Z1286 u90 90),Z2218,(R u127 Z3057 127)⟩,⟨⟨Z595,Z4069,Z595,Z595⟩,Z1501,Z2339,Z3467⟩,⟨⟨Z788,Z4149,Z788,Z788⟩,(R u98 Z1829 98),(R u34 (R u18 Z2557 18) 34),Z3762⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3939,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1082 18),Z2094,Z2859⟩,⟨⟨(R u1 Z420 1),Z4015,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1390 u95 95),Z2240,(R Z3119 u128 128)⟩,⟨⟨Z632,Z4093,Z632,Z632⟩,(R Z1547 u90 90),Z2364,Z3575⟩,⟨⟨Z822,Z4165,Z822,Z822⟩,Z1898,Z2628,Z3830⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3956,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u88 Z1210 88),(R u34 Z2128 34),Z2942⟩,⟨⟨Z486,(R Z4032 u23 23),Z486,Z486⟩,Z1414,Z2268,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z678,Z4115,Z678,Z678⟩,(R u34 (R Z1729 u2 2) 34),(R u127 Z2420 127),Z3632⟩,⟨(R u82 Z901 82),(R u98 Z1943 98),Z2681,Z3866⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z3974 u79 79),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u88 Z1229 88),Z2179,Z2990⟩,⟨⟨Z541,Z4049,Z541,Z541⟩,Z1452,Z2313,Z3372⟩,⟨⟨(R Z746 u47 47),Z4132,(R Z746 u47 47),(R Z746 u47 47)⟩,Z1781,Z2470,Z3716⟩,⟨Z963,Z2019,(R u55 Z2716 55),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3925,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1057,Z2065,Z2794⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4000,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1341,Z2222,Z3068⟩,⟨⟨Z614,Z4073,Z614,Z614⟩,Z1510,Z2344,Z3496⟩,⟨⟨Z792,Z4153,Z792,Z792⟩,(R u98 Z1839 98),(R u98 (R u82 Z2583 82) 98),Z3771⟩⟩,⟨⟨⟨Z146,(R Z3943 u23 23),Z146,Z146⟩,(R u88 (R u82 Z1103 82) 88),Z2102,(R u88 Z2898 88)⟩,⟨⟨(R u1 Z426 1),(R Z4019 u23 23),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1395,Z2253,Z3177⟩,⟨⟨Z650,(R Z4103 u103 103),Z650,Z650⟩,Z1618,Z2369,Z3591⟩,⟨(R Z828 u79 79),(R u34 Z1910 34),(R Z2641 u119 119),Z3839⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3960,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u88 Z1214 88),(R u34 Z2137 34),Z2953⟩,⟨⟨Z512,Z4036,Z512,Z512⟩,Z1428,Z2275,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128)⟩,⟨⟨Z701,Z4120,Z701,Z701⟩,(R u98 Z1739 98),Z2448,Z3639⟩,⟨(R u82 Z912 82),Z1955,Z2691,Z3875⟩⟩,⟨⟨⟨Z287,(R Z3978 u79 79),Z287,Z287⟩,Z1235,(R (R Z2196 u47 47) u59 59),Z3003⟩,⟨⟨Z548,Z4055,Z548,Z548⟩,(R (R Z1471 u31 31) u61 61),(R Z2323 u125 125),Z3415⟩,⟨⟨(R (R Z750 u31 31) u47 47),Z4136,(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,(R (R Z1795 u97 97) u103 103),(R Z2484 u128 128),Z3724⟩,⟨(R u18 Z972 18),Z2028,Z2736,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3930,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1064,Z2077,Z2805⟩,⟨⟨Z386,Z4007,Z386,Z386⟩,(R (R Z1366 u31 31) u59 59),Z2227,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z618,Z4077,Z618,Z618⟩,Z1530,Z2355,Z3521⟩,⟨⟨Z796,Z4157,Z796,Z796⟩,Z1852,(R u55 Z2600 55),Z3799⟩⟩,⟨⟨⟨Z175,Z3947,Z175,Z175⟩,(R u88 (R u82 Z1113 82) 88),(R Z2112 u97 97),Z2912⟩,⟨⟨(R u65 Z441 65),(R Z4024 u23 23),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1401,Z2257,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z654,(R Z4107 u103 103),Z654,Z654⟩,(R (R (R Z1631 u24 24) u31 31) u64 64),Z2375,Z3613⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1918 34),(R Z2646 u119 119),Z3849⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z3964 u79 79),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u88 Z1218 88),(R u98 Z2152 98),(R Z2961 u125 125)⟩,⟨⟨Z522,Z4041,Z522,Z522⟩,Z1438,(R (R Z2300 u47 47) u61 61),Z3321⟩,⟨⟨Z716,Z4124,Z716,Z716⟩,Z1746,(R (R Z2458 u47 47) u64 64),Z3651⟩,⟨Z948,(R u55 Z1968 55),Z2697,Z3895⟩⟩,⟨⟨⟨Z300,(R Z3982 u23 23),Z300,Z300⟩,Z1259,Z2200,(R Z3016 u90 90)⟩,⟨⟨(R Z560 u79 79),Z4060,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1481,(R Z2328 u125 125),Z3439⟩,⟨⟨Z780,Z4141,Z780,Z780⟩,(R u34 Z1803 34),Z2488,Z3739⟩,⟨(R u82 Z999 82),Z2052,(R Z2751 u125 125),Z3913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3918,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1010 82),Z2057,Z2781⟩,⟨⟨Z318,Z3988,Z318,Z318⟩,(R Z1282 u90 90),Z2209,(R u127 Z3051 127)⟩,⟨⟨Z588,Z4065,Z588,Z588⟩,(R (R Z1497 u95 95) u125 125),Z2333,Z3462⟩,⟨⟨Z785,Z4146,Z785,Z785⟩,(R u98 Z1826 98),(R Z2538 u97 97),Z3758⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3936,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1074,Z2089,(R u63 (R u55 Z2820 55) 63)⟩,⟨⟨(R u1 Z408 1),Z4012,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1381,Z2232,Z3112⟩,⟨⟨Z628,Z4085,Z628,Z628⟩,Z1541,Z2361,Z3561⟩,⟨⟨Z818,Z4162,Z818,Z818⟩,Z1875,Z2622,Z3817⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3953,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1121 82),(R u34 Z2119 34),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u65 Z450 65),(R Z4029 u23 23),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1411,Z2265,Z3223⟩,⟨⟨(R Z668 u79 79),(R Z4112 u103 103),(R Z668 u79 79),(R Z668 u79 79)⟩,(R u34 (R u1 Z1668 1) 34),Z2380,Z3618⟩,⟨(R u18 Z886 18),(R u98 Z1937 98),Z2678,Z3861⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z3970 u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u88 Z1226 88),(R u98 Z2163 98),Z2971⟩,⟨⟨Z531,Z4046,Z531,Z531⟩,(R Z1444 u90 90),Z2307,Z3333⟩,⟨⟨Z722,Z4129,Z722,Z722⟩,Z1764,Z2465,Z3697⟩,⟨Z960,Z2011,Z2706,(R Z3900 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3922 u23 23),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1046 u23 23),(R Z2061 u103 103),Z2788⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z3996,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,(R u18 Z1293 18),Z2219,(R u127 Z3061 127)⟩,⟨⟨Z607,Z4070,Z607,Z607⟩,Z1502,Z2341,Z3489⟩,⟨⟨Z789,Z4150,Z789,Z789⟩,(R u98 Z1836 98),(R u34 (R u18 Z2560 18) 34),Z3763⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3940 u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1083 18),Z2096,(R u55 Z2860 55)⟩,⟨⟨(R u1 Z421 1),Z4016,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1392 u95 95),Z2242,(R Z3120 u128 128)⟩,⟨⟨Z633,Z4095,Z633,Z633⟩,(R Z1548 u90 90),Z2365,Z3578⟩,⟨⟨Z823,Z4166,Z823,Z823⟩,(R (R Z1900 u97 97) u103 103),Z2634,Z3833⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3957,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u88 Z1211 88),(R u34 Z2131 34),Z2946⟩,⟨⟨Z498,(R Z4033 u23 23),Z498,Z498⟩,Z1425,Z2269,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z694,Z4117,Z694,Z694⟩,(R u98 Z1735 98),(R (R Z2430 u79 79) u103 103),Z3633⟩,⟨(R u82 Z902 82),(R u98 Z1944 98),Z2682,Z3868⟩⟩,⟨⟨⟨Z262,(R Z3975 u79 79),Z262,Z262⟩,(R u88 Z1232 88),(R (R Z2191 u47 47) u59 59),Z2992⟩,⟨⟨Z542,Z4050,Z542,Z542⟩,Z1453,Z2315,Z3385⟩,⟨⟨(R (R Z747 u31 31) u47 47),Z4133,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,Z1782,Z2472,Z3718⟩,⟨Z964,Z2020,Z2719,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3926,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1058,Z2067,Z2799⟩,⟨⟨Z353,Z4002,Z353,Z353⟩,Z1344,Z2223,Z3071⟩,⟨⟨Z615,Z4074,Z615,Z615⟩,Z1516,Z2345,Z3500⟩,⟨⟨Z793,Z4154,Z793,Z793⟩,(R u98 Z1840 98),(R u98 (R u82 Z2586 82) 98),Z3773⟩⟩,⟨⟨⟨Z159,Z3944,Z159,Z159⟩,(R u82 Z1107 82),Z2103,(R u88 Z2901 88)⟩,⟨⟨(R u65 Z434 65),(R Z4020 u23 23),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1398,Z2254,Z3196⟩,⟨⟨Z651,(R Z4104 u103 103),Z651,Z651⟩,(R (R (R Z1628 u24 24) u31 31) u64 64),Z2370,Z3593⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1911 34),(R Z2642 u119 119),Z3840⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z3961 u79 79),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u88 Z1215 88),(R u98 Z2145 98),Z2958⟩,⟨⟨Z513,(R Z4038 u103 103),Z513,Z513⟩,Z1429,Z2276,Z3317⟩,⟨⟨Z703,Z4121,Z703,Z703⟩,(R u98 Z1740 98),Z2450,Z3641⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),(R u55 Z1961 55),Z2692,Z3876⟩⟩,⟨⟨⟨Z288,(R Z3979 u79 79),Z288,Z288⟩,Z1242,Z2197,Z3012⟩,⟨⟨Z554,Z4056,Z554,Z554⟩,(R (R Z1473 u31 31) u61 61),(R Z2325 u125 125),Z3424⟩,⟨⟨Z777,Z4137,Z777,Z777⟩,Z1799,(R Z2485 u128 128),Z3733⟩,⟨(R u18 Z985 18),Z2029,(R (R Z2747 u119 119) u125 125),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3931,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1065,Z2080,(R u63 (R u55 Z2808 55) 63)⟩,⟨⟨(R u88 Z389 88),Z4008,(R u88 Z389 88),(R u88 Z389 88)⟩,(R (R Z1367 u31 31) u59 59),Z2228,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z621,Z4078,Z621,Z621⟩,Z1534,Z2356,Z3525⟩,⟨⟨Z797,Z4158,Z797,Z797⟩,Z1854,(R u55 Z2601 55),Z3800⟩⟩,⟨⟨⟨Z176,(R Z3949 u103 103),Z176,Z176⟩,(R u88 (R u82 Z1114 82) 88),(R Z2114 u97 97),Z2922⟩,⟨⟨(R u65 Z443 65),(R Z4025 u23 23),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1403,Z2258,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z663,(R Z4108 u103 103),Z663,Z663⟩,(R u88 Z1649 88),Z2376,Z3614⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1922 34),Z2647,Z3854⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z3965 u79 79),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u88 Z1222 88),(R u98 Z2154 98),(R Z2963 u125 125)⟩,⟨⟨Z524,Z4042,Z524,Z524⟩,Z1439,(R (R Z2302 u47 47) u61 61),Z3323⟩,⟨⟨Z718,Z4125,Z718,Z718⟩,Z1751,(R (R Z2459 u47 47) u64 64),Z3661⟩,⟨Z950,(R u55 Z1970 55),Z2699,Z3896⟩⟩,⟨⟨⟨Z302,Z3983,Z302,Z302⟩,Z1273,Z2201,(R Z3017 u90 90)⟩,⟨⟨(R Z564 u79 79),Z4061,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1490,Z2329,Z3445⟩,⟨⟨Z781,Z4142,Z781,Z781⟩,(R u34 Z1810 34),Z2499,Z3741⟩,⟨(R u82 Z1000 82),Z2053,(R (R Z2752 u119 119) u125 125),Z3914⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
