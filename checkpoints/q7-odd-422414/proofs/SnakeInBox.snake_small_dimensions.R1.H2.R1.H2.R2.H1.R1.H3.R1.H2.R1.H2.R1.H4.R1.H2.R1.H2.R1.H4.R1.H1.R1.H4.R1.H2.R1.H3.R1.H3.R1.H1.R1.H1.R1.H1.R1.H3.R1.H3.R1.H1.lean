import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2523580 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3375473) (lf 90119) (lf 90119)) (lf 15637881001) (lf 14832738507) (lf 15772442795)) (node (node (lf 25839664226311) (lf 131951596797976) (lf 25839664226311) (lf 25839664226311)) (lf 97318524493969) (lf 7718199315) (lf 66528306159669)) (node (node (lf 810733705035423890) (lf 126458870415456) (lf 810733705035423890) (lf 810733705035423890)) (lf 66524279136309) (lf 123709622493337) (lf 8658067569)) (node (lf 8117414157133615890572) (lf 47834058006599) (lf 123709823844512) (lf 3506491))) (node (node (node (lf 11208302727) (lf 3309941) (lf 11208302727) (lf 11208302727)) (lf 102816082649227) (lf 114912858300559) (lf 132507057873069)) (node (node (lf 11745222791) (lf 1425454) (lf 11745222791) (lf 11745222791)) (lf 63225878437907) (lf 14832804051) (lf 2039929)) (node (node (lf 48932092846103) (lf 136355548954736) (lf 48932092846103) (lf 48932092846103)) (lf 1116994424628740248) (lf 1558297154291318810) (lf 3547567)) (node (lf 15100813469) (lf 1035945575865450695) (lf 56631493189671) (lf 3440975))) (node (node (node (lf 2885787659) (lf 3473789) (lf 2885787659) (lf 2885787659)) (lf 11611234445) (lf 62128917192781) (lf 13577380161132188991536)) (node (node (lf 97316511015053) (lf 1523770) (lf 97316511015053) (lf 97316511015053)) (lf 4094074931) (lf 12617996333166656798742) (lf 136905573990584)) (node (lf 32437539397651) (lf 12550824091) (lf 139103322218701) (lf 3195173)) (node (lf 56628540153895) (lf 13490512009) (lf 62129454243881) (lf 3539291))) (node (node (node (lf 1155085) (lf 123154966773776) (lf 1155085) (lf 1155085)) (lf 97318524510351) (lf 123709085556881) (lf 64329148424243)) (node (node (lf 3422773267) (lf 2031736) (lf 3422773267) (lf 3422773267)) (lf 1499191) (lf 66526426882073) (lf 14020102025498824900700)) (node (lf 1286173) (lf 139100905906333) (lf 53332555800657) (lf 3326257)) (node (lf 1035923583082487942) (lf 12175328513094859710474) (lf 1117020816129196200) (lf 3506535)))) (node (node (node (node (lf 1204363) (lf 3482023) (lf 1204363) (lf 1204363)) (lf 32438747504683) (lf 15906513101) (lf 68727060930667)) (node (node (lf 43433863536647) (lf 95667980976156) (lf 43433863536647) (lf 43433863536647)) (lf 132503030800529) (lf 133604958691475) (lf 13724918087124272185396)) (node (node (lf 30238247673875) (lf 136354475212896) (lf 30238247673875) (lf 30238247673875)) (lf 66524279021593) (lf 136904298930329) (lf 8657969249)) (node (lf 1310874) (lf 56630151012359) (lf 63229100089443) (lf 3162431))) (node (node (node (lf 13356032135) (lf 3408249) (lf 13356032135) (lf 13356032135)) (lf 1053937981860438154) (lf 936862535504150670) (lf 132507057627309)) (node (node (lf 7600842263877932630150) (lf 133052584837166) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 100617462112403) (lf 16443449557) (lf 66527500640313)) (node (node (lf 101715631349909) (lf 138555109113976) (lf 101715631349909) (lf 101715631349909)) (lf 33539064422427) (lf 6510321741) (lf 3490065)) (node (lf 123705863938201) (lf 1646665) (lf 1612345298024710182) (lf 3162451))) (node (node (node (lf 5033385995) (lf 3408255) (lf 5033385995) (lf 5033385995)) (lf 15906250925) (lf 62127843385361) (lf 132507057856721)) (node (node (lf 114909770817679) (lf 126456320278586) (lf 114909770817679) (lf 114909770817679)) (lf 7852236853) (lf 118761685926086) (lf 2072819)) (node (lf 3959660571) (lf 33539064504349) (lf 139103053652125) (lf 3326245)) (node (lf 56628540137479) (lf 15638143177) (lf 66528037642281) (lf 3440993))) (node (node (node (lf 95117487743115) (lf 133050571571216) (lf 95117487743115) (lf 95117487743115)) (lf 96768768688270) (lf 132505178546321) (lf 1666395641519685682)) (node (node (lf 12013707411) (lf 126457662455886) (lf 12013707411) (lf 12013707411)) (lf 11437260579666835947558) (lf 53332287234073) (lf 16980549869)) (node (lf 51131384602653) (lf 1135011022429847708) (lf 53332287299617) (lf 3359031)) (node (lf 7046766631) (lf 128656686547147) (lf 59930565173291) (lf 3342697)))) (node (node (node (node (lf 1543626759) (lf 3391859) (lf 1543626759) (lf 1543626759)) (lf 58827831894059) (lf 1695823) (lf 68726792478765)) (node (node (lf 9731956871) (lf 113260167282716) (lf 9731956871) (lf 9731956871)) (lf 1080961228892078224) (lf 133055269986450) (lf 136905641320661)) (node (node (lf 47832447000599) (lf 133056342933606) (lf 47832447000599) (lf 47832447000599)) (lf 136901614297269) (lf 9150562459341049888920) (lf 3260675)) (node (lf 1318945) (lf 118211393167559) (lf 133606435250403) (lf 3227973))) (node (node (node (lf 40133852274697) (lf 3506553) (lf 40133852274697) (lf 40133852274697)) (lf 3288703019) (lf 1712209) (lf 1135039063399170220)) (node (node (lf 44532435656719) (lf 113261912113206) (lf 44532435656719) (lf 44532435656719)) (lf 102816619585683) (lf 16443416725) (lf 13872496542763149099064)) (node (lf 119309428072601) (lf 11584834534455803985946) (lf 6241755165) (lf 3244315)) (node (lf 160532187676712) (lf 4899528713) (lf 127558852821190) (lf 3473751))) (node (node (node (lf 13624254603) (lf 3539327) (lf 13624254603) (lf 13624254603)) (lf 26941189316623) (lf 114912858316945) (lf 132506990739664)) (node (node (lf 7674638247921714299016) (lf 138550948364346) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12148170901) (lf 14430126278) (lf 1990843)) (node (lf 10537361555) (lf 68723570860061) (lf 1135028616360984732) (lf 3457325)) (node (lf 127005338443943) (lf 1663051) (lf 136905372803303) (lf 3162467))) (node (node (node (lf 112711552868493) (lf 100065759117336) (lf 112711552868493) (lf 112711552868493)) (lf 26941189365777) (lf 8855446076609772716176) (lf 16443662515)) (node (node (lf 14161436819) (lf 136353267253326) (lf 14161436819) (lf 14161436819)) (lf 101717107957927) (lf 119311441764505) (lf 139104664527069)) (node (lf 85837127663781805736280084) (lf 4228309039) (lf 106390194929471084095471648) (lf 3506487)) (node (lf 11879653543) (lf 1679437) (lf 1630362445917274154) (lf 3457387)))) (node (node (node (node (lf 4764917767) (lf 3539315) (lf 4764917767) (lf 4764917767)) (lf 102816082665643) (lf 12322848423588720623630) (lf 13429788191944845393964)) (node (node (lf 113811198713999) (lf 128653330300956) (lf 113811198713999) (lf 113811198713999)) (lf 63225878454323) (lf 6241853525) (lf 136905641074869)) (node (node (lf 48929945346069) (lf 133056611369066) (lf 48929945346069) (lf 48929945346069)) (lf 136901614280857) (lf 6241738779) (lf 3416479)) (node (lf 53328528744465) (lf 127008023109831) (lf 1892455) (lf 3162439))) (node (node (node (lf 900812294115631238) (lf 3375485) (lf 900812294115631238) (lf 900812294115631238)) (lf 7315365933) (lf 44535523123217) (lf 62129722695729)) (node (node (lf 82209907356971112272592904) (lf 128655075131446) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 1089971177462849682) (lf 48934106488855) (lf 136905641107641)) (node (lf 972878685320454292) (lf 12685107371) (lf 68725987057693) (lf 3244321)) (node (lf 12081004712) (lf 5973286921) (lf 127008761233574) (lf 3391835))) (node (node (node (lf 11476885643) (lf 100065222246416) (lf 11476885643) (lf 11476885643)) (lf 11142112670088899674126) (lf 132506252353743) (lf 132506722107568)) (node (node (lf 1204243) (lf 1884262) (lf 1204243) (lf 1204243)) (lf 16443187381) (lf 53332287348809) (lf 68727329366109)) (node (lf 102814874558603) (lf 103916399665309) (lf 778327) (lf 3457327)) (node (lf 127005875364007) (lf 7181295691) (lf 136904835915945) (lf 3359079))) (node (node (node (lf 918828891648401546) (lf 117657945423896) (lf 918828891648401546) (lf 918828891648401546)) (lf 11215841098488869093392) (lf 63227623530515) (lf 1099011914909499570)) (node (node (lf 86321931657363) (lf 128657222615126) (lf 86321931657363) (lf 86321931657363)) (lf 12349530278) (lf 136903762043081) (lf 1056831)) (node (lf 6936696433977169445004) (lf 1745097) (lf 123709890961569) (lf 3359035)) (node (lf 12416589993) (lf 6241787981) (lf 130307900334251) (lf 3244397))))) (node (node (node (node (node (lf 141838208024582) (lf 3408241) (lf 141838208024582) (lf 141838208024582)) (lf 15637749897) (lf 15906480331) (lf 15772246187)) (node (node (lf 43431850270727) (lf 133051108442136) (lf 43431850270727) (lf 43431850270727)) (lf 132503030849705) (lf 12470512451469814947858) (lf 68727329415221)) (node (node (lf 954862087250813074) (lf 128657893703776) (lf 954862087250813074) (lf 954862087250813074)) (lf 31339772715033) (lf 136903762026649) (lf 8658067553)) (node (lf 10805797007) (lf 56630151028807) (lf 123709823778976) (lf 3522875))) (node (node (node (lf 13355786375) (lf 3342709) (lf 13355786375) (lf 13355786375)) (lf 129205167055019) (lf 114912858267791) (lf 130307900154029)) (node (node (lf 13892706439) (lf 113261375242286) (lf 13892706439) (lf 13892706439)) (lf 11289668611578937106450) (lf 16443416787) (lf 66528306077785)) (node (node (lf 84628054252200188107210772) (lf 138554572243056) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1116994424628641944) (lf 1558297153620230170) (lf 3383707)) (node (lf 10805780625) (lf 963883583378350214) (lf 1612345848116297798) (lf 3457359))) (node (node (node (lf 1812062219) (lf 3506557) (lf 1812062219) (lf 1812062219)) (lf 15906218155) (lf 53331750395921) (lf 13577312604388730732592)) (node (node (lf 88520417992841) (lf 113262180548666) (lf 88520417992841) (lf 88520417992841)) (lf 7852171315) (lf 12617996332616565440534) (lf 1121530463204868280)) (node (lf 1946378259) (lf 12550758555) (lf 123709890863261) (lf 3227941)) (node (lf 30239724199943) (lf 14564335817) (lf 66527500755017) (lf 3318163))) (node (node (node (lf 15944059559947) (lf 126453501706256) (lf 15944059559947) (lf 15944059559947)) (lf 97318524477583) (lf 132505178579089) (lf 63228563054643)) (node (node (lf 5570256915) (lf 2064508) (lf 5570256915) (lf 5570256915)) (lf 34638441930803) (lf 66526963769429) (lf 14020102025498824900668)) (node (lf 33537319477275) (lf 851282596235411612) (lf 53332555800609) (lf 3162419)) (node (lf 1035927981128999046) (lf 129206509478091) (lf 1117024664621220008) (lf 3539303)))) (node (node (node (node (lf 9799024774) (lf 3506545) (lf 9799024774) (lf 9799024774)) (lf 58827026571307) (lf 14027432077) (lf 62129722712141)) (node (node (lf 9731956875) (lf 100066027552796) (lf 9731956875) (lf 9731956875)) (lf 797232803100295312) (lf 133605092909203) (lf 13724936101522781667380)) (node (node (lf 47830433718291) (lf 138553498501216) (lf 47830433718291) (lf 47830433718291)) (lf 11511025036863824265240) (lf 136903761928345) (lf 3162371)) (node (lf 10738679950) (lf 56630687883271) (lf 194620672491619) (lf 3350935))) (node (node (node (lf 891803995215036551) (lf 3424633) (lf 891803995215036551) (lf 891803995215036551)) (lf 1053944578930204810) (lf 114363102478478) (lf 1135039063399415980)) (node (node (lf 1187857) (lf 138550143057966) (lf 1187857) (lf 1187857)) (lf 133602945179827) (lf 14564368533) (lf 13872528070710125199448)) (node (lf 119309428007061) (lf 32439015923739) (lf 8389402717) (lf 3522833)) (node (lf 123705863938193) (lf 5436416071) (lf 128108608643271) (lf 3359063))) (node (node (node (lf 9597722763) (lf 3441023) (lf 9597722763) (lf 9597722763)) (lf 15906349229) (lf 62128917192721) (lf 132507057856689)) (node (node (lf 97317584773257) (lf 128655343566906) (lf 97317584773257) (lf 97317584773257)) (lf 7852171285) (lf 14497276114) (lf 2072811)) (node (lf 3959644179) (lf 68723570860085) (lf 1008927826794610844) (lf 3162407)) (node (lf 10846928735012546469894) (lf 14564270217) (lf 13282160193960348811304) (lf 3490145))) (node (node (node (lf 95118293049483) (lf 136349106503696) (lf 95118293049483) (lf 95118293049483)) (lf 96768768655502) (lf 132506252353681) (lf 1666395090623021106)) (node (node (lf 14161191059) (lf 128656685744206) (lf 14161191059) (lf 14161191059)) (lf 11437260579666835947542) (lf 66526963769369) (lf 16980549853)) (node (lf 51131384569877) (lf 1135011022027194524) (lf 106390194929471084095537232) (lf 3408183)) (node (lf 3825606697) (lf 113263389532298) (lf 59930564976683) (lf 3359083)))) (node (node (node (node (lf 2617368583) (lf 3424627) (lf 2617368583) (lf 2617368583)) (lf 58827026554891) (lf 44535523139599) (lf 68727060930637)) (node (node (lf 113809185431687) (lf 117658213859356) (lf 113809185431687) (lf 113809185431687)) (lf 1466419) (lf 1744981) (lf 136905641320629)) (node (node (lf 47832446984211) (lf 136354877866086) (lf 47832446984211) (lf 47832446984211)) (lf 101717107875993) (lf 9150593986187708924056) (lf 3293443)) (node (lf 18143888220177) (lf 127007486189767) (lf 15705358563) (lf 3260741))) (node (node (node (lf 84122371432583) (lf 3539321) (lf 84122371432583) (lf 84122371432583)) (lf 7315234859) (lf 53331750412365) (lf 1974385)) (node (node (lf 44533509398543) (lf 117659958689846) (lf 44533509398543) (lf 44533509398543)) (lf 133603213631667) (lf 9003002018649834406036) (lf 13872528070709319761976)) (node (lf 119309428007049) (lf 11584825526706189451290) (lf 8389369885) (lf 3522845)) (node (lf 1417385) (lf 5973352521) (lf 127558852821158) (lf 3490135))) (node (node (node (lf 10403045515) (lf 83572547584016) (lf 10403045515) (lf 10403045515)) (lf 25841409253391) (lf 123709085573321) (lf 132506990739632)) (node (node (lf 7674638256168252850316) (lf 1687630) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16443154611) (lf 1777753) (lf 1925307)) (node (lf 10537361547) (lf 68723570810909) (lf 794719) (lf 3359023)) (node (lf 100616656707719) (lf 5302231115) (lf 132506789404873) (lf 3260771))) (node (node (node (lf 112711552966797) (lf 102264782405656) (lf 112711552966797) (lf 112711552966797)) (lf 62125695688749) (lf 1728595) (lf 134706483585203)) (node (node (lf 945853788618653843) (lf 138552290541646) (lf 945853788618653843) (lf 945853788618653843)) (lf 101167352135846) (lf 123709622509769) (lf 139104664395965)) (node (lf 85837127663781805736280076) (lf 1432179320012849198) (lf 106390194929471083827036192) (lf 3522871)) (node (lf 12416524455) (lf 5436448843) (lf 1630361895557480490) (lf 3506539)))) (node (node (node (node (lf 4765048839) (lf 3178869) (lf 4765048839) (lf 4765048839)) (lf 96218878664843) (lf 12322848423588720590862) (lf 13429788193594314162220)) (node (node (lf 11745222795) (lf 131951865233436) (lf 11745222795) (lf 11745222795)) (lf 63225475784723) (lf 7852466261) (lf 1117027414004367540)) (node (node (lf 48930482233367) (lf 136355146301546) (lf 48930482233367) (lf 48930482233367)) (lf 136901614182553) (lf 5570650139) (lf 3449251)) (node (lf 1297054836503805968) (lf 118211393151111) (lf 57731273482311) (lf 3162443))) (node (node (node (lf 900812294652502150) (lf 3391869) (lf 900812294652502150) (lf 900812294652502150)) (lf 90673421238059478307651596) (lf 62128917192783) (lf 70926084186193)) (node (node (lf 82209907429036952849072140) (lf 133053121708086) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1089973376486105234) (lf 47834326425623) (lf 136904835801273)) (node (lf 972878684850651272) (lf 12685107355) (lf 68725718556701) (lf 3277089)) (node (lf 1368103) (lf 14027399367) (lf 1908841) (lf 3440987))) (node (node (node (lf 13624369291) (lf 102264245534736) (lf 13624369291) (lf 13624369291)) (lf 11142112670088899641358) (lf 123709085573265) (lf 1085497268139327664)) (node (node (lf 1812127763) (lf 1917034) (lf 1812127763) (lf 1812127763)) (lf 12685058197) (lf 66526963769431) (lf 68727329366077)) (node (lf 12550627475) (lf 103916399599773) (lf 778319) (lf 3506479)) (node (lf 127005338427527) (lf 5302214667) (lf 136905372803273) (lf 3408231))) (node (node (node (lf 918828892453707914) (lf 123155503644696) (lf 918828892453707914) (lf 918828892453707914)) (lf 11216124826914795126824) (lf 7718232147) (lf 2007157)) (node (node (lf 99516339658901) (lf 131955757547606) (lf 99516339658901) (lf 99516339658901)) (lf 12282380454) (lf 119311441666201) (lf 778303)) (node (lf 8117414157133615939732) (lf 1745101) (lf 123709890896033) (lf 3391803)) (node (lf 11879653513) (lf 7315529805) (lf 15906726091) (lf 3309933))))) (node (node (node (node (node (lf 1138823) (lf 3441009) (lf 1138823) (lf 1138823)) (lf 8560118009301034123400) (lf 13758980237) (lf 1062978719843958954)) (node (node (lf 43433863553039) (lf 136349643374616) (lf 43433863553039) (lf 43433863553039)) (lf 132503030849681) (lf 133605092925651) (lf 68727597867093)) (node (node (lf 954862087519248530) (lf 131956428636256) (lf 954862087519248530) (lf 954862087519248530)) (lf 66524279136297) (lf 136904298930377) (lf 8658034801)) (node (lf 10738679950) (lf 56630687948871) (lf 123709555343520) (lf 3244349))) (node (node (node (lf 11208351879) (lf 3252619) (lf 11208351879) (lf 11208351879)) (lf 129204361715851) (lf 113813078204559) (lf 139104396091597)) (node (node (lf 113811198697607) (lf 126455514972206) (lf 113811198697607) (lf 113811198697607)) (lf 11289920813158069854226) (lf 14295916693) (lf 66528306077753)) (node (node (lf 84628054252200188107210760) (lf 136355683172466) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1116994424494424216) (lf 1810525) (lf 3522823)) (node (lf 15100813465) (lf 1035941177416278150) (lf 1612345848116297766) (lf 3490127))) (node (node (node (lf 5033287691) (lf 3359103) (lf 5033287691) (lf 5033287691)) (lf 12685025453) (lf 62127843418129) (lf 13577380161132188794928)) (node (node (lf 114908697059465) (lf 117660227125306) (lf 114908697059465) (lf 114908697059465)) (lf 4094107701) (lf 119311441748167) (lf 136904768684216)) (node (lf 32437539397643) (lf 846779546229620890) (lf 139103322218653) (lf 3260709)) (node (lf 56628540203047) (lf 15638077641) (lf 66527500754985) (lf 3375457))) (node (node (node (lf 24740957921293) (lf 128652524994576) (lf 24740957921293) (lf 24740957921293)) (lf 96218744414351) (lf 132506252353737) (lf 1666395641519816786)) (node (node (lf 82814444134824463330082835) (lf 117661569302606) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 31339772796951) (lf 53332287332377) (lf 14020102025498824769596)) (node (lf 51129505521691) (lf 1135011022429913260) (lf 70925010313297) (lf 3309875)) (node (lf 1035927981531652230) (lf 113813212455051) (lf 1925227) (lf 3211625)))) (node (node (node (node (lf 1105927) (lf 3539313) (lf 1105927) (lf 1105927)) (lf 58827831877675) (lf 15906611405) (lf 62129722712109)) (node (node (lf 96216999387275) (lf 102265050841116) (lf 96216999387275) (lf 96216999387275)) (lf 1080961229026328720) (lf 133055269994707) (lf 13724936103172250435636)) (node (node (lf 30238247673863) (lf 128658296356966) (lf 30238247673863) (lf 30238247673863)) (lf 11511308765289616048152) (lf 9150593986187843240136) (lf 3187075)) (node (lf 1310862) (lf 12027736546106405347334) (lf 194621209362531) (lf 3547567))) (node (node (node (lf 13745036271623) (lf 3449251) (lf 13745036271623) (lf 13745036271623)) (lf 1053944579064422538) (lf 114363102445710) (lf 1080994218401956012)) (node (node (lf 44531361898509) (lf 102266795671606) (lf 44531361898509) (lf 44531361898509)) (lf 102816485367955) (lf 16443482325) (lf 13872528070710125199416)) (node (lf 101715631349897) (lf 11584834534455804051498) (lf 6510321693) (lf 3522835)) (node (lf 1008894837687255184) (lf 5973286983) (lf 128108608413863) (lf 3408215))) (node (node (node (lf 10403029131) (lf 3473791) (lf 10403029131) (lf 10403029131)) (lf 8707709976289488486540) (lf 123709085573325) (lf 132507057660081)) (node (node (lf 114910844690577) (lf 133053390143546) (lf 114910844690577) (lf 114910844690577)) (lf 12416622771) (lf 118761685926086) (lf 2072763)) (node (lf 3959644171) (lf 33539064438813) (lf 1135030266232471708) (lf 3326247)) (node (lf 10847144912192706764806) (lf 15638012041) (lf 13282196222757367775272) (lf 3514795))) (node (node (node (lf 112711552835723) (lf 138548129792016) (lf 112711552835723) (lf 112711552835723)) (lf 96218677297294) (lf 8265082710607389065360) (lf 16443662563)) (node (node (lf 12013756563) (lf 131955220676686) (lf 12013756563) (lf 12013756563)) (lf 11437260579666835849238) (lf 123709622509781) (lf 16980484317)) (node (lf 51131384569869) (lf 4228341815) (lf 106389051217826615441096736) (lf 3424567)) (node (lf 7046832169) (lf 128656552321162) (lf 1630362445917470794) (lf 3391851)))) (node (node (node (node (lf 4764852231) (lf 3473779) (lf 4764852231) (lf 4764852231)) (lf 58827831861259) (lf 12322848423588720623686) (lf 68727060930605)) (node (node (lf 11745239183) (lf 123155772080156) (lf 11745239183) (lf 11745239183)) (lf 32439284441139) (lf 6241820755) (lf 139104933028053)) (node (node (lf 47832446984199) (lf 138553901154406) (lf 47832446984199) (lf 47832446984199)) (lf 136901614297257) (lf 6241804363) (lf 3326211)) (node (lf 53328528777241) (lf 113812943986823) (lf 16242229475) (lf 3293509))) (node (node (node (lf 756688309946753158) (lf 3187075) (lf 756688309946753158) (lf 756688309946753158)) (lf 4094042157) (lf 44535523155985) (lf 70926084186217)) (node (node (lf 44533509529617) (lf 123157516910646) (lf 44533509529617) (lf 44533509529617)) (lf 133602945163411) (lf 1761367) (lf 136905641238745)) (node (lf 828750302635262088) (lf 11584834533905444192282) (lf 68725987057749) (lf 3178785)) (node (lf 1482921) (lf 7047094345) (lf 1044962122311188646) (lf 3539287))) (node (node (node (lf 11476787339) (lf 85771570872336) (lf 11476787339) (lf 11476787339)) (lf 11142112670088899674150) (lf 132505178595529) (lf 1085497268139327664)) (node (node (lf 7674638256168252850312) (lf 1753174) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12685090997) (lf 53332287348821) (lf 138554707361978)) (node (lf 12550643867) (lf 68723570745373) (lf 6510338135) (lf 3408175)) (node (lf 127005875314855) (lf 58829174317131) (lf 132506789404841) (lf 3309923))) (node (node (node (lf 774704907479523466) (lf 1245208) (lf 774704907479523466) (lf 774704907479523466)) (lf 62125695688745) (lf 5839167571) (lf 16309313715)) (node (node (lf 15944596496403) (lf 123159664394326) (lf 15944596496403) (lf 15944596496403)) (lf 101167352135846) (lf 136904298930391) (lf 1139544861982818492)) (node (lf 121506840682651) (lf 178126521466952) (lf 106390194929469984315408416) (lf 3211577)) (node (lf 11342766217) (lf 6241755211) (lf 15906726115) (lf 3539307)))) (node (node (node (node (lf 79187223900077411688054791) (lf 3228021) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 129204361732267) (lf 12322848423038629232654) (lf 139104396091627)) (node (node (lf 13892706443) (lf 136349911810076) (lf 13892706443) (lf 13892706443)) (lf 32439284424723) (lf 7852499029) (lf 1135041812513849524)) (node (node (lf 31337759301641) (lf 138554169589866) (lf 31337759301641) (lf 31337759301641)) (lf 833265998702641304) (lf 1558297154291384394) (lf 3482023)) (node (lf 10805813401) (lf 127007486173319) (lf 57731273482279) (lf 3359055))) (node (node (node (lf 900812294652559497) (lf 3416479) (lf 900812294652559497) (lf 900812294652559497)) (lf 11879686315) (lf 53331750412305) (lf 62129454063665)) (node (node (lf 82209907429036952849072136) (lf 136351656640566) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1482805) (lf 12617996333166656897094) (lf 136905574121688)) (node (lf 972878685320454280) (lf 102816351084699) (lf 139103322218709) (lf 3293473)) (node (lf 30239724216359) (lf 14564270279) (lf 66528037642343) (lf 3473755))) (node (node (node (lf 13624500363) (lf 1179664) (lf 13624500363) (lf 13624500363)) (lf 11142112669538808283150) (lf 132505178595473) (lf 1990771)) (node (node (lf 3422740499) (lf 1966192) (lf 3422740499) (lf 3422740499)) (lf 16443220149) (lf 53332287348761) (lf 68727329235005)) (node (lf 12550627467) (lf 139100906021037) (lf 6376054863) (lf 3522863)) (node (lf 127005875298439) (lf 58829174300683) (lf 136905372803241) (lf 3424615))) (node (node (node (lf 1171471) (lf 126454038577176) (lf 1171471) (lf 1171471)) (lf 97318524526737) (lf 5839151123) (lf 68727597867123)) (node (node (lf 117110136316053) (lf 136353804124246) (lf 117110136316053) (lf 117110136316053)) (lf 1515577) (lf 136903762043033) (lf 210015311609918)) (node (lf 8117414157133615939724) (lf 14228750536) (lf 123709622460577) (lf 3440955)) (node (lf 15637815465) (lf 7315628109) (lf 15906726059) (lf 3342701))))) (node (node (node (node (node (lf 1204359) (lf 3457393) (lf 1204359) (lf 1204359)) (lf 1400875) (lf 14832771277) (lf 1941613)) (node (node (lf 43433863536651) (lf 138548666662936) (lf 43433863536651) (lf 43433863536651)) (lf 132503030833297) (lf 118211795902611) (lf 68727597867061)) (node (node (lf 954862087519273109) (lf 133055940280416) (lf 954862087519273109) (lf 954862087519273109)) (lf 66524279136281) (lf 123709622395033) (lf 8658034785)) (node (lf 10738679950) (lf 47834057990151) (lf 1859683) (lf 3309885))) (node (node (node (lf 13355835527) (lf 3375481) (lf 13355835527) (lf 13355835527)) (lf 1053944579064430763) (lf 114363102478534) (lf 139104396091565)) (node (node (lf 13892968591) (lf 131953073193006) (lf 13892968591) (lf 13892968591)) (lf 102816619602099) (lf 14832836821) (lf 66528305946681)) (node (node (lf 84628054252200188107194376) (lf 138554706460786) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1531963) (lf 6510321749) (lf 3375377)) (node (lf 15100813457) (lf 1035945575462789254) (lf 1612345848116068390) (lf 3539279))) (node (node (node (lf 2885902347) (lf 3383707) (lf 2885902347) (lf 2885902347)) (lf 11879686285) (lf 62128917192777) (lf 13577380161131920359472)) (node (node (lf 97317584773263) (lf 123157785346106) (lf 97317584773263) (lf 97317584773263)) (lf 7852204085) (lf 118761685926086) (lf 1121530463204868280)) (node (lf 1946378251) (lf 1548349) (lf 139103053717661) (lf 3309861)) (node (lf 56628003266567) (lf 14027399305) (lf 66528037642313) (lf 3408225))) (node (node (node (lf 42333143965709) (lf 131951059927056) (lf 42333143965709) (lf 42333143965709)) (lf 96768768688294) (lf 123709085524113) (lf 1666395641519816754)) (node (node (lf 10403094675) (lf 123159127523406) (lf 10403094675) (lf 10403094675)) (lf 34638307581975) (lf 66526963769417) (lf 14020102025498287898684)) (node (lf 51129237069837) (lf 1135011022429913244) (lf 53332555735073) (lf 3326259)) (node (lf 3825541159) (lf 129206509461643) (lf 59930565173323) (lf 3309929)))) (node (node (node (node (lf 2617319431) (lf 3359091) (lf 2617319431) (lf 2617319431)) (lf 32438747488267) (lf 8707854109071898132620) (lf 68726792478797)) (node (node (lf 113809185431691) (lf 1277980) (lf 113809185431691) (lf 113809185431691)) (lf 1080961229026295952) (lf 133055135768722) (lf 139104933028083)) (node (node (lf 47830433718279) (lf 131956831289446) (lf 47830433718279) (lf 47830433718279)) (lf 101717107974297) (lf 8265118743802991411352) (lf 3227907)) (node (lf 1261710) (lf 12027736550504451858438) (lf 194621209395299) (lf 3178821))) (node (node (node (lf 22541666230281) (lf 3473785) (lf 22541666230281) (lf 22541666230281)) (lf 1417261) (lf 113813011087502) (lf 1135037413930401964)) (node (node (lf 26940249612303) (lf 1490998) (lf 26940249612303) (lf 26940249612303)) (lf 133602810945683) (lf 14832803989) (lf 13872528070710125068344)) (node (lf 119307817394313) (lf 11584834534455804051482) (lf 6241820701) (lf 3522841)) (node (lf 368681) (lf 7047028807) (lf 127008828350631) (lf 3424599))) (node (node (node (lf 11476770955) (lf 3506559) (lf 11476770955) (lf 11476770955)) (lf 1433647) (lf 132505178595533) (lf 132506789224625)) (node (node (lf 7674566190327676371080) (lf 136351925076026) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12685058227) (lf 14497276102) (lf 1990891)) (node (lf 10404224881745549475850) (lf 68723570860077) (lf 1135030266232406172) (lf 3309867)) (node (lf 100617059377319) (lf 8560262142083443769480) (lf 13282196226605859799080) (lf 3539297))) (node (node (node (lf 95118293082253) (lf 85772107743256) (lf 95118293082253) (lf 95118293082253)) (lf 1450033) (lf 8855378520966094717072) (lf 16443662547)) (node (node (lf 14161240211) (lf 133054732320846) (lf 14161240211) (lf 14161240211)) (lf 11437260579116744491030) (lf 136903762043093) (lf 16980484285)) (node (lf 85837127537679366701088780) (lf 4228341807) (lf 106390194929471084095537184) (lf 3473719)) (node (lf 7046897705) (lf 128656686538890) (lf 1630362445917470762) (lf 3441003)))) (node (node (node (node (lf 2617434119) (lf 3506547) (lf 2617434119) (lf 2617434119)) (lf 10994520702001000833034) (lf 100948774286038799349235726) (lf 13429734148749316948012)) (node (node (lf 13892722831) (lf 126454307012636) (lf 13892722831) (lf 13892722831)) (lf 63225610018867) (lf 7852433491) (lf 139104933028021)) (node (node (lf 1253401) (lf 131957099724906) (lf 1253401) (lf 1253401)) (lf 136901614297241) (lf 6241804315) (lf 3350935)) (node (lf 53328528777233) (lf 127008023060679) (lf 16242262243) (lf 3342661))) (node (node (node (lf 900803498022609030) (lf 3219847) (lf 900803498022609030) (lf 900803498022609030)) (lf 7315267629) (lf 53331750412361) (lf 62129722695761)) (node (node (lf 82208726765350394861289480) (lf 126456051843126) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 837769598330101906) (lf 48934106587159) (lf 136905641238713)) (node (lf 972865490711117960) (lf 12685107379) (lf 68725987057741) (lf 3211553)) (node (lf 1482925) (lf 7047159881) (lf 127558852591782) (lf 3359067))) (node (node (node (lf 13624270987) (lf 95667175669776) (lf 13624270987) (lf 13624270987)) (lf 11142049619144025096206) (lf 114912858284177) (lf 132506990543024)) (node (node (lf 7674638256168252833928) (lf 1835104) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12416622741) (lf 48934106603545) (lf 2072701)) (node (lf 102814874558611) (lf 11658900734476825231388) (lf 6510338127) (lf 3440943)) (node (lf 100617059360903) (lf 7181279307) (lf 136904835915977) (lf 3342691))) (node (node (node (lf 918820095555379338) (lf 113259898847256) (lf 918820095555379338) (lf 918820095555379338)) (lf 62125695688721) (lf 7718215763) (lf 16309182643)) (node (node (lf 46731190542357) (lf 126458199326806) (lf 46731190542357) (lf 46731190542357)) (lf 12349530290) (lf 123709622509721) (lf 1056863)) (node (lf 121506572230805) (lf 1679561) (lf 123709890961617) (lf 3277113)) (node (lf 15637749927) (lf 7315497035) (lf 130307900334283) (lf 3178861)))) (node (node (node (node (lf 9597689991) (lf 3277173) (lf 9597689991) (lf 9597689991)) (lf 129205167038635) (lf 114912858300615) (lf 132507057873101)) (node (node (lf 113811198697611) (lf 138548935098396) (lf 113811198697611) (lf 113811198697611)) (lf 63225878470707) (lf 14564368595) (lf 1135043461982617780)) (node (node (lf 48929945346057) (lf 133057014022256) (lf 48929945346057) (lf 48929945346057)) (lf 1116994424628740264) (lf 1558297154291384346) (lf 3514795)) (node (lf 10805813393) (lf 127008023044231) (lf 57731273252903) (lf 3408207))) (node (node (node (lf 1138699) (lf 3441021) (lf 1138699) (lf 1138699)) (lf 12684992683) (lf 62127843434513) (lf 13577380161132188991568)) (node (node (lf 88520417992845) (lf 138550679928886) (lf 88520417992845) (lf 88520417992845)) (lf 3825639475) (lf 12617996333166656897046) (lf 136905574121656)) (node (lf 1269787) (lf 12550824107) (lf 123709890928797) (lf 3178789)) (node (lf 56628003282983) (lf 15638012103) (lf 62129454243913) (lf 3490139))) (node (node (node (lf 7453250302387237781643) (lf 113259361976336) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 97318524510375) (lf 132506252353741) (lf 64329148555315)) (node (node (lf 5570224147) (lf 1982578) (lf 5570224147) (lf 5570224147)) (lf 16443154581) (lf 48934106505241) (lf 68726792364093)) (node (lf 837755303000948874) (lf 139100905971869) (lf 1843297) (lf 3211569)) (node (lf 819750800968704134) (lf 7181262859) (lf 1080992019110232232) (lf 3457383))) (node (node (node (lf 43431850270731) (lf 128653061865496) (lf 43431850270731) (lf 43431850270731)) (lf 132503030849709) (lf 63227757748243) (lf 66528306159701)) (node (node (lf 117110136348821) (lf 138552827412566) (lf 117110136348821) (lf 117110136348821)) (lf 31339772813337) (lf 136904298930389) (lf 8658067577)) (node (lf 8117414155484147122316) (lf 1630279) (lf 123709823844560) (lf 3473723)) (node (lf 12416524425) (lf 14027432139) (lf 130307900137643) (lf 3285391))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24ae42e82771141 0x10aa496c3c306f9 0x191a497c42f0776 0x211c3ec49319256) (w 0x24d641687569267 0x24de48085bd1211 0x220249cc4eb10f9 0x24ee490890509d6)) (q (w 0x24f604c84510855 0x244e48989391201 0x201249cc82d1055 0x16c249fc82b105a) (w 0x13ec1be49418b22 0x250e423875289f7 0x20ac4a2c82d0f91 0x1abc4a4c573128f))) (q (q (w 0x25362de86aa9297 0x1c7c4a7c84f0df9 0x1c8c42286fc92a3 0x209a4aac82712a7) (w 0x211c3e24957908e 0x1f14423884492b3 0x25762b9895b8dfa 0x168c4afc933104d)) (q (w 0x1de24b0c5bd129a 0x1f0c3a34963908e 0x25961ba81b10f2a 0x1f7a4b3c9550d5d) (w 0x25a62d487df8e3a 0x25324b5c1f305ed 0x255c3b4496d92aa 0x25be17e82f692af)))) (q (q (q (w 0x24b24b8c1f70bc5 0x25d6216897387fe 0xe6c1be83e50015 0x211c40049778722) (w 0xdf24bdc84512f3 0x20c222bc45108ae 0x20943fc48318e3e 0x18661ba86190f22)) (q (w 0x202c394c7cd0e51 0x25fe111826c92fb 0x20024c0c1c504a9 0x1c8442849839286) (w 0x6642b949858dfa 0xdbc45049878896 0x25d64ba842e9313 0x962498c5bd1261))) (q (q (w 0x674449498b8422 0x136c27588790a5a 0x224e0c885730ae2 0x1d8a4c6c1a70319) (w 0x16b42f04763906a 0xb6434f498f877e 0x1a1c1a586e28d3f 0x102432949918dfe)) (q (w 0x172432049938cb2 0x8401d499584ea 0xeec1e184ce932f 0xe94227837c9333) (w 0x1874328499b8776 0x267e24f8972933b 0x17444d0c1d90b65 0x237445088af11b2))))) (q (q (q (q (w 0x11642c249a391c2 0x269e04d800a934b 0x1f2a4d4c7231071 0x20243d149ab8f9a) (w 0x26be2328584935b 0x1d6c3d2c7cd0f49 0x26c638d876c8eb7 0x1f143dbc8470f6d)) (q (w 0x26d638f87809367 0x1efa4dbc83d0ef5 0x1edc41c49b5936a 0x26ee0a9800a9373) (w 0x114c1be49bd82a2 0x16042c285410a7a 0x27061cc8426937f 0x160a425c84b0df9))) (q (q (w 0x14041be8541089a 0x1dca4e1c9bf0a0e 0x14f41be4985930a 0x13c427d49c58a82) (w 0x271e38e875889f7 0x234c4e4c44d06f9 0x20c641886ae9397 0x1eba38fc71f0ee1)) (q (w 0x211c3d54771905a 0x21324e6c8270f57 0x1d6637e87591012 0x1c843ae49cf84b6) (w 0x1eca4e8c25b0ebb 0x1dc43d048319062 0x275620d84c113a7 0x1f124ebc1d905f5)))) (q (q (q (w 0x20f441d49d98f56 0x277627e86c093b7 0x147a4efc1f70371 0x20dc3a049e188e6) (w 0xbda3bac1b10eea 0x29c13449e3862e 0x279e3c7837493cb 0x1c5e0d887170e91)) (q (w 0x22843a4c09b0315 0x22bc005837102ba 0x56c0c449e99182 0x27a646089e913d7) (w 0x2a4f6c68f0d81 0x27c646089ef93d6 0x277a4f9c64711b9 0x277e36086c50d26))) (q (q (w 0x2a4fac09d0015 0x27e60ae89f782b6 0x5744fdc09b031d 0x27fe4fa88d293fb) (w 0x29c500c3711141 0x63a501c8d3115e 0x26dc3b54a05814e 0x28262aa8570940f)) (q (w 0x1f14505c8470f39 0x2712507c41b141b 0x20f43dc4a1188ca 0x147c509c7ad0f73) (w 0x285e37f88e0942b 0x27141be845f0afd 0x1b1450cc6950bb6 0x1f742d34a1b8d82)))))) (q (q (q (q (q (w 0x287e34786bc943b 0x160a510c70511c1 0x23741be89c508be 0x1c6c50e4a2391c6) (w 0x235c38388e0943b 0x169c3ef87b0944b 0x1db649a876c944f 0x160c213840106f9)) (q (w 0x1e82514c44d126b 0x11342154a2b905a 0x2c1be809f07ca 0x28be0ec85b6945b) (w 0x2442518c1d904d9 0x11ec46f4a3388f6 0x28d251bc6d1146b 0x16f42d34a398d9e))) (q (q (w 0x23544ea88d29477 0x28f62c4890293ab 0x181251fc2d10209 0xd840bf46238c46) (w 0x18a43284a418a92 0x291624384ca9487 0xf142f044f189e2 0xaea523c6570ca6)) (q (w 0x213a524c2d30ce2 0xac417b484f8f9a 0xf0c1e486589497 0xf0c1ff8470949b) (w 0x201a527c42d085e 0x14cc48548078e3a 0x10243184895912a 0xde41bd847094a3)))) (q (q (q (w 0x294e33e86ae88e3 0x209c3f5c8470fd5 0x24fe49f86b294ab 0xcc252bc39d0859) (w 0xc8252cc3510422 0x1902190c323036a 0x20b440943239306 0xfb23bec77d14b7)) (q (w 0x10b42178a5d87fe 0x211e423880e94bf 0x622530c6070ca5 0x6dc18f4a63833a) (w 0x7e41454a658366 0x204441e876a94cf 0x26a64d4880e94d3 0x1aca2bac9470ae9))) (q (q (w 0x1c6c41f4a6b904e 0x20a2536c82b0dca 0x1db41744a6f93b6 0x1db412e4a7184ba) (w 0xa7c1088a7094e7 0x20d43854a718df6 0x6c4001873f14eb 0x29e633f86ae94ef)) (q (w 0x204253dc4eb0d5d 0x211c4134a7d907a 0x2a06137865694ff 0x1f6a541c21104b9) (w 0xbca408c811107a 0x1c2c0014a858526 0xeec1d3470b8e1a 0x2a1e4ed88028e1b))))) (q (q (q (q (w 0x1aca544c67d0cd1 0x10aa4abc2ed12ae 0x8aa386c42f0e1a 0x20f43aa4a8b847a) (w 0x9aa547c77b151b 0xdf2548c26d1516 0xa7c19a4a9388aa 0x71412e4a958df6)) (q (w 0x1c863908782952f 0x29ea3c1c67d0dc9 0x15d62758575060e 0x20e253dc1c50b51) (w 0x28c0c64a9992c6 0x260e4c1825a9537 0x191a535c5bd14d5 0x1aca54ec44b04ee))) (q (q (w 0x25e43ce4a9f8b7a 0x191a4bcc6470f3b 0x281c174493f927e 0x2a5e37d8a96940f) (w 0x29c2550c4a90d35 0x20243f84a71838a 0x2a542f9877f1547 0x8fc1228268952b)) (q (w 0x2a9e0f88268954b 0xcba554c05904d9 0x8442f84aab853e 0x2abe41e87ec955b) (w 0x11740d64ab18ed6 0x2ad622a842c9567 0x1fba55bc64d0c59 0x17b4409c813105a)))) (q (q (q (w 0x1d5454b4ab98cca 0x204c2f94a978e32 0x2af6390832c9577 0x1fb255fc5d30ca1) (w 0x25c0d647ed951a 0x20d43d44a8d8312 0x20d43cd47a98f1e 0x2b0622c857e8f37)) (q (w 0x2282561c0a30015 0x1bdc54f4ac5814e 0x2b1e30486e6953f 0x2384564c5bb0d79) (w 0x2372565c9310c8e 0xc1c4704acd8ca2 0x2b46051818e959f 0x3cc16b84ab020d))) (q (q (w 0x2b562ac88d495a7 0x1b541a282650451 0x3bc24581b705aa 0x13441f181f3064a) (w 0x13b4279837d05ee 0x15fc00584f709ea 0x2b5e210842500ae 0x132c1c884ed06f9)) (q (w 0x27e436a4ad989a2 0xdf41f185930cf2 0xe4427a84ed0d3e 0x3bc26884cb0732) (w 0xbdc0c7805b0016 0xe9256bcad515ae 0x2b762658adb877a 0x156c4694adf89a2))))))) (q (q (q (q (q (q (w 0x63c21284d095c3 0x63a571c0ed01e2 0x2c4ff8ae580b6 0x2b842088ad715c6) (w 0xe442674ad795aa 0x133a574c4f315cf 0x127c250857f083e 0x2bae5748ad906fa)) (q (w 0xc9416a82d90de9 0x13d457182f703e6 0x15fc56b800b09ee 0x1134200840307ca) (w 0x154c46b8ae115d6 0x942164ad795aa 0x134424f897315db 0x2b5c56a8029099e))) (q (q (w 0x10bc4b9c55b11a6 0x2b5e5708029004a 0x132a577c6090c89 0x20b43ee4af18af2) (w 0x181c191825a905b 0x2374207892b0b7a 0x7c40fb899300ea 0x15e445081e10366)) (q (w 0x27405380970342 0x1bdc0c7818900fa 0x2b5c4b981bb0df6 0xe6446c8ad9089a) (w 0x23842ad88d309a2 0x235c56a84cb09ea 0x25ac0f043238aa6 0x27fc05380ed12d7)))) (q (q (q (w 0x1134191842b11a6 0x25cc2688ad90732 0x2b542ad88d315ae 0x10aa191c55311ae) (w 0xbdc15d84851396 0x25cc0f081b503e6 0x27fc4fc88d315d2 0x156c56b832301de)) (q (w 0x2bce2a988d715aa 0xc9457ac2bb05ed 0x177c14886bd036e 0x13b424284a308b2) (w 0x73c51682690856 0x234c574897315e6 0x69c005805913f2 0x3bc4ff818d034a))) (q (q (w 0x2b542ad8ad70646 0x10ba516c55311ae 0x27fc5168af38732 0x2b5c4b98ad501de) (w 0x28b6191855b11a6 0xbdc0f989c103c1 0x29c24380f11396 0xc8c516818f13fe)) (q (w 0x2b542a988d715d2 0x156c4698ad712e6 0x234c22989ca8647 0x272e029842a92e7) (w 0x62a516c351111d 0x132c56a4ad780b2 0x2be602c8aa695ef 0x25cc56a84ed15ed))))) (q (q (q (q (w 0xa42684af78822 0x2bf6253837c95f7 0x235a57fc5890b51 0x2bde57b8b018aa6) (w 0x109c053839903c9 0xc8c56a8afb0856 0x29c2154af795ee 0x2bde57b8ae09607)) (q (w 0x792582c09b1141 0x10ac4e08b030146 0x2b542ad88d312e6 0x28c4ff4b078646) (w 0x2be40c749ff91a6 0xe6400581e503c6 0x234c4ff842f0052 0x2b5458384870ab6))) (q (q (w 0x133a57bcaf70646 0x2bdc5804af98052 0x8ac1a1818e95ef 0x2bdc134860300ba) (w 0x7940f181b303e2 0xa41918ad50732 0x19f435e88e0960f 0x2c1c5704b098cf6)) (q (w 0x2c2e1de84ca960f 0x2bdc583842515c1 0xf8c2cb85b0960f 0x7dc245848706fa) (w 0x234c05381df09a2 0x2c58383230ab6 0x2c3656a8af700ae 0x154c1f58ae911ad)))) (q (q (q (w 0x2c341bb8af715aa 0x2b82586caf700ae 0xc8c58681e5014e 0x121c27684c88647) (w 0x234c46b842d12e6 0x2c1c56a855b0aa6 0xa42264c00b0646 0xc8c0c74b0d836e)) (q (w 0xc8e57b84c900b6 0x2bec264c99f099d 0xc8c5838af715aa 0xc8c0128b07085a) (w 0x16ec566432395c2 0x22824cfc6b3153e 0x7f42f04acd84da 0x237457bc6510cae))) (q (q (w 0x1fc42f886070c12 0xd44198877f0e3a 0x12a41be471d8df6 0x3bc26888d4960f) (w 0x16c587c15f0ab2 0x237c2c48a949623 0x236417d86c9115e 0x156407688d50732)) (q (w 0x4fc1e8832302be 0x2c441f788c100b6 0x2b8254ac05b11b6 0x13cc1be4b1187c6) (w 0x16c1f54b1389da 0x235457588d6962b 0x2c4458a85590aa6 0x81c1088acc9623)))))) (q (q (q (q (q (w 0x236c1918a95162b 0x22ba54ac8c11622 0x2c5e17e830705f2 0x2c4458cc05b07dd) (w 0x13d458a871c9637 0x235446b84cb0732 0x2c3c2ac855301de 0xddc1ff8b1b02be)) (q (w 0x16c09f83d10646 0x223c4608b1111b6 0x16c1f68a9511c6 0xe6c268471d9622) (w 0x2c3e0d08582952b 0x154c20083ff11ae 0x2c56588805b07da 0x23540ad89770859))) (q (q (w 0xfb42ac837b07fe 0x2c4458a871d1632 0x3bc0af471d80b6 0x1c7638e818e92ef) (w 0x1aba588c50506f9 0x238c33e866514fe 0x162453888c10d9a 0x165c45785b911b2)) (q (w 0x11cc24582fb11be 0x23842688ae3162e 0x69426984f510ea 0xf8c514857f11b6) (w 0x1bdc1bb837b0802 0x1084212807d0646 0x10444ff855911aa 0x2bac38e80a71142)))) (q (q (q (w 0x2a0238ec55911aa 0x1c745804a298c0e 0x29fe0d983248e3b 0xa4c14f82fb115d) (w 0x1c745704ae38cd2 0x2b8658984ce8e3b 0x2b8258ac2111181 0x109a570c429089a)) (q (w 0x2b844ff848712e6 0x156446a855311ae 0x13442ad88d30e3a 0xdf2570c55911aa) (w 0xb6434e4b198942 0x2b8a58dc6bd0d8a 0x1b9441c8723101e 0x203e19186f706a2))) (q (q (w 0x18242f0865311b9 0x1d446d81b3048e 0x181c460840f0da6 0x20ec37286e106a2) (w 0x1bdc35788290e32 0x22ba38cc8e1111e 0xcc415a877b152e 0x5241a882110cf2)) (q (w 0x1b3c46088db0b26 0x19ec33e88df0da2 0x228437d85330e32 0x234c4e088d91606) (w 0x223c2ac88d50ab6 0x209c54f471991c2 0x1de432c872311ba 0xc9419a81f90402))))) (q (q (q (q (w 0xbec17c82a90526 0x5241088a71115e 0x1b2c46088df11b6 0x1c6447186cd0d92) (w 0x1bec03e809d13fe 0x270446c8b031142 0x156446a855b11a6 0x238458b888f0e3a)) (q (w 0x13d4215832310ea 0x69c26984c51626 0x160c2bf81a1034a 0x156c4698ae115d2) (w 0x1c6638e855911aa 0x236a3bcc6f7133d 0x81c10885870c0a 0x1d4c3ec825d0b52))) (q (q (w 0x2c5c3bc88270e46 0x103443a88e11182 0x2c4c27b84f513f2 0x1bec2c2818909a6) (w 0x22841cd837f0646 0x1c744e088d91606 0x156c57088d300fa 0x1d4e2ac88d50e32)) (q (w 0x9bc13b865711b9 0x1b4c40788c08ef3 0x16242dd88db1612 0x1c6c3ee85a90b4e) (w 0x10343bc825b0eae 0x1284245837d11be 0x684265888f08e6 0xdfc37d87530af2)))) (q (q (q (w 0x270446c8b031142 0x271447185250e3a 0x25c42e807d15d2 0x156446a871913fe) (w 0x1d4e570855b11a6 0x3b40788af10311 0x1d4c0e288af05f6 0x2c0c450832313fe)) (q (w 0x156c46989c111b2 0x1c6438e855911aa 0x1c742ad88d30856 0x1c7627086ae8e33) (w 0x6cc14647538cfa 0x1bdc565428d851e 0x16ec102428f9256 0x71417485a705fa))) (q (q (w 0xaec17d88af053e 0xdfc19186fb036a 0x81646088df15c2 0x236c3abc6cb11c5) (w 0x1ab42c4867d0ef3 0x23842de8b170b46 0x20ac10285df0d7a 0x1c8c38d87690fb2)) (q (w 0xdc1478801100a 0x1bdc0c681a510ea 0x23741dd843106fe 0x22844fc88df11b2) (w 0x2c02c826d051a 0x116c1918ae10846 0x128c0c7871908b2 0x13b456c8487090a)))))))) (q (q (q (q (q (q (q (w 0x108c4b983990736 0x1c64469844d15c2 0xde580855b15aa 0x81646c858911b5) (w 0x1af2147c6d111bd 0x1bde2dd83238cf6 0x1af436082010bbd 0x7e40fe86c48e33)) (q (w 0x9ac136821b0522 0x1c8e112826c8e37 0x27223b4caa30be1 0x29c21747d988a6) (w 0x203e22c8426900b 0xbea415c1f303c1 0x2726076899f92d6 0x29d43c74a718312))) (q (q (w 0xb43c7c3750006 0x49407b80f50062 0x29da07bc1930246 0x2a091c295053a) (w 0x11941be412581de 0x2a5e045818a94eb 0x160254fc2b305f5 0x1602565c585080e)) (q (w 0x62a56ac5830786 0x238a570c08b034e 0xef41d14ae38e06 0x15341bd854e95e3) (w 0x153e22585728a9b 0x27aa580c7cd1015 0x8043604b17834a 0x2c2c2684b1d8d7a)))) (q (q (q (w 0x2c7e2d785949617 0x259a590c2a905ed 0x256c2b74b238cfa 0x2c9e3dc8848964b) (w 0x14ac594c6fd0a3a 0x1e3a595c5530e06 0x16da596c3d307b6 0x132a597c3c50776)) (q (w 0x10343174b3189ea 0x17cc195866a9667 0x2cde30485ec966b 0x7fc01183c10075) (w 0x2cee2e886589673 0x11f623e84750f1d 0x141e283850106f9 0x29d2588c4ff1621))) (q (q (w 0x9245994a7588be 0x1ef2599c6590ca2 0x17cc28e87f11012 0x6e259ec3d90fe3) (w 0x7440058b3f8436 0x18a41be4b4183b6 0x123a5a1ca4d0ca6 0x25243594b458d9e)) (q (w 0x13424a4c5bd09d6 0x14ac2904b478732 0x2a9e553826c9693 0x1bf24e5c05b1395) (w 0x26cc2b748499092 0x1f3440b4b4b8a3e 0x1efa5a6c7bf0cca 0x68c0c6495192a2))))) (q (q (q (q (w 0x2c0658087ca969f 0x16fe2df84470c7d 0x6124c2c98505d5 0x1eca0c2c08b0346) (w 0x2d46175871f8e3e 0x2024426c84d0df9 0x15ba3d1c41d0f46 0x18fa3d7c7af128a)) (q (w 0x17542d949458876 0x10dc2b94b5383aa 0x2d5e275856e96ab 0x7825acc5251649) (w 0x213c3d94b5b83e2 0x20f4424484f8dfa 0x1b8441dc83b107b 0x74c18982f896bb))) (q (q (w 0x2d862958b2496bf 0x63a3cbc79706e9 0x192435e4b63813a 0x21144ac856a96cb) (w 0x1ece3e687b2908b 0x1bf419a872110a1 0x2d9e41c86e092b3 0x26123b9c78d0ee5)) (q (w 0x109a5b4c111060e 0x9c2134b6b8862 0x210c3734b6d8856 0x15bc3e5c7cb0f9a) (w 0x2dc61a8832e96df 0x160a5b9c45916d9 0x2db41d34b758322 0x13d42bf4b77884e)))) (q (q (q (w 0x2dee4d9857096f3 0x2df620684090afd 0x1bf25bfc4a30e31 0x16f42d1497b92f6) (w 0x2e0e0fc82f89703 0x17642d981f30d89 0x2e1e0ea85b2970b 0x1e441ba4b898bb2)) (q (w 0x18fc54386e08f23 0x16cc01483a29717 0x16e25c7c5b1171b 0x25c42dc4b91873a) (w 0x20f43bd49718b62 0x1af241ec3310ef7 0xf8c5bb4b938ba2 0x2e5e1be87d9172b))) (q (q (w 0xdd25ccc1f70bbd 0x8dc30c47958f2a 0x2e6e4a386aa8c33 0x168c2d481e90b9d) (w 0x211642286fc973b 0x15ca3d4c7a906e9 0x1f343df4a0f941e 0x1f3603c817e8f7f)) (q (w 0x1aaa3bdc77b065d 0x28ac3ee4b9f9052 0x28ae4ad85708fbb 0x2c9e37e8b270a3d) (w 0x2e862c184a70b09 0x19425d1c3850829 0x14c0c64ba58ba2 0x106a5d4c189174f)))))) (q (q (q (q (q (w 0x7d44cb4bab86fe 0x28fe0748a3e932f 0x29024a6c7051299 0x26c391407380e6) (w 0x29062a98b488e47 0x26524c3c709130d 0x1c144b049958e0a 0x153e384854e92c3)) (q (w 0x15d2449c5531125 0x154c5b045758e0e 0x2d2e2a98b4a9693 0x25224f0c03713c1) (w 0xdc4ea49498e0e 0x1c6e04d871a93ab 0xa389c7130005 0x1c3c00147158e2a))) (q (q (w 0xe38880028e1f 0x39200ec7250039 0x1cfc0d840e58e5a 0x1c963a081b08e23) (w 0x6c2396c7430361 0x1d1c0d8473f8e8a 0x8ee3a8823a8363 0xdd21b9c78906e5)) (q (w 0x214437e43758f26 0x8ee404823a8dfb 0x1cba395c78d0e55 0x1e34399472f8f1a) (w 0x763c6801c8e67 0x1f42072c78d01c9 0x20d43cc4741906a 0x1d1641a874a8e87)))) (q (q (q (w 0x1c921b9c83506e5 0x209440e4725906e 0x1c3e412870e8e8f 0x1e42396c8250e59) (w 0x1ffc3e9474b904a 0xe3ff80028ea3 0xdd239fc7ff0e7d 0x1f0c39e43758ffe)) (q (w 0x1c4e3e187128e7b 0x1d323c4c7c30f29 0x1e2c3b0474d8f16 0x1d9e3c587668ec3) (w 0x263a38ac78b0e29 0x102455b478b83ee 0x1e461b78a588f1b 0x24c23c9c7071125))) (q (q (w 0x1c0c5a447958e0a 0x1f0e09f89e08f33 0x1e7a3e8c3d91745 0x178432c47d38f72) (w 0x1ffe31782490366 0x5245b8480995ee 0x209601282fa903b 0x259241ac40d0cad)) (q (w 0x17144b243b38766 0x1c4cf45c38b86 0x21464bd8644906f 0x12fa194c3290be1) (w 0x1072449c6af139a 0x189457b493193a6 0x27365098522931f 0x278603e813f0315))))) (q (q (q (q (w 0x109c52cc05707d9 0x9243174ab7885a 0x14825a4c6510cb2 0x5243738b619372) (w 0x2e4a5b8c3510a66 0x25ec31f4ba38d22 0x11840d58582975b 0x1541144baf8a86)) (q (w 0x2ece3e985229763 0x16ec5dac1bb0b6d 0x1c0af4bb786fe 0x2eee4a885209773) (w 0x2cca5dec2b505ed 0x2abc2f64bbf8ba2 0x214630488509783 0x2e8a5e1c39f09a1))) (q (q (w 0x296c3d04bc589fe 0x12045964bc78cca 0x2f2e3e9851c9793 0x147a5e6c9db0fb5) (w 0x284c25f49b99372 0x1efc28f4bcf8a3e 0x20ec3724bd1902e 0x224e088889297a7)) (q (w 0x168c28e87bf0fc1 0x1b925eac3d9070a 0x26e61a881491372 0x147433285e70dc1) (w 0x26b420e4bd793b6 0x141d3842c97b3 0x2f761f68bdb80ae 0x198428f4bdf96ee)))) (q (q (q (w 0x10525f0c6e5103a 0x195a5f1c63f0f3a 0x44425f4be58c42 0x2fa6012800a97cf) (w 0x1aba449c3071125 0xe045964a6d94da 0x1e243f34beb870e 0x2fbe38a87e897db)) (q (w 0x8e430b87890ff5 0x17b455187b08c2f 0xf641c28589097a 0x2440c647fb88f6) (w 0x253452a8b3697e3 0x4ea52ac67d0b12 0x6940c64bf38072 0x26e629989b897eb))) (q (q (w 0x2fde30a861312c9 0x2e3a5fcc6090c7d 0x11cc2654bfb8ba2 0x2ffe310865297fb) (w 0x300617e867b0d81 0x2f86299814917c1 0x123c601c0f1106d 0x301e52d87ba980b)) (q (w 0x13425a6cb4d0a39 0x16ec3284c09804e 0x2ca61ec8b289817 0xe3a241c7a90905) (w 0x10ec422438f802a 0x172e0f785ca8f53 0x151e2a3854906f9 0x1ff2606c5870cd5))))))) (q (q (q (q (q (q (w 0x7ac35647fd8e2e 0x1b82607c5c90c8e 0x174c2d84c118c12 0x30561cb85b09827) (w 0x305e1df83bb0ca1 0x306632b83c50ca5 0xe3e20c838f0829 0x1aac35982c70d15)) (q (w 0xfe41fa84148d17 0x11400887149837 0x1aba008c41b082a 0xa8a2e5c6ab0b96) (w 0x1f542c54c1d85ca 0x191c1fe8618983f 0x133a30cc5bd0c7e 0xfd42f64c2186fe))) (q (q (w 0x1c5c3f443f587fa 0x304633e8c109847 0x16ca612ca3f0275 0x168a613c5b9077e) (w 0xe7c2674c0b9816 0xf0c1e4899c9853 0x30b607682f69857 0x12f2617ca750b05)) (q (w 0x184c31f4c31870a 0x30bc27685809867 0x30de1dd84ce986b 0x2d2261cc397099d) (w 0x19a261dc3770ba6 0x2fb42e64c3d88e6 0xd443e58570987f 0x1f40c547cb8a72)))) (q (q (q (w 0x16c401481de9883 0xb3415d4c438b66 0x774622c2fb05f2 0xe5c27c84ce988f) (w 0xbf426986c09893 0x133c03e8baa9897 0x176c1be4bab831e 0x13e4277837c989b)) (q (w 0x31462eb85b0989f 0x15aa60ac5d71829 0x2e3a629c53509aa 0xdf262ac5b1077a) (w 0x2c6a285c50b0a06 0x17445c98c57895a 0x129c203892c98b3 0xde42ed8b1a925b))) (q (q (w 0x317630f865098b7 0x2a1262fc1f90371 0xc4435f4a8585fa 0xf1458d4c618d2e) (w 0x296c3324c6386f2 0x319e2c48c659096 0xbea634c5bb0b61 0xc443604c6b8562)) (q (w 0x31be16e869c98db 0x1764638c3150d89 0x194c0fc86c498e7 0xa2a63ac61d0bba) (w 0x10045bc4c77847a 0x6d434e4c7987fe 0x11dc5e44c7b8bbe 0x15bc4d985209793))))) (q (q (q (q (w 0x31fe218865898fb 0x3172618c47b1861 0x4fc0c44c5d94ea 0x213e4278c309903) (w 0x31b2641c52f0f1d 0xa1c32d4c6d8d26 0x321e18b86c0990b 0x2f825fcc43b17f1)) (q (w 0x67c0c54be186a2 0xe642d84c89812e 0x323604b818a9917 0x323e21383bd16ed) (w 0x32461bf85890b45 0x133a649c6990d81 0x1a5438c4c958736 0x128c1be4c9786f2))) (q (q (w 0x279c3cd83e09933 0x17742e881e087c3 0x19ac161868c8f37 0x1a541be4c9b8cca) (w 0x2f9e26e8be6993b 0x327e22581970ae1 0x328634182970ccd 0x12fc25e80190719)) (q (w 0x328e02a842a871b 0x13424a3c9470add 0xde42a54ca588e6 0x17140e085a48a97) (w 0x32a601281de994f 0x32ae3c488210d11 0x16da656c40115f9 0xf9c2154caf8b76)))) (q (q (q (w 0x32ce24584ca9963 0x270465ac4030ca1 0x109a65bc44f0ba2 0x113c5494cb987c6) (w 0x11542ed8b489527 0xddc5ca4cbb86fa 0x32f60fc8658972b 0xe644e08a590859)) (q (w 0xddc1bd850c94b3 0x32fe1c88ab68a1b 0x2d223ffc4030ffd 0x1ffc57b4cb5996a) (w 0x2adc1df8b488fff 0x330622a83770d9e 0x1aca58cc4011631 0x175c35e495592aa))) (q (q (w 0x33163c488209987 0x331e31f8b010ae5 0xa2a664c4db0ae5 0x8542f94ccb83e2) (w 0x333e24f848e999b 0x2d1a668c399099d 0x1b2c1f64cd381de 0x16c41e4897099ab)) (q (w 0x2e6e5cd857299af 0x33662ec831b0d89 0xdf2628c39318a1 0x17040e54cdb8812) (w 0x176418a86be8397 0x153c58086468b83 0x11ec25f4b018896 0x337e27d84ce99bb)))))) (q (q (q (q (q (w 0x12f2670c151030d 0x16f43234ce388f6 0x19f423d889299cb 0x29ae4a98a6a9127) (w 0x339e28e8a130985 0x2ada674c9b50661 0x30ae1bb83bd1856 0x33ae15187670f2d)) (q (w 0x1b02676c6f10d79 0x12b41be4cef8d2e 0x160c28289c499e3 0x2f2c3e84cf38b0a) (w 0x1e943f94cf587b2 0xdf4206865099ef 0x33ee2e885b099f3 0x194267ec44d1621))) (q (q (w 0x112c3e54cff8d6a 0x2dbe29c8b6e9a03 0x199c23c82e30545 0x1f5c3b1858b0cca) (w 0xa8e5fb87170e22 0xb8e37c867d14d9 0x1d8e343868517ed 0xa8a03cc40500f1)) (q (w 0xd4c1a885c90b8e 0x1abc355894d06aa 0x19f43728c110dc2 0x276c3e288470df2) (w 0xa8e3e489390f8e 0x1be42e483090d65 0x171e0a4851e8613 0x2a2e4c95b0a9d)))) (q (q (q (w 0x13dc2674a6d82a2 0x340e0d0818897ef 0x2a682ca0b0835 0xd443734d0780b2) (w 0x133c24f89749a13 0x2c92685ca950736 0x27c2154d0d89d6 0x150c29f837c9a1f)) (q (w 0x24f2689c57f1a23 0x14b45a5493d87c6 0x345e2c38c689a2b 0x9aa68cc64d04d1) (w 0x9fc1344d1b8c9e 0x347e04f842e9a3b 0x348655381e304d9 0x2852691c52b0ad5))) (q (q (w 0x2c4250acce308f6 0x16ca692c4ff18ba 0x17f432b4d2783a2 0x5540d0818a9a53) (w 0x34b6053842c9a57 0x26ce2b789b30a39 0x24c61c289311861 0x273623d89cd1861)) (q (w 0x34be2918a130979 0x1a2a506ca0d0831 0x116c2c1468b998a 0x1acc4af85a6998b) (w 0x39c0c0495f8b7a 0x7dc0f14d3182fa 0x34d635186e09a67 0x99a69bc027099d))))) (q (q (q (q (w 0x91432b4d3983a2 0x34f60a487909a77 0x15c43b0819704f1 0x1e5c1b78647181e) (w 0x254c40389ab1272 0x210c41f86130c2a 0x1b945c588391082 0x139c29c83510cfa)) (q (w 0xf213cc5bd09c6 0x2b1a309c13303fe 0x1d861a887911532 0x169241fc7df1815) (w 0x1d2421c7ef105a 0x315c35e4075848e 0x2c6c63d87189717 0x204640886648e33))) (q (q (w 0x19ec3614c0b8b52 0x315e3038644981f 0xbf43328a6905d9 0x29a635e86c50cf6) (w 0x31ee0d9827f148d 0x9b269fc64f04d1 0x6ec4214d418376 0x350e66784ce9087)) (q (w 0x8aa6a2c39b152a 0x2a4469081e30366 0x10b26a3cd2100b2 0x6b252ec80514ba) (w 0xc3c09d4d49862e 0x16454840fd81fa 0x13242164d4b84da 0xe6c54a88050993)))) (q (q (q (w 0x353630886e2952b 0x2a526a7c1d905f1 0x4c40d64a95814e 0xe6402e8d209aa3) (w 0x77a6a9c42d0856 0x35562d885b903ee 0x266c57b84030855 0x2a3e54783309337)) (q (w 0x295a6abc5870be5 0x281c1974d598146 0x1fb63f685f0940f 0x16a26adc3990b71) (w 0xe646aa4d5d86fe 0x6d40f98af49abf 0x134257acc4503c2 0x6fc53b4d619a86))) (q (q (w 0xa7c33441bf838e 0x359653e86689ac7 0xba26b3c75d04a9 0x13245a34d69853e) (w 0x25d2264c39915e6 0x133a262c49f098a 0xc726b5c3c9077e 0x35b63608b1d05aa)) (q (w 0x2b6a637c6f318dd 0x2b6e26884cb004e 0x35be57a80251889 0x16e26b8c4d31841) (w 0x1ab26b9c025004e 0x129c2654d758cfa 0x32fa6bcc4871aef 0x1b8a65fc3771332))))))))) (q (q (q (q (q (q (q (q (w 0x165c2dc4a6f94de 0x35f60e289009af7 0x10b21cac3951569 0x2ad622a8b49077e) (w 0xe9a5a4c5d10b65 0x12a435f4d7f88aa 0xa541a5832c9b03 0x14fc3ec429586da)) (q (w 0x165a6c1c5810b0a 0x16242f74d858d96 0x33f46794d878422 0xe4c4e24d89937e) (w 0x363620083ec9b17 0x6e26c7c3bf074d 0xef41d34d91849a 0x36560a9818a9b27))) (q (q (w 0x365e136833d05f5 0x29da6ccc57d0d89 0x199a031c06300ca 0x176c32840658b12) (w 0x36761c2841a9b37 0x9726cfc43f0c8d 0x280445747598eb2 0x1c2421d8cc69403)) (q (w 0x35f66be88b4998f 0x1c2421d8a0d0ae5 0x36860aa8188941b 0x15fc2c281750aa1) (w 0x368e21d88d282eb 0x1c244a24da58c7e 0x2af655e86fc928b 0x1be42968b7b0a41)))) (q (q (q (w 0x1c4c3a74b7b8df6 0x2840c64217842e 0x1f4e3e984188e9f 0x2d2a6d3c6fb0a42) (w 0x14c5f44da989b6 0xae25f4c26904ce 0x123a15cc3450da2 0x1e7420c4dab8942)) (q (w 0x36b621f83d915de 0x1be41ec8b61158d 0x29bc3564b618df6 0x8640dc4a6f8df2) (w 0x36c613f8be89b5f 0x36b26d9c6cd1181 0x2a6d6c6fb0df2 0x29ba6dac0a5013e))) (q (q (w 0x2374537c6090b7a 0x2840054db7948e 0x36ee13388a09b73 0x36f654f88c106de) (w 0x36f446f867d1b6d 0x8fc470834711b2 0x36de0dc824b048a 0x22840c4815117d1)) (q (w 0x23041b3836f033a 0x36fe204862e9b7b 0x27c26e0c6530cb2 0x99c110826b0142) (w 0xd9419c82669b87 0x280418f8a6503f2 0xc4c6db433985aa 0xb5436b82fd0672))))) (q (q (q (q (w 0x237c3688dbc8673 0x291c46e8a6f0cfa 0x6e411f82450496 0xbf4470833903e6) (w 0xb541a388d90dae 0x29960508aa48673 0x91453281e304cd 0xc6c50081b9047e)) (q (w 0xc6e16a8339062e 0x280c42e8dad11b9 0x9bc13e827f00fa 0x6e46d7826704da) (w 0x22bc1b688c11402 0x282c1ec84188673 0x14e4532c5710f8a 0x370c0c8819d111e))) (q (q (w 0x217458b88d7087a 0x28404a8a030016 0x99c135822100fa 0x230450086fb0df2) (w 0x36b60fc88af06da 0x2dea6d7c15b031d 0x9b26dbc3d9087a 0xdb44608dbd8686)) (q (w 0x370e0c78a01115e 0x370c6e2c09b1b71 0x14ac59e4dc39402 0x63c46f8a030b12) (w 0xd1423982070da2 0x2c5c0ad80f311ae 0xce416682d71b86 0x22bc1b688c11b5a)))) (q (q (q (w 0xc6e18d88d90df6 0x9fc1338243148d 0x209c35685bd11ba 0x19f42c48667108e) (w 0x1be414982b511be 0xc3c0dc88d905fa 0xc6c18b88e10626 0x23041b788a105f6)) (q (w 0x26e219cc31b18d6 0x36b646f847b0cfa 0x99c135821b1b71 0x37140c74db984fe) (w 0x14e421e85709b87 0x694447885d11ae 0x6240c8819d0346 0x205c4d5818f13fe))) (q (q (w 0x237c33e85890cce 0x22841b788c1153e 0x371e37d86f91b86 0x223c334853317a1) (w 0x1bec54f815511be 0x18245b34bd1827e 0x14ac28f88dd0f6e 0x23041b788a11b72)) (q (w 0x2354265847317a2 0x1bec37c84d309b6 0x6745164b67827e 0x371446e818d14de) (w 0x29be1b788a11b72 0x230454f806511bd 0x1abc413884714de 0x1966e386f916ce)))))) (q (q (q (q (q (w 0x68c4478d0110b9 0x6343048191033a 0x22846dc8dc511ba 0x237c54f88c106de) (w 0x1bec37c80650cfa 0x199c603852080cb 0x19f42c483d90a66 0x2a7c0aa88df111e)) (q (w 0x3714450836f1182 0x29be09f86fb13fe 0x1940c681a511ad 0xbec1498dc714de) (w 0xc4c0dc88e10672 0xbf418d830f062e 0x3bc6e2406591b2 0x169a18dc189031a))) (q (q (w 0x1a8c3ef88d51842 0x147c5a587bd09b6 0x223c46b85330292 0x6440ce81a50262) (w 0x23041b788a10636 0xbc433c86d108e6 0x19ec0dd86fb0df2 0x230219cc67d11be)) (q (w 0x22bc1b68a6f8da2 0x236433e88df0672 0xce603285e50b26 0x235c52e8db711a5) (w 0x69409f888f10ba 0x63c0c8819d0346 0x28400285e50e9e 0x2d9e50081e30052)))) (q (q (q (w 0x302a5e8c06503e6 0x2372605c38508f6 0x2a8c0d28c35166e 0x1494295881511ae) (w 0x340637d8b4d0cca 0x11cc2688afb15b9 0x162460588d51a02 0xf6420881bb11b2)) (q (w 0x235c0a48db695bb 0x68c0d2888f10ba 0x4da605c191033a 0x1a7c1bc84a90072) (w 0x371404a867901ce 0x302c0c4818d0636 0x23041b788a103ae 0x7cc56e88df0da2))) (q (q (w 0x1945e882f10d42 0x1b5c2f285930672 0x136c4a386ae95bb 0x132c299894791aa) (w 0x694098888f11ae 0x1bec37c8191033a 0x29c0f04d0185fa 0x37260c68a9b1b8f)) (q (w 0x25926e3c0251b8d 0x1b942e2844306a6 0x1f1441c86ad0ae2 0x1edc27384e31272) (w 0x4fc28f8b4b0f76 0x11cc2998dc7031e 0x3404447885d11ae 0x6440ce81a3034a))))) (q (q (q (q (w 0x1be456e88d31b92 0x6e411782fd0df6 0x1945e881f3061e 0x228219cc8d90672) (w 0x136c46a435383ae 0x2f460cb8db695bb 0xce4470831716cd 0x27a2032c06503e6)) (q (w 0x280445781db06da 0x27e41b788c08673 0x2d9e0ec81dd1142 0x76c1b689f91181) (w 0x2d9e5b38a01115e 0x280c532c43d14c9 0x235c0c7853900fa 0x68c0d2888f10ba))) (q (q (w 0x1be419c8191033a 0xce60328b670df6 0x299637d86f914c9 0x29944698cd1128d) (w 0x14e436888df0cfa 0x223c42e88d71182 0x68c0d2813106de 0x228403e8191033a)) (q (w 0x764470818f0312 0x1be45b38339062e 0xce603282fd0df6 0xbec1b782b11181) (w 0x280c05389ff1142 0xa4c199494791a6 0x1f2c45785eb05f6 0x27e4460836d06a2)))) (q (q (q (w 0x10ac2178431073a 0x1c843db8a4107a2 0x1bec37c87cf0f8a 0x234c4a3818f027e) (w 0x1f2e4c488c08667 0x35644e589f91522 0x10c419985709a03 0x234c4a3818f1a02)) (q (w 0x14e42f286fb0df2 0x63c09f8db68667 0x6440d1885d0666 0x69446b819d111e) (w 0xbec15a85969a03 0x22bc4508dc50b72 0x29926e5c36d06de 0x14e41998d0100fa))) (q (q (w 0x694447885d11ae 0x1940c8819d0346 0x309c1d143338672 0x37364fc81889a03) (w 0x2a7c2cb85b9004e 0x19419c83330bca 0x280405089e880cb 0x19619988c100ca)) (q (w 0x27a617d80ed0311 0xdbc45788a11b8a 0xce4199806506da 0xce66e28a0080cb) (w 0x6326e7c67d11bd 0x2302032c33300ca 0x22841b783338da6 0x1aba6e8c06511b6))))))) (q (q (q (q (q (q (w 0x282c49c8bab15ba 0x10f42b887c50f92 0x6440d2813111ae 0xbf437d86f90312) (w 0x217405388d30a66 0x223a6e9cdd1012a 0x374e6e98dd594c6 0x19f46ebc6cf11bd)) (q (w 0x19446d8dd31bb3 0x23641c288d49ba7 0x22bc1b683329bb7 0x236c6e988e1062e) (w 0x22ba199c18f00ca 0x23040dc836d061e 0x88c10e81f91ba7 0x374a6eec26d04d6))) (q (q (w 0x9e26e9c223043a 0x9fc17188dd0896 0xc3c18b81b911c2 0x235c457853306a2) (w 0x6941b6888f10ba 0x230446f819d0346 0x9a436986cf031a 0x7cc5b388d91ba6)) (q (w 0xbf437d86f91bba 0xccc03288db1ba2 0x23543678dac84f3 0x1bec37c859915b6) (w 0xb8c5b388d885c7 0x22bc18b88e105f6 0x3bc4f8888f06da 0x37140c180ed02a2)))) (q (q (q (w 0x9e405380a10136 0x19446d8dd10666 0x7e40f9826680cb 0xb8e032875684f3) (w 0x16e2199c1a317e1 0x352c6e14dad86fe 0x34046e54dd19b8a 0x4fc5d94dd391b2)) (q (w 0xf6423d8189083a 0x36a25d9c6fb1816 0x1ef26d4c6f908f6 0x1f0c1bf8ddd92d2) (w 0x36a446a84cb099e 0x4fc44788d70a5a 0x6440ce81a50262 0x236c2c4818d031e))) (q (q (w 0xe145d947c385c6 0x302c18d8adf11aa 0x1f0c03e80a711a6 0x6ec0ec81d711b2) (w 0xc5c47082e311b6 0x234a3e1c36f1142 0x2a440c480a71816 0x374417d800901da)) (q (w 0x237c1b788a10f86 0x238c36686c91182 0xb8e17188db00ca 0xb8c457836d1b65) (w 0x2a42032c06511c6 0x2992171c26d043a 0x189c63d47c38a5a 0x302e050818e9767))))) (q (q (q (q (w 0x23b621e844b11d9 0x227e295852d113d 0x230c42d8db71119 0x4fc0ae8db79196) (w 0x4fc0ad8db69ba3 0x2b6a6dbcdd10016 0x2841354bc39786 0x377e5b3899e9ba3)) (q (w 0x2c07682fb04ca 0x3b46ef82fa9bc3 0x13d41924de38016 0x6340f98de5835a) (w 0x313a6f3c1b705f6 0x379c068832508a2 0x2ce40f981b70482 0xbec0ec83a504be))) (q (q (w 0x252446e4451877a 0x344470843108ba 0x236403d8c4f11ae 0x64449e81a710ea) (w 0x15f41f18b029bcf 0x379c26581ad15b2 0x97c1d284510456 0xbf437d8de303b2)) (q (w 0x2ce426583bd02a2 0x37840c680ef09a2 0x19400580ed05f6 0x2b64276899a88a3) (w 0xef41d282851aa2 0x23724cdc4d10996 0xc44470899b12be 0xbf437c88d90372)))) (q (q (q (w 0x134c0f981bb02a2 0x3bc268837f0996 0x63407682fb03b2 0x6dc13e8de492bf) (w 0x544032826912be 0x132c07682fb03e6 0x634228800b01de 0x2c07682fb1bbe)) (q (w 0x2b6c0ec80a888a3 0x266e5a38dc692bf 0x11444cd8b6715b5 0x3b407782fb03e6) (w 0xf645b844518016 0x1b2446d88e31aa3 0x15e42078607168a 0x223c37d86f90afa))) (q (q (w 0x1be468a4b45893e 0x235c5a28b129a2b 0x134c24f848f1a2a 0x2d1644784730322) (w 0x6e26e3c6c902e9 0x9f44708de18622 0x6b468a80d109d6 0xeec2478dc711ae)) (q (w 0x2ce41d2837706f2 0x23044478b45099e 0x4fc03288d310ea 0x1340a9805b0012) (w 0x1144029818d0322 0x76456f847303e6 0x1f62026c2f11bbe 0xa440db832516fe)))))) (q (q (q (q (q (w 0x6b42be84590996 0x272c4978be9019a 0x1946ef81d9009a 0x54c02d80590012) (w 0x7cc2288053031a 0x9b43e5404d85e2 0x11440298059009a 0x1af43758b1a809b)) (q (w 0xe9461b8d6b0afe 0xc940d68de5099e 0x252621f894888a3 0x196259ccd6b0bc1) (w 0x10f45074b4594ea 0x236a507c6fb0df2 0x238c2c48b7f8d96 0x237c46c852b0b52))) (q (q (w 0x282c41687c50ae2 0x1be421e8bab0f42 0x32cc0c481910df6 0xbec0dd84cf06fe) (w 0x234c46b84cb01e2 0x3c417d81d910ba 0x2c05380950996 0x21726e3c18f0136)) (q (w 0x1346efc18f012a 0xdfc50788d29bc7 0x76417d80f109a2 0x23726f3c4d30322) (w 0x23644708949149a 0x1bec289887511a6 0x6240c8806505fa 0x25260c78adb090e)))) (q (q (q (w 0x283436a83d10c45 0x2d0c1be88dd00e6 0x13e40d688d30372 0x98c4a483110d76) (w 0x165417d81f304ca 0x122c24380f101d6 0x19437d8de715b6 0x2540c4819100fa)) (q (w 0x235c269818f014e 0x26c0058dc71bc6 0x8aa311c04d031e 0x80469c85b30c02) (w 0xb3419281b303f2 0x18624a4c1d905f6 0xf641c1852f0a66 0x201c20c841b0a3e))) (q (q (w 0x209c4178a0b0f6e 0x237421f85bd0d66 0x7cc1318b39168a 0x11cc07882fb0292) (w 0x23844a48adb11b2 0x1be426984ed09ea 0x1f403282fd0df6 0x217405388d30136)) (q (w 0x684447818f012a 0x1f7c2d3482f8312 0x237428f85bd0f7a 0x1bec2bf8b450a4a) (w 0xc442284a0d8292 0x30dc6b58a0d11c2 0x76413188d9074a 0xdfc17d81bb03e6))))) (q (q (q (q (w 0x32cc239848701e2 0x223c41784cb099e 0x2c46086230342 0x19404a80a70136) (w 0x1f2c0268189031e 0x188e16682fa809b 0x1943e5832503ae 0x7cc6e887ca905f)) (q (w 0x1344178a0d83f2 0x28417181b8905f 0x20bc18887cb03ae 0x1360268005141a) (w 0x26c417caa9031d 0xdb61b688ae941b 0x14b44464aa99182 0xdfc5074b39918e))) (q (q (w 0x30de26584d109a6 0x194a6e3ca0b0831 0x43407b4dd18c3a 0x1c5c3eb858c81ef) (w 0x378e1ec8414821b 0x2aa26f3c1510311 0x37140c64de9809a 0x37a46f6c9eb1bd7)) (q (w 0x2bec0148d429bdf 0xd0c368826d1be3 0x37140c7815d0016 0xd6c0dc4df39bd2) (w 0x122c16a84511beb 0x9944af8345090e 0xac417d81f303b2 0x132a228c009000e)))) (q (q (q (w 0x56c6ef4ad395a6 0x2b4a6efcde91be6 0x302c0058065067e 0xc826fbcde90442) (w 0x2c7418e4df980ca 0x1a746fc81ad09ea 0x37a436680ab00ca 0x10fc3048be29bf3)) (q (w 0x1be447188dd07b2 0xe945c988db0df6 0x133c2dd8d6b06fe 0x280c0d684f50d7a) (w 0x2f8e16c80ab00ca 0xdfc5eccbd90f79 0x2f8c1904dfb8a3a 0x377c03286cd1bf2))) (q (q (w 0xbec0538de90446 0x121c078818f04ca 0x302c0058df70916 0x37a41a18de90442) (w 0x184e1e5861297c7 0x280c471852b14c9 0x1f43668c6b11ae 0x63c132800b11b6)) (q (w 0x2f8c0d081551816 0x88c1108ddf0322 0x37b66f48ded1bd2 0x1f45018c3711ad) (w 0x1c4af8c6a986f 0xc8427a8c369bef 0x377c05584cb1bee 0x29c6f789fd0322)))))))) (q (q (q (q (q (q (q (w 0x37cc6f4815b031e 0x114418e432180ca 0x3c41a282d504f2 0x56c0c780a70642) (w 0x2ac6f68def1be6 0xc866f480651bbe 0x114666886bb1915 0x2b4c61bc48706f9)) (q (w 0xdac2a6824b081e 0x67c0d380bf0192 0x305422880a907de 0x27ac0f0818f068a) (w 0x1b34003800902b6 0xc9436886d30b2e 0x16b435e40bf83e6 0x123c251849f099e))) (q (q (w 0x22c6f284ca86d7 0x940f0800b06d6 0xcec1ad8189031e 0xcee0f983250da2) (w 0x5741b5cdf10015 0x2fc0dc833b068a 0x280417881f300ca 0x2fe6f486d10642)) (q (w 0xd140ae815b06d5 0x37a436880bf05aa 0x2fe1908a0105e2 0xcee04580910015) (w 0x280417d83371bd1 0x8042d9436b8642 0x377e2658adb1bca 0x16cc5c982010649)))) (q (q (q (w 0x133c2bf83a508de 0xdec251849f0942 0x2746ef848f06f2 0x350c5e14ddf800a) (w 0x2c5e1c0a3004e 0x1b4c2cb8ddf1bcb 0xbec1668a9f0342 0x19405f8c6b0676)) (q (w 0x377e1908a011bd2 0x377c0c4815d1bc9 0x280405f8c6b153e 0x63a6efcde90642) (w 0x37a46ef8de58682 0x2fc1908a0105f6 0xbec6f28de89bbf 0x37b61908a01017e))) (q (q (w 0x12c0c4817f0359 0x133c013800b02ba 0xcec24f84a50942 0x1aec1924def891e) (w 0x1b4c2cb85b30402 0x9c005809d15b6 0x37b46f784cb09a2 0x31ac166836b1bbe)) (q (w 0x37a405f8a9f05f6 0x2fe1908a0100ca 0x1541b5c0270015 0x2c57d82fa9bbf) (w 0x377c0c7815d067a 0x67c4af4ddf89a2 0x2b4c0c781f31336 0x56c4f582b118d6))))) (q (q (q (q (w 0x266e6ef80070012 0x69c064854d081d 0x114405483ef033e 0xc9460a837d0482) (w 0x165c11481b70486 0x63c0f986cd0da6 0x31ac243848b106e 0x240ad89eb0562)) (q (w 0x280405f899b000e 0xfbe0328de90642 0x2c012833f05f5 0x280405f818f00aa) (w 0xd0c1f78de90642 0x63a05fcde9017e 0x2a40c74343804e 0x1bec5e5841c87df))) (q (q (w 0x21b433e88688a9b 0x266e3688d60906f 0x2b4e2c08acb0aa1 0x138437d86f91125) (w 0x2f2e37d8bce9127 0x22da3d7c7af19b9 0x2f642904bcf8b12 0xf4c23e4bd98df6)) (q (w 0x1d3c50043d387b6 0x35864fc818a88fb 0x377e6b089eb0671 0x377a3e1c1970f85) (w 0x1b34471447d88fa 0xddc1bc85509bbf 0x37b621f88dc9bd3 0x2b5244ac89f1129)))) (q (q (q (w 0x165c2d94def9bd2 0x37de36986d11be7 0x37e6230846706f9 0xa0c6fec27f0371) (w 0x181436785949bff 0x1b041e48b989c03 0x2e643624e038d7e 0x380c34e84a906f2)) (q (w 0xb141fc83b29c0b 0x1b8431f823503d6 0xece38086410dc6 0x15c2703c37b08d9) (w 0x1541154e098876 0x7cc0d9827904d6 0x16f43204e0b83f2 0x12f44e984149c1b))) (q (q (w 0xafc06e8c1c9c1f 0xde453a8c3a81bb 0x30762e88652857f 0x15fa61dc5dd1979) (w 0xb5435f4e1194ea 0x1ed2709c6970dea 0xf642904e158eba 0x3866234837c9c2f)) (q (w 0xe92408c8110b45 0x386e24784cf000e 0x2eb638086091759 0x1aec10083c90bc5) (w 0x387e10885ee9c3b 0x96a710c5d90b65 0x175c1be4e238eb6 0x1ee027807a9c4b)))))) (q (q (q (q (q (w 0xd9e1b381b706d1 0x2ddc1d38401156d 0x389e57188d686d3 0x38a62a383610de9) (w 0x25a62c489691099 0x2eea715c47b19cd 0x4e21b7c36f0292 0x13844384bbb80ca)) (q (w 0x13844704e2d917a 0x38c623d85c69c5f 0xaa719c3c50bc5 0x21ea71ac0a103ae) (w 0x242271bc4db09c2 0x38e671b888509ba 0x21e647a84eb10f1 0xc8418a8e2f11a9))) (q (q (w 0x37aa717c1cf05f2 0xb400e4e3b93d2 0x106c59687a7021e 0x36442e83851b4e) (w 0x371404a813f11a6 0x6340c48dc900fa 0x38ec0dd81d911b2 0x16142c084310a4a)) (q (w 0x135c26e84df11ae 0x1bec269832111aa 0x16041e28cf0803b 0x132a190c5851596) (w 0xc84362431b8636 0x238446b83218d82 0xc6c46a84e109ba 0x134c43a8e2f003a)))) (q (q (q (w 0x3c415d401d86da 0x292218dc2d30ce6 0x28e446d4673864e 0x19a4565c5891493) (w 0x169c3ed8a7d0cce 0x63c05388d3070a 0x19cc5de80ed11be 0xa4c0dd81d911b2)) (q (w 0x19ce33d82f705f2 0x15fc70883c51731 0xf1469f85de9b4f 0x1b0433988d49a7f) (w 0xbe2339c6c50b76 0x28340054dc9839e 0x177c1df83cd1c6a 0xbec0c780ed1b72))) (q (q (w 0x283618a83110372 0x1f843d283d90839 0x38be2dd85890b46 0x52470083d117b1) (w 0x99c47182490a66 0x38bc46d821d0d96 0xbec1c282b511be 0x1f46e280a711a6)) (q (w 0x235437d88d9141a 0xc440dc81a1111e 0x367a506c673062a 0x19ac1378815100e) (w 0x28e42c388df04ce 0x16e414982b5043a 0x251c1d182fb1b96 0xb8c0508dc5014e))))) (q (q (q (q (w 0x17442eb871b11ba 0x1be419385bb141a 0x6e40d3885d11aa 0x251e33983150622) (w 0x1b2c51c89b911c5 0x16cc3368597141b 0x2f6633d86fb0df2 0x283637d86f91419)) (q (w 0x148c2bf83d912e5 0x1b540a486eb0d2a 0x1efc46d86fb064e 0x237c33d8665102e) (w 0x283446d858908f6 0x2f6446c88df0cf6 0x2f660d0888f0d7a 0x38be1bc837b08dd))) (q (q (w 0x1bec23d8bc70fa1 0x2f6446b4e3b8b12 0x19c417d4bd991aa 0x235c4a386bd17b2) (w 0x25cc1e88b028ce3 0x18245b08b7111a6 0x1b3c46d81490a66 0xd4437d86f90d22)) (q (w 0x251c50686d4928f 0x19ec46a832711ba 0x1f4682494791c6 0x1b8c13483851072) (w 0x1164303824311a6 0x9fc32c86530862 0x1be44718351128e 0x19ec46c88d50df6)))) (q (q (q (w 0x10c471d8972928f 0x1b2c46f857f11b6 0x251c34786eb0d2a 0x236446a867b0d6e) (w 0xf6440288d2941b 0x1f843df852307a2 0x16240a4847b0b4a 0x1b2c36488db11be)) (q (w 0x11642ef4b618df6 0x2dc6053842d078a 0x2c07780e70965 0x1f469f818f0436) (w 0x10c42bd841b1b4e 0x11ec6554d058df6 0x5cc16580670a3e 0x19e292813f02e2))) (q (q (w 0x98c20d86571bd9 0x181c033818f00fa 0x15fc29286e50dce 0x1e943df89db1a0a) (w 0x1f8c3f087db0e66 0x2dc446983850b4e 0x363c5b088e306a2 0x1be450686bd0b76)) (q (w 0x238446a81910df6 0x69c42e81a1111e 0x75c033c8d90376 0xc440dc867103b2) (w 0x238446b8673062a 0x138426b84dd09be 0x741b684d311aa 0x2b041d242cb90ea))))))) (q (q (q (q (q (q (w 0x123c0db83790522 0x2fa433b8dab0576 0x16427588d7034e 0x371400588e1031e) (w 0x73c0ec81d70d82 0xbdc17c831b01e2 0xb2c02684cf0996 0xdb419384d310ea)) (q (w 0x21e447e401d803a 0xb4c17a404d9c72 0x19c64d486e28597 0x99a3f1cbcd0b49) (w 0x18b437a487980aa 0x1f2a47ec37b0a7a 0x269a00ec327003a 0x26a65dd818d01d2))) (q (q (w 0x238426d8cdf11a9 0xddc1e683c10d8a 0xbe40e781d70072 0x2b7447043c189a6) (w 0x129425884cb0d82 0x6741e0813b147e 0x26a417b84d30346 0x235c17c82f703ae)) (q (w 0x1f2c03284d31552 0x37121e0c01d064e 0x2fd45dd818901ce 0xf043e589a9834a) (w 0x7600e832709a6 0x9aa1e0c09f1aa5 0x141c4d7487990f2 0x7dc1354a3f86ee)))) (q (q (q (w 0x27e40c74b6183fa 0x363c69f842c96e3 0x2ad61bb8ab49777 0x2f360538b710da9) (w 0x337e06684fb0359 0x2a9412486f51799 0x2b642518291090a 0x1164226857b0fb2)) (q (w 0x2f36053818d019a 0x34161bb83ed125d 0x148a6a9c5dd1b81 0x1bec1ec85891bba) (w 0x30fe1c08c3e9b4f 0x143a6eecb130b09 0x1e326f6c37706f6 0x12b4637478d8492))) (q (q (w 0x36ae0778daa98df 0x2bba03cc05100f1 0x11546cd4aef8e02 0x1e0e37f87829c73) (w 0x3372563c701158d 0x87468e4cdd8ab2 0x1f462ad87d09c7b 0x30c2629c55518a5)) (q (w 0xf0c6154c318ab6 0x331e2ab8cc69857 0x311a704c7091c11 0x1c245fc4c47800e) (w 0x213e2ad884e97f3 0x1d821e0c0050781 0x6cc6a947618e02 0x30fe1c28c3e9aa7))))) (q (q (q (q (w 0x2c8a4b6c70512d9 0x156c59e4b238dfe 0x1ea638487a8967b 0x34ba4e6c55b1399) (w 0x15646734d2f8ab2 0x36963848da499cf 0x2e6a707c55d1c1d 0x944af4b9b8e0e)) (q (w 0x2f562ae8bd492bf 0x314a2dfc7090b7d 0x15545f34c538e06 0x338e2ac8ce297cf) (w 0x382271fc4f915cd 0x1c146084e098aae 0x1ea62ab87a89823 0x2852594c55b1651))) (q (q (w 0x15744984a158ab2 0x33d62ae8cf49263 0x38aa52ec0a714b9 0x15743fd4e2b8ab2) (w 0x2eee5538bba8ff7 0x18b230cc7050c31 0x21420d462d8486 0x39062aa8385087a)) (q (w 0x20c2721c1d71889 0x191a418cce30cfa 0x1be41378263195e 0x391e23d8d149c8b) (w 0x283c724c07d031d 0x25042c88b8c9c97 0x2e362c485a49283 0x63c726c0051771)))) (q (q (q (w 0xa42d68d329c9f 0x1bec37c8b6e9ca3 0x23cc21e886c96df 0x215421e88909ca7) (w 0x2dbe1a88b6e9cab 0x17472bc2430455 0x2c0c13485ff8bfe 0x745b74e59814e)) (q (w 0x99c43c8e5696df 0x396e1bb862e9caf 0x397646f87fb11a9 0x7417b86c9017e) (w 0xdb400582a906da 0x63a72fc8d311b6 0x26c1348e6180b2 0x397c19387cb1cc7))) (q (q (w 0x76446c8e590c0e 0x75c31381cf0372 0xdb421886571cae 0x265a72fc3270f96) (w 0x34406983770346 0x90c115804f0c5e 0x265e72b809504d2 0xaa42f0831105ed)) (q (w 0x399631781b906ee 0x133c2c280670ce5 0xe943508b110926 0x73c0ec85e106fa) (w 0xdb419387cb03ae 0x16243f187828ce7 0x2ef444788df06a2 0x238419281a10a4a)))))) (q (q (q (q (q (w 0x176c4d485851c22 0x18a433983790792 0x398c0058e65036e 0x217421e843911ae) (w 0x73c0eb88d9132e 0x395c46981bb03b2 0x196432b85bb1cb2 0xc9c3e5843106da)) (q (w 0x19ce72f88e311b6 0x1f8e469843d10b9 0xddc120819f00f5 0x17841e680d501a2) (w 0x10f442e809504d2 0x73c3c58d2d11a6 0x1f8a03dc43103b2 0x1ec13580a7012a))) (q (q (w 0x10c4694826680f7 0x90633983270f96 0x37a23f1c3850b4d 0x29342c28e110342) (w 0x7640e785e106f2 0x235c32b861d0482 0x1f2c218836d00f6 0x2a03dc673064e)) (q (w 0x9ac13481d7044a 0x2f940dc42419b8a 0x2c8417c81cf132f 0x26a43108de09353) (w 0x31fc03d85dd0cae 0x10c43e586730482 0x26a203dc36d064e 0x188432c85dd1bc2)))) (q (q (q (w 0x1f8c46c42418cae 0x24cc17d81bb03b2 0x265c46a88270552 0xbf405f82010d66) (w 0x16ec00e86f91352 0x195c72c88d30cb2 0xc9c3e5824111c2 0x6ec135424186da)) (q (w 0x373c357467380fa 0x8042fe86528d5f 0xbec10e82cd0372 0xc9c3e5826705f2) (w 0x16ec5ff499786da 0x1f7c18885a70372 0x12f441887b111c2 0x6ec00e86fb0df2))) (q (q (w 0xdb40ec88d9039e 0x235417e83270f96 0x180c1344831817e 0xe1446980a7085e) (w 0x28e446f883106fe 0x235436588e30d9e 0xdb40ec88d9017e 0xfaa418c3270f96)) (q (w 0x9a470080a707fe 0x2c840dc8621043a 0x265c0ec81cf1062 0xdb400483270f96) (w 0xf6449842418482 0x20c603e80a711a6 0x234c4cbc7a50fa1 0x363c2d28a5d0fc2))))) (q (q (w 0x236425a88db0b76 0x2400385890ca6 0x236413581bb11b6 0x2f96077818e9353) (w 0x194c35b8bff8cf2 0x2ef415a8065064a 0x373c4d488de9b9f 0x8ac2c981b70486)) (w 0x9ac13481d9039e 0x2419387cb00f6 0x4d4c24106da 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(8,1012735900909727103666564030482),(14,5973205051),(27,95),(38,1117015867252736089),(49,15717511525130361974661126),(50,12416393279),(51,11551246600748210628586048676429993487625207323817606820388923),(57,9334975834338937225364),(58,797222905616375946),(60,111611974123661),(61,1085464272655867963),(95,14429921343),(110,1378133375638200343),(114,130869245464505973024653331),(123,46524764892700989860755427303318700039),(126,7969952807180618113160),(134,4206317070397085155368),(145,17833685210871661313736710),(146,116008879734918),(186,76170628643448889009602715),(194,84672664182923),(216,222104838832168),(223,31131758528153741401669642),(229,727942899128487870845396770822),(258,128658296430691),(267,17531121683048928624328710),(285,128452353101016640017219596),(288,8892389086207324708923),(316,101716571013289),(326,131953275027600),(327,1532018),(330,11585118260682304167978),(337,7160000111673110308158931550593053),(348,56826413423925238221193362),(351,9298244509318174744777),(357,1103483076057931942),(369,6862977020473640075402),(388,113643491664796120766554137),(397,134704335896755),(400,1121520016770400416),(401,136904768684149),(404,109411771653769707727052827),(409,10268844167),(412,100065357193279),(413,9799082127),(417,13355925639),(425,100616522227758),(435,138551150198940),(436,579425459774610575093317304454),(437,109411206029450),(438,12214329403),(439,38689094629925842594422813),(441,1751934893556154414),(442,220457719136328),(454,6937391252185562137352696987500616),(455,6775131975356348764950071230414920),(458,1085481323139809415),(473,63145794036037720617211347521329856569),(480,7933036814229268979851),(489,3210107311030276784134),(496,32039633624114613744893962),(503,7600842269375557877894),(506,1630361895557636173),(552,9187519004480523329721),(555,116562259992721),(568,1080987070167130256),(574,102816552321087),(577,34457559077345613054541842),(610,977399330801049742),(612,127008023109774),(632,118211795427475),(637,119311441690777),(643,123709622419609),(645,136903761952921),(646,1117015867454570701),(675,139103053611165),(677,1008927826257715356),(678,27808319472989616575340558),(679,106389641527148872540094481),(698,299616551934913576221182001177),(735,13577312604388663763017),(736,1121530463137489065),(737,36573880323514957748928556),(739,12765570287955020832797),(740,316946805790553200695659724817),(741,7627077366491404415415201427030088),(767,130305752514731),(777,119309427933321),(779,33853944816845430664527933),(780,61147003124512628533347499552801423432),(785,101717107974310),(790,1080994218401956011),(824,13688060632172052971580),(825,96768767614991),(837,62476312257366017395436919340032163912),(847,1135043461982617785),(855,113647955844436297746415672),(891,136903694131305),(894,237503102304318),(901,213856219643910),(902,8486466158039661658246),(903,218254266155014),(904,213308745809960),(905,222652312666118),(906,224851335921670),(907,224853617901608),(908,623997044361407791259610415304),(909,75264487681039784630943883),(910,113643749955257344492765209),(911,2810167),(912,3547451),(913,129204361674891),(914,216057524879400),(916,3514641),(917,3547409),(918,218256548134952),(919,3547417),(921,3547421),(926,3318049),(927,220455571390504),(928,3187043),(929,3187015),(930,3186983),(931,3252597),(932,96218006110347),(933,218258695880776),(934,3350823),(935,11745362055),(936,3285347),(937,930969599781064652067789275161),(939,1925244),(940,38689094494803009225408526),(941,2744623),(942,3547439),(944,309519165923766777377276010522),(945,37783396502006285545832488),(947,3350835),(948,1914089222441615402),(950,2548015),(952,3449175),(953,3547447),(954,172077059768360),(956,1015914),(957,38689094494810157191938074),(958,3039547),(961,14020088512500852293692),(964,222656742391880),(965,136355079839911),(966,130307833077937),(967,3099395317538511470598),(968,94905289007684416478355482),(969,12987471686730588627024),(970,111227595520068409375907920),(971,224306009833544),(972,563003285641347104),(973,9187564044322335940742),(974,3023183),(977,38689094571379048176926734),(978,3514703),(980,4169401060405654708286),(981,3383639),(983,2596433184796368979648639913951254),(985,3514711),(987,3383643),(988,3416411),(991,3514715),(993,32342344698860637201244174),(997,12483674175),(998,4462635249165255837419295248351370),(1000,12322906983028797079631),(1001,12802463769505168965646),(1004,123709286916303),(1006,2941263),(1007,3481959),(1009,13208337187767973437478),(1013,3383659),(1014,1364650067902414890),(1016,32342381659918725506744362),(1021,34760602292582300919717967),(1022,200664362090536),(1023,623996742093032377856596467912),(1026,113813011087535),(1027,3481969),(1028,623996742093032377856596476104),(1031,1085491219147604166),(1032,35063091988392191936053318),(1033,3039595),(1038,11585118262331840020509),(1042,100617260490887),(1045,1035929630799093894),(1046,3449191),(1047,96218408665227),(1048,52895780894917895257784407),(1050,1085489020191482032),(1051,9298248963432396005392),(1053,209465555796030),(1054,38689094494810157191872538),(1055,128457260727661745998151750),(1057,1634898480936575074),(1058,38689205319407381657550910),(1059,3383667),(1060,228707009282110),(1061,230906032537662),(1062,233105055793214),(1063,38689869442724232757370942),(1064,316950433158366405036788400176),(1084,96768768655499),(1097,37783396492984789552783385),(1098,138553498763357),(1103,138548934877277),(1142,1080977166776803345),(1150,626471413208890032881357258924),(1161,9150621011629736509529),(1173,95667176218673),(1174,14832836817),(1175,113813011112078),(1176,34760417739564374207053838),(1177,3383655),(1178,68009899709672679297040544),(1179,9150621011627119288416),(1180,3449209),(1181,9150666047626010296409),(1182,1058459725644292241),(1183,316949224232533276310196650032),(1184,73450914556265487358607560),(1185,3383599),(1186,13577312604388730871887),(1187,2810232856964625230004633863303080513412489245),(1188,614088081814653423152880877706),(1189,2596448045819348736853068325781536),(1190,13872496542763753201752),(1191,235304079048766),(1192,190773858123838),(1193,227057741840446),(1194,38690090808160015501213752),(1195,2596448042192239092483072089964566),(1196,38689094494809606832078874),(1197,194072393007166),(1198,38689205319405182097276960),(1199,532377693099126095157325324426),(1200,36574286196931022469922886),(1201,3383611),(1202,3099395317540793450536),(1203,38690090862203211029659704),(1204,316947410622438425180156444710),(1205,8486326530506415726726),(1206,36574286196931022201487422),(1207,12282380345),(1208,9150666051479267770566),(1209,123709286916174),(1210,977397681265098894),(1211,950361786426810506),(1212,12359895052267089952816),(1213,202868486029374),(1214,3023121),(1215,1058448728514674830),(1216,91277699689437103546294314),(1217,13613976375965979557902),(1218,38689094494807957900247062),(1219,106389641527148872540037137),(1220,11677458491),(1221,91277847263391892245962766),(1222,15100682382),(1223,76473708761179823231574216),(1224,14020088512500382261301),(1225,132506722082992),(1226,13577348635934796931113),(1227,15827788357033611886671),(1228,14430118089),(1229,118210789073042),(1230,1139543212648366288),(1231,1035928531555958918),(1232,1044962122311065775),(1233,8338468814851498491950),(1234,1085491219751624864),(1235,96217066496134),(1236,72844274547802569926238267),(1237,3514721),(1238,3481935),(1239,1085491219751575712),(1240,3449143),(1241,316941969976585270538791370784),(1242,2842939),(1243,3416379),(1244,38690238436155800303394845),(1245,86322065850502),(1246,10537361542),(1247,1139534415280070816),(1248,1040449725382910154),(1249,1139534414675706009),(1250,139103322218696),(1251,3481903),(1252,8486326528306117238918),(1253,114363102093451),(1254,34760417739564374207053850),(1255,38689094494803559316766734),(1256,15975159617400802164750),(1257,2810191),(1258,64685131804301781553561614),(1259,127005875388591),(1260,2892119),(1261,3416445),(1262,1121530462063755417),(1263,9187573042176412975271),(1264,10737639439),(1265,136901480038553),(1266,113811266068650),(1267,213310893555784),(1268,100616455323795),(1269,12550668435),(1270,1139547611231617208),(1271,102815075745926),(1272,87970192343098),(1273,13577884572536523063344),(1274,113809252540550),(1275,102814740201606),(1276,12550627462),(1277,11745312907),(1278,12550791307),(1279,9799065678),(1280,12215238719),(1281,100065155334207),(1282,13892968602),(1283,153522700935649406041897353242),(1284,106390194929469984248299552),(1285,3383631),(1286,2776776292156514056647325332607038991517573149),(1287,240186966904296145429062623246),(1288,1139543211977187537),(1289,2842967),(1290,4243165516503265624090),(1291,16644055165),(1292,76473745672688418151997656),(1293,9335174030110500782264),(1294,1896072624640409638),(1295,1139547611231748312),(1296,16644055153),(1297,8301989706252201984112),(1298,16644833409),(1299,1544791853705510950),(1300,132505110683697),(1301,38689205319407381120532512),(1302,85770296074299),(1303,1044962120432017583),(1304,1040432130981970062),(1305,1089997560506671187),(1306,16241057875),(1307,12550070355),(1308,15771295827),(1309,13208413754460270542886),(1310,8634085096041432768608),(1311,1085491218744606873),(1312,1558314197057093658),(1313,1085495067505434797),(1314,118761685950611),(1315,9150670557827942449320),(1316,7114252371),(1317,102816686727315),(1318,132505715417264),(1319,72543814295617704243101838),(1320,1135039063399211180),(1321,113643749973274493660627000),(1322,309521584070648513799190675530),(1323,1040445877024571527),(1324,8634116676221453066444),(1325,3449203),(1326,1053956125547159690),(1327,1053956125546889354),(1328,132506721845357),(1329,10537353369),(1330,264948488252753762155782873102),(1331,833263249520951440),(1332,41376927422658410936198717563786805270),(1333,316949224232528776009641082936),(1334,86322065784966),(1335,1990714),(1336,8486326528306452783238),(1337,11474154062865580212238),(1338,132506252378321),(1339,1918659564040838266886),(1340,113643749955256794804297784),(1341,13208332681418425950255),(1342,3416435),(1343,1116994424494465176),(1344,132506990542897),(1345,91277847263391892178780174),(1346,100616454479923),(1347,3121521),(1348,13651153631026661179442),(1349,1053944579265749130),(1350,8265073675916987793551),(1351,11179006164834193850394),(1352,8633913992245169733770),(1353,132505379938511),(1354,118211392954503),(1355,87971266175115),(1356,3121467),(1357,13892845703),(1358,111225898279992692725637137),(1359,133603213631654),(1360,1117027414004408500),(1361,3481963),(1362,103915594293390),(1363,96218677321870),(1364,12483739711),(1365,94904919870141509616984090),(1366,13355929156954310008879),(1367,3416427),(1368,2974007),(1369,72846045714492562034884760),(1370,9298244509316563935374),(1371,1053956675907190982),(1372,35063092006408789468790858),(1373,1670894292203814954),(1374,38689094494810157191938090),(1375,1085497268072218825),(1376,1085491220020134095),(1377,113809252540554),(1378,13892706350),(1379,14020088508102268911676),(1380,136905573990505),(1381,517970588640927827),(1382,93469629595694),(1383,136343267500057),(1384,13892796551),(1385,9298172441827256565916),(1386,123709823721632),(1387,94018982756491),(1388,1013428127752904908),(1389,1035946125889749135),(1390,117655865139289),(1391,1035946125889749126),(1392,123705394077835),(1393,16912490593),(1394,13624262795),(1395,118761685901513),(1396,123709488226505),(1397,1013428127551553739),(1398,936862535235461255),(1399,13577366650333239574576),(1400,977398780709625990),(1401,1040449725315760270),(1402,73148498426729119146459270),(1403,9150670557827942711496),(1404,118761685573767),(1405,118211594215559),(1406,121510599164104),(1407,13208386729563971436582),(1408,2596428235151942711924780267995153),(1409,114363102478511),(1410,9597706286),(1411,134704738697416),(1412,1044953869195321459),(1413,14430126281),(1414,1080963428250878096),(1415,123709823778973),(1416,136904298930380),(1417,123709622509772),(1418,102261762416683),(1419,123707608735891),(1420,121510196502728),(1421,9298280542513307254996),(1422,136905573990569),(1423,133056142303399),(1424,101167352160403),(1425,37783396492988639521259576),(1426,38689205319407381657403424),(1427,4722789871817656352794),(1428,4722848418612812308542),(1429,563003285238792254),(1430,3099408829990284967942),(1431,127007620407462),(1432,136904298914002),(1433,9298244509318241820880),(1434,7505387856700126030729720984199195),(1435,13356005721448725102666),(1436,1008908581582118970),(1437,1121528813870252208),(1438,3948044635120364806186),(1439,810744151671111819),(1440,8523206506205483950226),(1441,8892375597952793968813),(1442,1085495068646342832),(1443,127008023134415),(1444,1121528813870399654),(1445,38689205310397982976507930),(1446,35063091961365645966852170),(1447,10268844174),(1448,12654745688531666354198),(1449,1085494518957400233),(1450,871548476862227118711013711904),(1451,871548477747684348347361263641),(1452,66797874337091978355261472),(1453,1035925232752582790),(1454,38690238436163497690366014),(1455,100616656593031),(1456,128104850071694),(1457,13892796555),(1458,9187577559523492823249),(1459,127004801458239),(1460,316949223531480426020239458329),(1461,113813011087441),(1462,114363102478471),(1463,37782916796560885403615261),(1464,12550520966),(1465,1085491219147604103),(1466,123709823778849),(1467,8486466158589753508040),(1468,1121520017039089872),(1469,29319402938007560204296218),(1470,130307229155533),(1471,2072682),(1472,13208413754460270772294),(1473,100617193595046),(1474,1121523315976634537),(1475,1044962122311065769),(1476,1121523315976364201),(1477,9298280542513307295960),(1478,13208386729564038815782),(1479,8560329705974331457736),(1480,1040455772629418119),(1481,1121530463808970968),(1482,8671005660219488985293),(1483,71032878418060948539039944),(1484,1080992019110232231),(1485,299616552193190518950048956448),(1486,891425031574052344718489616454),(1487,15348267596606889328728),(1488,123709354016928),(1489,9187573055923462799573),(1490,1121528814205984976),(1491,10738688139),(1492,1310859),(1493,100953275899619967203147855),(1494,37783101309060161110409278),(1495,123708816728209),(1496,1053937981860438159),(1497,9335169526511208620205),(1498,127558852591655),(1499,127000640020519),(1500,837755303000883335),(1501,576949579437753854169768378502),(1502,133603012305043),(1503,76171514199766513923891408),(1504,1878060425422848074),(1505,1089989317122711687),(1506,9187573055923462873301),(1507,1508769654561849426),(1508,4243124979158011674630),(1509,27808540869951695685369878),(1510,4746640985259643775978931530039430),(1511,8486321992267675230262),(1512,32342344698860637201317905),(1513,38690238436155800974508092),(1514,264950604278852041717978906703),(1515,567652471836961082712777695863900117631058),(1516,41377130286399058367003377117625311291),(1517,69521130771167260804972683),(1518,579425459516329135913662243016),(1519,70730646913614396473835720),(1520,63145348290971402350547985948245188637),(1521,64986588887817544514371647),(1522,14161174670),(1523,12618009843415447429145),(1524,792729753094414482),(1525,3210111814629904146450),(1526,198467486580808),(1527,198463056855046),(1528,10738606215),(1529,534850550051423518200243028102),(1530,15100747918),(1531,123709488152729),(1532,111225787599529900205940815),(1533,75264524642109967228846280),(1534,14497275987),(1535,9003105606936472739982),(1536,136903694131257),(1537,1035943925054292115),(1538,8929260076152112210094),(1539,3039579),(1540,118211594018951),(1541,11745312903),(1542,1666456664415027250),(1543,1121523865061097589),(1544,114852565094406983399596124),(1545,1085494518957547718),(1546,1121523315976626377),(1547,132506990485703),(1548,132506990485680),(1549,12322848430735546228806),(1550,1121528814205984944),(1551,222108463186019),(1552,14497275975),(1553,198465338834984),(1554,65289816507437976481112200),(1555,127008761258150),(1556,127008090284167),(1557,1139543211440201929),(1558,101167351947411),(1559,1085491220020101280),(1560,12618090917005236035663),(1561,111225898334040836526440525),(1562,1085491220020125856),(1563,968389932053233811),(1564,127008090284233),(1565,1121528812326559913),(1566,1666447868389384242),(1567,297137346941367964621597106216),(1568,10738679823),(1569,8560329705972183711912),(1570,1089973376687325330),(1571,1089998115900416135),(1572,136904701567177),(1573,136905572950073),(1574,1121528814004502732),(1575,136903762043084),(1576,1121523315976560841),(1577,12987070831177098764368),(1578,8560329705974532849870),(1579,13577871061738244931632),(1580,76171514204273961841959128),(1581,9298280542513911234761),(1582,8892389116998885998797),(1583,101716906614956),(1584,1139547610493149365),(1585,9298280542512233455817),(1586,38689906390261073732845630),(1587,316947713149059253364725530686),(1588,127008761233513),(1589,102816619479187),(1590,1121529912375042229),(1591,134706416558269),(1592,1121523865061089449),(1593,1121523315305275561),(1594,9335174030111171870889),(1595,797232803033186448),(1596,1121520016703463627),(1597,9150670557827942441133),(1598,316941969976585270538254155802),(1599,132506721845329),(1600,1310747),(1601,28110329535414449461084166),(1602,8892393620597372199057),(1603,1121530462130856089),(1604,113809990828177),(1605,1044962122311327951),(1606,113810192154769),(1607,8486479672687237652682),(1608,13208765036330985783399),(1609,1121515068766748853),(1610,118761685901447),(1611,9335174029561080512725),(1612,134704336044232),(1613,921139219441970303187357958226),(1614,1139547611365736648),(1615,871548477452536443168008413201),(1616,13651153627726985224245),(1617,936862535503929483),(1618,14430027859),(1619,13208413748962376736809),(1620,819750800968704143),(1621,36272091640008665385730100),(1622,121510599155912),(1623,127006881923177),(1624,1058460275534053515),(1625,133605160050835),(1626,9298244509318241714379),(1627,9187564043225576104141),(1628,1058460275534569670),(1629,76171514199766512648708300),(1630,1085495067505270953),(1631,128657290551497),(1632,1135040712935071945),(1633,1121530463137759433),(1634,1013430876330262673),(1635,34156139369260888915304480),(1636,871548477747684348347026112544),(1637,797232803100287120),(1638,13355924648406880313355),(1639,133055471313042),(1640,127008090284239),(1641,1040449725315375251),(1642,139101912785034),(1643,9150666051479267909830),(1644,1121523315305160857),(1645,130306356682952),(1646,1540294300385599510),(1647,554662729758605772966828712092),(1648,87971467518094),(1649,1540294300385599558),(1650,111225898316026437949849648),(1651,3394592767815082098710),(1652,12802319643320634392602),(1653,207996898847108949220239237138),(1654,9335174027911947329752),(1655,1139547609419415733),(1656,134705007132872),(1657,1139547610023592096),(1658,32342566118349514568499279),(1659,2974031),(1660,8892375600151817486536),(1661,1121528813870399686),(1662,1121520016837714127),(1663,9187582063123053093072),(1664,69823804974949734867583110),(1665,15100780698),(1666,1053956125748215946),(1667,94018647244934),(1668,114852675792881974466011165),(1669,118211392684167),(1670,316949223642192432153032392729),(1671,936862535503962251),(1672,123709890822301),(1673,1013428677374443677),(1674,29319698121941536576086042),(1675,127006881423459),(1676,8892398111550401233038),(1677,8892380097151891718286),(1678,1085463729074946190),(1679,932356186829086859),(1680,8486322025257252274310),(1681,106390195055573523063570512),(1682,9187564045425740357849),(1683,1044962122311000233),(1684,1085496716772638891),(1685,123707608768654),(1686,114363102445743),(1687,3247018815225405685786),(1688,8117414157133615882380),(1689,1049465169229701254),(1690,940873120095347690419899826265),(1691,118761685377159),(1692,1040428282691272873),(1693,1085497266528559277),(1694,11585118287070851620893),(1695,70428415436174596618125454),(1696,96218677100583),(1697,1089989321485238418),(1698,1089989321216376967),(1699,579425458483194356600140841094),(1700,75263897245622235187871888),(1701,8633913992245169840270),(1702,114852675792886373519163437),(1703,127005942538415),(1704,316950432973898964299625750557),(1705,9298280541963685331113),(1706,8523413684433464967302),(1707,1630427866859126826),(1708,127007553347719),(1709,1040455773166624934),(1710,1612398074918617126),(1711,69823804979453883109982342),(1712,102815075778694),(1713,13651113095329265180727),(1714,1878064824006098994),(1715,15975159617400802197542),(1716,93695994050526330485137446),(1717,15638126793),(1718,9187577545776375971992),(1719,73148498426729119146459279),(1720,14429134919),(1721,127008760782983),(1722,113643749973274493660758072),(1723,121510465020114),(1724,121510465020051),(1725,1089999768187879590),(1726,8486511180284925698087),(1727,72846267097940547285344390),(1728,1121523865128444088),(1729,1013428677307007133),(1730,16980525283),(1731,109412029912708484048576559),(1732,1139547610023583904),(1733,9335092956520846581959),(1734,128657693171850),(1735,1049465171377447046),(1736,71333560143779537458888844),(1737,1035947225669755014),(1738,87971467477131),(1739,6899906538517589876878),(1740,9187523507529992044705),(1741,1121528814205796553),(1742,100949106390486919353589774),(1743,111225898279992691517685777),(1744,12550668445),(1745,113257281757265),(1746,13577731441903123890273),(1747,2332742054721214647060409623035930),(1748,299616249703458676412715892762),(1749,133055739748507),(1750,127008760971335),(1751,12550561934),(1752,8892118868581959295122),(1753,2072634),(1754,113811198722191),(1755,38884097439371284972358231204972412960),(1756,1085463729074913426),(1757,96768433111086),(1758,842269348727054478),(1759,1135037413930442924),(1760,9298244509318241452204),(1761,11745312914),(1762,11745247375),(1763,15237433987234829778958),(1764,101167352111273),(1765,70730683735021855814705211),(1766,12550668422),(1768,1139543212648366256),(1769,38884503231179817178768200543723053115),(1770,10336018460),(1771,1925234),(1772,129201005863029),(1773,126458199138375),(1774,1013428127618662560),(1775,1532028),(1777,12322906978080524984390),(1778,12550824078),(1779,10738704531),(1780,138553297805468),(1781,11745362066),(1782,1008925627905581208),(1783,1135030814645682332),(1784,1089989318532022407),(1785,1089999768255258790),(1786,851283145991192733),(1787,127558852501670),(1788,123709286916241),(1789,60147527928089909834366990),(1790,1085466478122492072),(1791,132503232192687),(1792,1062978720112394410),(1793,9187577558973266985127),(1794,623997044361407791257462669479),(1795,8265100726655300206736),(1796,12987016787981905813536),(1797,1053944579802652841),(1798,111225898316026438285582384),(1799,26599578134329822517215302),(1800,1085491220020134100),(1801,9335174027362191507637),(1802,2810159),(1803,12765628835850359529498),(1804,1085484072456257681),(1805,599232500218713724553526886600),(1806,131957033476281),(1807,13355929156955920621615),(1808,1121523315976249510),(1809,12359597778953730048014),(1810,1121524415823773900),(1811,16913268865),(1812,9335151509361906786461),(1813,4243165515952637394966),(1814,9150404799260976144438),(1815,1080981022584717456),(1816,104576326571191325155614749),(1817,1117024664621293736),(1818,891813343278465159),(1819,1008889887535603799),(1820,1121528814205788361),(1821,287236849679589294734957994047),(1822,1085496714558021774),(1823,136903627759817),(1824,100949106403997718168330257),(1825,8929061901823173083271),(1826,7464498722290323568234386653052991),(1827,284755528733781922761511510042),(1828,1261583),(1829,381314851798005559256995332113),(1830,102265051635847),(1831,102265051529351),(1832,128106460790951),(1833,9298086833846011830353),(1834,7600761199081552486428),(1835,8744810635517526139046),(1837,1135037413930377388),(1838,73147907779596203298848847),(1840,11476779147)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2523580,get4 s2523580 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2523580 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6ec2dd8e570ca5 0x236c2c485a90b46 0x106c3d0882d0482 0x234c1c2807b00fa) (w 0xc9c3e589a9014e 0x348c46b4dcf8df6 0x238c34886b7168a 0x382c16c86c9064a)) (q (w 0x2ef415a867900ca 0x12f42398dcf11be 0x1e8450587710f8a 0x23642c983850836) (w 0xdb400e86fb0df2 0x234c03e824100f6 0xc9c3e589a9014e 0xad42cb8c2680f7))) (q (q (w 0x7646e582fb0746 0x12d44d480a700f6 0xdb400383270f96 0x29c56f407b8482) (w 0x3c407681d9031e 0x235405f82f705f2 0x1f2c1b6800700f6 0x3984005407b864e)) (q (w 0xdb4134826b03ae 0xc9c3e5807b1b8a 0x2c0c6bf880480f7 0x26a616782f68483) (w 0xbdc00580f115bd 0x11cc56f4d23817e 0xaec00381e09aff 0x373e1d284ce9b97)))) (q (q (q (w 0x37860ec81cf148d 0x380a2f0ce5b0bc1 0x396617c8e0383b2 0x380c0058693167d) (w 0x9ac13481cf03ae 0x63a59fcbbd1b8a 0x18245b7888f02a2 0x251c4474b6f8322)) (q (w 0x1f2c5b788d70342 0x2c0c688e3064e 0x9a410e821b11b6 0xc440dc80bf11ba) (w 0x76435b868f062a 0xc9c3e58b3f03ae 0x340a5b7c36d00f6 0x397e4478e5b82a2))) (q (q (w 0x1f144c388d7128e 0xe1421f841b1416 0x2546e288d310ba 0x23645b7807d014e) (w 0x237400e86fb03b2 0x2fc46a806510ea 0x1a3c18a83110372 0xc9c3e58b3f0d6e)) (q (w 0xbea4a3c36d00f6 0x398e6e28b6f856a 0x161c33c4e6584d6 0x20b425e85a908e6) (w 0x10fc20d87a10ee2 0x254469885d070a 0x7437d807d014e 0x2a733c3270f96))))) (q (q (q (q (w 0x87410d859317fe 0xbc44a38e6704d2 0xc4418a88d50372 0x1ec46e8b3f017e) (w 0x76446c81d70376 0xdb419387cb1cca 0x12f456585a8928f 0x106c3d08771105a)) (q (w 0x2fc46c88d5070a 0xbec17b81bb03b2 0xdb403e801d0df6 0x234c04a885d087e) (w 0x2b2e19387cb014e 0xc9c3e5801d1061 0x236c2cb8dd31063 0x6e4133821d167f))) (q (q (w 0x2fc18a82f111aa 0xaa405080a71cb2 0x251c46f8acb06da 0x1f2c6e2807b11ba) (w 0x38ec46d4bff864e 0x38144af86cb11aa 0x26c0ec82f111b2 0x234c04a885d087e)) (q (w 0x3c41b682a9014e 0x371446e88df1596 0x23624afc3270f96 0x236c2cb85b31062) (w 0x1adc46a81b9043a 0x99c17c80bf062a 0x237c565836d0552 0x371403d88dd128e)))) (q (q (q (w 0x257c5ff83270f96 0x251c03d8bff0cf6 0x257e10e81b89063 0x369c17b88db0622) (w 0x16400580ed08f6 0x73c0dd818f027e 0x76446c838503ae 0x237c19387cb06da)) (q (w 0x20c41358269128e 0x348a4a3c3270f96 0x251c46a818f00b2 0x75c0ec82690822) (w 0x1f2c1b6883104d6 0x34141d34947864e 0x8745ffca5d1597 0xbdc5f183110372))) (q (q (w 0x16400580ed02a2 0x73c0ec818d031e 0xc9c3e5836d03ae 0x341602e870c97c7) (w 0x9a44a38be311a5 0xc9c3e5883104d6 0x75c6838be89063 0x2fc17b82f901da)) (q (w 0x9a40eb8d06928f 0x2f8e0768dc504d6 0x16c683c60307d9 0x34b4402826907fe) (w 0xdfc1c288d3014e 0x1acc41389330b4e 0x2d9c17e88d90b7a 0x1be417d82f70376)))))) (q (q (q (q (q (w 0x23545f188e1003a 0x20c403d88dd128e 0x251e1b683270f96 0x223a5f1c3d11a5d) (w 0x1645f44dd3832a 0x38164a3818e97d3 0xdb417c80651291 0x1f2c4188e050136)) (q (w 0x18c05c4949864e 0xc2408782c7023a 0x223c43a86ab0d66 0x6840d2872b1272) (w 0x275446b87a70f42 0x23541c28e4b0836 0x1be446c8d230b7a 0x10fc1b6801d0df6))) (q (q (w 0xc9c3e58a0511a6 0x2522031c1890322 0x36442e806303b2 0x371404a80a10136) (w 0x23844a38e0500fa 0xdb419388dd0f96 0x165a031c83100f6 0x309c2f1407b8c02)) (q (w 0x2c840dc411d8b66 0x24542de89288613 0x20c661681888bc7 0x7640eb8d4315bd) (w 0x252604180bc928f 0xbca1cac0a30729 0x75c00549d58552 0x14b463e4c2785f2)))) (q (q (q (w 0x67c447814918fb 0x1bec37c818d0322 0xf444c48095003a 0x38164e58a049a87) (w 0x21744698d431605 0x10c4225843b1312 0x11d435080669a87 0x6dc69783bd064a)) (q (w 0x76414888d5074e 0xbdc17d81f3017e 0x4fc0af800701da 0x6345028bf50342) (w 0x34b4581837f07a2 0x112446988d7014e 0x74193885d087e 0x18cc4c4806306da))) (q (q (w 0x235a033cd430862 0x19c04a8e3b931a 0x632033cd431312 0x38144694e4b8136) (w 0x392c0d3885d087e 0x26246a1843111ae 0x381616e86be9a87 0x239a033cd4300cd)) (q (w 0x34ba6a1c861087e 0x2544c64e4b88f6 0x3ee07d8180931b 0x1afc732c2d305ed) (w 0x39a61a887829ccf 0x249648885bd1249 0xbca718c5251c61 0x1be449f42f383ae))))) (q (q (q (q (w 0x19c031826f003a 0x2c0eb82e2927f 0x26246e2836d064e 0x171c5638a489cd7) (w 0x54c44783510a66 0x200c4ed88010f6e 0x1bd435c8a0c9007 0x238c36488df1c62)) (q (w 0x63c0a98803111e 0x1edc4d5898711ae 0x7437d88011016 0x924122806510ea) (w 0x28c4735827d10ba 0x6e44c4823d1b8a 0x18c0fc836d0622 0x369a401c0bf11aa))) (q (q (w 0x236c23d88d3070a 0x4fc02d86cb0e1a 0x23647358005031e 0x6ec05f88d51462) (w 0x26246e2823d04da 0xc440dc86c911be 0x261e03181f906da 0x2bbc46d8ae51c01)) (q (w 0x19c137898711c6 0x37145188e6b0492 0xc440dc8989047a 0x200c03181f906da) (w 0x261e57788e29007 0x26240538b3f11a9 0x34042dc4a0d91be 0x211c51c866a9493)))) (q (q (q (w 0x23540338e451002 0xad450688df0526 0x29c524858705f6 0x6e4193800905c6) (w 0x18c4c481f90622 0x2fc401800706da 0x2bc45078bd895cb 0x2924572837f0b56)) (q (w 0x9f442e80bf003a 0xbec15a807d000e 0x2417180a711a6 0x7e418881b9064e) (w 0x27a40c8898900c6 0x383a2d5c36d1006 0x38041c283d11472 0x7450685ab11b2))) (q (q (w 0x8f405f88d500ce 0xbec15a80070492 0x2417180a711a6 0x7e418881b9064e) (w 0x26241b680631006 0x200436489868b57 0x1f447258a0b11be 0x18c137801d07b2)) (q (w 0x2f8a4c3c38500ce 0x261c46d8e011472 0x2c224c3c01d070a 0x238c46f89b91622) (w 0x1b2c3678a3907c6 0x234c3868bbb17fe 0x5444478d49130e 0x23640c7818d027e))))))) (q (q (q (q (q (q (w 0x242d5826303b2 0x9f41248803000e 0x235418881b9047a 0x1be405f81f911c2) (w 0x2624031836d0df6 0x309c6168a048b57 0x261e63081b89007 0x2c0c1248a511a7e)) (q (w 0x398455383e71c02 0x13f46124a0d814e 0x3340d684710072 0x6344e58153179a) (w 0x2a9c17b818f197e 0x283405380051cc2 0x293c36244719006 0x3344c480a70c66))) (q (q (w 0x293e20f8d9900c6 0x2adc5ed83bd0d89 0x2eec0c683e5149e 0x398450684710e1a) (w 0x234c0538803000a 0x18cc4c4806306da 0x238c3478e5888e3 0x11ec40088df15de)) (q (w 0xe143e88e0f1416 0x18c137836d003a 0xf6403386331312 0x2b7c18d8e028d1f) (w 0xc9c17b82f903ae 0x2836319898906da 0x315a527c25f05f1 0xf443d88605100e)))) (q (q (q (w 0x28e42ca8e0f097a 0x1a3c46d8a4f0d9e 0x104450688d5070a 0x1bec37c859908e2) (w 0x18c137836d003a 0x2362238c0671312 0x26241b684711a9e 0x23d2238c5ab11c2)) (q (w 0x148a2d5c90719ba 0x236c239868f87b2 0x92446a8e0109a2 0x69c4698291070a) (w 0x15cc02d88d7100a 0x4fc6168191184e 0x28ec1bf818f031a 0x202c3db89331356))) (q (q (w 0x97c2de86471002 0x23640dd8263039e 0x1bec37c8d4f05f2 0x18c137836d003a) (w 0x11c403386331312 0xbec0ec88d880cf 0xc9449f82cd0b7a 0x19c17e806503f2)) (q (w 0x1a844c4806306da 0x19e446f406788e2 0xdb431182f888e3 0x2374141827f0372) (w 0x188e031898900ce 0x16cc524864f1605 0x24fe1ec85f29017 0xdb44c481d90c45))))) (q (q (q (q (w 0x293e15582f6941b 0x2dea404c4311011 0x5440c6888f0322 0x10c422c800b11ae) (w 0x201469683d100b6 0x4fc03388dd1312 0x337c09d4ae5831e 0x6341688153035a)) (q (w 0xe405f82f71006 0x107c1dd844f0482 0xa14506836d08b2 0x2374141827f0372) (w 0x63c031898900ce 0x1be463e424195ca 0x2fc17b42d18df6 0x2ffc51c8d2e95e3))) (q (q (w 0xf441548af111aa 0x9044e58b030016 0x744698ae506fe 0x9fc0dc8a0d06da) (w 0x262403388dd0506 0x9060c7813f00c6 0xb6436785930cf1 0x1de2572c2a9177a)) (q (w 0x392c50a83d90a66 0x3bc5724b3f803a 0x223c1c28b3f11be 0x2c691815111aa) (w 0x6e450688d906da 0x19c46e828304fe 0x63c09f80631312 0x34ba572c2410822)))) (q (q (q (w 0x164c1ec867908e6 0x23541c286cf11b6 0xaac17b8af105b2 0x283446c836d003a) (w 0x2374141827f0372 0x76031898900ce 0x123c4a383790749 0x251e4c4836d0922)) (q (w 0x235259fc385167d 0x237c4a38b3f15be 0x54c136888f003a 0x2624572800900b2) (w 0x63c09f8a0d11b2 0xbea00ec2410822 0x746e282630552 0xa0c13f81b906da))) (q (q (w 0x18c4c4806711ba 0x18e29588e2803b 0xdb400e81d70c45 0x128c265401d9312) (w 0x34604c80d080cf 0x932120c5431625 0x25f405e436d80ee 0x251e15381b88c47)) (q (w 0x23ba4bec4a30d39 0x247a434c869087e 0x22724c4c9230cfa 0x19f445e4a0d8a66) (w 0x22ce71688b295cb 0x327a59fc57d191d 0x2bba5e6c6fb0df2 0x9a2543cac7150e)))))) (q (q (q (q (q (w 0xa9c1a24bd9850a 0xa8c2b74be386b2 0x55e0ab8344984b 0x165a616c2b305ed) (w 0x31f62dc8c578da6 0x2d5a64fc0530015 0x2bba37dc6fb0df2 0x138466e4b57887e)) (q (w 0x1a5425386c099bf 0x348e01282f89a03 0x37026a4c47b17a9 0x76417a45e18bc2) (w 0xbe40ea89469b33 0x20ec3c1494785ee 0x4444ab483b8dfe 0x202a4abc30709c2))) (q (q (w 0x28c41358a9100ba 0x311c0ec8a49014e 0xa7c175480b8b2e 0x19c6338866685d7) (w 0x369e18883150371 0x262a6a4c5891a91 0x1fb600e82110fda 0x162470f88130ccd)) (q (w 0x17446214813853e 0x741b888ac9c07 0x387c55882e89c5b 0xa7c1b88589038a) (w 0xfdc24b8bec9563 0x199c1d781ed0b9e 0x16942d485f30cd6 0x16241088ab104aa)))) (q (q (q (w 0x1dbc55187df138e 0xa7c174876b14fa 0xdb23b5c371038a 0x1c1c515436d845a) (w 0x21cc3838d0c8edf 0x214a558c037118e 0x25720cac197032a 0x746b44bed8e0e)) (q (w 0x71412a876d1a1b 0x231c48189010422 0x1db67168907116a 0x35a612c875b0831) (w 0x1bf2716c3d10be1 0x117432c4d679ace 0x74380884c9c63 0x1dee00e877a9c8b))) (q (q (w 0xbba725c4a90d3d 0x1a5c5124e59853a 0x11ec6b14e619c4e 0x1a243b388229ac7) (w 0xc82152c2c3054a 0x1d9e0d283218a12 0x3161e380c50071 0x6340c480e7026e)) (q (w 0x1540258d90878f 0xe141ec890c9b23 0x2372735c41b0832 0x7144864e6d9256) (w 0x39be12d898b1172 0x2f62738c6091c3d 0x6dc53f4e73812a 0x1c0421f885094ff))))) (q (q (q (q (w 0x33a667485209ceb 0x30ca73bc5350f11 0x14d43cb4c338882 0x139c5aa45358a6e) (w 0x39de29b8e7696ab 0x7325c8c1db1721 0x73612a82590026 0x1c5a69acd350ad5)) (q (w 0x185473cc3050602 0x39f60aa8c889cf7 0x73638887450399 0x17ba3a2c0950315) (w 0x14ac2b84e7f9546 0x3a0e04f82689d03 0x9aa742cd731491 0x2a5a743c0a503ae))) (q (q (w 0x744a94e8982a6 0x3a362e886be9d17 0x16ca710c1d11c41 0x90c6e04e8f8b76) (w 0x39fc7224e91983a 0x16ec5304e938c12 0x3a563b98d0c94c3 0x281274bc45b0b09)) (q (w 0x6942c24e99827e 0x4fc0c74e9b88b2 0x1b9c2f585209d3b 0x3a7e5e28a748bd7) (w 0x3a06380844b1d01 0x171a750c0251a65 0x125c3464ea38a5a 0x30f633d8c3c9d4b)))) (q (q (q (w 0x3a9e61784ff0b01 0x2aaa754c4ab0301 0xa7c3bd4aab803a 0x3ab61a687109d57) (w 0x37461008dd11c15 0x3abe00e852d1455 0x3ac633d84d31725 0x16942d483af0b9d)) (q (w 0x3ad6206837c9d67 0xba275bc657149a 0x190275cc305037a 0x84455e4ebb8c12) (w 0x181c60e4abd803a 0x281e00e8a069d7b 0x2c4275fcb110b09 0x150e2c185850a86))) (q (q (w 0x2a4a760c62506f9 0x3a943354ec38d2a 0x2cbc55f4ea58cce 0x19041da85cc965f) (w 0x173611a82390c8a 0x160a762c61d0cad 0x3ada763c1a708d6 0x116432c4eb7894e)) (q (w 0x3b2e4e285809d93 0x195c32c86291899 0x38662318e18989b 0x8441964ecd989a) (w 0x37461418dd09d9f 0x99a768c5890cd5 0x1bd2769c8790456 0x165a76ac525068e)))))))) (q (q (q (q (q (q (q (w 0xf243604ed78d92 0x3b6663086970bbe 0x186a5c3c201170d 0x11a432c47fd8ffa) (w 0x2abc2f945d38ba6 0xbd276dc5891092 0x2ab217ac2cf05aa 0x2c442c04aad87b2)) (q (w 0x14fc53a85429dbb 0x844547898a9dbf 0x3b863cc88e2951f 0x16da1acc3591be9) (w 0x10f44784df586fe 0x3b8e2b7857109b6 0x944772c26b1141 0x946137807d0376))) (q (q (w 0x3072773c4d31695 0x9b2125c24b048a 0x136c4354ee9814a 0x3322771cee30ade) (w 0x3322775c89d1caa 0x3bac29c89291ca6 0xf3401c4cc99dc6 0x217c21d88669dc7)) (q (w 0xa8c5e6485f91da 0x17642db42a38a72 0x23b626e887490cf 0x19625e6c52b17a5) (w 0x2f4e22e85dd0512 0x864775c27d04d1 0x2b3e56788749ddb 0x9aa6fac1bb1be9)))) (q (q (q (w 0x273a777c281039e 0x7c462149cf838a 0x3bce1bf8ce29de3 0x3bd60e2838512d1) (w 0x31fa77bc43b12b9 0x21442e4c7f8b76 0x3bee12d8ef991a6 0x234c46d87d111b1)) (q (w 0x22a461888a49dfb 0x12c408248a39146 0x14ac43648a581ce 0x3c06203846c9dff) (w 0x1c2a781c70b0fed 0x104c290851d01c6 0x3672209c089010e 0x358a711c1c51c46))) (q (q (w 0x2242782caab0efa 0x75417c4f078292 0x3c2e2e886c49e13 0x1b8437283fb0c2d) (w 0x3c3600283a48c2f 0xbba787c30f149d 0x1cc40a74a7394e6 0x1c3e071814f8e1e)) (q (w 0x6e2398c1c50fc5 0x11ec33547e38632 0x19ec6b14f11853e 0x3c56295891c9e27) (w 0x3c5e0a5814d0e25 0x25161bf8c691289 0x36b2186c7750619 0x1df419a47758376))))) (q (q (q (q (w 0x223a3bec6f90cd6 0x134c7794c698a5a 0x3c663128ba49de7 0x2e3278dc23d0371) (w 0x136c4b34f1d838a 0x3c1e78388c29e3f 0x3c8643b84eb11e1 0x10f443584eb10a5)) (q (w 0x214e2b785711e42 0x2152435c31119dd 0x6560ca886f0332 0x33be44384eb1251) (w 0x15cc2b7852b1ca5 0x214c2958cee9ca7 0x221c26e88fe90a7 0x214e4298e529e47))) (q (q (w 0x15c4790843b1275 0x221a790c55f0ade 0x211477f81990a56 0x21162af804d10be) (w 0x1aaa77fc6cf11b5 0x212c49c8b5d0c6e 0x1a2e24e868a8c6f 0x5fa792ccd7099d)) (q (w 0x2c8c48f406b80d6 0xe647924f279246 0x31140148af49e4b 0xdfc6524f299806) (w 0x3c9e7938920994b 0x371e3e2843d1b8d 0x132c26883bd0a25 0x3cae1cc89748a27)))) (q (q (q (w 0x19e55080670d35 0x2ada796c5d51b81 0xe644e086570806 0x26ac31b856a9e5f) (w 0x111c3454637929e 0x2c944b688270882 0x1a2e2de895317da 0x220c33e852b0c6d)) (q (w 0x18de44388851102 0x220617b86770995 0x25ee13b897b1b3d 0x78254ec5bd1539) (w 0x18542df4f318052 0xc2c3bb873f06ea 0x25344aa86850d0e 0x20042de8c33104e))) (q (q (w 0x372c17c430b92a6 0x9dc580437585ee 0x1dde3048b5c8c2b 0x25360ea81fd0b65) (w 0x226a580c4a50275 0x257242ac8550896 0x2312422c85f108a 0x248a44dc87309ba)) (q (w 0x2a2e4c86d0b92 0x6340a9886d9a46 0xbe2491cbbd0312 0x25b25aec00b03ba) (w 0xcec0c64dcb8cfa 0x3cd604e84c89e67 0x14c0548cd30015 0x312669c189031a)))))) (q (q (q (q (q (w 0xb7c45240c5803e 0x22963648cc085bf 0xcba660c24f1cd9 0x74198432f803a) (w 0xcd600e83348663 0xdca196c01d0659 0x7440e4373803a 0x262e00e898a903b)) (q (w 0x378a6cec55d1b39 0x154c7514de38ab6 0x3a260cf8e889cdb 0x30ca733c3111ccd) (w 0x155c5aa4c338e02 0x2d563828e0c8aaf 0x2a3a706c5531d01 0x1c1454e4a8f803a))) (q (q (w 0x26a616a89a8953b 0xf1a674c01d19d1 0xdc44e743c7800e 0x256600e8958939f) (w 0x39ba4a5c7071295 0x15647354e6f803a 0x6be0d785cc8ab3 0x20f22e6c7031799)) (q (w 0x154c3d7483d803a 0x15762ae8ef48f5f 0x2f82539c37114e5 0x746db4bcd803a) (w 0x1e8e2ad87a297c3 0x34d22aac5551991 0x156c2094cc98e0e 0xbae00e82ea8827)))) (q (q (q (w 0x3ae22abc7070aad 0x156c70b4d3586e2 0x36de00e8ece8ab7 0x2142631c3c318c5) (w 0xa1c76648518e02 0x154e2a985cc9c2f 0x388a2aec3710ab9 0x10f420c45cd86e2)) (q (w 0x381e1bc8e069c47 0x2dc2735c20704ad 0x21526f8c1831be2 0x2156592895d0a5a) (w 0x1852740cc411315 0x8f411446158b7a 0x2b6c7278ade9d47 0x3b360a488989d73))) (q (q (w 0x634029883110d9 0x29f45eb486d8312 0x166c3324bd78f72 0x1eec49c8a5b0d56) (w 0x166e23d851f142a 0x2a767c83116b9 0x2e842884ef59d12 0x201c5aa4f378b0a)) (q (w 0x3cee299888c9e73 0x3cf64aa8b230bc5 0x3aa629f8ea90b01 0x241c48588951075) (w 0x1404617490b9212 0x4327a0c5811e7f 0x182473889951322 0x264621f8d9c821b))))) (q (q (q (q (w 0x225a4cac1490ec1 0xac40054f438292 0x178c33e89249e8b 0x1f244a589390d66) (w 0x17222f1c54f0896 0x231a2e4cb250a56 0x2492359c8c509b6 0x1ab2462c9551e7a)) (q (w 0x178452349258766 0x23164628f268bc3 0x2dc2793c68b1229 0xbe461381d70136) (w 0x3cf657880bf0562 0x3d1e70082610855 0x19e25dcc0531771 0xad426885af1c96))) (q (q (w 0x2c24589e91966 0x6240c680531772 0x2ee63ae898a8b5f 0x39a27a4c4d317f9) (w 0x8444ac4e698a66 0x1b6036840e9e97 0x248447d84db1209 0xdfc0dd8a3a9243)) (q (w 0x3d3e042898a9e9b 0x21b2612c5391849 0x73c43c4f51817e 0x220c2de8d749ea7) (w 0x244c677893b104e 0x220e462895309d6 0x2a462c43b1b39 0x185442e49138116)))) (q (q (q (w 0x228430ac8d911ba 0x237c612888e9aeb 0x35d474488dd11c6 0x62c045885c984b) (w 0x57461281910332 0x1722612c00b10ea 0x2c922e4c55f009a 0x237a6bace89113e)) (q (w 0x2a6e5c8e31b96 0x13461285c91aea 0x66442e45c98abe 0x358431b89131aeb) (w 0x13461285c90322 0x23722e4ca4b0abe 0x1f2c31bc8d91b96 0x20ac6358c249227))) (q (q (w 0x244c2e482fd1106 0x2a2e4c55f009a 0x372e2e4891393fa 0x252c41b85e31311) (w 0x63c502809510be 0x372c525815b05fa 0x178e2e4855f009a 0x27ac0c88dc51ac1)) (q (w 0x17242f188378322 0x178e00e88c08b93 0x157c02686370b92 0x230400e86368b93) (w 0xacc4b58a9e9ac3 0x2a7e36885c892d7 0x197446e87991e4d 0x2a7c793c5e31b97))))))) (q (q (q (q (q (q (w 0x2a7e2af804d0b92 0x21127aac19f0311 0x157c026808b013a 0x29c40054845831a) (w 0x230400e8191108a 0x3d5e54f85c90da2 0x379c0c680950329 0x747ab88450016)) (q (w 0x2a7c0c886d11182 0xac461245c98b92 0x172443a84eb15e2 0x2e6c5b588d2908b) (w 0xdfc41b8a9f998e 0x29542c4896107a2 0x13ac2de86090cfa 0x237447188df11b6))) (q (q (w 0x2114369887511b2 0x2116158899e906f 0x24ec43f86090765 0x1a9c27584e319de) (w 0x18dc40088390d52 0x1b4c2af89531106 0x29421d9c6d1106e 0x9a4700842b0492)) (q (w 0x1aa611283e7013e 0x18dc41bc4eb10e9 0xecc79388838bc6 0x29c45d4800a9277) (w 0x2b6a49dc93b0322 0x6240538dc501de 0x24ec6e58191031a 0xecc2e488830bc6)))) (q (q (q (w 0xa8c45443b3906e 0x215c44488ab114e 0x6240c2819d0c2a 0x292c005418582ba) (w 0x6220c2c065030a 0x6446e642a3993e 0xdfc54f4185830a 0x1624304896107a2)) (q (w 0x236c2de867d14aa 0x1b4c46c88e311be 0x6446f545c991ba 0x6142e480651496) (w 0x11cc40841858766 0x16f433e858906fe 0x237c46d84cf0996 0x1b4c46a88d911c6))) (q (q (w 0x61426984db11ba 0x17260d189ea830b 0x249230ac1850c6d 0x236c2de867d0c12) (w 0x1b4c46c88e311be 0x20e4413880109c6 0x11cc633463792a6 0x248436984cb122e)) (q (w 0x18dc4878989123e 0x157c0c2861509a6 0x6ec54241858da2 0x28ec33e86690d5a) (w 0x236447188df0b7a 0x18de04a8b4e8c2b 0x311242bc1851ac1 0x1852441c2fb01e2))))) (q (q (q (q (w 0x212c4138a7d105a 0xdfc23989531092 0x235426984cb099e 0x61442b85e309b6) (w 0x7ac79c461591ba 0xc2c5358e450c12 0x236447188c111b6 0x178c08b82e10d9e)) (q (w 0x23741d981850c2a 0x215e03288808617 0x279c0e3814b0e15 0x1efc6198a3b0a3e) (w 0x14ac4a788070fbe 0x2c2de8e45007e 0x228446c88e31182 0x11cc65984e709c6))) (q (q (w 0x215c26584cf06fe 0xc2c26984db11aa 0x6161d981850c2a 0xf4446984311a1d) (w 0x14ac5958b29175a 0x236447188db0b7a 0x32cc0c286cf0016 0x235442b84cb08e6)) (q (w 0x185418584d309b6 0x1b340c2c8dd0766 0xece29687ae8617 0x230230ac0950359) (w 0x63a185c01d0616 0x22064fc88578116 0x27e4444c097031d 0x22a632e8af4914f)))) (q (q (q (w 0x21d2047c08f1961 0x6440c448ab9aea 0x25c6348f209243 0x2a7442e81a31eaa) (w 0x6244a987c51002 0x236449088a1031e 0x324446d49258616 0x10c4469808f0852)) (q (w 0x16f45f6868b1dee 0x1862047c84b105a 0x147c2b0863f0bce 0x139c27185bd0a46) (w 0x132c1bf84730b46 0x134c26d88d5099e 0x20b454e885d011e 0x253c42588010f7e))) (q (q (w 0x16f445086d712a6 0x4fc02d805311b2 0x14b40a8888e8ac3 0x132c46a45e7964a) (w 0x1a2e26984db0c33 0x158400580ef0bce 0x14c0c8818c8ac3 0x21b249dc5610bcf)) (q (w 0x1a2c4aa82fd0322 0x158449d800b01de 0xc2c49288d90b7a 0x27ec2b0c8dd030a) (w 0x23640478854924b 0x223c4a88e6c811f 0x23c34584731182 0x14c02d815d02a6)))))) (q (q (q (q (q (w 0x249418581850dae 0xb8c4ea81b8811f 0x10b41bf8a3b0376 0x234c42e80991dde) (w 0x3bdc2a782fd0862 0x254c3e28a6b17da 0x220a42ac84b105a 0x32cc34584cf1e9a)) (q (w 0x215426984db11aa 0x2364425882d0016 0x158418581850d9a 0x31a4592408f811e) (w 0x1586490808e830b 0x1a3e46d868f11a5 0x3bc6f380a71d71 0x215646a800b031a))) (q (q (w 0x1a2c46c896f14d5 0x179c00580ed01de 0x2374047830b0ac2 0x2c947a4851e811f) (w 0xc92185c94f0f7e 0x3cc0e782d70256 0x122c5de8cb305f6 0x134c265412b856a)) (q (w 0x19e43648e4a8ac3 0x23e04788e0924b 0x2744ff8e411145 0x27f450587ab10ba) (w 0x15bc3e28881031e 0x220646c80090a5a 0x376c21e83d91c1d 0x235423d8b6311a6)))) (q (q (q (w 0x1b4c46d8e8910ba 0x235426d8881111e 0x373a440c6d111be 0x228e2478379093e) (w 0x27ec04e896b15b6 0x22064408009031e 0x2f6249dc05d1945 0x21140054961811a)) (q (w 0xeac3408cea92d7 0x12f406c8c650cd6 0x2454005858908f6 0x14a478a88ff124e) (w 0x2c945f687990a4e 0x212c52d894f0f66 0x249e23d8ed091ff 0x28aa4b5c88112d5))) (q (q (w 0x17824c4c52b0c2e 0x1b3416a834504be 0x73c0328a7f0372 0x2c63582b11496) (w 0x1786047896b1102 0xc9c3668add11fd 0x220436985e105c2 0x237c59188e291ff)) (q (w 0x237c4b488da92d7 0x133c1bf89d591b2 0x31ac0dd896b09a6 0x2c3668a4b05fa) (w 0x220436985e111fe 0x298c43b45e18da2 0x2457a48819122 0x228e4518ade9123))))) (q (q (q (q (w 0x21fa47fc5e11121 0x27ec47f496b94c6 0x4ec18781b891ff 0x2584134803904fe) (w 0x256e4ad8e5294ab 0x27c2158d190c09 0x238a1f3c22507ce 0x2a163e587990d92)) (q (w 0x27fc0c74a9f8bc2 0x2ca44b5889895bb 0x253c3df8e6d1102 0x1a2c33b899e9103) (w 0x25ae47f8a9f11fe 0x1e6254fc98f06f9 0x343a5b5c8e3003a 0x11cc595888107a2))) (q (q (w 0x7451584310d16 0x2dac471852b09d6 0x17844b586c91182 0x220647f86cf11fe) (w 0x3b6a47fc2831ea5 0x236c385821107be 0x338c00c83ab13ce 0x2bd406c88df19ba)) (q (w 0x14a4293894f0f66 0x254c3e285730ade 0x230446a88a10f96 0xf74291496b8bc2) (w 0x1d0c385838d029a 0x338c00c83ab13ce 0x28cc48680d919ba 0x23544b5800b1222)))) (q (q (q (w 0x23044a787bf0f66 0x14a429385731102 0x1f2c4a987c50ade 0x13c454f496b8bc2) (w 0x189c37787cc89e3 0x144c0d6837b15ee 0x63c0c4809709e2 0x132c56f80e91856)) (q (w 0x25ac0058c03133e 0x23c77088810abe 0x15cc218856f0a4a 0x17843e589530f8a) (w 0x133c794868a89e3 0x134c26d851391aa 0x2a14278c5e109e2 0x249465947cd8bc2))) (q (q (w 0x2c5de82b51806 0x1f3426d88d512d7 0x13c627885931102 0x3b823e6c4db1dc1) (w 0x1f342894a338f96 0x28cc26987cb0d96 0x1b3c27885e10d96 0x178c77044f189e2)) (q (w 0x1f3650288d28a27 0x109c1bb840315ed 0x213c3e64a33956e 0x136c2f188df11b2) (w 0x1f362f084f111aa 0x11cc1ec8b350d1d 0x16245028adf11a6 0x296c4a787bf11b6))))))))) (q (q (q (q (q (q (q (q (w 0x744248aaf1096 0x230436588d911be 0x178427887cd0a26 0xdec2278a9e950b) (w 0x2ea600e89d49737 0x238c4a988391311 0x139c27185a70d46 0x236400e884b105a)) (q (w 0xdfc3198ba90bca 0x262604784d3099e 0x744c486cb13a9 0x220c1bf81bb1182) (w 0x2a14269868b099e 0x2daa3e6c5e10f9a 0x17843e688c10d92 0x4ae095800a8bc3))) (q (q (w 0x4ac46a84db0bc1 0x4ae44084f10f9a 0xaec16982cf0de9 0x13c607882f685a7) (w 0x234a2f0cc0315e9 0x27dc09547cd9bb6 0x1a2a440c12b02ba 0x22043e58ee10bc2)) (q (w 0x11dc1eb85c29313 0x148415e86ab06aa 0x223c33e87831696 0x237c47188db0372) (w 0x276c3e287b711b2 0x15bc3e489390f8e 0x56447f8db1113e 0x4ac09f800900b2)))) (q (q (q (w 0x4ac4fb808f1312 0x57400541598d16 0x1b54095815901de 0x22441aac6d302b3) (w 0xd561aa85128f07 0x23543c183e71145 0x1654004835509b6 0x1a2a0acc08f02b2)) (q (w 0x4ac0ac8355024a 0x35720acc6cd024b 0x6ec3e28d1f1266 0x9b42c4856f17c2) (w 0x23344658b3912c2 0x157c00e87cb1192 0x61402c805300b6 0x564047812b02be))) (q (q (w 0x6b21aac12b1376 0x25840c684a514aa 0x54c24781cf125e 0x2bd402d805300b2) (w 0x2c3458c451146 0x136c46a84d30abe 0x564047812b06aa 0x2334723888c86ab)) (q (w 0x61646a8185003a 0x4c41158bd90359 0x21542658bb3014e 0x12d417b8adf133e) (w 0x54407780ed0012 0x23c2af8151030a 0x3bc3458125027e 0x1b2c0ac812b06aa))))) (q (q (q (q (w 0x14c3864125824a 0x361c46f415980b6 0x61646d88d91182 0xd560058153113d) (w 0xf9e59c8f4b1131 0x1f2c59286c906a9 0x3c7a1aac8d509b6 0x3bc33c867b12de)) (q (w 0x164c3e5835501da 0x5644ad435591aa 0x178c005805912c2 0xde41bd88088a27) (w 0x19ec17e869f1296 0x3b4077867905ee 0x136c1aa86c90a26 0x494095808f11aa))) (q (q (w 0xf9a1aac8810b26 0x25ac4cf81530526 0x14b44508593027e 0xd54095813f0616) (w 0x220409287cb0abe 0x6e47878cee87cf 0x144c295830a8a27 0x23fc6d885e31dc2)) (q (w 0x4ac09f800b00b2 0x4941f386c906aa 0xbda185c881011e 0x3bc65983e7924a) (w 0x4ac1aa830b01da 0x4943678593024a 0x2a095c921024b 0x4ac09285e71392)))) (q (q (q (w 0x234c2c4893e8617 0x144e46f88db06ab 0x1656447819710b9 0x2c0a8818d012a) (w 0x49409581910bce 0x4ae47081258616 0xc2e0c681a102bd 0x10bc216844d07d9)) (q (w 0x6322f1c2fb0052 0xd0417d45e78342 0x75c0528a908d17 0x1e0e0038d448d3f) (w 0x15fa404c0071785 0x40c0bf4855938a 0x1f642428ad88207 0x30dc56c4881889a))) (q (q (w 0x9a4450488d95d2 0x24ce16a81b8924b 0x32c24a5c6eb0d79 0x16b417d495b813a) (w 0x258626584cf0cee 0x3c224b5ce1d1a9d 0x3ccc669496f970e 0x26ee1f18b129313)) (q (w 0x270457b861f1625 0x26ee56084f31376 0x27264e0840114b1 0x3da1c8c3911389) (w 0x141f640018002 0x133c1df894a81ef 0x29562e88c5493ef 0x16cc52cc1f11aa5)))))) (q (q (q (q (q (w 0x3432542ce030ba2 0x6942c04ad98376 0x2dae2428b3095eb 0x174434c831d0d89) (w 0x1bd25d4cb93170a 0x12b433c4bc396ca 0x8846904be18942 0x30de1f6842e984b)) (q (w 0x238400e86ff1651 0x230446d88d311c6 0x1b4436786c90a4a 0x2372633c4cb08e6) (w 0x223c46d88e30ec2 0x394438d88a11182 0x319c5c986bd12c2 0x19bc0af8005074a))) (q (q (w 0x37a426584cf0916 0x14942c281a1034e 0x4fc36886cf0d92 0x2b4c6bc815e8e37) (w 0x14fc4cc837c8ec3 0x14fe203857b0ec2 0x22ba3b0c03712a5 0x2e9c29f4953959e)) (q (w 0x1c6c2bd86d10d92 0x63c245836a8a7f 0xdae29f84cb099e 0x156a1f4c40107d1) (w 0x238c37f814912a2 0x230444788db11a6 0x1c6e01b8aa911c2 0x1ee446085c7111d)))) (q (q (q (w 0x6ec660825b0eaa 0x1c6c4b082fb1666 0xe9403e88a10f96 0x63c4fd84730cee) (w 0x1b3c29284cb099e 0x37a457080050da2 0x258601b857b0d92 0x1ccc02f806102e5)) (q (w 0x156c67487c1040e 0x238c0a4835107b2 0x230444788db11a6 0xfa436886c90a4a) (w 0x6441b5853f0d9e 0x265446e4061806e 0x230444788db11c6 0x228433783a51726))) (q (q (w 0x18404d84cb099e 0x1436886cf0a4a 0xdac4b086c91bd2 0x340c29f81890a7e) (w 0x1c046a840618a7e 0x236c46988e30c12 0x5ce01b88dd111e 0x2ca21b5c3d911b5)) (q (w 0x34dc1d243e9803a 0x236a1d2c18f099e 0x1494265847307d2 0x1844698e270d9e) (w 0x128426540618d92 0x1b4403088c087d3 0x1c6c2d7886c80c3 0x3adc688864b15ee))))) (q (q (q (q (w 0x13d427985791666 0x1b3c36485250aee 0x14fe46b80610da2 0x1b242798d1102e5) (w 0x14fc46b86cf00c2 0x16be01b89508a7f 0xdc0a4835119d1 0x2d6238dc3d90cdf)) (q (w 0xdc571801d09a6 0x4fc2ad88da92a3 0x25444a787bf1242 0xdc571801d0a4a) (w 0x14fc03086cf11a6 0x2146b440618d92 0xf64194855a8a7f 0x2302194c7eb0f6e))) (q (q (w 0x15c2030c6d100c2 0xdc21e80851b8e 0x25863498b9292a3 0x1d6601b81c50eb1) (w 0x31c2203c4071069 0x383442e48358bba 0x2fe41bf8d16932b 0x1fac4038de30bda)) (q (w 0x10ec41c88411416 0x1fae1ec8ac70c12 0x2ab2420c70111b9 0x288446e4ad38c12) (w 0x2b8e01b8e8a9443 0xdc4a98985115d 0x57c78684ce96b3 0xa142e943a5874a)))) (q (q (q (w 0x152e1bb854a8ba7 0x235a5d3c70911b9 0x13cc4e248ab9156 0x285e50b88e297f3) (w 0x21741ec80850839 0x319e01b88d311b6 0x21741ec843f0a7d 0xdc66088db11ba)) (q (w 0x218c0e288588a7f 0x25461ec895090b3 0x1c3a638c1b31e59 0x14742ad80430106) (w 0x1f1450587b70832 0xdc1ec843d0ae2 0x236c4a8885c8e1f 0x11cc6fd495191a6))) (q (q (w 0x324601b84cb099e 0x219a651c15514c5 0x2104471486783a2 0x886110800a9083) (w 0x212a658c4a11aed 0x69c2c2484b806e 0xdc5934cc788ce 0x62430a818e964f)) (q (w 0xf643e9851c8c2b 0x32c470d47d3806e 0x2072669c0610996 0x12f254cce691532) (w 0xdc2b944bd806e 0x15be01b856e8ae7 0x147a290c0370a41 0xdc28e451f806e))))))) (q (q (q (q (q (q (w 0x15c601b85708a3b 0x15aa2b6c0370ad9 0xdc260456b806e 0x130e01b84c28983) (w 0x148a25fc037097d 0xdc20c4523806e 0x106e01b841a8833 0x105220bc037082d)) (q (w 0xdc20e4415806e 0x2c9601b8b24883b 0x2c8a2a7c0370a9d 0xdc4c24b23806e) (w 0x2da601b8b68930b 0x259a4dcc0371371 0xdc37e4967806e 0x212601b88488dfb))) (q (q (w 0x21324a7c037129d 0xdc5a6484d806e 0xe3e01b838e969b 0x2562008c0370021) (w 0xdc5e64959806e 0x306e01b8c1a979b 0x1fc25d5c0371755 0xdc1c647f1806e)) (q (w 0x257601b895c871b 0x171a1b7c03706dd 0xdc5d645c7806e 0x25a601b8968975b) (w 0x28aa632c03718c9 0xdc4b64a2b806e 0x33a601b8d6892db 0x1dea41dc0371075)))) (q (q (q (w 0xdc73a477b806e 0x2fb601b8bec99d7 0x39123b7c0370edd 0xdc7494cef806e) (w 0x17ae01b85ea9a1f 0x214255ec0371579 0xdc6644851806e 0x345e01b8eae9993)) (q (w 0x359a68cc0371db5 0xdc4e74d1f806e 0x173601b85cc939f 0x3aaa41ec0371079) (w 0xdc5354d45806e 0x166e01b859a94d7 0x25ea3bbc0370eed 0xdc485497b806e))) (q (q (w 0x354601b8e229217 0x2552429c03710a5 0xdc5eb4955806e 0x49601b812497af) (w 0x1a3a4eac03713a9 0xdc047468f806e 0x354e01b8ef6811f 0x4aa4d9c0371365)) (q (w 0x100c5ee4037806e 0x4ae22c865716ee 0x249603e80851249 0x12fa6aec7b30981) (w 0x21d25a8c6f916a2 0x23544578b510222 0x289e51384bc9ac3 0x1da26b3c1a1111d))))) (q (q (q (q (w 0x34bc6b087b10656 0xc4433c8473097a 0x7e430381b9059a 0x1aec5a286510492) (w 0x235428484d305fa 0x19ba6b0ca7509ea 0x81c447866f8a66 0x22840dd826d0342)) (q (w 0x107439885a700fa 0x13043d889ad0fbe 0x2ee43d347318222 0x9fc4508c67010a) (w 0x385c626885d04de 0x22bc17b82ab0372 0x1afc2dd85dd0e62 0x234c3e683d91ac2))) (q (q (w 0x29d427a88d509a6 0x164c46d850910ea 0xa417c473191b2 0xad40058d23085a) (w 0x8444c04bb985ee 0x3ba43da88a10eba 0xdfc1d380290982 0x6dc1454d618df2)) (q (w 0x29600380a5056e 0x228410881c514e5 0x2c15781b904fe 0x22bc4608293014a) (w 0x39bc56240a580fa 0x11cc25f87b50eba 0x1f406380a50cf2 0x22bc0888d61085a)))) (q (q (q (w 0x2a2c2ee86bb1772 0x4ac5ed8cb504de 0x164c46c8731191e 0x13d446a850509a6) (w 0x236c284887514ea 0x2c0c14540a59182 0x1302157c42b018e 0x1dcc3b882ed1bea)) (q (w 0x161c2f687f50fde 0xabc4698a5507b2 0x6e418888af0222 0xbf40fc86070c52) (w 0x3a345d28b45196a 0x21d446d80a50ba2 0x1b3c28484d30df2 0x29d427a88d50da2))) (q (q (w 0x1b2461788e31622 0xf6404287ec814b 0x2174647860711a6 0xa2465a86511142) (w 0x23040dc8a750506 0xa266e0826f11b6 0xabe53a8a431621 0xa242d981f10371)) (q (w 0x1b4433682af1b82 0x1a4c36484f50d9e 0x29670880a50d6a 0xa2605284ff0afd) (w 0x12cc33c80e90201 0x26b43e888da855f 0x1e945968414856f 0xbec0dd85a70fc2)))))) (q (q (q (q (q (w 0x12f4087810b09be 0x19dc15b87b10986 0x1b3c2c982af08e6 0x1af42dd849318da) (w 0x68446c83850d22 0x13fc2c081a510ea 0x130c15b87b0855f 0xb5c25984730d9e)) (q (w 0xabc457831d0222 0x1b0458e81a510ea 0x2f1446c83850862 0x1a4414488d511a6) (w 0x13fc2c08ac116d6 0x3ad2052c8df014a 0xa2635e86510d22 0x223c46083511b6d))) (q (q (w 0x234a157c8e311b6 0x19bc38d83d116ee 0x2ddc0028d8c856f 0x1f46a0466f86d2) (w 0x26b43ef841d0b4e 0x1f341ec855b0f7a 0xadc10382111142 0x236c44788c10292)) (q (w 0xade46988d911c6 0xa245df85bb0cde 0x237c68886cf0da2 0x2cca144c0a50a4a) (w 0x237c14485db0d9e 0x1b4415b4289814a 0x323c32885bb0d9e 0x32b446f85251a22)))) (q (q (q (w 0x2c442068ba50a0a 0x27fa144c289014a 0xade208842b1966 0x18415b8c7915d5) (w 0x29446f828909ea 0x3644076815e8513 0xb341b3818d0312 0x1b3c2c98be10da2)) (q (w 0x2c743608b650c9e 0x34443488bc50d7a 0x11942bd857714ea 0x29605288df0512) (w 0x292144c11116a1 0x78a15bc8df0d92 0x26d42e34367804a 0x99c7508268881b))) (q (q (w 0x384420385508aef 0x3c2c16c897c880f 0x13a43cb45519726 0xb6418e44e589ca) (w 0x19de1bf841a89d3 0x1cc61ec821119d1 0x17443698a591bed 0x26d622f8f188fdb)) (q (w 0x2c642508b031809 0xe7463e4a438996 0x191252ccc4703ba 0x1f14400857107fa) (w 0x176c64c46458882 0x1b2539c6c50d82 0x35ac2ef406d8c52 0x55e15881568c53))))) (q (q (q (q (w 0x3a32545c1f91b91 0x34ea5a2c3110596 0x1a545c94b518c4e 0x2e941248b3a96d7) (w 0x1c6018ade9773 0x30160aa8f5497c3 0x1f12636c6211839 0x136c2b58c7d8ec2)) (q (w 0x26c68e4c998e0e 0x35064ed884899d3 0x1bd25f4c00917d1 0x8444ac4d618c0e) (w 0x7cc6c0837c9ad3 0x35ae2ec85b318a2 0x134c09d82df0d81 0x37c401088d51c8e))) (q (q (w 0x63c0c6813f13f2 0x230452582f913fe 0x86032888f003a 0x4fc6f88e4711a9) (w 0xac44ff818f031a 0x7446082f705f2 0x4fc546818e85bf 0xb7c05f88d51c8e)) (q (w 0xb7e208888f11ae 0x7e41e88b730521 0xcf41bf82f31a5e 0x3ba41358a5d0432) (w 0x4fc4fc81d712fe 0x23544c689fd140a 0x29c00e88c11e7a 0x223c29688d685e7)))) (q (q (q (w 0x62460281a7067b 0x69c0cf833c951b 0x107403e8ce70316 0x4fc1ec87b1135a) (w 0x130c3d687b90d1e 0x35de2f28411070a 0x34ac44781431905 0x10f421c808311ae)) (q (w 0x1f40218d7710ba 0x378c20e8c1b0d1e 0x1ec43d689ad0f72 0x7446084c319ce) (w 0xe142f283d90822 0x26b463383729907 0x44426f87bd13ce 0x4fc43a868f1a5e))) (q (q (w 0x2e21b9c18f17ea 0x6942188875023e 0x59c26981890afe 0x1a3c25e813f02ca) (w 0x1e8439587b90ee2 0x1f420e87a70f3e 0x1044298852f06e6 0x368208fc0ab0a4a)) (q (w 0x47c4478c678342 0x377a08fc01d1182 0x230408f88d70a56 0xe142f283d9003a) (w 0x24471d411f9906 0x2a3444789f90a5a 0x230408f885d180a 0x23b446b411f803a)))))))) (q (q (q (q (q (q (q (w 0x1f40c681a70346 0x1eec3b884bd0a9a 0xe141ec811f0a3a 0xdcc26b8874951b) (w 0x10d421e88d717ea 0x1dc425e8a8d10ba 0x153467a87bb00fa 0xf64641811f0a3a)) (q (w 0x47e1c284110bca 0x5bc2a680ad0829 0x130c0858119165a 0x1eec39989ad0ee2) (w 0x135c28f87c10f7a 0x1b4c46d416f89be 0x267a26bc3d906e7 0x2fc442e4825904a))) (q (q (w 0x37c2546c191032e 0x5bc6184c2d985a 0x11ec28f87bb0ee2 0x235446988d90f9a) (w 0x11ec0b78a149907 0xf41e685b482df 0x16d63698c730b2e 0x23842da8dbd1401)) (q (w 0x7446084d309c2 0x16d41924c73822e 0xbec30981ff054e 0x2f2c08888af16ba) (w 0x5bc1bf802b18e6 0x3408b8c8316ce 0x7446088d30322 0x1c0028183027e)))) (q (q (q (w 0x2ac46a88df08f6 0x235c21e857083ff 0x6440ff8875034a 0x1edc3e286f911a6) (w 0x235446f847b0a3e 0x137472341ff827e 0x68c46b82a790ea 0x237c0ff885d034e)) (q (w 0x7fe46a813f0322 0x16d63cf87b90a45 0x36ca309c43f10b9 0x301c2914bcb803a) (w 0x47a639c66b180f 0xd6c0ab4c8388f6 0x28dc08f88da99cf 0x33d600e88c10da6))) (q (q (w 0x230423d811f06e5 0x234a695c8d3003a 0x19f44714d7799ea 0x360629588d69af3) (w 0x14ac46b85331acd 0x29be00e8a6e9b0f 0x10626c6cd871bbd 0x3be421f8aef0f3a)) (q (w 0x2374469885d1982 0x368618a82f69b23 0x383c08783b10f1d 0x14bc2708cdf0172) (w 0x51c0b381430a62 0x6840d2888f10ea 0x6240c8879311ae 0x1f1428e8523027e))))) (q (q (q (q (w 0x282c39587b90ee2 0x10643d3879f0f42 0x1e3a05cc47b096a 0x14bc0a38143021e) (w 0x1dc428e852319ba 0x11ec3cf87a10f72 0x16ec5eb8b9e828f 0x238c2d88d870cfa)) (q (w 0x1b4c36688db0b2e 0x23640a3841d06fe 0x134c44788751262 0x160c2bf81a1034a) (w 0x10d421c843d11ae 0x230437c80b90862 0x2e623d865d003a 0x51e00e84d71181))) (q (q (w 0xec66ce89d31861 0x19fc3b280dd0cd1 0x74596871314f2 0x2e206ec3db0df2) (w 0x2e600e88c109ae 0xf6e43a811119bd 0x23040c48bf113f1 0x7642dc4435803a)) (q (w 0x14c61bf87cd0a5f 0x24e4671838101b9 0x1f143e487ab108e 0x50c08789b30ade) (w 0x223c1d98e470a5a 0x67c46b88751c6e 0x1be40c881a70346 0x236206ec43508f6)))) (q (q (q (w 0xe0620881439a56 0x63a1d9c1db16e1 0x1e4e1d987659b7a 0x1f477c88a10702) (w 0x104406e885d0172 0x297205cc01d1182 0x29c1d9839d12fe 0x136c68a47a793fa)) (q (w 0x22bc4498dde8f57 0x69443a84e105e6 0x223c0c887ab11ae 0x29c09f8155031a) (w 0x11ec00e88c1140a 0xbdc17e871c85e7 0x21d45eb82b11052 0x63c0d28d8713fe))) (q (q (w 0x7446086f90312 0x234c1798a0108f6 0x13842cd471d8cfa 0x2fd46c388d910ea) (w 0x27e44ff8a9b14b2 0x19f438e813f02b6 0x1b4c46d86cd11c6 0x197400e88c10df2)) (q (w 0x2e446982f31402 0x5543d5888e8b37 0x2a6c0c78191027e 0x1eae00e88c10146) (w 0x6b45f186d31761 0x7540328a7f064a 0x27fc1588c6b05ee 0xdc4538189031e)))))) (q (q (q (q (q (w 0x166c46b87ab13f2 0x2e446982f31402 0x7446086f90d42 0xf7c0a740b988f6) (w 0x1ebc4d98b4b021e 0x238c10f852b11b6 0x13740b086cd19ce 0xc4443a81ad0372)) (q (w 0xac417b8da100ca 0x6444ff809701b2 0x744608189031e 0x280437c88d708f6) (w 0xe746bd421f8822 0x87c4fc86d316ce 0xbce32e801d1182 0x223c0328a8d054d))) (q (q (w 0x5744fc815516ba 0x74460813f02b6 0x42c0a78b4a854f 0x282c0a38418873b) (w 0x10f426e85730f8a 0x244032885d10ea 0x64446b86f91a46 0xe743d7414780fa)) (q (w 0x238c507852b070e 0x21d401f86cd09ba 0x3014531885d0152 0x11ec00e88c102c2) (w 0x1f40c4819111a6 0xe7637c88d7031e 0x21d426e84d71365 0x6240c8801d1182)))) (q (q (q (w 0x235c447852d0df2 0x166e369895089af 0x223c29684d70346 0x63c0c88147073a) (w 0xbcc46982a70312 0x228423d801d1182 0x51e50086f911ae 0x51c46c821f1aed)) (q (w 0x47c01088ec843f 0x223c46d8a8d1c8e 0x4fc4fc81550da6 0x28040a388d9043e) (w 0x11ec32e801d1182 0x365c23e411f91ae 0x10441c081ff0766 0x223c4fc865d096a))) (q (q (w 0x23040ad8dc502aa 0x2bfc46d4147803a 0x22bc715897f05ce 0x841bf802907a2) (w 0x10c443a8d2d1606 0x23647238a0909ba 0x234c54d87a70322 0x1edc3ef87c5028e)) (q (w 0x223c296851f0f7a 0x56c4fc81551b8a 0x7446086f9027e 0x47c46b847b0cba) (w 0x11f46c687d28043 0x292436981d911b6 0x1f425a801d1182 0x25442e843d0142))))) (q (q (q (q (w 0x744608c5711a6 0x50c46b847b0cba 0x63c08f8021140a 0x51e05c88e10042) (w 0xdfc21f8cfb11b9 0x6246c3854d0fa6 0x3714469815b07b2 0x165c3c9807d014e)) (q (w 0x1b3436988e311b6 0x297a10fc01d1182 0x27e43698dbd0052 0x87c0a18a05014e) (w 0x23044c689fd10ba 0x51c23d865d003a 0x234a153c0b911c2 0x1b4c67a83410bc6))) (q (q (w 0x23040c789f902ba 0x361c47142e7803a 0x280417388d885e7 0x27fa1a0c147054e) (w 0xd0441282b119ea 0x280400e88c111b2 0xe8c67d4341854e 0x1b344718d91057e)) (q (w 0x69c25a841107b2 0x236c6b989f90312 0x7446088a10da6 0xe7622c8bb88703) (w 0xece246810701e5 0xd1c3ae8e6b0689 0x10c45778a87101a 0x33041d984ff0afe)))) (q (q (q (w 0x361c0dc839d11ba 0xbdc0dd88e30622 0xac463586cd1712 0x6841c088d313fe) (w 0x27e40c481a5034e 0x228425a807d1ae6 0xd04369859711b6 0x2e4470801d1182)) (q (w 0x19740a382a71402 0x63c5b3868a8173 0xa9c50083410172 0x2304147801d1182) (w 0xb4444740b9803a 0x74460813f02aa 0x320c1c088d8828f 0x237c08f88db0b2e))) (q (q (w 0x14c41ec854c854f 0x149425a8a0511a6 0x236c46f847b0172 0x7446086d30b2e) (w 0xb460c7807d14de 0x17a43038a8104ad 0x36445a686e10376 0x19f4524875d1072)) (q (w 0x35cc3e087b701ba 0x236428e843111c2 0x33d41ec87d3054e 0x149425a86f90822) (w 0x238c46f847b0172 0x1b4c2cb88db0d9a 0x228403e801d1182 0x23746608eba84af))))))) (w 0x1be42d885bb19f6 0x1b4c46d86cd11c6 0x153c01d1182 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5679292589441038801361746496987143),(1,220453289410566),(8,123624987840968476690931730),(14,516155),(16,9187487440243757080639),(27,9150620989088540393569),(38,1117015867252736089),(48,133605495595214),(49,16912228445),(50,12416393279),(51,1117027414004392116),(53,66497856833785376934101131),(54,72845898136035275971076235),(57,9334975834338937225364),(58,797222905616375946),(60,111611974123661),(61,16242204843),(71,74962256289190918019350625),(82,9298280541963080966258),(92,14764662847),(95,14429921343),(98,114910240563337),(104,62871780364736984255660168),(110,5350100780158439514175),(114,130869245464505973024653331),(123,128656552321159),(125,66497856869815823421874316),(126,7969952807180618113160),(129,4462655056206179551408873255616652),(134,4237642543515028428393852329292736487647207468),(142,9150666051479267508390),(143,9187487450689117544511),(145,17833685210871661313736710),(146,74961887142613322904313953),(149,596757829582516449792287637680),(161,1035941171711107135),(163,5718927560397294133280),(167,2139948428184489377798),(171,6936818045461833425043),(172,8486466158036507517062),(183,1282418087283494673843154184659617588009115654),(185,9298240005716869087291),(186,76170628643448889009602715),(194,109416715953224384858914863),(202,702645114417979425),(215,911232676960712175905661231149),(216,222104838832168),(223,31131758528153741401669642),(229,727942899128487870845396770822),(230,50180425800181033961131493015947657256),(255,4908873024686138645230194061205533),(258,128658296430691),(267,17531121683048928624328710),(271,75264561535570068241899537),(272,842269349062525062),(285,128452353101016640017219596),(288,1013431426757615773),(293,1121528813870096557),(296,3288653839),(299,8929007836631505952831),(316,101716571013289),(324,319415129713762427550740922393),(326,131953275027600),(327,1532018),(330,11585118260682304167978),(337,87970729287814),(338,36272091640008663909163026),(339,911199133069724577422794809391),(343,94909975052706117683920943),(347,1121528813466951794),(348,56826413423925238221193362),(351,9298244509318174744777),(357,1103483076057931942),(360,824254949411708991),(361,76473487377727441545355410),(367,40213690644807413505978692219313840160),(369,6862977020473640075402),(371,8301859069973345525823),(373,11437499272096421175318),(377,16912752733),(378,103916131229862),(388,828762948294213779),(389,8301872587921939349642),(390,4427475311459307946008),(397,134704335896755),(400,1121520014622720153),(401,136904768684149),(404,124825575853866126517182523),(406,1414163272303001642),(407,1414163272303001626),(408,1414163272302936090),(409,10268844167),(410,1414162721943142426),(412,100065357193279),(413,9799082127),(414,15033663581),(417,13355925639),(425,100616522227758),(426,13356370514118053781546),(428,103916399558813),(435,1035927981128999055),(436,579425459774610575093317304454),(437,15704121419),(438,321265438430319699119964784956359499186314),(439,4722780854721253335069),(441,1532010),(442,599232499111769452597506064552),(454,846849518089030855946956030024),(455,827042477460455760500823244872),(456,9335065932723656450247),(458,132505044328583),(462,9187564043226247192749),(466,569517707998561919611023098002),(472,34760417739564374274203662),(473,4908873026500228454521279249318035),(480,7933036814229268979851),(483,7969934784534362136723),(489,3210107311030276784134),(493,12618257560088865333303),(496,32039633624114613744893962),(499,74962366951659658565574834),(500,121510532145365),(503,7600842269375557877894),(506,1630361895557636173),(515,76171218979793843653050524),(518,1418684465659994141),(521,117580801518797395490889743),(522,1504246261309063238),(523,12322785372643846045710),(524,1504246261309063182),(525,1504246261309030414),(526,1504245711217672206),(538,10738606143),(552,9187519004480523329721),(555,116562259992721),(568,1099002567986659442),(574,102816552321087),(577,34457559077345613054541842),(606,1540279456911474758),(607,1540279456911474710),(608,1540279456911376406),(609,1540278906820018198),(610,977399330801049742),(612,127008023109774),(626,1837521980254421017),(628,1103483625746530456),(632,116010826260627),(637,119311441690777),(643,123709622419609),(645,136903761952921),(646,1117015867454570701),(649,13356532709132224749610),(654,190221686292554),(655,190221686292506),(656,190221686226970),(657,190221015138330),(663,1040455772025577647),(666,1837537373954220104),(671,72544182901666027764310058),(673,1121520016233332893),(675,139103053611165),(677,123160135016604),(679,12987016787981636993041),(680,76171514204273961841918163),(681,563013731605790780),(682,58491143595836943550005854831098126368),(683,12987052816778052313120),(684,100953940049923780578500622),(685,1558304301116940314),(686,316947410622438421332469669935),(688,14430126169),(693,12987084341976316444752),(694,12986944727638820388896),(695,12987084341976316444704),(696,12987084341976316379168),(697,12987084341976047943712),(698,299616551934913576221182001177),(699,8597218666330316988586),(714,85771571437601),(717,510087818780882464485499330592),(725,103372086810106440578695190),(727,23287824446),(730,184173701185562),(735,13577312604388663763017),(736,1121530463137489065),(737,36573880323514957748928556),(739,1558296054108479517),(740,102814606057617),(741,7627077366491404415415201427030088),(742,255041945181199821217651351566),(745,1085494517279613073),(752,73148498539320759702372486),(755,15100780686),(757,7708172342585058639872488351555610),(767,130305752514731),(777,79172421165135),(778,1008902534268666008),(779,63140926257732844179407098236942032968),(780,14497235030),(785,111526358554691710335696904),(788,1080992019110355112),(790,1080994218401956011),(795,11745304721),(802,124524082295749764014538784),(823,70730646945142892467445960),(824,316950433269082905973854011442),(825,96768767614991),(827,1504311682318065678),(839,1558374127755739162),(847,70729798237272470224715911),(852,76171182131349388753494155),(855,113647955844436297746415672),(857,8265105217604838694970),(891,136903694131305),(893,106389936675052950703570969),(894,28992077886),(901,213856219643910),(902,8486466158039661658246),(903,2596413377755666568024655168503825),(904,213308745809960),(905,222652312666118),(906,224851335921670),(907,224853617901608),(908,623997044361407791259610415304),(909,37782879880563535940763677),(910,4563923484137122235508586749476927),(911,2810167),(912,3547451),(913,129204361674891),(914,216057524879400),(916,3514641),(917,3547409),(918,218256548134952),(919,3547417),(920,264943349838328490673727463438),(921,3547421),(926,3318049),(927,220455571390504),(928,3187043),(929,3187015),(930,96218006110353),(931,3252597),(932,96218006110347),(933,218258695880776),(934,3350823),(935,11745362055),(936,3285347),(937,930969599781064652067789275161),(939,1925244),(940,38689426536200734379425806),(941,2744623),(942,3547439),(944,27717009470),(945,37783396502006285545832488),(946,102816082608270),(947,136904298659993),(948,1914089222441615402),(949,2434173912501107104681488659439663),(950,40213893525861084426401216250113294383),(951,4464548965584470523936),(952,3449175),(953,3547447),(954,127008760193063),(955,38690238436166247341850686),(956,1015914),(957,576493741612089370),(958,319423290368873197568212156442),(961,133055337062535),(964,222656742391880),(965,136355079839911),(966,130307833077937),(967,3099395317538511470598),(968,94905289007684416478355482),(970,111227595520068409375907920),(971,224306009833544),(972,563003285641347104),(973,9187564044322335940742),(974,3023183),(977,4722722307926835838990),(978,3514703),(980,4169401060405654708286),(983,316947410253454000812670058518),(985,3514711),(987,3383643),(988,3416411),(991,3514715),(993,32342344698860637201244174),(997,12483674175),(998,126458200178759),(1000,12322906983028797079631),(1001,3948017608024908226574),(1004,123709286916303),(1006,2941263),(1007,3481959),(1009,1121498023584923801),(1013,571966081251154743316080877628),(1014,9298280541963484094633),(1016,3948044635120364765226),(1021,34760602292582300919717967),(1022,37480832969660159670714408),(1023,623996742093032377856596467912),(1025,932346290217803914),(1026,113813011087535),(1027,3481969),(1028,133055336538247),(1029,599235825428872510129172832431),(1031,1085491219147604166),(1032,35063091988392191936053318),(1033,287236849716500806075570118703),(1038,1414199006430904349),(1042,1035928531555958927),(1045,1035929630799093894),(1046,3449191),(1047,96218408665227),(1048,101167351988371),(1050,1121528812863414441),(1051,83571004678233),(1053,4612231017210392854588),(1054,576493741612023834),(1055,128457260727661745998151750),(1056,16913399937),(1057,1634898480936575074),(1058,8486344547653704114310),(1059,3383667),(1060,27918336062),(1061,28186771518),(1062,28455206974),(1063,38689869442724232757370942),(1064,4612194984014522073136),(1065,7140032177226189380179675566579744),(1066,1139534415280079048),(1067,10335953035),(1068,8486322008206566809616),(1071,1080977169931051089),(1075,1121523314097250473),(1076,8929151952371149840465),(1077,1139547609419407541),(1078,12349530272),(1084,96768768655499),(1088,1094498418939273423),(1089,1089987120784138406),(1092,13892796561),(1094,1013428127551553683),(1096,73148498426729119146401926),(1098,138553498763357),(1101,7896044216647773003834),(1103,138548934877277),(1105,8929260077801043804294),(1106,133606837706953),(1108,69520097640890996618215539),(1109,123155504037921),(1113,9150548930945954291766),(1122,100949475365906288218857486),(1142,83569393999959),(1150,626471413208890032881357258924),(1151,1085468127255666827),(1157,623996742129880789318294290492),(1161,102816082444422),(1168,1261601),(1169,1094475876803018909),(1170,792726998207307791),(1171,13651108587333000814642),(1173,95667176218673),(1174,14832836817),(1175,113813011112078),(1176,34760417739564374207053838),(1177,103916265373864),(1178,68009899709672679297040544),(1179,9150621011627119288416),(1180,3449209),(1181,114363102224523),(1182,1058459725644292241),(1183,1630361895557521450),(1184,73450914556265487358607560),(1185,3383599),(1186,911193692718559914615343013959),(1187,1040434330609311916),(1188,673463562802440916150167601159),(1189,1139547610493460696),(1190,1040455771018895529),(1191,28723642430),(1193,136351656902713),(1194,4722911475605067776056),(1195,316949223900415307494430392345),(1196,576493191252230170),(1197,129206576603275),(1198,4722803380417380991008),(1199,1058444880224018600),(1200,9187573055923462799541),(1201,3383611),(1202,3099395317540793450536),(1203,4722911482202137542712),(1204,38689869460746876463071270),(1205,8855486621101919232175),(1206,4464634545523806371902),(1207,127008761110697),(1208,9150666051479267770566),(1209,123709286916174),(1210,977397681265098894),(1211,950361786426810506),(1212,12359895052267089952816),(1213,38689795660246588066226193),(1214,1135041812513841332),(1215,1058448728514674830),(1216,91277699689437103546294314),(1217,13613976375965979557902),(1218,4722645736836559159318),(1219,9335174025159879524520),(1220,8523364131641947734150),(1221,11142315338119512449038),(1222,15100928145),(1223,76473708761179823231574216),(1224,100949475365900790123339790),(1225,132506722082992),(1226,12987156414964926521376),(1227,15827788357033611886671),(1228,14430118089),(1229,118210789073042),(1230,1139543212648366288),(1231,1035928531555958918),(1232,1044962122311065775),(1233,8338468814851498491950),(1234,1085491219751624864),(1235,96217066496134),(1236,12685074613),(1237,3514721),(1238,3481935),(1239,1085491219751575712),(1240,3449143),(1242,9335174030110903509197),(1243,3416379),(1244,4722929496600244346909),(1245,614091105937163543278098448591),(1246,10537361542),(1247,1139534415280070816),(1248,1040449725382910154),(1249,1139534414675706009),(1250,139103322218696),(1251,3481903),(1252,8634116679520457720015),(1253,114363102093451),(1254,34760417739564374207053850),(1255,4722830383871055749134),(1256,15975159617400802164750),(1258,73148646198809848877400102),(1259,127005875388591),(1260,2892119),(1261,3416445),(1262,1121530462063755417),(1263,9187573042176412975271),(1264,10737639439),(1265,136901480038553),(1266,113811266068650),(1267,213310893555784),(1268,100616455323795),(1269,12550668435),(1270,1139547611231617208),(1271,102815075745926),(1272,87970192343098),(1273,13577884572536523063344),(1274,113809252540550),(1275,9335174019114780516553),(1276,12550627462),(1277,11745312907),(1279,9799065678),(1280,12215238719),(1281,100065155334207),(1282,13892968602),(1283,18136064262251954405949466),(1285,3383631),(1286,1116978477884440669),(1288,1139543211977187537),(1289,2842967),(1290,4243165516503265624090),(1291,16913465473),(1292,76473745672688418151997656),(1293,9335174030110500782264),(1294,1896072624640409638),(1295,1139547611231748312),(1296,16644964481),(1297,8301989706252201984112),(1298,16644833409),(1299,31435871735624144177905702),(1300,132505110683697),(1301,4722803382616404246560),(1302,85770296074299),(1303,1044962120432017583),(1304,1040432130981970062),(1305,74962293200719307437891782),(1306,16241057875),(1307,12550070355),(1308,15771295827),(1309,13208413754460270542886),(1310,8634085096041432768608),(1311,1085491218744606873),(1312,1558314197057093658),(1313,4908912643302897013058075824292023),(1314,118761685950611),(1315,9150670557827942449320),(1316,8523413693231168536710),(1317,102816686727315),(1318,132505715417264),(1319,133603012305077),(1320,1135039063399211180),(1321,113643749973274493660627000),(1322,75264524642109967430238414),(1323,1040445877024571527),(1325,3449203),(1326,1053956125547159690),(1327,1053956125546889354),(1328,132502963200105),(1329,10537353369),(1330,264948488252753762155782873102),(1331,833263249520951440),(1332,41376927422658410936198717563786805270),(1333,38690090848697359949873208),(1334,86322065784966),(1335,1990719),(1336,8486326528306452783238),(1337,9187564034978970435768),(1338,132506252378321),(1339,1918659564040838266886),(1341,13208332681418425950255),(1342,3416435),(1343,136351858401432),(1345,91277847263391892178780174),(1346,623997044324487282064853745838),(1348,13651153631026661179442),(1349,100617193644201),(1351,32340979549718945017839630),(1352,8633913992245169733770),(1353,132505379938511),(1354,118211392954503),(1355,87971266175115),(1356,4612231017208178163741),(1357,13892845703),(1358,111225640025575111036100625),(1359,76473708761179823500034248),(1360,1117027414004408500),(1361,3481963),(1362,103915594293390),(1363,96218677321870),(1364,12483739711),(1365,11585073225236054728730),(1366,13355929156954645553199),(1367,3416427),(1368,554653358258817627955743113248),(1369,72846045714492562034884760),(1370,9298244509316563935374),(1371,1053956675907190982),(1372,35063092006408789468790858),(1373,1670894292203814954),(1374,4722848401019082522671),(1375,1085497268072218825),(1376,1085491220020134095),(1377,113809252540554),(1378,13892706350),(1379,14020088508102268911676),(1380,136905573990505),(1381,579425459516324627911827079302),(1382,93469629595694),(1383,136349642858551),(1384,13892796551),(1385,109412398870107954765848623),(1386,123709823721632),(1387,94018982756491),(1388,11437733490063571353655),(1389,1035946125889749135),(1390,10335961166),(1391,1035946125889749126),(1392,123705394077835),(1393,27717009467),(1394,9150404784419448447030),(1395,118761685901513),(1396,123709488226505),(1397,1013428127551553739),(1398,936862535235461255),(1399,13577366650333239574576),(1400,118209782366271),(1401,1040449725315760270),(1402,123709823844505),(1403,9150670557827942711496),(1404,118761685573767),(1405,118211594215559),(1406,121510599164104),(1408,7969952822573982228616),(1409,114363102478511),(1410,9597706286),(1411,134704738697416),(1412,1044953869195321459),(1413,14430126281),(1414,1080963428250878096),(1415,123709823778973),(1416,136904298930380),(1417,123709622509772),(1418,102261762416683),(1419,123707608735891),(1420,121510196502728),(1421,9298280542513307254996),(1422,136905573990569),(1423,133056142303399),(1424,101167352160403),(1425,4612231017210124419128),(1426,4722803382616941117472),(1427,576511335341735962),(1428,4722848418612812308542),(1429,563003285238792254),(1430,3099408829990284967942),(1431,1085497268072161446),(1432,136904298914002),(1433,9298244509318241820880),(1434,7505387856700126030729720984199195),(1435,13356005721448725102666),(1436,1008908581582118970),(1437,1121528813870252208),(1438,3948044635120364806186),(1439,69521536640073127620591777),(1440,8523206506205483950226),(1441,8892375597952793968813),(1442,9187564043223428407462),(1443,127008023134415),(1444,1121528813870399654),(1446,4280162592940008030282),(1447,10268844174),(1448,1139543210836074669),(1449,1085494518957400233),(1450,13577348635934797389872),(1451,111225787599529898527817745),(1452,74960116115567355374223382),(1453,1035925232752582790),(1454,1040432681274458250),(1455,100616656593031),(1456,128104850071694),(1457,13892796555),(1458,9187577559523492823249),(1459,127004801458239),(1460,38690090731581227435180057),(1461,9335174030110903435477),(1462,114363102478471),(1463,133602945056915),(1464,12550520966),(1465,1085491219147604103),(1466,123709823778849),(1467,8486466158589753508040),(1468,1121520017039089872),(1469,29319402938007560204296218),(1470,130307229155533),(1471,2072682),(1472,13208413754460270772294),(1473,100617193595046),(1474,1121523315976634537),(1475,1040455771153162409),(1476,1121523315976364201),(1477,9298280542513307295960),(1478,13208386729564038815782),(1479,8560329705974331457736),(1480,1040455772629491847),(1481,1121530463808970968),(1482,8671005660219488985293),(1483,71032878418060948539039944),(1484,1080992019110232231),(1485,76473708761179823164465352),(1486,891425031574052344718489616454),(1488,123709354016928),(1489,9187573055923462799573),(1490,1121528814205984976),(1491,16107184225),(1492,616566985868164852638689968280),(1493,12323397936965327913039),(1494,4612194984016132833342),(1495,123708816728209),(1496,1053937981860438159),(1497,9335169526511208620205),(1498,127558852591655),(1499,127000640020519),(1500,1121528813870252205),(1501,576949579437753854169768378502),(1502,133603012305043),(1503,76171514199766513923891408),(1504,1878060425422848074),(1505,626472924513770026206316077244),(1506,9187573055923462873301),(1507,1508769654561849426),(1508,4243124979158011674630),(1509,2072639),(1510,940939013525417482116043071517),(1511,8486321992267675230262),(1512,32342344698860637201317905),(1513,1121528812259319953),(1514,264950604278852041717978906703),(1516,1085463728873414798),(1517,69521130771167260804972683),(1518,579425459516329135913662243016),(1519,70730646913614396473835720),(1520,8486470661088258408595),(1521,6899906541816393212058),(1522,14161174670),(1523,12618009843415447429145),(1524,96768768565387),(1525,3210111814629904146450),(1526,4464548963385447268384),(1527,198463056855046),(1528,10738606215),(1529,534850550051423518200243028102),(1530,15100747918),(1531,123709488152729),(1532,1139534415615697111),(1533,75264524642109967228846280),(1534,14497275987),(1535,579425459516324614717687545990),(1536,136903694131257),(1537,1035943925054292115),(1538,12550643857),(1539,203964910485530),(1540,118211594018951),(1541,11745312903),(1542,1666456664415027250),(1543,1121523865061097589),(1544,114852565094406983399596124),(1545,1085494518957547718),(1546,1121523315976626377),(1547,132506990485703),(1548,132506990485680),(1549,1504253408134668358),(1550,1121528814205984944),(1551,222108463186019),(1552,14497275975),(1553,198465338834984),(1554,69520134529876093897367686),(1555,828762948495360138),(1556,127008090284167),(1557,1139543211440201929),(1558,532370740964006571797491441810),(1559,1085491220020101280),(1560,12618090917005236035663),(1561,13577366650333038387277),(1562,1085491220020125856),(1563,8634008583782410600586),(1564,127008090284233),(1565,1121528812326559913),(1566,1666466566462398514),(1567,297137346941367964621597106216),(1568,10738679823),(1569,8560329705972183711912),(1570,1089973376687325330),(1571,1089998115900416135),(1572,136904701567177),(1573,136905572950073),(1574,9187564032779745624237),(1575,136903762043084),(1576,1121523315976560841),(1577,12987070831177098764368),(1578,8560329705974532849870),(1579,16242204859),(1580,76171514204273961841959128),(1581,9298280542513911234761),(1582,8892389116998885998797),(1583,101716906614956),(1584,1139547610493149365),(1585,1135044011537080521),(1586,4722888963654916128830),(1587,15101026461),(1588,10469777501),(1589,102816619479187),(1590,9187564045425672847533),(1591,134706416558269),(1592,9298244509318174343337),(1593,4243192534801622384666),(1594,9335174030111171870889),(1595,797232803033186448),(1596,1121520016703463627),(1597,9150670557827942441133),(1598,23690477630),(1599,132502963167313),(1600,1310747),(1602,8892393620597372199057),(1603,1121530462130856089),(1604,113809990828177),(1605,1044962122311327951),(1606,113810192154769),(1607,8486479672687237652682),(1608,7969961764345248038926),(1609,1121515068766748853),(1610,118761685901447),(1611,9335174029561080512725),(1612,4464548965584940433470),(1613,921139219441970303187357958226),(1614,1139547611365736648),(1615,85221950218374),(1616,13651153627726985224245),(1617,12550643865),(1618,14429085767),(1619,13208413748962376736809),(1620,819750800968704143),(1621,36272091640008665385730100),(1622,121510599155912),(1623,127006881923177),(1624,14832820437),(1625,133605160050835),(1626,9298244509318241714379),(1627,9187564043225576104141),(1628,1058460275534569670),(1629,76171514199766512648708300),(1630,1085495067505270953),(1631,128657290551497),(1632,131951059410991),(1633,1121530463137759433),(1634,1013430876330262673),(1635,123709555286161),(1636,7708187196958688130282974519984208),(1637,797232803100287120),(1638,13355924648406880313355),(1639,133055471313042),(1640,127008090284239),(1641,8486497688185728516296),(1642,139101912785034),(1643,9150666051479267909830),(1644,1121523315305160857),(1645,130306356682952),(1646,1540294300385599510),(1648,87971467518094),(1649,1540294300385599558),(1650,111225898316026437949849648),(1652,1085463729074946187),(1653,37783101309046415067316241),(1654,9335174027911947329752),(1655,233104854622267),(1656,134705007132872),(1657,1139547610023592096),(1659,2974031),(1660,8892375600151817486536),(1661,1121528813870399686),(1662,1121520016837714127),(1663,9187582063123053093072),(1664,1139547609755197624),(1665,15100780698),(1666,69521130766643865874161798),(1667,112163810533514),(1668,114852675792881974466011165),(1669,118211392684167),(1670,11437499272096421175334),(1671,4612194984015730008106),(1672,123709890822301),(1673,1013428677374443677),(1675,4722803376017924947997),(1676,38689869460746876731506730),(1677,8892380097151891718286),(1678,1085463729074946190),(1679,4722645732437975711782),(1680,8486322025257252274310),(1681,101167351849095),(1682,9187564045425740357849),(1683,1044962122311000233),(1684,1085496716772638891),(1686,114363102445743),(1687,3247018815225405685786),(1688,8117414157133615882380),(1689,1049465169229701254),(1690,11437526291494759424041),(1691,118761685377159),(1692,1040428282691272873),(1693,1085497266528559277),(1694,11585118287070851620893),(1695,70428415436174596618125454),(1696,25569525822),(1697,8265069165717538734161),(1698,4722884429816101527578),(1699,579425458483194356600140841094),(1700,34760565385583354886938703),(1701,8633913992245169840270),(1702,114852675792886373519163437),(1703,127005942538415),(1704,12322861933837510909966),(1705,38689795628726339617931296),(1706,8523413684433464967302),(1707,1630427866859126826),(1708,127007553347719),(1709,1040455773166624934),(1710,1932092624492609558),(1711,69823804979453883109982342),(1712,1139544860908814445),(1713,13651113095329600725047),(1714,1878064824006098994),(1715,15100813340),(1716,4722848400468722704410),(1717,75264155684705546628858025),(1718,9187577545776375971992),(1719,73148498426729119146459279),(1720,14429134919),(1721,127008760782983),(1722,79171347030041),(1724,138546586230899),(1725,1089999768187879590),(1726,8486511180284925698087),(1727,1035946125620723795),(1728,15033409629),(1729,1013428677307007133),(1730,16980525283),(1731,10805551197),(1732,1139547610023583904),(1733,9335092956520846581959),(1734,12550676573),(1735,1049465171377447046),(1736,72543149884023191816978479),(1737,1035947225669755014),(1738,87971467477131),(1740,1040432681274720431),(1741,1121528814205796553),(1742,12322888959833724805134),(1743,111225898279992691517685777),(1745,113257281757265),(1746,13577731441903123890273),(1747,136901614297260),(1748,299616249703458676412715892762),(1749,133055739748507),(1750,127008760971335),(1751,12550561934),(1753,2072634),(1754,113811198722191),(1755,11585037196439035723823),(1756,1085463729074913426),(1757,96768433111086),(1758,842269348727054478),(1759,1135037413930442924),(1760,9298244509318241452204),(1761,11745312914),(1762,11745247375),(1764,101167352111273),(1767,8486475169637231820934),(1768,9335137971074227364009),(1769,85768416796697),(1770,10336018460),(1771,1925234),(1772,129201005863029),(1773,126458199138375),(1774,1013428127618662560),(1775,1532028),(1776,74962293209700666021634215),(1777,1504261104783188038),(1778,12550824078),(1779,10738704531),(1780,138553297805468),(1782,1008925627905581208),(1783,1135030814645682332),(1784,73147945028901710521917586),(1785,1089999768255258790),(1787,127558852501670),(1788,123709286916241),(1790,1085466478122492072),(1791,132503232192687),(1793,75264524642109965081100456),(1794,1121523863249158325),(1795,1008923428546789520),(1796,12987016787981905813536),(1797,1053944579802652841),(1798,12987070839973862440977),(1799,26599578134329822517215302),(1800,1085491220020134100),(1801,9335174027362191507637),(1802,2810159),(1803,1121528812594897041),(1804,132505379938449),(1805,599232500218713724553526886600),(1806,131957033476281),(1807,13355929156955920621615),(1808,1121523315976298665),(1810,1121524415823773900),(1811,16913268865),(1812,9335151509361906786461),(1813,4243165515952637394966),(1814,1630414672786972714),(1815,1080981022584717456),(1816,1085495067438088337),(1817,1117024664621293736),(1818,891813343278465159),(1819,1008889887535603799),(1820,1121528814205788361),(1822,1085496714558021774),(1823,136903627759817),(1824,100949106403997718168330257),(1825,8929061901823173083271),(1828,1261583),(1830,102265051635847),(1831,102265051529351),(1832,128106460790951),(1834,7600761199081552486428),(1835,8744810635517526139046),(1836,93694038682141518159069203),(1837,15100780691),(1838,73147907779596203298848847),(1839,15100698652),(1840,134705208270977),(1841,1094475326510383247),(1842,134702523932853),(1843,136904768413877),(1844,14020088512500852023325),(1846,1558298802887548957),(1847,747786514375139103323181146126),(1848,109412398870107956040917039),(1849,132502896590993),(1851,1824026575072108616),(1852,1842038771873669164),(1853,123617277286611945135743031),(1854,113812004118673),(1855,1914089222441812010),(1856,91279803032621260193792047),(1857,932341891634380939),(1858,8523413693231168536719),(1859,932345739992227975),(1860,10537279627),(1862,1121530463808970936),(1863,127008760971369),(1864,623997044324487282614945054891),(1866,15975398314228970872870),(1867,1013428677307007121),(1868,13892968475),(1869,1085491219751624857),(1870,1163291),(1871,9187573055923462873297),(1873,1053939631262097546),(1874,921139219441970303187357696050),(1875,1121528813467697312),(1876,8301994203254759858316),(1878,14314948153214964662301),(1880,1121528813869506649),(1881,891425031574052344718489354278),(1883,1085489020795486384),(1886,1121528813869989997),(1887,1121520016233693344),(1888,1139543212782420168),(1889,9335174032310597722319),(1890,1139543212648169648),(1891,132506252443793),(1892,1085495068646301872),(1893,1139534415280013472),(1894,1053928081825685531),(1895,1040432681274572938),(1897,8633913992795529773222),(1898,1139544861981777981),(1899,16980459747),(1900,626472924366146514227314466984),(1902,1121520017038999712),(1903,9187564039927443488925),(1904,1134960438317400096),(1905,1049431081818857606),(1906,96768164479022),(1907,65588948517476249266028570),(1908,932341341542989959),(1909,788225053955334286),(1910,842269349196734606),(1911,824254950418817166),(1912,70126220951324129169359015),(1913,1540350382927929431),(1914,86321461862534),(1916,113259361722383),(1917,91281500088015305449005094),(1918,12323479010008447508560),(1919,1990762),(1920,8265136755452319170704),(1921,200662080110598),(1922,35063091911807356153290778),(1923,927843788289327131),(1925,1121528813870317752),(1927,133602945179801),(1928,13651108582384124518455),(1929,13651694059681531519031),(1931,222655064268806),(1933,98967926169768),(1934,108203104088588605979025455),(1937,9298122867041077305433),(1938,9150666051479267893455),(1940,73148498539327906729353390),(1941,8523373161384681005198),(1943,72846414748457629229113520),(1944,1035937327380496551),(1946,127008023109771),(1947,74961702814824861019668632),(1949,837755300987248698),(1950,968376736504209471),(1951,8892344074405005230233),(1952,1085491220019675289),(1953,1035913683047768091),(1954,842273747645841542),(1955,584378731421040985658298343599),(1956,14429134931),(1959,91277847339953085911261201),(1960,118209782218815),(1962,10537353361)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2523580 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa9c2bc85ad1715 0x24e43a988e1023e 0x1be43de87bb100e 0x1b3447188df0172) (w 0x7446086d30b2e 0x16b421342a79142 0x47c2bc857b1716 0xb7a08fc8df0172)) (q (w 0x1c7471b8bb117c6 0x47c4708a7f064a 0x21d4153851d07a2 0xbdc0ea82fd00ca) (w 0x25c42282b118d6 0x95c46989ff0146 0x238c46d819105a2 0x1b343698189031e))) (q (q (w 0x2e4292801d1182 0x47e53788df08f6 0x95e08f8c0b1401 0xa9e00e8b711181) (w 0x1eec0d2877107b5 0xf64532851d11ae 0x64445780b90a4a 0x11ec00e88c108fa)) (q (w 0x281446980dd10ba 0x1f41b9811f1402 0x744608257054e 0x87c42e40dd91be) (w 0x238460582a7012a 0x237c23d814301ba 0x1b4408f8a01140a 0x5ba06ec01d1182)))) (q (q (q (w 0x19ac0c985871b5a 0xbec032829310ea 0x5740ad8b6716ba 0x147c3dd8a5b001a) (w 0x11f409f88df08f6 0x14944fc841103fe 0x3740aa888f0172 0x744608a6f096a)) (q (w 0x29bc46f814310ba 0x10440ff84350822 0x27e405c8525096a 0x230406e8155111e) (w 0x2382032ca6f003a 0x149446b80211b52 0x29bc46f813f0172 0x1944698a9b0322))) (q (q (w 0x7446080dd13f2 0x44417388ae8043 0x2364216837f0986 0x15ec0d28a5710ea) (w 0x234c4ff8a9b0042 0x147c3dd877100ca 0x27e453788df08f6 0x149406e813f02b6)) (q (w 0x8600e88c10172 0x2804032cc2d05f1 0xe6c0ad80bf1a5a 0x844cd88d48173) (w 0x37600e88c102b6 0x1d92032c15b00c9 0x28040c180dd0052 0x235405f89f900ca))))) (q (q (q (q (w 0x19600e88c10042 0x1b206ecf5108f9 0x32442bc8b130afa 0x1f445083d91b22) (w 0x238c6c3894700ae 0x2a453788a30d9a 0x2b742088f3d1a46 0x63c0d380bf1496)) (q (w 0x8446a80dd00ca 0x23041b9801d1182 0x254c529406d803a 0x134c27a893911c2) (w 0x361c28e8c910f76 0xf6446f86cd11c6 0x1f419c8a030916 0x236c0d286f9031e))) (q (q (w 0x235406e80650da6 0x74460806d0042 0x24e4357411f88e6 0x1b343d086d111c6) (w 0xf6420e88e112a6 0x280c1bf84d309ea 0x63c26884cb00fa 0x1be436988db023e)) (q (w 0x235406e8065034a 0x1b400e88c10042 0x14ac532837280cb 0x8446a80dd0322) (w 0x19446b801d1182 0x1f4501809510ba 0x744608de51402 0x11cc773406d91c6)))) (q (q (q (w 0x47e0148afb099e 0xcec208852b0b35 0xbe46f8818f15ba 0x3cf452582b31142) (w 0x2fc37c88e300da 0x8446a80dd0322 0x19446b801d1182 0xf445bd406d9796)) (q (w 0x2e444788050862 0x4fc4fc81550736 0x7446080dd0322 0x2bc4500806511ae) (w 0x63c01088d500da 0x1b457888d31406 0x1c3a05cc02111aa 0x235c0c886f91b1a))) (q (q (w 0x1b4c46d80b900ca 0x3740cf885d02c2 0x74460802111aa 0x2543e1885c8287) (w 0x2e403288d700fa 0x50c44786d311b6 0x23540368af11402 0x63c00e88c10042)) (q (w 0x9ac4ef85128287 0xa144708eed040e 0x237437d88d91ce6 0x2a8c3e288751852) (w 0x1edc5a784d30876 0x21740a38b7b0f7a 0x17945e883d90ab6 0x2bc45008191017e)))))) (q (q (q (q (q (w 0x4fc05c841100da 0x235406e818313f2 0x554447852d0042 0x235c00e88c10286) (w 0x47c4bf40b980ca 0x223c29680b911b6 0x4fc4fc81550306 0x1b45788a010286)) (q (w 0x3740c8806511ae 0x1be4460802111aa 0x11ec5934021803a 0xbfc18187fc80cb) (w 0x2e626688d480db 0x2f5205fc47b0a45 0x34945c940dd8b12 0x165c62a411f8ba2))) (q (q (w 0x51e781861a8287 0x14cc0b0cd670b05 0x6842a1416f8a4a 0x23040b785c7111e) (w 0x30c43d687b90da6 0x11ec46c8b9711a6 0x134c0528d250ba2 0x13d446a84ff0a0a)) (q (w 0x210450b8b1108be 0x16ca0ffc8e31c4e 0x17441ce8b3b1996 0xf644698b3f1606) (w 0x87e0d384f507a2 0x28c35d879b05f1 0x34b4407842d196a 0x29543e6425788be)))) (q (q (q (w 0xdfc08888af04ae 0x2c4426984bd19ba 0x7fc2cb850910ea 0x13d446a847b0cba) (w 0x389c50b8841014a 0x30bc5df8b7684af 0xf441ec821f11a6 0x95c3d687b90a3a)) (q (w 0x117c27f850502de 0x165c47188db1622 0x235423d865d03fe 0x285c42080a509ea) (w 0x2e2c560416f9c4e 0x2104052865d02de 0x31120ffce27142e 0x21d408888af0da6))) (q (q (w 0x38ac00380291d36 0xf44292837f1b1e 0x2ddc5ed840107da 0x29432e8ac118b2) (w 0x176c713845902de 0x210450b88d503fe 0x223c40e88c0843f 0x1b4c079829311c6)) (q (w 0x26940c180a30016 0x10b4713884102de 0xfb458c8d13043e 0x10041be84af17b6) (w 0xf4428e87c10e42 0x197462c845916ee 0x176c052847b0a4a 0x2b0450b88d503fe))))) (q (q (q (q (w 0x7fe0b788411c4e 0x389c08881a510e9 0x95e0a4888e843f 0x4644578c8710e9) (w 0x1dc40b88aab0986 0x1f043dd87330e42 0x5242e38351142a 0x11ec0b788e3111e)) (q (w 0x389c50b8841014a 0x1b4c4608f130233 0x87c26187ad14fa 0x2104052847b0322) (w 0x1a720b8ce27142e 0x46425686b71cca 0x22bc3698b8b1182 0x14942c2819102e2))) (q (q (w 0x15fc62c88d9070a 0x5bc71380a50cba 0x7fc4698a171082 0x316c688417191aa) (w 0x29432e857f02e2 0x285c420816f1c4e 0x11ec06e88da82e3 0x234c46a8b330b76)) (q (w 0x316446c852503fe 0x389c052865d0afe 0x5c450b884102de 0xa9e32e8b8a82e3) (w 0x389c0b78a17014a 0x38d44d342b39082 0x60c149882501e6 0x19ec4be84b10cd2)))) (q (q (q (w 0x1b1435e80c50622 0x130c10f88af106a 0x1e7c3d08a7d0ee2 0x23641d083851b3a) (w 0x235450b80a50cba 0x119421881ff11a6 0xacc2c0884114ea 0xace713816f00fa)) (q (w 0x9fc168c25b1141 0x6e4310865304de 0xdfc2db81bb03e6 0x20543ae89ad0836) (w 0x2e3c2c386651032 0x2e4c33d86990d8a 0x285c05286f90566 0x10c40ff88d302de))) (q (q (w 0x21040b88a7508ca 0x29423d807d1c4e 0x23547138a171082 0x1adc07484b28567) (w 0xbe44418c4505f6 0x19742bd821f115e 0x29d40b78a17014a 0x21d216fce271082)) (q (w 0x12bc08c81370236 0x16042928d11095a 0x1b4c26188c105be 0x169c0dd847b0762) (w 0x36743d08771105a 0x177446c80c5070a 0x1f415985bb0ba2 0x23540b78a17014a))))))) (q (q (q (q (q (q (w 0x119421881ff11a6 0x389c420817114ea 0x1ee474e851e818b 0x393c0f141198f3e) (w 0x38f413581b90622 0x4646ce8ef91142 0x2e2c58e86c10c9e 0x31423584310da6)) (q (w 0x29d42568d110a4a 0x5bc32e8c5911b2 0x119423d81ff11a6 0x210405288d502e2) (w 0x19a208dce27142e 0x1dcc53e82eb1802 0xa7c26187b50f5a 0x285c42080a5043e))) (q (q (w 0x6e209bc16f1c4e 0x1a641ba821f9c7a 0x20d43698f0b0d82 0x106c17981188567) (w 0xc4410f88a11df2 0x4dc45788350566 0x10c40ff88d30cba 0x3140b8846b14ea)) (q (w 0x23040b7811b0b02 0x29446a847b0da6 0x4667138a171082 0x20641378ef913a1) (w 0x87c33286531142 0x161c2fa81bb03e6 0x3c2c2db867b0d32 0x23642e88b93171e)))) (q (q (q (w 0x11ec08c837f070a 0x285c05286f9018a 0x7fc46988d502de 0x5c453a846508d6) (w 0x2362062ce271082 0x4661bf838519f6 0x234c46a8a171082 0x2f1c6f1411b83fe)) (q (w 0x5bc35e867b08f6 0x46c21888d311aa 0x165c5fd88d90b12 0x7fc0b884650cba) (w 0x210405280c511b6 0x378a09bce27142e 0x16ec2d187e10f4a 0x46c21888d3026e))) (q (q (w 0x165c5fd88d90b12 0x7fc0b884650cba 0x210405280c511b6 0x1b52062ce27142e) (w 0x9ac4928af90442 0x197403e8ef91142 0x234c235885d014a 0x1af4327848708b2)) (q (w 0x3147138a750946 0x46e420816f142e 0xb0c1c481bf042d 0x2cd4023823301c2) (w 0x199433585a30b4a 0x20b4291893f0bda 0x1e843dc8aaf14fa 0x3861ec85890f3e))))) (q (q (q (q (w 0xf64070811b0831 0x236446984310bca 0x128c35e85bb08e6 0x29d422c80a51662) (w 0x285c0628e271082 0x6841d2411b82de 0x29d459886d3090e 0x29432e8c5b08b2)) (q (w 0x210450b816f018a 0x46e08d88db1c4e 0x197408d85510995 0x285c0b780c5014a) (w 0x30d208dce271082 0x31453a811b1962 0x15fa08dc8411c4e 0x314713811b07d2))) (q (q (w 0x29c533413782de 0xc720b8c0c7036e 0xa2a0b8c1711d36 0x1b0434e81b7014e) (w 0x290c0b841ff818e 0xdf463c842b03fe 0x16146898137080e 0x2e2c2ee8c5919a6)) (q (w 0x31462d811b0afe 0x5bc71380a50cba 0x412052c841142e 0x6b4265813b01d6) (w 0x1cc07584ca818b 0x132a082c1510372 0x2940628105091e 0xf9402f40c59cc2)))) (q (q (q (w 0x104400589ff1396 0x1dac036881280bf 0x20c44f588af1182 0x236c46f887500be) (w 0xfc431986d711b2 0x17e05286cb045e 0x22840628247027a 0xe40dc827f047a)) (q (w 0x19ec7308c9506fa 0x1b0454985db0bba 0x286c4f686c51e16 0x2712036c0a50d42) (w 0x2894062cac115d2 0x39840dc4105814a 0x176c08dc6270d7a 0x2a4209bc0a51c72))) (q (q (w 0x78c0b7c3c1014e 0x6e436683110d96 0xdf465b8c9514ce 0x29406281f9026e) (w 0x5c6082806d1526 0x11cc44787b91cd9 0x1db473784cb0eaa 0x2304215807d1486)) (q (w 0x1b3445086cb0802 0x38a45a8827f0dea 0x32dc17e826f02e2 0xdf431286510d6e) (w 0x29406281f9026e 0x1b24082806d1526 0x176c760406d814a 0x2a4c03686590cae)))))) (q (q (q (q (q (w 0x235a036c0a5020a 0xe4426740c5974e 0x1b406287d90afe 0x6dc47e406d814a) (w 0x325a0b8c31d1ada 0x7fe51080a519a2 0x22ba10bc6cb0149 0x236446d88df0ed6)) (q (w 0x9a44508f290443 0x2282119c8c10846 0x8cc26742b38442 0xd74122823f0996) (w 0x18cc16a81b916a2 0x1b0417e8b1d0d42 0x2dac10b86c90d2a 0x29403681ff020a))) (q (q (w 0x78c43c82b28467 0x325446083110016 0x189c32586cd0372 0x18cc24384a10dea) (w 0xbf458e86bd0d42 0x85c36486950d82 0x2940ff810516d6 0x1b411984cb020b)) (q (w 0x1bd45a8830880db 0xa2a0ffc0c5014a 0x7fc169423396a2 0x21b417b81ad0a92) (w 0x194435a86bb0bba 0x13f42778c4f1526 0x13d406280a50d92 0x29c6a3818e83ff)))) (q (q (q (w 0x198446f42c3952a 0x91c108833500be 0x29406286250cae 0x26dc3dc851f0ef2) (w 0x39bc0c48755027e 0x10042158b6d00fa 0x6b436486f50a4a 0x31dc1458e2916a2)) (q (w 0x17740ff82c31142 0x194413786b50d76 0x2a4c3128cb70cae 0x1a8405286d7189e) (w 0x31427c84fd09de 0x17e193806d09ea 0x17a0ffc6cd0149 0x2940ff88c10d96))) (q (q (w 0x98c3648d7a80bf 0x2d4455086f48587 0xb4e14586c9036e 0x195c32885d50586) (w 0xe6479589bb0c4a 0x13cc54f89c506fa 0x2894510845909da 0x17e052806d00be)) (q (w 0x305c55f86cb1465 0x28845608459138a 0x2b0437680a5144a 0x1b65108a25014a) (w 0x2a4c161c6950d79 0x1b3411542df8c9e 0x8f405282e79276 0xb7e16f80a485e7))))) (q (q (q (q (w 0x7e4363869512e5 0xa34148826116c2 0x8f417982df018a 0x9860368411014a) (w 0x6e216fc9730189 0x1b0416a8b1d047e 0x1a5429e862d0dea 0x294062844d05be)) (q (w 0xc5c47642f38822 0xa7c3e288af0ada 0x11ec2e3877d0f6e 0x237c2c48149032e) (w 0x217446d88d9111e 0x1b244608d0111ae 0x1494052820703fe 0x1404f8d048613))) (q (q (w 0xc22193c2270456 0x235422a84310a8e 0x11645498b6b00be 0xc2603682f3014a) (w 0xce6313823f0de9 0xc2419c86cd064d 0xbcc549869516d6 0xbce036805f014a)) (q (w 0x18942ed83ed16ed 0x2cec32b86591276 0xcee35e806c8613 0x2fba1a0c47b11a9) (w 0x16a45ce84c3002e 0x205c1ef87df0f66 0x162433287f1102a 0xe0647d8917121e)))) (q (q (q (w 0x204440a86351cfd 0x236c46c85890cca 0xcec33d83410702 0xea406c8a1f11be) (w 0x2db45bb8d8f0016 0x24ec55b83ed06fe 0x150429282070d42 0xbcc18480c50afe)) (q (w 0x29402f806d04c2 0xe066c58ab68677 0x3142bf85410676 0x29413082f30612) (w 0x98610b806d00be 0x2a4c1be8ba51729 0x193c35e42f39c72 0x8440dd8dba8613))) (q (q (w 0x1c843ef83310b4a 0x52473687c10f7a 0x237c447847b0b12 0x6e4714833b91ae) (w 0x230436486c105aa 0x194c0ff85bb0bba 0x236402f88d504c2 0xdf434a830916d6)) (q (w 0x1b422a80a5089e 0x2d941a3845911b6 0x1154227837d0d2a 0x15b21c8c0a500da) (w 0x21d43db84dd0f8a 0xc5c23d81970b8e 0x217446b88df111e 0x151c4f288a10442)))))))) (q (q (q (q (q (q (q (w 0x1b2437a88c10a4a 0x1b0417e8b6503fe 0x98435083090722 0x17c46a84310c66) (w 0x113c1be8b6b0d2a 0x294036845908aa 0x2f7a184c0a50d96 0x2cec32c86250bb6)) (q (w 0x24ca1c8cec50cae 0x19ba1cdc0a516a2 0x192c35b86f50d96 0xea61c885db0ba2) (w 0xe6c1d4811b0ca1 0xc2461d80a500be 0x176c676411b80da 0x46c56089c51c72))) (q (q (w 0x1b1208dc0a500da 0x2aec78843db8c96 0x84446f88af0b12 0x6e413f88a106ea) (w 0x1b3436088c10d2e 0x1b2c46a88db11b2 0x19445bb85dd07a2 0x27b41ed8e39174a)) (q (w 0x29418483910236 0x2ada08dc06d00be 0x1504184c6bd077e 0x29436580c50afe) (w 0x3142bf89c50dd6 0xf6e03680a50236 0x1b021efc6c911bd 0x3143658b1d02e2)))) (q (q (q (w 0x26fa0b8c0a50d2a 0x46c06280a50342 0x63c03e8a8e8803 0x39c203c8a11256) (w 0x984094810113ca 0x230446d88dd137e 0xb541b18245068e 0x1a5436082170d9a)) (q (w 0xf6c20882df00da 0x1004052811b018a 0x220c0ec84068253 0x3140d2817084c3) (w 0x181c400864282e3 0x6ec12d86f51286 0x1f4450892b068e 0x63c50282611106))) (q (q (w 0x29437c849101de 0x260c321426180be 0x6ec450892b00fa 0x181c17d8a05031e) (w 0x40437a80e901ce 0xc5c13084b30252 0x1b3446081710622 0x1be4364821711b6)) (q (w 0x23744df853d0862 0x1af42dd86c10802 0x1b40528695192e 0x3141ed841105be) (w 0x5246d9406d8236 0x294200888f00da 0x230470582b280db 0x141406240e785fa))))) (q (q (q (q (w 0x30ec1cd411b9442 0x30ac08d4129944a 0x195a0b8c06d014a 0x189420781a900ea) (w 0x1d64e2837d0a22 0x52410882930669 0x1c8444788a101e6 0x1ed40d08183014e)) (q (w 0x127c25588df19c6 0x1b4269800900ea 0x160c215880f06fe 0x289422c8171138a) (w 0x1b34460805f11aa 0x29436586c911b6 0x11645b9842b13ea 0x26d41be4075944a))) (q (q (w 0x98622c84ff16ee 0x299c36482631be5 0x18941be84a91d1a 0x17443658ba51772) (w 0x1d45bb842b0722 0x29402f806d02e2 0x174476b85b08567 0x100636480a487b7)) (q (w 0x380c686824f1345 0x29436683111182 0xbf42cc86a10c66 0x189c12586f4880f) (w 0x1ed43b984070372 0x35ac2d98ce30376 0xdfc200859711be 0x134c2e88e8d07b6)))) (q (q (q (w 0x1b2c496805f11aa 0x2a4c25480a5089e 0x16ec19d43db80da 0xd1c12288c10ca6) (w 0xce437a8e2903fe 0x23540b880a50c4e 0x236c03684a900be 0xc9c19d440791b2)) (q (w 0x7fc1a3835f1182 0x192432781b90dea 0x29435f85bb0bba 0xcee46c88db11aa) (w 0x7e421ac6ef0ca5 0x11f605282d50372 0x6e4012831103c5 0x2946e88e5704d2))) (q (q (w 0x22846d38220895b 0x1b344608327095a 0x1aec23e86f50c9a 0x18cc203833b05fa) (w 0x12a4365892d0d42 0x98415983db1526 0x29402f806d02e2 0x1d605286c900ea)) (q (w 0x338a130c41105bd 0x230446f898b1c2a 0x1b2c46d86cd0d92 0x1f458188a11256) (w 0x2354213842b06fe 0x29413084d300be 0x314510806d09fe 0x1d603a88dd00ea)))))) (q (q (q (q (q (w 0x59c2d282530175 0x84c0858019029e 0x147431d86350422 0x17cc66e8ce30a46) (w 0x2a8c3d987bf0bda 0x205440b872b0fbe 0x662c4847b1032 0x1c8444781490661)) (q (w 0x8442f987f50342 0x1bd436683471182 0x162400c86650cf6 0x64436488df08f6) (w 0x2c442c188750806 0x2374660850919fa 0xf4426980a5018a 0x32b442e805f11aa))) (q (q (w 0x660b8806d00ea 0x1ad42ee82330de9 0x113c31283910ca2 0x42e036805f014a) (w 0x29453386c90675 0x17c1f68bdb1622 0x32b4085837d0952 0x10d4036807502e2)) (q (w 0xd7c1b081b90bba 0x56402880a502fe 0x12ac1f6800500be 0x32b4127810b06fa) (w 0x146036807502e2 0x1440a7c1ad0315 0x2c44002805702b2 0x64085850b07da)))) (q (q (q (w 0x1d465688d900be 0x1794127817100da 0x2e6c22c8bdc8033 0x64028ca251442) (w 0x5c402f80a50bca 0x3a64697401980ea 0x11ec2698d2d06fe 0x33f4085c6c911be)) (q (w 0x23541e880a5018a 0x2284036807500be 0x59e10b88db0032 0x23541e8810b0149) (w 0x2284036807500be 0x42e10b88db0032 0x34fc67489871a41 0xfb4002805d154e))) (q (q (w 0x59c085844f0842 0x644508075014a 0x85c028821711b6 0x1d40b8805f014a) (w 0x14622c82de8033 0x3a34094817f029d 0x15c02d84a90956 0x1e41f6837d0a16)) (q (w 0x2e945dc8cad0c4a 0x289406283db0d96 0x1d40b8806d014a 0x5246b340798032) (w 0x230423d8d2f0217 0xdfc1ef81ff11aa 0x15c22c842d1742 0x13fc10b83ed1442))))) (q (q (q (q (w 0x134c02f80a506f6 0x1e403a83d100da 0x294169865680af 0x53e51086510baa) (w 0xdfc52f82630b71 0x237c23d810b1a5e 0x1b2446a88c10b2e 0xf9432b814f0d9a)) (q (w 0x270c65682170806 0x288428884590a0e 0x1b4269805f014a 0x6403a83d102e2) (w 0x35520b3c05700f2 0x8ac14889e51642 0x1b242cb86cd036e 0x36dc76642138d96))) (q (q (w 0x1d544db832f0467 0x3cc660829304b6 0x41c4f281831142 0x6e411f8361048a) (w 0x2c37a83470426 0x1ad470e85d90376 0x10946b985b10b72 0x165c28486f900fa)) (q (w 0x15c364848d0d96 0x23041f2840300be 0x1d40368b11136a 0x1b340b3801900f2) (w 0x5246974019814a 0x25d41bf816108f6 0x134c46f88c10032 0x15c03a83d100da)))) (q (q (q (w 0x29436688d50d92 0x6603c858300be 0x15c03c841100a1 0x144656801880a3) (w 0x66036817100ea 0x14600c81a70b05 0x6422e845b0189 0x305c063842c80af)) (q (w 0x1504028405f8cae 0x29408d84ff06fa 0x1460628a2100ae 0x1bac2a083091389) (w 0x288406280510afe 0x14602b80a50d96 0x17e74b805f1389 0x1b0418882fd0441))) (q (q (w 0x23040dc86a1174a 0xa14450805f144a 0x195c32881fd050e 0x1b3400c86ed0dd6) (w 0x15c05286c90d96 0x1bd202fc0510c66 0x6e473086c10252 0x2f4c0528657050e)) (q (w 0x15c02f857f144a 0x12ca036c0510032 0x1b041d482d7020a 0x1ba40dc837d0d7a) (w 0x1b431386250dde 0x15fc5128bd3026e 0x15c052801900be 0x2a8c0c2405f80a2))))))) (q (q (q (q (q (q (w 0x1ec44508c611886 0xe4467182850c96 0x2adc627837f11aa 0x181c31386250372) (w 0x1b2c2cb80570d9a 0x1b2446f805f09a6 0x645128bd3014a 0x3dc647406d80a2)) (q (w 0x1d655b8c4f1b26 0x168c03e837f12e9 0x1fbc3ae882d1cde 0x30421540798fea) (w 0x1e42f983d1081e 0xb3c17b807506f6 0x228437a85890422 0x1ad435d88d90372))) (q (q (w 0x9bc14382850b76 0x1b432b8651174a 0x230446d88df17a6 0x1b2c3668019144a) (w 0x14402b80a50d92 0x14400c8ec700be 0x1e604b842a80db 0x17c615806d195a)) (q (w 0x29400c805700a2 0x1ec2028c8d30033 0x1fec6188607107e 0x218202bc589070a) (w 0x12542b2874b0872 0x3a94195855b0a46 0x9fc3a381b9057a 0x186c45087f9050a)))) (q (q (q (w 0x378c49f820d0422 0x1e943df8aaf14fa 0x1b5c2d187e10fb6 0x18cc51286a1014a) (w 0x162402883d9018a 0x12041508c7280bf 0x854106814680db 0xcc476a855a8183)) (q (w 0x1fcc39087bf01ef 0x1b4060893f0fea 0x1992082c3d90dae 0x1fbc59e8a5b093a) (w 0x3044f3893f08ee 0x4140a6814b0e16 0x1b5c02f83830712 0x1440628633014a))) (q (q (w 0x127455c40c18b12 0x1fbc52d85171936 0x85407b41058bda 0x52c03640f7829a) (w 0x148c082851c80db 0x1c54411879708ee 0x6c1c180f700da 0x20b43df85a50b46)) (q (w 0x1fd43f787f30e42 0x1ad42ee80c10bda 0x189432b86510b76 0x15c46a8c4f07e2) (w 0x134c05286d70b12 0xf6451286a1018a 0x236c05283df00a2 0x36cc05286cb11b2))))) (q (q (q (q (w 0x3b5c62a401b814a 0x2e944ce8625189e 0x64052801b0ba2 0x3be200dc0c5144a) (w 0x1cc446d406d8032 0x14405286f90d96 0x10c40ff88c10183 0x237a07bc01b04de)) (q (w 0x307436488d90762 0x1440628a25014a 0x2ab46d941058862 0xf6420c879f155e) (w 0x1b2c46d843100a2 0x23540828607014a 0x3dc5128e1909de 0x41600d80c509a6))) (q (q (w 0x41e37a86b51325 0x84420c8cf70be5 0x1b2c46d858907b2 0x1b3402880a51182) (w 0x102446f8c1d11b2 0x3dc082846d0d92 0x3145128019014a 0x3de00d83c30862)) (q (w 0x237c23d81191c1d 0x235421884d30d92 0x38641ec8a2509de 0x29400d86cb11b6) (w 0x165a082c051018a 0x41636581050802 0x3de05280f700da 0x37f2082c1050149)))) (q (q (q (w 0x174460e8e211c26 0x4660628a25014a 0x9fc1418e130371 0x31451280a50c9e) (w 0x10643ee85a48253 0x4de133807d0376 0x9a20a3c339154a 0x210c43c4137826e)) (q (w 0x4dc103822b127e 0x236c2c483d9028e 0x16ec35a86cb03fe 0x236409481070ca6) (w 0x102446f8d850232 0x2284082846d0d92 0x10c449683c301ee 0x289406280510036))) (q (q (w 0x106200dc019014a 0x20b43d285a50ce6 0x162449f87ef0fe6 0x81c09b40f787b2) (w 0x237c1ec858901ee 0x29436586c911b6 0xa2207bc0510862 0x22bc43a8953053e)) (q (w 0x383c1bf85b91bc2 0x2c4c28388d508f6 0x23642e888c107b2 0x3dc2cb88db11be) (w 0x14436686cb0d92 0x134c05286530b76 0x3de00d845f0862 0x3154707838511b1)))))) (q (q (q (q (q (w 0x237c2cb847b07b2 0x2c4c46d86c911aa 0x6405288d30d96 0x6c22f843109a6) (w 0x50a07bc0f70c9e 0x19241ef80190cba 0x3dc052861d1626 0x3972082c01b08be)) (q (w 0x2c4c08288d90802 0x181c30e805111b6 0x117c26980a501ee 0x1d6c12e40f78036) (w 0x6ec1088ef90832 0x236436685b91182 0x11ec707837f070a 0x236c2cb83d911aa))) (q (q (w 0x29427680510d96 0x11ac21884d30032 0x237c37c80f71142 0x29d400d40f78036) (w 0x3de05286c901ee 0x41643a8111115d 0x148c083c10b1b65 0x3dc5d087ad0f72)) (q (w 0x11ec46d805107b2 0x13b446a840111be 0x46600d80a50d96 0x2a8c12a8a291559) (w 0x148c3e087bd0eba 0x1b34460810b0422 0x16e40dd81d91142 0x338c46c810506fe)))) (q (q (q (w 0x11ec08c8c3119ba 0xf6420088df0b2e 0x14436588d511b6 0x1be427685011742) (w 0x3dc00d84d3014a 0x93c763814e8233 0xb2a09bc0f70036 0x76417a86f505b2)) (q (w 0x16e41bf841c8287 0x281c3bf81bb135a 0x156a0a3c29f1556 0x1cac3db80b702da) (w 0xbc3588833104e 0x8e437a87fd0cf6 0xf6436b8147068e 0x120407a80e4829f))) (q (q (w 0x1ac438588330212 0x1bd430d867b0fee 0x39636b83470472 0x6ec07ac82f1521) (w 0x20c03f80e5140e 0x22bc14f814f00fa 0x254c4708875111e 0x18cc26981a1034a)) (q (w 0x236c460801911a6 0x2afc1be83f10b76 0x9fc0dc82bd0232 0xa1442e865103fa) (w 0x644052865704de 0x1fe00d80f70b06 0x51c0dd807d01e9 0x49a041c29f140e))))) (q (q (q (q (w 0x42410a8a77005e 0x4175833502d6 0x1cbc3b987210652 0x19ec3588833104e) (w 0x20c1a3834d0dea 0x22bc14f81a1111e 0x134c05288e110ea 0x234c1ec88c10036)) (q (w 0x254c0c888db0032 0x2afc1be83f10b76 0x9fc0dc82bd0232 0xa1442e865103fa) (w 0x6c07b85830cae 0x6e40a181a500fe 0x7f409b88a104fe 0x1b2c36686570ca2))) (q (q (w 0x6c07b8583014a 0x2c4c1e48c548003 0x42c000407f86fa 0x1fc2a086250b06) (w 0x3dc08c801b0032 0x605286cd1182 0x13cc46c805711a9 0x236c2cb8001153e)) (q (w 0x3dc26980a50d96 0x234c00d88df0232 0x6c58880018032 0xbd455588b880ff) (w 0x1ed40a481bb0e42 0x30c44658899144e 0xe141a3805708f6 0x6446980a506be)))) (q (q (q (w 0x1bd45a888d90372 0x19442dd81fd0d6a 0x29542a086250cae 0x1b2c46a859700fe) (w 0x237c00084f50d9a 0x6c2698019014a 0x3b1c77c400181ee 0x294364800080af)) (q (w 0x6c08380a48003 0x10c4620841880ff 0xdf42a0807f0b06 0x408d8a2109fe) (w 0x148c09f80a50036 0x1ec43d689ad0f72 0x237c23d84d3097e 0x13d446a83d90802))) (q (q (w 0x1fe000801b1442 0x24c44e6807d1d39 0x4144b58c548107 0x165c03f808311b2) (w 0x134c00c840111be 0x288428484f511aa 0xf642f280010036 0x69c6fc858280ff)) (q (w 0x2941088db28107 0x14fa072c07f1142 0xdf42a086f90106 0x408d8a2109fe) (w 0x179407280a50036 0x1445bf807f1142 0x6ac2c04001814a 0x27dc4e2401b8a8a))))))))) (q (q (q (q (q (q (q (q (w 0x1fe0628001014a 0x3bea041c3d916fd 0x148a072c0190df2 0x378c3cf87b917fa) (w 0x52436588db07b2 0x223c21880a51182 0x1604267837f0342 0x1b3400080c50afe)) (q (w 0x1fc51040f5814a 0x1b34623407f81ea 0x3d61dd83a30742 0x3de05286cb1af5) (w 0x3be4072875b0831 0x6ec0ec88a11256 0x1b2c46d83d901ee 0x217421f8019014a))) (q (q (w 0x1f442c48bc681cb 0x1bdc07040f788f6 0x85c46d87d101ee 0x10fc510800111b2) (w 0x237c23d88dd10ba 0x39207bc07f11aa 0x64052857f01ea 0x39646e80c50002)) (q (w 0x175c77c89a11141 0x39429289c50fa6 0x29436588db0b2e 0x10fc0628a210032) (w 0x237c23d88dd10ba 0x175c4a540e591aa 0x288400080a5138a 0x301c6b140f5818a)))) (q (q (q (w 0x19ec36688c10292 0x16040d0888f08f6 0x236c1ec80c50002 0x237c45780f50d96) (w 0x35b437a4107814a 0x3d42c081a5020e 0x405280f701ca 0x1fc46a80c51442)) (q (w 0x39637486bc80ff 0x2942bf846f0bae 0x3145be8a210032 0x1bc466140f58002) (w 0x405280f5138a 0x29207ac0c51442 0x1bb42bf40f78dd2 0xdf407b86bd078a))) (q (q (w 0x1fc5be80f5192e 0x3145108001014a 0x3b2a03fc0a50d92 0x1fc07ac1a7198e) (w 0x1fe0528001018a 0x1602062c10f1659 0x186207bc5450342 0x41e23d84730002)) (q (w 0x2302087c9af1d95 0x4265411983fe 0x49e1ef80a48237 0x44a54107820e) (w 0x1b209bc0a5144a 0x236c34a87311c32 0x1b3436586bd1182 0x10c413781291142))))) (q (q (q (q (w 0x1be409b86510ca6 0x289403f8001014a 0x50e70d848c826f 0xd8446a84870749) (w 0xb5421881b90fa2 0x1a5453986f50736 0x236c070814306f6 0x400c86cd0d96)) (q (w 0x17742ed85bb020e 0x1fc09b85d111b2 0x29451286c911be 0x12843648142828f) (w 0x4dc2ed85d1028e 0x1fc0008019014a 0xe2478b4137944a 0x1efc41085a30a46))) (q (q (w 0x1fbc3f9868d105a 0x237c2c485ed1572 0xaf436688c10802 0xdf40dc88d90926) (w 0x16ec2ed85dd0ba2 0x1a8403f80a50dae 0x51e46d83d9144a 0xf642c483231571)) (q (w 0x28940008a1f11be 0xe5c246414f814a 0x23645b585b106fa 0x51c50f8597029e) (w 0x189c312861d11b6 0x405281370c0e 0x4de512810700fe 0x4620a3c6e91725)))) (q (q (q (w 0x9bc21888db0e62 0x6e413f88a100da 0x1a5c2e886c503f2 0x386437c8c1d1726) (w 0x28945b58147174a 0x1b2c03f8001014a 0x2f043ed4119814a 0x2f541fc85a300be)) (q (w 0x38446a87d1070a 0x195c46085bb0996 0x405286cd0ca2 0x236c2c483d9020e) (w 0x49c08c88d9042e 0x235202fc07f026e 0x16ec26580e10fa2 0x302070c8d90002))) (q (q (w 0x1a544508e1700da 0x1af413781290372 0x230407086531c26 0x1fc00080a50d9a) (w 0x41c02f8431144a 0x49c08c821711b6 0x39c362405f826e 0x1a8400080a50d9a)) (q (w 0x17c2ee8835144a 0x46410b86330002 0x1fc51281270cba 0x19ec56480dc80bf) (w 0x149408d8b4d11aa 0x236c1ec858900be 0x23640838001042e 0x289409b81270232)))))) (q (q (q (q (q (w 0x168c1c2861880bf 0x17b42dd87ef105a 0x236c1ec8589029e 0x236402f86070c3a) (w 0x29409b81270232 0x17e083807f0002 0x1b62ed864910a9 0x1fc0368ced1c21)) (q (w 0xb0c02f80a50002 0x403f805f00da 0xb0c708406d814a 0x403f805f0dd6) (w 0x30600086bd014a 0x12ca070ca751749 0x39e1d281010922 0xe142d189970fc1))) (q (q (w 0x16d42ac41018b12 0x23240a4892507b2 0x406080889710c6 0x1dc429180c50985) (w 0x1e7c3d084df0f72 0xe144928d9d0762 0x219443f88cb0292 0x23540808899121a)) (q (w 0xce407380d9148a 0x124c36682d506c6 0x1bd40d284310c9e 0x43c2bf8e110d96) (w 0x6436080f5138a 0x176c2dd865d01ee 0x1b40608a190ba2 0x1fc083805f056e)))) (q (q (q (w 0x2352036c0a50002 0x236426785bb01ba 0x15ec55f8c170ca2 0x41c29286ed138a) (w 0x1b2c46d8001021e 0x1fc05286c911be 0x41417640c180be 0x31637c88af12a6)) (q (w 0x31440580571141 0xe1446c85b90376 0x165c0d2801911aa 0x10643e087730d92) (w 0x15fc2188de306fe 0x148c3de89ad0182 0x1b34460810b07b2 0x17c000807f021e))) (q (q (w 0x29436588db020e 0x378c1bf84cf00da 0x26b4060857f0862 0x42c1ec85230f7a) (w 0x1b3436588c111b6 0x294083805f021e 0x165a000c07f0002 0x177450f8b8518ea)) (q (w 0x15e34a8e168033 0x235202fc6271c52 0x2dac070406d899e 0x6000805080ff) (w 0x234c5498bb90371 0x2e4c5b580190d2e 0x296072865080a3 0x1774060c6270371))))) (q (q (q (q (w 0x17740dc40c5814a 0xfa437a40dd814a 0x2f6c1f2837d0d2a 0x176c005809d0856) (w 0x31406e8b51014a 0x300c26583a881c3 0x39632b8b5b05f2 0x10ac03e8e6f1181)) (q (w 0xea437a84cb1632 0x195c13785db0d6e 0x39e000884d138e 0x133c265842517c9) (w 0x23244e788ac8203 0x4046c741079cde 0x1bac1be840f085a 0x91c07386c10d2a))) (q (q (w 0x271c083807d0bb6 0x39450088a1109a 0x1b2c052827f01c2 0x195c13780dd16a2) (w 0x3863668001018a 0x168c0e285891175 0x169c0e288b90b4e 0x10b41bf88d901cb)) (q (w 0x20b44e3810700fa 0x2284366884b109a 0x2942dd80011402 0x195c365827f04de) (w 0x31606280dd0d92 0x32545a883a905ed 0x39c36682ba81cf 0x1b240708007018a)))) (q (q (q (w 0x147a062c0a501ba 0x272c5b140dd88f6 0x12cc243800b01c3 0x192c16b86ed0722) (w 0x1b042ed862506fa 0x39e05280c50d2e 0x23641bf882d01c9 0x228404b842d1096)) (q (w 0x195c365816f0516 0xea464a81e301ce 0x6dc2ee85bb0002 0x1b0416a83111552) (w 0x1b3405280c50d2e 0x11ec26140a58d92 0x29602880a4818b 0x235a072c00115c5))) (q (q (w 0x40600080e79456 0x2a4c2a386951785 0xd8419e410b88aa 0x451541198372) (w 0x64419e81008237 0x10c40dc83c706c2 0x2aa408c8100824f 0x46604e818c8203)) (q (w 0x4040c88a9b0016 0x10c416a831d024e 0xdb2080c6cd1552 0x65446b41198232) (w 0x64408c81b90632 0x2f0c085852501ce 0x1b0458e864f0202 0x93c7618b650d7a))))))) (q (q (q (q (q (q (w 0x116422e84310002 0x1b3455486cb089e 0x4060028a5e81cf 0x193c1358d331ca2) (w 0x22840538ec30d7a 0x632073c6cb01ce 0x29c0dc8e29035a 0xa40028c368217)) (q (w 0x1c62241198f36 0x4a6522800a824f 0x49c44883ed0e1a 0x6b208cc6bd0232) (w 0x35bc0dc8a711c52 0x2a4c08581190146 0x113c22a845908ba 0x20d436486cb0d9a))) (q (q (w 0x1b0418b831116ca 0x1440528ec301ce 0x199c52d884a80a3 0x39e02888d2814b) (w 0x42e32387611001 0x4665c783bb0b61 0x1ee409bc0011091 0x53e000894e828f)) (q (w 0x3baa0b0c0011309 0x1ecc2614167843a 0x5be6a086e282d7 0x53a0b8c00118c9) (w 0x8409b41838f66 0x6566b28848830b 0x195a0ffc9ad1099 0x1da4426421388ba)))) (q (q (q (w 0x28fc6888f40842f 0x8e6295856e8443 0x2c92129c3d91aa1 0xb5470242618002) (w 0x1af427486c48513 0xace551884c8543 0x5be304870102dd 0x99a15bc6770b6d)) (q (w 0x2132134c26906ce 0x270a165c5a50fbe 0x44e742d3834a 0xb7e225857085af) (w 0x1d8217ac43b0ae5 0x14b429043098002 0x24fc33185228647 0x1e2c135432787b2))) (q (q (w 0x882194c0a714ba 0x10c44ae41a98352 0xce604b842c8443 0x1bf210bc3d9042d) (w 0x28d4347433b8002 0x135426c8796867b 0xd8e0ff87d086bf 0x33721b3c4dd0ae5)) (q (w 0xdb626e857313b2 0xc8a1cbc00112b9 0x19f44dc43238292 0xe146ae894e8737) (w 0xe961ec8d188743 0x32b21d4c0011095 0xec6215842d077a 0xf1e2c781c70b51))))) (q (q (q (q (w 0xf6e5bc84f519a5 0x30c00f812d0069 0xf3c2db842d03e6 0x175c1c985850d8a) (w 0x2ff428f401f8a0a 0x9b40468290806b 0x8441d408d90f2 0x4b653e81848187)) (q (w 0x4159c2b30be5 0xf3e0008abc8727 0xfc60d98627148d 0x253a1fcc29f12b1) (w 0xa0c69c44018e02 0x272c02c8d3e880f 0xc44401818f014e 0x346a207c1b5014e))) (q (q (w 0x29c002893b1a66 0x39443b2822a8843 0x29c2158d2d0c06 0x3944683842e884b) (w 0x1094227864f04d6 0x34b2210c0a70842 0x10841368d3f1ca2 0x6d405385d1081e)) (q (w 0x4441b6440f836e 0xdb64638873119a 0xbca210c0011a3d 0xf2c57e42f38c3e) (w 0x3ada09ac1350272 0x162405243cb925a 0x109621d8850814b 0x2402213c0010741)))) (q (q (q (w 0x6ac76e4435947a 0x31221ccd11175e 0x33f464b443b870a 0x844a744558fb2) (w 0x11ec334445f8002 0x217c6a1890488df 0x238c30488da88fb 0xc72248c0010c7e)) (q (w 0x1a445d18e8d0a06 0x12560d981b71c2e 0x106a256ce9f1771 0xc4452744b3887e) (w 0x293453a850e899b 0x3a347858b3b0952 0x886110842c8953 0x9ee392875f04f5))) (q (q (w 0x135e1d583af0c7d 0x137426fc1110981 0x13b6053818c89d3 0x364c1d3837902e9) (w 0xe9e58886c482eb 0x31120acc00502b1 0x3344e545078d9e 0x73c769450f97d2)) (q (w 0xffc21645118372 0x3cc457643ff885e 0x30ac4e241e183c2 0x144e22c89bf0b06) (w 0x14861cc848b09a1 0x237a298c1911535 0x236c46c88d5124e 0x236405288de8a7f)))))) (q (q (q (q (q (w 0x15ba052c00111b6 0x177432c454d89b6 0x104462780508ab3 0x15960e981e080a3) (w 0x7a2b6c37b18b9 0xc3c590401f88a6 0x15e6003884488a7 0x33a22bdc1511ea9)) (q (w 0xdc44c0459b8436 0xb7e38482de8b53 0xbd211cc7030471 0x1c1c09242f58e12) (w 0x16b6299871a824b 0x1912161c4ff0585 0x1b343f645b58e12 0xe6e37f839a8bab))) (q (q (w 0x27522eccbdb16ed 0x1c53845e38042 0x17ce00e87308bd3 0x2ffa01bc001006d) (w 0x1c043bb461d814e 0x29601080a48c6b 0x1e231dc00116b1 0x1a84092407988b6)) (q (w 0x190e3828a6a824b 0x1d622f1c0010bc5 0xc4476c437186e2 0x19263848d528c8b) (w 0x1faa31dc0210c75 0x12546df464b8a56 0x10aa24acc1d1676 0x3532331c92f19b6)))) (q (q (q (w 0x7fc4c8466f869e 0x241c21a82ca8ce7 0x29f423742cb9202 0xd9e1b3887488df) (w 0x15cc2b8852b1e45 0x7c463844b5896a 0xc1c4b341df83be 0x349c0fe8d388cef)) (q (w 0x1a360f88b828d17 0x31f2357c52b11e5 0x76c54846b18002 0x12f61c284bc8d8f) (w 0xf82370c19f17e1 0x365400543e187e6 0x1bae2088de713fe 0x18f4214837f0b4d))) (q (q (w 0xdc42d481c500fa 0x116449d44298862 0x6660cc895c8c7b 0x1bde177871f0985) (w 0x31a43db87c50ae1 0x64444788d71cda 0x4140c6819d034a 0x322c46a847b0dee)) (q (w 0xa47288b1f03c6 0x2a9c1bf84310376 0x29c2178b0304da 0x22bc14f80210002) (w 0x41fc46f791be 0x7c678857e87f3 0x11642b6811f1a4a 0x14c4375456d8ba2))))) (q (q (q (q (w 0x21740cb888f0322 0x24b467c453191ae 0x165446b46f9894e 0x1bee6d188dc8b2b) (w 0x4ea2acc2830ab1 0x89404643cd879a 0x15cc21b8534811b 0x44c53b46ff8ade)) (q (w 0x10e2380c305022a 0x9b221cc54308ce 0x2b54583446783b6 0x337200dc5450036) (w 0x33fc37a41838306 0x19443768b328e07 0x2ef435c86788e0b 0x164c1f38cb3056a))) (q (q (w 0x32cc15a848b0a42 0x148614f8a9887cf 0x19e62de89791b39 0x173604282770b99) (w 0x177e1e2864f0bbd 0x4426880713e5 0x1ae655482a10b76 0x6cc2ef86b71a9d)) (q (w 0x21344d68efc8d6f 0x2cc4383c8d50042 0x1ae435b89a10286 0x9bc000828d15ea) (w 0x10c42cb86cd0366 0x1a6c1bb8581019a 0x6dc36486f506f6 0x924365857f089a)))) (q (q (q (w 0x327471946b7848a 0x23021e2c1b3078a 0x310c20f86b98dee 0x1b3411e81b312e2) (w 0xb0c1bc86cb0b2e 0x1b2437a86b7078a 0x15fc2c080cd1c5e 0x335220fc2450492)) (q (w 0x29c35c8d21000a 0x1adc366823d0d92 0x15fc2c080cd1c5e 0x1604066828d083e) (w 0x69418e441f8afe 0x6dc20f869b074e 0xf142c086c90366 0x92437a857f0d6e))) (q (q (w 0x266438343a7848a 0x4218837d0fb2 0x236467288e0883f 0x201c35cc00111ba) (w 0x107c1618021109a 0xe9c000828d1342 0x1bd413786b7078a 0x10c436486cb0b2e)) (q (w 0x9242bf8581019a 0x3be4083428d848a 0x1d740d2832506ea 0x1f2c0d981b70dfa) (w 0x2e3a083c8a10002 0x1164161810700ce 0x3844327827f08ca 0x1bd40db826f051a)))))))) (q (q (q (q (w 0x1b2436585970d9a 0x9242bf8581019a 0x459440cd848a 0x150429e8e24820f) (w 0x2adc783428d819a 0x401080650d9a 0x3342a085450a4a 0x367c0d388628587)) (q (w 0x1614487800104de 0x352428e87bd100e 0x177c2dd82c307b2 0xa344e283bf0bb6) (w 0x11ec06681b30a4a 0xe9e36688ca8587 0x5241d343c5803a 0x107e0008064874f))) (q (q (w 0xb0c44c83c5074e 0xb0e06685250a8a 0x1b2400e86cd1199 0xf16000884c874f) (w 0x26b43e88cc710d1 0x119648f8411078a 0x15042328ab711dd 0x244448c80cd138a)) (q (w 0x177c16183a70d92 0xa344e283bf0bb6 0xefc03680cd0366 0xdba036c0cd138a) (w 0x1b2c036428d8002 0x1ae2036c0cd1296 0x237442e88d3087e 0x1c14426880701ea)))) (w 0x30e457383bf0d96 0x271413784cf1332 0x1b6066806d0002 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,129),(1,220453289410566),(8,123624987840968476690931730),(12,9335174030110903435433),(13,76473598008643490063556753),(14,516155),(15,1121523315909451977),(16,63),(26,1558364232755150874),(27,1117019163707097185),(38,1117015867252736089),(40,9335174030109829619916),(43,9335174032310597427345),(47,76473745654651475627057297),(48,133605495595214),(49,16912228445),(50,4722884447410166677530),(51,1117027414004392116),(53,66497856833785376934101131),(54,76472860098354193490092094),(57,9334975834338937225364),(58,75264266383184387462783180),(60,123708951314577),(61,16242204843),(63,76473745654671270729228504),(65,16979189835),(70,72544219934816898037104779),(71,74962256289190918019350625),(82,1089999768120098866),(92,118761350283350),(95,1558308698827866138),(96,1139543212782157992),(97,563016481593065532),(98,1540294300318351382),(104,62871780364736984255660168),(110,1558308699163516954),(112,13960339595),(114,3383355),(115,1139547611097399374),(122,139103322177681),(123,139103322177693),(125,66497856869815823421874316),(126,7969952807180618113160),(128,1053956125546889351),(129,4462655056206179551408873255616652),(130,100065759387671),(131,481935743167094846),(133,4722875446807511941168),(134,4237642543515028428393852329292736487647207468),(135,1139543211977146528),(140,8560329705974331482318),(141,436899746759032864),(142,9150666051479267508390),(143,9187577559523358728417),(145,17833685210871661313736710),(146,1035928528602734689),(147,1089973376687325319),(148,972895731307331718),(149,596757829582516449792287637680),(150,371),(154,8154379716069413822612),(155,3407934),(161,73148498561853053369696456),(163,2842686),(167,3506238),(171,6936818045461833425043),(172,1035945575932190859),(176,279253966913945622),(179,1058442131310518414),(181,1932092074401251350),(183,4612208498113751007292),(184,522480785270915134),(185,9298240005716869087291),(186,5111736740548265718408485721563270),(193,517962341498208278),(194,416),(202,4722888963653842223154),(204,38689205292379185078280209),(212,132506251927705),(215,911232676960712175905661231149),(216,222104838832168),(223,31131758528153741401669642),(229,727942899128487870845396770822),(230,50180425800181033961131493015947657256),(239,623994626214580098034163835014),(240,8486439136440018600103),(255,22482518078),(258,128658296430691),(265,1085497266461343889),(267,4722852930458575421482),(271,8892389088408227872910),(272,512567023331670188970421501984),(281,777497072587320667857341505563),(284,1585335794821431328),(285,128452353101016640017219596),(288,1013431426757615773),(293,1121528813870096557),(296,3288653839),(297,12322906979729724809230),(299,10469466139),(304,436899747295903776),(308,8486322025807343861928),(316,101716571013289),(317,4132304886632685076520),(324,136904768463029),(326,414371851608121373),(327,1532018),(330,11585118260682304167978),(336,9187523502580377649304),(337,87970729287814),(338,36272091640008663909163026),(339,9298280537015010918515),(343,94909975052706117683920943),(345,4722848421910810181674),(347,100953866267494516076961806),(348,56826413423925238221193362),(351,9298244509318174744777),(357,4908922549543589146268020377108518),(360,11142617080943813640206),(361,139103322103961),(363,463901001410535438),(367,12987016787981905428497),(369,6862977020473640075402),(371,9335106457972940046507),(373,11437499272096421175318),(377,75264524660117768534352077),(378,12987016787981637378080),(388,3383358),(389,8301872587921939349642),(390,4427475311459307946008),(397,134704335896755),(400,1121520014622720153),(401,1558298802350678045),(403,896373164769245049998035730458),(404,74962034941786029345333386),(406,1414163272303001642),(407,1414163272303001626),(408,1414163272302936090),(409,10268844167),(410,1414162721943142426),(412,114363102445713),(413,3539006),(414,12766236898773518966810),(416,14362239059),(417,13355925639),(425,100616522227758),(426,13356370514118053781546),(428,103916399558813),(431,1837521980254511180),(433,38689574294818503178969150),(435,106391080512799859534331936),(436,579425459774610575093317304454),(437,15704121419),(438,40213690592804561647580285950465859616),(440,4722830383870988599310),(441,1532010),(442,599232499111769452597506064552),(448,626468390562259068385643585740),(454,846849518089030855946956030024),(455,827042477460455760500823244872),(456,76473745654659174557671600),(457,481939041164967978),(458,132505044328583),(459,436897547735777312),(461,4612231017209721741341),(462,9187564043226247192749),(464,38689426653311919024750614),(466,38689869460746877067051050),(468,3440702),(472,995414828620832910),(473,4908873026500228454521279249318035),(480,7933036814229268979851),(482,3473470),(483,886472062269703258505560317959),(485,132505983983792),(486,8597155626381430956180),(487,481918149437308975),(489,3210107311030276784134),(493,75264118786712700137881800),(495,2072690),(496,32039633637626512138633226),(499,8966171580347039801491),(500,121510532145365),(503,7600842269375557877894),(504,9335169526511208628397),(506,1630361895557636173),(508,517946396431958042),(511,113813212414094),(512,235303877877822),(515,1085494515534741673),(518,1418684465659994141),(519,9187564044324550647983),(521,117580801518797395490889743),(522,1504246261309063238),(523,12322785372643846045710),(524,1504246261309063182),(525,1504246261309030414),(526,1504245711217672206),(527,517964540521463834),(528,279249568330498086),(530,37783101309056311812931632),(531,3800425643785434152982),(532,487334531986583714675317283691045404925994),(538,8634112177563386011744),(540,1121520013012082833),(541,12618090917005168861206),(552,9187519004480523329721),(553,100617461899411),(554,76473745650164372164190415),(555,116562259992721),(559,428),(563,1040427732599685255),(567,1878064824006139954),(568,1099002567986659442),(574,1080987069696835665),(577,34457559077345613054541842),(584,13577938674006771957840),(586,5111783787710920992413176068178065),(596,75264524642103368145567896),(598,9187573055923462873261),(601,12322933991431280402446),(602,871585955591930147659150131232),(606,12618036865563303231567),(607,1540279456911474710),(608,1540279456911376406),(609,1540278906820018198),(610,977399330801049742),(612,127008023109774),(614,136905506611381),(619,13577380161132188737607),(623,12617969311017995788313),(626,1837521980254421017),(628,12618009843414642122777),(630,13892968608),(632,116010826260627),(637,119311441690777),(643,1058448179295731858),(645,136903761952921),(646,1117015867454570701),(647,7637740264971633303691),(648,70729023460508926341406892),(649,1139543211977072800),(654,190221686292554),(655,190221686292506),(656,4612231017208178204701),(657,190221015138330),(663,1040455772025577647),(664,123159195025441),(666,1837537373954220104),(671,13651680614313189097522),(673,1121520016233332893),(675,139103053611165),(677,123160135016604),(678,106390195037559124419862560),(679,12987016787981636993041),(680,76171514204273961841918163),(681,563013731605790780),(682,58491143595836943550005854831098126368),(683,12987052816778052313120),(684,1121528812326477993),(685,1558304301116940314),(686,316947410622438421332469669935),(688,14430126169),(690,69520909405721580577022087),(693,12987084341976316444752),(694,9187564045425673248975),(695,12987084341976316444704),(696,12987084341976316379168),(697,12987084341976047943712),(698,299616551934913576221182001177),(699,8597218666330316988586),(700,1035930730914758803),(701,10537296017),(714,123155772473377),(717,132502896615563),(724,11142297321521979711530),(725,103372086810106440578695190),(726,4612167947022185611293),(727,23287824446),(730,15200626076826045120544),(735,13577312604388663763017),(736,1121530463137489065),(737,36573880323514957748928556),(739,1558296054108479517),(740,102814606057617),(741,7627077366491404415415201427030088),(742,279805581928444819058503049233),(745,1085494517279613073),(746,1121528813870080169),(748,8486466158589753491595),(752,73148498539320759702372486),(753,1089999768119722022),(755,15100780686),(756,1035928531287408787),(757,7708172342585058639872488351555610),(761,32341717509559933328547854),(767,130305752514731),(777,79172421165135),(778,1008902534268666008),(779,63140926257732844179407098236942032968),(780,14497235030),(782,70730646913613844569997446),(785,111526358554691710335696904),(788,1080992019110355112),(790,1080994218401956011),(794,4612208498113751253054),(795,11745304721),(797,1116992773346967574),(798,1085491219147350155),(801,4464621029226359275576),(802,76473745650164369345388712),(804,4169401058206027333664),(805,69820078277728850502344764),(817,1067469673812541582),(823,114852675792886373519155245),(824,316950433269082905973854011442),(825,316946806011882599434980302862),(827,38690090862199910749888537),(828,2596448044912875701541385454092302),(837,1040455770481967273),(838,12282372265),(839,1558374127755739162),(847,70729798237272470224715911),(852,76171182131349388753494155),(855,1135020362305347662),(856,2891838),(857,8265105217604838694970),(867,70730683680983608022089863),(880,10537279623),(885,113810192179334),(892,1085495068377948360),(893,131955220553809),(894,28992077886),(895,1010265462251925877840346210336),(896,299607785746815195682787483658),(897,626472924403067043765989015740),(898,1085496168627806416),(901,213856219643910),(902,8486466158039661658246),(904,213308745809960),(905,222652312666118),(906,224851335921670),(907,224853617901608),(908,623997044361407791259610415304),(912,3547451),(913,129204361674891),(914,216057524879400),(916,3514641),(917,3547409),(918,218256548134952),(926,3318049),(927,220455571390504),(928,3187043),(929,3187015),(930,96218006110353),(932,96218006110347),(933,218258695880776),(934,3350823),(935,11745362055),(936,3285347),(939,1925244),(942,3547439),(944,27717009470),(945,37783396502006285545832488),(946,102816082608270),(947,136904298659993),(951,4464548965584470523936),(952,3449175),(953,3547447),(954,127008760193063),(957,576493741612089370),(961,133055337062535),(964,222656742391880),(965,136355079839911),(966,130307833077937),(967,3099395317538511470598),(968,94905289007684416478355482),(970,111227595520068409375907920),(971,224306009833544),(972,563003285641347104),(974,3023183),(977,4722722307926835838990),(978,3514703),(980,4169401060405654708286),(983,316947410253454000812670058518),(985,3514711),(987,3383643),(988,3416411),(991,3514715),(998,126458200178759),(1007,3481959),(1009,1121498023584923801),(1022,37480832969660159670714408),(1023,623996742093032377856596467912),(1025,932346290217803914),(1026,113813011087535),(1027,3481969),(1028,133055336538247),(1038,1414199006430904349),(1042,1035928531555958927),(1045,1035929630799093894),(1046,3449191),(1048,101167351988371),(1050,1121528812863414441),(1051,83571004678233),(1053,4612231017210392854588),(1054,576493741612023834),(1059,3383667),(1060,27918336062),(1061,28186771518),(1062,28455206974),(1063,38689869442724232757370942),(1065,7140032177226189380179675566579744),(1066,1139534415280079048),(1067,10335953035),(1068,8486322008206566809616),(1075,1121523314097250473),(1077,1139547609419407541),(1084,96768768655499),(1088,1094498418939273423),(1089,1089987120784138406),(1092,13892796561),(1094,1013428127551553683),(1098,138553498763357),(1101,7896044216647773003834),(1103,138548934877277),(1105,8929260077801043804294),(1106,133606837706953),(1108,69520097640890996618215539),(1109,123155504037921),(1113,9150548930945954291766),(1122,100949475365906288218857486),(1150,626471413208890032881357258924),(1151,1085468127255666827),(1157,623996742129880789318294290492),(1161,102816082444422),(1168,1261601),(1169,1094475876803018909),(1173,95667176218673),(1174,14832836817),(1178,68009899709672679297040544),(1179,9150621011627119288416),(1181,114363102224523),(1182,1058459725644292241),(1183,1630361895557521450),(1184,73450914556265487358607560),(1185,3383599),(1186,911193692718559914615343013959),(1188,673463562802440916150167601159),(1190,1040455771018895529),(1191,28723642430),(1193,136351656902713),(1194,4722911475605067776056),(1195,316949223900415307494430392345),(1197,129206576603275),(1198,4722803380417380991008),(1199,1058444880224018600),(1200,9187573055923462799541),(1201,3383611),(1202,3099395317540793450536),(1203,4722911482202137542712),(1204,38689869460746876463071270),(1206,4464634545523806371902),(1207,127008761110697),(1211,950361786426810506),(1213,38689795660246588066226193),(1214,1135041812513841332),(1219,9335174025159879524520),(1220,8523364131641947734150),(1221,11142315338119512449038),(1222,15100928145),(1223,76473708761179823231574216),(1225,132506722082992),(1226,12987156414964926521376),(1228,14430118089),(1229,118210789073042),(1231,1035928531555958918),(1232,1044962122311065775),(1234,1085491219751624864),(1236,12685074613),(1237,3514721),(1238,3481935),(1239,1085491219751575712),(1240,3449143),(1242,9335174030110903509197),(1243,3416379),(1246,10537361542),(1248,1040449725382910154),(1250,139103322218696),(1251,3481903),(1252,8634116679520457720015),(1255,4722830383871055749134),(1259,127005875388591),(1260,2892119),(1261,3416445),(1262,1121530462063755417),(1264,10737639439),(1265,136901480038553),(1267,213310893555784),(1268,100616455323795),(1269,12550668435),(1271,102815075745926),(1272,87970192343098),(1276,12550627462),(1277,11745312907),(1279,9799065678),(1282,13892968602),(1285,3383631),(1286,1116978477884440669),(1288,1139543211977187537),(1289,2842967),(1290,4243165516503265624090),(1294,1896072624640409638),(1297,8301989706252201984112),(1301,4722803382616404246560),(1302,85770296074299),(1303,1044962120432017583),(1304,1040432130981970062),(1305,74962293200719307437891782),(1307,12550070355),(1308,15771295827),(1309,13208413754460270542886),(1311,1085491218744606873),(1312,1558314197057093658),(1314,118761685950611),(1316,8523413693231168536710),(1317,102816686727315),(1320,1135039063399211180),(1322,75264524642109967430238414),(1323,1040445877024571527),(1325,3449203),(1326,1053956125547159690),(1327,1053956125546889354),(1328,132502963200105),(1329,10537353369),(1331,833263249520951440),(1332,41376927422658410936198717563786805270),(1334,86322065784966),(1338,132506252378321),(1339,1918659564040838266886),(1341,13208332681418425950255),(1342,3416435),(1343,136351858401432),(1345,91277847263391892178780174),(1346,623997044324487282064853745838),(1348,13651153631026661179442),(1349,100617193644201),(1352,8633913992245169733770),(1353,132505379938511),(1355,87971266175115),(1357,13892845703),(1358,111225640025575111036100625),(1360,1117027414004408500),(1361,3481963),(1362,103915594293390),(1364,12483739711),(1367,3416427),(1368,554653358258817627955743113248),(1369,72846045714492562034884760),(1370,9298244509316563935374),(1376,1085491220020134095),(1377,113809252540554),(1378,13892706350),(1379,14020088508102268911676),(1381,579425459516324627911827079302),(1382,93469629595694),(1383,136349642858551),(1384,13892796551),(1385,109412398870107954765848623),(1387,94018982756491),(1388,11437733490063571353655),(1389,1035946125889749135),(1391,1035946125889749126),(1392,123705394077835),(1393,27717009467),(1394,9150404784419448447030),(1397,1013428127551553739),(1399,13577366650333239574576),(1401,1040449725315760270),(1402,123709823844505),(1403,9150670557827942711496),(1408,7969952822573982228616),(1409,114363102478511),(1410,9597706286),(1411,134704738697416),(1412,1044953869195321459),(1413,14430126281),(1414,1080963428250878096),(1415,123709823778973),(1416,136904298930380),(1417,123709622509772),(1418,102261762416683),(1419,123707608735891),(1421,9298280542513307254996),(1423,133056142303399),(1424,101167352160403),(1425,4612231017210124419128),(1426,4722803382616941117472),(1428,4722848418612812308542),(1429,563003285238792254),(1430,3099408829990284967942),(1431,1085497268072161446),(1432,136904298914002),(1434,7505387856700126030729720984199195),(1435,13356005721448725102666),(1436,1008908581582118970),(1437,1121528813870252208),(1440,8523206506205483950226),(1441,8892375597952793968813),(1442,9187564043223428407462),(1443,127008023134415),(1444,1121528813870399654),(1449,1085494518957400233),(1450,13577348635934797389872),(1451,111225787599529898527817745),(1453,1035925232752582790),(1455,100616656593031),(1457,13892796555),(1460,38690090731581227435180057),(1462,114363102478471),(1463,133602945056915),(1466,123709823778849),(1467,8486466158589753508040),(1468,1121520017039089872),(1470,130307229155533),(1471,2072682),(1472,13208413754460270772294),(1475,1040455771153162409),(1476,1121523315976364201),(1478,13208386729564038815782),(1479,8560329705974331457736),(1480,1040455772629491847),(1481,1121530463808970968),(1484,1080992019110232231),(1485,76473708761179823164465352),(1488,123709354016928),(1489,9187573055923462799573),(1490,1121528814205984976),(1492,616566985868164852638689968280),(1493,12323397936965327913039),(1494,4612194984016132833342),(1495,123708816728209),(1497,9335169526511208620205),(1498,127558852591655),(1499,127000640020519),(1500,1121528813870252205),(1501,576949579437753854169768378502),(1502,133603012305043),(1503,76171514199766513923891408),(1506,9187573055923462873301),(1508,4243124979158011674630),(1510,940939013525417482116043071517),(1511,8486321992267675230262),(1516,1085463728873414798),(1520,8486470661088258408595),(1523,12618009843415447429145),(1525,3210111814629904146450),(1526,4464548963385447268384),(1528,10738606215),(1529,534850550051423518200243028102),(1530,15100747918),(1531,123709488152729),(1532,1139534415615697111),(1533,75264524642109967228846280),(1538,12550643857),(1540,118211594018951),(1542,1666456664415027250),(1543,1121523865061097589),(1544,114852565094406983399596124),(1545,1085494518957547718),(1546,1121523315976626377),(1547,132506990485703),(1548,132506990485680),(1549,1504253408134668358),(1550,1121528814205984944),(1551,222108463186019),(1552,14497275975),(1553,198465338834984),(1554,69520134529876093897367686),(1555,828762948495360138),(1556,127008090284167),(1557,1139543211440201929),(1559,1085491220020101280),(1561,13577366650333038387277),(1562,1085491220020125856),(1564,127008090284233),(1566,1666466566462398514),(1567,297137346941367964621597106216),(1569,8560329705972183711912),(1570,1089973376687325330),(1571,1089998115900416135),(1572,136904701567177),(1573,136905572950073),(1574,9187564032779745624237),(1575,136903762043084),(1576,1121523315976560841),(1577,12987070831177098764368),(1579,16242204859),(1580,76171514204273961841959128),(1581,9298280542513911234761),(1583,101716906614956),(1584,1139547610493149365),(1585,1135044011537080521),(1587,15101026461),(1588,10469777501),(1589,102816619479187),(1590,9187564045425672847533),(1591,134706416558269),(1597,9150670557827942441133),(1599,132502963167313),(1600,1310747),(1602,8892393620597372199057),(1603,1121530462130856089),(1604,113809990828177),(1605,1044962122311327951),(1606,113810192154769),(1608,7969961764345248038926),(1609,1121515068766748853),(1611,9335174029561080512725),(1612,4464548965584940433470),(1614,1139547611365736648),(1615,85221950218374),(1616,13651153627726985224245),(1617,12550643865),(1618,14429085767),(1619,13208413748962376736809),(1620,819750800968704143),(1621,36272091640008665385730100),(1623,127006881923177),(1625,133605160050835),(1626,9298244509318241714379),(1627,9187564043225576104141),(1628,1058460275534569670),(1629,76171514199766512648708300),(1630,1085495067505270953),(1631,128657290551497),(1632,131951059410991),(1634,1013430876330262673),(1635,123709555286161),(1636,7708187196958688130282974519984208),(1638,13355924648406880313355),(1639,133055471313042),(1640,127008090284239),(1641,8486497688185728516296),(1643,9150666051479267909830),(1644,1121523315305160857),(1646,1540294300385599510),(1648,87971467518094),(1649,1540294300385599558),(1653,37783101309046415067316241),(1655,233104854622267),(1657,1139547610023592096),(1662,1121520016837714127),(1665,15100780698),(1668,114852675792881974466011165),(1669,118211392684167),(1670,11437499272096421175334),(1671,4612194984015730008106),(1672,123709890822301),(1675,4722803376017924947997),(1676,38689869460746876731506730),(1678,1085463729074946190),(1679,4722645732437975711782),(1680,8486322025257252274310),(1682,9187564045425740357849),(1684,1085496716772638891),(1686,114363102445743),(1688,8117414157133615882380),(1690,11437526291494759424041),(1691,118761685377159),(1693,1085497266528559277),(1694,11585118287070851620893),(1698,4722884429816101527578),(1701,8633913992245169840270),(1703,127005942538415),(1706,8523413684433464967302),(1707,1630427866859126826),(1708,127007553347719),(1709,1040455773166624934),(1711,69823804979453883109982342),(1712,1139544860908814445),(1713,13651113095329600725047),(1716,4722848400468722704410),(1719,73148498426729119146459279),(1720,14429134919),(1721,127008760782983),(1722,79171347030041),(1724,138546586230899),(1726,8486511180284925698087),(1727,1035946125620723795),(1728,15033409629),(1729,1013428677307007133),(1731,10805551197),(1732,1139547610023583904),(1735,1049465171377447046),(1740,1040432681274720431),(1741,1121528814205796553),(1742,12322888959833724805134),(1743,111225898279992691517685777),(1746,13577731441903123890273),(1749,133055739748507),(1751,12550561934),(1753,2072634),(1754,113811198722191),(1756,1085463729074913426),(1757,96768433111086),(1758,842269348727054478),(1760,9298244509318241452204),(1761,11745312914),(1762,11745247375),(1764,101167352111273),(1767,8486475169637231820934),(1769,85768416796697),(1770,10336018460),(1771,1925234),(1772,129201005863029),(1773,126458199138375),(1774,1013428127618662560),(1775,1532028),(1776,74962293209700666021634215),(1777,1504261104783188038),(1779,10738704531),(1780,138553297805468),(1782,1008925627905581208),(1783,1135030814645682332),(1787,127558852501670),(1788,123709286916241),(1791,132503232192687),(1793,75264524642109965081100456),(1795,1008923428546789520),(1796,12987016787981905813536),(1798,12987070839973862440977),(1800,1085491220020134100),(1804,132505379938449),(1807,13355929156955920621615),(1808,1121523315976298665),(1812,9335151509361906786461),(1814,1630414672786972714),(1815,1080981022584717456),(1816,1085495067438088337),(1820,1121528814205788361),(1823,136903627759817),(1824,100949106403997718168330257),(1825,8929061901823173083271),(1828,1261583),(1830,102265051635847),(1834,7600761199081552486428),(1836,93694038682141518159069203),(1837,15100780691),(1839,15100698652),(1841,1094475326510383247),(1843,136904768413877),(1844,14020088512500852023325),(1846,1558298802887548957),(1848,109412398870107956040917039),(1849,132502896590993),(1851,1824026575072108616),(1852,1842038771873669164),(1853,123617277286611945135743031),(1854,113812004118673),(1855,1914089222441812010),(1856,91279803032621260193792047),(1857,932341891634380939),(1858,8523413693231168536719),(1859,932345739992227975),(1860,10537279627),(1862,1121530463808970936),(1863,127008760971369),(1864,623997044324487282614945054891),(1866,15975398314228970872870),(1871,9187573055923462873297),(1873,1053939631262097546),(1874,921139219441970303187357696050),(1875,1121528813467697312),(1876,8301994203254759858316),(1878,14314948153214964662301),(1880,1121528813869506649),(1881,891425031574052344718489354278),(1886,1121528813869989997),(1887,1121520016233693344),(1889,9335174032310597722319),(1891,132506252443793),(1892,1085495068646301872),(1895,1040432681274572938),(1897,8633913992795529773222),(1899,16980459747),(1903,9187564039927443488925),(1904,1134960438317400096),(1905,1049431081818857606),(1906,96768164479022),(1908,932341341542989959),(1910,842269349196734606),(1911,824254950418817166),(1912,70126220951324129169359015),(1913,1540350382927929431),(1914,86321461862534),(1916,113259361722383),(1919,1990762),(1920,8265136755452319170704),(1922,35063091911807356153290778),(1925,1121528813870317752),(1927,133602945179801),(1928,13651108582384124518455),(1931,222655064268806),(1933,98967926169768),(1934,108203104088588605979025455),(1938,9150666051479267893455),(1943,72846414748457629229113520),(1946,127008023109771),(1947,74961702814824861019668632),(1949,837755300987248698),(1951,8892344074405005230233),(1953,1035913683047768091),(1954,842273747645841542),(1955,584378731421040985658298343599),(1956,14429134931),(1959,91277847339953085911261201)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2523580 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c2a066c3d90831 0x16bc19e42c38a12 0x84441e433d8002 0x213455185ec86df) (w 0xe9e00088db07b2 0x237442e8cc116ad 0x337450985c6877f 0x14b472a446588f6)) (q (w 0x316a2c0cb2512ba 0x21c1b845af8cba 0x44c72c45c7841e 0xfcc1fd85ec8bbf) (w 0x7bc0f385a487e7 0x30742048b3a83cf 0xbce1bd82f283df 0xedc1dc86230c8d))) (q (q (w 0x21d46e988d68773 0x188e5e788b887f7 0x40235bc4db12b9 0x29c1368d210052) (w 0x16a610885a88203 0x2c3a35cc0210675 0x27e454b46f79a22 0x1c1e460819113e2)) (q (w 0x1b4c46983a511b5 0x41b888a1140a 0x173a1d2c8d90042 0x361c33e8ac70fd2) (w 0xa5c47183470e2e 0x19ac33286cd068a 0xdfc268847301e2 0x3c744b481ed075e)))) (q (q (q (w 0x8c40e281890b12 0x63c03e8371139e 0x212453e87611072 0x4450884b105a) (w 0x23641b988af0042 0x2c5b188a28463 0x63c32e88090462 0xdfc3d2841c8463)) (q (w 0xf644cd8297929e 0x2436989ff11b6 0x63c03e80210002 0x13ac59d88e086e7) (w 0x1f147048b2511ba 0x1d8446b887518d2 0x68c60280c9018e 0x446980a9034e))) (q (q (w 0x6240c8818f0042 0x1c2462b8d5e8e13 0x1974404823106e6 0x329420e4231831e) (w 0x361c3dc87a50a3a 0x238c1ec8849129e 0x436986cd11b6 0x63c03e81890042)) (q (w 0x8c41b9ca0511a6 0xe9414b85b88463 0x234c46d859707b2 0x450282650446) (w 0x81c03e865d0042 0x1c2403d8d5e8447 0x88c450837111b2 0x2024118820700aa))))) (q (q (q (q (w 0x1f432e8001115e 0x114453f407b831e 0x1c24098ccd10262 0x20ac36985970452) (w 0x2c5258c6b04ca 0x1ec404818900aa 0x2372111c18f0cba 0x69c12588d70c96)) (q (w 0x20ec46980a911c2 0x24010899f0262 0x238c1b98d87068e 0xd1416a86cd0372) (w 0x62452582b103e6 0x1b442cb88db11be 0x1342098c18f004a 0x361c6488ccf052e))) (q (q (w 0x236c010800107b2 0x624118c6cd11c6 0x4c44ff86d100fa 0x1f41184131831e) (w 0x63c0988c6b13fe 0x1b4c11186d10312 0x7fa098c6d111be 0x376c3d142238002)) (q (w 0x236c1ec80210002 0x11c1c4878e8463 0xeac2408477127e 0x16242ad841d07e6) (w 0x26b41ec80cd1652 0x253c3df884d1546 0x30740f88e02852f 0x12e417643739692)))) (q (q (q (w 0x163c3eb8e7912aa 0x1dcc42687df0b4a 0x116466043898dfa 0x29b40c443a588b6) (w 0x163e2de8f1c8903 0x46a101c2031dc5 0x14ac64c45a58042 0x1ade00086b68c97)) (q (w 0x18a384cde104d5 0x10f40cc40638d92 0xdfc6348a148333 0x21d426e813f11be) (w 0x137411088d50666 0x6440d3887511ae 0x2a6c370833315a2 0x2c04980010042))) (q (q (w 0x4fc568422191aa 0x2a444508d690e1f 0x1b4446080010bca 0x24c77f82fb0526) (w 0x1c6c0eb85648e37 0x24c46b845b14ae 0x4fc1498d688127 0x223a0ebcad105f6)) (q (w 0x6441b3445b8dc2 0x1f140008a9b0666 0x10c400080210ec2 0xc8c22d43678016) (w 0x2db41e8894f0f7e 0x1b44460809306ce 0x235400080210442 0x330457740938016)))))) (q (q (q (q (q (w 0x18c515422191ba 0x88422c88d70a62 0x1d8440086c911c6 0xc8e21880210002) (w 0xc5c360869906e9 0x136c43a88e116be 0x14c44ae84d309ba 0x8422c8a9311ae)) (q (w 0x75a1b3c4310002 0x75e46d88c10002 0x784660832306cd 0x6ec0ee81d31a3e) (w 0x84127821103ae 0x74e46d88c10002 0x2c0e9869f1141 0x10bc0148c4483a7))) (q (q (w 0x237c23d852307a2 0x844a787bf0d9e 0x141a0ebc70f0002 0x2c0e981d7004a) (w 0x223c2998dde83a7 0x2b4409f815500ca 0x237c46a80010042 0x24c0e9800b0da2)) (q (w 0x11bc424406591aa 0x1400380648127 0x75e3d984be83a7 0x342a0f0c0071c85) (w 0x74e0e983238146 0x23721b3ca931465 0xdd646b885d0a9e 0x309222dc0050d3d)))) (q (q (q (w 0x161204fc005013e 0x6d4586446f8322 0xf640a480be897f 0x214066450790e6) (w 0x357c6548d0a8a47 0xffc1be45659ab6 0x177465e86c487ff 0x2540cf818c8bbb)) (q (w 0xffe1cc83fe8d3f 0xbec34682cd1e35 0x6940c442fb984e 0xbee12f82fa8d93) (w 0xade03e8263056d 0x15da368c79d1b3d 0x25222bbc23f0496 0x1bc47e402d805a))) (q (q (w 0x2ebc6fc801b1d52 0x1d2200dc5450b06 0xc1c176470f82a6 0x137e27084de8e37) (w 0x20f21d8c3b10b09 0x145420a471d8002 0x2ee42e881188a2b 0x1cbe16689d68e3f)) (q (w 0x1cc6217805d14bd 0x2942399c5d11d21 0x1b2c30282490c9a 0x9264028b03163e) (w 0x2cec2e884230b61 0x7f40f885b68847 0x16c62268cb883fb 0x462111c2231bc5))))) (q (q (q (q (w 0x19362e88b3b1d92 0x4c23a3c377131d 0x16ec15b413193f2 0x1d260008954856f) (w 0x7fc25947538042 0x21741dd865511ba 0x1f404a837f0746 0x234c2fc826b145e)) (q (w 0x2e1c346820104f2 0xb340768325140a 0x311c39182f90016 0x76401080010d42) (w 0x7fe08b86d313ae 0x20044d682b70c8d 0x9bc21f8ae3109a 0x9e605388d28403))) (q (q (w 0x237415bc85d0402 0xb8c1338dff04fa 0xbe418a81b9043a 0x8400080090552) (w 0x1b4c4eb88c103b2 0x309a1d1c1ff11c2 0x6dc1888b45011a 0x23841d182bb036a)) (q (w 0x1b4c4eb81d903fe 0x28c413e82b6811b 0x37fc78d81b911ba 0x230401080010552) (w 0x22843698a8b13ae 0x228436981d9188a 0xb34189895e83ff 0x21d40ff8d4f04ce)))) (q (q (q (w 0x22844eb81d9011a 0x6e41548dc4811b 0x80446941ff93ae 0x237442e80f1168e) (w 0x6dc13f827d0576 0x840008a3103fe 0x1b3c54589d71182 0xaa462241ff8da6)) (q (w 0x76454581ff1e36 0x7fe36789d70da6 0x8740dc8601170d 0x7fc6a78267059a) (w 0x7644eb86cf011a 0xf6420e408d9142 0xdfc04688db11a6 0x26b405388a10a5e))) (q (q (w 0x1f40108001109a 0x7fe450808d0b2e 0x7fc54880091889 0xcfc450808d03b2) (w 0x12ca0ffc8a113ae 0x237442e82790da2 0xb340dc8dff04fa 0x1f41378d4f13ae)) (q (w 0x7fc51882670d16 0x268429785bb06fe 0x22840ec80010b2e 0x7fe731808d811a) (w 0x3662100c8a103b2 0xa444a681f90cea 0x9ac518823d011a 0x87645081d90402))))))) (q (q (q (q (q (q (w 0x99e0dc82ab13ad 0x28c411e821d0506 0x2340ec820104d6 0xa0413342019142) (w 0x80404688a104fa 0x7640ff826a8403 0xd920ffc8a10402 0x361c0c442018496)) (q (w 0x1b3451b88e31652 0x2354469800513f2 0x87600088db0042 0x3be419e8e8904ad) (w 0x1452481bb04ba 0x1bf43ae88d50b2e 0x236c10880210002 0x99e660898a847b))) (q (q (w 0x7fc10e823d1181 0xa6c23c866a843b 0x1fdc3fc870b0e96 0x7b431c861b0ffa) (w 0xebc0228015046e 0x1d745c6825d1a3e 0x29f442687df0dfa 0x162415983f71092)) (q (w 0x8f6010896c846f 0x5ba12ec3511075 0x9bc76442798cfa 0x51e0a3855a8503) (w 0x20ec6a285170329 0x38c2148c67d053e 0xf4c20a429b850a 0xe8426184d90ad2)))) (q (q (q (w 0x253c3d987a5070a 0x158c25b851e8553 0x2241c3841a8557 0x13542b1851d165a) (w 0x279a159c4d90ad2 0xaaa15bc5270a52 0x12f415984c301b6 0x22415440db870a)) (q (w 0x36c2b484b71b3a 0x253c3d287b30f7e 0xaa628a856a81b7 0x10741ec83c707a5) (w 0x159c4f387410826 0x1f7c15484370866 0x117c42687bf1356 0xe1423a847b0042))) (q (q (w 0x21ec08885aa8553 0x43c5fc8c348557 0x43c4e28f3e8567 0x2b6c0c742cd947e) (w 0xcfe18d84ca8627 0xcb21b2c4590855 0x3bc42d943878246 0xd2414c832e8743)) (q (w 0x13d466e88d48747 0x10fc2e643af89a6 0x236c13c88dc878f 0x15041c0427991c6) (w 0xf4e29088e08703 0xfde5dc89610371 0x42a0b9c1731181 0x2fac20c410b8002))))) (q (q (q (q (w 0x1b2c2cb8c428827 0xaee32e82ba8833 0x237a23ac69311bd 0x197434d44798b22) (w 0x130e32e869c897b 0x237a28ac65d0b2d 0x1974247451f8cda 0x149e0008572891f)) (q (w 0x1aaa294c0010add 0x4356452f8002 0x121624288de8ac7 0x1232244c48911bd) (w 0x122c46f448d8cba 0x15a6000863e8917 0x19022b7c0010dcd 0x437145738002))) (q (q (w 0x15c600085708b23 0x1b922b5c0010ad5 0x197436a45978002 0x173634888de8b57) (w 0x191a15ac2b511bd 0x197455045f98002 0x18fe32e8b1a8c37 0x237a320c00116d1)) (q (w 0x2f1446f46479746 0x19b600089668cab 0x237a2e5c0010b95 0x45e64675977a) (w 0x1a4632e8c588d17 0x318a349c65d188d 0x32cc46f469b8cba 0x1aae000884e8d3b)))) (q (q (q (w 0x3112356c8a511bd 0x197438c46cf8cba 0x1b5632e8d6e8da3 0x36aa371c65d18dd) (w 0x44b446e58cba 0x1bf60008d9e8dcf 0x255a38cc94111bd 0x4338474b8002)) (q (w 0x1d56000877a8ce3 0x345a2f5c0010bd5 0x40d747598002 0x1d6e0008d18835f) (w 0x185a3afcf0f11bd 0x43d746178002 0x155600085548ec3 0x35122aec0010ab9))) (q (q (w 0x197403347698002 0x1dae000897a80cf 0x237a3b6c65d1215 0x442947779246) (w 0x1dee0008d088ef3 0x23a2f1c65d0bc5 0x19742f0408f8002 0x1df632e88088bc3)) (q (w 0x1e0a3bfc65d1105 0x220446f47838cba 0x1e6e32e88a28f27 0xdc2030c06111bd) (w 0x19742a843718002 0x49e32e81268aa3 0xeca0a1c65d0285 0x19744be43b38cba)))))) (q (q (q (q (q (w 0x432e836c8f3b 0x85e000821686db 0x15321b1c00106c5 0x425a454d8002) (w 0x125624a88de896b 0x29229fc65d0a7d 0x12b446f40a58cba 0x135e00084d6895b)) (q (w 0xb2a3cfc65d199d 0x652165c0010cba 0x433941958002 0x19be000866e8ce7) (w 0x1602266c4cd11bd 0x197419e45818002 0x10a60008428867b 0x35a233cc0010cf1))) (q (q (w 0x433b47a18002 0x1bfe00086fe8cef 0xee21f3c3e711bd 0x42e343b98002) (w 0xdbe000836e8b8f 0x237a14bc001052d 0x4049406380c6 0x78632e81e08127)) (q (w 0x6623d1ce9f11bd 0x2dbc46f41998002 0xe2600083888f4f 0x232124c65d0491) (w 0x197410e408d8cba 0x8de0008236843b 0x36a148c0010521 0x415440db8002)))) (q (q (q (w 0xaa632e82aa8003 0x1062155c3f711bd 0x24ac16843f78cba 0x7d40d1803885a3) (w 0x3a400381390276 0x13f419f41f585e2 0xbc618b89dd13c6 0xaec0fa80e90799)) (q (w 0x7d618b886b0d8a 0x266a19fc0a70991 0x28400387650052 0x10662968908879b) (w 0x156a1aac35511b1 0x843b6465d98d2 0x8429981468ecb 0x5741e6800a828f))) (q (q (w 0x19f42b1476d82b6 0xb8403d828e8f57 0x4c4457407b8eda 0xcc203dc3cd00f6) (w 0x52429983510bd6 0x234c0a3888e879b 0x27ec79a813f02a6 0x1b1a2f5c8db11c6)) (q (w 0x46a363c00b1b8a 0x1eb646b876d887a 0x1a7c6c381a110ba 0x20e41e6888f1bce) (w 0x26dc0a787bf0612 0x1b1c03d88c1026e 0x236c2f5833f11a6 0x17ae03d88e31552))))) (q (q (q (q (w 0x235c43a8dd90ae9 0x2f24606457591c2 0x2f401685b30062 0x313c4c9826f04c6) (w 0x298c43a85750ba2 0x276c3458417111e 0x1c8450587b7108e 0x1f143e388dd0e56)) (q (w 0x14a421e86490f9e 0x1f419f88d311ae 0x25442e81891b0e 0x134c268837f031e) (w 0x23046eb829f0996 0xf4c447402d80f6 0x375c01681a109ea 0x1ec46088e30996))) (q (q (w 0x103440e402d8312 0x223c0d087ac8063 0x11cc245829f0062 0x2546c3885d005a) (w 0x2304471818f0312 0xb619f88d300f6 0x26ac598823911ad 0x1484269878111c2)) (q (w 0x223c14f84cb103a 0xb40a88dd701de 0xb603d88c111c6 0x7f409780cb0079) (w 0x9ac01585b70792 0x76c1cf8c29031a 0xae016800b1b8a 0x54c44783510ed1)))) (q (q (q (w 0x1ec46089fb027e 0x17ac6eb802b11c6 0x3482015c07b1552 0xb6002809b044a) (w 0x223a01ec76d11a5 0x54c4fd40cb8d16 0x2bcc10b88b0825f 0x22c43c683c083fb)) (q (w 0x7f40f1821704d6 0x22e40028607036a 0xd9429688b483c7 0x235410b88b1083e) (w 0x22e400e814903c6 0x7630388ad1116 0x78e1e285891cfd 0x1cca0fec1430995))) (q (q (w 0x234a11ccb4904be 0x3fc0bf4217842e 0x5fe1cb88d681ff 0x236c46985ad111d) (w 0x8410b88da84bf 0x85e2fe82070c0e 0x24ec21580a70451 0x17f4317844f0806)) (q (w 0x338a131c2170486 0x14b426d854d13b2 0xcfe470888f11ae 0x743da8e9506d9) (w 0x134c28582fd19c6 0x165419f80e71d1a 0x7645a088d501fe 0xf7c208820715e6)))))))) (q (q (q (q (q (q (q (w 0x189437486ed0dde 0x18f402780590012 0xdfc22e84310cc6 0x6ec2ff8055085e) (w 0x85c49d878d10f2 0x98c36682270456 0x6ec2f185fd0486 0x10bc3c6837f10f2)) (q (w 0x89c2ff80551276 0x98c36683df0456 0x7610b82430bfa 0x18b4315840905cd) (w 0x17f41218217003a 0x2424736889c803b 0x1562de8b8c809f 0x1bd202cc1b50c89))) (q (q (w 0x3c7445640ff925a 0x2920dac8cb1192 0x3bd2113c8af053e 0x3c74457424397e2) (w 0x231c59c826084c7 0x236413188da85cf 0xcfe14f87a084c7 0x107a1b6c5410a19)) (q (w 0x14e412e439f8292 0xf4e0d289528783 0x4d2201c4b10979 0x46a204c37b095e) (w 0x2ce408d440d8a56 0x10c464c4417918e 0x196c143885c885f 0x176c08d8431087a)))) (q (q (q (w 0x228404282d68917 0x3212042c26f04fe 0x1acc336446988d2 0x12be0b0829f119e) (w 0x5e4292813f083d 0x91412385950dea 0x23543138c19050e 0xa1c32b41798322)) (q (w 0xdf4714859508c6 0x12c631381b7097a 0x12dc286c29f0329 0x238433684af0d66) (w 0x644087802111aa 0x1d2426d88d6895f 0x8446a86530b76 0x16544708627050e))) (q (q (w 0x64408786271c52 0x23a2294c4af0cf6 0x243423d8367020e 0x1f465482d7165e) (w 0x1bd429281770316 0x9fc12285951142 0x305c0bc826f050e 0x19ec29483791832)) (q (w 0x189c0d9810f095e 0x64401082e111aa 0xf0c38286f482ef 0x189c71483610792) (w 0x1c120bcc1b70c36 0x129c1b6837d0792 0x16ec3a44367925a 0xd9c37a82450ca6))))) (q (q (q (q (w 0x5dc269861b11c2 0x1b2c0108627036e 0x132a0bbc3df0d9a 0x64427d8139094a) (w 0x34ec23183fb1c32 0xc7c1b086270b2a 0xb8415981b3036e 0x64415941398322)) (q (w 0x305c267436782ee 0x100c0c0436d8a8e 0x1b2c0bc836d0dea 0x6dc14382470b2a) (w 0x60631383df0322 0xdb60db80670de9 0x12c41b683cb07d1 0x189c1ef81811832))) (q (q (w 0x5dc09c83670303 0x644159818082ef 0xf7c63484648303 0x2ac74487070336) (w 0x54c0c44117822e 0xd9c08b859486cf 0x136c39687010e72 0xfc47083050602)) (q (w 0x2354567822f0016 0x6440bb88d70302 0x31a41ec828c807f 0x93403788db111e) (w 0x1b2c46988a1045a 0x189c14382130c6e 0x2b3c4f588c10012 0x5ea037c19102ee)))) (q (q (q (w 0x3e40a88073026a 0x2b3c17e806f0b2a 0x1be0c8817711ae 0x1bd433d8f0507bd) (w 0x10f464c40f98c4e 0x14942a3839511a6 0x1e1478b835701f2 0xc04460872d0362)) (q (w 0x23840cb86cd060a 0x8bc36b885d0b2a 0x235c0c088d50042 0xfc1998177001a) (w 0x360bb8acf00de 0x22c0348ad70499 0x3201fc627050e 0x5dc0c88acf059a))) (q (q (w 0x34ec634842e801b 0x189c16688e111ae 0x2b3c01083610322 0x3409c88d502ee) (w 0x39b406d8000801b 0x6010888f11b2 0xa7c3b486cb0465 0xcec39088c107be)) (q (w 0x842ca8e731142 0xd7411f8361068e 0x3a9c5088cf280d3 0x34034806f8322) (w 0x36e199800a80d3 0x13ec66940f993d6 0x152c46b800111aa 0x15c37a400191a6)))))) (q (q (q (q (q (w 0x8b412680710002 0xfc45080f91182 0xf144d681910c6e 0xfec01081370f72) (w 0xa1c3658213183a 0x189c00680690b2a 0x17c2ed84688003 0x1d3c450403f8c4e)) (q (w 0x1e8402fc00b00af 0x34c40be813f02a6 0x24c4cc88d481f3 0x19ec2ed83df0cb6) (w 0x65461c8340822f 0x19ec08b808511b2 0x142c2ed80e70d7a 0x21d442e85490a8e))) (q (q (w 0x1b34460829f1aea 0xf7c0108001007e 0x307201fc00d0c4e 0x236c11380f9048e) (w 0xfc37a86cb0cf6 0xf7c17088c1053e 0x1a400086cd0c4e 0x1bc46b8191001a)) (q (w 0x1c0c7084001801a 0x151437a869514ea 0x2402006c3610c4e 0x1d7446389030b52) (w 0x22841fb833b072e 0x2d0c218826f04fe 0xb8426986b50e06 0x1a5401080010366)))) (q (q (q (w 0x189c1ef86cd0dea 0x1a64cc81fc807f 0xa7c46583631191 0x104403488d50126) (w 0x9fc70140698862 0x6d2037c1b3183a 0x16ec46a88a11ac6 0x20b452d81fd04fe)) (q (w 0xea46cd86570ca2 0x39c208806f00d2 0x19ec34a8515007e 0xb8436686f50d96) (w 0xd8431383df0042 0x122c46b403f801a 0x42a380e70c4e 0xfc292800d0042))) (q (q (w 0x9843b882a880d3 0x313c28588d50752 0x14942a4806909a6 0xf7c010800d007e) (w 0x1b2c0bc400d8002 0x305c609403f801a 0x189c36585150a8e 0x11ec28688c080d3)) (q (w 0x1bd433d80210d9a 0x1864313836100d2 0x6dc25e84a3007e 0xd8403486f5001a) (w 0x16a446c403f8c4e 0xcec3ae88db1182 0x2ecc1f888a104de 0x1b343658021007e))))) (q (q (q (q (w 0x132a006c3df001a 0x840b0403f9602 0x30a4101803e80d3 0x3ac101813a807f) (w 0x132c614803f091e 0xfc269817e807f 0xfc432b86530862 0xc7c01080010c4e)) (q (w 0xf7c0db81b305c2 0x27242c088d6807f 0x152c269892d15ee 0x1b941a18bf2810b) (w 0x133c250848f01d6 0x1bd42a580850996 0x68c033803f048a 0x340008627034a))) (q (q (w 0xc7c36583df0042 0xfe0d982e1036e 0x19e46786b305cd 0x13a042cc6904c1) (w 0xbac04284db096e 0x1dcc3dc88d700ce 0x2354010833b026e 0x3400081a5009f)) (q (w 0x19e01f83df0d9a 0x7ac0e18f170361 0x84401082591506 0xcec162875d1c92) (w 0x843d083cf027e 0x106444e4085853e 0x195c218811b0d6e 0x235404288a104fe)))) (q (q (q (w 0x69446b88db007e 0x189c11780671182 0x1b34010800d0002 0xcfa01fc6cb07be) (w 0x228444788c10292 0x141c437406784fe 0x3143ba82ec810b 0x116446980850222)) (q (w 0x1ee403383f10cae 0x4dc02787730ee2 0x189c46a833b0752 0x1b34010800d0002) (w 0x254c36583df0a2a 0x88a027c2e1007e 0x2160dd85b906fe 0x105c111857d1841))) (q (q (w 0x254c28a80851a1a 0x8419d877305c2 0x116455940c58862 0xfc432b80c511a6) (w 0x34000862700ce 0xfc36583df0d9a 0xfe36588db009e 0x234c19d80851d29)) (q (w 0x195c32983290862 0x228413f8c7b0b36 0x189c4478149067e 0x254c46d85150042) (w 0x341ef86cb05c2 0x1d2c15988d4809f 0x10c42dd8417010a 0x19c1f886570ca6))))))) (q (q (q (q (q (q (w 0x145401086271186 0xf7c36588db007e 0x21cc4678001001a 0x2ac2033c6cd009e) (w 0x233c03385131672 0x840068001009e 0x235a027c03f0d9a 0x444782cd0eb2)) (q (w 0x36cc027803f001a 0x4fc3ae8e808003 0x9fc450833f0676 0x3a0a027c02104de) (w 0x10c400040678436 0x189c6d9804f0cae 0x1b2c46d803f07be 0xf1455183548003))) (q (q (w 0x3fa01fc0210822 0x81c01f80e70d6a 0x1bc0d982690aee 0x1b2c1ef85150002) (w 0x194c32b8b7f05c2 0x20b478e403f8c4e 0x228419f83a91e86 0x3432985bb007e)) (q (w 0x1454000806f0042 0xb8431386cb07be 0x714210403f96fe 0x228419f82111e86) (w 0x3401f826f04fe 0x1454000806f0042 0xb8431386cb07be 0x636688c116fe)))) (q (q (q (w 0x15c2006c1491139 0x3be4118403f9356 0x11042b5404f91a6 0x18942278656810b) (w 0x3ae058898a818b 0x90a07cc10716fd 0x21d446b8d751bce 0x3e207fc5450322)) (q (w 0x234a07cc47b0042 0x235429280f90672 0x331c6fc83bd1626 0x21d44e2819310ba) (w 0xfec2a0853d111e 0x36c49540f981fe 0x16dc46c40db849e 0x16ec16884b30b3e))) (q (q (w 0x53c085875d0f4a 0x18cc66080210676 0x1f442e843f1142 0x2446e28025004e) (w 0x1b4c10e402593fe 0xa3c46a867311b2 0x3fe20880210262 0x16ec16881bb1bed)) (q (w 0x8419d810b0eba 0x10fc45086331982 0x94005808b10ba 0x42e03e89ff1b8a) (w 0x22bc08582d711b1 0x22c42e8cc101fe 0x27fc45080250016 0x9603e86331b8a))))) (q (q (q (q (w 0xe3207fc37f0671 0x42e15b874308f6 0x60a08bc49f0919 0xb940ca411b8222) (w 0x11ec0c1867d1646 0x4d64388887110a 0x21ec439852d073d 0x76c6dc413990de)) (q (w 0x205a09dc0070372 0x284233403f807e 0x2e4c16c81b882ef 0x5e6141827f1e16) (w 0x36ba0a7c16b029d 0x14545c88913014e 0x1b4c28a40a78da6 0x5ae05080a71492))) (q (q (w 0x27e41a282ad0015 0x5ee132809b0142 0x1b0408b80f30015 0xb7416782db13f2) (w 0x14cc41d411785aa 0x23840bec8e3111e 0xd1c1ac8021022e 0x5ac0e881b902f6)) (q (w 0x26e36680a10136 0xcf208bc27911c1 0x8446a818f027e 0x26e04d80a70da6) (w 0x29e5fd8a550b5d 0x238a0b5c09b1141 0x14cc06e417b945a 0x107c36e819481bb)))) (q (q (q (w 0x5fe14f847b0ed2 0x4de56389db026d 0x235a0c0c4f70995 0x840a74197806e) (w 0x235c35b88e0829f 0x5ee0bd88c0836b 0x22820e8c73104d9 0x67438741db9a42)) (q (w 0x375c2c9847083d7 0x4d408d88ae8407 0x3444617411b8042 0x3ab209ac37b06ee) (w 0x5041e7870b0692 0x70c19f829f028a 0x44438d4213837a 0x876209841a8437))) (q (q (w 0x32dc116cc4f19a1 0x8ce60b8af6845f 0x2c4a11fc4f519a1 0x841e242438b62) (w 0x9e61c0857e848f 0x15fa154cdd707cd 0x19ec62542ad8de2 0x5860ca81610306)) (q (w 0xe4a15bc3df11c5 0xb162f28021040a 0x2a0a166c6e11de9 0xb3e77c841d0b42) (w 0xf6410882c507bd 0xb362bd82cc85ab 0xe4c3d2875d059e 0x238c12f845f0676)))))) (q (q (q (q (q (w 0x1794208802105aa 0xb3e1ec821111b2 0x1794108825f056d 0xcf446a425f8822) (w 0xb6634c837c85ab 0x98216dc091031d 0x15ec1f742dd89d6 0xb9e0a88009000e)) (q (w 0x21e04480870e15 0x24a044c19f19c1 0x2282160c2c10592 0x6742aa42c980f6) (w 0xca601086b0863f 0x149a184c0210611 0xcf621e833b89ba 0x2caa1a0c021072d))) (q (q (w 0x9bc06b435d8042 0x68c64640d78862 0x986010826086c3 0x379a1b6c021083d) (w 0x71410d43798322 0x84336438d8042 0x37742a08582872b 0x96e010825a872f)) (q (w 0x95212cc02104b1 0x8417642558042 0xba601082e885db 0x2c8a177c02105dd) (w 0x843cc43bd8042 0xf1601086408787 0xea21e4c0210f51 0x8408343a98042)))) (q (q (q (w 0xf2e01086aa820f 0x2eb21f4c02114d1 0x8437343ef8042 0x5c6010817087e3) (w 0x2fb21fbc02119d5 0x843b744038042 0x105e010875a8827 0x154a20cc0210841)) (q (w 0x84321441f8042 0x73601081cc8843 0x1daa217c0210c69 0x8432444418042) (w 0x11960108ee088c7 0x109a233c0211931 0x840b744278042 0xe4e010839282df))) (q (q (w 0xd8a200c0210801 0x8416543638042 0x65601081948597 0x1602234c0210ce5) (w 0x841d344718042 0x122e0108676874f 0x1b2246c0210bbd 0x8414b406d8042)) (q (w 0x123e010864a852f 0xe220ccc0210331 0x8421243898042 0xa460108290884b) (w 0x88a11bc021046d 0x8416842238042 0x127e01086b685a3 0x6d20bec02102f9))))) (q (q (q (q (w 0x841e041b58042 0xf6010803c8783 0x60a12ec02104b9 0x8420641838042) (w 0xe7e010839e881b 0x4e209bc021026d 0x840f141398042 0x12860108a8283c7)) (q (w 0x5fa08bc021022d 0x8410d417f8042 0x58601081608437 0xb7216ac02105a9) (w 0x8404942dd8042 0x8601082c08127 0x1152160cedf1d4d 0x77c0f2445588b2))) (q (q (w 0xae170802a83bf 0x1b3a03dc07b0135 0x23c46b409b83ba 0x23043b488ae83bb) (w 0xb2e6be82ca83cb 0x106a251c75d0d71 0x35c451d44a59ae2 0x306c1af44218842)) (q (w 0x4608984b90022 0x1a422f866103ad 0x1a618381110916 0x15ca089c3b10b05) (w 0xc2420c88010b3a 0x375c36981e083af 0x9ac62f82f88763 0xf761ee8ccc8917)))) (q (q (q (w 0x11e1968047065d 0x1202257cb1511b5 0x14ac3b044b18e9e 0x12e626a8b2c896f) (w 0x199a25ec60703c5 0x313c5c945078b3a 0x1cbc6a7450d83de 0x14a626982608a4f)) (q (w 0x48a193c3270669 0xcbc38e8209041e 0x223a091c6b90e42 0x15841de432f8a42) (w 0x11cc6eb868e866b 0x117c3df877d1812 0x6440c4813f0146 0x375c12988da877b))) (q (q (w 0x94e03e88d710ba 0x1486267879f09a1 0xef60c883bd0319 0x64e42e8193111d) (w 0x3c6a296ca911141 0x9ae135826d03f2 0xcfc3b48b7f02f5 0x96a136c8a1027e)) (q (w 0x1e943ae841b01ae 0x6e4038845f0d72 0x6ec0ea813306fe 0x27a441885e909a2) (w 0x64413688af08a6 0x1f431b88a11182 0x25c26584fb11a6 0xfec2ca815f01de))))))))) (q (q (q (q (q (q (q (q (w 0x1e941b5841c81af 0x375c268837f08be 0x1f404b88d301ae 0x35e0af80ef0b2a) (w 0x632099c25f11b5 0x6440c4819101ae 0x22e045818c81af 0x35e0c8859501ae)) (q (w 0xea0afc4d319a1 0x33e06780d303f6 0x2a069cb0b06f9 0x6441b383bd06f2) (w 0x330206bc0d703f7 0x21d2136c26f0cae 0xd9c00541938326 0x624029897686cf))) (q (q (w 0x6440c9818117ea 0x37e20c0c0d703f6 0x13dc094c3bd0252 0x7ee0c884f70b0a) (w 0x160a1b5ce731141 0x238a1bcc19100c2 0x230444788e104ba 0x2dd4292824104bb)) (q (w 0xde427a8191072e 0x1014067437988de 0xef40c884f31626 0xde404b80790b0a) (w 0x4a2067c1fb0322 0x35c06784611626 0x64404540cf8302 0x236a045c181019e)))) (q (q (q (w 0x173410140cf9bae 0x26604c88a081af 0x4a62de8da511ad 0x22820c0c67d0a5d) (w 0x118458941fb850a 0xde66c080c28407 0x22a202c4091bf1 0xef61de819113de)) (q (w 0x22c1de815d0311 0x21c388408b8322 0x1bec2528462810f 0x1e9404588d711a6) (w 0x131426843bd88be 0x28741d44409899e 0x8d42b743898712 0x15a42b981b10ace))) (q (q (w 0x1a1461987630f12 0x119c36c8568846b 0xc042978235088e 0x276c4008827060a) (w 0x136c0c283090ea6 0x1bcc2cb891c846b 0x10761a385250cf6 0x1d4a229c4ed1141)) (q (w 0xfc2230c34118fe 0x2e3a009c013002a 0x9fc4504015857e 0x86610c88a084ff) (w 0x22da237c8671141 0x2342252c8b10796 0x101c0dc44b7896e 0x338c1d5810a880f))))) (q (q (q (q (w 0x117c13083410f66 0x238c29583c88217 0x60a1e4c8dd11a6 0x231a0c1c4a50222) (w 0x347445044a5896e 0x13162ac88a0896f 0xd0214dc5d10535 0x9ac6a74447888e)) (q (w 0x8d62de823489a3 0x13460ec852709a1 0x12820afc15f11a9 0x16e421681bb00fa) (w 0x13ce66888d489db 0x90a27bc4d309b6 0x2282121ccd10732 0x14dc2b844d189a2))) (q (q (w 0xd7c37f44338866 0xff44a28c1a8a4f 0x1e5c27186fe87fb 0x228229ec4330aae) (w 0x78409245418e12 0x6ec17e84208a8b 0x2b7c3cd877f09e2 0x744450442183c2)) (q (w 0x138c273861683a3 0x20e4295840d0786 0x18442f745478612 0x6ac00d4549841a) (w 0x1a9c2a282268037 0x234a2a2c8c104c2 0x19f42a3454b8c26 0x116e22d88a08a8f)))) (q (q (q (w 0x22822a9c4d30785 0x1ffc1b245599d0e 0x299a2b0c459156a 0x295459d8f0b02f2) (w 0x4662e881190e3e 0x2342155c5dd0555 0xc445904567881a 0x59c77781b88aeb)) (q (w 0x15de00e865682cf 0x1434627879d0995 0x13e42d741ef83de 0x143618a8dc889f3) (w 0xa142e987190929 0x13bc1ff42858ba2 0x32bc3a943ff99a2 0x262c46d44958376))) (q (q (w 0xc629980308afb 0x96c37e8bb70965 0x111e27384468b03 0x8d6045823511a9) (w 0xd2e14c834b079d 0x57a273c58d0a91 0x117c4d582610a9a 0x8de11b8a7a82bf)) (q (w 0x6542f8867b1ac1 0x2abc29285170a32 0x2cc1b84517830a 0x307a059c2110b52) (w 0x164e0bf8f111e2e 0x262c1a780ad0475 0x136c23140ad821a 0x167621e840c8477)))))) (q (q (q (q (q (w 0x162c3eb8e790669 0x199c1a7847311aa 0x19f41488a890126 0xea452d829f0b32) (w 0x8de11b8e1e8127 0xd340a080870941 0xf3c19f82130692 0x21e35c875d053e)) (q (w 0xa4647886af0a99 0x1dea19ace3f07fd 0x153630483498a72 0x3c740f1826f14c1) (w 0x158a2c5c2110b52 0xa7c33e8d0d0a0e 0x158e27080688a0f 0x30d412089af1a21))) (q (q (w 0x11641798ebe8483 0x131e66b84c68b43 0x22820e7c1cf1141 0x2844504225844a) (w 0x2a612780a88143 0x8a2141c2831141 0x93c1454229849e 0x7660ec88a08517)) (q (w 0x228204ac0951141 0x9f4450426584ca 0x16b6127879484fb 0x22822d8c24f14cd) (w 0x1c8c45045b7954a 0x174e49e88a08b73 0x267a2edc24f1151 0x297445045df849e)))) (q (q (q (w 0x17be1278d548bd7 0x357a2fec24f0da9 0x2ecc45045ff849e 0x185e6de88a08c27) (w 0x2282171c2e31141 0x36d445046199b8a 0x18ae50288a08c37 0x2282316cc271141)) (q (w 0x2f64450462f9006 0x18f669688a08c6b 0x2282068c0d11141 0x18744504641931a) (w 0x190e5dd88a08c3b 0x2282322c24f1c05 0x3bb445046499dd2 0x19467a388a08c97))) (q (q (w 0x17822bcc24f0af1 0x93c2f445e1849e 0x194e35488a08bd3 0x228232dc24f1311) (w 0x23fc450466193f6 0x199e1278b5a8cc7 0x2282336c24f1509 0x388445046158c2a)) (q (w 0x87e10f88a08ce7 0x209233bc7451141 0x93c5f04695849e 0x166e2cd88a08d33) (w 0x2282134c2691141 0x93c75146378c6e 0x103e20788a08d3f 0x2282287c50f1141))))) (q (q (q (q (w 0x144445046a79d06 0x77e12781de8a23 0x15921b9c24f06e5 0x4044504565849e) (w 0xbee17d88a08203 0x228204fc09f1141 0x93c1d046a98e1e 0x92612488a08743)) (q (w 0x2282168c24f05a1 0x370c45041eb83d6 0x5e60bc88a08d57 0x2282033c0671141) (w 0xac45042398472 0xb601688a08057 0x228209dc13b1141 0x1ec450417782ee))) (q (q (w 0x4be09788a080f7 0x2282357cd4b1141 0x93c17346b19da6 0xa6e14d88a0849f) (w 0x2282173c4b11141 0x9ac450448b8916 0xec61d888a084d7 0x2282203c4071141)) (q (w 0x1434450416782ce 0x108621088a08963 0x2282286c5451141 0x7844504285850a) (w 0x151604588d483c3 0x2c605a80b104b5 0x8e06a80231b1d 0x6446ce807d0319)))) (q (q (q (w 0x11ec0b040d58a8a 0x5a40b2875482c3 0x175c64e86c082d3 0x1e840b183ce8d67) (w 0x4341a78ac682c7 0x3ae05a80ea821b 0x11e62c38f1108f1 0x13ce26984dd09e5)) (q (w 0x148a24ac37f0929 0x125410d4523887e 0x18461a46b589be 0x1ade0ce845280c3) (w 0x1d74104827304a9 0x7142de86b90712 0x117c3d280d48713 0x217431b887481ab))) (q (q (w 0x238c2328e0d09d6 0x1b56218840c8d8f 0x169c42e837f0672 0x1f1436381c5153a) (w 0x16f440387df0612 0x235c46e88e319de 0x1b6636588c111b2 0x15a46eb8e7b0a0d)) (q (w 0x209c3b98a5b0a6a 0xea42238413100e 0x16f467783090d72 0x235c46e86fb11c6) (w 0x1b6436588c111b2 0x237411a88e2888f 0x1b2c11ac8d911ae 0x375a223c8e1088e))))))) (q (q (q (q (q (q (w 0x1dcc18488270a0e 0x141e1d48a5b0d72 0x151a29ac8c111c6 0x111c3198dd70bca) (w 0x111e36588e311ae 0x21722b4c19d106d 0x354082843d0c6e 0xb8422988d3084e)) (q (w 0x35646c85450322 0xcac0c3807d06e1 0x110c0cd4187827e 0x170c3928cc90e6e) (w 0xd3c1a886db0dba 0x1a1c08a81870246 0xbb417485c50d0a 0x136c0c88753072a))) (q (q (w 0xc2441c87c5038a 0x151435c8773071a 0x217407f85a68247 0x107c21880b10d4a) (w 0x1d740e28545091e 0x23641d4882d0d72 0x1b742e1852e81ff 0x2c42338c530a6e)) (q (w 0xd4439287370336 0x1f142a284db069e 0x1ae43ae8309104e 0x29dc104832c8163) (w 0x109c2e3811505ca 0xc0405880ff11a6 0xe342468123060a 0x71435c87730e42)))) (q (q (q (w 0x230446c88e301aa 0x111c2a284db0d96 0x3566f385948163 0x2c647080b111ad) (w 0x230207fc1a105cd 0xcbc6eb41238a0e 0x14d41e982e7030f 0x2c446088d911c6)) (q (w 0xb9636582e1005a 0x11cc25d84d30171 0x19f454482ef047a 0x296c35c8773053e) (w 0xea44168a3b06fe 0xe245fb88d48173 0xdfc28389530172 0x236447181c51476))) (q (q (w 0x2c42f282e11182 0xb941d4882d0d96 0x6a408288d48173 0x236211ec1a10482) (w 0x61a091c8e30246 0x238c09189530352 0x237405882e11182 0x2c647086cb0172)) (q (w 0x2e63608c3d0995 0x38fc6278c9706f9 0x14941cf888e8247 0x4142848af501ee) (w 0x2e207bc2e105d6 0x16ec60740b989ea 0xdfc23985a7032a 0xea441684cf0996))))) (q (q (q (q (w 0x223c0cf885c830f 0x238c229868b1c1a 0x1f1436588d711ba 0x1ae439083091072) (w 0x2304172c45f0f7e 0x238c37d840c8657 0xcac1c4c8d7065f 0xcc005432b8d96)) (q (w 0x3a240448875027a 0xbf40908097033e 0x3434177888f10ba 0x71434584d31c1a) (w 0x236446e88e308ca 0x4fc1b04033853e 0x23043658032827b 0x1dcc18488390f8a))) (q (q (w 0x117c3df86b90e42 0x1b2c19588d7065e 0x2304640817e8067 0x64436588e30657) (w 0xce019832f8a8a 0x32a0d5c1ab0871 0x238c46084530342 0x1a2c07f888e8197)) (q (w 0x230401982e1005a 0x238c46e84010f7e 0x1c8418488390d96 0x33f42a140ff8d72) (w 0x223c1c6c1a11b06 0x16121cac8e3103a 0x2bd40d2885d080a 0x235408283c70a12)))) (q (q (q (w 0xbf41ca88d30172 0x23740e28d0d05de 0xb84460829f11b2 0x1c843b980330d96) (w 0x3fc1d48a5b0d72 0x87a019cdd70162 0x67426282a1081e 0x1034269888f0862)) (q (w 0x1b2c47184650d16 0x3fe1708ac508a6 0x21d446a819d0655 0xbf4090888f030e) (w 0x3434177868b09a6 0x1b2c0e288e308ca 0x236446b829f01fe 0xc2441c80331182))) (q (q (w 0x1efc35c87210ee6 0x3fe6eb80b108be 0x195a090c5f70855 0x187c22783e30ca2) (w 0x226c08884a48657 0x44646388d510e6 0x21d408284dd0ec1 0x114a1cac88f0d6e)) (q (w 0xcbc07f43c78322 0x22c2d040ff9bae 0x95c3b4432f8322 0x1b2c1c6817b1182) (w 0x3fe6eb80b101fe 0x216c0fd8d2906d5 0x230c2b38431087a 0x3fc01986cb118e)))))) (q (q (q (q (q (w 0x67c04a818c87a7 0x1a2c01e888f10ba 0x20e446b88e30a56 0x1efc35c87210612) (w 0x1b2c1e9840188be 0xb9c2ca43d381fe 0x1f3427488750c6e 0x1514045819111ae)) (q (w 0xb41e9845f0f66 0xb66eb80ff05c2 0x123408a87150a4d 0x134c23243d38866) (w 0xf4c46a8187080b 0x171c1778d0d05fa 0x234c471829f038a 0x1f1446088d911ae))) (q (q (w 0x3fc35c87730612 0x61e01686cb0162 0xc39d881d0335 0x13a4177848d022a) (w 0xa7c0e285c71c82 0x235c46988e30f9a 0x1c843b988c111b2 0x117c3d987a50d72)) (q (w 0x1b2c0c385450116 0xe6eb80ff005a 0x2c2430c864f1dc9 0x38440ca81bb090e) (w 0x334c1ed84731a1a 0x13e426588e305fa 0xcc27a86cb0172 0x1dcc460829f0006)))) (q (q (q (w 0x3fc1d48a5b0d72 0x8f4447402d8162 0x1b2c471868b0876 0x1ecc3df802d11aa) (w 0x1ae422f88390e42 0x230446c88d30612 0xc07f803305c2 0x23543b38104805b)) (q (w 0x343417782fd0172 0xc17088d9038a 0xea452d86b90ee6 0xb4460829f0162) (w 0x95c0bf40039bae 0x235c26d810a805b 0x2c62cc803391c2 0x2e60f5819d05cd))) (q (q (w 0x61e44780ff90ea 0x234c231875909d6 0x238446b88dd0df6 0x237411d88d2832b) (w 0x23540f5c8e111ae 0xb9e35484808477 0xf4e0d0805780ae 0x8942dc82490d4d)) (q (w 0x41431d422580b6 0x1b2c04988e28493 0xc46088e10bca 0x4540e182ee8127) (w 0x24e0498dd687b7 0x107e28586b30d89 0x109e2378ef319b1 0x110e00184791181))))) (q (q (q (q (w 0x11b216cc5d705b1 0x2e9460e869b03f6 0xb961e382e4888f 0xc6436282d90d81) (w 0x21cc28584270372 0x8b446a847b17ce 0x1ecc0018093118e 0xe22116c45f05ca)) (q (w 0x16c33042d98d96 0x8b416c405b87d6 0x62c1328e8485cb 0x181410383f9027e) (w 0xea452d847900b6 0x64436586310006 0xb9446085450116 0x361c1ca405b845a))) (q (q (w 0x114c23d803111ae 0x2b1419a88d511c6 0x24c17088c1053e 0x1652018c0030d96) (w 0xc4116c8ab0d6e 0x3fa018c05b0ba6 0x5fc23d825717ce 0x117c3d988d711c6)) (q (w 0x3fe460854500b7 0xc6365803105b2 0x356404b80890015 0x223c218885d12b6) (w 0x237440e840d1c1a 0x1ae43e2872111c6 0x235c460829f0612 0x238a044c6cb0006)))) (q (q (q (w 0x296c1ed817f8b26 0x151435c83a90ee6 0x224172c8c1053e 0x1b2c00185990bca) (w 0x179401882e505b2 0xc636580030b32 0x142c7858cd90fc5 0xbcc3658111072b)) (q (w 0xc0498031045e 0x444365805a8223 0xc4049822f11aa 0xc14d822d0006) (w 0x3072088c0930062 0xf0c2fa84d302f2 0x235c471802b014e 0x3ee14480fa845b))) (q (q (w 0xc4365822d0005 0x1652116c1110126 0x3c0420588ab01f6 0x111c1b584070d36) (w 0x29c2fa8601174a 0x44411681910116 0xc01885d10d96 0xc6415040fb8126)) (q (w 0x134c2ee8f0b0372 0x235c20683c30862 0xc17087570ba2 0x2e92088c0310126) (w 0x117404b83a10242 0xbcc1ca88ab1c62 0x110a090c08b0ba2 0x151409080a7025a)))))))) (q (q (q (q (q (q (q (w 0xc407d81110116 0x1b2c049800305c2 0x110c295803e8063 0xfe46a88d711c6) (w 0x1884117843100de 0x24c17080891772 0x22601886cb0006 0x13f401f40fb85b2)) (q (w 0x18fc2618e8d063a 0x10c403782871c0e 0x17445dc862118da 0x24c170808901f6) (w 0x6cc0db86cb0006 0x16c46040318062 0xb9401885450d96 0x1b2c00185990bca))) (q (q (w 0xb447140318062 0x235436588c1071a 0xc0498031047e 0x5fc08a8160805b) (w 0x179401588d5007f 0xea452d829f0b32 0x96c5db841a80b7 0x10c46608ef90bf2)) (q (w 0x223c0d085430872 0x1c843d2805b103a 0x1ae422f88010eba 0x2374469829f0612) (w 0x1b2c00188c111c6 0xb601680930062 0x19c202dc4f511a9 0x5ec0fc85871d7a)))) (q (q (q (w 0x2bd40d082a11752 0xb8446088e3053e 0x3a9c31f811f0cf6 0x349436582a71e16) (w 0xb404980030ba2 0xa7c01f402d8062 0x16642f283a914b6 0x1b2c01688c10a8a)) (q (w 0xe6eb80030126 0x81c1fc813f0c55 0xb600182e10202 0x14fc17a8f490cd5) (w 0x235c46e88d3040a 0xea452d83090f8a 0x230414f8003005a 0xb601688c08063))) (q (q (w 0x22c1d48a5b0a7d 0xc01888c1053e 0x1a041c189648063 0x2cc44708b81194e) (w 0x18343058473092e 0x89c1d3853f0cd6 0x237446988db040a 0xa7c41682e111b2)) (q (w 0xe5a01fc3a914b6 0x1be0d380f50406 0x23040188003007d 0x72453b402d805a) (w 0xfc42d1847f03d2 0x15241ee866b0d06 0x236c10282270f9a 0xb8446c88e311a6))))) (q (q (q (q (w 0xa7c0c28aaf105a 0x387a018c3a914b6 0x81413185a90c72 0xb8446c88dd11b6) (w 0x20b435c875d1182 0xc0c28aaf0752 0xcc46a402d805a 0x16642088f25007f)) (q (w 0x92446a4089832a 0x131a049cf2505a6 0x1054347837f08e6 0x21741ec8149087e) (w 0x236c1e9806f111e 0xb5207dc8d311ba 0x21d405c810184ae 0x24c07d88d5078a))) (q (q (w 0x145417088e10112 0x1e94460829f005a 0x226001845f0f7e 0xffc269809906e9) (w 0x2e4447409999a2 0x11ec0b08e6d020a 0xb84628809911aa 0x1efc18487c5053e)) (q (w 0x88a04cc8d708be 0xf641c740fb875a 0x440b041118b32 0x3ec4f387430222) (w 0xbd4704849907fa 0x235c04c88d30df6 0xc2440087c5053e 0x4646e845f0f4a)))) (q (q (q (w 0xb4c04cc10502c1 0xa7c170823f11aa 0x133c1bf822281f7 0x13d44e2857f0862) (w 0x4407d88d3182a 0xbf43b3809881f7 0x3ec46a809981ee 0x145417080890022)) (q (w 0x1dcc460829f005a 0x4600188db0d72 0x2e44478169073d 0xa7c47083c510ea) (w 0x332044c5451182 0x234c37d82d513c2 0x117c3d288d7078e 0x264045819111b6))) (q (q (w 0x1dcc00885450112 0xb84460829f0d72 0x35430c40118006 0x16aa044c0950322) (w 0x21d2008c0110006 0xb7c279885d06c2 0xc243e2851704c2 0x26609f88db11ba)) (q (w 0x26446985171c11 0xc243e2802d11ae 0xd1c19f821111ba 0xa7c00188db079e) (w 0x223a04cc0111182 0x34d446980871a06 0x145417088e10126 0xcfc09f86b90ee6)))))) (q (q (q (q (q (w 0x95a049c29f11b6 0x6c42e40d5871a 0x35446982570a46 0xf3c1a380990126) (w 0xb446e88db067e 0xc008845f0f4a 0x88200dc8c1053e 0x26646e885d0896)) (q (w 0xc2440088d7059a 0xa7c35c8721055e 0x230446d801b11c6 0x304207bc0110006) (w 0xefc46940fb8a32 0x2384088c38d0872 0x17c407b81a101f6 0xabc108833f0c12))) (q (q (w 0x200446e88db11c6 0x1ae439083091072 0xc0088185155e 0x6e00d88c1053e) (w 0x1c2c33f83ab13cd 0x358c6718467010a 0x136c0a685170296 0x117c3d983090f8a)) (q (w 0x3de14f83a914b6 0x1e1c3f381af06ad 0x8636b8f170042 0x1a8407b809311ad) (w 0x58c1ed83470042 0xa7c108833f079e 0x166446088dd11b6 0x1dcc1848801005a)))) (q (q (q (w 0x151400180110d72 0x1cf40cd40218036 0x30fc0d8802d89d2 0x10941ea8c5303da) (w 0x151446986fb1b4a 0x26405588dd0c12 0x20043e280991912 0x24e22f87b30612)) (q (w 0x2384049811111ad 0x4fc1a785f101f6 0x58c1a58609055e 0xa7c108833f079e) (w 0x230446e88db11c6 0x1c8418488391002 0x440c28aaf0d72 0x8400d81910006))) (q (q (w 0x1a2200dc3df0023 0x8621782610936 0x2382049c2771e9d 0x1f1446e88d70d8e) (w 0x10a207bc01b0612 0xfbc09485f107a2 0x238c47085bd0c12 0x1ae43ae880111b2)) (q (w 0x61455783a9105a 0xc2446d821111ba 0x3dc46080030036 0x2384031810c81f7) (w 0x3ec2cc810d91c6 0x20e455788dd11b6 0x235c18481851002 0x6c460801101ee))))) (q (q (q (q (w 0x2240c640f78006 0x136c22983c881f7 0x15140c888d711c2 0x3ee0c880fa8223) (w 0x44607b801b0221 0x3dc00d823511c1 0x237408688d681ef 0x20e455780f70b32)) (q (w 0x44418481851002 0x6c460801111b6 0x67c4ca40f78006 0x1534447838908a6) (w 0x230418487c51072 0x238c00188db11ba 0x43607d88d70036 0x1cfc73b881f0041))) (q (q (w 0xa5413a82730362 0x200439081d70b7e 0x236418486b91a1e 0x235c07b86a10022) (w 0x237400d88e30c12 0x236c460810d0422 0x18c01041118006 0x163414a8751103e)) (q (w 0x84435c8d0f0e42 0x230400881110b32 0x236c46e80f70d42 0x235c00d88e30006) (w 0xe2c0164021821a 0x9d41398a770362 0xdc40eb848d008a 0x1ae43b98545038a)))) (q (q (q (w 0x32aa016c45f0f66 0x39dc2178085092e 0x13745f384e909ae 0x16343ea873d0336) (w 0xa542f880ab005a 0x1ecc55780990a9a 0x1f1440088390e42 0x1ae422f81851a1e)) (q (w 0x84401085450612 0x238c46b8609021a 0x230400888dd11b6 0x3dc35080030036) (w 0xf341e9888e8043 0x236c01088c1005b 0x1c84184883911c6 0xc22f87bf0d72))) (q (q (w 0x2ae1e6888e810b 0x137a07bc8db0172 0x254c10d84e1092a 0x21207bc0f710ea) (w 0xe3405540858036 0x8845aa80ac8157 0x18241088cc110ba 0x43656988d2815b)) (q (w 0x17c41e880ad00f2 0x4447088e30c12 0x20e440082470042 0x61455786b90eba) (w 0xc2446d821111ba 0x21446080030036 0x2040a2878e8023 0x262c2b983b5088a))))))) (q (q (q (q (w 0xdbc2b7829d0a76 0x223c660822110ba 0xe3403c817b055e 0xc2441c88010042) (w 0xf4435c87210eba 0x182446082110be2 0x237446d801b11c6 0x2140088185155e)) (q (w 0x236c471810d0006 0x61455788c111ba 0x4600d8003010a 0x223c1b78165026d) (w 0x2b6200dc8e302f6 0x7ec31b86b112a6 0x44460800305c2 0x8341a6832c8043))) (q (q (w 0x2e413d888f0103 0x34344a983050602 0xb8413786b10376 0x238400188db0c66) (w 0x1dcc460829f0022 0x1abc31540858e42 0x31a42d2410d958a 0x434088c8d3087a)) (q (w 0x1dcc4608d0d0376 0x143208fc0030d72 0x47c0888c6902be 0x1dcc010885d11c2) (w 0x4400080030d72 0x66408688d28223 0x21d468684eb0376 0x217408880b912a6)))) (w 0xb8435c87730042 0x4447080030002 0xf7c46b80fb1182 0x223)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,139104395567159),(1,15772106807),(6,1116978477548396571),(8,16107651127),(9,517972787932028935),(10,5111763977949877277288990491984078),(12,9335174030110903435433),(13,623978000606336855388887310369),(14,1941675),(15,1121523315909451977),(16,767597784620715371724460711982),(17,4726370954754116574936580775616654),(18,102814136262769),(21,9298199462864727949344),(22,940939013525854331279361138734),(24,5111746645579737266912836343783479),(25,74961665475422068790640672),(26,1558364232755150874),(27,1117019163707097185),(30,927794855726546961),(31,74961665921285579732533280),(35,1414163272303001611),(38,1117015867252736089),(39,8634112172071935148079),(40,9335174030109829619916),(42,108203325485551235583762470),(43,10738704430),(44,9335174029561080242357),(45,136904298930262),(47,87970729246766),(48,8892344071655487963250),(49,7651205213),(50,963884131992879242),(51,932341891499909166),(52,4464630028179209642009),(53,66497856833785376934101131),(54,9335065929974877135021),(55,139103322169489),(57,9334975834338937225364),(58,75264266383184387462783180),(60,123708951314577),(61,1040434329803448366),(63,76473745654671270729228504),(64,11585037195888675889181),(65,16979189835),(66,1072131034284918902852944273454),(67,284758550716163460821070184477),(68,123154899255329),(69,1761313),(70,127005874872366),(71,9150666050926625734753),(73,91278068826993755846729745),(74,9731956782),(76,111230030490288337657274415),(77,8523233532199616700531),(79,8486434621845811585070),(80,9597673518),(82,1053968764427460658),(83,623997044324473768516387455091),(84,7600707155339020124207),(85,7708172398804684575971007255109691),(86,318057471050920979525590309801472639096185990588882991),(88,74961924220738606933327904),(89,747748126294438480562763456529),(92,10537345070),(95,1558308698827866138),(96,1139543212782157992),(97,563016481593065532),(98,1139543210769096880),(101,7708172398804795256435453606125614),(102,1504261104783187982),(103,933994),(104,62871780364720491245666350),(105,118211728785612),(106,1121520016165396507),(107,9187514493733734596722),(109,5645361287974604906543),(110,12765709912188188336154),(112,13960339595),(114,3383355),(115,1139547611097399374),(117,91277847348960285098778641),(122,139103322177681),(123,2329652161297306645754018081369797371171616483746859376686),(124,1139532211961094177),(125,15032762401),(126,7969952807180618113160),(127,76170591614799416186486817),(128,8634040110076495028283),(129,4462655056206179551408873255616652),(130,100065759387671),(131,58830046773327),(133,34760380886609173727002656),(134,1053956124741779502),(135,1139543211977146528),(136,9335169517162406010926),(137,1013424279260496014),(139,9298276037814301646908),(140,75264524642109967228846224),(141,76171477040520900727472215),(142,9150666051479267508390),(145,76473745650164371493085388),(146,1035928528602734689),(147,837770147146031219),(149,596757829582516449792287637680),(151,10537230382),(152,118210050842758),(153,8633778850715404820527),(154,1085491219013042333),(155,563012083009683516),(156,67706708789859766208487448),(157,8892371074009248358446),(158,113809722318875),(161,69521204576160153377243251),(163,563008782595235866),(167,47834259308566),(171,6936818045461833425043),(172,1035945575932190859),(175,8523328073703642333216),(179,8670793972341076508718),(181,8523359635189950996526),(183,563013732679901244),(184,63779392733266),(185,9298240005716869333148),(186,5111736740548265718408485721563270),(187,127005002620974),(188,9187564043225642967086),(189,138550948626493),(190,1134992876125446204),(192,13872514559911175979096),(193,69520835506117905887191065),(194,416),(195,3087237144),(201,85772108693537),(203,1117019166458962054),(204,436897547668365329),(212,132506251927705),(213,136904298438801),(216,222104838832168),(218,1117015858729320480),(223,31131758528153741401669642),(229,727942899128487870845396770822),(230,6125540256393235927987932551790632),(231,100616656707630),(232,8634008580481728233518),(233,13893034119),(236,127005875298350),(237,8486322022506594091054),(238,9150666050929377599622),(239,76171219020307545581469743),(240,837770145065492526),(241,517973337956999210),(242,837769593967050778),(243,1612345298024603689),(245,9150666047629633970208),(247,623997044324473762466791555187),(250,5132066189152294008878099034480755),(253,132503030603822),(254,69521204589671502015168627),(255,15503646766),(256,76171514199764861837590708),(258,128658296430691),(265,34760565182894980355907613),(267,15906488491),(268,102815948431406),(270,100948516049636716015927310),(271,8892389088407757897774),(274,8670902044987835179054),(276,1053936882281431087),(279,1121528813870309583),(280,1053968771003834382),(281,9150670557827942711495),(283,4036922185888840249218562394648995687376961574),(284,623997044324487282064853655598),(285,9150666047630171815968),(286,1085491217469513751),(287,1121523315909517519),(288,1085491219684130973),(289,1058472921126330575),(291,424),(293,1121528813870096557),(295,113260234956847),(296,3288653839),(297,12323433926728946171983),(298,1360113478899417126),(299,10469466139),(300,1360113478899417102),(302,9298276008122253205596),(303,5755897620184074510383),(304,53332488683552),(305,108207494967663784778072111),(306,94019452526638),(307,91282754466637057448337422),(308,8486322025807008301102),(309,833264898251276334),(310,1062963870932803631),(316,76473192207307014848250063),(318,97318390079534),(319,132503030833198),(320,1085495068646301745),(321,132503030800430),(322,41875732783973081560175827736834490414),(325,797231703320035375),(326,414371851608121373),(327,1532018),(328,871585959134056290582318923808),(330,11585118260682304167978),(331,4243233078744349007886),(333,9187564043225038725166),(336,9187523502580377649304),(337,87970729287814),(338,36272091640008663909163026),(339,9298280537015010918515),(340,968387731620257906),(341,9187564043225643221106),(342,9335156013512968044752),(343,94909975052706117683920943),(345,1139543211977138336),(346,100617327632498),(347,1015922),(348,56826413423925238221193362),(349,837768498751094899),(351,9298244509318174744777),(352,1121528813467205789),(353,9187564043226247004313),(354,1035891143395065898),(356,14429937710),(357,579425459885146873213295001647),(358,1286289),(359,1035886743469383727),(360,11142482000992471924750),(361,139103322103961),(362,1053959974374236186),(363,463901001410535438),(364,1080993118219255840),(365,10335953031),(366,544988887400054809),(367,12987016787981905428497),(369,6862968009424483991598),(371,87971467411502),(372,1396146674501828646),(373,11437499272096421175318),(374,1396146674501730326),(375,1396146124410372118),(376,1121514517198987417),(381,6752305562129783668782),(388,413),(389,8301872587921939349642),(390,4427475311459307946008),(393,1035946125889749146),(397,134704335896755),(399,58491143595836943734513836760932999200),(400,1121520014622720153),(401,14430101639),(403,7343089025934010249433073368514586),(404,353),(405,8892389115898166353966),(407,9187564045425270448161),(408,1414163272302936090),(409,10268844167),(410,1121523315238363278),(412,114363102445713),(413,12986944724889504055321),(414,106389051186294267465375761),(415,4243233054552609906714),(416,53332220182560),(417,13355925639),(420,14020088505352818483229),(425,100616522227758),(426,13356478650537426640938),(428,103916399558813),(430,68725986967626),(431,1837521980254511180),(433,481941790816600143),(434,1085491219147604110),(435,87971467509894),(436,579425459774610575093317304454),(437,132502560841774),(438,63228093325338),(439,481918149437284378),(440,463901001343385614),(441,75264524664630714949877807),(444,1008875044128841788),(448,76473192207307015183794383),(451,6368825186185023938097789209231366),(452,1135039062526771232),(454,136904298848413),(456,76473745654659174557671600),(457,58830449360938),(461,4612231017209721741341),(462,9187564043226247192749),(464,8560329705972183736367),(465,11585073224685896048666),(466,1013424829015400495),(468,420),(471,12618694466434170249238),(472,129204898291758),(473,4340960596166344098156036932919411),(476,279801350429790208583092281358),(478,8855446079908441104398),(479,111230030490288337657126959),(480,4612231017210728374301),(481,68725987016736),(482,544983387359035417),(485,517970587902730319),(486,114860719424487788259008541),(487,481918149437308975),(489,15100780590),(493,11437373169107428827143),(494,13355924648407215857675),(495,2072690),(496,32039633637626512138633226),(499,8634044614227690414194),(500,5050894460773731803735194545209366),(504,517972787932479526),(505,1630361895557537869),(506,1630361895557636173),(507,4612194984014454849553),(508,517946396431958042),(509,123155772538913),(512,76170591704871409002332192),(513,544988887132012576),(514,138553028517920),(516,118211393142926),(518,68725986951200),(519,9187564044324550647854),(521,544988887400448032),(523,517972787932512298),(524,26391433527334),(526,14020629006585658056810),(527,9335174024611533095065),(528,487322569096890848313995805527211338686510),(529,75264524642109966758838415),(537,12987070831176561827872),(538,8634112177563386011744),(540,1121520013012082833),(541,12618090917005168861206),(544,508963937799495697),(552,9187519004480523329721),(553,13892845614),(554,9335174024063186772175),(555,116562259992721),(557,8634008573885799260206),(559,428),(560,72844274430684240670031904),(561,508960090113040416),(562,138544975380512),(563,544988887400505424),(564,4169428079254035374094),(568,7600761199081552543776),(570,136905640812658),(574,1080987069696835665),(577,34457559077345613054541842),(578,118211795902578),(580,117112149532786),(581,6752319073479763804206),(584,13577938674006771957840),(591,544988887064903712),(592,11142315338119445266446),(593,303),(596,75264524642103368145567896),(598,9187564043226246914162),(599,128655343083563),(600,136901479964718),(601,12322933991431280402446),(602,106394769969700992501547040),(603,1085462629361762350),(604,240187269430939493262109589510),(606,1067416340786896938),(607,131953543487632),(608,1540279456911376406),(610,1121528812326428718),(612,127008023109774),(614,136901480063090),(616,127005875093550),(626,1837521980254421017),(627,896375582989850701324553248813),(630,6125859696912937899834266526113839),(632,116010826260627),(633,1040445319886348313),(635,1040445321497026649),(636,9298280541962410467443),(637,119311441690777),(647,7637677211277644095534),(648,70729023460508926341382190),(649,1139543211977072800),(650,15705333875),(651,626454483635157379914140041243),(654,190221686292554),(655,16443531378),(656,118210788737139),(660,119303521927200),(662,8633913987295756763182),(663,1693419988130267224),(664,123159195025441),(670,123323420671536547729367072),(671,13651644583316072325170),(672,74962293209700666021363758),(674,704545),(675,37783396492998536334155808),(676,13356005718149585920045),(677,113259362263121),(678,114852565058373787259985949),(679,12987016787981636993041),(680,76171514199764863649734771),(681,119305401016352),(682,7140032177226189398194071995605024),(683,12987052816778052313120),(684,932345739991900206),(685,1558304301116940314),(686,34760565381070958293868591),(688,623996742093032377857737351310),(689,544998782669348889),(690,69823804979453883109933103),(692,725165859790397529),(693,1585320401323098192),(694,9187564045425673248975),(696,1585320401323032608),(698,136901480063123),(699,132505111232683),(700,1035930730914537519),(701,10537296017),(702,11142887295272188502030),(704,61151262878699353175269125449089949710),(709,7261850426733050246319304941690927),(711,886401642377635721902182293551),(712,1711436585663037500),(714,123155772473377),(715,1711436585662906428),(717,132502762119214),(718,563003285037121553),(722,53332488618016),(724,91277847448039477437923375),(725,138554170097779),(726,111226488611836796655501359),(727,9298280541962477576307),(728,833263249386504239),(730,15200626076826045120544),(731,103915459821614),(736,1121530463137489065),(737,36573880323514957748928556),(740,102814606057617),(741,931039717331005828323848421448),(742,136905641074802),(746,1121528813870080169),(748,8486466158589753491595),(749,69520097640875602649964591),(750,1121528812863619241),(751,1035928531555631151),(752,69521019991610427974770735),(753,1053968764359983142),(755,15100780686),(756,1035928530347778095),(757,1053956125546856494),(759,8523413684433464639535),(761,32341717509559933328547854),(764,1657386792259289136),(766,69520097640875603253944367),(767,69823804979453883109654575),(777,9335169526511208603694),(778,1008892088773967918),(779,842264400186425390),(781,113809252540462),(782,70730646913613842086936622),(785,8634112154473641828406),(788,1080992019110355112),(789,13892796462),(790,828762946549137454),(791,932346290217500718),(794,1085460978416599086),(795,10268844078),(797,1116992773346967574),(798,114363102445614),(799,9298280537014675341427),(800,15100682286),(801,576949579437753851419110195246),(802,75264524642109965081051183),(803,9187564043225643262066),(804,932338592495231022),(805,842268247806033966),(806,75264524642109967967109296),(809,76171182131349388753199150),(810,9187564043226247241842),(813,8523364123944426717231),(814,12765849519379261808666),(817,1085468126852767790),(819,1035925232282550319),(822,623997044324487282064853745711),(823,14020088509751536082989),(825,1121523315976249390),(826,101167351881842),(827,87971266175022),(828,299615645461887276137289482254),(837,114860719424487788795879453),(838,12282372265),(839,1558374127755739162),(840,76171514199764863985320051),(841,1040433780785995891),(842,1035928531555704879),(844,8486470661088258187311),(845,1135044009322422387),(846,118761685409906),(847,1053939631060500527),(852,87971467452462),(853,10335961134),(854,132505044328562),(856,8633913992795328397358),(858,6937351677093158811935669670567961),(860,432),(868,15100756121),(871,837770147146121331),(872,623997044287575771271648575603),(874,114907354505248),(880,10537279623),(881,134705007009907),(885,113810192179334),(891,123709018407069),(892,1085495068377948360),(893,131955220553809),(898,1085496168627806416),(901,213856219643910),(902,8486466158039661658246),(904,213308745809960),(905,222652312666118),(906,224851335921670),(907,224853617901608),(910,32989308600346),(912,3547451),(914,216057524879400),(916,3514641),(918,218256548134952),(926,3318049),(927,220455571390504),(928,3187043),(931,9335169526511208890573),(934,3350823),(937,66527433523256),(939,1925244),(942,3547439),(943,100617461899378),(946,76171477229674284100354108),(947,136904298659993),(948,517946946456313882),(953,3547447),(955,828762947488817266),(956,871585959134056320822714048544),(959,950361788238839923),(961,118211392626803),(964,222656742391880),(965,136355079839911),(967,3099395317538511470598),(968,94905289007684416478355482),(969,1013428127685795954),(971,224306009833544),(973,8486470661085775052915),(976,481917599077490714),(977,9187564043226247209074),(978,3514703),(979,100616455217266),(981,13872514559911175979064),(985,3514711),(991,3514715),(998,126458200178759),(1007,3481959),(1027,3481969),(1046,3449191),(1048,101167351988371),(1050,1121528812863414441),(1051,83571004678233),(1066,1139534415280079048),(1067,10335953035),(1068,8486322008206566809616),(1077,1139547609419407541),(1092,13892796561),(1094,1013428127551553683),(1098,138553498763357),(1103,138548934877277),(1109,123155504037921),(1113,9150548930945954291766),(1122,100949475365906288218857486),(1168,1261601),(1178,68009899709672679297040544),(1179,9150621011627119288416),(1185,3383599),(1193,136351656902713),(1201,3383611),(1207,127008761110697),(1219,9335174025159879524520),(1221,11142315338119512449038),(1226,12987156414964926521376),(1234,1085491219751624864),(1236,12685074613),(1237,3514721),(1238,3481935),(1240,3449143),(1242,9335174030110903509197),(1243,3416379),(1246,10537361542),(1248,1040449725382910154),(1251,3481903),(1261,3416445),(1265,136901480038553),(1268,100616455323795),(1269,12550668435),(1276,12550627462),(1279,9799065678),(1286,1116978477884440669),(1297,8301989706252201984112),(1307,12550070355),(1308,15771295827),(1311,1085491218744606873),(1312,1558314197057093658),(1314,118761685950611),(1316,8523413693231168536710),(1317,102816686727315),(1325,3449203),(1327,1053956125546889354),(1329,10537353369),(1338,132506252378321),(1339,1918659564040838266886),(1343,136351858401432),(1348,13651153631026661179442),(1353,132505379938511),(1357,13892845703),(1358,111225640025575111036100625),(1361,3481963),(1367,3416427),(1376,1085491220020134095),(1377,113809252540554),(1378,13892706350),(1381,579425459516324627911827079302),(1382,93469629595694),(1384,13892796551),(1389,1035946125889749135),(1391,1035946125889749126),(1392,123705394077835),(1394,9150404784419448447030),(1397,1013428127551553739),(1410,9597706286),(1411,134704738697416),(1416,136904298930380),(1419,123707608735891),(1432,136904298914002),(1434,7505387856700126030729720984199195),(1435,13356005721448725102666),(1437,1121528813870252208),(1443,127008023134415),(1444,1121528813870399654),(1449,1085494518957400233),(1457,13892796555),(1467,8486466158589753508040),(1468,1121520017039089872),(1470,130307229155533),(1476,1121523315976364201),(1479,8560329705974331457736),(1484,1080992019110232231),(1485,76473708761179823164465352),(1488,123709354016928),(1490,1121528814205984976),(1493,12323397936965327913039),(1498,127558852591655),(1500,1121528813870252205),(1503,76171514199766513923891408),(1528,10738606215),(1533,75264524642109967228846280),(1550,1121528814205984944),(1553,198465338834984),(1556,127008090284167),(1557,1139543211440201929),(1572,136904701567177),(1574,9187564032779745624237),(1575,136903762043084),(1584,1139547610493149365),(1587,15101026461),(1588,10469777501),(1589,102816619479187),(1603,1121530462130856089),(1605,1044962122311327951),(1606,113810192154769),(1609,1121515068766748853),(1615,85221950218374),(1616,13651153627726985224245),(1617,12550643865),(1626,9298244509318241714379),(1629,76171514199766512648708300),(1631,128657290551497),(1632,131951059410991),(1634,1013430876330262673),(1640,127008090284239),(1649,1540294300385599558),(1657,1139547610023592096),(1669,118211392684167),(1670,11437499272096421175334),(1690,11437526291494759424041),(1691,118761685377159),(1694,11585118287070851620893),(1707,1630427866859126826),(1709,1040455773166624934),(1713,13651113095329600725047),(1721,127008760782983),(1724,138546586230899),(1726,8486511180284925698087),(1727,1035946125620723795),(1731,10805551197),(1732,1139547610023583904),(1751,12550561934),(1757,96768433111086),(1760,9298244509318241452204),(1767,8486475169637231820934),(1770,10336018460),(1771,1925234),(1779,10738704531),(1780,138553297805468),(1782,1008925627905581208),(1783,1135030814645682332),(1788,123709286916241),(1795,1008923428546789520),(1796,12987016787981905813536),(1798,12987070839973862440977),(1807,13355929156955920621615),(1814,1630414672786972714),(1815,1080981022584717456),(1816,1085495067438088337),(1820,1121528814205788361),(1823,136903627759817),(1824,100949106403997718168330257),(1830,102265051635847),(1837,15100780691),(1839,15100698652),(1843,136904768413877),(1844,14020088512500852023325),(1848,109412398870107956040917039),(1854,113812004118673),(1860,10537279627),(1862,1121530463808970936),(1863,127008760971369),(1874,921139219441970303187357696050),(1875,1121528813467697312),(1880,1121528813869506649),(1881,891425031574052344718489354278),(1889,9335174032310597722319),(1891,132506252443793),(1895,1040432681274572938),(1899,16980459747),(1914,86321461862534),(1916,113259361722383),(1920,8265136755452319170704),(1925,1121528813870317752),(1938,9150666051479267893455),(1943,72846414748457629229113520),(1946,127008023109771),(1947,74961702814824861019668632),(1949,837755300987248698),(1954,842273747645841542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2523580 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb4c12b82b305a9 0x2da08fc1a9034a 0x1c2c03e8711005e 0x5b41038215159a) (w 0x1da41fc855b069a 0x234c0dc82bd04ae 0x223c358810d0506 0x5c08481bb0a8a)) (q (w 0x18ec68683c5047a 0x2143df802110ba 0x1ae422f87270ee6 0x238446d800101ca) (w 0x21d41708953053e 0x444608111023e 0x140451140178006 0x18cc0d2810f147e))) (q (q (w 0x5c1ef40218dae 0x236428b815e802f 0x1d7410888e10b16 0xcfc1d4882d0d72) (w 0x4414f83cf068e 0xc46d80171182 0x234c0438dd4805f 0x1ae43b98d35005e)) (q (w 0xa7c19f813f11c2 0xc46d80171182 0xeac1eb8796805f 0x147433f84670e2a) (w 0x145c0a5814d19c6 0x136c1ed847b1ac6 0x844470802f0a8a 0x1dcc22f87bf0f66)))) (q (q (q (w 0xcfc1d48a5b0d72 0x230414f83cf068e 0xbe00188db002e 0x7143a98e8f11b1) (w 0x21d468684eb0376 0xb8428a802f12a6 0x1ae43b988e11182 0xce2017c003002e)) (q (w 0x8e718845d0046 0xbe46b802f07bd 0x343411e8213111d 0x1ae43b982e105d6) (w 0x844a983df010b 0x230446d8017005e 0x5e008800305c2 0x173a010c0970045))) (q (q (w 0x313c25440239846 0x189400c81f3083e 0x16cc1b986450742 0x2b6c29640198ba2) (w 0x414086812f11aa 0xb8468682eb0376 0xfe2017c0b90006 0x1cfc10682c50a36)) (q (w 0xbfc1818ea5103e 0x1b5c05c8875005e 0x236c35c87730d42 0xc102866b08e6) (w 0x5c1d48a5b053e 0x1c2c40d8ea4805f 0x234c0dc83dd057a 0x37c358810d0506))))) (q (q (q (q (w 0x343417581bb0392 0x1dcc35080010dae 0x236c0c28aaf0d72 0x296c14f866b0006) (w 0x21e00b80110752 0x3a9440f80810e7d 0x223c04382c703ce 0x29446c8205005e)) (q (w 0x1a8436b800311b6 0xa7c41686b90e42 0x230400b83a914b6 0xbf4746402f87be) (w 0x6e40dd86971a1a 0x428a86730b66 0xc01783df0ba2 0x4446086b90ee6))) (q (q (w 0x71411b4001802e 0x236c46c82050422 0xea40c28aaf105a 0x230436b8003005f) (w 0x62040c3df0002 0xb8400080811dae 0x600b80110006 0xc68681bb0219)) (q (w 0x23846bc80a4802f 0x4460829f0103 0xf7453b40878006 0x234c0e481c101be) (w 0x152400b8d0d05d6 0xc00088db11c6 0x11c0718712802f 0x11e14f82e103ca)))) (q (q (q (w 0x9842b883f309c9 0x3acc0e480470dba 0x6c439287170fca 0x19ac00b81e7061a) (w 0x81447186830a92 0x236c46b80a511b2 0x1dcc18487c50c66 0x2abc41686b90e42)) (q (w 0x296c14f86a1030a 0x404388c10752 0x387a00bc0030022 0x81401783cf0db6) (w 0x61455788db014a 0x5c460802f853e 0xbc00080ff0006 0x235200bc0031182))) (q (q (w 0x11cc0558b310062 0x238c14f866b0102 0x5c46088db040a 0x1ae439083091072) (w 0xea452d845f0f7e 0xb0200bc0030002 0x9fc626402f8342 0x13142bb82688063)) (q (w 0x13ac1e68186808f 0xc2441c88e308ca 0x117c3df86b90e42 0x400188db1182) (w 0x2174207803c8103 0x9fc0fd82a10372 0x223c26280470172 0x169426983cd0862)))))) (q (q (q (q (q (w 0x204470806308ca 0xb8446d88d711c6 0x1c841848839002e 0x422f87bf0d72) (w 0x11e00888c10006 0x1ae4390802d11b5 0x1efc47183091072 0xb6001800108be)) (q (w 0x2172023c8c1008e 0x34f4059888f059a 0x238c39088d7081a 0x11c46088db11b2) (w 0xc00086b90eba 0x21e16788d28103 0x5ec052c25706dd 0x21c2b0838d0157))) (q (q (w 0x8441b8807d0102 0x400888db11b2 0x11e02388c10006 0x18c09f855b11a5) (w 0x1efc044818b08a6 0xc46d819108be 0x5e00b88d7008e 0x2bc42e8021010d)) (q (w 0x8442d4837104de 0x4446088d9002e 0x22c0c886b90eba 0x5e023800311b6) (w 0x8600b802d1181 0xdc403e8561010d 0x230446d88d90422 0x5c00180010022)))) (q (q (q (w 0xb04055402d8042 0x400888c111b6 0x5c010802d0006 0x235200bc0470322) (w 0x238c470802b01ee 0x1dcc41c80171182 0x1efc3d986b90e42 0xc000830908be)) (q (w 0xed42e5402185c2 0x234c27b84030a5e 0x19bc38b87e90a7a 0x18cc14f867d1a6a) (w 0x1f1400b85990022 0x1dcc1848839104e 0x1ae43908211052a 0xb600088e31182))) (q (q (w 0x5c023c06302bd 0x120c071855a8103 0x14ac27184db020e 0x234c219855708ca) (w 0xc243e2802d0102 0x4471845f0f7e 0x254c0d482ae805b 0x41708085053e)) (q (w 0x20646080110006 0x230422c86f70155 0xc0008017057e 0x3be410e40858022) (w 0x10c42358493053a 0x1bdc1be88d50c76 0x4d4120823d0352 0x214469825f0342))))) (q (q (q (q (w 0xb446b82bf0102 0x1c8400b88c111c2 0x236c22f87a50d72 0xb8400180010022) (w 0x3dc47040218042 0x5c17088c111c6 0x1c843b983091072 0x117c3df87b30d72)) (q (w 0x842a280030002 0x1b7c05a8466805b 0x1cf42f8857d0336 0x29dc0d880490086) (w 0xf3c69a83db0cde 0x2a241e0806901c6 0x20e419f829f0cfa 0x296c3b9875d0612))) (q (q (w 0xa540c28aaf0752 0x1c8401688db0422 0x238c46080030d72 0x238446b84db0002) (w 0x1062021c0210a8a 0xc140de875303da 0x1d04273872c8093 0x1302034c7350e72)) (q (w 0x6c43c481150756 0x184430783870d0a 0xd240a284670b2e 0x20e41a885390f22) (w 0xa5422f87b30612 0x136c02486b90e42 0xc1c35a40878422 0x117c3d986b90ee6)))) (q (q (q (w 0x3ac03184668157 0x1a404380ab0336 0x235c26d80430092 0x2abc3ae80170b32) (w 0x23840108545030a 0xb446d8211052a 0x230400186b90e42 0x2aa021c00111c6)) (q (w 0x97c0d4887509c2 0x10c040808511a6 0x5c46088db11c2 0xc00886b90e42) (w 0x8601680210a8a 0x1642016cf3b0185 0x10c430383411d62 0xc2441c8b3b183a))) (q (q (w 0x10c20281788087 0x5a021c8d711c6 0x1192015c0010056 0x235405c887509ba) (w 0x84021817b0056 0x235c0008011002e 0xac00080fe8057 0x12614d82848087)) (q (w 0x1242ca80b91155 0xb84015808b0086 0x8400b80010022 0x3c2c082805a8057) (w 0x343417782fd0586 0x145414f8b490376 0x2ed4176404385c2 0x3a3426082fd06fe))))))) (q (q (q (q (q (q (w 0x142446a8475020a 0x2efc5bc81b909a6 0x370453a828302f2 0xac02184ad0caa) (w 0x5c01085d105c2 0x117c3d986b90ee6 0xc00080111182 0x15ac1af85448057)) (q (w 0x1c5c1c386df0b4a 0x95402281bd0386 0x1e8c13788d71316 0x183c5d28c1d0862) (w 0x152470f83930c0e 0x8442c38515052a 0x1c84557802b0cda 0x1ae40c287c50eba))) (q (q (w 0x230446d88e30612 0xc000801105c2 0x191a000c021002e 0x10c454984b50a06) (w 0x235c72680368007 0x5e00088ae8023 0x156417184bf0915 0x67c0a8800b06a6)) (q (w 0x863158ac5031a 0x5ec726808f0ec9 0x194c00b862b0042 0xdfc0e8402b8d96) (w 0x24dc02a85a30376 0x240448484351206 0x5c22d808f120a 0xac1d4882d158a)))) (q (q (q (w 0x156417d86488057 0x10e002800706a6 0x375a010c12f0041 0x116c0ee402b8056) (w 0x5a015c02b002e 0xae0158ac509a2 0xc5c18881670359 0x63401086530c5e)) (q (w 0xac56280170d96 0x1efc59a80be808b 0x2abc1d48a5b08be 0x2cda024c47b030a) (w 0x237446d88e3040a 0x6ec1bf85e280ab 0x16e562810d0812 0x235438683d10091))) (q (q (w 0x2b1446d820500b6 0x115c03880d080d3 0xdec01d81ad04fa 0xbc471f818d0042) (w 0x1640dc81d30246 0x18aa01dc4b1158a 0xec02cc61d02b2 0xf4402a403b83a6)) (q (w 0x614557805b0e1a 0x74c022803b158a 0x144201dc0170056 0xc6c361404580ce) (w 0x13f417c84cb1732 0x143c0d689e3062e 0x2c0c68021197e 0x74c56282a9031e))))) (q (q (q (q (w 0x74c6eb80591bae 0x86015803b002e 0x84015c1ff002d 0x8436580ca8043) (w 0xc2439087bf1072 0xee6eb86b908be 0x13d471f845510a9 0x116c03488c080ab)) (q (w 0x297a02dc03b002e 0xf9c00540679596 0x2c3c980e080d3 0x116c02d80590552) (w 0xac01d8021002e 0x313c649837c8043 0x2c1c362403b89f2 0x17ec3218e390d7e))) (q (q (w 0xc4401d870d0c06 0xcac36581d3043e 0x17b430382328077 0x11641b2842d07a2) (w 0x12dc321898680b3 0x116c386806700ba 0x15d4005405b8042 0xc421581b907ca)) (q (w 0x16c02884ef089e 0x3f2028c45b0042 0x54c01c81ad09f6 0x2b140c6818f0a1e) (w 0x18d40d6403986fa 0x2c115830f02a2 0x73c0dc80390c5e 0x63c65f818d021a)))) (q (q (q (w 0xe622d8ac50042 0x231c21a80491205 0x235438683d1006e 0x2e6c01c404988b6) (w 0x184c5628049197e 0x3841f640398042 0xe422c83650e8e 0x2b1400b80210d96)) (q (w 0x2c0a880108073 0x10c00b862b044a 0x2bac0ba4011802e 0xec41b2863d07c6) (w 0x84315801108b2 0x16ac01c8ac5002e 0x14407340118072 0x44258803b0b56))) (q (q (w 0x5c0108411158a 0x6e413f80448023 0x19a01cc0210cc6 0x122406b403b80d2) (w 0xc426281b88087 0x133415a80431526 0x133401c803b0c36 0x6b2021c1d31bae)) (q (w 0x1d7c0c6812f0a1e 0xec01c8ac5031e 0xf7c6eb845b0ac2 0x440218ac50042) (w 0x5c0ff80170042 0x8622c81128023 0xe616d86e11c99 0x235c54e808f10ba)))))) (q (q (q (q (q (w 0xee46e88d911c2 0x63c2ef80ed0bb5 0x192022c0110087 0x12600280070f06) (w 0xa643cb84770cd1 0x8240df87150d02 0x9642228449041e 0x21742d680d9038e)) (q (w 0x25c4ff82d11982 0x2384024804500fa 0x104446088dd11b2 0x1ae43ae83091002) (w 0x4400b83a914b6 0x16e15a85de80a3 0x1e82028c0511bad 0x63c2ef813f0526))) (q (q (w 0x14446d88c100bb 0x99a034c0170022 0xea038c07d012e 0x140038ad10616) (w 0x20043ae807100d2 0x230446d83090d72 0xee00b80510022 0x27fc471868b1cbd)) (q (w 0x10446eb80450d96 0x1efc01b88d71182 0x1c84184883908be 0xf7a028c0170d72) (w 0x2abc2b08059040a 0x1e9a02cc8db030a 0x262c0dd826d097a 0x1f404b89ff0942)))) (q (q (q (w 0x14446d84af00b2 0x235c35c84590eba 0x104446088d9006e 0xee00b803b0022) (w 0x5c0518d0b00c9 0xee01d8007000a 0x270427683d11aad 0x13b2028c2110732)) (q (w 0x16628a8ce306fe 0xec27b86cb08c9 0x142034c8e111ae 0x23543ae8aaf0862) (w 0x42c35c81850682 0x4420888c111b6 0x1a401d84f70b32 0xea034c8d711c2))) (q (q (w 0x235c4708069008e 0x3cd456184c8808f 0x684375406987ce 0x238c23d839b111e) (w 0x2304040c03b0d26 0x11c365824311aa 0x2166eb80170076 0xe940d383811989)) (q (w 0x12bc04084191982 0x6ec79288d50022 0xec28a896f023a 0x21402380879182) (w 0x134c02c408f802e 0x14446a85ab04f2 0x6143d9875d155e 0x4446d845f0d72))))) (q (q (q (q (w 0x23c460803b08b2 0x1e2028c085008e 0x238c05686091c5a 0x4446e88db095e) (w 0x1d7455780599182 0x61412388011072 0xf7c04283090d72 0x236a03cc04700a2)) (q (w 0x1bdc0bd88c1014a 0xf7c03c8459057e 0xec008808500a2 0x632023c8e1008e) (w 0x1460c88531012e 0x234203cca9b0dd5 0x1514040817b005a 0x1b2c0c880791bae))) (q (q (w 0x402388af00a2 0x34506836c805b 0x1e401688cf1252 0x375c36585450322) (w 0x21c028400d808e 0x402388af001a 0xb41ef8058805b 0x200441c875d155e)) (q (w 0xc2435c8185048e 0x2384023800d00a2 0x1e2c2d587a6805b 0x27449a86f90016) (w 0x8415f85831742 0xb422c89a50a26 0x22bc54d8051001a 0x401d80470322)))) (q (q (q (w 0x92c76186f4801b 0x860dc86271772 0x32ec62784850995 0xee65a842a805b) (w 0x181c1e88e3916ed 0x2652023c1e3082e 0x237402288e3012e 0x235c4d586cb03a6)) (q (w 0x172022c01708be 0x1d740e988db00e2 0x5c00880598d72 0x223a022c8c1008a) (w 0x1146eb405d859a 0x153402e809880f3 0x230446e88db11c6 0x17640088390022))) (q (q (w 0xf7c040c30911ae 0x3342022c04500f2 0x4f442e4079880a 0x14ac706887506da) (w 0x1e446a846509ba 0x117c4d586cb11c6 0x375c02288d711ba 0x21d415d89e280f3)) (q (w 0x42c26984dd10d6 0x235c4ff833511aa 0x5c1ef85990822 0x1e4040800d008a) (w 0x216634836c8103 0xcd409f815111aa 0x1c2043c00d031e 0x230446d80870946)))))))) (q (q (q (q (q (q (q (w 0x11446b83df0022 0xcc2022c08100f2 0x63c09f815102f6 0x1744a1896300e2) (w 0x4446088db095e 0x145422884f080bb 0x172034c069168e 0x235c03c8081008a)) (q (w 0x17842a984ca808b 0x74c0228011045e 0xf8202ec00d002e 0xd740a684d909aa) (w 0x14ac1b683c3081a 0x238c02e88d51472 0x1b2c2f284111182 0xa2a02ec8d71bae))) (q (q (w 0x3140d680730d1a 0x25c2f480e901da 0x176c2ef85e101a6 0x4417884ef0086) (w 0x3420880e703a6 0xc5c17c404387be 0xe4403a86671bda 0x4402183410862)) (q (w 0x39c269805d03a6 0x11400680170822 0x318437c80208087 0x145402185d11712) (w 0x104407383df1856 0x1740068017008a 0x8402e85aa8043 0xb422780e08087)))) (q (q (q (w 0xb60e982a90016 0x238c00586d50bb1 0x10c356805d005a 0x3400b81d30042) (w 0x74c008805b008a 0x1aa02dc043002e 0x6e469e888f02a6 0x1f3c2e084a70e42)) (q (w 0xc2e686470956 0x27fc01d88e31526 0x104446088db0016 0x8042e881d30022) (w 0x17402184cd0042 0x16c11788d5002e 0x223a01dc00d008a 0x230446d88e31a7a))) (q (q (w 0x1f3c079872102a2 0xc24486470956 0xc540dc8bb91526 0x235401d8675056a) (w 0x10c266805b045e 0x5c02280110042 0xe46b805d001a 0x1c8447187bf0d15)) (q (w 0x223c365883908be 0x861c680e50d72 0xc01dc00d1182 0x230402c88ae8087) (w 0x10e02180110002 0x50415240459bae 0x4dc1b783cf093a 0xe34447817b02de))))) (q (q (q (q (w 0x230446e88db11c6 0x3435080110002 0x11402cc00307be 0x15402340438086) (w 0xec2d588db095e 0x1164006801111b2 0xbe201dc0030086 0x32d456086670d76)) (q (w 0xb45bb83690256 0x74c1ef8dd70d5a 0x10c22c803b002e 0xb600680030022) (w 0x1b2c01dc68b11c5 0x10c40f485f88087 0x33042158419039a 0xe8c0d3834d07a2))) (q (q (w 0x3546c4871d017e 0x12bc40085990002 0x1c8402188db00e2 0xc2441c845f0f7e) (w 0x1ae43ae838d111e 0xb411f88d511ba 0x44460800d0006 0x5bc32f8e70808b)) (q (w 0x1140bd88e3055e 0x1c84557804311b6 0x61444788390f7e 0xe34184845f0d72) (w 0xc00888c111ba 0x375c02c4043801a 0x1c1476340438086 0x14544578b890516)))) (q (q (q (w 0xe742e880110002 0xc22c8b3b0ada 0x116021800d005a 0x3a340f8851f1691) (w 0x1be476385b10516 0xe7459d80450556 0x7c02184590ba2 0x340088003005a)) (q (w 0x7e18b83208007 0x8602880211bad 0x236c1c68d890035 0x2304010819111ba) (w 0x44006800300a2 0x14145df83688023 0x116428989a51d4e 0x2a6c0288011065e))) (q (q (w 0x3400181910116 0x1a3a006c2d90007 0x2b7c5d58473027e 0x1e9400188d303c2) (w 0x22bc0ff845f0f7e 0x4c0e540118002 0x23142f185a30e9a 0x4446a87cd06be)) (q (w 0x3446d820507ea 0x1e944168aaf09a6 0xea40c284630b4a 0x1bec0ff88d908be) (w 0x446e88d3115e 0x7643cd400d8006 0x4e00181e10d9e 0x31a2006c00d11ad)))))) (q (q (q (q (q (w 0xef47048ef9059a 0x3422f89ab11a6 0x7d41c4400d8006 0x21d418b89e305f2) (w 0x118c0f584d309ba 0x235400b800311a6 0x3646b88dd001a 0xd4c050831104d5)) (q (w 0xe2200dc00b0c5a 0x36006800307be 0x21d432d819d04bd 0x134c275869d1852) (w 0x17ca010cdd711b6 0x97c1668cc11df2 0xb600188d31182 0x1f7c2fc82510b4d))) (q (q (w 0x16f421f84691002 0x21743e680e5048e 0x230446988d911c2 0x2382021c8d50006) (w 0x5c00188d90842 0x10a022c2470fbe 0x3402280438c82 0x1904006404591ba)) (q (w 0x1dc20e824c808f 0x2de415683f104ca 0x1b40dd818f06ee 0x1af41bf83bb0d96) (w 0x18fc3bf80ef0286 0x29145988629099e 0x2472d85750372 0xc2441c84f50026)))) (q (q (q (w 0x223a028c4b10006 0x236c2f386cb0076 0x10fc234836300fa 0xee00188d310ba) (w 0x68472d86a90015 0x235401d88c080ab 0x1efc00b804700a2 0x1ae422f88390e42)) (q (w 0x236400680450612 0xf7c0b9403b91ba 0x17a022c00307a6 0x375c02240478d52) (w 0x12ca01dc00d0076 0x3be422082d10b3e 0x134c1e5404590ba 0x238c03780f511aa))) (q (q (w 0xc46988c10d16 0xb344478dd700a3 0x1efc4db89db10ba 0x117c0c2844111b6) (w 0x236447085bd059e 0xc46088dd11a6 0x1e6c01486ce80b3 0x16e00186990a42)) (q (w 0x17601d80590019 0x223c1678051019d 0xc46088d311b2 0x276c4db845f0f7e) (w 0xec00681ab030a 0x11446c405180ba 0x11600188dd11a6 0x91c4e389ad00a2))))) (q (q (q (q (w 0x5c0ff803b8076 0x764093805480a3 0x1b2c03782d480ab 0x95c734805d91c6) (w 0x230400182cd111e 0x3be42c0405f91c2 0x1b6660806b90ba 0x234c01d800d00be)) (q (w 0x271c403845f0f4a 0x1440c289db048e 0x375c099406f8006 0x24c0674071859a) (w 0x271c037807110ba 0x234c4608051048e 0x172037c8dd0006 0x6ac44782570d16))) (q (q (w 0x1b402ec8c10006 0x1efc3d2803b001a 0x91c4e3880708be 0x1bc0c289db136e) (w 0xee00188d300a2 0x24c42e81ab04bd 0x234c01d8dd711b6 0x91c4e3800d1182)) (q (w 0x2374001805100de 0x236c21f802c801b 0xb600188d310ba 0x22bc0c88bf103b9) (w 0x19e201dc001001a 0x54c03e808901b6 0x11f46f38a63031a 0x165445588e111b2)))) (q (q (q (w 0x15140c8800311a6 0x10a01dc03b001a 0x16401d800d0116 0x26f41fd403b8076) (w 0x6445f886370cee 0x14604288d68087 0x4fc029800b049e 0xc0c88189031a)) (q (w 0x3bd202cc00d0a8a 0x128c250406d8af6 0x6ec02c8dd711b6 0x1f4029800b13d2) (w 0x23040218189031a 0x34457819117e2 0x276c02f40438002 0x17e0218059830a))) (q (q (w 0xc460807111a5 0x10c02f806f8c82 0xc03588d28087 0x201c02fc9c7135a) (w 0xec0ff8cc1048e 0xee0218001115e 0x2372016cdd70059 0x20c464f403b8076)) (q (w 0x10e18b8189031a 0x2fc402182cd07f5 0x3b3c2fe406b8322 0xc5c0c6862d0eee) (w 0x22ac6f38a6302a6 0x22bc0c8806b0b2a 0x13fc6fc406b8002 0x172038c0f519e6))))))) (q (q (q (q (q (q (w 0x6143df89b713b6 0x5ca02ec06b08be 0x10e4038805d1bae 0xec03581910006) (w 0x1aa400d405d801a 0x44578e5b0322 0x174022401b80d6 0x6c12389ad138e)) (q (w 0x17a00dc03b001a 0x330407282471002 0x17446088dd00aa 0x4457803b00d6) (w 0x11a00dc01b001a 0x237472d801b005a 0x1740c8803b00d6 0x17400f8193001a))) (q (q (w 0x22bc0c8803b00d6 0x1fa006c001001a 0x26d458888350182 0x118200dc5d118c2) (w 0x22f44a9887109d6 0x7e0068001116a 0x7ec006801d0a81 0x7c006836b012a)) (q (w 0x76006863703f6 0x5ec3b281e1006d 0xb600b801f8172 0xc3e2877911ad) (w 0x1b2c01683090077 0x10f424f402d803a 0x11648d88eb10ca 0xd4c050822b1599)))) (q (q (q (w 0x184c0cb8005800a 0xb60168017001a 0xc24016801f0075 0xda00ec01d002e) (w 0x63200fc0170072 0x1554127819d0bfa 0x16c46a86cb0076 0x117c4d58309002e)) (q (w 0xb646b801f0006 0xb401bc003009d 0x5c02d88d7003e 0x7e015801d803a) (w 0xb646b889f04b9 0xb444780830519 0xc46088d318d2 0x5c349806d005b))) (q (q (w 0xee46b801d003e 0x235426981531755 0x6d420189ad0016 0xb421e8247049e) (w 0xc46988e110ba 0x7400b8693003e 0x16400ec8d70076 0xb61e9801c803f)) (q (w 0x1416a8d7f0d1d 0x39a447186130d96 0xc460888f04ae 0x1efc0168005801a) (w 0x5c184883908be 0xee27083ca805b 0x238400b81ff0059 0x236401d8874805b))))) (q (q (q (q (w 0x6a401dc00311a6 0x5c02d88d5001a 0x1d5a023c02d003a 0x230444780371cd2) (w 0xb400f805b008e 0x7e1848839002e 0xc0d0824f06cd 0x5c00f8693005a)) (q (w 0xc9c46d401d803a 0x39a447186cb095e 0x2304469888f04ae 0x2a8c3df801d0006) (w 0x91c22f88390e42 0x238401683090d72 0x7e0c88056803b 0x117c41c87bf0009))) (q (q (w 0x22bc470802b0612 0x1600e801f0002 0x236404d81530151 0x22ac7208a63031a) (w 0x93c2a2819111ae 0xb3442e800311a6 0x179a00fc001115e 0x6a401d86930546)) (q (w 0x238422f87a5003e 0x93c2a28191001a 0x7445780050006 0x26c005401f8002) (w 0x2a016c001115e 0x14c2ca8bf10bd2 0x22bc0c88189031a 0x22541b6403b8002)))) (q (q (q (w 0x6ec25088db0d96 0x4fc2a2802d13d2 0x6240c6805300fa 0x1d7400088af0322) (w 0x7446080050d72 0x1400e803b003e 0x14941b6402d803e 0x4fc02980a91d8e)) (q (w 0x3400186c9031a 0x1400e85450322 0x37bc79b4005805a 0x644763846b01f2) (w 0x140c9800d0116 0x16016801f003a 0x140c88e4d0311 0x10a002c01d003e))) (q (q (w 0x784173401d833a 0xcf442e401f802e 0xc46988d710ea 0xb646a83090f8a) (w 0x134c365801111a9 0x66420087c50676 0x21d442e80e5087a 0xc46088d311ae)) (q (w 0x78400e801f033e 0x34017806b002e 0x10ec43e4011800a 0x3c04081401f90ee) (w 0x6e45dc824b1c0e 0x7540c78e670096 0x1b3c0a985d11892 0x34166800b0bb6)))))) (q (q (q (q (q (w 0xb201dc003049e 0xc127800b1d12 0xbc035801d0076 0x4400b8005001a) (w 0x67402d802c803b 0x1a4c37085fd031a 0x4400b824f003a 0x34001802f00d6)) (q (w 0x165c4714011800a 0x7d433d889502f6 0x20e423884d3190e 0xbe431b80030612) (w 0xc5c3b3806b13c6 0x235c0028011002e 0x1400b83170ece 0x2b7c0778614803b))) (q (q (w 0xb60f080030026 0xdac0fd82170cad 0x137419d84710862 0x157c00680030272) (w 0xb446a83090f8a 0x4400b855f00d6 0x7646b801d000a 0x29140dc8a750061)) (q (w 0x3400984f50aea 0x4e00280170962 0x95c016c0dd11c5 0x44018c8c1111e) (w 0x4c22f87bf11aa 0x404460403b803a 0xec021c6cb0006 0xac00e80130022)))) (q (q (q (w 0x235402180308027 0x117c3df805b003b 0x4e00b80130022 0x7622f87bf0039) (w 0x95c63485290069 0x117c3df88c111ae 0x13d42a840318022 0x74018801b1662)) (q (w 0x440098017001a 0x37a437c401d800a 0x1ac753801b0d22 0x174400e8191115e) (w 0x400280110026 0x15a46344001801a 0x10f401e818d0806 0x49401c885d04a6))) (q (q (w 0x26b446988e111ae 0xc0008017048e 0x4601c806c800b 0xf4c0088061006d) (w 0x340028dd70342 0xada002c0010006 0x223c12b88db028e 0x375c00188c111a6)) (q (w 0x1600080050027 0x235c44f84db04c1 0x167442e401b91c2 0xc46988d711c6) (w 0x7600083df0022 0x5e00b81ff0009 0x119400d802111a9 0x230446988e111ae))))) (q (q (q (q (w 0x1400083df0006 0x33200bc017003a 0x97c3d286f70862 0xac46d8ef908be) (w 0xc46088d300de 0x5c6eb83df057e 0x160008005001a 0x63422f87a504a5)) (q (w 0x644001801111a6 0x236a00bc0050002 0xf7c6eb817b06de 0x5c4608189027e) (w 0x14000819101f6 0x1d7407580cc802f 0x3be422f86b90f4a 0xc46988db10ba))) (q (q (w 0x375c1e980111182 0x160008005002e 0x14008c0010025 0x29041668256800b) (w 0x117c01e87bf10ba 0xf7c47180631182 0x46eb88db07b2 0x1ac46b800311a6)) (q (w 0xbc0084001800a 0x600680050002 0x57400040038da6 0x360aa8000800b) (w 0x2008c15b0001 0xd1400040138d9a 0x6e1478000802f 0x200ec2190001)))) (q (q (q (w 0xcdc00040218562 0xbe1ad80008057 0x2018c9eb0001 0x28dc000403593f2) (w 0xe658b8000806f 0x201dcc6b0001 0x36bc000403d8c2e 0x11e15c80008087)) (q (w 0x2025c64b0001 0x15e4000405386b2 0x15e525800080ab 0x202cc5c90001) (w 0x55c000405b9946 0x17e2ea800080bb 0x2030c09f0001 0x39f400040638262))) (q (q (w 0x1b6164800080d7 0x2037c07b0001 0x319c000407182d6 0x96012800080e7) (w 0x1992000cf450001 0x1d631188bf15ca 0x18aa022c04511f1 0x19c2f58029007a)) (q (w 0x1b40018061158a 0x246c2a3891c8053 0x1860268260807b 0xf2c2d186a302e1) (w 0x6c2c487df08f6 0x24041c28903048e 0x13740c1406791ea 0x1e611888d280ef))))))))) (q (q (q (q (q (q (q (w 0xc0c7807b80fa 0x7a03fc06d0c56 0x74c30e401f80ee 0xd5446d408180da) (w 0x4fc16a4083840e 0x2a8c04181da810b 0x1aac003807b048e 0xc036862b0036)) (q (w 0x1ec014808480f7 0x238a014c06d0006 0x236c469888f028e 0xa6014801a80f7) (w 0x202041c3f710b9 0x6c03f8085000a 0xa6014806d0006 0x238a03fc0130711))) (q (q (w 0x236c46e88d30106 0x20e1bc88e28103 0xde47180371511 0x2fea03dc13f00f5) (w 0x12dc34d842303de 0x17c0dc8bb904fe 0x4c00d85150472 0x6a02fc0290006)) (q (w 0xa400e806f80de 0x1b4315823a810b 0x254c17488ae810f 0x5c02382930072) (w 0x4740dd8117068e 0xc28a83a91362 0x1c400981b3010e 0x2484014808500da)))) (q (q (q (w 0x6dc03740858036 0x2a042c029010a 0x14014801d02ee 0x21403780878022) (w 0x254025406f8052 0x1b04371857e8097 0xc741d98e2f09fe 0x16dc582800b0072)) (q (w 0x18ac1c480730056 0x12c037801302ee 0x6dc0d9801d010e 0xae014806d00e2) (w 0xe4457810505dd 0xac00b80470526 0xea40dd89b10712 0x4c00185151492))) (q (q (w 0x21c315817711aa 0x1b403881b7003a 0x1c404389210052 0xae00d806d0052) (w 0xda023c3470105 0x4c02380170526 0xde46a83a914b6 0xbe1a3802f02f9)) (q (w 0xba42dd88b30ea5 0xbc00b8293171e 0xdc15f803912a6 0x145400986b90ee6) (w 0x6ec470862b0006 0x1c400e827f1b76 0x17c09d800b00da 0x6dc0d9859b010e))))) (q (q (q (q (w 0xac036802900e2 0x6c014808d0036 0x22bc2c788da803b 0x8a014c8d911c2) (w 0xb5c1b881ed0416 0x91c4e382588047 0x322c0fb85648057 0x604471402f9ab6)) (q (w 0x31a4704403791c2 0xe646e88d311ae 0x2372023c55d1205 0x12e0c78025804a) (w 0x2a02fc1a30311 0x1be03f806d96c6 0x1c622f89ab1329 0x227c43a84f304c1))) (q (q (w 0x235c038806b00b2 0x4c03788dd11c6 0x1ae03f8ad100fe 0x126400780410f1d) (w 0x153c05e80bb0772 0x21642da844b05be 0x26ac3ae82d11afa 0x1ae4184802b0e52)) (q (w 0x1f404b8cc108be 0x7446e80d9031e 0x2b44037806b00fe 0x14446a400f80fe) (w 0x4fc03f87830057 0x3e0078035001a 0x2c02a800300d1 0x1060e9801d16c6)))) (q (q (q (w 0x137442e805f10e9 0x238c46b84651c1a 0x117c4d588d511ba 0x3c03f80130082) (w 0x1fc00781d3006a 0xd202fc92100a3 0x342ca83fb0666 0x146028805f00d3)) (q (w 0x2384231805b106d 0x234c46e88d70072 0xe6028845f1356 0x2402c80a90085) (w 0x14542ff80288087 0x136c23180328053 0x235c47088d50b32 0x14403188dd032e))) (q (q (w 0x1c0254033801e 0x12401c40338066 0xcc00280110016 0x1a44904005801e) (w 0x16ec1f44005800a 0x23641028263038a 0x64336400f915e 0x14543cd8011803a)) (q (w 0x13a00cc0050006 0x215c00185150232 0x1400e80190016 0x134c13082ca8033) (w 0x225432c81fd0b76 0x121c001801309f2 0xb340648b3b0626 0xc40c780a9018e)))))) (q (q (q (q (q (w 0x12e428e40338012 0x10dc1e5847b0a56 0x21dc43e8887022a 0x1dc00f84b510e2) (w 0x117c4d587bf0f66 0x22d40238900803f 0x44009801f11ce 0xcc46a80030a2a)) (q (w 0x7400c80d90086 0xb7443a4019800a 0x1de4166889511c2 0x236a00fc45f1356) (w 0x132c23988d3020e 0x298c44a826109a6 0xc00c8013003e 0x77c524401f91ae))) (q (q (w 0x157448a40338026 0xf41ec807506ba 0x117c4d5829108f6 0xcc46b83a914b6) (w 0x145400f88d50026 0x14319801d0006 0xd0c29040198032 0x13408d401f800e)) (q (w 0xc7c0c4403991aa 0x235401c8333007b 0x4416d804e8073 0xc00f8515000a) (w 0xe2021c019003a 0x4c00f80430652 0x35cc0c740398032 0x7c46a855d1202)))) (q (q (q (w 0x22d400185151206 0x7400c803911ce 0xe601e87788033 0xf647380671211) (w 0x62021c9a9002d 0xa4c29f404780c6 0x29c1d48a5b0bbe 0xc0098515003a)) (q (w 0x6602380050032 0x26ac46b803911a9 0x18446b404988be 0x12416681a3112a) (w 0x4c02380190312 0x145405380788033 0x23dc44a8296808f 0xe40228a6311ca))) (q (q (w 0xf422f89ab0ef2 0x9c29080471ae6 0x1c16d818f00fa 0xc28a80130032) (w 0xedc0114019800a 0x98c47184651942 0x22bc46c88db040a 0xea452d882d11ae)) (q (w 0x14542ff86a10047 0x170a013c18f00fa 0x32841f984e304e2 0x21746c3841305ae) (w 0x81413188e308ca 0x22bc47088d911b6 0xea452d882d11ae 0x9c01cc185155e))))) (q (q (q (q (w 0x22240c7818900fa 0x18cc00e85ff0026 0xc28a80050032 0xa2c1228016804f) (w 0x8a00bc6570d3e 0x18cc00e86a10022 0x1f40098515000a 0x2c2008c003031e)) (q (w 0x25c00880390822 0x4c0c7818900fa 0x6400e802711aa 0x4600c8ad10006) (w 0x6b434f805300b9 0xfc5a989e30846 0x177c2cc800b00c6 0x63c0c48001012e))) (q (q (w 0x74001851516c6 0x640088411000a 0x236a000c01915a2 0x1efc46b88d30cba) (w 0x3409f800308be 0xd400040058002 0xaa002c0050646 0x14000800d027e)) (q (w 0x403489210003 0x16048818a8003 0x2382008c0a9031d 0x69c64640198ac6) (w 0x4570800a8047 0x18fc7178b78804f 0x1242015c4f5054e 0xc2440088dd0a96)))) (q (q (q (w 0xae000802b0b76 0x77c5a485af1b9d 0x145400084f50056 0x4c013801d0006) (w 0x234c1df88e28057 0x1eac470403991b6 0x16cc46c403d91c6 0xf429985bb052e)) (q (w 0x223c4718ef911b6 0x209c01c81df11a6 0xac4a983091002 0x740018515004e) (w 0x90401240278026 0x401381a10bce 0x1e40198024804f 0x1454013818f00fa))) (q (q (w 0x42013c01d0006 0x460048031034e 0x9e00e8001004e 0x13a015ccc10101) (w 0xc628a802b014e 0x2b840154033803a 0x16ec00a804e8057 0x235447084e1006e)) (q (w 0xc24413851510ea 0x4c019802b002b 0x9c031800b15c2 0x4400e80010006) (w 0x1b4008c001003a 0x1b442ee8016804f 0x121c078844d16fa 0x13d45988e3f111a))))))) (q (q (q (q (w 0xa0416b40178012 0xa446c85bb11ba 0x5c4a9803d115e 0xea4413882d0026) (w 0xbc0c7807d0612 0x8c0018515003a 0x5e01380010022 0x53c1bf85ef001d)) (q (w 0x74082847b075e 0x20b422f87b30a2a 0xc00088d50752 0x6443a400f802e) (w 0x5c46a800f115e 0x29fc2d88f2e801f 0x15402b844d1e4a 0x1045b1800b111a))) (q (q (w 0x40118515003a 0x5e5b180648017 0x19341ce8b530515 0x237425182d08033) (w 0x1f434a81bb0032 0x5c010818f0076 0x40118515003a 0xc941148042802f)) (q (w 0xbdc34a81d514fe 0x24010818f0076 0x3c0058017004e 0x2600e80030022) (w 0x12005c4f51a6d 0xc0184005834e 0x2b44002800b0026 0x54012400b831e)))) (q (q (w 0x2c001801f0026 0x1c0028ad1031e 0x1b24000801d0012 0xb444740018002) (w 0x4c006807a800b 0x2352001c0030002 0x117c3df8783000a 0x4006813f006a)) (q (w 0xd80130006 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h32 h55 h59 h61 h75 h79 h95 h96 h97 h109 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u45 := (R (R (R Z4069 u32 32) u96 96) u109 109)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2523580 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3826,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1011 82),(R u98 Z1936 98),(R u125 Z2744 125)⟩,⟨⟨Z306,Z3936,Z306,Z306⟩,Z1214,(R u45 Z2083 45),Z2969⟩,⟨⟨(R Z506 u66 66),Z4135,(R Z506 u66 66),(R Z506 u66 66)⟩,Z1398,Z2262,(R u63 Z3266 63)⟩,⟨Z723,Z1751,(R (R Z2484 u111 111) u128 128),Z3595⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3848,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1063,Z1988,Z2783⟩,⟨⟨(R u79 Z343 79),(R (R Z4019 u32 32) u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,Z1254,(R u98 Z2148 98),Z3071⟩,⟨⟨Z575,Z4163,Z575,Z575⟩,(R Z1443 u96 96),(R (R u45 Z2300 45) u61 61),Z3339⟩,⟨(R u79 Z807 79),(R Z1793 u97 97),Z2610,Z3683⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3877,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 Z1108 82),Z2025,(R Z2881 u55 55)⟩,⟨⟨Z382,(R (R Z4050 u32 32) u96 96),Z382,Z382⟩,(R u18 Z1293 18),(R Z2195 u59 59),(R (R Z3120 u123 123) u128 128)⟩,⟨Z624,(R u125 Z1492 125),Z2369,Z3489⟩,⟨Z926,(R u98 Z1829 98),Z2654,Z3741⟩⟩,⟨⟨⟨Z247,Z3909,Z247,Z247⟩,Z1158,Z2052,Z2922⟩,⟨⟨(R u1 Z423 1),(R (R Z4077 u32 32) u96 96),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1341,Z2233,(R Z3198 u61 61)⟩,⟨Z671,Z1546,Z2446,Z3551⟩,⟨(R Z966 u81 81),(R Z1875 u33 33),(R Z2697 u114 114),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3830,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1025,(R u98 Z1943 98),Z2755⟩,⟨⟨Z319,Z3943,Z319,Z319⟩,Z1227,Z2100,(R Z2989 u50 50)⟩,⟨⟨Z515,Z4139,Z515,Z515⟩,Z1414,Z2268,(R u63 Z3272 63)⟩,⟨(R (R (R u79 (R Z773 u75 75) 79) u95 95) u111 111),Z1765,Z2499,Z3606⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3859,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1072 u81 81),(R Z2006 u111 111),Z2795⟩,⟨⟨Z349,Z4031,Z349,Z349⟩,Z1264,(R u98 Z2157 98),Z3091⟩,⟨⟨Z603,Z4167,Z603,Z603⟩,Z1455,(R u45 Z2331 45),Z3397⟩,⟨Z816,Z1799,(R (R Z2620 u55 55) u59 59),Z3697⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3882,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1115 82),Z2030,Z2897⟩,⟨⟨Z388,Z4059,Z388,Z388⟩,(R u18 Z1306 18),(R (R Z2218 u75 75) u111 111),(R u127 (R u125 Z3151 125) 127)⟩,⟨(R u45 Z628 45),Z1506,Z2375,Z3496⟩,⟨Z937,(R u98 Z1839 98),Z2665,Z3760⟩⟩,⟨⟨⟨Z276,Z3915,Z276,Z276⟩,(R (R Z1179 u95 95) u119 119),Z2056,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u65 Z440 65),Z4108,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1363 u59 59),Z2241,(R u125 Z3208 125)⟩,⟨Z687,(R Z1550 u96 96),Z2453,Z3572⟩,⟨(R u18 Z974 18),(R (R Z1899 u97 97) u109 109),Z2707,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3835,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1038,Z1958,Z2762⟩,⟨⟨(R u79 Z331 79),Z3949,(R u79 Z331 79),(R u79 Z331 79)⟩,(R Z1234 u96 96),(R (R Z2116 u97 97) u109 109),Z2994⟩,⟨⟨Z522,Z4155,Z522,Z522⟩,Z1424,Z2273,Z3323⟩,⟨Z777,Z1777,Z2525,Z3635⟩⟩,⟨⟨⟨Z159,Z3863,Z159,Z159⟩,(R u18 Z1077 18),Z2011,(R Z2805 u114 114)⟩,⟨⟨Z362,Z4038,Z362,Z362⟩,Z1273,(R u98 Z2163 98),(R Z3095 u59 59)⟩,⟨Z610,(R Z1471 u61 61),(R u45 Z2338 45),Z3445⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1803 34),(R (R Z2641 u119 119) u123 123),Z3721⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3886,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1135,Z2041,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z402,Z4064,Z402,Z402⟩,(R u82 Z1322 82),(R (R (R Z2222 u75 75) u111 111) u123 123),(R u127 (R u125 Z3163 125) 127)⟩,⟨(R u79 Z645 79),Z1510,(R Z2380 u109 109),Z3531⟩,⟨Z950,Z1852,Z2678,Z3765⟩⟩,⟨⟨⟨Z289,Z3923,Z289,Z289⟩,Z1185,Z2063,(R u125 Z2945 125)⟩,⟨⟨(R u65 Z452 65),Z4112,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1369,Z2253,Z3220⟩,⟨Z694,(R u63 Z1571 63),Z2459,Z3578⟩,⟨(R u82 Z997 82),Z1905,(R (R Z2724 u55 55) u61 61),Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3841,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1051,(R Z1982 u55 55),(R Z2778 u50 50)⟩,⟨⟨Z336,Z3956,Z336,Z336⟩,Z1242,(R u34 Z2128 34),Z3007⟩,⟨⟨Z569,Z4159,Z569,Z569⟩,Z1436,(R u45 Z2285 45),Z3331⟩,⟨Z795,Z1789,Z2594,Z3642⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3873,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1094 18),Z2018,Z2872⟩,⟨⟨Z375,Z4045,Z375,Z375⟩,(R Z1285 u81 81),Z2179,Z3113⟩,⟨(R Z614 u75 75),(R u125 Z1482 125),Z2345,Z3471⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1814 34),(R (R Z2646 u119 119) u123 123),Z3735⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3901,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1153 u55 55),Z2045,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z406,(R (R Z4073 u32 32) u96 96),Z406,Z406⟩,(R u82 Z1329 82),Z2228,Z3194⟩,⟨Z652,Z1532,(R u63 (R u45 Z2394 45) 63),Z3540⟩,⟨Z961,(R u45 Z1866 45),Z2682,Z3784⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3929,(R Z296 u66 66),(R Z296 u66 66)⟩,(R Z1203 u32 32),Z2074,(R Z2962 u123 123)⟩,⟨⟨Z486,Z4119,Z486,Z486⟩,(R (R (R Z1392 u75 75) u95 95) u123 123),Z2257,(R u63 Z3236 63)⟩,⟨Z718,(R u98 Z1736 98),Z2474,Z3589⟩,⟨(R u82 Z1007 82),(R u34 Z1916 34),Z2733,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3827,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z1012 82),(R u98 Z1937 98),(R u125 Z2746 125)⟩,⟨⟨Z307,Z3937,Z307,Z307⟩,Z1215,(R Z2088 u33 33),Z2972⟩,⟨⟨(R Z509 u66 66),Z4136,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1402,Z2265,(R u63 Z3267 63)⟩,⟨(R u79 Z752 79),Z1752,(R (R Z2485 u111 111) u128 128),Z3596⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3849,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1064,Z1991,Z2789⟩,⟨⟨(R u79 Z344 79),Z4022,(R u79 Z344 79),(R u79 Z344 79)⟩,(R Z1256 u17 17),(R u98 Z2151 98),Z3085⟩,⟨⟨Z588,Z4164,Z588,Z588⟩,(R Z1445 u96 96),(R (R u45 Z2302 45) u61 61),Z3341⟩,⟨(R u79 Z808 79),(R Z1794 u97 97),(R (R Z2615 u55 55) u59 59),Z3684⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3878,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1109 82),Z2026,(R Z2882 u55 55)⟩,⟨⟨Z384,Z4053,Z384,Z384⟩,(R u18 Z1297 18),(R Z2196 u59 59),(R Z3121 u123 123)⟩,⟨(R u45 Z625 45),(R u125 Z1493 125),Z2370,Z3491⟩,⟨Z934,(R u98 Z1836 98),Z2655,Z3756⟩⟩,⟨⟨⟨Z249,Z3912,Z249,Z249⟩,Z1161,Z2053,Z2932⟩,⟨⟨(R u1 Z424 1),(R (R Z4078 u32 32) u96 96),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1342,Z2235,(R Z3199 u61 61)⟩,⟨Z674,(R Z1547 u96 96),Z2448,Z3553⟩,⟨(R Z967 u81 81),Z1881,(R Z2699 u114 114),Z3792⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3831,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1027,(R u98 Z1944 98),Z2756⟩,⟨⟨(R u79 Z328 79),Z3944,(R u79 Z328 79),(R u79 Z328 79)⟩,(R Z1229 u96 96),Z2106,(R Z2990 u50 50)⟩,⟨⟨Z516,Z4140,Z516,Z516⟩,(R Z1415 u32 32),Z2269,Z3317⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),Z1766,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3613⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3860,(R Z139 u75 75),(R Z139 u75 75)⟩,(R Z1074 u81 81),(R (R Z2008 u111 111) u119 119),(R Z2801 u114 114)⟩,⟨⟨Z353,Z4033,Z353,Z353⟩,Z1265,(R u98 Z2158 98),(R Z3092 u59 59)⟩,⟨Z607,Z1464,(R u45 Z2332 45),Z3399⟩,⟨Z818,(R u34 Z1800 34),Z2623,Z3716⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3883,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1120 82),Z2031,Z2898⟩,⟨⟨Z396,Z4060,Z396,Z396⟩,(R u18 Z1308 18),(R (R (R Z2219 u75 75) u111 111) u123 123),(R u127 (R u125 Z3152 125) 127)⟩,⟨(R u45 Z637 45),Z1507,(R Z2377 u109 109),Z3498⟩,⟨(R Z938 u17 17),(R u98 Z1840 98),(R Z2670 u50 50),Z3762⟩⟩,⟨⟨⟨Z281,Z3916,Z281,Z281⟩,(R (R Z1180 u95 95) u119 119),Z2057,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u65 Z441 65),Z4109,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1364 u59 59),Z2242,(R u125 Z3209 125)⟩,⟨Z690,(R Z1552 u96 96),Z2456,Z3574⟩,⟨(R u18 Z981 18),(R (R Z1900 u97 97) u109 109),Z2710,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3837,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1039,Z1962,Z2767⟩,⟨⟨Z333,Z3950,Z333,Z333⟩,Z1235,Z2117,Z2995⟩,⟨⟨Z528,Z4156,Z528,Z528⟩,Z1428,Z2275,Z3325⟩,⟨Z788,Z1778,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3637⟩⟩,⟨⟨⟨Z172,Z3864,Z172,Z172⟩,(R u18 Z1083 18),Z2013,Z2859⟩,⟨⟨Z363,Z4039,Z363,Z363⟩,Z1274,Z2166,(R Z3096 u59 59)⟩,⟨Z611,(R Z1472 u61 61),(R u45 Z2339 45),Z3458⟩,⟨(R u82 Z906 82),(R u34 Z1810 34),(R (R Z2642 u119 119) u123 123),Z3722⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3895,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1141,Z2042,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z403,(R (R Z4067 u32 32) u96 96),Z403,Z403⟩,(R u82 Z1323 82),Z2223,(R u127 (R u125 Z3165 125) 127)⟩,⟨(R u79 Z646 79),Z1519,(R u63 (R u45 Z2385 45) 63),Z3536⟩,⟨Z951,(R u45 Z1854 45),Z2679,Z3771⟩⟩,⟨⟨⟨Z293,Z3924,Z293,Z293⟩,Z1186,Z2064,Z2948⟩,⟨⟨(R Z455 u75 75),Z4113,(R Z455 u75 75),(R Z455 u75 75)⟩,(R (R Z1388 u75 75) u95 95),Z2254,Z3222⟩,⟨Z695,(R (R Z1574 u15 15) u32 32),Z2460,Z3579⟩,⟨(R u82 Z998 82),(R u34 Z1906 34),(R (R Z2726 u55 55) u61 61),Z3808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3842,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1052,(R Z1983 u55 55),(R Z2779 u50 50)⟩,⟨⟨(R u79 Z340 79),Z3957,(R u79 Z340 79),(R u79 Z340 79)⟩,Z1245,(R u34 Z2131 34),(R Z3015 u114 114)⟩,⟨⟨Z572,Z4160,Z572,Z572⟩,Z1440,(R u45 Z2294 45),Z3333⟩,⟨(R (R Z798 u15 15) u32 32),Z1790,Z2597,Z3661⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3874,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1100,Z2019,Z2873⟩,⟨⟨Z377,Z4047,Z377,Z377⟩,(R Z1286 u81 81),Z2185,Z3117⟩,⟨(R Z615 u75 75),(R u125 Z1483 125),Z2348,Z3472⟩,⟨Z917,(R u98 Z1826 98),Z2647,Z3737⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3902,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1154 u55 55),Z2046,(R Z2911 u128 128)⟩,⟨⟨(R u1 Z417 1),(R (R Z4074 u32 32) u96 96),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1331 82),Z2229,Z3195⟩,⟨(R u79 Z656 79),Z1534,(R u63 (R u45 Z2396 45) 63),Z3542⟩,⟨Z962,(R u45 Z1867 45),Z2690,Z3786⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3931,(R Z298 u66 66),(R Z298 u66 66)⟩,(R Z1204 u32 32),(R u45 Z2076 45),Z2965⟩,⟨⟨Z497,Z4120,Z497,Z497⟩,(R (R (R Z1393 u75 75) u95 95) u123 123),Z2258,(R u63 Z3246 63)⟩,⟨Z720,(R u98 Z1739 98),Z2476,Z3591⟩,⟨(R u82 Z1008 82),(R u34 Z1917 34),(R u125 Z2734 125),Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3828,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1021,(R u98 Z1938 98),(R Z2749 u119 119)⟩,⟨⟨Z310,Z3938,Z310,Z310⟩,Z1218,Z2093,Z2977⟩,⟨⟨(R Z510 u66 66),Z4137,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1403,Z2266,(R u63 Z3269 63)⟩,⟨(R (R u79 (R Z771 u75 75) 79) u95 95),Z1763,(R (R Z2486 u111 111) u128 128),Z3601⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3854,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1065,Z1997,Z2793⟩,⟨⟨Z345,Z4028,Z345,Z345⟩,(R Z1259 u17 17),(R u98 Z2152 98),Z3086⟩,⟨⟨Z590,Z4165,Z590,Z590⟩,(R Z1446 u96 96),Z2329,Z3349⟩,⟨(R u79 Z810 79),(R Z1795 u97 97),(R (R Z2616 u55 55) u59 59),Z3686⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3880,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1113 82),Z2027,(R Z2883 u55 55)⟩,⟨⟨Z386,Z4054,Z386,Z386⟩,(R u18 Z1299 18),Z2198,(R (R Z3122 u123 123) u128 128)⟩,⟨Z626,(R Z1494 u95 95),Z2371,Z3493⟩,⟨Z935,(R u98 Z1837 98),Z2656,Z3758⟩⟩,⟨⟨⟨Z261,Z3913,Z261,Z261⟩,Z1167,Z2054,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z429,Z4103,Z429,Z429⟩,Z1344,Z2236,(R Z3200 u61 61)⟩,⟨Z675,(R Z1548 u96 96),Z2449,Z3560⟩,⟨(R Z969 u81 81),Z1882,Z2700,Z3794⟩⟩⟩,⟨⟨⟨⟨Z88,Z3832,Z88,Z88⟩,Z1032,(R u98 Z1948 98),Z2757⟩,⟨⟨Z329,Z3945,Z329,Z329⟩,(R Z1232 u96 96),(R (R Z2111 u97 97) u109 109),(R Z2991 u50 50)⟩,⟨⟨Z520,Z4153,Z520,Z520⟩,(R Z1420 u32 32),Z2270,Z3318⟩,⟨(R (R (R u79 (R Z775 u75 75) 79) u95 95) u111 111),(R Z1769 u33 33),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3620⟩⟩,⟨⟨⟨Z146,Z3861,Z146,Z146⟩,(R Z1075 u81 81),(R (R Z2009 u111 111) u119 119),(R Z2802 u114 114)⟩,⟨⟨Z357,Z4034,Z357,Z357⟩,Z1267,(R u98 Z2160 98),(R Z3093 u59 59)⟩,⟨Z608,(R Z1469 u61 61),(R u45 Z2333 45),Z3410⟩,⟨(R Z829 u96 96),(R u34 Z1801 34),Z2630,Z3718⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3884,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1126,Z2039,Z2901⟩,⟨⟨Z399,Z4062,Z399,Z399⟩,(R u82 Z1316 82),(R (R Z2220 u75 75) u123 123),(R u127 (R u125 Z3154 125) 127)⟩,⟨(R u45 Z638 45),Z1508,(R Z2378 u109 109),Z3506⟩,⟨(R Z941 u17 17),(R u98 Z1841 98),(R Z2671 u50 50),Z3763⟩⟩,⟨⟨⟨Z283,Z3917,Z283,Z283⟩,(R (R Z1181 u95 95) u119 119),Z2059,(R u125 Z2943 125)⟩,⟨⟨(R u65 Z449 65),Z4110,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1366 u59 59),Z2250,(R u125 Z3211 125)⟩,⟨Z691,(R u63 Z1566 63),Z2457,Z3575⟩,⟨(R u18 Z983 18),(R (R Z1903 u97 97) u109 109),(R (R Z2721 u55 55) u61 61),Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3839,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1043,(R Z1979 u55 55),Z2768⟩,⟨⟨(R u79 Z334 79),Z3952,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1236,(R u34 Z2122 34),Z3003⟩,⟨⟨Z532,Z4157,Z532,Z532⟩,Z1429,(R u45 Z2281 45),Z3327⟩,⟨Z790,Z1779,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3639⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3866,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u18 Z1087 18),Z2015,Z2870⟩,⟨⟨Z373,Z4041,Z373,Z373⟩,Z1277,Z2170,Z3111⟩,⟨(R Z612 u75 75),(R Z1473 u61 61),Z2341,Z3469⟩,⟨(R u82 Z907 82),(R u34 Z1811 34),(R Z2644 u123 123),Z3724⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3896,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1151 u55 55),Z2043,(R Z2908 u119 119)⟩,⟨⟨Z404,(R (R Z4068 u32 32) u96 96),Z404,Z404⟩,(R u82 Z1325 82),Z2224,(R u125 (R Z3175 u109 109) 125)⟩,⟨(R u79 Z647 79),Z1520,(R u63 Z2388 63),Z3538⟩,⟨Z952,Z1855,Z2680,Z3773⟩⟩,⟨⟨⟨(R Z294 u66 66),(R (R Z3925 u32 32) u96 96),(R Z294 u66 66),(R Z294 u66 66)⟩,Z1189,(R u45 Z2065 45),(R u125 Z2956 125)⟩,⟨⟨Z460,Z4115,Z460,Z460⟩,(R (R Z1389 u95 95) u123 123),Z2255,(R Z3229 u128 128)⟩,⟨Z701,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2461,Z3582⟩,⟨(R u82 Z999 82),(R u34 Z1910 34),(R u125 Z2731 125),Z3809⟩⟩⟩,⟨⟨⟨⟨Z113,Z3845,Z113,Z113⟩,Z1053,(R Z1984 u55 55),Z2781⟩,⟨⟨(R u79 Z341 79),Z3959,(R u79 Z341 79),(R u79 Z341 79)⟩,Z1247,(R u34 Z2134 34),(R Z3016 u114 114)⟩,⟨⟨Z573,Z4161,Z573,Z573⟩,(R Z1441 u96 96),(R (R u45 Z2297 45) u61 61),Z3335⟩,⟨(R u79 Z804 79),Z1791,Z2598,Z3680⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3875,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u82 Z1103 82),Z2020,Z2878⟩,⟨⟨Z378,Z4048,Z378,Z378⟩,Z1288,(R Z2191 u59 59),(R (R Z3118 u123 123) u128 128)⟩,⟨(R Z616 u75 75),Z1490,Z2367,Z3473⟩,⟨Z922,(R u98 Z1827 98),Z2652,Z3738⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z3903 u32 32) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1155 u55 55),Z2047,Z2912⟩,⟨⟨(R u1 Z420 1),(R (R Z4075 u32 32) u96 96),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1332 82),Z2230,Z3196⟩,⟨(R u79 Z658 79),Z1535,(R u63 Z2399 63),Z3543⟩,⟨Z963,Z1868,Z2691,Z3787⟩⟩,⟨⟨⟨Z300,Z3934,Z300,Z300⟩,Z1211,(R u45 Z2077 45),Z2966⟩,⟨⟨Z501,Z4122,Z501,Z501⟩,Z1394,Z2259,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨Z721,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2479,Z3593⟩,⟨(R u82 Z1009 82),(R u34 Z1922 34),(R u125 Z2735 125),Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3829,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1023,(R u98 Z1942 98),Z2753⟩,⟨⟨Z316,Z3939,Z316,Z316⟩,Z1224,Z2094,Z2978⟩,⟨⟨(R Z511 u66 66),Z4138,(R Z511 u66 66),(R Z511 u66 66)⟩,Z1404,Z2267,(R u63 Z3270 63)⟩,⟨(R (R u79 (R Z772 u75 75) 79) u111 111),Z1764,Z2488,Z3603⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3858,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1071 u81 81),(R (R Z2005 u111 111) u119 119),Z2794⟩,⟨⟨(R u79 Z346 79),Z4030,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1262,(R u98 Z2154 98),Z3087⟩,⟨⟨Z591,Z4166,Z591,Z591⟩,Z1447,(R u45 Z2330 45),Z3392⟩,⟨(R u79 Z812 79),(R Z1796 u97 97),(R (R Z2619 u55 55) u59 59),Z3688⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3881,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1114 82),Z2028,(R Z2884 u55 55)⟩,⟨⟨Z387,Z4056,Z387,Z387⟩,(R u18 Z1303 18),(R (R Z2217 u111 111) u123 123),(R Z3123 u128 128)⟩,⟨(R u45 Z627 45),Z1500,Z2374,Z3495⟩,⟨Z936,(R u98 Z1838 98),Z2664,Z3759⟩⟩,⟨⟨⟨Z262,Z3914,Z262,Z262⟩,(R (R Z1177 u95 95) u119 119),Z2055,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u65 Z437 65),Z4105,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1358,Z2240,(R Z3201 u61 61)⟩,⟨Z680,(R Z1549 u96 96),Z2450,Z3561⟩,⟨(R u18 Z972 18),Z1894,Z2706,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3833,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1037,Z1955,Z2761⟩,⟨⟨Z330,(R (R Z3946 u32 32) u96 96),Z330,Z330⟩,(R Z1233 u96 96),(R (R Z2115 u97 97) u109 109),Z2992⟩,⟨⟨Z521,Z4154,Z521,Z521⟩,Z1423,Z2271,Z3321⟩,⟨(R (R (R u79 (R Z776 u75 75) 79) u95 95) u111 111),(R Z1770 u33 33),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3632⟩⟩,⟨⟨⟨Z158,Z3862,Z158,Z158⟩,Z1076,(R (R Z2010 u111 111) u119 119),(R Z2804 u114 114)⟩,⟨⟨Z361,(R (R Z4035 u32 32) u96 96),Z361,Z361⟩,Z1271,(R u98 Z2161 98),(R Z3094 u59 59)⟩,⟨Z609,(R Z1470 u61 61),(R u45 Z2336 45),Z3439⟩,⟨(R u18 Z890 18),(R u34 Z1802 34),Z2636,Z3719⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3885,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1129,Z2040,Z2904⟩,⟨⟨Z401,Z4063,Z401,Z401⟩,(R u82 Z1319 82),(R (R (R Z2221 u75 75) u111 111) u123 123),(R u127 (R u125 Z3161 125) 127)⟩,⟨(R Z639 u15 15),Z1509,(R Z2379 u109 109),Z3524⟩,⟨Z948,Z1850,(R Z2673 u50 50),Z3764⟩⟩,⟨⟨⟨Z287,Z3918,Z287,Z287⟩,Z1182,Z2060,(R u125 Z2944 125)⟩,⟨⟨(R u65 Z450 65),Z4111,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1367 u59 59),Z2252,(R u125 Z3212 125)⟩,⟨Z693,(R u63 Z1568 63),Z2458,Z3577⟩,⟨(R u18 Z985 18),(R (R Z1904 u97 97) u109 109),(R (R Z2722 u55 55) u61 61),Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3840,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1044 u17 17),Z1980,(R Z2776 u50 50)⟩,⟨⟨(R u79 Z335 79),Z3955,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1239,(R u34 Z2125 34),Z3004⟩,⟨⟨Z565,Z4158,Z565,Z565⟩,Z1430,(R u45 Z2283 45),Z3328⟩,⟨Z792,Z1780,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3641⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3868,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u18 Z1089 18),Z2016,Z2871⟩,⟨⟨Z374,Z4044,Z374,Z374⟩,(R Z1282 u81 81),Z2174,Z3112⟩,⟨(R Z613 u75 75),(R u125 Z1480 125),Z2343,Z3470⟩,⟨(R u82 Z910 82),(R u34 Z1813 34),(R (R Z2645 u119 119) u123 123),Z3733⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3900,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1152 u55 55),Z2044,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z405,(R (R Z4070 u32 32) u96 96),Z405,Z405⟩,(R u82 Z1328 82),Z2227,Z3177⟩,⟨Z650,(R Z1526 u32 32),(R u63 Z2390 63),Z3539⟩,⟨Z960,(R u45 Z1860 45),Z2681,Z3774⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3928,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1192,(R u45 Z2070 45),(R u125 Z2957 125)⟩,⟨⟨Z472,Z4118,Z472,Z472⟩,(R (R (R Z1390 u75 75) u95 95) u123 123),Z2256,(R u63 Z3235 63)⟩,⟨Z704,(R u98 Z1735 98),Z2472,Z3585⟩,⟨(R u82 Z1000 82),(R u34 Z1911 34),Z2732,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3847,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1058,Z1985,Z2782⟩,⟨⟨Z342,Z3960,Z342,Z342⟩,Z1248,(R u98 Z2145 98),(R Z3017 u114 114)⟩,⟨⟨Z574,Z4162,Z574,Z574⟩,(R Z1442 u96 96),(R (R u45 Z2299 45) u61 61),Z3337⟩,⟨(R u79 Z805 79),Z1792,Z2604,Z3682⟩⟩,⟨⟨⟨Z194,Z3876,Z194,Z194⟩,(R u82 Z1107 82),Z2021,(R Z2880 u55 55)⟩,⟨⟨Z381,Z4049,Z381,Z381⟩,(R u18 Z1290 18),(R Z2193 u59 59),(R (R Z3119 u123 123) u128 128)⟩,⟨Z618,(R u125 Z1491 125),Z2368,Z3488⟩,⟨Z924,(R u98 Z1828 98),Z2653,Z3739⟩⟩,⟨⟨⟨Z244,Z3906,Z244,Z244⟩,Z1156,Z2051,Z2921⟩,⟨⟨(R u1 Z421 1),(R (R Z4076 u32 32) u96 96),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1334 82),Z2232,Z3197⟩,⟨(R Z669 u109 109),Z1545,Z2435,Z3546⟩,⟨(R Z964 u81 81),(R u45 Z1872 45),(R Z2696 u114 114),Z3789⟩⟩,⟨⟨⟨Z304,Z3935,Z304,Z304⟩,Z1212,Z2080,Z2968⟩,⟨⟨Z504,Z4123,Z504,Z504⟩,Z1397,Z2261,(R u63 Z3265 63)⟩,⟨Z722,Z1746,(R (R Z2482 u111 111) u128 128),Z3594⟩,⟨(R u82 Z1010 82),(R u98 Z1932 98),Z2736,Z3823⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
