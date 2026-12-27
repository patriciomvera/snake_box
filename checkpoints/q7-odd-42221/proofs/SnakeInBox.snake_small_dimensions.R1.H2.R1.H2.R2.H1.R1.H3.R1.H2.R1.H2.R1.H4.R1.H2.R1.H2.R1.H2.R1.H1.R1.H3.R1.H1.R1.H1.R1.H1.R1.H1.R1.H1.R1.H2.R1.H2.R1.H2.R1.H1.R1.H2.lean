import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit013446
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 6 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 6, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 6, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 6 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit013446
namespace Q7.Orbit013446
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
    (ports : Ports p a b c d e len = [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit013446
namespace Cert013446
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
end Cert013446
namespace Cert013446
open Q7.Orbit013446
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 6, 36, 56]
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
end Cert013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 6 36 56 = [0, 1, 3, 4, 4, 6] := by decide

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
end Q7.Orbit013446

namespace Q7.Orbit013446
open Cert013446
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit013446


open Q7.Orbit013446 Cert013446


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
private def s2376025 : Store4 := (node (node (node (node (node (lf 286725) (lf 136904298930377) (lf 10200743943) (lf 286725)) (node (lf 954862087519273109) (lf 129757741613220) (lf 1884227) (lf 954862087519273109)) (node (lf 19864518664) (lf 69826438225983) (lf 19864518664) (lf 19864518664)) (node (lf 117111747289221) (lf 3473717) (lf 117111747289221) (lf 117111747289221))) (node (node (lf 1122313) (lf 68725987057755) (lf 116558433779736) (lf 1122313)) (node (lf 121506572230805) (lf 8389501005) (lf 15033172047) (lf 121506572230805)) (node (lf 16040468655) (lf 141303956119745) (lf 16040468655) (lf 16040468655)) (node (lf 1925325) (lf 3162443) (lf 1925325) (lf 1925325))) (node (node (lf 9961593105864873607174) (lf 123709890928845) (lf 15436316700) (lf 9961593105864873607174)) (node (lf 35736342700049) (lf 7449976913) (lf 15033172054) (lf 35736342700049)) (node (lf 1540266) (lf 3383707) (lf 1540266) (lf 1540266)) (node (lf 647239) (lf 3490135) (lf 647239) (lf 647239))) (node (node (lf 46731190542357) (lf 140202833862875) (lf 139650057355316) (lf 46731190542357)) (node (lf 1351843) (lf 8389615723) (lf 16913318012) (lf 1351843)) (node (lf 1432179870104141854) (lf 3522841) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 186923151433748) (lf 3449251) (lf 186923151433748) (lf 186923151433748)))) (node (node (node (lf 872488965) (lf 1117015867454554312) (lf 15033171975) (lf 872488965)) (node (lf 1253401) (lf 7449976939) (lf 1638479) (lf 1253401)) (node (lf 11745452195) (lf 140754603065566) (lf 11745452195) (lf 11745452195)) (node (lf 1468216364241534982) (lf 3277119) (lf 1468216364241534982) (lf 1468216364241534982))) (node (node (lf 84122371432581) (lf 53332555767885) (lf 15436283928) (lf 84122371432581)) (node (lf 1319071) (lf 139104127639781) (lf 2031695) (lf 1319071)) (node (lf 3557187603) (lf 3162371) (lf 3557187603) (lf 3557187603)) (node (lf 5436448837) (lf 3342667) (lf 5436448837) (lf 5436448837))) (node (node (lf 1140957193) (lf 123709890863261) (lf 105565196386356) (lf 1140957193)) (node (lf 87046200935750735069642768) (lf 974947) (lf 16912449622) (lf 87046200935750735069642768)) (node (lf 12953559221) (lf 3195149) (lf 12953559221) (lf 12953559221)) (node (lf 1827023) (lf 3375457) (lf 1827023) (lf 1827023))) (node (node (lf 29139004465157) (lf 53332555735073) (lf 116561118134336) (lf 29139004465157)) (node (lf 3557072931) (lf 1711436586065690716) (lf 139654889193596) (lf 3557072931)) (node (lf 175926223028256) (lf 3359011) (lf 175926223028256) (lf 175926223028256)) (node (lf 990910679573102740) (lf 3391869) (lf 990910679573102740) (lf 990910679573102740)))) (node (node (node (lf 2483134469) (lf 6376104027) (lf 16912449543) (lf 2483134469)) (node (lf 14563877013) (lf 109412288176133265261609002) (lf 1867976) (lf 14563877013)) (node (lf 164929563033612) (lf 141304359002361) (lf 164929563033612) (lf 164929563033612)) (node (lf 972891882211819716) (lf 3440961) (lf 972891882211819716) (lf 972891882211819716))) (node (node (lf 1946296333) (lf 68725987057693) (lf 98966515908636) (lf 1946296333)) (node (lf 35736342749213) (lf 1957999) (lf 17047347326) (lf 35736342749213)) (node (lf 1387137825643986964) (lf 3252619) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 7315628109) (lf 3375445) (lf 7315628109) (lf 7315628109))) (node (node (lf 11879587985) (lf 139103053652125) (lf 13893009460) (lf 11879587985)) (node (lf 106113677893785) (lf 1666398940256026674) (lf 16644833376) (lf 106113677893785)) (node (lf 16980091061) (lf 3211535) (lf 16980091061) (lf 16980091061)) (node (lf 12396644407632502292496) (lf 3514795) (lf 12396644407632502292496) (lf 12396644407632502292496))) (node (node (lf 86321931657349) (lf 1585320401457250336) (lf 15436611648) (lf 86321931657349)) (node (lf 3557072901) (lf 208915598770268) (lf 3557072901) (lf 3557072901)) (node (lf 140750441906336) (lf 3244331) (lf 140750441906336) (lf 140750441906336)) (node (lf 188024407908422) (lf 3506557) (lf 188024407908422) (lf 188024407908422)))) (node (node (node (lf 11074183301) (lf 14967070875) (lf 105563317338136) (lf 11074183301)) (node (lf 14698127515) (lf 1941613) (lf 17047289982) (lf 14698127515)) (node (lf 1433647) (lf 141304358969537) (lf 1433647) (lf 1433647)) (node (lf 745551) (lf 3178821) (lf 745551) (lf 745551))) (node (node (lf 385041) (lf 105180088500219139439820828) (lf 116558702215196) (lf 385041)) (node (lf 35736342732825) (lf 140203773485287) (lf 15436775508) (lf 35736342732825)) (node (lf 12617949348) (lf 3449251) (lf 12617949348) (lf 12617949348)) (node (lf 15906480325) (lf 3539285) (lf 15906480325) (lf 15906480325))) (node (node (lf 29139004465171) (lf 53332690034775) (lf 15302295604) (lf 29139004465171)) (node (lf 123705863905425) (lf 17181909208) (lf 2031844) (lf 123705863905425)) (node (lf 139101174472861) (lf 3375385) (lf 139101174472861) (lf 139101174472861)) (node (lf 1794261) (lf 3457393) (lf 1794261) (lf 1794261))) (node (node (lf 117108257235077) (lf 9445746396616225063072) (lf 14227767363) (lf 117108257235077)) (node (lf 125355399856260) (lf 140754468831420) (lf 125355399856260) (lf 125355399856260)) (node (lf 1459208065340948484) (lf 3522861) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 123709622493337) (lf 3408255) (lf 123709622493337) (lf 123709622493337))))) (node (node (node (node (lf 9518817198302440767492) (lf 123709622395033) (lf 10469212167) (lf 9518817198302440767492)) (node (lf 954862087250813060) (lf 129757741613220) (lf 2031683) (lf 954862087250813060)) (node (lf 1400875) (lf 14093884496544902529118) (lf 1400875) (lf 1400875)) (node (lf 125908377182341) (lf 3506485) (lf 125908377182341) (lf 125908377182341))) (node (node (lf 1677795333) (lf 53332555816989) (lf 10201251864) (lf 1677795333)) (node (lf 8117414157133615890572) (lf 1024109) (lf 1867855) (lf 8117414157133615890572)) (node (lf 1433771) (lf 1157564759124213952) (lf 1433771) (lf 1433771)) (node (lf 1925339) (lf 3195211) (lf 1925339) (lf 1925339))) (node (node (lf 1433759) (lf 139103322218709) (lf 16644276252) (lf 1433759)) (node (lf 53328528744465) (lf 909393) (lf 1867862) (lf 53328528744465)) (node (lf 1540250) (lf 3211529) (lf 1540250) (lf 1540250)) (node (lf 778319) (lf 3539287) (lf 778319) (lf 778319))) (node (node (lf 29138736029701) (lf 140202833862815) (lf 13423345728) (lf 29138736029701)) (node (lf 11476967587) (lf 8389615707) (lf 17047535742) (lf 11476967587)) (node (lf 1432213954964602910) (lf 3391773) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 186922681532436) (lf 3187075) (lf 186922681532436) (lf 186922681532436)))) (node (node (node (lf 1409359877) (lf 1008925627771322520) (lf 1867783) (lf 1409359877)) (node (lf 153933775577108) (lf 7315742819) (lf 14228717652) (lf 153933775577108)) (node (lf 15772016811) (lf 17181958382) (lf 15772016811) (lf 15772016811)) (node (lf 13826064583) (lf 3350935) (lf 13826064583) (lf 13826064583))) (node (node (lf 110511187435657) (lf 68725987057749) (lf 16644243480) (lf 110511187435657)) (node (lf 1302683) (lf 139104127590605) (lf 2031823) (lf 1302683)) (node (lf 1482805) (lf 3187075) (lf 1482805) (lf 1482805)) (node (lf 5436448781) (lf 3178833) (lf 5436448781) (lf 5436448781))) (node (node (lf 2214731789) (lf 139103322218653) (lf 12080144436) (lf 2214731789)) (node (lf 106113677910169) (lf 974899) (lf 17046683734) (lf 106113677910169)) (node (lf 12953559197) (lf 3244301) (lf 12953559197) (lf 12953559197)) (node (lf 1958095) (lf 3408225) (lf 1958095) (lf 1958095))) (node (node (lf 46731190509573) (lf 1585320401457348688) (lf 12885606464) (lf 46731190509573)) (node (lf 3557072931) (lf 208915598884972) (lf 3557072931) (lf 3557072931)) (node (lf 175926223028256) (lf 3457321) (lf 175926223028256) (lf 175926223028256)) (node (lf 1540295950055694406) (lf 3416479) (lf 1540295950055694406) (lf 1540295950055694406)))) (node (node (node (lf 4630618117) (lf 12765696389844770185242) (lf 17046683655) (lf 4630618117)) (node (lf 972865490711117960) (lf 16040960235) (lf 1884360) (lf 972865490711117960)) (node (lf 164933992267812) (lf 141304359002337) (lf 164933992267812) (lf 164933992267812)) (node (lf 972888033719779464) (lf 3506497) (lf 972888033719779464) (lf 972888033719779464))) (node (node (lf 9887797112474236461060) (lf 68725718556749) (lf 105563585773596) (lf 9887797112474236461060)) (node (lf 35736342749209) (lf 8523735147) (lf 14227783764) (lf 35736342749209)) (node (lf 1387137825643986964) (lf 3285391) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6241755149) (lf 3391829) (lf 6241755149) (lf 6241755149))) (node (node (lf 3422724115) (lf 8265136760400524181660) (lf 116560312827956) (lf 3422724115)) (node (lf 123705863938201) (lf 8523800663) (lf 138553498501216) (lf 123705863938201)) (node (lf 16980091037) (lf 3244303) (lf 16980091037) (lf 16980091037)) (node (lf 123709085556937) (lf 3539307) (lf 123709085556937) (lf 123709085556937))) (node (node (lf 99516339658901) (lf 1585320401323032608) (lf 16644571200) (lf 99516339658901)) (node (lf 125906229436579) (lf 141304224653533) (lf 125906229436579) (lf 125906229436579)) (node (lf 565315) (lf 3391789) (lf 565315) (lf 565315)) (node (lf 1540295950055694406) (lf 3539325) (lf 1540295950055694406) (lf 1540295950055694406)))) (node (node (node (lf 13221798021) (lf 1794203) (lf 10201096216) (lf 13221798021)) (node (lf 119857371906203) (lf 8389501035) (lf 14227767375) (lf 119857371906203)) (node (lf 4228243499) (lf 141304358772929) (lf 4228243499) (lf 4228243499)) (node (lf 876623) (lf 3227973) (lf 876623) (lf 876623))) (node (node (lf 647185) (lf 105181121531399715726917660) (lf 10469687324) (lf 647185)) (node (lf 53328528777241) (lf 140203773452463) (lf 16644735060) (lf 53328528777241)) (node (lf 12617949332) (lf 3482023) (lf 12617949332) (lf 12617949332)) (node (lf 15906611405) (lf 3359063) (lf 15906611405) (lf 15906611405))) (node (node (lf 46731190509587) (lf 69825498701915) (lf 15436513332) (lf 46731190509587)) (node (lf 123708011454617) (lf 2040024) (lf 16913301628) (lf 123708011454617)) (node (lf 139100905971869) (lf 3408153) (lf 139100905971869) (lf 139100905971869)) (node (lf 1786068) (lf 3482023) (lf 1786068) (lf 1786068))) (node (node (lf 117110136316053) (lf 15839568068) (lf 704579) (lf 117110136316053)) (node (lf 1892515) (lf 140754468700348) (lf 1892515) (lf 1892515)) (node (lf 125907840344261) (lf 3375413) (lf 125907840344261) (lf 125907840344261)) (node (lf 136903762026697) (lf 3441023) (lf 136903762026697) (lf 136903762026697))))) (node (node (node (node (lf 1327236) (lf 136904298930329) (lf 12885426183) (lf 1327236)) (node (lf 1302681) (lf 15973802182) (lf 16912449603) (lf 1302681)) (node (lf 7181000739) (lf 14093884496544902529086) (lf 7181000739) (lf 7181000739)) (node (lf 954875284611965060) (lf 3522869) (lf 954875284611965060) (lf 954875284611965060))) (node (node (lf 1677860873) (lf 68725718605909) (lf 123155503644696) (lf 1677860873)) (node (lf 4228128799) (lf 893005) (lf 1884239) (lf 4228128799)) (node (lf 1958063) (lf 1157564758855778496) (lf 1958063) (lf 1958063)) (node (lf 128657491869900) (lf 3244363) (lf 128657491869900) (lf 128657491869900))) (node (node (lf 113261375897744) (lf 123709890928797) (lf 138548935098396) (lf 113261375897744)) (node (lf 53330676293657) (lf 202317522370640) (lf 1884246) (lf 53330676293657)) (node (lf 12617859226) (lf 3227913) (lf 12617859226) (lf 12617859226)) (node (lf 909391) (lf 3359067) (lf 909391) (lf 909391))) (node (node (lf 46730922074117) (lf 1008928926708908190) (lf 12885549120) (lf 46730922074117)) (node (lf 1400995) (lf 8523833435) (lf 16913465468) (lf 1400995)) (node (lf 1581121) (lf 3178785) (lf 1581121) (lf 1581121)) (node (lf 14564368581) (lf 3219847) (lf 14564368581) (lf 14564368581)))) (node (node (node (lf 2483101701) (lf 1117012018828214424) (lf 1884167) (lf 2483101701)) (node (lf 153933775577096) (lf 7315742763) (lf 1638486) (lf 153933775577096)) (node (lf 15771984035) (lf 17181958366) (lf 15771984035) (lf 15771984035)) (node (lf 15436726471) (lf 3375425) (lf 15436726471) (lf 15436726471))) (node (node (lf 83572548509828) (lf 53332555767837) (lf 138548666662936) (lf 83572548509828)) (node (lf 14966579355) (lf 130307833233612) (lf 16912449615) (lf 14966579355)) (node (lf 169328347856932) (lf 3195139) (lf 169328347856932) (lf 169328347856932)) (node (lf 6241755205) (lf 3211601) (lf 6241755205) (lf 6241755205))) (node (node (lf 5436088337) (lf 139103053717709) (lf 13423247412) (lf 5436088337)) (node (lf 123705863954585) (lf 1007667) (lf 15302656096) (lf 123705863954585)) (node (lf 16980123837) (lf 3326221) (lf 16980123837) (lf 16980123837)) (node (lf 6510223437) (lf 3440993) (lf 6510223437) (lf 6510223437))) (node (node (lf 46732801187861) (lf 1585320401457348640) (lf 123158187999296) (lf 46732801187861)) (node (lf 434213) (lf 208915598884956) (lf 434213) (lf 434213)) (node (lf 21475368992) (lf 3522857) (lf 21475368992) (lf 21475368992)) (node (lf 188022797295686) (lf 3441021) (lf 188022797295686) (lf 188022797295686)))) (node (node (node (lf 4630814725) (lf 14967087323) (lf 85772107743256) (lf 4630814725)) (node (lf 1269787) (lf 15906726059) (lf 2031816) (lf 1269787)) (node (lf 164933992267788) (lf 141304359002305) (lf 164933992267788) (lf 164933992267788)) (node (lf 972891882211803272) (lf 3522881) (lf 972891882211803272) (lf 972891882211803272))) (node (node (lf 112710479126669) (lf 68725718556701) (lf 10469531676) (lf 112710479126669)) (node (lf 53328528793625) (lf 7449960495) (lf 123159530176596) (lf 53328528793625)) (node (lf 169328347742228) (lf 3326211) (lf 169328347742228) (lf 169328347742228)) (node (lf 7315496973) (lf 3424597) (lf 7315496973) (lf 7315496973))) (node (node (lf 1220629) (lf 9298167940976811278492) (lf 12080300084) (lf 1220629)) (node (lf 123708011454621) (lf 17181909208) (lf 139653010145376) (lf 123708011454621)) (node (lf 106115557138589) (lf 3260687) (lf 106115557138589) (lf 106115557138589)) (node (lf 123709085556881) (lf 3285391) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 117108525703317) (lf 123710025212113) (lf 138551351017536) (lf 117108525703317)) (node (lf 125906229436549) (lf 141304224653501) (lf 125906229436549) (lf 125906229436549)) (node (lf 581699) (lf 3440941) (lf 581699) (lf 581699)) (node (lf 123709622493385) (lf 3359103) (lf 123709622493385) (lf 123709622493385)))) (node (node (node (lf 73735) (lf 1810525) (lf 13423018008) (lf 73735)) (node (lf 1286173) (lf 893035) (lf 14228774996) (lf 1286173)) (node (lf 7449600047) (lf 141304224751841) (lf 7449600047) (lf 7449600047)) (node (lf 12175328519692063703106) (lf 3162439) (lf 12175328519692063703106) (lf 12175328519692063703106))) (node (node (lf 647199) (lf 139103053766869) (lf 123155772080156) (lf 647199)) (node (lf 35736342732817) (lf 1144045712696787118) (lf 138552693194836) (lf 35736342732817)) (node (lf 12148048020) (lf 3514795) (lf 12148048020) (lf 12148048020)) (node (lf 8707854109071898083468) (lf 3408215) (lf 8707854109071898083468) (lf 8707854109071898083468))) (node (node (lf 46732801122323) (lf 69825498701911) (lf 16644472884) (lf 46732801122323)) (node (lf 123708011454609) (lf 17181909208) (lf 17047519358) (lf 123708011454609)) (node (lf 69823350956079) (lf 3424537) (lf 69823350956079) (lf 69823350956079)) (node (lf 1744981) (lf 3359091) (lf 1744981) (lf 1744981))) (node (node (lf 99516339626117) (lf 15839568036) (lf 15033172035) (lf 99516339626117)) (node (lf 1892527) (lf 139104060407996) (lf 1892527) (lf 1892527)) (node (lf 125908377215173) (lf 3391797) (lf 125908377215173) (lf 125908377215173)) (node (lf 119311307448473) (lf 3506559) (lf 119311307448473) (lf 119311307448473))))) (node (node (node (node (lf 1089541) (lf 136903761928345) (lf 14227767303) (lf 1089541)) (node (lf 1294488) (lf 1925227) (lf 17046683715) (lf 1294488)) (node (lf 1342130966160039970) (lf 14093884496544902398014) (lf 1342130966160039970) (lf 1342130966160039970)) (node (lf 1630279) (lf 3244351) (lf 1630279) (lf 1630279))) (node (node (lf 9739988966106397196292) (lf 68725718605853) (lf 15302066200) (lf 9739988966106397196292)) (node (lf 6375858207) (lf 8389501005) (lf 1884367) (lf 6375858207)) (node (lf 3557187619) (lf 1157563659344150720) (lf 3557187619) (lf 3557187619)) (node (lf 1679437) (lf 3260747) (lf 1679437) (lf 1679437))) (node (node (lf 1187857) (lf 139103322218701) (lf 139648446742556) (lf 1187857)) (node (lf 53330676293649) (lf 1007735) (lf 2031702) (lf 53330676293649)) (node (lf 1392794) (lf 3178765) (lf 1392794) (lf 1392794)) (node (lf 1695943) (lf 3277149) (lf 1695943) (lf 1695943))) (node (node (lf 46732801155093) (lf 1843297) (lf 13893107776) (lf 46732801155093)) (node (lf 1351717) (lf 2072701) (lf 17047683198) (lf 1351717)) (node (lf 21475369022) (lf 3277089) (lf 21475369022) (lf 21475369022)) (node (lf 14564368533) (lf 3375485) (lf 14564368533) (lf 14564368533)))) (node (node (node (lf 1409392645) (lf 1794139) (lf 2031623) (lf 1409392645)) (node (lf 1261025489527668744) (lf 7449960491) (lf 15034024032) (lf 1261025489527668744)) (node (lf 128654538793122) (lf 17114710238) (lf 128654538793122) (lf 128654538793122)) (node (lf 119310502125765) (lf 3408193) (lf 119310502125765) (lf 119310502125765))) (node (node (lf 1155085) (lf 68725987057741) (lf 139648178307096) (lf 1155085)) (node (lf 1318945) (lf 138554371817676) (lf 17046683727) (lf 1318945)) (node (lf 169328347856916) (lf 3227907) (lf 169328347856916) (lf 169328347856916)) (node (lf 5167947789) (lf 3342673) (lf 5167947789) (lf 5167947789))) (node (node (lf 14026940553) (lf 139103053717661) (lf 12080242740) (lf 14026940553)) (node (lf 123708011454623) (lf 811059) (lf 15436873824) (lf 123708011454623)) (node (lf 12685058205) (lf 3162383) (lf 12685058205) (lf 12685058205)) (node (lf 6510223377) (lf 3490145) (lf 6510223377) (lf 6510223377))) (node (node (lf 46732801122309) (lf 12986944728738600452128) (lf 15302393920) (lf 46732801122309)) (node (lf 3557072901) (lf 1711436586065690716) (lf 3557072901) (lf 3557072901)) (node (lf 140750441906352) (lf 3195179) (lf 140750441906352) (lf 140750441906352)) (node (lf 188024407965783) (lf 3473789) (lf 188024407965783) (lf 188024407965783)))) (node (node (node (lf 11074084997) (lf 1810651) (lf 98966247473176) (lf 11074084997)) (node (lf 10671595675) (lf 16040943787) (lf 16913072252) (lf 10671595675)) (node (lf 164933992218636) (lf 141304358969569) (lf 164933992218636) (lf 164933992218636)) (node (lf 647245) (lf 3547567) (lf 647245) (lf 647245))) (node (node (lf 112710479093893) (lf 68725718491165) (lf 13423050780) (lf 112710479093893)) (node (lf 53330676293663) (lf 8523735087) (lf 15302557780) (lf 53330676293663)) (node (lf 103366241058964) (lf 3350935) (lf 103366241058964) (lf 103366241058964)) (node (lf 14832738501) (lf 3490133) (lf 14832738501) (lf 14832738501))) (node (node (lf 29138736029715) (lf 1826911) (lf 123157382692916) (lf 29138736029715)) (node (lf 106113677861009) (lf 2097401) (lf 1884388) (lf 106113677861009)) (node (lf 139101174472885) (lf 3326223) (lf 139101174472885) (lf 139101174472885)) (node (lf 123709085524113) (lf 3408241) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 99516071190661) (lf 141302345474257) (lf 139650862661696) (lf 99516071190661)) (node (lf 98967120789636) (lf 140754468831452) (lf 98967120789636) (lf 98967120789636)) (node (lf 1613893) (lf 3457325) (lf 1613893) (lf 1613893)) (node (lf 136904298930389) (lf 3383707) (lf 136904298930389) (lf 136904298930389)))) (node (node (node (lf 581639) (lf 53332555817045) (lf 10201194520) (lf 581639)) (node (lf 10477894764999764770828) (lf 8389501035) (lf 704591) (lf 10477894764999764770828)) (node (lf 1450159) (lf 141304224751809) (lf 1450159) (lf 1450159)) (node (lf 1794253) (lf 3227975) (lf 1794253) (lf 1794253))) (node (node (lf 647215) (lf 139103053766813) (lf 15302098972) (lf 647215)) (node (lf 53330676293661) (lf 909421) (lf 139652204838996) (lf 53330676293661)) (node (lf 103366241058964) (lf 3547567) (lf 103366241058964) (lf 103366241058964)) (node (lf 663631) (lf 3424599) (lf 663631) (lf 663631))) (node (node (lf 29139004497941) (lf 69825498701855) (lf 138550545711156) (lf 29139004497941)) (node (lf 10699552943005631807523) (lf 8523849851) (lf 2031846) (lf 10699552943005631807523)) (node (lf 69823350956063) (lf 3490073) (lf 69823350956063) (lf 69823350956063)) (node (lf 186923151433796) (lf 3252619) (lf 186923151433796) (lf 186923151433796))) (node (node (lf 117110136348821) (lf 15369535652) (lf 1867843) (lf 117110136348821)) (node (lf 15436464290) (lf 2089087) (lf 15436464290) (lf 15436464290)) (node (lf 125907571875973) (lf 3424565) (lf 125907571875973) (lf 125907571875973)) (node (lf 136903762026649) (lf 3539327) (lf 136903762026649) (lf 136903762026649))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x88e111825904d9 0xdfa275c3eb06f9 0x90c17b44ed8672 0xcbc1ef83a489df) (w 0xeca278c003033a 0xcfc1ca44f387d6 0xc198832e872b 0xcb41f28350865f)) (q (w 0xe42198c0030082 0x7fc16c44f587c2 0x13e61f583e889ef 0xcf41db44fb871e) (w 0xede27683ec867b 0x11227ec17703c5 0x4b2067c0cf01ba 0x8c413640dd81da))) (q (q (w 0x10419b835689ff 0xb461ee82d0866f 0xbb206cc0d90089 0xcf41c14357846a) (w 0xdf41f5835a87bb 0xe1619f838486fb 0x692280c3f70719 0xf841df45038556)) (q (w 0x12283c3fb0a0b 0x5b2079c0f301ea 0x97413645098172 0xd041dd81ee8a17) (w 0x143600c80048683 0x21c0a880ab0285 0xfdc1fa450f8112 0x144e0a8813a8a23)))) (q (q (q (w 0x3cc09c451580f6 0x1ec079813c8a2f 0x8b405f826c8a33 0xc1428083f48a37) (w 0xfa41f583ca87eb 0x7fc16d43e984da 0xf3e1e883ce8a03 0x13ec0b6451d8726)) (q (w 0x148612782fa8a3f 0x952291c1e504fd 0xf941d142558346 0xe8e020819d06a2) (w 0x4ec292c0e10a19 0xaa428145278272 0xfd61fa81668a07 0x12ea294c207098d))) (q (q (w 0x14ae25a84bf062e 0x112422f831f08b9 0x14be24e80448a5b 0x14c610381fd0975) (w 0xe3a1b7c3e506dd 0xf841ba453389d6 0xfac1b9437586fe 0xce619c83cc86e7)) (q (w 0xf5a29ac17d04fd 0xdda29bc11706e6 0xbac1f7837787b6 0x14ee1518539822e) (w 0x6de0dc81b705ed 0x5b40dcc5330269 0xd8e1f583628a7b 0xb7229fc53302d9))))) (q (q (q (q (w 0xc4416a42dd840e 0x150e1ee81e28a83 0x41a2a2c1d304f1 0xa360888117051a) (w 0xc1a2a3c15305f5 0xc4417d454984ba 0x15360be827a8a97 0xbb22a7c0970285)) (q (w 0xf841da4551859a 0xc1a2aac3ed0aa7 0x78a2abc2cb059a 0xf841f6455980ce) (w 0x15761db82ea8ab7 0x6722afc2df05d5 0xe62195c32b0742 0x15860bc83a107c6))) (q (q (w 0x48602881210089 0x1122b1c14d05f5 0xf541c44565810a 0x1040b1835586aa) (w 0xeee1fb83ba87ab 0xd1a2b3c0670269 0x67401983a107c6 0xbaa0e7c1cd039e)) (q (w 0x26a1d0c0c50a3e 0x15a60a381d90156 0x15ae16682cb07e9 0xd72066c0cd01b1) (w 0x5fc13f40d989ea 0xd7e1e8835e89eb 0xcce0ce8333074d 0x39c09843a7878e)))) (q (q (q (w 0x15be10282d88adb 0xb6a2b8c0c50115 0xe940ce4573840e 0x15d618e84d4874b) (w 0xdaa2bbc31f05ad 0x1fc09d433b8676 0x15e61be808e86d7 0xd821a8c3510081)) (q (w 0xf841ae433f867e 0xd862aa81e086bb 0xecc0f0457b85de 0x15fe11581e08afb) (w 0x15562bf855505d9 0x160612281f503d1 0x5b22c1c10f028d 0xc8c16c458581b2))) (q (q (w 0xea61d4819c8b0f 0x7822c4c23105d9 0xf740f0458b80da 0xefa2c6c12f07bb) (w 0xf7c1a243398672 0xece1d981de868b 0xa1cdc3df0735 0xc1a194c3e30652)) (q (w 0x9640f543bf85be 0xdfc2ad82ec8b1f 0xb2c2c6437f825e 0xece1f583b28ab7) (w 0xfb41f083b503bd 0xb2c06e43b585e2 0xd561aa804087c3 0xbb20cec5610339)))))) (q (q (q (q (q (w 0x1b41bf456185be 0x164615c830a86ff 0x1041a783e306c9 0x164e149830a86cb) (w 0xbb21f5c3eb0af9 0xedc09a457d86c2 0x85610a830c8b2b 0xb422cbc35b0115)) (q (w 0x98418642d187ee 0xbbe1f682ee84c3 0x582196c32d0005 0x3bc197416186aa) (w 0xdfa1aac129024e 0x724132437f846a 0x9960e582bc8393 0x742090c1cb0241))) (q (q (w 0x7c0c441d1837e 0x9e00e80268313 0x73a0bcc17302f1 0xcd400141cf837e) (w 0xaf61a980408007 0x37a020c34f0081 0xf1410940df86d2 0xa461e982908427)) (q (w 0x84a06fc3f701bd 0xf6c1ec421387ee 0xd3e1e883c0866b 0xdb21a9c39706f1) (w 0xf8c1ce4369872e 0x1061f1804086db 0xcb21a4c3e50691 0xf7c1cf432d87ca)))) (q (q (q (w 0xd361c5834c86f3 0x622001c38b0005 0x62a0c4c1c102ea 0x71c0c6418b838e) (w 0x49c094832e831b 0x128420483308717 0x364047433188fa 0xc7c18e846c872f)) (q (w 0xbe0178116873b 0x3721cfc067025d 0x121e0c38f09d6 0xc4423b43c580fa) (w 0x30c04743d1863e 0xde40c4408f804a 0xb4c2a44379857a 0xc0c28381ea87a7))) (q (q (w 0xa14092826487b3 0x18411681e084cb 0xf7e1dd835887b7 0x10f21f1c57103de) (w 0x6921f2c0c50172 0xaac15483f788a2 0x5740af82bc88a3 0x1526076853c8a0f)) (q (w 0x16660c382b10509 0x156400981af0065 0xe0c19e85588b37 0x119e23381a48b3b) (w 0xd2e0bc839b0695 0xbea2cfc3db099d 0x14cc09645a182b6 0x169615482fc8b47))))) (q (q (q (q (w 0x7822d3c2d3098d 0x80416a45a9843e 0x16b610082da8b57 0x16be0e281c30605) (w 0x84e10f825b0425 0x78a108c21103c1 0xf1c11d417382e6 0x6b40f1423b8666)) (q (w 0x8a413541ad83c2 0x70c13841cd839a 0x740464271837e 0xd4415a83a4811b) (w 0x8ea15ac32d065e 0x84610881e1035a 0xe9211dc32f0a0d 0x12740d243c78716))) (q (q (w 0x16c60628168893b 0xe8a2d9c0c10579 0x128e251847f0816 0x16d60df81c304d5) (w 0x16de11982a105d1 0x5b211cc3a70471 0x5740b343a78182 0x16ee28f82ec8b73)) (q (w 0x7ba2dec31905ad 0x170616985bf84ba 0x11022e1c3170b55 0x19c23045c5878a) (w 0xeec2a981e10b82 0x8ac17483e707da 0x172619085aa8b8f 0x1542e5c1550275)))) (q (q (q (w 0x17040f083db088e 0x154c1f383bb0456 0x166418145cd87da 0xb4c1dd851103d6) (w 0xbac1db812c8b33 0xb4c12e8302876f 0x17461ae83cc8b9f 0x159228fc51f05e1)) (q (w 0xcfc045456581fa 0x43a19fc1e10772 0xe5a2e9c12301ca 0x18c29e816d001a) (w 0x496092830a801b 0x5a22eac4fb05d5 0x52c04d45d7816e 0xc2a2ecc1470282))) (q (q (w 0xf7c04545db8622 0x7dc16c45dd83de 0xcfe05c833e8bbf 0xef22f0c4eb073d) (w 0x8b40f081eb09e6 0x17960fd82d48bc7 0x612299c533025d 0x46c1ea41858036)) (q (w 0x17a6039813a8bcf 0x10602083470065 0x61613e818504f5 0x7aa1a3c5330b61) (w 0xfac1e543398672 0xefe28883be8a67 0x15fa1f4c3e905d9 0x8ac2aa45eb80ce))))))) (q (q (q (q (q (q (w 0x4d41aa812e8aab 0xadc15983a28bdb 0x17c60fd82da8bdf 0x17ce14d82e105d5) (w 0x39c0bb85430269 0xb422a1c27d04f6 0xf741cf42d18716 0x19c1b080670aa2)) (q (w 0xe2c02b812e86c3 0x17d61a882bd065a 0x4d409680630715 0x2e42bc81348bef) (w 0xce4135457980be 0x17e618c84f68673 0xe922fdc0c702d9 0xbb417581b10442))) (q (q (w 0x17fe17182ec8bfb 0x9b2300c2250745 0x181606286038456 0x15fa303c0e704fd) (w 0x3140b6460989e6 0x5bc05481208c17 0x164097412182e2 0xaee15d830a80b3)) (q (w 0x140a113c2270bfd 0x6c00245038956 0xa4c13e827b0bff 0x1836132828501f6) (w 0xfa22c4c2df0b11 0x17c21043e98462 0x8d40f0460f80da 0x184e05580868c23)))) (q (q (q (w 0x8ac2e385cd05d1 0xb5c10083228b8f 0x14cc13645cd85b6 0x185612b81ee8a67) (w 0xf2230bc31105ad 0xe7426946198682 0x187630c826c8c37 0x4ea30fc1510285)) (q (w 0x68c1294621829e 0x9ac16085ce8c47 0xfb41e683fb05d2 0x9ae115825d05be) (w 0xb0605f822d0a65 0x157a299c2990589 0xa6413d46258546 0x18a6073813c8c4f))) (q (q (w 0x7aa311c1a10c45 0x184c0a1462b84ba 0xbf2317c14d0c5b 0x79413d463182a6) (w 0xa1413282930c67 0x612105c20b0316 0xa1413281a10526 0x13f627e827e830b)) (q (w 0xb1231ac2a905f1 0x2ac2ec404d809a 0x8ac1b040ab828e 0x12c625881a48bb3) (w 0xcfa31bc0d90115 0x39407f4639846a 0x12ae25581a481cb 0xf62109c2e50425))))) (q (q (q (q (w 0x7142f742e585a6 0xad60e282b487b3 0x1702108c1c30421 0xb7c17683e70776) (w 0x18431c45ef8456 0x5ce0b982108c73 0x1632108c295028d 0x5ca31dc22d00da)) (q (w 0x38400241738566 0xd961b280c88c7b 0xcbe07780e9065d 0x188231fc3210bbd) (w 0x3ec002462180e6 0x182a321c0770c83 0x8bc1784645871e 0x16c41df838c8c8f))) (q (q (w 0x192614a8140877f 0xc0a325c0990285 0x17f2181c307023a 0x92c17d43078716) (w 0x1a6034838a8c9b 0x4ba0d0c1a104a9 0x95627584f90aa2 0x193e23b831708d9)) (q (w 0xbea328c2c705d5 0x62a329c2f90376 0x2e429e4655840e 0x19c215465780be) (w 0x196e16984548cb3 0xfd21bec37d0115 0x1bc1c543f585be 0x109a32ec12d026a)))) (q (q (q (w 0x147a32fc4b700ce 0x8040c546618456 0x19962f8818a8cc7 0x692333c1ff0125) (w 0xa12334c251047e 0x44a0e3c1cb038e 0x3b409a41cb81da 0xd561aa85668cd7)) (q (w 0x72a0e3c1c7094d 0xf040b342a5854a 0xcba253c56b0783 0x17a2336c5fd00ae) (w 0x1f431e45e982b6 0x38407c466f8272 0x19ce12e82c08ce3 0x4d233ac32f0749))) (q (q (w 0x27404d406980d2 0x19de04486128137 0xbaa33cc0890c59 0x8dc178467b8546) (w 0x3cc33842378542 0xbc2338c1390032 0xa84323467d8542 0x19fe18e82d88c8f)) (q (w 0x1392303c1770c0d 0x1a0625d8443049e 0x7ec341c17d03d1 0xb2c2d1816c8d0b) (w 0x1a1e07680c50b47 0x1a2634382d30981 0x1a2e26082010919 0x1a1c169867f0981)))))) (q (q (q (q (q (w 0x169c34382d30d16 0x131233fc2d30992 0x5dc313468785a6 0xcf41f681e30abe) (w 0x19c1cf838309da 0xb4c26184b30596 0x7dc16d46278cfe 0x131c31386890cff)) (q (w 0xb4c235462785a6 0xb4c26146898c4e 0x17262e484c08d17 0x1724346c18b0309) (w 0x1a2c34482d305fe 0xbfc34645c98b4e 0x15b413f468d8d16 0xb6c1dc818f070a))) (q (q (w 0x19c16584c90afe 0x4c20c7c2d30aee 0x9ec07381770b3a 0x994142829304fa) (w 0x1a2c2e4868d031e 0x169c17f82cb00ce 0xa6413e418f8d12 0x63c25943b981ce)) (q (w 0x63e16984c505a6 0x82e16d85f10415 0xbfc044863f098a 0xb4c235818f05a6) (w 0xb4c26185a70c4e 0x15b629f839e831f 0x7a22bfc1530a41 0x71c02241818302)))) (q (q (q (w 0x33e0e380ce808b 0x692066c1c70199 0x71c2b241a5838e 0x71e0e386688acb) (w 0x4ba2cec56d0979 0xe3c27584f90cda 0xe8430585a30536 0x176424d840708f2)) (q (w 0xb1c16580c50b3a 0x13b41f6867a8b3b 0x167425a84d3073e 0x168a2e4c2c70596) (w 0xb1c06283a10772 0x12fc18884bc8c4f 0x19b60c785f10cd3 0x12fc2de859d08d1))) (q (q (w 0x19b4173818f0be2 0x19ee062856c8cdb 0x63c16584e907a2 0xc642ce84748d13) (w 0x19b40ee86890622 0xb1c33680670aaa 0xc4418b84d28b3b 0x63c2f8852a8cdb)) (q (w 0x19b42ba84e88d13 0x135419085cc8aeb 0x193a2e6c57505ce 0x173418c83170b92) (w 0x1a240ee857505ce 0x12642cec18f0b3a 0xc4424b45c9831e 0x12422e6c59d0b92))))) (q (q (q (q (w 0x118c2e6859d0c4e 0x17362e483190b3a 0x17342e48317091d 0xc6426a459d8b3a) (w 0xb5a2e4c64f0642 0x484185459d8b3a 0x17360fd84928243 0x139a07fc12501fd)) (q (w 0x140a092c18f0b3a 0x168a313c54d03b2 0x1364239853501ce 0x167423984d1018a) (w 0x19b62ce84948c9f 0xa641db464f8c9e 0xb2c29a854d01ce 0xb2c33d4689858e))) (q (q (w 0x167423984d10976 0x984281464f8c9e 0x13be18984ef0cf7 0x156c10e867b05ed) (w 0x13bc25d80670626 0x136432781250b3a 0x1a2424a464f8b3a 0x13942ce84bb0cf7)) (q (w 0x402346c59d0c9e 0xa0c0bc80e70046 0x194419582990732 0x156c11282330be6) (w 0x13b41f683810676 0xcf42ac817700ce 0x1a34165839f0706 0x193c27284830952)))) (q (q (q (w 0x8e2ce84d90b3a 0xbec329823d0955 0x17c05d837c8507 0xa0c0ac844301ba) (w 0xb2c18a830b0572 0x1674273802309be 0x1a2426c4283831e 0xa0c336859d09ca)) (q (w 0x167425d859d09a2 0xbec0ac84428507 0xc542ad821d045a 0x1394115858c8677) (w 0x167427382cb0676 0xa0c0118067031e 0xbda141c59d09a2 0x8d42c6433b8556))) (q (q (w 0x156c10e85628c9f 0xc6c27784bb00ce 0x16740c784e709ca 0x91e123833a831f) (w 0x63c19dc59d09b1 0x193a0c7c2830046 0x7d42a245638596 0x33c25d84950482)) (q (w 0xc2c15d82b90956 0xc6c2ce826109be 0x4c1a580328483 0xcf41bb8559022e) (w 0x3b409683830702 0x8340bd81bd0532 0xd40ea81a704f2 0x1142558249008e)))))))) (q (q (q (q (q (q (q (w 0xaec15c8443019e 0xc2c13184df0ac6 0x2241658261061a 0x90403381dd0636) (w 0xa0c092818f0b3a 0x12c2009c33b0046 0x50a011c24d047a 0xaac0d240cf82a6)) (q (w 0x5ee0ec81258552 0x82a0c7c2b90955 0x108a0dec2db03fe 0x4c21781d585a6) (w 0x81c32a81848417 0x6f616d81bd0416 0x6f60de868709c5 0x6f60de868b09b9))) (q (q (w 0xbb41f9838501b9 0x81416d420d8456 0x6f60de820b0483 0x6f4105c5a709cd) (w 0x9a429982f6837b 0xdb41cc4249843a 0x1bc0f681790312 0x734124855b03be)) (q (w 0xc2c18682b104ae 0xeec19e83cf066a 0x168c1bd83830702 0x77a0e6c2cb025a) (w 0xe142a9812d0c0e 0x8ac17683f307da 0x10b434484210493 0x4c16382cb084a)))) (q (q (q (w 0x4c21342838ae6 0x1072141c2830ae6 0x92424b433b8026 0xb1c165848f0916) (w 0x185c141833b0a02 0x6f430b82830922 0xa0e04c81da8493 0xb6c19dc20708c5)) (q (w 0x8742a3434b8832 0xb6c10384928a67 0x156618b82d68a8b 0xf52124c1bd0492) (w 0xa6413482c5023a 0x103c254854303c2 0xa3c06f4543814a 0xb2c08e82b50746))) (q (q (w 0xa6416280ed0592 0x87c11482690c62 0x103c24184a9043a 0x5b40b380a50bf6) (w 0x39c01780a281bf 0x9fc14c82f305ea 0x37c0ef817704f6 0x150c02a806f00ba)) (q (w 0x59c2fd816d015e 0xcf41bb83350722 0xdec1c1838109da 0xb2c106402f8886) (w 0x1206fc4e5058e 0x189c24a421f80e2 0x8a412483268453 0x9a6133824909b2))))) (q (q (q (q (w 0x37c1f0863b005d 0xbfc16582690976 0x9240de847309b2 0x3240238564805f) (w 0x294112833306ce 0x59c2f982ed0b6e 0x4b4276839107da 0x10ac24184a90b46)) (q (w 0xb1c165837f0026 0x19ec25d80df81da 0xbc268831309ca 0x137c23981bd09b2) (w 0x19ec272402f8492 0x732114c22904d3 0x13920e6c4c701da 0x8a425d81cd041a))) (q (q (w 0x9a20e6c2c70596 0x8360e684d109de 0x91c130818f0615 0x63e0e684d109be) (w 0x12ec0c780df09c9 0x136426f81cd041a 0x92423981bd005e 0x35c0658044805f)) (q (w 0x92418a82688197 0x125206bc1bd005e 0x35c25d40df8a62 0xa42b240d78492) (w 0x35c12484d88053 0x24c02a855481af 0x10ac16386410052 0xe920c7c2490026)))) (q (q (q (w 0x62408281ed04b2 0xe641cd836d0652 0x45c08981af02f2 0x9fc13d80e70532) (w 0x1c20784830952 0xeec1a9855303be 0x1741f383f307da 0x19040bf855505da)) (q (w 0x924263822b058e 0x924268818f0412 0xc5427280d703ba 0x92401781bd0636) (w 0x110c03685548313 0x10ac163818901a2 0xc5427280d70026 0xbc0de831b09a2))) (q (q (w 0x137c12484d90492 0x53409040d78492 0x48601781bd01ae 0xbba0c4c2490b4d) (w 0x12ec22184ed046a 0x15403c80710266 0xa404980ed0546 0x10ac16382cb0c82)) (q (w 0x92409084e50026 0x4c06f842a8053 0x110a014c0290492 0x4ce11a80718296) (w 0x4cc2bd806d00e1 0x139416380290546 0xbc06b81710242 0xaec06540298492)))))) (q (q (q (q (q (w 0xbc0c484e70052 0x35c00982490856 0x9b2009c24909be 0x17ec1d14029843a) (w 0xd601a80a2805f 0x1c6151855d01b9 0x118206bc06d0581 0x10ea090c0130cb6)) (q (w 0x12ca099c44705a6 0x37a0c4c4bf05a6 0x8ea06fc4c70bde 0x59c029812700de) (w 0xdec1c680dd026a 0xeec1ca85fb01da 0x12a4029c1ef0786 0x131c12e840f0906))) (q (q (w 0x134423984e70976 0xc94290418f88ba 0x134406f84e5031e 0x35c25d40df89ce) (w 0x7f424a418f88ba 0x37c0c7c443031e 0x139c263825d08e6 0xfb431240df89a2)) (q (w 0xaf41c5812d09da 0x59c0b6815f018e 0xc1a0d7c0ed0b72 0x13ac27c80dd0be6) (w 0xb7c00381af071e 0x54c07d84e5000a 0x117420784830952 0x131c12e80df031e)))) (q (q (q (w 0x37e268847309ce 0x81c24685ef0915 0xa0c067418f83fe 0xe320dec4c9035f) (w 0x14c25e41cd8682 0x9742428411095a 0x63c0de81af00a7 0x1134103846303fe)) (q (w 0x1264103848f040e 0x97406b418f840e 0x81c246843701af 0x7fc103848b035f) (w 0x81c24c8207091e 0x6f60c7820708c6 0x2fc0f6c22d0c39 0x114c218825d041b))) (q (q (w 0x115c224846108aa 0x37c0ff818f037a 0x5442b0849681bf 0x1541e5813b09f2) (w 0x2fc11682c104da 0x1234245843704ba 0x81c24c81ff040e 0x118c1038621091e)) (q (w 0x1dc002418f840e 0x8260ee8208837b 0x13fa114c62101bd 0x9740a884e50c32) (w 0x12ec03d813b098e 0x110c05f84e70412 0x63c26884730452 0x9740f6423b81be))))) (q (q (q (q (w 0x2fc11d85290a62 0x11cc27382290886 0x37e06f818f09a2 0xbea01bc0370145) (w 0x1a409640a3864a 0x63e076865c80d3 0x175a0f6c1c106f1 0x1b4335422982be)) (q (w 0x1a619780688477 0x2c605880bd0579 0x1322124c22d0b15 0x6f409d425984ba) (w 0x24428941bd82a2 0x9a605f816c8123 0x11ea0f9c01f03e5 0x3920bac1750c56))) (q (q (w 0x48e0a080e58246 0x1444275855701b9 0x54c0914283871e 0x59c141838c851f) (w 0x9741de81ee8507 0xa3e06f828e856b 0xaee26381ff0965 0x9b4104825d0a51)) (q (w 0x8b403683eb0796 0x6be0d78443017e 0x82626f81ff0971 0x6be06f828f035e) (w 0x6bc27382070931 0x7742f78052835f 0x82426f8207091a 0x18ec166855480a7)))) (q (q (q (w 0x14c271420980da 0x37c22d80df035e 0x11ca029c0df099e 0x1392029c0530676) (w 0x37c26f41af8bde 0x13142f784e0851f 0x81c0ff848b0122 0x14e02980df051e)) (q (w 0x138c02980df099d 0x1dc09e405381be 0x2462f481ae80ef 0xba06fc06d0bc5) (w 0x16e42b0822f0442 0x16fc22a402f8452 0x8a605f8548835f 0x2c62dc80b102d9))) (q (q (w 0x166034812900b1 0xe2c06e40698162 0xad406384eb0a0e 0x120c254816702da) (w 0x1c0e684c7081e 0x137c32084c704ba 0x6e40b340b188ba 0xe1403440c781da)) (q (w 0x86c0ed4069872a 0x4e407181450373 0x131a0a2c1bd02a2 0x83422140918122) (w 0x131c12e84bb0122 0x68408785688123 0x3ec002801b03d2 0x54409e862101fa))))))) (q (q (q (q (q (q (w 0x2c4048807b0276 0x6e239805309be 0x1342048c1d90349 0x6e02982db0036) (w 0x12058c5150289 0x6c273410f80f2 0xfac1c7816c8037 0x8b40a2c06d017e)) (q (w 0x14c16d801a8343 0xe9408382a48037 0xacc1b9805386e2 0x1bc093838b056e) (w 0x31c1e084a7071e 0x147428d40c782ce 0x6f60798534820f 0x4b209bc0f5026d))) (q (q (w 0xe920e6c32f0716 0x33a106c38b0be6 0x96c063421b8132 0x106c20f812d0aae) (w 0x13ac1c685110802 0xa3e0768167071e 0x35e20a80d70845 0x102147c01b051d)) (q (w 0xe041bb8111054a 0x57c283838b01ba 0xf1a15ac0ed02ba 0x44c152812d053a) (w 0xe3c109837309d6 0x3b415a85fb071a 0x69401a80448427 0x43408480af038e)))) (q (q (q (w 0x1bc04180050a92 0x107c0958213000e 0x50408184010836 0x2642a7809d012a) (w 0x183c11440078286 0x35a003c007082a 0x6c147800702a6 0xe441ae8570800f)) (q (w 0x3140338169006b 0x19c01a860a8107 0x5cc2b54007800e 0x13ac279839f0aae) (w 0x59c1c6838f0a22 0xd604e82e700ce 0xe3c27580ed0acd 0xf94086c16901af))) (q (q (w 0x6c0038425006a 0xbf409284cc806b 0x49603383eb043a 0x7820b9c355073d) (w 0x174c32482fd043a 0x141c0b98383067a 0x4941c7816d0182 0x19c204847d0942)) (q (w 0x4960a180990282 0xcc41b18031013d 0x3ac0788129071e 0xf9432b856d02da) (w 0x57c0338125087a 0xd40a1809502ba 0xc600d8007084a 0xf94076837d0269))))) (q (q (q (q (w 0xc4212806702a6 0x14a003c01b000e 0xa0c2fb812704b6 0x129c15982b70782) (w 0x126c23c840701da 0x182c1c784eb06e6 0x6c0038421096a 0x14bc085849c8063)) (q (w 0x10417e804704a2 0xa9408880630532 0x101c07685490396 0xdcc04e80c50936) (w 0x40c25a860b071e 0x153c0a181410132 0x1084018815f02ba 0x1522018c0070036))) (q (q (w 0x10602f8035818a 0xc421c84b50842 0x195a018c0070036 0x54c21c805381da) (w 0x1c00d84210062 0x10b42f78422800f 0x20c04ac4250063 0x157a04ec01b000e)) (q (w 0x13ac27c85670772 0x134c0b3838f099a 0x1c04e801b012a 0x25600d8094813b) (w 0x19c264825d07c5 0x27e00380950bb2 0x15842db85f30c01 0x14f427680c107da)))) (q (q (q (w 0x49616f80670ace 0x9540978225078d 0xfb42b0417389d6 0x17d41d184ed044a) (w 0xa6c0b9838f074e 0x17d20e3c0670542 0xfcc1ca8385074e 0x3a407781c70abe)) (q (w 0x11f425080e9824a 0x27c04a84d30812 0x1c04e815f02ba 0x13e42f98172812b) (w 0xe2c02b8346813b 0x17dc07580f10006 0xa240d883a9074a 0x13e4182855f0ac2))) (q (q (w 0xe3c12d851109d6 0x101c2d883bf071a 0xe16f849b08f2 0x13e404fc5f30bf9) (w 0x17dc28383a7071e 0x18c16840eb85be 0xbc283828b0116 0xe441f685fb0abe)) (q (w 0xdec1c184ed06be 0x126c23c840701d6 0xc25e82df018a 0x3b421084b5097a) (w 0xe00d8007012a 0x119a003c3d308d5 0xbf2017c2ab0c96 0xf742b340958556)))))) (q (q (q (q (q (w 0x6c234841900ce 0xbc17e40eb8006 0x8740a9846f0b4a 0x11b4075822d0866) (w 0xbe076800308d2 0xfac1fc82df000d 0x11aa003c0670456 0x11940b040eb8b9e)) (q (w 0xfac1ad808f080a 0x3aa078c41900ce 0x29430140eb823a 0x3ac078412584be) (w 0x106403383eb07f2 0xf2c16f8007024a 0x11b423a822b07d6 0xbc00d841900ce))) (q (q (w 0x144a001c00308d2 0x105c003c1510ce2 0x1152017c01b0006 0x6c31640eb84ba) (w 0x184339845481e3 0x115c07881530862 0x22a017c02f0006 0xfac1c740f180c2)) (q (w 0x58631b816a824b 0xbc0a88527005d 0x2561288094805f 0x18120b5c15b0a4d) (w 0x6ba075c45f01d6 0x105c07583c90776 0x19bc09d40eb8036 0x6c01841af829e)))) (q (q (q (w 0x143409d4031805e 0xfcc1ca860a8363 0xc411582df05da 0xc617f816503ba) (w 0x1744062825904d9 0x1114030822d0ae2 0xc400d842d035e 0x774001802f01d6)) (q (w 0x1112018c2ff02ca 0xf3c13840eb835e 0xf9411a85ba838f 0xb7c293814f087a) (w 0x6c212802f09a6 0x774001803108ae 0x10b2017c2ff02ca 0x8941764031800e))) (q (q (w 0x966321813c8427 0x124a12dc31d0add 0xa0e26f825f8b5a 0x24a12cc0f304b1) (w 0x33407c8289802e 0xd5a066c0fd01f6 0x3e616f806907e6 0x59c0b6815f06c9)) (q (w 0x13ec1ab40fd8b72 0x3842e2428b8a12 0x11040a781390276 0x97e12f802e851f) (w 0x3a60ae815f01d1 0x14f41c780ef02e5 0x74416240ef82da 0xe9c012839682e7))))) (q (q (q (q (w 0x16b420e42a58182 0xb060178241056f 0x147a164c4f90c49 0x83409642cb8542) (w 0xe3a106c4eb09f2 0xf12168c1670592 0x10fc0a7813b01f6 0x198c0c242ef88b2)) (q (w 0xbbc179c2db0b5a 0xb7c14582ff03ba 0xbbe160825f005e 0xbcc23f840b01d1) (w 0x19d2179c2ff03ba 0xa6413e847f0816 0x157c112812901ce 0x9541cf85670b6e))) (q (q (w 0xacc1c784eb09f2 0x19c17983f502ce 0xb7c12f802f05de 0xb241fc425f8582) (w 0x97e16f825f0b5e 0x125a159c0e709f9 0x97e12f802f0b5a 0xb92160c0b30b65)) (q (w 0x127c0e081c50386 0x97c18e82d6838b 0xb2626c825f805e 0x1174215825909bd) (w 0x131a12cc2c904be 0x74416283010b32 0x1924079827c83a3 0xebc0e881a70956)))) (q (q (q (w 0xe5419a83a7066e 0x192c1f383f307de 0x57c0a786250546 0x110c254840f02ba) (w 0x137c22e82df0516 0x97c017826705a2 0x97c27282590592 0xe94197820c834f)) (q (w 0x3bc112806f00ba 0x13e42f985610b6e 0x3be16f816d071e 0xd9402580ed0a75) (w 0x103c25480f901de 0x97c01782670906 0x3be0af815d05be 0x120c20784a901d1))) (q (q (w 0x157a074c25f01de 0xfd41c784f9057e 0x3a60d380e902ce 0x3a6074825f09c9) (w 0x78a077c0b901e1 0x7b40f84015802a 0x103c0af815d0786 0x120c03484c704be)) (q (w 0x2c422e816d017a 0x10ac12f840f0952 0x13ac33540bd84be 0x117403680bd071e) (w 0x2f612f842b0162 0x87c00280370955 0xad201bc1090216 0xe3c27585ed00de))))))))) (q (q (q (q (q (q (q (q (w 0x114023850701fa 0x2640a08103006e 0x33c0698153012e 0x99c05e84430496) (w 0x12a42078483005e 0x97c21580b108ba 0x4a4097403781d2 0x2c422e404780ba)) (q (w 0x59c1c784eb0476 0xdc074825f0856 0x1be189824680bb 0x37a00fc01f03d9) (w 0x97c21540978026 0x12ac10780c68133 0x136422e85a5012a 0x110c2f4824b02a6))) (q (q (w 0xbc20784830952 0x26401b80e904be 0x15cc246403780ba 0x75401b405d898e) (w 0xb5c12083228133 0xdc169805c8163 0xa2c14740378132 0xdc07482c709c2)) (q (w 0x53c0d8813880bb 0x132407d828b0266 0x3a416982ff058e 0x3a4090805d006e) (w 0x1694255405d85fe 0x266125864b012a 0x17430f8677006d 0x7740dc861e817b)))) (q (q (q (w 0x34e2a4845c818f 0x34c06fc12104bd 0x2f403080b905fe 0x26426c4037806e) (w 0xbc12f844302a6 0xbfc090803700ba 0x6bc21d402f817a 0x1760a7836a806f)) (q (w 0xadc2c381fb0839 0x10ac17382ff02ca 0x4f204cc02f0842 0x137c03d81f9019a) (w 0x26401782410976 0x2c428c84ba81d3 0xbc17f816501d2 0xb62058c09905ce))) (q (q (w 0xc8c169820b0576 0xbfc0b280b10036 0x26604c82e7005e 0x33419140318062) (w 0x13dc0ff8519027a 0x59425e84e100f6 0xbc04c803105fe 0x6c28a81888163)) (q (w 0xbfc0b280b104b6 0x1392058c031005e 0xc405884bb0a2a 0xbc2018c02f0132) (w 0x183407240998546 0x62c17f8613028e 0x97c210842703f6 0x2c616d84170026))))) (q (q (q (q (w 0x2c2066c17b05ed 0x48400d40b18062 0x2c416d80e9840a 0x2c60b282ff0062) (w 0x12ea078c5110605 0x3f605880f9805e 0x7a2084c0b10929 0x18f4140410b80f2)) (q (w 0x13640be81e900f2 0x157c1768299043a 0x103c241806907e6 0x6c07e81f90952) (w 0x10ac00982ff02ca 0x42427282df08ba 0x1362034c0310162 0x1d42c0813382fa))) (q (q (w 0x10ac00d80690886 0x3f400982ff02ca 0x42401880b108ba 0x42605884d880d3) (w 0x137a085c1830215 0x42c09cc00501f6 0x3f4121810903f2 0x594215801b00d2)) (q (w 0xc422e801305fe 0xbc0c440318162 0x97c245406985fe 0x42612e83be81fb) (w 0x23604683df03e5 0x71a084c0130211 0x16bc25083fd018a 0x37c229410b85be)))) (q (q (q (w 0x1a603480fc81bf 0x17dc19780570bd9 0xe141d3850701fb 0x4c001415d872a) (w 0x5ee33f806882bf 0x13e42478589086d 0x6261f2816d071e 0x6260c4805d0899)) (q (w 0xfcc2af82990c65 0x42c204847d02ba 0xd3c0ba41a78026 0x173c1ff83fd02ba) (w 0x314246825d011a 0x4c08582df034e 0x124c0c582850562 0x133c08484c4811b))) (q (q (w 0x11f407e82c08213 0x16c42dc81690812 0xc141ff8395070a 0x23408482850562) (w 0xb7c0c480130216 0x1a424880310316 0x5942c3406982f6 0x125c0bd806905fe)) (q (w 0xa7c1d44069892a 0x184c067408d854e 0x33c32b8436819f 0x1c044844d01da) (w 0x33e02f8548800f 0x1e018800700d1 0x110c034c05f01a5 0x4262d6800681a7)))))) (q (q (q (q (q (w 0x10fa06fc2ff01bd 0x42e0a980ed0cae 0x4240b2832305ad 0x174c0a3417585fe) (w 0xa612b802882f7 0x594090800301bd 0x5d4084815105fe 0x11640a881748007)) (q (w 0x37c085803081bf 0xbd42a640df82ea 0xc0fd80df05aa 0xc2001c175000e) (w 0x21a001c0030cf2 0x5c29a40df8a9e 0x64c0c8804f005a 0x1362016c1fb02fa))) (q (q (w 0x542b3404f8006 0x3e600180f8802b 0x426001862509c9 0x13c00381bd01f1) (w 0x4240ae83f28217 0x12a420784830062 0xb4427241098006 0x1172084c1090006)) (q (w 0x42600181090216 0xa02090c06102c1 0x7a40ec85030a4a 0x5760be824303ea) (w 0x13c0ae82ff0145 0x594003810901f2 0x54c06940a38006 0x13c0ae84d1018a)))) (q (q (q (w 0xc4003810901f2 0x34e001810b08ba 0x34c05180690d01 0x774173810b08ba) (w 0x13c0ae84d1018a 0xc4003810901f2 0x1b409a40038006 0x16bc16f84ac800f)) (q (w 0x13e17182128063 0x21a034c2330cf9 0x185418640a38112 0x10f4221831701a7) (w 0xdc316814f088e 0x13e415186610ca2 0x5b41c6838f0776 0xde31c802f0112))) (q (q (w 0x3e601c811d02e5 0xca084c2970ba5 0x42e08a81130022 0xcc1a483ad01f1) (w 0x44c16280110356 0xfbc1a98335022a 0x46c08e82a307e6 0xdcc1eb80f88023)) (q (w 0xcac1a683ab0216 0x51a07cc11b0752 0x426309830b0212 0x111c1f28443062e) (w 0xbc0448679029e 0x4da01bc0370172 0x6e40a1407d80fa 0x2741c7410b829e))))) (q (q (q (q (w 0x19c060800d02da 0x177208ac3610466 0xbc1ea4137814a 0xc5c13081da8287) (w 0x57601b845d03ba 0x28a0b0c03708a9 0x21a051c30d04c6 0x22a0b9c30d04c6)) (q (w 0x6e40a34175814a 0x131c2e1848c8313 0x29e05381368323 0xa8c00885f301f1) (w 0x103c25481150286 0x8cc11282670906 0x6440538361046a 0x15640ae801300ce))) (q (q (w 0x72c1ba85668023 0x5d41ea40f981da 0x5842ec84c0822b 0x3042f341378022) (w 0xbc2a480f90166 0x1940ce414380ce 0x13e430483b3009e 0x147c1c782a10536)) (q (w 0x314225844f0c16 0x44032c4570456 0x166c088415d806e 0xe0c1c0833d06ee) (w 0x50c0468567069a 0x89403382a501da 0xf5408d8361046a 0x1284017808d854a)))) (q (q (q (w 0x19c053840908fa 0x5742ec81370026 0xbc26540118022 0x104c04641378022) (w 0x4c0538487095e 0x4401b846100ce 0x422008c137005e 0x15d40b940378622)) (q (w 0x364305408d89a6 0x6bc22280d981de 0x1394017808d0022 0x4422f80890022) (w 0xc3412b85dc811b 0x4de0ad864c8213 0x8fc0a1c2930349 0xc2c2d0865305f2))) (q (q (w 0x50c17c415d82b6 0xbec10a81438ca6 0x114422c41618616 0xc44130824b05ee) (w 0x5d62d5844c82e7 0x16441fb806f08b1 0x31c188826108b6 0x14cc136406f811a)) (q (w 0x95c0b68393079e 0x115c0628311061a 0x64604680c700de 0x64421881070c15) (w 0xc3412b806f08ae 0x117404680c70622 0x1322037c08d018e 0xc440b0408d8022))))))) (q (q (q (q (q (q (w 0xa6014830c818f 0x422083c01109c9 0xbc04680130aea 0x1bc083801100ce) (w 0x341c585e08213 0x58c2fd8387071e 0x12b4208802f07aa 0xa420c8c011090a)) (q (w 0xb3c09384f1053a 0xe7c2d481ad059a 0xe5427584f3008e 0x46c006816d071e) (w 0x10440848191023a 0x4c0538485095a 0x1bc033808d0022 0x8040eb8278808f))) (q (q (w 0xef41f5821d092e 0xf5408c804503de 0x15d4186825704c6 0x2bc06080c509a6) (w 0xbc2568411008e 0x440838013014e 0x11e0378067011a 0x161403780670115)) (q (w 0x134418980a280df 0x1be03780c5008e 0x1bc0238089006d 0x1be32484b0808f) (w 0xe0c012835f0229 0x3e42b385790236 0x11c257841301da 0x1372012c067005e)))) (q (q (q (w 0x4fc071800500fa 0x5440a0861f0142 0x143c274408d89d2 0x286023802f0022) (w 0x28e023802f09cd 0xbf2053c15305f1 0x44274815b011a 0x1912046c02f008e)) (q (w 0x54c17e821d07d6 0x15d4046846100ce 0x4402384e9014e 0x1ba046c0a3005e) (w 0x1be17d8653047e 0x23400884e902a6 0x29e023802f088e 0x23405382f501bd))) (q (q (w 0x111c00884e90112 0xcfa046c047005e 0x11c27482f7043a 0x234030802f0022) (w 0x4406c8574814f 0x4604680a3005e 0x4405382990049 0x11c04680a108c2)) (q (w 0x53c2214011805e 0x77408540258cf2 0x236151851e808f 0x10f41f280a18456) (w 0x3ac01280470ab2 0x11e0088166804b 0x13ac27980150139 0xd841198047071e))))) (q (q (q (q (w 0x12a4241840f002b 0x5d204ec45d00ce 0x35c02340a3862e 0x11e012809d0146) (w 0x11f425084090029 0x11c03285d900ce 0x170c24b4015804a 0x20c269404789ca)) (q (w 0x9400a845f008e 0xb5c22140158022 0x9600a8313026e 0x56c03e83110271) (w 0x540ae831109b2 0x194c10a8252808f 0x540ee815105f6 0x9402384430622))) (q (q (w 0x5cc22e4025802a 0x11e0128431002a 0x9421885470029 0x5a41c983cf0052) (w 0x440238457018a 0xc4422e4029804a 0x9600a80250052 0x54014c15302c1)) (q (w 0x11c01b8442808f 0x1342023c0150112 0x11c18883130106 0x560088015004a) (w 0x5405c80110241 0x961de80d2802b 0x1182023c0610c21 0x16b424c4061821a)))) (q (q (q (w 0x19600a802f09ce 0x19426a80c50141 0x111a03ec015005e 0x1f4274816b01de) (w 0x440b4839106ba 0xbc03284d5018a 0x13540628061002a 0x54017801100ca)) (q (w 0x5618b85de8023 0xe9409780570399 0xbac17882cd045e 0x13e409780630be6) (w 0xe3c16682e309d6 0x15e151860b0742 0x1861d282e30bf9 0xaba014c3110051))) (q (q (w 0x54406340638376 0x3840f3813c80cb 0x67c0d182ac80fb 0x2760ff85408107) (w 0x10ba050c3110035 0x28e00184bf0022 0x262053c2ab0121 0x8d41ed855307da)) (q (w 0x31e0a784328183 0x6a069c15f08ed 0xf3428540d78c2e 0x7ec100862281b3) (w 0xc7418880d281bf 0x34c0fd846281c7 0x692069c26705fe 0x8c404c40eb8b26)))))) (q (q (q (q (q (w 0x1a402783a48133 0x3c41f340ef8be6 0x692078c2df0ac2 0x93c0a985a5012a) (w 0x152c00d409583b2 0xc3207cc31f063a 0x2fc04641078632 0x3940c4408d8462)) (q (w 0x10a4079813d00f6 0x1ee23884d70022 0x138402e808d0881 0x2360a4847080bb) (w 0xc238405d80ba 0x1f407f410989c6 0xc27183110a82 0x17602e815708e2))) (q (q (w 0x17425c814900f5 0x10a4008808c80bb 0x1ee02e84cf040a 0xc8427180bd08e1) (w 0x1ec16c407d862e 0x1ee02e84cf00fa 0x12e431f80150211 0x149c02e84cf00f6)) (q (w 0x154c06c401589be 0x133c2cf80bb045a 0x99c0e4405d898a 0x1f607e809e80f7) (w 0x15a2046c2550b2d 0xbea04fc07501ca 0x11c205ec14d063e 0x5422d80bd006a)))) (q (q (q (w 0x27c214805509be 0x2ec118808c81b3 0x11c4316814b0882 0x1294240840d00ae) (w 0x138404f842900aa 0x23600a845b01b2 0x17aa04fc31f0141 0x138c262826b0aa6)) (q (w 0x11c418f84e10632 0x23425c84290022 0x1632050c01508b6 0x1542be822b059a) (w 0x27c27084b90456 0x5422d801304ce 0x11c204fc08d0142 0x2f406b40a1817a))) (q (q (w 0x99c00a845b0026 0xfac01284e2817b 0x138411584c50bde 0x15422d8013017a) (w 0x27c00a808d0972 0x542ec845a804b 0x23425c80250852 0x2f42a384e0817b)) (q (w 0x23404f80250102 0x137a012c4df002a 0xa4c04840818a8a 0x137c00180a0811b) (w 0x6dc04682f68123 0x24427183110bb6 0x9626f802503d2 0x12e4046c0110141))))) (q (q (q (q (w 0x137c0408429004a 0x2040468428804b 0x173425c408d89be 0x9626f8025011a) (w 0x12e40c6802d0925 0x5422d84df0bb2 0x9427080810852 0x1794249402589ae)) (q (w 0x116c2ec84b909be 0x93c220408d802a 0xaa426b40918972 0x44238815905f2) (w 0x8fc12884b9034a 0x2342708025049e 0x17408384e2813f 0x137c1e5826d04ae))) (q (q (w 0x99c00883eb08e2 0x116c02f8025043a 0x27c22080bb002a 0xb6406f849280bb) (w 0x93411e81a509be 0x138404f805d0972 0x24202ec025011a 0x5422d805f00ce)) (q (w 0x11040a58122811b 0x9541ad808b0176 0x116c26f831f09c2 0x174012821d002a) (w 0x87428584c48123 0x7a04fc4e3004a 0x131412e862b01e2 0xf3c04f80c3016a)))) (q (q (q (w 0x15841f383f10776 0x138426f831909c6 0x116c0098091011a 0x174012821d002a) (w 0xbb417183a4803f 0xbc407e82a10536 0xc4427584f909c2 0xc30584e3071e)) (q (w 0x116c2528481081a 0x174012821d002a 0x5600f847109be 0x5600a80810851) (w 0x5600a8283099d 0x5200fc0790301 0xae400a4025850a 0x1e607d801480bb))) (q (q (w 0x52040c5650029 0x99400a408d8b32 0x27e30680148123 0x52050c6410029) (w 0xb7c03e4015830a 0x7e0dd801e80fb 0x11205ec2950ba5 0x5c408f80a900a2)) (q (w 0x159c212404582de 0x2a62f2848e80a3 0xaa42a640c38aea 0xc30d80a881af) (w 0x97c2ba40a98186 0x2a425a82d7073a 0xd0a054c01309a6 0xce01380330692)))))))) (q (q (q (q (q (q (q (w 0x76a054c0a909a1 0x15dc26940c38346 0x19426a40d989a2 0x2a422b800309a2) (w 0x19606c846d09a6 0xb6c054c0f30a45 0x37e0a4846c81b3 0x1332072c0d90999)) (q (w 0x4406f40f18a2e 0x37e07880e5096a 0x1094072c573091d 0x8d417840df81be) (w 0x154c159805081e3 0x157c1f983ed070a 0x19c00882d70b92 0x109424781fb096a))) (q (q (w 0x133403282a309a2 0x14416d84d080a3 0x1342028c4d101ca 0x146028845701be) (w 0x19600a865505b5 0x11dc23980d305b5 0x29c2a640d380a2 0xa4c13d40a781ae)) (q (w 0x62c06fc0250122 0x28426e80a70306 0x13a4009801b0146 0x15a053c0d30006) (w 0x29c2438413095e 0x144009801b085e 0x126a00dc0d30006 0xc4400d40578022)))) (q (q (q (w 0xc232401b863e 0x12a418b8321095e 0x39618c82dc81a7 0x127c028822b0671) (w 0x6fc0ff82050936 0xc207dc1c30382 0xc641e484af0a22 0x4411584650b6a)) (q (w 0x3fe069805105ce 0x41e257831908c9 0xfec1388031018a 0x1441dd85050792) (w 0xc74053403181a6 0x29e30b857705ae 0x3ee00980fb05b5 0x3ee07d80a70959))) (q (q (w 0x7aa084c20100a1 0x70c0e0849f0062 0x107c16b80d30036 0x14200dc01301f6) (w 0xc5c028403183ea 0x3ee18e805081a7 0x14206ac0d500a1 0xc6c028410b83ee)) (q (w 0x4561908050821b 0x14208cc31300a1 0x914028411d840a 0x48e0e980508243) (w 0x142097c27500a1 0x9dc028413783ae 0x4f610180508273 0xc9a028c0db00a1))))) (q (q (q (q (w 0xb9c05340db84ce 0x4fe18c8090814f 0x15a0adc5770951 0x15cc2a0841f03f6) (w 0x11942548003095e 0xb6202bc48902b6 0x15cc20f415b823a 0xec06c84a282bb)) (q (w 0x6640cb803f007a 0x12a400d844f0336 0x440e281068037 0x126c1638573083e) (w 0x57201dc2d70036 0x12b416b803b01fe 0x122400d849b00ae 0xc7c071401b8952))) (q (q (w 0xf632c84ba8077 0xe9201fc01b0579 0x6c1a840578036 0x38e00d833281b3) (w 0x8e207fc01b0655 0x6c1b241078036 0x57e00d84f082bb 0x1f2077c01b01dd)) (q (w 0x6c030407d8036 0x18610b84b08037 0x62a0b0c1490c91 0x2b403d41698212) (w 0x2b616b84ba80f7 0x31a0b5c14d08ed 0x63c07740c78292 0x43c25d40ef89f2)))) (q (q (q (w 0x17bc26d410f8bde 0x5d606982d882e7 0x42416a411d823a 0x23612e808c8303) (w 0xb2a0bac10b02e9 0x3f42f9801b045e 0x184c02185828307 0x17cc02b4043810e)) (q (w 0x15e11b822700b2 0xc3a022c1490089 0x86403d405980ba 0x4f4028809280f7) (w 0xb6c0fd844c80a3 0x16f4224801108a6 0x105c2b9844c810f 0x17bc2964087810e))) (q (q (w 0x21c230800305ae 0x7ec22984550212 0xba2043c44d05b6 0xa4c01240938456) (w 0x6d401940918122 0xce08881130012 0x4d41c083770519 0x9c000800b0012)) (q (w 0xd1407680d906de 0x5b405b801d007e 0xca000c5fb0c16 0x106a004c0ed06ee) (w 0x57c23c84830cce 0x1544110822f0456 0x1540058129024e 0xe042f9866b025a)))))) (q (q (q (q (q (w 0x3b408d800907de 0x182c2fd816704d2 0x8400e816d015e 0xda407681010002) (w 0x442134001872a 0x7640dd81a48013 0xa8c1db400b8d06 0x2ec12e83e8803b)) (q (w 0xc237402185be 0x22432f403389ba 0x2ee0fd84e6816f 0xb6206cc0f509e9) (w 0xdc21740f581f6 0x18bc21584190006 0x15e27c8056806f 0x2625b800908dd))) (q (q (w 0xed202dc05b03c1 0x5cc26e41118456 0xc440c18444827b 0x13ac27c84370bca) (w 0x100c062860b071e 0x4421c8087086a 0x4520a4c4150866 0x37a0afc2d70bb2)) (q (w 0x10e406fc66503ca 0xb6c16b831902be 0x111c0a480d282bf 0x10540af84330006) (w 0x10da095c2d70256 0x10fc09581498ae6 0x111c00184328257 0x42c0b4801482bf)))) (q (q (q (w 0xb6a0b4c0d30212 0x23421d40df81be 0x37c21c809307ce 0x5a4151844705be) (w 0x5ce21f82db05ae 0x10cc00881490829 0x52616b81730632 0xb6c0a480a90871)) (q (w 0x4ae0958087087e 0x111418f831102bd 0x31a095c2d70256 0x8ac17840c782ca) (w 0x57407e803e8293 0x5060a68140807f 0x1262095c12b0885 0x172c095415f8ae6))) (q (q (w 0x55609581550cde 0x154c02385f1097d 0x13a404c83ed0932 0x55427382d7063e) (w 0x5ce2f8849882ab 0x11dc04480a309ce 0x5cc051415582aa 0x11dc2e4804482e7)) (q (w 0x139c044815502e6 0x1140af842e808b 0x354095404589ce 0x18631a806081ab) (w 0x15d4134822d0249 0x1b417384e70076 0xee0228461097e 0xec329806105f5))))) (q (q (q (q (w 0x18d4011403b89ba 0x35c24c406185f6 0x33c21740238046 0x15d405f802301f2) (w 0x137401d806107a2 0x114230801305ce 0x13ac02b402389ce 0x15e2b980648077)) (q (w 0x118425f82090b91 0x15c0514061808a 0x8c27484e700c2 0x139c16b84e701be) (w 0x1404217402389ba 0x1184036805f097e 0xe1433584e7008a 0x11423082f107e6))) (q (q (w 0x42416d40578546 0xec1c7826900c3 0x11423084870826 0x172416c406d8932) (w 0x12fc085806d019f 0x139c02b8231046a 0x1b60af84e680af 0x10bc02f822901e9)) (q (w 0x11423084e900da 0x2ec24c40f589ce 0x59407a80e90146 0x13a40b584e7008a) (w 0xbe2011c02300ae 0x11dc0ac83d100de 0x176406f84be80af 0x114230842f09ba)))) (q (q (q (w 0x33c084849880df 0x15c274815f00de 0x15e27380230256 0x3f42f986470035) (w 0x182c1c784eb09f2 0x4404a84be8037 0x6cc083406f885e 0xddc1f6811705e2)) (q (w 0xe0427682e305c2 0x76151812d003a 0x72c059811b007d 0xd4c0b3816d074e) (w 0xbac1f98395070a 0xa8c00d801d059a 0x3b426e806f09d2 0x15c036842f0022))) (q (q (w 0x121c20980230256 0x4aa00ec04508c2 0x3ec0ad402380be 0x7a403a812a807f) (w 0x1242022c21d0462 0x122a02bc0df0be2 0x1b616d81ff040e 0x1b40ee80650921)) (q (w 0x4f426140658ae6 0x1be072806480db 0x37203ac07f0255 0x21c22e407f8a7e) (w 0xbc400083f2812b 0x14da000c2a30456 0x2940ae804d0096 0x5b416685d48097))))))) (q (q (q (q (q (q (w 0x13ac077404d80fe 0x32401c816280ff 0x38c11583670712 0xbc4034804f01e2) (w 0x294151802f0be6 0x1fc1c7816702da 0x12a01cc4010836 0x72c185811b0562)) (q (w 0x59c1c28353000e 0xe4069838f07e6 0x4026842b00fe 0xbc00e82a301da) (w 0x1e216841b0802 0x72017c1530255 0x8fc09540398006 0x13e2e084c28097))) (q (q (w 0x1252034c0d90141 0x1c203fc49101be 0x189c26c407185be 0x252051c05700fe) (w 0x3cc1bd83e700fa 0xb7c2078483011a 0x2bc144407d8a6a 0x1e41378005021e)) (q (w 0x14441e785cf0586 0x1142af83e707e2 0xb7c03e842b03fa 0xa6429a80a309ca) (w 0x5f4263825d0a9a 0x7402b807f09b2 0xac0998194808b 0x1fc0188081026e)))) (q (q (q (w 0x282015c04500ae 0x5f429a8195002e 0x114018805709b2 0x8c09a407d80fe) (w 0xfcc32483850296 0x25427282df05d6 0x6f406b80e70532 0x12ac26c85350a9a)) (q (w 0x10ac0ec807d0246 0x1fc00e80450056 0x8e01c805708e6 0x974009834106f5) (w 0x2d41ec82e48057 0x22c2d481ad030e 0xd641d8809f011e 0x3b409882cd011a))) (q (q (w 0xc7c242841100ce 0xac00e825d05ae 0x7416b831f0992 0x11608a81808057) (w 0xae02285d90055 0xac02bc069010d 0x17bc2bb842c8057 0x19400e802b0846)) (q (w 0x2341f3402b808a 0x12f416f82a30abe 0x11401584b30aee 0x15a015c023003a) (w 0x742f78475014e 0xe4235802308d2 0x17fa015c0610056 0x15e13e827b00f2))))) (q (q (q (q (w 0x1392030c5950abd 0xa6401e80610282 0x140a01ec27f01ce 0x25c272812b0436) (w 0x131c028825d0bde 0x14405e803c80a3 0x9fc04a80170032 0x1e4002817f01b2)) (q (w 0x12ec01c8473003a 0x2440c3802b0046 0xa8c030402b80ae 0xf60a5812a8073) (w 0x8c015818b0029 0xb7c15185c6802b 0x15dc26d84c3096e 0x1244011801d008a))) (q (q (w 0x540194023802a 0x5401184268057 0x1362011c02b00ca 0x44a00ac023002a) (w 0xca414f81050c52 0x6a40bc839901fe 0x88c04a805500d6 0x77c0f0805b04e6)) (q (w 0xd4c2a983cf0492 0x2641f983ed07e2 0x12da011c22b017e 0xae17382ff00da) (w 0xce26c854b0065 0x122a028c2ff0029 0xe3c30584210ae6 0x6c0d7845280b7)))) (q (q (q (w 0x11e420385730842 0x16c27c80990256 0x19a4056401b8916 0xe3a00dc0510036) (w 0xb5a01dc2690076 0x6e028801b0a56 0x4aa028c30b0039 0x6c25d405b829e)) (q (w 0x19e0de849480c3 0x10c02c807b0421 0x2ac06d4043802a 0x7c00580eb052a) (w 0x140c0ee80430a62 0x153429a80f70032 0x7e00a8067092a 0x17409c812f0611))) (q (q (w 0xc400581950d06 0x6400f854d02fa 0x5403380f7002e 0x14d407084950a6a) (w 0x125a005c1d9092a 0x5600880610d0a 0x125c2f280350ae9 0x5402a801100c2)) (q (w 0x9ca00ac00309ca 0xf3c2c78117039e 0x3414383bb06e6 0x18c1c6838f0726) (w 0x31430586570532 0x15d407384c904f6 0xb42f28535030e 0x4403080890026)))))) (q (q (w 0x87400184e5090a 0x125a006c497002a 0x44030800d02fa 0xd4069400d89b6) (w 0xc00e805505b2 0x4c01a810a8027 0x4e02a801100c2 0x4c00ac00b09b1)) (q (w 0x72009c01100c2 0xd400a801782ea 0x66001801100c2 0x4840f480310929) (w 0xc0088061002e 0x6402f812b0026 0x27 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,563003285440045109),(1,1040449),(3,9297843607026581020696),(4,125358554218648),(5,16644874453),(6,1134975280180797465),(8,5704785945),(9,882758307885260825),(10,2031829),(11,136903492878432),(13,136903425425473),(14,2080894),(16,4686035998007800078361),(17,309514329482587034564302184454),(18,1949894),(19,1188963496839159812),(20,140204713123997),(21,1026937271796867169),(23,16980090908),(25,1139536064815825084),(27,16979787800),(28,572025875709853716),(29,37782510828580774453944326),(30,12953559068),(31,139104932274272),(32,436884901539848217),(34,136902688120928),(35,1531292598487195673),(37,139103053766684),(38,563009331411722272),(39,188031790211169),(40,17181819006),(41,35737684910105),(43,1933541),(45,12685058076),(48,14227767361),(50,17047691417),(55,136902688120985),(56,69827377406002),(58,117110136283164),(59,99516809420933),(60,163),(65,15906668763),(67,16711581748),(73,14020088513050138386517),(76,208915598680093),(77,119857371897885),(78,1148557009912242329),(83,16980582453),(84,125908645748917),(88,136897721016344),(91,1026937266829991957),(96,563003285439750169),(97,1925332),(99,106115557138460),(101,106114550341785),(102,1153060608197492949),(106,106113677393948),(134,141304358510688),(136,563009333559468100),(138,141303955857504),(140,141304359002208),(142,140204443902048),(149,1277980),(159,1157562009136971969),(161,1153060608868565180),(162,3579082728198977789981),(164,1711436585126076501),(176,130307900055733),(180,1157562008801583200),(186,140204444393568),(189,1917082),(208,436895897461628957),(210,15705260236),(220,1736859),(366,140754200109209),(406,14499438098204019703812),(421,136902083084312),(425,3547437),(436,3547433),(477,3383639),(630,3449141),(635,140754200207513),(636,3416445),(640,16711852185),(659,1540277),(668,563017030878658572),(675,140754468700317),(681,3449173),(691,1387155418031357977),(703,140754468642973),(748,563003285439946777),(754,140754200207561),(760,16711852233),(764,1148554808472903833),(786,25502408829),(791,16980123800),(793,129757741785301),(809,140754468577468),(818,16711852231)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2376025,get4 s2376025 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2376025 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (w 0x31400cc2a30099 0x5f424a40138026 0x4c008806109b2 0x74008806102ea) (w 0x32009c00d0006 0x3600980c50032 0x332009c0410255 0x440308013049e)) (q (w 0xc440054019801a 0x3400880610032 0x2e26c8003003a 0x93c00583110a8d) (w 0x3400880610026 0x4aa005c003003a 0x2c08c80530afe 0x74006801100c2))) (q (q (w 0x13dc01b800b8006 0x2c058801d0622 0x2c4014801c801b 0x68409540118016) (w 0xfc006801b0022 0x2c003800b006e 0x1842f8841c800f 0x5ea003c00b000e)) (q (w 0x7fc006c0c30372 0x11a2003c00705b6 0x17e4032401180c2 0x6604e80648027) (w 0x7200dc11d00c9 0xc4400e401f8632 0x76086801c8053 0x4aa016c0730255)))) (q (q (q (w 0x54423a403181a2 0xd61a585270182 0x11bc16b816905b5 0xd6293805b006a) (w 0xd422485670695 0x52414c8056806f 0xfb416d82d702d2 0x29c23a803709da)) (q (w 0xde23780350892 0xb6c16b811102d1 0xd422480a708ea 0x9fc0bb827d0532) (w 0xd6237803701ce 0xd400885f108c5 0xd604d81468023 0x4ea01bc01108e5))) (q (q (w 0x1d409d403f80b6 0xb403a80088083 0x8a016c165007e 0xb5a011c47f0816) (w 0x40c01a403f8052 0x12dc1a9811303b2 0xa8c04c802307e6 0x1dc073803f09b6)) (q (w 0x6c0428079000a 0x1626c8003005a 0xc04c803f09b5 0x13e400b802d09b2) (w 0x2405c816d071e 0xb40b28005084e 0x1626184d90006 0x194c04181610349))))) (q (q (q (q (w 0x11bc18f815705f2 0x11c25b4009800a 0x124403784270be2 0x11bc04c83ed0aa6) (w 0x5e00484db000a 0x24c1f383bb009d 0x2426d82a305be 0x8e00f82d68013)) (q (w 0x1423784b70012 0x11bc00b80c70082 0x45416b4009800a 0x1364002846f0012) (w 0x32c08f816e800b 0x26317814d02e2 0x26004831f09b1 0x1164005801b084d))) (q (q (w 0x242378017800a 0x51422c401b89b2 0x24237822d000a 0xcc0258142805b) (w 0xc014802f00a2 0x109c00c8061005a 0x11bc00284590016 0xe26c801b0012)) (q (w 0x5c2004c01f02e1 0x6606a801d007a 0x6e001862509b5 0x5e237801709b1) (w 0xf400440198032 0x136400080370062 0xc26d85d9084e 0x600284590032)))) (q (q (q (w 0x11640058501084d 0x136400084b7000a 0x4011846e8003 0x124013400189b2) (w 0x124408085f1016e 0x3c1b4832d0686 0x14e41f981270252 0xa8c00d80710072)) (q (w 0x416f847f0816 0x1164076800309b6 0x1242000c4d9000a 0x2626c8017008a) (w 0x24237840b0075 0x116400184db0002 0xb72005c47f000a 0x179425b400f803e))) (q (q (w 0x124400784270bb2 0x136c0028459003e 0x136400580090006 0x2c009802a800b) (w 0xc26d8009000a 0x109c01084c28017 0x136c00480050016 0x626c80010006)) (q (w 0x2a400040038c66 0x1c043400185b6 0xa4c00140058022 0x199416d8025027e) (w 0x54000800505ae 0x1a 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h22 h28 h30 h44 h52 h56 h58 h64 h84 h89 h91 h92 h93 h95 h105 h107 h123 h125
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u24 := (R u56 (R u22 (R u20 Z1195 20) 22) 56)
  have u27 := (R u91 Z1341 91)
  have u83 := (R (R (R (R u91 (R Z1389 u89 89) 91) u92 92) u95 95) u123 123)
  have u75 := (R (R (R (R u91 (R Z1390 u89 89) 91) u92 92) u95 95) u123 123)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u116 := (R u52 Z2647 52)
  have u51 := (R u56 (R u52 (R u20 Z2654 20) 52) 56)
  have u50 := (R u56 (R u52 (R u20 Z2660 20) 52) 56)
  have u60 := (R u56 (R u52 (R u20 Z2665 20) 52) 56)
  have u36 := (R u56 (R u52 (R u20 Z2666 20) 52) 56)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u73 := (R u105 (R u75 (R u65 Z428 65) 75) 105)
  have u11 := (R u75 Z493 75)
  have u19 := (R u83 Z917 83)
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have good : Claims4 f s2376025 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z2266,Z3895,(R u1 Z6 1)⟩,⟨(R Z489 u73 73),(R (R Z2592 u113 113) u122 122),(R Z4093 u51 51),(R Z489 u73 73)⟩,⟨(R (R (R u20 (R Z991 u19 19) 20) u24 24) u28 28),Z3231,(R (R (R u20 (R Z991 u19 19) 20) u24 24) u28 28),(R (R (R u20 (R Z991 u19 19) 20) u24 24) u28 28)⟩,⟨Z1756,Z3568,Z1756,Z1756⟩⟩,⟨⟨Z141,Z2332,Z3951,Z141⟩,⟨Z685,(R u56 Z2767 56),Z4118,Z685⟩,⟨(R u71 Z1165 71),Z3309,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u101 Z1892 101),Z3661,(R u101 Z1892 101),(R u101 Z1892 101)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z2366,(R Z3975 u51 51),(R u7 (R Z317 u5 5) 7)⟩,⟨Z775,(R u56 Z2862 56),(R Z4140 u107 107),Z775⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u95 95) u125 125),Z3341,(R (R (R u93 (R Z1495 u89 89) 93) u95 95) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u95 95) u125 125)⟩,⟨(R u37 (R u7 Z1971 7) 37),Z3722,(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩⟩,⟨⟨Z453,Z2411,Z4033,Z453⟩,⟨(R u83 (R u65 Z840 65) 83),(R u57 Z3110 57),(R Z4160 u51 51),(R u83 (R u65 Z840 65) 83)⟩,⟨(R (R Z1574 u27 27) u29 29),Z3439,(R (R Z1574 u27 27) u29 29),(R (R Z1574 u27 27) u29 29)⟩,⟨(R (R (R Z2140 u41 41) u44 44) u58 58),Z3861,(R (R (R Z2140 u41 41) u44 44) u58 58),(R (R (R Z2140 u41 41) u44 44) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z2270 u107 107),Z3925,(R u1 Z36 1)⟩,⟨Z546,(R u37 Z2703 37),(R Z4103 u36 36),Z546⟩,⟨(R u93 Z1060 93),(R (R Z3258 u123 123) u125 125),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R (R Z1788 u36 36) u51 51),Z3610,(R (R Z1788 u36 36) u51 51),(R (R Z1788 u36 36) u51 51)⟩⟩,⟨⟨Z178,Z2340,(R Z3955 u51 51),Z178⟩,⟨(R u75 (R u71 Z736 71) 75),Z2784,(R Z4126 u60 60),(R u75 (R u71 Z736 71) 75)⟩,⟨(R u57 Z1245 57),Z3317,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u37 Z1906 37),Z3670,(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩,⟨⟨(R u7 Z335 7),Z2370,Z4019,(R u7 Z335 7)⟩,⟨Z780,(R u57 Z2920 57),(R Z4145 u107 107),Z780⟩,⟨(R u93 Z1527 93),Z3373,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u101 (R u71 Z1999 71) 101),Z3758,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩⟩,⟨⟨Z457,Z2450,Z4070,Z457⟩,⟨(R u20 Z866 20),(R (R Z3179 u58 58) u64 64),Z4167,(R u20 Z866 20)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z3477,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2169 u122 122),Z3874,(R Z2169 u122 122),(R Z2169 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u37 Z2278 37),Z3935,(R u1 Z41 1)⟩,⟨(R u75 Z576 75),Z2722,(R (R Z4108 u36 36) u50 50),(R u75 Z576 75)⟩,⟨(R (R (R u22 Z1097 22) u24 24) u30 30),Z3291,(R (R (R u22 Z1097 22) u24 24) u30 30),(R (R (R u22 Z1097 22) u24 24) u30 30)⟩,⟨(R Z1865 u116 116),Z3616,(R Z1865 u116 116),(R Z1865 u116 116)⟩⟩,⟨⟨(R u22 Z261 22),Z2345,Z3962,(R u22 Z261 22)⟩,⟨Z761,Z2806,Z4131,Z761⟩,⟨(R (R Z1312 u28 28) u58 58),Z3322,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u37 Z1913 37),Z3707,(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩,⟨⟨(R u71 Z368 71),Z2375,Z4024,(R u71 Z368 71)⟩,⟨Z796,(R (R u57 (R Z2929 u41 41) 57) u58 58),(R Z4150 u60 60),Z796⟩,⟨(R u93 Z1533 93),Z3384,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2033 u36 36),Z3763,(R Z2033 u36 36),(R Z2033 u36 36)⟩⟩,⟨⟨Z477,(R (R Z2460 u44 44) u64 64),(R Z4074 u51 51),Z477⟩,⟨(R u22 Z881 22),(R (R (R Z3184 u30 30) u58 58) u64 64),(R u22 Z881 22),(R u22 Z881 22)⟩,⟨(R (R Z1655 u92 92) u95 95),Z3521,(R (R Z1655 u92 92) u95 95),(R (R Z1655 u92 92) u95 95)⟩,⟨(R (R (R Z2194 u11 11) u41 41) u44 44),Z3878,(R (R (R Z2194 u11 11) u41 41) u44 44),(R (R (R Z2194 u11 11) u41 41) u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u101 Z2317 101),Z3945,(R u65 Z69 65)⟩,⟨(R u93 Z635 93),Z2753,(R Z4113 u36 36),(R u93 Z635 93)⟩,⟨Z1129,Z3297,Z1129,Z1129⟩,⟨(R u37 Z1879 37),Z3632,(R u37 Z1879 37),(R u37 Z1879 37)⟩⟩,⟨⟨(R u7 Z305 7),Z2351,Z3971,(R u7 Z305 7)⟩,⟨Z770,Z2843,(R Z4135 u51 51),Z770⟩,⟨(R (R (R Z1336 u89 89) u92 92) u122 122),Z3333,(R (R (R Z1336 u89 89) u92 92) u122 122),(R (R (R Z1336 u89 89) u92 92) u122 122)⟩,⟨(R u101 Z1937 101),Z3715,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨Z446,Z2383,(R Z4028 u50 50),Z446⟩,⟨Z802,(R (R (R Z3101 u92 92) u122 122) u123 123),(R (R Z4155 u50 50) u60 60),Z802⟩,⟨Z1542,Z3432,Z1542,Z1542⟩,⟨(R u121 (R u105 Z2096 105) 121),Z3829,(R u121 (R u105 Z2096 105) 121),(R u121 (R u105 Z2096 105) 121)⟩⟩,⟨⟨Z481,Z2487,Z4085,Z481⟩,⟨(R (R Z913 u84 84) u86 86),(R (R Z3206 u122 122) u125 125),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R (R Z1735 u36 36) u50 50),Z3534,(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,⟨Z2262,Z3882,Z2262,Z2262⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2267,Z3897,(R (R u1 Z18 1) u5 5)⟩,⟨(R Z490 u73 73),(R (R Z2593 u116 116) u122 122),(R Z4097 u60 60),(R Z490 u73 73)⟩,⟨Z1023,(R Z3232 u64 64),Z1023,Z1023⟩,⟨Z1758,Z3569,Z1758,Z1758⟩⟩,⟨⟨(R u20 Z155 20),Z2333,(R Z3952 u107 107),(R u20 Z155 20)⟩,⟨Z704,(R u56 (R u22 Z2768 22) 56),(R Z4120 u50 50),Z704⟩,⟨(R u83 (R u71 Z1167 71) 83),(R Z3314 u120 120),(R u83 (R u71 Z1167 71) 83),(R u83 (R u71 Z1167 71) 83)⟩,⟨(R u101 Z1901 101),Z3663,(R u101 Z1901 101),(R u101 Z1901 101)⟩⟩,⟨⟨(R u71 Z330 71),Z2367,(R Z3977 u60 60),(R u71 Z330 71)⟩,⟨Z776,(R u56 (R u52 Z2865 52) 56),(R (R Z4141 u50 50) u107 107),Z776⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u95 95) u125 125),Z3352,(R (R (R u93 (R Z1496 u89 89) 93) u95 95) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u95 95) u125 125)⟩,⟨(R u37 (R u7 Z1973 7) 37),Z3724,(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩⟩,⟨⟨Z454,Z2418,(R Z4067 u36 36),Z454⟩,⟨(R u65 Z843 65),(R u57 Z3111 57),(R Z4161 u51 51),(R u65 Z843 65)⟩,⟨(R (R Z1579 u27 27) u29 29),Z3452,(R (R Z1579 u27 27) u29 29),(R (R Z1579 u27 27) u29 29)⟩,⟨(R (R (R Z2141 u41 41) u44 44) u58 58),Z3866,(R (R (R Z2141 u41 41) u44 44) u58 58),(R (R (R Z2141 u41 41) u44 44) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z2271 u107 107),(R Z3927 u50 50),(R u1 Z37 1)⟩,⟨(R (R (R Z569 u11 11) u28 28) u44 44),(R u37 Z2706 37),(R Z4105 u36 36),(R (R (R Z569 u11 11) u28 28) u44 44)⟩,⟨(R u93 Z1064 93),(R (R (R Z3259 u95 95) u123 123) u125 125),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u107 107),Z3613,(R (R (R Z1813 u67 67) u97 97) u107 107),(R (R (R Z1813 u67 67) u97 97) u107 107)⟩⟩,⟨⟨Z185,Z2341,(R Z3957 u60 60),Z185⟩,⟨(R u75 (R u71 Z742 71) 75),Z2796,(R Z4127 u60 60),(R u75 (R u71 Z742 71) 75)⟩,⟨Z1288,Z3318,Z1288,Z1288⟩,⟨(R u37 Z1909 37),Z3689,(R u37 Z1909 37),(R u37 Z1909 37)⟩⟩,⟨⟨(R u7 Z336 7),Z2371,Z4020,(R u7 Z336 7)⟩,⟨Z790,(R u57 Z2922 57),(R Z4146 u107 107),Z790⟩,⟨(R u93 Z1529 93),Z3375,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u101 (R u71 Z2000 71) 101),Z3759,(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩⟩,⟨⟨Z458,(R (R Z2456 u44 44) u64 64),(R Z4071 u107 107),Z458⟩,⟨(R u22 Z869 22),(R (R (R Z3180 u30 30) u58 58) u64 64),(R u22 Z869 22),(R u22 Z869 22)⟩,⟨(R (R (R Z1631 u24 24) u28 28) u64 64),Z3512,(R (R (R Z1631 u24 24) u28 28) u64 64),(R (R (R Z1631 u24 24) u28 28) u64 64)⟩,⟨(R (R Z2191 u41 41) u44 44),Z3875,(R (R Z2191 u41 41) u44 44),(R (R Z2191 u41 41) u44 44)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z2299 u41 41),Z3937,(R u1 Z42 1)⟩,⟨(R Z598 u92 92),(R u101 Z2729 101),(R (R Z4109 u36 36) u51 51),(R Z598 u92 92)⟩,⟨(R (R (R u22 Z1098 22) u24 24) u30 30),Z3293,(R (R (R u22 Z1098 22) u24 24) u30 30),(R (R (R u22 Z1098 22) u24 24) u30 30)⟩,⟨(R Z1868 u116 116),Z3618,(R Z1868 u116 116),(R Z1868 u116 116)⟩⟩,⟨⟨(R Z269 u5 5),Z2346,Z3965,(R Z269 u5 5)⟩,⟨Z764,(R u56 Z2808 56),(R Z4132 u107 107),Z764⟩,⟨(R (R Z1313 u30 30) u58 58),Z3324,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u37 Z1914 37),Z3708,(R u37 Z1914 37),(R u37 Z1914 37)⟩⟩,⟨⟨(R u1 Z395 1),Z2377,Z4025,(R u1 Z395 1)⟩,⟨Z797,(R u57 Z3011 57),Z4151,Z797⟩,⟨(R u93 Z1536 93),Z3385,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2048,Z3809,Z2048,Z2048⟩⟩,⟨⟨Z478,(R (R Z2461 u44 44) u64 64),(R Z4076 u60 60),Z478⟩,⟨Z899,Z3198,Z899,Z899⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3528,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R Z2195 u11 11) u44 44),Z3879,(R (R Z2195 u11 11) u44 44),(R (R Z2195 u11 11) u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u105 (R u101 Z2320 101) 105),Z3946,(R u65 Z71 65)⟩,⟨(R (R Z647 u69 69) u73 73),(R u56 Z2755 56),Z4114,(R (R Z647 u69 69) u73 73)⟩,⟨(R u7 Z1143 7),Z3300,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u37 Z1880 37),Z3635,(R u37 Z1880 37),(R u37 Z1880 37)⟩⟩,⟨⟨(R u7 Z306 7),Z2353,(R Z3972 u107 107),(R u7 Z306 7)⟩,⟨Z771,Z2850,(R Z4137 u60 60),Z771⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),Z3335,(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R (R Z1337 u89 89) u92 92) u122 122)⟩,⟨(R u101 Z1939 101),Z3716,(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩,⟨⟨Z447,Z2385,(R Z4029 u51 51),Z447⟩,⟨Z803,(R (R (R (R Z3102 u92 92) u116 116) u122 122) u123 123),(R Z4156 u50 50),Z803⟩,⟨Z1545,Z3433,Z1545,Z1545⟩,⟨(R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107),Z3830,(R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107),(R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107)⟩⟩,⟨⟨Z482,(R (R (R Z2588 u113 113) u116 116) u122 122),(R Z4087 u107 107),Z482⟩,⟨(R u91 (R u83 Z958 83) 91),(R (R Z3207 u122 122) u125 125),(R u91 (R u83 Z958 83) 91),(R u91 (R u83 Z958 83) 91)⟩,⟨Z1750,Z3563,Z1750,Z1750⟩,⟨Z2263,Z3883,Z2263,Z2263⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),Z2268,Z3909,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97)⟩,⟨(R u91 (R u75 Z525 75) 91),(R (R (R Z2641 u113 113) u116 116) u123 123),Z4099,(R u91 (R u75 Z525 75) 91)⟩,⟨(R u22 Z1030 22),(R Z3233 u64 64),(R u22 Z1030 22),(R u22 Z1030 22)⟩,⟨(R Z1760 u97 97),Z3570,(R Z1760 u97 97),(R Z1760 u97 97)⟩⟩,⟨⟨(R u20 Z158 20),Z2335,Z3953,(R u20 Z158 20)⟩,⟨(R u7 Z713 7),(R u56 (R u22 Z2769 22) 56),(R Z4122 u51 51),(R u7 Z713 7)⟩,⟨(R u83 (R u71 Z1174 71) 83),(R Z3315 u120 120),(R u83 (R u71 Z1174 71) 83),(R u83 (R u71 Z1174 71) 83)⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3665,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z2368,Z3978,(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z777,(R (R u56 (R Z2883 u24 24) 56) u64 64),(R (R Z4142 u51 51) u107 107),Z777⟩,⟨(R (R u93 (R Z1498 u89 89) 93) u125 125),Z3353,(R (R u93 (R Z1498 u89 89) 93) u125 125),(R (R u93 (R Z1498 u89 89) 93) u125 125)⟩,⟨(R u37 (R u7 Z1974 7) 37),Z3733,(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩⟩,⟨⟨Z455,(R Z2430 u107 107),Z4068,Z455⟩,⟨(R u83 (R u65 Z849 65) 83),(R u57 Z3117 57),(R Z4165 u60 60),(R u83 (R u65 Z849 65) 83)⟩,⟨Z1606,Z3469,Z1606,Z1606⟩,⟨(R u105 Z2145 105),Z3868,(R u105 Z2145 105),(R u105 Z2145 105)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z2273 u107 107),(R Z3929 u51 51),(R u1 Z38 1)⟩,⟨(R (R (R Z571 u11 11) u28 28) u44 44),(R u37 Z2710 37),(R (R Z4106 u36 36) u107 107),(R (R (R Z571 u11 11) u28 28) u44 44)⟩,⟨(R u93 Z1067 93),(R (R (R Z3260 u95 95) u123 123) u125 125),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u107 107),Z3614,(R (R (R Z1817 u67 67) u97 97) u107 107),(R (R (R Z1817 u67 67) u97 97) u107 107)⟩⟩,⟨⟨(R (R Z188 u67 67) u84 84),Z2342,Z3958,(R (R Z188 u67 67) u84 84)⟩,⟨(R u71 Z746 71),(R (R Z2802 u86 86) u120 120),Z4128,(R u71 Z746 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z3319,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u37 Z1910 37),Z3690,(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩,⟨⟨(R u7 Z343 7),Z2372,(R Z4022 u36 36),(R u7 Z343 7)⟩,⟨Z791,(R u57 Z2925 57),(R Z4147 u50 50),Z791⟩,⟨(R u93 Z1530 93),Z3380,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u56 Z2025 56),Z3760,(R u56 Z2025 56),(R u56 Z2025 56)⟩⟩,⟨⟨Z459,(R (R Z2458 u44 44) u64 64),Z4072,Z459⟩,⟨(R u22 (R u20 Z875 20) 22),(R (R (R Z3181 u30 30) u58 58) u64 64),(R u22 (R u20 Z875 20) 22),(R u22 (R u20 Z875 20) 22)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),Z3515,(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2192 u11 11) u41 41) u44 44),Z3876,(R (R (R Z2192 u11 11) u41 41) u44 44),(R (R (R Z2192 u11 11) u41 41) u44 44)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u101 Z2304 101),Z3939,(R u1 Z45 1)⟩,⟨Z599,(R u101 Z2736 101),(R (R Z4111 u36 36) u60 60),Z599⟩,⟨(R (R (R u22 Z1100 22) u24 24) u30 30),Z3294,(R (R (R u22 Z1100 22) u24 24) u30 30),(R (R (R u22 Z1100 22) u24 24) u30 30)⟩,⟨(R Z1870 u116 116),Z3619,(R Z1870 u116 116),(R Z1870 u116 116)⟩⟩,⟨⟨Z288,Z2348,Z3966,Z288⟩,⟨Z765,(R u56 Z2810 56),Z4133,Z765⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z3327,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u37 Z1915 37),Z3710,(R u37 Z1915 37),(R u37 Z1915 37)⟩⟩,⟨⟨Z440,Z2379,(R Z4026 u107 107),Z440⟩,⟨Z800,(R (R (R Z3099 u116 116) u122 122) u123 123),Z4152,Z800⟩,⟨Z1538,Z3386,Z1538,Z1538⟩,⟨Z2052,Z3823,Z2052,Z2052⟩⟩,⟨⟨Z479,Z2463,Z4077,Z479⟩,⟨Z910,Z3199,Z910,Z910⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3530,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2260,Z3880,Z2260,Z2260⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2329,(R Z3948 u36 36),(R u7 (R u1 Z89 1) 7)⟩,⟨Z652,(R u56 (R u22 Z2757 22) 56),Z4115,Z652⟩,⟨(R u7 Z1149 7),Z3302,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z3642,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩⟩,⟨⟨(R u7 Z315 7),Z2361,Z3973,(R u7 Z315 7)⟩,⟨Z772,(R Z2856 u120 120),Z4138,Z772⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),Z3337,(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R (R Z1338 u89 89) u92 92) u122 122)⟩,⟨Z1957,Z3718,Z1957,Z1957⟩⟩,⟨⟨Z450,Z2388,(R Z4031 u60 60),Z450⟩,⟨Z804,(R (R (R Z3103 u92 92) u116 116) u123 123),(R Z4157 u50 50),Z804⟩,⟨Z1562,Z3434,Z1562,Z1562⟩,⟨Z2117,Z3833,Z2117,Z2117⟩⟩,⟨⟨Z483,(R (R (R Z2589 u113 113) u116 116) u122 122),Z4089,Z483⟩,⟨(R u91 (R u83 Z961 83) 91),(R (R Z3209 u122 122) u125 125),(R u91 (R u83 Z961 83) 91),(R u91 (R u83 Z961 83) 91)⟩,⟨Z1752,Z3564,Z1752,Z1752⟩,⟨Z2264,Z3885,Z2264,Z2264⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z2269,Z3921,Z35⟩,⟨(R (R u75 (R (R Z541 u67 67) u73 73) 75) u107 107),Z2700,Z4101,(R (R u75 (R (R Z541 u67 67) u73 73) 75) u107 107)⟩,⟨(R (R Z1049 u5 5) u29 29),(R Z3234 u64 64),(R (R Z1049 u5 5) u29 29),(R (R Z1049 u5 5) u29 29)⟩,⟨Z1765,Z3609,Z1765,Z1765⟩⟩,⟨⟨(R Z163 u36 36),Z2339,(R Z3954 u50 50),(R Z163 u36 36)⟩,⟨(R u7 Z725 7),(R u22 Z2773 22),(R Z4123 u51 51),(R u7 Z725 7)⟩,⟨(R u57 Z1244 57),(R Z3316 u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z1905,Z3666,Z1905,Z1905⟩⟩,⟨⟨Z334,Z2369,Z3979,Z334⟩,⟨Z778,(R u57 Z2919 57),(R (R Z4144 u60 60) u107 107),Z778⟩,⟨(R (R (R u93 (R Z1499 u89 89) 93) u95 95) u125 125),Z3372,(R (R (R u93 (R Z1499 u89 89) 93) u95 95) u125 125),(R (R (R u93 (R Z1499 u89 89) 93) u95 95) u125 125)⟩,⟨(R u101 (R u71 Z1997 71) 101),Z3746,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩⟩,⟨⟨Z456,Z2435,Z4069,Z456⟩,⟨Z864,Z3158,(R Z4166 u60 60),Z864⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z3472,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u105 Z2147 105),Z3873,(R u105 Z2147 105),(R u105 Z2147 105)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z2276,(R Z3933 u60 60),(R u1 Z40 1)⟩,⟨(R (R Z572 u28 28) u44 44),(R u37 Z2716 37),(R Z4107 u36 36),(R (R Z572 u28 28) u44 44)⟩,⟨(R (R Z1072 u69 69) u86 86),(R (R (R Z3263 u95 95) u123 123) u125 125),(R (R Z1072 u69 69) u86 86),(R (R Z1072 u69 69) u86 86)⟩,⟨Z1846,Z3615,Z1846,Z1846⟩⟩,⟨⟨Z247,Z2343,Z3959,Z247⟩,⟨Z758,(R (R Z2803 u86 86) u120 120),Z4130,Z758⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z3321,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u37 Z1912 37),Z3696,(R u37 Z1912 37),(R u37 Z1912 37)⟩⟩,⟨⟨(R u71 Z367 71),Z2374,Z4023,(R u71 Z367 71)⟩,⟨Z794,(R u57 Z2927 57),(R Z4148 u51 51),Z794⟩,⟨(R u93 Z1532 93),Z3382,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u56 Z2031 56),Z3762,(R u56 Z2031 56),(R u56 Z2031 56)⟩⟩,⟨⟨Z460,(R Z2459 u64 64),(R Z4073 u50 50),Z460⟩,⟨(R u20 Z878 20),(R (R Z3183 u30 30) u58 58),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R (R Z1654 u92 92) u95 95),Z3519,(R (R Z1654 u92 92) u95 95),(R (R Z1654 u92 92) u95 95)⟩,⟨(R (R (R Z2193 u11 11) u41 41) u44 44),Z3877,(R (R (R Z2193 u11 11) u41 41) u44 44),(R (R (R Z2193 u11 11) u41 41) u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u105 (R u101 Z2307 101) 105),Z3942,(R u65 Z64 65)⟩,⟨(R u93 Z628 93),(R u101 Z2742 101),(R Z4112 u36 36),(R u93 Z628 93)⟩,⟨(R (R (R u22 Z1102 22) u24 24) u30 30),Z3296,(R (R (R u22 Z1102 22) u24 24) u30 30),(R (R (R u22 Z1102 22) u24 24) u30 30)⟩,⟨(R u37 Z1873 37),Z3620,(R u37 Z1873 37),(R u37 Z1873 37)⟩⟩,⟨⟨Z291,Z2349,(R Z3968 u36 36),Z291⟩,⟨Z768,(R u56 Z2815 56),(R Z4134 u50 50),Z768⟩,⟨(R (R Z1335 u89 89) u92 92),Z3328,(R (R Z1335 u89 89) u92 92),(R (R Z1335 u89 89) u92 92)⟩,⟨(R u101 Z1936 101),Z3713,(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩,⟨⟨Z443,Z2382,Z4027,Z443⟩,⟨Z801,(R (R (R (R Z3100 u92 92) u116 116) u122 122) u123 123),(R (R Z4153 u50 50) u51 51),Z801⟩,⟨Z1539,Z3390,Z1539,Z1539⟩,⟨Z2055,Z3827,Z2055,Z2055⟩⟩,⟨⟨Z480,Z2475,Z4078,Z480⟩,⟨(R (R Z911 u84 84) u86 86),(R (R Z3205 u122 122) u125 125),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1712,Z3531,Z1712,Z1712⟩,⟨Z2261,Z3881,Z2261,Z2261⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2330,Z3949,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z673 u30 30),(R u22 Z2762 22),(R Z4116 u107 107),(R Z673 u30 30)⟩,⟨(R u83 (R u71 Z1161 71) 83),Z3303,(R u83 (R u71 Z1161 71) 83),(R u83 (R u71 Z1161 71) 83)⟩,⟨(R u101 Z1891 101),Z3645,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨(R u7 Z316 7),Z2365,(R Z3974 u50 50),(R u7 Z316 7)⟩,⟨Z774,(R u56 (R u52 Z2860 52) 56),Z4139,Z774⟩,⟨(R (R Z1339 u89 89) u122 122),Z3339,(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,⟨(R u37 (R u7 Z1962 7) 37),Z3719,(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩⟩,⟨⟨Z452,Z2392,Z4032,Z452⟩,⟨(R Z833 u19 19),(R u57 Z3106 57),(R (R Z4159 u51 51) u60 60),(R Z833 u19 19)⟩,⟨Z1563,Z3437,Z1563,Z1563⟩,⟨(R (R (R Z2138 u41 41) u44 44) u58 58),Z3854,(R (R (R Z2138 u41 41) u44 44) u58 58),(R (R (R Z2138 u41 41) u44 44) u58 58)⟩⟩,⟨⟨Z485,(R (R (R Z2591 u113 113) u116 116) u122 122),(R Z4091 u50 50),Z485⟩,⟨(R (R u83 (R Z966 u67 67) 83) u84 84),Z3211,(R (R u83 (R Z966 u67 67) 83) u84 84),(R (R u83 (R Z966 u67 67) 83) u84 84)⟩,⟨Z1754,Z3566,Z1754,Z1754⟩,⟨Z2265,Z3886,Z2265,Z2265⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
